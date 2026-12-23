// kuratowski_count.go: count the ordered two-sheet planar decompositions of a small complete tripartite graph
// K_{l,m,n} (at most 27 edges) by a method that uses no planarity algorithm and no symmetry reduction:
//   1. enumerate every subgraph of K that is a subdivision of K5 or K3,3 (branch vertices and internally
//      disjoint paths, by backtracking) and mark it in a table indexed by edge subsets;
//   2. close the table upwards (a graph is non-planar iff it contains such a subdivision: Kuratowski);
//   3. count the edge subsets H with H and E(K) minus H both unmarked.
// It also writes a sample of (subset, planar?) pairs so that the table can be compared with networkx.
// usage: kuratowski_count l m n [samplefile]
package main

import (
	"bufio"
	"fmt"
	"math/rand"
	"os"
	"strconv"
	"time"
)

var V, E int
var part [16]int
var eidx [16][16]int
var adj [16][]int
var table []uint8
var nSub uint64

var patEdges [][2]int
var branch []int
var used [16]bool

func markPaths(k int, mask uint32) {
	if k == len(patEdges) {
		if table[mask] == 0 {
			table[mask] = 1
			nSub++
		}
		return
	}
	a, b := branch[patEdges[k][0]], branch[patEdges[k][1]]
	// all simple paths a -> b whose internal vertices are unused
	var dfs func(x int, m uint32)
	dfs = func(x int, m uint32) {
		for _, y := range adj[x] {
			if y == b {
				markPaths(k+1, m|1<<uint(eidx[x][y]))
				continue
			}
			if used[y] {
				continue
			}
			used[y] = true
			dfs(y, m|1<<uint(eidx[x][y]))
			used[y] = false
		}
	}
	dfs(a, mask)
}

func chooseBranch(pos, nb int, order func() bool) {
	if pos == nb {
		if order() {
			markPaths(0, 0)
		}
		return
	}
	for v := 0; v < V; v++ {
		if used[v] {
			continue
		}
		used[v] = true
		branch[pos] = v
		chooseBranch(pos+1, nb, order)
		used[v] = false
	}
}

func main() {
	l, _ := strconv.Atoi(os.Args[1])
	m, _ := strconv.Atoi(os.Args[2])
	n, _ := strconv.Atoi(os.Args[3])
	V = l + m + n
	for v := 0; v < V; v++ {
		switch {
		case v < l:
			part[v] = 0
		case v < l+m:
			part[v] = 1
		default:
			part[v] = 2
		}
	}
	for u := 0; u < V; u++ {
		for v := u + 1; v < V; v++ {
			if part[u] != part[v] {
				eidx[u][v] = E
				eidx[v][u] = E
				E++
				adj[u] = append(adj[u], v)
				adj[v] = append(adj[v], u)
			}
		}
	}
	if E > 27 || V > 16 {
		panic("too large")
	}
	start := time.Now()
	size := uint32(1) << uint(E)
	table = make([]uint8, size)

	// K3,3: branch 0,1,2 | 3,4,5 ; each side increasing, and branch[0] < branch[3] (each subdivision once
	// per choice of branch labelling up to these symmetries; duplicates are harmless, the table is a set)
	patEdges = nil
	for i := 0; i < 3; i++ {
		for j := 3; j < 6; j++ {
			patEdges = append(patEdges, [2]int{i, j})
		}
	}
	branch = make([]int, 6)
	chooseBranch(0, 6, func() bool {
		return branch[0] < branch[1] && branch[1] < branch[2] && branch[3] < branch[4] && branch[4] < branch[5] && branch[0] < branch[3]
	})
	n33 := nSub
	// K5
	patEdges = nil
	for i := 0; i < 5; i++ {
		for j := i + 1; j < 5; j++ {
			patEdges = append(patEdges, [2]int{i, j})
		}
	}
	branch = make([]int, 5)
	chooseBranch(0, 5, func() bool {
		return branch[0] < branch[1] && branch[1] < branch[2] && branch[2] < branch[3] && branch[3] < branch[4]
	})
	fmt.Printf("K_{%d,%d,%d}: V=%d E=%d; subdivisions of K3,3: %d, further subdivisions of K5: %d [%v]\n",
		l, m, n, V, E, n33, nSub-n33, time.Since(start))

	// upward closure
	for b := 0; b < E; b++ {
		bit := uint32(1) << uint(b)
		for x := uint32(0); x < size; x++ {
			if x&bit != 0 && table[x^bit] != 0 {
				table[x] = 1
			}
		}
	}
	var planar, both uint64
	full := size - 1
	for x := uint32(0); x < size; x++ {
		if table[x] == 0 {
			planar++
			if table[full^x] == 0 {
				both++
			}
		}
	}
	fmt.Printf("planar subgraphs (edge subsets): %d of %d; ordered decompositions (H and complement planar): %d [%v]\n",
		planar, size, both, time.Since(start))

	if len(os.Args) > 4 {
		f, _ := os.Create(os.Args[4])
		bw := bufio.NewWriter(f)
		rng := rand.New(rand.NewSource(18))
		fmt.Fprintf(bw, "%d %d %d\n", l, m, n)
		for i := 0; i < 40000; i++ {
			var x uint32
			switch i % 4 {
			case 0: // uniform
				x = rng.Uint32() & full
			case 1: // sparse-ish: each edge with probability 3/8
				x = rng.Uint32() & (rng.Uint32() | rng.Uint32()) & rng.Uint32() & full
				x |= rng.Uint32() & rng.Uint32() & full
			case 2: // dense: each edge with probability 3/4
				x = (rng.Uint32() | rng.Uint32()) & full
			default: // boundary: a planar set plus one edge, or a non-planar set minus one edge
				x = rng.Uint32() & full
				for tries := 0; tries < 60; tries++ {
					b := uint32(1) << uint(rng.Intn(E))
					if table[x] == 0 {
						if table[x|b] != 0 {
							if rng.Intn(2) == 0 {
								x |= b
							}
							break
						}
						x |= b
					} else {
						if table[x&^b] == 0 {
							if rng.Intn(2) == 0 {
								x &^= b
							}
							break
						}
						x &^= b
					}
				}
			}
			fmt.Fprintf(bw, "%d %d\n", x, 1-table[x])
		}
		bw.Flush()
		f.Close()
	}
}
