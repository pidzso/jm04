// enumerate_complexes.go : generator of sphere complexes (third method; no two-part skeleton, no planarity test).
//
// Enumerates closed 2-dimensional cell complexes on the vertex set of K_{p,q,r} whose faces are
// "rainbow" triangles (one vertex per part), optionally plus exactly one quadrilateral face,
// such that every edge lies on exactly two faces and every vertex link is a single cycle.
// With V vertices, E = 3V-6 (resp. 3V-7) edges and F = 2V-4 (resp. 2V-5) faces the Euler
// characteristic is 2, so the complex is a sphere and its 1-skeleton is a plane graph.
// Conversely every planar subgraph of K_{p,q,r} with 3V-6 edges (resp. 3V-7 edges, V >= 5)
// has such a face complex. Search: start from a root face, repeatedly pick an open edge (edge
// on exactly one face) and try every third vertex (an already used vertex, or the lowest unused
// vertex of the third part). Each rooted labelled complex is produced exactly once.
//
// Pruning (all necessary conditions): link of every vertex stays a union of paths; a link may
// close into a cycle only when it is the only path at that vertex; per-pair edge counts never
// exceed their forced final values; the partial complex P, a connected subcomplex of the sphere,
// has 2 - chi(P) complementary regions, each bounded by at least 3 open edges.
//
// usage: enumerate_complexes p q r mode   (mode: tri | quad)    output: one line per complex found, faces "a,b,c;..."
package main

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
)

const MV = 24

type State struct {
	cnt    [MV][MV]int8 // number of faces on edge uv (also the link degree of v at u)
	oend   [MV][MV]int8 // for a path end x of the link of u: the other end of that path
	ncomp  [MV]int8     // number of open link paths at u
	closed [MV]bool
	used   [3]int8
	epair  [3]int8 // edges between the two parts other than k
	nv, ne, nf, nopen int
	faces  [48][4]int8
}

var size, base [3]int
var V, F int
var col [MV]int
var target [3]int8
var nodes, leaves int64
var out *bufio.Writer

func (s *State) linkAdd(u, x, y int) {
	cx, cy := s.cnt[u][x], s.cnt[u][y]
	switch {
	case cx == 0 && cy == 0:
		s.oend[u][x] = int8(y)
		s.oend[u][y] = int8(x)
		s.ncomp[u]++
	case cx == 1 && cy == 0:
		a := s.oend[u][x]
		s.oend[u][a] = int8(y)
		s.oend[u][y] = a
	case cx == 0 && cy == 1:
		a := s.oend[u][y]
		s.oend[u][a] = int8(x)
		s.oend[u][x] = a
	case cx == 1 && cy == 1:
		if int(s.oend[u][x]) == y {
			if s.ncomp[u] != 1 {
				panic("bad close")
			}
			s.closed[u] = true
			s.ncomp[u] = 0
		} else {
			a, b := s.oend[u][x], s.oend[u][y]
			s.oend[u][a] = b
			s.oend[u][b] = a
			s.ncomp[u]--
		}
	default:
		panic("bad link")
	}
}

func (s *State) edgeAdd(a, b int) {
	if s.cnt[a][b] == 0 {
		s.ne++
		s.nopen++
		s.epair[3-col[a]-col[b]]++
	} else {
		s.nopen--
	}
	s.cnt[a][b]++
	s.cnt[b][a]++
}

// can the link of u take the link edge x-y ?
func (s *State) linkOK(u, x, y int) bool {
	if s.closed[u] {
		return false
	}
	cx, cy := s.cnt[u][x], s.cnt[u][y]
	if cx >= 2 || cy >= 2 {
		return false
	}
	if cx == 1 && cy == 1 && int(s.oend[u][x]) == y && s.ncomp[u] != 1 {
		return false
	}
	return true
}

func (s *State) canAdd(u, v, w int) bool {
	if !s.linkOK(u, v, w) || !s.linkOK(v, u, w) || !s.linkOK(w, u, v) {
		return false
	}
	if s.cnt[u][w] == 0 && s.epair[col[v]]+1 > target[col[v]] {
		return false
	}
	if s.cnt[v][w] == 0 && s.epair[col[u]]+1 > target[col[u]] {
		return false
	}
	return true
}

func (s *State) addTri(u, v, w int) {
	k := col[w]
	if w == base[k]+int(s.used[k]) {
		s.used[k]++
		s.nv++
	}
	s.linkAdd(u, v, w)
	s.linkAdd(v, u, w)
	s.linkAdd(w, u, v)
	s.edgeAdd(u, v)
	s.edgeAdd(v, w)
	s.edgeAdd(u, w)
	s.faces[s.nf] = [4]int8{int8(u), int8(v), int8(w), -1}
	s.nf++
}

func emit(s *State) {
	leaves++
	for i := 0; i < s.nf; i++ {
		f := s.faces[i]
		if i > 0 {
			out.WriteByte(';')
		}
		out.WriteString(strconv.Itoa(int(f[0])) + "," + strconv.Itoa(int(f[1])) + "," + strconv.Itoa(int(f[2])))
		if f[3] >= 0 {
			out.WriteString("," + strconv.Itoa(int(f[3])))
		}
	}
	out.WriteByte('\n')
}

func dfs(s *State) {
	nodes++
	if s.nopen == 0 {
		if s.nv == V && s.nf == F {
			emit(s)
		}
		return
	}
	c := 2 - (s.nv - s.ne + s.nf)
	if c < 1 || 3*c > s.nopen {
		return
	}
	bestn := 99
	var bu, bv int
	var bc [16]int
	var cand [16]int
	for u := 0; u < V; u++ {
		for v := u + 1; v < V; v++ {
			if s.cnt[u][v] != 1 {
				continue
			}
			k := 3 - col[u] - col[v]
			n := 0
			hi := base[k] + int(s.used[k])
			if int(s.used[k]) < size[k] {
				hi++ // the lowest unused vertex of part k
			}
			for w := base[k]; w < hi; w++ {
				if s.canAdd(u, v, w) {
					cand[n] = w
					n++
				}
			}
			if n == 0 {
				return
			}
			if n < bestn {
				bestn, bu, bv, bc = n, u, v, cand
			}
		}
	}
	for i := 0; i < bestn; i++ {
		t := *s
		t.addTri(bu, bv, bc[i])
		dfs(&t)
	}
}

func main() {
	for i := 0; i < 3; i++ {
		size[i], _ = strconv.Atoi(os.Args[1+i])
	}
	mode := os.Args[4]
	base[0], base[1], base[2] = 0, size[0], size[0]+size[1]
	V = size[0] + size[1] + size[2]
	for k := 0; k < 3; k++ {
		for i := 0; i < size[k]; i++ {
			col[base[k]+i] = k
		}
	}
	out = bufio.NewWriterSize(os.Stdout, 1<<20)
	defer out.Flush()
	if mode == "tri" {
		F = 2*V - 4
		for k := 0; k < 3; k++ {
			target[k] = int8(V - 2)
		}
		var s State
		s.used = [3]int8{0, 0, 0}
		// root triangle a0 b0 c0, entered as a face on a fresh state
		s.nv = 0
		s.addTri(base[0], base[1], base[2]) // addTri marks c0 used; mark a0, b0 by hand
		s.used[0], s.used[1] = 1, 1
		s.nv = 3
		dfs(&s)
		fmt.Fprintf(os.Stderr, "tri %d,%d,%d: root abc nodes=%d leaves=%d\n", size[0], size[1], size[2], nodes, leaves)
		return
	}
	// quad mode: one quadrilateral face x1 y x2 z, x1,x2 in part X; (y,z) in parts (Y,Z), Y = Z allowed
	F = 2*V - 5
	for X := 0; X < 3; X++ {
		for Y := 0; Y < 3; Y++ {
			for Z := Y; Z < 3; Z++ {
				if Y == X || Z == X {
					continue
				}
				if size[X] < 2 || (Y == Z && size[Y] < 2) {
					continue
				}
				// pattern X Y X Y is listed once per unordered pair {X,Y}: keep X < Y
				if Y == Z && X > Y {
					continue
				}
				var s State
				x1, x2 := base[X], base[X]+1
				y := base[Y]
				z := base[Z]
				if Y == Z {
					z = base[Y] + 1
				}
				for k := 0; k < 3; k++ {
					target[k] = int8(V - 3)
				}
				if Y == Z {
					target[3-X-Y] = int8(V - 1)
				} else {
					target[Z] = int8(V - 2) // X-Y edges
					target[Y] = int8(V - 2) // X-Z edges
				}
				s.linkAdd(x1, z, y)
				s.linkAdd(y, x1, x2)
				s.linkAdd(x2, y, z)
				s.linkAdd(z, x2, x1)
				s.edgeAdd(x1, y)
				s.edgeAdd(y, x2)
				s.edgeAdd(x2, z)
				s.edgeAdd(z, x1)
				s.faces[0] = [4]int8{int8(x1), int8(y), int8(x2), int8(z)}
				s.nf = 1
				s.nv = 4
				s.used[X] += 2
				s.used[Y]++
				s.used[Z]++
				n0, l0 := nodes, leaves
				dfs(&s)
				fmt.Fprintf(os.Stderr, "quad %d,%d,%d: root X=%d Y=%d Z=%d nodes=%d leaves=%d\n", size[0], size[1], size[2], X, Y, Z, nodes-n0, leaves-l0)
			}
		}
	}
}
