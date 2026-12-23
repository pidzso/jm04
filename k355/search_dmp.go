// search_dmp.go: biplanarity search for complete tripartite graphs K_{m,q,r}.
// Modes:
//   plan <file>          : planarity of graphs, one per line "n m u1 v1 ...", prints 0/1 per line
//   brute p q r          : count 2-colourings of E(K_{p,q,r}) with both colour classes planar (exhaustive)
//   search q r m [wit] [lfile] : orbit search, W=K_{q,r} (Z = W-edges in sheet 1), m vertices in the "A" role
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

const MAXV = 32

var stopFirst = os.Getenv("SEARCH_STOP_FIRST") == "1"
var foundAny int32

func tz(x uint32) int { return bits.TrailingZeros32(x) }

// ---------------- planarity ----------------

type tarjan struct {
	g     *[MAXV]uint32
	disc  [MAXV]int
	low   [MAXV]int
	stack [MAXV]int
	sp    int
	t     int
	blks  []uint32
}

func (s *tarjan) dfs(v, parent int) {
	s.t++
	s.disc[v] = s.t
	s.low[v] = s.t
	s.stack[s.sp] = v
	s.sp++
	for x := s.g[v]; x != 0; x &= x - 1 {
		w := tz(x)
		if s.disc[w] == 0 {
			s.dfs(w, v)
			if s.low[w] < s.low[v] {
				s.low[v] = s.low[w]
			}
			if s.low[w] >= s.disc[v] {
				blk := uint32(1) << uint(v)
				for {
					s.sp--
					y := s.stack[s.sp]
					blk |= 1 << uint(y)
					if y == w {
						break
					}
				}
				s.blks = append(s.blks, blk)
			}
		} else if w != parent && s.disc[w] < s.low[v] {
			s.low[v] = s.disc[w]
		}
	}
}

// Planar reports whether the simple graph with adjacency masks adjIn[0..n-1] is planar.
func Planar(n int, adjIn []uint32) bool {
	var adj [MAXV]uint32
	copy(adj[:], adjIn[:n])
	alive := uint32(0)
	for v := 0; v < n; v++ {
		if adj[v] != 0 {
			alive |= 1 << uint(v)
		}
	}
	for changed := true; changed; {
		changed = false
		for m := alive; m != 0; m &= m - 1 {
			v := tz(m)
			if alive&(1<<uint(v)) == 0 {
				continue
			}
			d := bits.OnesCount32(adj[v])
			if d <= 1 {
				for x := adj[v]; x != 0; x &= x - 1 {
					u := tz(x)
					adj[u] &^= 1 << uint(v)
					if adj[u] == 0 {
						alive &^= 1 << uint(u)
					}
				}
				adj[v] = 0
				alive &^= 1 << uint(v)
				changed = true
			} else if d == 2 {
				u := tz(adj[v])
				w := 31 - bits.LeadingZeros32(adj[v])
				adj[u] &^= 1 << uint(v)
				adj[w] &^= 1 << uint(v)
				adj[u] |= 1 << uint(w)
				adj[w] |= 1 << uint(u)
				adj[v] = 0
				alive &^= 1 << uint(v)
				changed = true
			}
		}
	}
	E := 0
	for m := alive; m != 0; m &= m - 1 {
		E += bits.OnesCount32(adj[tz(m)])
	}
	E /= 2
	V := bits.OnesCount32(alive)
	if E < 9 {
		return true
	}
	if E > 3*V-6 {
		return false
	}
	var s tarjan
	s.g = &adj
	for m := alive; m != 0; m &= m - 1 {
		v := tz(m)
		if s.disc[v] == 0 {
			s.dfs(v, -1)
		}
	}
	for _, b := range s.blks {
		nv := bits.OnesCount32(b)
		if nv < 5 {
			continue
		}
		ne := 0
		for m := b; m != 0; m &= m - 1 {
			ne += bits.OnesCount32(adj[tz(m)] & b)
		}
		ne /= 2
		if ne < 9 {
			continue
		}
		if ne > 3*nv-6 {
			return false
		}
		if !dmp(&adj, b) {
			return false
		}
	}
	return true
}

type face struct {
	vs   []int8
	mask uint32
}

// dmp: Demoucron-Malgrange-Pertuiset on the 2-connected induced subgraph on M.
func dmp(adj *[MAXV]uint32, M uint32) bool {
	var g [MAXV]uint32
	for m := M; m != 0; m &= m - 1 {
		v := tz(m)
		g[v] = adj[v] & M
	}
	u := tz(M)
	v := tz(g[u])
	var par [MAXV]int8
	vis := uint32(1) << uint(v)
	queue := []int{v}
	found := false
	for len(queue) > 0 && !found {
		x := queue[0]
		queue = queue[1:]
		for y := g[x]; y != 0; y &= y - 1 {
			w := tz(y)
			if x == v && w == u {
				continue
			}
			if vis&(1<<uint(w)) != 0 {
				continue
			}
			vis |= 1 << uint(w)
			par[w] = int8(x)
			if w == u {
				found = true
				break
			}
			queue = append(queue, w)
		}
	}
	if !found {
		panic("dmp: block not 2-connected")
	}
	cyc := []int8{}
	inH := uint32(0)
	for x := u; ; x = int(par[x]) {
		cyc = append(cyc, int8(x))
		inH |= 1 << uint(x)
		if x == v {
			break
		}
	}
	var H [MAXV]uint32
	for i := range cyc {
		a := cyc[i]
		b := cyc[(i+1)%len(cyc)]
		H[a] |= 1 << uint(b)
		H[b] |= 1 << uint(a)
	}
	c2 := make([]int8, len(cyc))
	copy(c2, cyc)
	faces := []face{{cyc, inH}, {c2, inH}}
	type frag struct {
		att   uint32
		chord bool
		a, b  int
		comp  uint32
	}
	for {
		var frags []frag
		for m := inH; m != 0; m &= m - 1 {
			x := tz(m)
			nb := g[x] & inH &^ H[x]
			for y := nb; y != 0; y &= y - 1 {
				w := tz(y)
				if w > x {
					frags = append(frags, frag{att: 1<<uint(x) | 1<<uint(w), chord: true, a: x, b: w})
				}
			}
		}
		rest := M &^ inH
		for rest != 0 {
			s := tz(rest)
			comp := uint32(1) << uint(s)
			frontier := comp
			for frontier != 0 {
				nf := uint32(0)
				for f := frontier; f != 0; f &= f - 1 {
					nf |= g[tz(f)]
				}
				nf &= M &^ inH &^ comp
				comp |= nf
				frontier = nf
			}
			rest &^= comp
			att := uint32(0)
			for c := comp; c != 0; c &= c - 1 {
				att |= g[tz(c)] & inH
			}
			frags = append(frags, frag{att: att, comp: comp})
		}
		if len(frags) == 0 {
			return true
		}
		best, bestFace := -1, -1
		for fi, fr := range frags {
			cnt, first := 0, -1
			for fj := range faces {
				if fr.att&^faces[fj].mask == 0 {
					cnt++
					if first < 0 {
						first = fj
					}
				}
			}
			if cnt == 0 {
				return false
			}
			if cnt == 1 {
				best, bestFace = fi, first
				break
			}
			if best < 0 {
				best, bestFace = fi, first
			}
		}
		fr := frags[best]
		var path []int8
		if fr.chord {
			path = []int8{int8(fr.a), int8(fr.b)}
		} else {
			uu := tz(fr.att)
			var pp [MAXV]int8
			seen := uint32(0)
			q := []int{}
			for c := g[uu] & fr.comp; c != 0; c &= c - 1 {
				x := tz(c)
				pp[x] = int8(uu)
				seen |= 1 << uint(x)
				q = append(q, x)
			}
			tx, tw := -1, -1
			for len(q) > 0 {
				x := q[0]
				q = q[1:]
				o := g[x] & inH &^ (1 << uint(uu))
				if o != 0 {
					tx, tw = x, tz(o)
					break
				}
				for c := g[x] & fr.comp &^ seen; c != 0; c &= c - 1 {
					y := tz(c)
					seen |= 1 << uint(y)
					pp[y] = int8(x)
					q = append(q, y)
				}
			}
			if tx < 0 {
				panic("dmp: fragment with one attachment")
			}
			rev := []int8{int8(tw)}
			for x := tx; x != uu; x = int(pp[x]) {
				rev = append(rev, int8(x))
			}
			rev = append(rev, int8(uu))
			for i := len(rev) - 1; i >= 0; i-- {
				path = append(path, rev[i])
			}
		}
		f := faces[bestFace]
		pu, pw := path[0], path[len(path)-1]
		i, j := -1, -1
		for k, x := range f.vs {
			if x == pu {
				i = k
			}
			if x == pw {
				j = k
			}
		}
		k := len(f.vs)
		interior := path[1 : len(path)-1]
		var f1, f2 []int8
		for t := i; ; t = (t + 1) % k {
			f1 = append(f1, f.vs[t])
			if t == j {
				break
			}
		}
		for t := len(interior) - 1; t >= 0; t-- {
			f1 = append(f1, interior[t])
		}
		for t := j; ; t = (t + 1) % k {
			f2 = append(f2, f.vs[t])
			if t == i {
				break
			}
		}
		f2 = append(f2, interior...)
		mk := func(vs []int8) uint32 {
			m := uint32(0)
			for _, x := range vs {
				m |= 1 << uint(x)
			}
			return m
		}
		faces[bestFace] = face{f1, mk(f1)}
		faces = append(faces, face{f2, mk(f2)})
		for t := 0; t+1 < len(path); t++ {
			a, b := path[t], path[t+1]
			H[a] |= 1 << uint(b)
			H[b] |= 1 << uint(a)
			inH |= 1<<uint(a) | 1<<uint(b)
		}
	}
}

// ---------------- plan mode ----------------

func planMode(fn string) {
	f, err := os.Open(fn)
	if err != nil {
		panic(err)
	}
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()
	for sc.Scan() {
		fs := strings.Fields(sc.Text())
		if len(fs) < 2 {
			continue
		}
		n, _ := strconv.Atoi(fs[0])
		m, _ := strconv.Atoi(fs[1])
		adj := make([]uint32, n)
		for e := 0; e < m; e++ {
			a, _ := strconv.Atoi(fs[2+2*e])
			b, _ := strconv.Atoi(fs[3+2*e])
			adj[a] |= 1 << uint(b)
			adj[b] |= 1 << uint(a)
		}
		if Planar(n, adj) {
			fmt.Fprintln(w, 1)
		} else {
			fmt.Fprintln(w, 0)
		}
	}
}

// ---------------- brute mode ----------------

func bruteMode(p, q, r int) {
	n := p + q + r
	part := make([]int, n)
	for v := 0; v < n; v++ {
		switch {
		case v < p:
			part[v] = 0
		case v < p+q:
			part[v] = 1
		default:
			part[v] = 2
		}
	}
	var eu, ev []int
	for a := 0; a < n; a++ {
		for b := a + 1; b < n; b++ {
			if part[a] != part[b] {
				eu = append(eu, a)
				ev = append(ev, b)
			}
		}
	}
	E := len(eu)
	total := uint64(1) << uint(E)
	var cnt uint64
	var wg sync.WaitGroup
	nt := 2
	start := time.Now()
	for t := 0; t < nt; t++ {
		wg.Add(1)
		go func(t int) {
			defer wg.Done()
			var local uint64
			a1 := make([]uint32, n)
			a2 := make([]uint32, n)
			for mask := uint64(t); mask < total; mask += uint64(nt) {
				for i := range a1 {
					a1[i] = 0
					a2[i] = 0
				}
				for e := 0; e < E; e++ {
					if mask>>uint(e)&1 == 1 {
						a1[eu[e]] |= 1 << uint(ev[e])
						a1[ev[e]] |= 1 << uint(eu[e])
					} else {
						a2[eu[e]] |= 1 << uint(ev[e])
						a2[ev[e]] |= 1 << uint(eu[e])
					}
				}
				if Planar(n, a1) && Planar(n, a2) {
					local++
				}
			}
			atomic.AddUint64(&cnt, local)
		}(t)
	}
	wg.Wait()
	fmt.Printf("brute K%d,%d,%d E=%d colourings=%d bothPlanar=%d time=%v\n", p, q, r, E, total, cnt, time.Since(start))
}

// ---------------- search mode ----------------

func perms(n int) [][]int {
	if n == 0 {
		return [][]int{{}}
	}
	var out [][]int
	for _, p := range perms(n - 1) {
		for pos := 0; pos <= n-1; pos++ {
			np := make([]int, 0, n)
			np = append(np, p[:pos]...)
			np = append(np, n-1)
			np = append(np, p[pos:]...)
			out = append(out, np)
		}
	}
	return out
}

func searchMode(q, r, m int, witFile, lFile string) {
	start := time.Now()
	nE := q * r
	full := uint32(1)<<uint(nE) - 1
	rowMask := uint32(1)<<uint(r) - 1
	pq := perms(q)
	pr := perms(r)
	// rowMap[s][row] = row with columns permuted by pr[s]
	rowMap := make([][]uint32, len(pr))
	for s, sg := range pr {
		rowMap[s] = make([]uint32, 1<<uint(r))
		for row := 0; row < 1<<uint(r); row++ {
			nr := uint32(0)
			for c := 0; c < r; c++ {
				if row>>uint(c)&1 == 1 {
					nr |= 1 << uint(sg[c])
				}
			}
			rowMap[s][row] = nr
		}
	}
	transpose := func(z uint32) uint32 { // only q==r
		t := uint32(0)
		for b := 0; b < q; b++ {
			for c := 0; c < r; c++ {
				if z>>uint(b*r+c)&1 == 1 {
					t |= 1 << uint(c*r+b)
				}
			}
		}
		return t
	}
	visited := make([]uint64, (int(full)+1+63)/64)
	var reps []uint32
	var osz []uint64
	var sum uint64
	rows := make([]uint32, q)
	for z := uint32(0); ; z++ {
		if visited[z>>6]>>(z&63)&1 == 0 {
			variants := []uint32{z, ^z & full}
			if q == r {
				variants = append(variants, transpose(z), transpose(^z&full))
			}
			cnt := uint64(0)
			for _, zz := range variants {
				for b := 0; b < q; b++ {
					rows[b] = zz >> uint(b*r) & rowMask
				}
				for _, pi := range pq {
					for s := range pr {
						nz := uint32(0)
						for b := 0; b < q; b++ {
							nz |= rowMap[s][rows[b]] << uint(pi[b]*r)
						}
						if visited[nz>>6]>>(nz&63)&1 == 0 {
							visited[nz>>6] |= 1 << (nz & 63)
							cnt++
						}
					}
				}
			}
			reps = append(reps, z)
			osz = append(osz, cnt)
			sum += cnt
		}
		if z == full {
			break
		}
	}
	fmt.Printf("K%d,%d,%d: W=K%d,%d, Z-orbits=%d, sum of orbit sizes=%d (2^%d=%d) [%v]\n", m, q, r, q, r, len(reps), sum, nE, uint64(1)<<uint(nE), time.Since(start))

	nW := q + r
	n := nW + m
	fullW := uint32(1)<<uint(nW) - 1
	fact := func(k int) uint64 {
		f := uint64(1)
		for i := 2; i <= k; i++ {
			f *= uint64(i)
		}
		return f
	}
	type res struct {
		surv    bool
		nL      int
		tuples  uint64
		ordered uint64
		wit     []uint32
	}
	results := make([]res, len(reps))
	var next int64 = -1
	var wg sync.WaitGroup
	for t := 0; t < 2; t++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				idx := int(atomic.AddInt64(&next, 1))
				if idx >= len(reps) {
					return
				}
				z := reps[idx]
				var b1, b2 [MAXV]uint32
				for b := 0; b < q; b++ {
					for c := 0; c < r; c++ {
						u, v := b, q+c
						if z>>uint(b*r+c)&1 == 1 {
							b1[u] |= 1 << uint(v)
							b1[v] |= 1 << uint(u)
						} else {
							b2[u] |= 1 << uint(v)
							b2[v] |= 1 << uint(u)
						}
					}
				}
				if !Planar(n, b1[:n]) || !Planar(n, b2[:n]) {
					continue
				}
				results[idx].surv = true
				// sheets with A-vertices nW.. attached to S (sheet1) and complement (sheet2)
				var g1, g2 [MAXV]uint32
				set := func(k int, S uint32) { // attach A-vertex k
					a := nW + k
					g1[a] = S
					g2[a] = ^S & fullW
					for v := 0; v < nW; v++ {
						g1[v] &^= 1 << uint(a)
						g2[v] &^= 1 << uint(a)
						if S>>uint(v)&1 == 1 {
							g1[v] |= 1 << uint(a)
						} else {
							g2[v] |= 1 << uint(a)
						}
					}
				}
				clearA := func() {
					g1, g2 = b1, b2
				}
				ok := func() bool { return Planar(n, g1[:n]) && Planar(n, g2[:n]) }
				var L []uint32
				for S := uint32(0); S <= fullW; S++ {
					clearA()
					set(0, S)
					if ok() {
						L = append(L, S)
					}
				}
				nL := len(L)
				results[idx].nL = nL
				W := (nL + 63) / 64
				compat := make([][]uint64, nL)
				for i := 0; i < nL; i++ {
					compat[i] = make([]uint64, W)
				}
				for i := 0; i < nL; i++ {
					for j := i; j < nL; j++ {
						clearA()
						set(0, L[i])
						set(1, L[j])
						if m < 2 || ok() {
							compat[i][j>>6] |= 1 << uint(j&63)
							compat[j][i>>6] |= 1 << uint(i&63)
						}
					}
				}
				chosen := make([]int, m)
				var tuples, ordered uint64
				var wit []uint32
				var rec func(k, startIdx int, cand []uint64)
				rec = func(k, startIdx int, cand []uint64) {
					if k == m {
						tuples++
						mult := fact(m)
						run := 1
						for i := 1; i <= m; i++ {
							if i < m && chosen[i] == chosen[i-1] {
								run++
							} else {
								mult /= fact(run)
								run = 1
							}
						}
						ordered += mult
						atomic.StoreInt32(&foundAny, 1)
						if wit == nil {
							wit = make([]uint32, m)
							for i := 0; i < m; i++ {
								wit[i] = L[chosen[i]]
							}
						}
						return
					}
					for j := startIdx; j < nL; j++ {
						if stopFirst && atomic.LoadInt32(&foundAny) != 0 {
							return
						}
						if cand[j>>6]>>uint(j&63)&1 == 0 {
							continue
						}
						chosen[k] = j
						if k >= 2 {
							clearA()
							for i := 0; i <= k; i++ {
								set(i, L[chosen[i]])
							}
							if !ok() {
								continue
							}
						}
						nc := make([]uint64, W)
						if k >= 1 || m == 1 {
							for w := range nc {
								nc[w] = cand[w] & compat[j][w]
							}
						} else {
							for w := range nc {
								nc[w] = compat[j][w]
							}
						}
						rec(k+1, j, nc)
					}
				}
				all := make([]uint64, W)
				for j := 0; j < nL; j++ {
					all[j>>6] |= 1 << uint(j&63)
				}
				if m >= 1 {
					rec(0, 0, all)
				}
				results[idx].tuples = tuples
				results[idx].ordered = ordered
				results[idx].wit = wit
			}
		}()
	}
	wg.Wait()
	nsurv := 0
	var totalOrdered uint64
	var nTuples uint64
	var witZ uint32
	var wit []uint32
	maxL, sumL := 0, 0
	repsWithSol := 0
	for i := range reps {
		if results[i].surv {
			nsurv++
			sumL += results[i].nL
			if results[i].nL > maxL {
				maxL = results[i].nL
			}
		}
		if results[i].tuples > 0 {
			repsWithSol++
		}
		nTuples += results[i].tuples
		totalOrdered += osz[i] * results[i].ordered
		if wit == nil && results[i].wit != nil {
			wit = results[i].wit
			witZ = reps[i]
		}
	}
	fmt.Printf("survivors (Z and complement planar)=%d, sum|L|=%d, max|L|=%d\n", nsurv, sumL, maxL)
	fmt.Printf("reps with a solution=%d, sorted tuples=%d, orbit-weighted ordered colourings=%d [%v]\n", repsWithSol, nTuples, totalOrdered, time.Since(start))
	if lFile != "" {
		f, _ := os.Create(lFile)
		bw := bufio.NewWriter(f)
		for i := range reps {
			if results[i].surv {
				fmt.Fprintf(bw, "%d %d %d %d\n", reps[i], osz[i], results[i].nL, results[i].tuples)
			}
		}
		bw.Flush()
		f.Close()
	}
	if witFile != "" && wit != nil {
		// write both sheets as edge lists; vertices: 0..q-1 = part Q, q..q+r-1 = part R, q+r.. = A-role part
		f, _ := os.Create(witFile)
		bw := bufio.NewWriter(f)
		var e1, e2 []string
		for b := 0; b < q; b++ {
			for c := 0; c < r; c++ {
				s := fmt.Sprintf("%d-%d", b, q+c)
				if witZ>>uint(b*r+c)&1 == 1 {
					e1 = append(e1, s)
				} else {
					e2 = append(e2, s)
				}
			}
		}
		for k := 0; k < m; k++ {
			for v := 0; v < nW; v++ {
				s := fmt.Sprintf("%d-%d", v, nW+k)
				if wit[k]>>uint(v)&1 == 1 {
					e1 = append(e1, s)
				} else {
					e2 = append(e2, s)
				}
			}
		}
		fmt.Fprintf(bw, "%d %d %d\n", m, q, r)
		fmt.Fprintln(bw, strings.Join(e1, " "))
		fmt.Fprintln(bw, strings.Join(e2, " "))
		bw.Flush()
		f.Close()
		fmt.Printf("witness written to %s\n", witFile)
	}
}

func main() {
	runtime.GOMAXPROCS(2)
	switch os.Args[1] {
	case "plan":
		planMode(os.Args[2])
	case "brute":
		p, _ := strconv.Atoi(os.Args[2])
		q, _ := strconv.Atoi(os.Args[3])
		r, _ := strconv.Atoi(os.Args[4])
		bruteMode(p, q, r)
	case "search":
		q, _ := strconv.Atoi(os.Args[2])
		r, _ := strconv.Atoi(os.Args[3])
		m, _ := strconv.Atoi(os.Args[4])
		wf, lf := "", ""
		if len(os.Args) > 5 {
			wf = os.Args[5]
		}
		if len(os.Args) > 6 {
			lf = os.Args[6]
		}
		searchMode(q, r, m, wf, lf)
	}
}
