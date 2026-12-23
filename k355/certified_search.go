// certified_search.go: certificate-checked search for two-sheet planar decompositions of K_{P,Q,R}.
//
// Design. The claim "no decomposition" is established without trusting any
// planarity algorithm: every pruned object (a base Z, a single S, a pair, a longer tuple) is pruned
// only after an explicit subdivision of K5 or K3,3 inside one of its two partial sheets has been
// produced and verified by verifyK (trusted, about 60 lines). The planarity routine is used only as
// an UNTRUSTED oracle that proposes the subgraph: if it wrongly says "non-planar", verifyK fails and
// the program panics; if it wrongly says "planar", the tuple survives and is reported as a candidate.
// So "candidates = 0" is sound whatever the oracle does.
//
// Trusted parts: orbit cover (BFS closure under generators over the full 2^(QR) bitmap), the tuple
// enumeration (singles, pairs, sorted tuples), sheets(), verifyK().
// Untrusted part: Planar/dmp/tarjan, copied from search_dmp.go (oracle only).
//
// Vertices: B = 0..Q-1, C = Q..Q+R-1, A = Q+R.. ; Z bit b*R+c = edge b-c in sheet 1.
// usage: certified_search Q R P [Lfile]
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"runtime"
	"strconv"
	"sync"
	"sync/atomic"
	"time"
)

const MAXV = 32

func tz(x uint32) int { return bits.TrailingZeros32(x) }

// =====================================================================================
// UNTRUSTED ORACLE (copied from search_dmp.go: tarjan, Planar, dmp)
// =====================================================================================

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

// =====================================================================================
// TRUSTED PART
// =====================================================================================

var Q, R, P int
var NW int
var FULLW uint32
var FULLZ uint32

// verifyK: K is a subgraph of H, and K (ignoring isolated vertices) is a subdivision of K5 or K3,3.
func verifyK(K, H *[MAXV]uint32, n int) bool {
	edges := 0
	var branch []int
	bmask := uint32(0)
	for v := 0; v < n; v++ {
		if K[v]&^H[v] != 0 {
			return false
		}
		if K[v]>>uint(v)&1 == 1 || K[v]>>uint(n) != 0 {
			return false
		}
		for x := K[v]; x != 0; x &= x - 1 {
			if K[tz(x)]>>uint(v)&1 == 0 {
				return false
			}
		}
		d := bits.OnesCount32(K[v])
		edges += d
		if d == 1 {
			return false
		}
		if d >= 3 {
			branch = append(branch, v)
			bmask |= 1 << uint(v)
		}
	}
	edges /= 2
	want := 0
	switch len(branch) {
	case 5:
		want = 4
	case 6:
		want = 3
	default:
		return false
	}
	for _, b := range branch {
		if bits.OnesCount32(K[b]) != want {
			return false
		}
	}
	var conn [MAXV]uint32
	traversed := 0
	for _, b := range branch {
		for x := K[b]; x != 0; x &= x - 1 {
			prev, cur, steps := b, tz(x), 1
			for bits.OnesCount32(K[cur]) == 2 {
				nx := tz(K[cur] &^ (1 << uint(prev)))
				prev, cur = cur, nx
				steps++
				if steps > n {
					return false
				}
			}
			if cur == b || conn[b]>>uint(cur)&1 == 1 {
				return false
			}
			conn[b] |= 1 << uint(cur)
			traversed += steps
		}
	}
	if traversed != 2*edges {
		return false
	}
	if len(branch) == 5 {
		for _, b := range branch {
			if conn[b] != bmask&^(1<<uint(b)) {
				return false
			}
		}
		return true
	}
	nb := conn[branch[0]]
	side := bmask &^ nb
	if bits.OnesCount32(nb) != 3 || bits.OnesCount32(side) != 3 || nb&^bmask != 0 {
		return false
	}
	for _, b := range branch {
		if side>>uint(b)&1 == 1 {
			if conn[b] != nb {
				return false
			}
		} else if conn[b] != side {
			return false
		}
	}
	return true
}

var nOracle, nCert uint64

// refute: true iff a verified Kuratowski subgraph of g exists (found through the oracle).
// false means only "the oracle says planar" (not trusted, the caller keeps the object alive).
func refute(g *[MAXV]uint32, n int, oc *uint64) bool {
	*oc++
	if Planar(n, g[:n]) {
		return false
	}
	K := *g
	for u := 0; u < n; u++ {
		for x := g[u] >> uint(u+1); x != 0; x &= x - 1 {
			v := u + 1 + tz(x)
			K[u] &^= 1 << uint(v)
			K[v] &^= 1 << uint(u)
			*oc++
			if Planar(n, K[:n]) {
				K[u] |= 1 << uint(v)
				K[v] |= 1 << uint(u)
			}
		}
	}
	if !verifyK(&K, g, n) {
		panic("oracle said non-planar but no Kuratowski subgraph was verified")
	}
	return true
}

func baseAdj(z uint32) (g [MAXV]uint32) {
	for b := 0; b < Q; b++ {
		for c := 0; c < R; c++ {
			if z>>uint(b*R+c)&1 == 1 {
				g[b] |= 1 << uint(Q+c)
				g[Q+c] |= 1 << uint(b)
			}
		}
	}
	return
}

// sheets of the partial colouring (z, tuple): sheet 1 = z plus a_t ~ S_t, sheet 2 = complement of z
// in K_{Q,R} plus a_t ~ (B u C) minus S_t.
func sheets(b1, b2 *[MAXV]uint32, tuple []uint32) (g1, g2 [MAXV]uint32, n int) {
	g1, g2 = *b1, *b2
	for t, S := range tuple {
		a := NW + t
		T := FULLW &^ S
		g1[a] = S
		g2[a] = T
		for x := S; x != 0; x &= x - 1 {
			g1[tz(x)] |= 1 << uint(a)
		}
		for x := T; x != 0; x &= x - 1 {
			g2[tz(x)] |= 1 << uint(a)
		}
	}
	n = NW + len(tuple)
	return
}

func deadTuple(b1, b2 *[MAXV]uint32, tuple []uint32, oc *uint64) bool {
	g1, g2, n := sheets(b1, b2, tuple)
	return refute(&g1, n, oc) || refute(&g2, n, oc)
}

// generators of the symmetry group acting on Z: adjacent row swaps, adjacent column swaps,
// transpose (only Q == R), complement.
func images(z uint32, out []uint32) []uint32 {
	out = out[:0]
	rm := uint32(1)<<uint(R) - 1
	for i := 0; i+1 < Q; i++ {
		a := z >> uint(i*R) & rm
		b := z >> uint((i+1)*R) & rm
		y := z &^ (rm << uint(i*R)) &^ (rm << uint((i+1)*R))
		y |= b<<uint(i*R) | a<<uint((i+1)*R)
		out = append(out, y)
	}
	for j := 0; j+1 < R; j++ {
		y := uint32(0)
		for i := 0; i < Q; i++ {
			row := z >> uint(i*R) & rm
			bj := row >> uint(j) & 1
			bk := row >> uint(j+1) & 1
			row = row&^(3<<uint(j)) | bk<<uint(j) | bj<<uint(j+1)
			y |= row << uint(i*R)
		}
		out = append(out, y)
	}
	if Q == R {
		y := uint32(0)
		for i := 0; i < Q; i++ {
			for j := 0; j < R; j++ {
				if z>>uint(i*R+j)&1 == 1 {
					y |= 1 << uint(j*R+i)
				}
			}
		}
		out = append(out, y)
	}
	out = append(out, z^FULLZ)
	return out
}

type repRes struct {
	surv       bool
	nL         int
	nPairs     int
	deepTests  uint64
	candTuples uint64
	candOrd    uint64
	wit        []uint32
	oracle     uint64
	certs      uint64
}

// selftest of verifyK: graphs it must accept and graphs it must reject.
func selftest() {
	mk := func(n int, es [][2]int) (g [MAXV]uint32) {
		for _, e := range es {
			g[e[0]] |= 1 << uint(e[1])
			g[e[1]] |= 1 << uint(e[0])
		}
		return
	}
	var k5, k33, prism, k5m, k4 [][2]int
	for i := 0; i < 5; i++ {
		for j := i + 1; j < 5; j++ {
			k5 = append(k5, [2]int{i, j})
			if !(i == 0 && j == 1) {
				k5m = append(k5m, [2]int{i, j})
			}
			if j < 4 {
				k4 = append(k4, [2]int{i, j})
			}
		}
	}
	for i := 0; i < 3; i++ {
		for j := 3; j < 6; j++ {
			k33 = append(k33, [2]int{i, j})
		}
	}
	prism = [][2]int{{0, 1}, {1, 2}, {2, 0}, {3, 4}, {4, 5}, {5, 3}, {0, 3}, {1, 4}, {2, 5}}
	// subdivided K5: edge 0-1 replaced by 0-5-6-1 ; subdivided K33: edge 0-3 replaced by 0-6-3
	k5s := append(append([][2]int{}, k5m...), [2]int{0, 5}, [2]int{5, 6}, [2]int{6, 1})
	var k33s [][2]int
	for _, e := range k33 {
		if !(e[0] == 0 && e[1] == 3) {
			k33s = append(k33s, e)
		}
	}
	k33s = append(k33s, [2]int{0, 6}, [2]int{6, 3})
	k33cyc := append(append([][2]int{}, k33...), [2]int{6, 7}, [2]int{7, 8}, [2]int{8, 6})
	k33pend := append(append([][2]int{}, k33...), [2]int{0, 6})
	k33plus := append(append([][2]int{}, k33...), [2]int{0, 1})
	// two branch vertices joined by two parallel subdivided paths (theta-like multigraph on 5 branch vertices)
	k5par := append(append([][2]int{}, k5m...), [2]int{0, 5}, [2]int{5, 2}) // 0-2 doubled, 0-1 missing
	type tc struct {
		name string
		n    int
		es   [][2]int
		want bool
	}
	cases := []tc{
		{"K5", 5, k5, true}, {"K33", 6, k33, true}, {"K5 subdivided", 7, k5s, true}, {"K33 subdivided", 7, k33s, true},
		{"K5 minus edge", 5, k5m, false}, {"K4", 4, k4, false}, {"prism", 6, prism, false},
		{"K33 + disjoint triangle", 9, k33cyc, false}, {"K33 + pendant", 7, k33pend, false},
		{"K33 + edge", 6, k33plus, false}, {"K5-e with doubled path", 6, k5par, false}, {"empty", 5, nil, false},
	}
	bad := 0
	for _, c := range cases {
		g := mk(c.n, c.es)
		got := verifyK(&g, &g, c.n)
		st := "ok"
		if got != c.want {
			st = "WRONG"
			bad++
		}
		fmt.Printf("selftest %-28s verifyK=%v want=%v %s\n", c.name, got, c.want, st)
	}
	// subgraph condition: K33 is not a subgraph of K33 minus an edge
	g := mk(6, k33)
	h := mk(6, k33[1:])
	if verifyK(&g, &h, 6) {
		fmt.Println("selftest subgraph condition WRONG")
		bad++
	} else {
		fmt.Println("selftest subgraph condition ok")
	}
	// refute on Petersen graph (non-planar) and on a planar grid
	pet := mk(10, [][2]int{{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}, {0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9}, {5, 7}, {7, 9}, {9, 6}, {6, 8}, {8, 5}})
	var oc uint64
	fmt.Printf("selftest refute(Petersen)=%v want=true; refute(prism)=", refute(&pet, 10, &oc))
	pr := mk(6, prism)
	fmt.Printf("%v want=false\n", refute(&pr, 6, &oc))
	fmt.Printf("selftest failures=%d\n", bad)
}

func fact(k int) uint64 {
	f := uint64(1)
	for i := 2; i <= k; i++ {
		f *= uint64(i)
	}
	return f
}

func main() {
	runtime.GOMAXPROCS(2)
	if os.Args[1] == "selftest" {
		selftest()
		return
	}
	Q, _ = strconv.Atoi(os.Args[1])
	R, _ = strconv.Atoi(os.Args[2])
	P, _ = strconv.Atoi(os.Args[3])
	lfile := ""
	if len(os.Args) > 4 {
		lfile = os.Args[4]
	}
	if Q*R > 25 || Q+R+P > 16 || P < 1 {
		panic("size")
	}
	NW = Q + R
	FULLW = uint32(1)<<uint(NW) - 1
	FULLZ = uint32(1)<<uint(Q*R) - 1
	start := time.Now()

	// ---- orbit cover: BFS closure under the generators over all 2^(QR) sets Z ----
	visited := make([]uint64, (int(FULLZ)+64)/64)
	var reps []uint32
	var osz []uint64
	var sum uint64
	var stack []uint32
	buf := make([]uint32, 0, 16)
	for z := uint32(0); ; z++ {
		if visited[z>>6]>>(z&63)&1 == 0 {
			visited[z>>6] |= 1 << (z & 63)
			stack = append(stack[:0], z)
			cnt := uint64(1)
			for len(stack) > 0 {
				x := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				buf = images(x, buf)
				for _, y := range buf {
					if y > FULLZ {
						panic("image out of range")
					}
					if visited[y>>6]>>(y&63)&1 == 0 {
						visited[y>>6] |= 1 << (y & 63)
						stack = append(stack, y)
						cnt++
					}
				}
			}
			reps = append(reps, z)
			osz = append(osz, cnt)
			sum += cnt
		}
		if z == FULLZ {
			break
		}
	}
	fmt.Printf("K_{%d,%d,%d}: base K_{%d,%d}, A-role size %d; orbits=%d, sum of orbit sizes=%d, 2^%d=%d [%v]\n",
		P, Q, R, Q, R, P, len(reps), sum, Q*R, uint64(1)<<uint(Q*R), time.Since(start))
	if sum != uint64(1)<<uint(Q*R) {
		panic("orbit sizes do not sum to 2^(QR)")
	}

	results := make([]repRes, len(reps))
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
				res := &results[idx]
				z := reps[idx]
				b1 := baseAdj(z)
				b2 := baseAdj(z ^ FULLZ)
				if deadTuple(&b1, &b2, nil, &res.oracle) {
					continue // base refuted by a verified certificate: every colouring with this Z is dead
				}
				res.surv = true
				var L []uint32
				for S := uint32(0); S <= FULLW; S++ {
					if !deadTuple(&b1, &b2, []uint32{S}, &res.oracle) {
						L = append(L, S)
					}
				}
				nL := len(L)
				res.nL = nL
				W := (nL + 63) / 64
				compat := make([][]uint64, nL)
				for i := range compat {
					compat[i] = make([]uint64, W)
				}
				if P >= 2 {
					for i := 0; i < nL; i++ {
						for j := i; j < nL; j++ {
							if !deadTuple(&b1, &b2, []uint32{L[i], L[j]}, &res.oracle) {
								compat[i][j>>6] |= 1 << uint(j&63)
								compat[j][i>>6] |= 1 << uint(i&63)
								res.nPairs++
							}
						}
					}
				}
				chosen := make([]int, P)
				tuple := make([]uint32, P)
				var rec func(k int)
				rec = func(k int) {
					if k == P {
						res.candTuples++
						w := fact(P)
						run := 1
						for i := 1; i <= P; i++ {
							if i < P && chosen[i] == chosen[i-1] {
								run++
							} else {
								w /= fact(run)
								run = 1
							}
						}
						res.candOrd += w
						if res.wit == nil {
							res.wit = append([]uint32(nil), tuple...)
						}
						return
					}
					lo := 0
					if k > 0 {
						lo = chosen[k-1]
					}
					for j := lo; j < nL; j++ {
						ok := true
						for t := 0; t < k; t++ { // pairwise: every earlier choice must be compatible with j
							if compat[chosen[t]][j>>6]>>uint(j&63)&1 == 0 {
								ok = false
								break
							}
						}
						if !ok {
							continue
						}
						chosen[k] = j
						tuple[k] = L[j]
						if k >= 2 {
							res.deepTests++
							if deadTuple(&b1, &b2, tuple[:k+1], &res.oracle) {
								continue
							}
						}
						rec(k + 1)
					}
				}
				rec(0)
			}
		}()
	}
	wg.Wait()

	nsurv, sumL, maxL, repsPair, repsCand := 0, 0, 0, 0, 0
	var pairs, deep, candT, total, oracle uint64
	var wit []uint32
	var witZ uint32
	for i := range reps {
		r := &results[i]
		oracle += r.oracle
		if r.surv {
			nsurv++
			sumL += r.nL
			if r.nL > maxL {
				maxL = r.nL
			}
		}
		if r.nPairs > 0 {
			repsPair++
		}
		if r.candTuples > 0 {
			repsCand++
		}
		pairs += uint64(r.nPairs)
		deep += r.deepTests
		candT += r.candTuples
		total += osz[i] * r.candOrd
		if wit == nil && r.wit != nil {
			wit = r.wit
			witZ = reps[i]
		}
	}
	fmt.Printf("bases not refuted=%d, sum|L|=%d, max|L|=%d, reps with an unrefuted pair=%d, unrefuted sorted pairs=%d, tuples of size>=3 tested=%d\n",
		nsurv, sumL, maxL, repsPair, pairs, deep)
	fmt.Printf("oracle calls=%d\n", oracle)
	fmt.Printf("UNREFUTED sorted %d-tuples (candidates)=%d in %d reps; orbit-weighted ordered count=%d [%v]\n",
		P, candT, repsCand, total, time.Since(start))
	if wit != nil {
		fmt.Printf("first candidate: Z=%d S=%v\n", witZ, wit)
	}
	if lfile != "" {
		f, _ := os.Create(lfile)
		bw := bufio.NewWriter(f)
		for i := range reps {
			if results[i].surv {
				fmt.Fprintf(bw, "%d %d %d %d %d\n", reps[i], osz[i], results[i].nL, results[i].nPairs, results[i].candTuples)
			}
		}
		bw.Flush()
		f.Close()
	}
}
