// search_lr.go: exhaustive biplanarity decision for complete tripartite graphs K_{p,m,n}.
//
// Model. Vertices: B = 0..m-1, C = m..m+n-1, A = m+n..m+n+p-1. A two-sheet decomposition is
// (Z, S_0..S_{p-1}) where Z is the set of B-C edges in sheet 1 (sheet 2 gets the rest) and S_k is the
// neighbourhood of a_k in sheet 1 inside B u C (sheet 2 gets the complement). Every 2-colouring of
// E(K_{p,m,n}) is exactly one such tuple.
// Reduction. Z runs over orbit representatives under S_m x S_n (x B<->C swap if m=n) x (sheet swap =
// complement of Z). A-tuples are taken nondecreasing (A vertices are interchangeable) and weighted by
// the number of distinct orderings. Pruning uses only "a subgraph of a planar graph is planar".
//
// Modes:
//   ptest                     read graphs "n m u1 v1 ... " per line from stdin, print 0/1 per line
//   brute p m n               count ordered decompositions by trying all 2^E colourings
//   orbits m n                list Z orbit reps and check sum of orbit sizes = 2^(mn)
//   search p m n MODE [from to] MODE=count|exists; reps in [from,to) (indices among planar-filtered reps)
package main

import (
	"fmt"
	"math/bits"
	"os"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"bufio"
	"time"
)

const MAXV = 16
const NONE = -1

// ---------------- LR planarity test (Brandes; port of the test part of networkx LRPlanarity) ----------

type interval struct{ low, high int }
type cpair struct{ L, R interval }

func (I interval) empty() bool { return I.low == NONE && I.high == NONE }

type lrState struct {
	n        int
	adj      [MAXV]uint32
	height   [MAXV]int
	parentE  [MAXV]int
	lowpt    [256]int
	lowpt2   [256]int
	nest     [256]int
	oriented [256]bool
	out      [MAXV][MAXV]int
	outLen   [MAXV]int
	ref      [256]int
	lowptE   [256]int
	stackBot [256]int
	S        []cpair
}

var st lrState

func (s *lrState) lp(e int) int {
	if e == NONE {
		panic("lowpt of NONE")
	}
	return s.lowpt[e]
}

func (s *lrState) setref(k, v int) {
	if k != NONE {
		s.ref[k] = v
	}
}

func (s *lrState) conflicting(I interval, b int) bool {
	return !I.empty() && s.lp(I.high) > s.lp(b)
}

func (s *lrState) lowest(P cpair) int {
	if P.L.empty() {
		return s.lp(P.R.low)
	}
	if P.R.empty() {
		return s.lp(P.L.low)
	}
	a, b := s.lp(P.L.low), s.lp(P.R.low)
	if a < b {
		return a
	}
	return b
}

func imin(a, b int) int {
	if a < b {
		return a
	}
	return b
}

func (s *lrState) orient(v int) {
	e := s.parentE[v]
	nb := s.adj[v]
	for nb != 0 {
		w := bits.TrailingZeros32(nb)
		nb &= nb - 1
		if s.oriented[v*16+w] || s.oriented[w*16+v] {
			continue
		}
		vw := v*16 + w
		s.oriented[vw] = true
		s.out[v][s.outLen[v]] = w
		s.outLen[v]++
		s.lowpt[vw] = s.height[v]
		s.lowpt2[vw] = s.height[v]
		if s.height[w] == -1 {
			s.parentE[w] = vw
			s.height[w] = s.height[v] + 1
			s.orient(w)
		} else {
			s.lowpt[vw] = s.height[w]
		}
		s.nest[vw] = 2 * s.lowpt[vw]
		if s.lowpt2[vw] < s.height[v] {
			s.nest[vw]++
		}
		if e != NONE {
			if s.lowpt[vw] < s.lowpt[e] {
				s.lowpt2[e] = imin(s.lowpt[e], s.lowpt2[vw])
				s.lowpt[e] = s.lowpt[vw]
			} else if s.lowpt[vw] > s.lowpt[e] {
				s.lowpt2[e] = imin(s.lowpt2[e], s.lowpt[vw])
			} else {
				s.lowpt2[e] = imin(s.lowpt2[e], s.lowpt2[vw])
			}
		}
	}
}

func (s *lrState) pop() cpair {
	P := s.S[len(s.S)-1]
	s.S = s.S[:len(s.S)-1]
	return P
}

func (s *lrState) addConstraints(ei, e int) bool {
	P := cpair{interval{NONE, NONE}, interval{NONE, NONE}}
	for {
		Q := s.pop()
		if !Q.L.empty() {
			Q.L, Q.R = Q.R, Q.L
		}
		if !Q.L.empty() {
			return false
		}
		if s.lp(Q.R.low) > s.lp(e) {
			if P.R.empty() {
				P.R = Q.R
			} else {
				s.setref(P.R.low, Q.R.high)
			}
			P.R.low = Q.R.low
		} else {
			s.setref(Q.R.low, s.lowptE[e])
		}
		if len(s.S) == s.stackBot[ei] {
			break
		}
	}
	for len(s.S) > 0 {
		T := s.S[len(s.S)-1]
		if !(s.conflicting(T.L, ei) || s.conflicting(T.R, ei)) {
			break
		}
		Q := s.pop()
		if s.conflicting(Q.R, ei) {
			Q.L, Q.R = Q.R, Q.L
		}
		if s.conflicting(Q.R, ei) {
			return false
		}
		s.setref(P.R.low, Q.R.high)
		if Q.R.low != NONE {
			P.R.low = Q.R.low
		}
		if P.L.empty() {
			P.L = Q.L
		} else {
			s.setref(P.L.low, Q.L.high)
		}
		P.L.low = Q.L.low
	}
	if !(P.L.empty() && P.R.empty()) {
		s.S = append(s.S, P)
	}
	return true
}

func (s *lrState) removeBackEdges(e int) {
	u := e >> 4
	for len(s.S) > 0 && s.lowest(s.S[len(s.S)-1]) == s.height[u] {
		s.pop()
	}
	if len(s.S) > 0 {
		P := s.pop()
		for P.L.high != NONE && (P.L.high&15) == u {
			P.L.high = s.ref[P.L.high]
		}
		if P.L.high == NONE && P.L.low != NONE {
			s.setref(P.L.low, P.R.low)
			P.L.low = NONE
		}
		for P.R.high != NONE && (P.R.high&15) == u {
			P.R.high = s.ref[P.R.high]
		}
		if P.R.high == NONE && P.R.low != NONE {
			s.setref(P.R.low, P.L.low)
			P.R.low = NONE
		}
		s.S = append(s.S, P)
	}
	if s.lp(e) < s.height[u] {
		T := s.S[len(s.S)-1]
		hl, hr := T.L.high, T.R.high
		if hl != NONE && (hr == NONE || s.lp(hl) > s.lp(hr)) {
			s.ref[e] = hl
		} else {
			s.ref[e] = hr
		}
	}
}

func (s *lrState) test(v int) bool {
	e := s.parentE[v]
	for idx := 0; idx < s.outLen[v]; idx++ {
		w := s.out[v][idx]
		ei := v*16 + w
		s.stackBot[ei] = len(s.S)
		if ei == s.parentE[w] {
			if !s.test(w) {
				return false
			}
		} else {
			s.lowptE[ei] = ei
			s.S = append(s.S, cpair{interval{NONE, NONE}, interval{ei, ei}})
		}
		if s.lowpt[ei] < s.height[v] {
			if idx == 0 {
				s.lowptE[e] = s.lowptE[ei]
			} else if !s.addConstraints(ei, e) {
				return false
			}
		}
	}
	if e != NONE {
		s.removeBackEdges(e)
	}
	return true
}

var nTests int64
var useDMP = os.Getenv("SEARCH_PLANAR") == "dmp"

// isPlanar dispatches to the LR test (default) or to the independent DMP test (SEARCH_PLANAR=dmp).
func isPlanar(n int, adj *[MAXV]uint32) bool {
	nTests++
	if useDMP {
		return isPlanarDMP(n, adj)
	}
	return isPlanarLR(n, adj)
}

// ---------------- second, independent planarity test: Demoucron-Malgrange-Pertuiset ----------------
// Split into biconnected blocks (Tarjan, edge stack); each block with >= 3 vertices is embedded by path
// addition: start from a cycle; repeatedly compute the fragments (bridges) of G relative to the embedded
// subgraph H and their admissible faces (faces containing all attachment vertices); none -> non-planar;
// a fragment with exactly one admissible face is embedded first, otherwise any fragment in any admissible
// face; a path of the fragment between two attachments splits the face.

func isPlanarDMP(n int, adj *[MAXV]uint32) bool {
	m := 0
	for v := 0; v < n; v++ {
		m += bits.OnesCount32(adj[v])
	}
	m /= 2
	if n > 2 && m > 3*n-6 {
		return false
	}
	// blocks
	var disc, low [MAXV]int
	for v := 0; v < n; v++ {
		disc[v] = -1
	}
	timer := 0
	type edge struct{ u, v int }
	var estack []edge
	ok := true
	var dfs func(u, parent int)
	dfs = func(u, parent int) {
		disc[u] = timer
		low[u] = timer
		timer++
		for nb := adj[u]; nb != 0; nb &= nb - 1 {
			v := bits.TrailingZeros32(nb)
			if !ok {
				return
			}
			if disc[v] == -1 {
				estack = append(estack, edge{u, v})
				dfs(v, u)
				if low[v] < low[u] {
					low[u] = low[v]
				}
				if low[v] >= disc[u] { // pop a block
					var badj [MAXV]uint32
					for {
						e := estack[len(estack)-1]
						estack = estack[:len(estack)-1]
						badj[e.u] |= 1 << uint(e.v)
						badj[e.v] |= 1 << uint(e.u)
						if e.u == u && e.v == v {
							break
						}
					}
					if !dmpBlock(&badj) {
						ok = false
					}
				}
			} else if v != parent && disc[v] < disc[u] {
				estack = append(estack, edge{u, v})
				if disc[v] < low[u] {
					low[u] = disc[v]
				}
			}
		}
	}
	for v := 0; v < n && ok; v++ {
		if disc[v] == -1 {
			dfs(v, -1)
		}
	}
	return ok
}

func dmpBlock(g *[MAXV]uint32) bool {
	var vs uint32
	ne := 0
	for v := 0; v < MAXV; v++ {
		if g[v] != 0 {
			vs |= 1 << uint(v)
			ne += bits.OnesCount32(g[v])
		}
	}
	ne /= 2
	nv := bits.OnesCount32(vs)
	if nv < 3 {
		return true
	}
	if ne > 3*nv-6 {
		return false
	}
	// initial cycle: edge (u,w) plus a shortest w-u path avoiding that edge
	u := bits.TrailingZeros32(vs)
	w := bits.TrailingZeros32(g[u])
	cyc := bfsPath(g, w, 1<<uint(u), vs, u, w)
	if cyc == nil {
		panic("block without cycle")
	}
	// cyc runs w ... u
	var hadj [MAXV]uint32
	var hv uint32
	for i := 0; i < len(cyc); i++ {
		a, b := cyc[i], cyc[(i+1)%len(cyc)]
		hadj[a] |= 1 << uint(b)
		hadj[b] |= 1 << uint(a)
		hv |= 1 << uint(a)
	}
	faces := [][]int{append([]int(nil), cyc...), append([]int(nil), cyc...)}
	faceSet := func(f []int) uint32 {
		var s uint32
		for _, x := range f {
			s |= 1 << uint(x)
		}
		return s
	}
	for {
		// done?
		same := true
		for v := 0; v < MAXV; v++ {
			if hadj[v] != g[v] {
				same = false
				break
			}
		}
		if same {
			return true
		}
		// fragments
		type frag struct {
			att  uint32
			comp uint32 // vertices not in H (0 for a single-edge fragment)
			eu   int
			ev   int
		}
		var frags []frag
		for a := 0; a < MAXV; a++ {
			if hv>>uint(a)&1 == 0 {
				continue
			}
			miss := g[a] &^ hadj[a] & hv
			for t := miss; t != 0; t &= t - 1 {
				b := bits.TrailingZeros32(t)
				if b > a {
					frags = append(frags, frag{att: 1<<uint(a) | 1<<uint(b), eu: a, ev: b})
				}
			}
		}
		rest := vs &^ hv
		for rest != 0 {
			s := bits.TrailingZeros32(rest)
			comp := uint32(1) << uint(s)
			for {
				nc := comp
				for t := comp; t != 0; t &= t - 1 {
					nc |= g[bits.TrailingZeros32(t)] &^ hv
				}
				if nc == comp {
					break
				}
				comp = nc
			}
			var att uint32
			for t := comp; t != 0; t &= t - 1 {
				att |= g[bits.TrailingZeros32(t)] & hv
			}
			frags = append(frags, frag{att: att, comp: comp, eu: -1})
			rest &^= comp
		}
		// admissible faces
		chosen, chosenFace := -1, -1
		for fi, fr := range frags {
			cnt, first := 0, -1
			for k, f := range faces {
				if faceSet(f)&fr.att == fr.att {
					cnt++
					if first < 0 {
						first = k
					}
				}
			}
			if cnt == 0 {
				return false
			}
			if cnt == 1 {
				chosen, chosenFace = fi, first
				break
			}
			if chosen < 0 {
				chosen, chosenFace = fi, first
			}
		}
		fr := frags[chosen]
		var path []int // a1, interior..., a2
		if fr.eu >= 0 {
			path = []int{fr.eu, fr.ev}
		} else {
			if bits.OnesCount32(fr.att) < 2 {
				panic("fragment with < 2 attachments in a block")
			}
			a1 := bits.TrailingZeros32(fr.att)
			a2 := bits.TrailingZeros32(fr.att &^ (1 << uint(a1)))
			// path a1 -> comp ... -> a2 through comp only
			path = bfsPath(g, a1, 0, fr.comp, a2, a2)
			if path == nil {
				panic("no path through fragment")
			}
		}
		for i := 0; i+1 < len(path); i++ {
			a, b := path[i], path[i+1]
			hadj[a] |= 1 << uint(b)
			hadj[b] |= 1 << uint(a)
			hv |= 1<<uint(a) | 1<<uint(b)
		}
		f := faces[chosenFace]
		L := len(f)
		a1, a2 := path[0], path[len(path)-1]
		i, j := -1, -1
		for k, x := range f {
			if x == a1 {
				i = k
			}
			if x == a2 {
				j = k
			}
		}
		var f1, f2 []int
		for k := i; ; k = (k + 1) % L { // seg a1 .. a2
			f1 = append(f1, f[k])
			if k == j {
				break
			}
		}
		for k := len(path) - 2; k >= 1; k-- {
			f1 = append(f1, path[k])
		}
		for k := j; ; k = (k + 1) % L { // seg a2 .. a1
			f2 = append(f2, f[k])
			if k == i {
				break
			}
		}
		for k := 1; k <= len(path)-2; k++ {
			f2 = append(f2, path[k])
		}
		faces[chosenFace] = f1
		faces = append(faces, f2)
	}
}

// bfsPath: shortest path from src to dst; intermediate vertices must lie in allowed; the direct edge
// src-dst is forbidden when forbidSrcDst >= 0 (then it names dst and the edge must not be used).
// first step may not go to vertices in avoidFirst. Returns [src, ..., dst] or nil.
func bfsPath(g *[MAXV]uint32, src int, avoidFirst uint32, allowed uint32, dst int, forbidSrcDst int) []int {
	var prev [MAXV]int
	for k := range prev {
		prev[k] = -2
	}
	prev[src] = -1
	q := []int{src}
	for len(q) > 0 {
		x := q[0]
		q = q[1:]
		for t := g[x]; t != 0; t &= t - 1 {
			y := bits.TrailingZeros32(t)
			if prev[y] != -2 {
				continue
			}
			if x == src && avoidFirst>>uint(y)&1 == 1 {
				continue
			}
			if y == dst {
				if forbidSrcDst >= 0 && x == src {
					continue
				}
				prev[y] = x
				var p []int
				for z := y; z != -1; z = prev[z] {
					p = append([]int{z}, p...)
				}
				return p
			}
			if allowed>>uint(y)&1 == 0 {
				continue
			}
			prev[y] = x
			q = append(q, y)
		}
	}
	return nil
}

// isPlanarLR: graph on vertices 0..n-1, adjacency bitmasks (symmetric, no loops).
func isPlanarLR(n int, adj *[MAXV]uint32) bool {
	m := 0
	for v := 0; v < n; v++ {
		m += bits.OnesCount32(adj[v])
	}
	m /= 2
	if n > 2 && m > 3*n-6 {
		return false
	}
	s := &st
	s.n = n
	for v := 0; v < n; v++ {
		s.adj[v] = adj[v]
		s.height[v] = -1
		s.parentE[v] = NONE
		s.outLen[v] = 0
	}
	for i := 0; i < 256; i++ {
		s.oriented[i] = false
		s.ref[i] = NONE
		s.lowptE[i] = NONE
	}
	s.S = s.S[:0]
	var roots [MAXV]int
	nr := 0
	for v := 0; v < n; v++ {
		if s.height[v] == -1 {
			s.height[v] = 0
			roots[nr] = v
			nr++
			s.orient(v)
		}
	}
	for v := 0; v < n; v++ { // stable insertion sort by nesting depth
		o := s.out[v][:s.outLen[v]]
		for i := 1; i < len(o); i++ {
			x := o[i]
			k := s.nest[v*16+x]
			j := i - 1
			for j >= 0 && s.nest[v*16+o[j]] > k {
				o[j+1] = o[j]
				j--
			}
			o[j+1] = x
		}
	}
	for r := 0; r < nr; r++ {
		if !s.test(roots[r]) {
			return false
		}
	}
	return true
}

// ---------------- problem setup ----------------

var P, M, N int // |A|, |B|, |C|
var NV int      // M+N
var FULL uint32 // (1<<NV)-1

func baseFromZ(z uint32) [MAXV]uint32 {
	var adj [MAXV]uint32
	for i := 0; i < M; i++ {
		for j := 0; j < N; j++ {
			if z>>(uint(i*N+j))&1 == 1 {
				adj[i] |= 1 << uint(M+j)
				adj[M+j] |= 1 << uint(i)
			}
		}
	}
	return adj
}

// planarWith: base graph on B u C plus A vertices with the given neighbourhoods.
func planarWith(base *[MAXV]uint32, Ss []uint32) bool {
	adj := *base
	for k, S := range Ss {
		a := NV + k
		adj[a] = S
		for t := S; t != 0; t &= t - 1 {
			v := bits.TrailingZeros32(t)
			adj[v] |= 1 << uint(a)
		}
	}
	return isPlanar(NV+len(Ss), &adj)
}

// ---------------- permutations and Z orbits ----------------

func perms(k int) [][]int {
	var res [][]int
	p := make([]int, k)
	for i := range p {
		p[i] = i
	}
	var rec func(i int)
	rec = func(i int) {
		if i == k {
			q := make([]int, k)
			copy(q, p)
			res = append(res, q)
			return
		}
		for j := i; j < k; j++ {
			p[i], p[j] = p[j], p[i]
			rec(i + 1)
			p[i], p[j] = p[j], p[i]
		}
	}
	rec(0)
	return res
}

func rowsOf(z uint32, m, n int) []uint32 {
	r := make([]uint32, m)
	for i := 0; i < m; i++ {
		r[i] = (z >> uint(i*n)) & ((1 << uint(n)) - 1)
	}
	return r
}

func fromRows(r []uint32, n int) uint32 {
	var z uint32
	for i, x := range r {
		z |= x << uint(i*n)
	}
	return z
}

func transpose(z uint32, m, n int) uint32 { // m x n -> n x m
	var t uint32
	for i := 0; i < m; i++ {
		for j := 0; j < n; j++ {
			if z>>uint(i*n+j)&1 == 1 {
				t |= 1 << uint(j*m+i)
			}
		}
	}
	return t
}

func permRow(x uint32, sigma []int) uint32 {
	var y uint32
	for j := 0; j < len(sigma); j++ {
		if x>>uint(j)&1 == 1 {
			y |= 1 << uint(sigma[j])
		}
	}
	return y
}

// sortedKey: sort rows ascending, encode with row 0 in the low bits.
func sortedKey(r []uint32, n int) uint64 {
	q := make([]uint32, len(r))
	copy(q, r)
	sort.Slice(q, func(a, b int) bool { return q[a] < q[b] })
	var k uint64
	for i, x := range q {
		k |= uint64(x) << uint(i*n)
	}
	return k
}

type orbitRep struct {
	z     uint32
	orbit uint64
}

// enumerate Z orbit representatives (m x n, square case includes transpose), with orbit sizes.
func zOrbits(m, n int) []orbitRep {
	full := uint32((uint64(1) << uint(m*n)) - 1)
	rowFull := uint32((1 << uint(n)) - 1)
	colPerms := perms(n)
	rowPerms := perms(m)
	// precompute column permutation tables
	tab := make([][]uint32, len(colPerms))
	for s, sg := range colPerms {
		tab[s] = make([]uint32, 1<<uint(n))
		for x := uint32(0); x <= rowFull; x++ {
			tab[s][x] = permRow(x, sg)
		}
	}
	canon := func(z uint32) uint64 {
		best := ^uint64(0)
		cands := []uint32{z, z ^ full}
		if m == n {
			t := transpose(z, m, n)
			cands = append(cands, t, t^full)
		}
		buf := make([]uint32, m)
		for _, c := range cands {
			r := rowsOf(c, m, n)
			for s := range colPerms {
				for i := 0; i < m; i++ {
					buf[i] = tab[s][r[i]]
				}
				k := sortedKey(buf, n)
				if k < best {
					best = k
				}
			}
		}
		return best
	}
	groupSize := uint64(len(rowPerms) * len(colPerms) * 2)
	if m == n {
		groupSize *= 2
	}
	var reps []orbitRep
	r := make([]uint32, m)
	var rec func(i int, lo uint32)
	rec = func(i int, lo uint32) {
		if i == m {
			z := fromRows(r, n)
			k := sortedKey(r, n)
			if k == canon(z) {
				// stabilizer size
				var stab uint64
				cands := []uint32{z, z ^ full}
				if m == n {
					t := transpose(z, m, n)
					cands = append(cands, t, t^full)
				}
				for _, c := range cands {
					cr := rowsOf(c, m, n)
					for s := range colPerms {
						for _, pi := range rowPerms {
							var img uint32
							for ii := 0; ii < m; ii++ {
								img |= tab[s][cr[ii]] << uint(pi[ii]*n)
							}
							if img == z {
								stab++
							}
						}
					}
				}
				reps = append(reps, orbitRep{z, groupSize / stab})
			}
			return
		}
		for x := lo; x <= rowFull; x++ {
			r[i] = x
			rec(i+1, x)
		}
	}
	rec(0, 0)
	return reps
}

// ---------------- search over A tuples for one Z ----------------

type zResult struct {
	nL, nPairs int
	count      uint64 // ordered A-tuples (weighted)
	witness    []uint32
}

var fact = []uint64{1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800}

func searchZ(z uint32, exists bool) zResult {
	zc := z ^ uint32((uint64(1)<<uint(M*N))-1)
	b1 := baseFromZ(z)
	b2 := baseFromZ(zc)
	var res zResult
	var L []uint32
	for S := uint32(0); S <= FULL; S++ {
		if planarWith(&b1, []uint32{S}) && planarWith(&b2, []uint32{FULL ^ S}) {
			L = append(L, S)
		}
	}
	res.nL = len(L)
	nl := len(L)
	if nl == 0 {
		return res
	}
	if P == 1 {
		res.count = uint64(nl)
		if nl > 0 {
			res.witness = []uint32{L[0]}
		}
		return res
	}
	W := (nl + 63) / 64
	compat := make([][]uint64, nl)
	for i := 0; i < nl; i++ {
		compat[i] = make([]uint64, W)
	}
	for i := 0; i < nl; i++ {
		for j := i; j < nl; j++ {
			if planarWith(&b1, []uint32{L[i], L[j]}) && planarWith(&b2, []uint32{FULL ^ L[i], FULL ^ L[j]}) {
				compat[i][j/64] |= 1 << uint(j%64)
				compat[j][i/64] |= 1 << uint(i%64)
				res.nPairs++
			}
		}
	}
	chosen := make([]int, P)
	S1 := make([]uint32, P)
	S2 := make([]uint32, P)
	cand := make([][]uint64, P+1)
	for k := range cand {
		cand[k] = make([]uint64, W)
	}
	done := false
	var rec func(k int)
	rec = func(k int) {
		if done {
			return
		}
		if k == P {
			// weight = P! / prod(mult!)
			w := fact[P]
			run := 1
			for t := 1; t <= P; t++ {
				if t < P && chosen[t] == chosen[t-1] {
					run++
				} else {
					w /= fact[run]
					run = 1
				}
			}
			res.count += w
			if res.witness == nil {
				res.witness = append([]uint32(nil), S1...)
			}
			if exists {
				done = true
			}
			return
		}
		// candidates: indices >= chosen[k-1] in cand[k]
		lo := 0
		if k > 0 {
			lo = chosen[k-1]
		}
		for wi := lo / 64; wi < W; wi++ {
			word := cand[k][wi]
			if wi == lo/64 {
				word &= ^uint64(0) << uint(lo%64)
			}
			for word != 0 {
				b := bits.TrailingZeros64(word)
				word &= word - 1
				i := wi*64 + b
				chosen[k] = i
				S1[k] = L[i]
				S2[k] = FULL ^ L[i]
				if k >= 2 {
					if !(planarWith(&b1, S1[:k+1]) && planarWith(&b2, S2[:k+1])) {
						continue
					}
				}
				for t := 0; t < W; t++ {
					cand[k+1][t] = cand[k][t] & compat[i][t]
				}
				rec(k + 1)
				if done {
					return
				}
			}
		}
	}
	for t := 0; t < W; t++ {
		cand[0][t] = ^uint64(0)
	}
	if nl%64 != 0 {
		cand[0][W-1] = (uint64(1) << uint(nl%64)) - 1
	}
	rec(0)
	return res
}

// ---------------- output helpers ----------------

func vname(v int) string {
	if v < M {
		return fmt.Sprintf("b%d", v)
	}
	if v < NV {
		return fmt.Sprintf("c%d", v-M)
	}
	return fmt.Sprintf("a%d", v-NV)
}

// witness JSON in the convention of decompositions/check_decomposition.py: parts 0..p-1 = A, p..p+m-1 = B, p+m.. = C.
func witnessJSON(z uint32, S []uint32) string {
	lab := func(v int) int { // internal -> checker numbering
		if v >= NV {
			return v - NV
		}
		return P + v
	}
	var e1, e2 []string
	for i := 0; i < M; i++ {
		for j := 0; j < N; j++ {
			s := fmt.Sprintf("[%d,%d]", lab(i), lab(M+j))
			if z>>uint(i*N+j)&1 == 1 {
				e1 = append(e1, s)
			} else {
				e2 = append(e2, s)
			}
		}
	}
	for k := 0; k < P; k++ {
		for v := 0; v < NV; v++ {
			s := fmt.Sprintf("[%d,%d]", lab(NV+k), lab(v))
			if S[k]>>uint(v)&1 == 1 {
				e1 = append(e1, s)
			} else {
				e2 = append(e2, s)
			}
		}
	}
	return fmt.Sprintf("{\"lmn\":[%d,%d,%d],\"sheets\":[{\"edges\":[%s]},{\"edges\":[%s]}]}", P, M, N,
		strings.Join(e1, ","), strings.Join(e2, ","))
}

func atoi(s string) int {
	x, err := strconv.Atoi(s)
	if err != nil {
		panic(err)
	}
	return x
}

func main() {
	runtime.GOMAXPROCS(2)
	mode := os.Args[1]
	switch mode {
	case "ptest":
		sc := bufio.NewScanner(os.Stdin)
		sc.Buffer(make([]byte, 1<<20), 1<<20)
		w := bufio.NewWriter(os.Stdout)
		for sc.Scan() {
			f := strings.Fields(sc.Text())
			if len(f) == 0 {
				continue
			}
			n := atoi(f[0])
			m := atoi(f[1])
			var adj [MAXV]uint32
			for i := 0; i < m; i++ {
				u, v := atoi(f[2+2*i]), atoi(f[3+2*i])
				adj[u] |= 1 << uint(v)
				adj[v] |= 1 << uint(u)
			}
			if isPlanar(n, &adj) {
				w.WriteString("1\n")
			} else {
				w.WriteString("0\n")
			}
		}
		w.Flush()
	case "brute":
		P, M, N = atoi(os.Args[2]), atoi(os.Args[3]), atoi(os.Args[4])
		NV = M + N
		V := P + M + N
		part := func(v int) int {
			if v < P {
				return 0
			} else if v < P+M {
				return 1
			}
			return 2
		}
		var eu, ev []int
		for u := 0; u < V; u++ {
			for v := u + 1; v < V; v++ {
				if part(u) != part(v) {
					eu = append(eu, u)
					ev = append(ev, v)
				}
			}
		}
		E := len(eu)
		var cnt uint64
		t0 := time.Now()
		for col := uint64(0); col < uint64(1)<<uint(E); col++ {
			var a1, a2 [MAXV]uint32
			for i := 0; i < E; i++ {
				if col>>uint(i)&1 == 1 {
					a1[eu[i]] |= 1 << uint(ev[i])
					a1[ev[i]] |= 1 << uint(eu[i])
				} else {
					a2[eu[i]] |= 1 << uint(ev[i])
					a2[ev[i]] |= 1 << uint(eu[i])
				}
			}
			if isPlanar(V, &a1) && isPlanar(V, &a2) {
				cnt++
			}
		}
		fmt.Printf("brute K%d,%d,%d E=%d ordered_decompositions=%d time=%.1fs\n", P, M, N, E, cnt, time.Since(t0).Seconds())
	case "orbits":
		M, N = atoi(os.Args[2]), atoi(os.Args[3])
		NV = M + N
		t0 := time.Now()
		reps := zOrbits(M, N)
		var sum uint64
		np := 0
		for _, r := range reps {
			sum += r.orbit
			full := uint32((uint64(1) << uint(M*N)) - 1)
			b1 := baseFromZ(r.z)
			b2 := baseFromZ(r.z ^ full)
			if isPlanar(NV, &b1) && isPlanar(NV, &b2) {
				np++
			}
		}
		fmt.Printf("orbits %dx%d: reps=%d sum_orbit=%d 2^mn=%d match=%v planar_both=%d time=%.1fs\n",
			M, N, len(reps), sum, uint64(1)<<uint(M*N), sum == uint64(1)<<uint(M*N), np, time.Since(t0).Seconds())
	case "search":
		P, M, N = atoi(os.Args[2]), atoi(os.Args[3]), atoi(os.Args[4])
		exists := os.Args[5] == "exists"
		NV = M + N
		FULL = (1 << uint(NV)) - 1
		if P+NV > MAXV {
			panic("too many vertices")
		}
		t0 := time.Now()
		reps := zOrbits(M, N)
		full := uint32((uint64(1) << uint(M*N)) - 1)
		var good []orbitRep
		var sumAll uint64
		for _, r := range reps {
			sumAll += r.orbit
			b1 := baseFromZ(r.z)
			b2 := baseFromZ(r.z ^ full)
			if isPlanar(NV, &b1) && isPlanar(NV, &b2) {
				good = append(good, r)
			}
		}
		from, to := 0, len(good)
		if len(os.Args) > 7 {
			from, to = atoi(os.Args[6]), atoi(os.Args[7])
			if to > len(good) {
				to = len(good)
			}
		}
		fmt.Printf("# search K%d,%d,%d mode=%s reps=%d sum_orbit_ok=%v planar_reps=%d range=[%d,%d) setup=%.1fs\n",
			P, M, N, os.Args[5], len(reps), sumAll == uint64(1)<<uint(M*N), len(good), from, to, time.Since(t0).Seconds())
		var total uint64
		found := false
		for idx := from; idx < to; idx++ {
			r := good[idx]
			t1 := time.Now()
			nt := nTests
			res := searchZ(r.z, exists)
			total += r.orbit * res.count
			fmt.Printf("rep %d z=%d |Z|=%d orbit=%d L=%d pairs=%d count=%d tests=%d t=%.2fs\n",
				idx, r.z, bits.OnesCount32(r.z), r.orbit, res.nL, res.nPairs, res.count, nTests-nt, time.Since(t1).Seconds())
			if res.witness != nil && !found {
				found = true
				fmt.Printf("WITNESS %s\n", witnessJSON(r.z, res.witness))
				if exists {
					break
				}
			}
		}
		fmt.Printf("# done range=[%d,%d) weighted_total=%d found=%v tests=%d time=%.1fs\n",
			from, to, total, found, nTests, time.Since(t0).Seconds())
	}
}
