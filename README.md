# Erdős #628 — SAT Proof that No Non-Complete Double-Critical 7-Chromatic Graph Exists on 14 Vertices

## 1. Result and Scope

This repository provides a self-contained, reproducible SAT proof of the following finite partial result on **Erdős Problem #628** (the **Erdős–Lovász–Tihany Conjecture**):

> **Theorem.** *No connected, non-complete, double-critical $7$-chromatic graph exists on $n = 14$ vertices. Equivalently, every $7$-chromatic $K_7$-free graph on $14$ vertices is $(2, 6)$-splittable (contains an edge $uv$ such that $\chi(G - \{u, v\}) \ge 6$).*

### Consequence: Complete Closure of Order $n = 14$ for Double-Critical Graphs
Combining this result with established theorems and prior verified computations:
- $k \le 5$ (all orders): Stiebitz (*Combinatorica* 7, 1987, 303–312).
- $n \le 13$, all $k$: Pedersen (2012), `erdosproblemaday.com/report/628` ($n \le 12$, and $n=13, k \ge 8$), `dqcqsx` ($k = 6, n \le 17$), and our open `nauty-geng` + Numba certificate for $(n=13, k=7)$.
- $(n = 14, k = 6)$: David Balsa (`erdosproblemaday.com/submission/dqcqsx`, Dec. 2026).
- **$(n = 14, k = 7)$: This repository** (10 SAT subcases, all `UNSAT` across 3 independent solvers with DRAT proofs).
- $(n = 14, k \ge 8)$: By Gallai's Theorem (1963), every $k$-critical graph with $n \le 2k - 2$ has disconnected complement, i.e., $G = G_1 + G_2$ is a join of two nonempty graphs; in a double-critical graph both $G_1, G_2$ must be double-critical, reducing any non-complete counterexample at $n = 14, k \ge 8$ to a smaller non-complete double-critical graph on $\le 13$ vertices, which is impossible.

**Therefore, no non-complete double-critical graph of order $n = 14$ exists for any chromatic number $k$.**

*(Scope note: this settles the $a = 2$ double-critical branch at $n = 14$; it does not settle non-double-critical splits such as $(4, 4)$ at $n = 14$, nor $(n \ge 15, k \ge 7)$.)*

---

## 2. Refereed Inputs and Exact Encoding

Every constraint in the 10 DIMACS instances (`cnf/n14_k7_a*_d*.cnf`) comes strictly from elementary lemmas or refereed theorems valid for all $k \ge 6$:

1. **Minimum degree $\delta(G) \ge k + 1 = 8$:** Kawarabayashi, Pedersen, and Toft, *"Double-critical graphs and complete minors"*, *Electronic Journal of Combinatorics* 17(1) (2010), Proposition 9 (Prop. 3.9).
2. **Maximum degree $\Delta(G) \le n - 3 = 11$ (elementary):** If $d_G(x) = n - 2$ with unique non-neighbor $y$, pick any neighbor $z$ of $y$ in $G$; then $x$ is universal in $G - \{y, z\}$, which is $(k-2)$-colorable by double-criticality, so $\chi(G - \{x, y, z\}) \le k - 3$. Coloring $\{x, y\}$ with one fresh color and $z$ with another gives a $(k-1)$-coloring of $G$, contradiction. (Similarly, no universal vertex $d_G(x) = n - 1$ exists since $G - x$ would be a non-complete double-critical $6$-chromatic graph on $13$ vertices.)
3. **Clique number $\omega(G) \le k - 2 = 5$ (elementary):** If $G$ contains a $K_{k-1}$ clique $C$, then $V \setminus C$ must be an independent set (otherwise deleting an edge in $V \setminus C$ leaves $C$ intact, contradicting $\chi(G - \{x, y\}) = k - 2$); since $G$ is $K_k$-free, every vertex in $V \setminus C$ misses a vertex of $C$ and $G$ is $(k-1)$-colorable, contradiction.
4. **Common neighbors $\ge k - 2 = 5$ on every edge:** Kawarabayashi, Pedersen, and Toft (*EJC* 2010), Proposition 2 (every edge of a non-complete double-critical $k$-chromatic graph lies in at least $k - 2$ triangles).
5. **Degree-adjacency restriction (Rolek–Song):** Rolek and Song, *"Double-critical graph conjecture for claw-free graphs"*, *Discrete Mathematics* 340 (2017), 1633–1638 (`arXiv:1610.00636`): for **every** non-complete double-critical $k$-chromatic graph with $k \ge 6$ (proved prior to and without any claw-free assumption), no vertex of degree $k + 1$ ($= 8$) is adjacent to a vertex of degree $k + 1, k + 2$, or $k + 3$ ($\{8, 9, 10\}$). On $n = 14$ with $\Delta(G) \le 11$, every neighbor of a degree-$8$ vertex must have degree $11$.
6. **Independence number $\alpha(G) \in \{3, 4, 5, 6\}$:** $\alpha(G) \ge 3$ by Balogh, Kostochka, Prince, and Stiebitz (*J. Graph Theory* 2009); $\alpha(G) \le 6$ since any vertex $0$ in an independent set $I$ of size $\alpha$ has $8 \le d_G(0) \le 14 - \alpha$.
7. **Complete WLOG case split:** Fix a maximum independent set $I = \{0, \dots, \alpha - 1\}$ and split over all valid degrees $d_G(0) \in [8, \min(11, 14 - \alpha)]$ (10 subcases total), fixing $N(0) = \{\alpha, \dots, \alpha + d_G(0) - 1\}$ and $M(0) = (V \setminus I) \setminus N(0)$.
8. **Static partition clauses for $\chi(G - I) \ge 6$:** Every set partition of $V \setminus I$ into $\le 5$ blocks of size $\le \alpha$ must contain at least one intra-block edge (otherwise $G - I$ is $5$-colorable and $G$ is $6$-colorable).
9. **Eager double-criticality on forced edges $(0, v)$ ($v \in N(0)$):** Direct $5$-coloring of $G - \{0, v\}$ with canonical first-occurrence color ordering (eliminating all $5! = 120$ color permutations) and requiring each color class to contain at least one neighbor of $0$.
10. **Vertex symmetry breaking (`lex-leader`):** Adjacency-row lexicographic ordering strictly within the three equivalent vertex blocks $I \setminus \{0\}$, $N(0)$, and $M(0)$.

---

## 3. Verification Results (All 10 Subcases `UNSAT` Across 3 Independent Solvers)

Every exported DIMACS file in `cnf/` was verified from disk by three independent SAT solvers (`Cadical153`, `Cadical195`, and `Glucose4` with DRAT proof emission; compressed proofs stored in `cnf/*.drat.gz`):

| $\alpha(G)$ | $d_G(0)$ | Vars | Clauses | `Cadical153` | `Cadical195` | `Glucose4` | DRAT lines | CNF file |
| ---: | ---: | ---: | ---: | --- | --- | --- | ---: | --- |
| 6 | 8 | 5,683 | 22,197 | `UNSAT` (0.02 s) | `UNSAT` (0.03 s) | `UNSAT` (0.02 s) | 0 | `cnf/n14_k7_a6_d8.cnf` |
| 5 | 8 | 5,867 | 36,140 | `UNSAT` (0.02 s) | `UNSAT` (0.05 s) | `UNSAT` (0.04 s) | 1,601 | `cnf/n14_k7_a5_d8.cnf` |
| 5 | 9 | 6,128 | 37,018 | `UNSAT` (0.06 s) | `UNSAT` (0.06 s) | `UNSAT` (0.03 s) | 1,568 | `cnf/n14_k7_a5_d9.cnf` |
| 4 | 8 | 6,012 | 88,328 | `UNSAT` (0.10 s) | `UNSAT` (0.15 s) | `UNSAT` (0.10 s) | 1,539 | `cnf/n14_k7_a4_d8.cnf` |
| 4 | 9 | 6,263 | 89,175 | `UNSAT` (0.29 s) | `UNSAT` (0.23 s) | `UNSAT` (0.12 s) | 1,749 | `cnf/n14_k7_a4_d9.cnf` |
| 4 | 10 | 6,380 | 89,813 | `UNSAT` (0.18 s) | `UNSAT` (0.26 s) | `UNSAT` (0.19 s) | 2,269 | `cnf/n14_k7_a4_d10.cnf` |
| 3 | 8 | 6,108 | 135,678 | `UNSAT` (0.26 s) | `UNSAT` (0.26 s) | `UNSAT` (0.24 s) | 1,519 | `cnf/n14_k7_a3_d8.cnf` |
| 3 | 9 | 6,359 | 136,525 | `UNSAT` (16.82 s) | `UNSAT` (12.32 s) | `UNSAT` (14.58 s) | 390,044 | `cnf/n14_k7_a3_d9.cnf` |
| 3 | 10 | 6,466 | 137,132 | `UNSAT` (6.55 s) | `UNSAT` (5.89 s) | `UNSAT` (3.00 s) | 239,870 | `cnf/n14_k7_a3_d10.cnf` |
| 3 | 11 | 6,583 | 137,770 | `UNSAT` (0.88 s) | `UNSAT` (0.97 s) | `UNSAT` (1.04 s) | 80,797 | `cnf/n14_k7_a3_d11.cnf` |

*(Total `verificador_n14.py` runtime across all unit/positive controls + 3 solvers on all 10 CNFs: **68.32 s**, `overall = ALL_PASS`. Note: 6 of the 10 subcases also close `UNSAT` even without Rolek–Song, recorded in `resultados/auditoria_n14_k7.json`.)*

### Positive & Unit Controls (`scripts/verificador_n14.py`)
- **`add_lex_ge`:** 500/500 random 8-bit vector pairs match Python tuple comparison `tuple(a) >= tuple(b)`.
- **`gen_set_partitions`:** Exact combinatorial count and uniqueness verified.
- **Canonical color ordering:** `SAT` on $K_{2,2,2,3,3}$ (5-colorable) and `UNSAT` on $K_6$.
- **Relaxed CNF without DC clauses:** Returns `SAT` on `(alpha=4, d0=9)` and `(alpha=3, d0=9)`; both decoded graphs were independently verified with `networkx` to satisfy $8 \le d_G(v) \le 11$, $\alpha(G) = \alpha$, $\omega(G) \le 5$, $\ge 5$ common neighbors per edge, and Rolek–Song (ruling out any spurious symmetry-breaking contradiction).

---

## 4. Reproduction (2 Commands)

Requires only Python 3.10+ with `requirements.txt` (`networkx`, `python-sat`) — no `nauty` or external C compiler needed:

```bash
python3 -m pip install -r requirements.txt
python3 -u scripts/experimento_c8_n14_sat.py && python3 -u scripts/verificador_n14.py
```

On Windows PowerShell:
```powershell
python -m pip install -r requirements.txt
python -u scripts/experimento_c8_n14_sat.py; python -u scripts/verificador_n14.py
```

### Independent DRAT Proof Verification (`drat-trim`)
`drat-trim` was not pre-installed in the local environment, so the 10 DRAT proofs emitted by `Glucose4` are included compressed as `cnf/*.drat.gz` for direct verification by any referee with `drat-trim`:

```bash
for f in cnf/*.cnf; do
  echo "=== Checking $f ==="
  gunzip -c "${f%.cnf}.drat.gz" | drat-trim "$f" /dev/stdin
done
```
*(Note: `n14_k7_a6_d8.cnf` is refuted immediately by unit propagation / falsified original clause, so its DRAT proof has 0 learned lines.)*

---

## 5. Integrity and Tools Used

- **SHA-256 checksums** for every script, CNF, compressed DRAT proof, and JSON result are listed in `SHA256SUMS.txt` (verify with `sha256sum -c SHA256SUMS.txt`).
- **Tools used:** The SAT encoder (`scripts/experimento_c8_n14_sat.py`) and independent verifier (`scripts/verificador_n14.py`) were developed and audited with assistance from **Gemini** (Google DeepMind). The author supervised the mathematical formulation and literature checks, executed the runs locally, and reviewed all outputs and controls.
