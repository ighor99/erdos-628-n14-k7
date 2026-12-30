#!/usr/bin/env python3
"""
experimento_c8_n14_sat.py — Ciclo 8 (Erdős #628): Ataque SAT estático puro a (n=14, k=7) (100 % abierto).

Cobertura completa por ramas (alpha, d_G(0)):
  - alpha in {6, 5, 4, 3}  (alpha <= 2 cerrado por BKPS 2009; alpha >= 7 imposible pues d_G(0) <= 14-alpha <= 7 < 8)
  - Para cada alpha: d_G(0) in [8, min(11, 14 - alpha)]  (10 subcasos en total).

Lemas rigurosos (100 % arbitrados o elementales, válidos para n=14, k=7):
  1. delta(G) >= 8  <=>  deg_F(v) <= 5   (Kawarabayashi–Pedersen–Toft 2010, Prop. 9).
  2. Delta(G) <= 11 <=>  deg_F(v) >= 2   (elemental: d_G(x) <= n - 3 para todo grafo DC no completo).
  3. omega(G) <= 5  (elemental: K_6-libre en G).
  4. KPT (2010, Prop. 2): toda arista uv in E(G) tiene >= k - 2 = 5 vecinos comunes en G.
  5. Rolek–Song (2017, Discrete Math., todo k >= 6): ningún vértice de grado 8 es adyacente a
     vértices de grado in {8, 9, 10} (en n=14, todo vecino de un vértice de grado 8 tiene grado 11).
  6. Cláusulas estáticas de partición para chi(G - I) >= 6 (V \ I en 5 clases de tamaño <= alpha).
  7. Doble-criticidad EAGER en las aristas forzadas (0, w) para w in N(0), con ruptura canónica
     de colores (primera aparición) y presencia de al menos un vecino de 0 en cada clase de color.
  8. Ruptura de simetría de vértices (lex-leader) estrictamente dentro de los bloques equivalentes:
     I \ {0}, N(0) y M(0) = (V \ I) \ N(0).

Exporta cada subcaso a DIMACS en erdos_628/cnf_n14_k7/ y guarda el resumen en
erdos_628/resultados/ciclo8_n14_k7.json.
"""

from __future__ import annotations

import argparse
import itertools
import json
import pathlib
import time

from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Cadical153

BASE_DIR = pathlib.Path(__file__).resolve().parent.parent
RES_DIR = BASE_DIR / "resultados"
CNF_DIR = BASE_DIR / "cnf"
RES_DIR.mkdir(parents=True, exist_ok=True)
CNF_DIR.mkdir(parents=True, exist_ok=True)
OUT_JSON = RES_DIR / "ciclo8_n14_k7.json"


def edge_var(u: int, v: int, n: int) -> int:
    if u > v:
        u, v = v, u
    return u * n - (u * (u + 1)) // 2 + (v - u)


def add_lex_ge(clauses: list[list[int]], top_id: int, vec_a: list[int], vec_b: list[int]) -> int:
    """Codifica vec_a >=_lex vec_b (True > False) de forma sana y lineal."""
    m = len(vec_a)
    if m == 0:
        return top_id
    clauses.append([vec_a[0], -vec_b[0]])
    if m == 1:
        return top_id
    prev_eq = None
    for k in range(m - 1):
        top_id += 1
        cur_eq = top_id
        a, b = vec_a[k], vec_b[k]
        if prev_eq is None:
            clauses.append([-a, -b, cur_eq])
            clauses.append([a, b, cur_eq])
        else:
            clauses.append([-prev_eq, -a, -b, cur_eq])
            clauses.append([-prev_eq, a, b, cur_eq])
        clauses.append([-cur_eq, vec_a[k + 1], -vec_b[k + 1]])
        prev_eq = cur_eq
    return top_id


def gen_set_partitions(verts: list[int], num_parts: int, max_size: int):
    n = len(verts)
    parts: list[list[int]] = []

    def rec(idx: int):
        if idx == n:
            yield [list(p) for p in parts]
            return
        rem = n - idx
        v = verts[idx]
        for p in parts:
            if len(p) < max_size:
                p.append(v)
                cap = sum(max_size - len(q) for q in parts) + (num_parts - len(parts)) * max_size
                if cap >= rem - 1:
                    yield from rec(idx + 1)
                p.pop()
        if len(parts) < num_parts:
            parts.append([v])
            cap = sum(max_size - len(q) for q in parts) + (num_parts - len(parts)) * max_size
            if cap >= rem - 1:
                yield from rec(idx + 1)
            parts.pop()

    yield from rec(0)


def build_cnf_n14_k7(
    alpha: int,
    d0: int,
    include_dc: bool = True,
) -> tuple[int, list[list[int]], dict]:
    n, k = 14, 7
    num_edges = n * (n - 1) // 2
    top_id = num_edges
    clauses: list[list[int]] = []

    I = list(range(alpha))                     # {0, ..., alpha - 1}
    rest = list(range(alpha, n))               # V \ I
    N0 = list(range(alpha, alpha + d0))        # vecinos de 0 (tamaño d0)
    M0 = list(range(alpha + d0, n))            # no-vecinos de 0 en V \ I
    non_nbrs_0 = set(range(1, alpha)) | set(M0)

    # 1. I independiente en G + prohibir I_{alpha+1} (alpha(G) = alpha)
    for u, v in itertools.combinations(I, 2):
        clauses.append([-edge_var(u, v, n)])
    for comb in itertools.combinations(range(n), alpha + 1):
        clauses.append([edge_var(u, v, n) for u, v in itertools.combinations(comb, 2)])

    # 2. Fijar vecindario exacto de 0: N(0) = N0, no-vecinos = non_nbrs_0
    for w in range(1, n):
        if w in non_nbrs_0:
            clauses.append([-edge_var(0, w, n)])
        else:
            clauses.append([edge_var(0, w, n)])

    # 3. Grados para v = 1..13: 2 <= deg_F(v) <= 5  (8 <= deg_G(v) <= 11)
    min_non_edges = 2
    max_non_edges = 5
    for v in range(1, n):
        non_edge_lits = [-edge_var(v, w, n) for w in range(n) if w != v]
        # Si d0 == 8 y v in N0, Rolek-Song fuerza directamente deg_G(v) == 11 <=> deg_F(v) == 2
        hi_v = 2 if (d0 == 8 and v in N0) else max_non_edges
        enc_hi = CardEnc.atmost(lits=non_edge_lits, bound=hi_v, top_id=top_id, encoding=EncType.seqcounter)
        clauses.extend(enc_hi.clauses)
        top_id = max(top_id, enc_hi.nv)
        enc_lo = CardEnc.atleast(lits=non_edge_lits, bound=min_non_edges, top_id=top_id, encoding=EncType.seqcounter)
        clauses.extend(enc_lo.clauses)
        top_id = max(top_id, enc_lo.nv)

    # 4. Rolek–Song (2017) general para todos los vértices v = 1..13:
    #    deg_G(u) == 8 (deg_F(u) == 5) AND e(u, v) => deg_G(v) == 11 (deg_F(v) == 2)
    deg8_ind = {}
    deg11_ind = {}
    for v in range(1, n):
        non_edge_lits = [-edge_var(v, w, n) for w in range(n) if w != v]
        top_id += 1
        dv = top_id
        deg8_ind[v] = dv
        # NOT dv => deg_F(v) <= 4
        enc_no8 = CardEnc.atmost(lits=non_edge_lits, bound=4, top_id=top_id, encoding=EncType.seqcounter)
        for cl in enc_no8.clauses:
            clauses.append([dv] + cl)
        top_id = max(top_id, enc_no8.nv)

        top_id += 1
        mv = top_id
        deg11_ind[v] = mv
        # mv => deg_F(v) <= 2
        enc_11 = CardEnc.atmost(lits=non_edge_lits, bound=2, top_id=top_id, encoding=EncType.seqcounter)
        for cl in enc_11.clauses:
            clauses.append([-mv] + cl)
        top_id = max(top_id, enc_11.nv)

    for u in range(1, n):
        for v in range(u + 1, n):
            if u < alpha and v < alpha:
                continue
            ev = edge_var(u, v, n)
            clauses.append([-ev, -deg8_ind[u], deg11_ind[v]])
            clauses.append([-ev, -deg8_ind[v], deg11_ind[u]])

    # 5. Ruptura de simetría de vértices (lex-leader) únicamente dentro de bloques equivalentes:
    #    - Bloque I \ {0} = {1, ..., alpha - 1}
    for i in range(1, alpha - 1):
        j = i + 1
        cols = rest  # todos los vértices fuera de I (en I son todos no-adyacentes entre sí)
        top_id = add_lex_ge(clauses, top_id, [edge_var(i, w, n) for w in cols], [edge_var(j, w, n) for w in cols])

    #    - Bloque N0 = {alpha, ..., alpha + d0 - 1}
    for idx in range(len(N0) - 1):
        i, j = N0[idx], N0[idx + 1]
        cols = [w for w in range(1, n) if w != i and w != j]
        top_id = add_lex_ge(clauses, top_id, [edge_var(i, w, n) for w in cols], [edge_var(j, w, n) for w in cols])

    #    - Bloque M0 = {alpha + d0, ..., 13}
    for idx in range(len(M0) - 1):
        i, j = M0[idx], M0[idx + 1]
        cols = [w for w in range(1, n) if w != i and w != j]
        top_id = add_lex_ge(clauses, top_id, [edge_var(i, w, n) for w in cols], [edge_var(j, w, n) for w in cols])

    # 6. omega(G) <= 5 (prohibir K_6 en G)
    for comb in itertools.combinations(range(n), k - 1):
        if comb[0] < alpha and comb[1] < alpha:
            continue
        if comb[0] == 0 and (comb[1] in non_nbrs_0):
            continue
        clauses.append([-edge_var(u, v, n) for u, v in itertools.combinations(comb, 2)])

    # 7. KPT (2010, Prop. 2): toda arista uv in E(G) tiene >= 5 vecinos comunes en G
    need_cn = k - 2  # 5
    kpt_clauses = 0
    for u in range(n):
        for v in range(u + 1, n):
            if (u < alpha and v < alpha) or (u == 0 and v in non_nbrs_0):
                continue
            ev_uv = edge_var(u, v, n)
            forced_uv = (u == 0 and v in N0)
            cn_lits = []
            for w in range(n):
                if w == u or w == v:
                    continue
                top_id += 1
                cn = top_id
                clauses.append([-cn, edge_var(u, w, n)])
                clauses.append([-cn, edge_var(v, w, n)])
                cn_lits.append(cn)
                kpt_clauses += 2
            enc_cn = CardEnc.atleast(lits=cn_lits, bound=need_cn, top_id=top_id, encoding=EncType.seqcounter)
            for cl in enc_cn.clauses:
                clauses.append(cl if forced_uv else ([-ev_uv] + cl))
            kpt_clauses += len(enc_cn.clauses)
            top_id = max(top_id, enc_cn.nv)

    # 8. Cláusulas ESTÁTICAS de partición para chi(G - I) >= 6 (V \ I en 5 clases de tamaño <= alpha)
    part_clauses = 0
    for part in gen_set_partitions(rest, k - 2, alpha):
        cl = []
        for block in part:
            for i in range(len(block)):
                for j in range(i + 1, len(block)):
                    cl.append(edge_var(block[i], block[j], n))
        clauses.append(cl)
        part_clauses += 1

    # 9. Doble-criticidad EAGER en las d0 aristas forzadas (0, v) para v in N0,
    #    con ruptura canónica completa de colores (primera aparición) + vecino de 0 en cada color.
    dc_pairs = N0 if include_dc else []
    colors = k - 2  # 5
    for v in dc_pairs:
        verts = [w for w in range(n) if w != 0 and w != v]  # 12 vértices
        cvar = {}
        for idx, w in enumerate(verts):
            for c in range(colors):
                top_id += 1
                cvar[(w, c)] = top_id
            clauses.append([cvar[(w, c)] for c in range(colors)])
            for c1 in range(colors):
                for c2 in range(c1 + 1, colors):
                    clauses.append([-cvar[(w, c1)], -cvar[(w, c2)]])
            for c in range(idx + 1, colors):
                clauses.append([-cvar[(w, c)]])
            for c in range(1, min(colors, idx + 1)):
                clauses.append([-cvar[(w, c)]] + [cvar[(verts[j], c - 1)] for j in range(idx)])

        for i in range(len(verts)):
            a = verts[i]
            for j in range(i + 1, len(verts)):
                b = verts[j]
                ev_ab = edge_var(a, b, n)
                for c in range(colors):
                    clauses.append([-ev_ab, -cvar[(a, c)], -cvar[(b, c)]])

        nbrs_0_in_verts = [w for w in verts if w in N0]
        for c in range(colors):
            clauses.append([cvar[(w, c)] for w in nbrs_0_in_verts])

    meta = {
        "part_clauses": part_clauses,
        "kpt_clauses": kpt_clauses,
        "dc_pairs": len(dc_pairs),
    }
    return top_id, clauses, meta


def solve_with_budget(clauses: list[list[int]], per_case_budget: float) -> tuple[str, float, dict]:
    t0 = time.time()
    deadline = t0 + per_case_budget
    status = "TIMEOUT"
    with Cadical153(bootstrap_with=clauses) as solver:
        while time.time() < deadline:
            solver.conf_budget(25000)
            res = solver.solve_limited()
            if res is True:
                status = "SAT"
                break
            if res is False:
                status = "UNSAT"
                break
        stats = solver.accum_stats()
    return status, round(time.time() - t0, 2), stats


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--per-case", type=float, default=300.0, help="Presupuesto máx. por subcaso en segundos")
    ap.add_argument("--alphas", default="6,5,4,3", help="Alphas a recorrer en orden")
    args = ap.parse_args()

    t_global = time.time()
    alphas = [int(x) for x in args.alphas.split(",")]
    summary = {"n": 14, "k": 7, "per_case_budget": args.per_case, "sanity_no_dc": None, "cases": []}

    # Test rápido de sanidad sin DC en (alpha=4, d0=9)
    print("=== Test de sanidad SIN DC: (n=14, k=7, alpha=4, d0=9) ===", flush=True)
    ts = time.time()
    nv_s, cls_s, meta_s = build_cnf_n14_k7(4, 9, include_dc=False)
    st_s, sol_s, stats_s = solve_with_budget(cls_s, 20.0)
    summary["sanity_no_dc"] = {
        "alpha": 4, "d0": 9, "vars": nv_s, "clauses": len(cls_s),
        "status": st_s, "solve_secs": sol_s, "conflicts": stats_s.get("conflicts", 0),
    }
    print(f"  -> {summary['sanity_no_dc']}\n", flush=True)

    # Barrido completo por (alpha, d0)
    for alpha in alphas:
        d_max = min(11, 14 - alpha)
        for d0 in range(8, d_max + 1):
            t0 = time.time()
            print(f"=== Subcaso (alpha={alpha}, d0={d0}) ===", flush=True)
            nv, cls, meta = build_cnf_n14_k7(alpha, d0, include_dc=True)
            t_build = round(time.time() - t0, 2)

            cnf_path = CNF_DIR / f"n14_k7_a{alpha}_d{d0}.cnf"
            cnf = CNF()
            cnf.nv = nv
            cnf.clauses = cls
            cnf.to_file(str(cnf_path))

            st, t_solve, stats = solve_with_budget(cls, args.per_case)
            rec = {
                "alpha": alpha,
                "d0": d0,
                "status": st,
                "build_secs": t_build,
                "solve_secs": t_solve,
                "total_secs": round(time.time() - t0, 2),
                "vars": nv,
                "clauses": len(cls),
                "part_clauses": meta["part_clauses"],
                "kpt_clauses": meta["kpt_clauses"],
                "dc_pairs": meta["dc_pairs"],
                "conflicts": stats.get("conflicts", 0),
                "decisions": stats.get("decisions", 0),
                "cnf": str(cnf_path),
            }
            summary["cases"].append(rec)
            OUT_JSON.write_text(json.dumps(summary, indent=1), encoding="utf-8")
            print(
                f"  -> status={st} solve={t_solve}s build={t_build}s vars={nv} "
                f"clauses={len(cls)} conflicts={rec['conflicts']}",
                flush=True,
            )

    summary["total_secs"] = round(time.time() - t_global, 2)
    OUT_JSON.write_text(json.dumps(summary, indent=1), encoding="utf-8")

    print("\n=== TABLA FINAL: (n=14, k=7) SAT estático puro ===")
    print(f"{'alpha':>5} | {'d0':>2} | {'Estado':<7} | {'Tiempo':>8} | {'Vars':>7} | {'Cláusulas':>10} | {'Conflictos':>10}")
    print("-" * 68)
    for r in summary["cases"]:
        print(
            f"{r['alpha']:>5} | {r['d0']:>2} | {r['status']:<7} | {r['solve_secs']:>7.2f}s | "
            f"{r['vars']:>7,} | {r['clauses']:>10,} | {r['conflicts']:>10,}"
        )
    print(f"\nTerminado en {summary['total_secs']}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
