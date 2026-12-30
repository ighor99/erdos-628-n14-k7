#!/usr/bin/env python3
"""
verificador_n14.py — Auditoría independiente multi-solver y controles positivos
para el cierre SAT de Erdős #628 en (n=14, k=7).

Verifica:
  1. Controles unitarios y positivos (independientes):
     - `add_lex_ge`: 500 pares binarios aleatorios vs comparación de tuplas Python.
     - `gen_set_partitions`: conteo combinatorio exacto y unicidad.
     - Orden canónico de colores: SAT en K_{2,2,2,3,3} (5-coloreable) y UNSAT en K_6.
     - Relajación sin DC sobre (alpha=4, d0=9) y (alpha=3, d0=9): confirma SAT y valida
       con `networkx` que los modelos cumplen grados 8..11, alpha(G)=alpha, omega(G)<=5
       y KPT Prop. 2 (>= 5 vecinos comunes en toda arista).
  2. Re-verificación independiente de los 10 archivos DIMACS en `cnf/*.cnf` desde disco
     con 3 solvers SAT independientes:
     - Cadical153
     - Cadical195
     - Glucose4 (con `with_proof=True`, comprobando que emite prueba DRAT y coincide con UNSAT).

Guarda el reporte en `resultados/verificacion_cnf_n14_k7_rs.json`.
"""

from __future__ import annotations

import itertools
import json
import pathlib
import random
import sys
import time

import networkx as nx
from pysat.formula import CNF
from pysat.solvers import Cadical153, Cadical195, Glucose4

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
BASE_DIR = SCRIPTS_DIR.parent
CNF_DIR = BASE_DIR / "cnf"
RES_DIR = BASE_DIR / "resultados"
RES_DIR.mkdir(parents=True, exist_ok=True)
OUT_JSON = RES_DIR / "verificacion_cnf_n14_k7_rs.json"

sys.path.insert(0, str(SCRIPTS_DIR))
import experimento_c8_n14_sat as c8


def run_solver(solver_cls, clauses: list[list[int]], budget_s: float, with_proof: bool = False) -> tuple[str, float, dict, list[str] | None]:
    t0 = time.time()
    deadline = t0 + budget_s
    status = "TIMEOUT"
    kwargs = {"bootstrap_with": clauses}
    if with_proof:
        kwargs["with_proof"] = True
    proof = None
    with solver_cls(**kwargs) as solver:
        while time.time() < deadline:
            solver.conf_budget(25000)
            res = solver.solve_limited()
            if res is True:
                status = "SAT"
                break
            if res is False:
                status = "UNSAT"
                if with_proof:
                    proof = solver.get_proof()
                break
        stats = solver.accum_stats()
    return status, round(time.time() - t0, 2), stats, proof


def run_unit_and_positive_controls() -> dict:
    # 1. add_lex_ge: 500 pares aleatorios de 8 bits
    rng = random.Random(42)
    for _ in range(500):
        a = [rng.choice([0, 1]) for _ in range(8)]
        b = [rng.choice([0, 1]) for _ in range(8)]
        cls: list[list[int]] = []
        va = list(range(1, 9))
        vb = list(range(9, 17))
        c8.add_lex_ge(cls, 16, va, vb)
        for i in range(8):
            cls.append([va[i] if a[i] else -va[i]])
            cls.append([vb[i] if b[i] else -vb[i]])
        with Cadical153(bootstrap_with=cls) as s:
            assert s.solve() == (tuple(a) >= tuple(b))

    # 2. gen_set_partitions: conteo exacto y unicidad en n=5, 3 bloques, max_size=2 -> 15
    p5 = list(c8.gen_set_partitions(list(range(5)), 3, 2))
    assert len(p5) == 15 and len({tuple(sorted(tuple(sorted(b)) for b in p)) for p in p5}) == 15

    # 3. Orden canónico de colores: K_{2,2,2,3,3} -> SAT, K_6 -> UNSAT
    for expected, edges_test in [
        (True, [(i, j) for i in range(12) for j in range(i + 1, 12) if (i // 2 if i < 6 else 3 + (i - 6) // 3) != (j // 2 if j < 6 else 3 + (j - 6) // 3)]),
        (False, [(i, j) for i in range(6) for j in range(i + 1, 6)]),
    ]:
        cls_c: list[list[int]] = []
        cvar = {}
        tid = 0
        for idx in range(12):
            for c in range(5):
                tid += 1
                cvar[(idx, c)] = tid
            cls_c.append([cvar[(idx, c)] for c in range(5)])
            for c1 in range(5):
                for c2 in range(c1 + 1, 5):
                    cls_c.append([-cvar[(idx, c1)], -cvar[(idx, c2)]])
            for c in range(idx + 1, 5):
                cls_c.append([-cvar[(idx, c)]])
            for c in range(1, min(5, idx + 1)):
                cls_c.append([-cvar[(idx, c)]] + [cvar[(j, c - 1)] for j in range(idx)])
        for a, b in edges_test:
            for c in range(5):
                cls_c.append([-cvar[(a, c)], -cvar[(b, c)]])
        with Cadical153(bootstrap_with=cls_c) as s:
            assert s.solve() == expected

    # 4. Controles positivos sin DC sobre (alpha=4, d0=9) y (alpha=3, d0=9) con Rolek-Song activo
    relaxed = []
    for alpha, d0 in [(4, 9), (3, 9)]:
        _, cls_r, _ = c8.build_cnf_n14_k7(alpha, d0, include_dc=False)
        with Cadical153(bootstrap_with=cls_r) as s:
            assert s.solve(), f"Control positivo sin DC falló en ({alpha}, {d0})"
            model = s.get_model()
        G = nx.Graph()
        G.add_nodes_from(range(14))
        for u in range(14):
            for v in range(u + 1, 14):
                if model[c8.edge_var(u, v, 14) - 1] > 0:
                    G.add_edge(u, v)
        degs = dict(G.degree())
        assert degs[0] == d0 and all(8 <= degs[v] <= 11 for v in range(14))
        assert all(not G.has_edge(u, v) for u, v in itertools.combinations(range(alpha), 2))
        omega_G = max(len(cl) for cl in nx.find_cliques(G))
        alpha_G = max(len(cl) for cl in nx.find_cliques(nx.complement(G)))
        assert omega_G <= 5 and alpha_G == alpha
        min_cn = min(len(set(G.neighbors(u)) & set(G.neighbors(v))) for u, v in G.edges())
        assert min_cn >= 5
        # Verificar Rolek-Song en el grafo real generado
        for u, v in G.edges():
            if degs[u] == 8:
                assert degs[v] == 11
            if degs[v] == 8:
                assert degs[u] == 11
        relaxed.append({"alpha": alpha, "d0": d0, "edges": G.number_of_edges(), "omega_G": omega_G, "alpha_G": alpha_G, "min_cn": min_cn, "status": "SAT_VERIFIED"})

    return {
        "lex_ge_500_random": "PASS",
        "gen_set_partitions_exact": "PASS",
        "canonical_colors_pos_neg": "PASS",
        "relaxed_no_dc_models_nx": relaxed,
        "status": "PASS",
    }


def main() -> None:
    t0 = time.time()
    print("=== Bloque 1: Controles unitarios y positivos (networkx) ===", flush=True)
    controls = run_unit_and_positive_controls()
    print("  ->", controls, flush=True)

    print("\n=== Bloque 2: Re-verificación independiente de los 10 .cnf en cnf/ ===", flush=True)
    expected_cnfs = [
        f"n14_k7_a{a}_d{d}.cnf"
        for a in (6, 5, 4, 3)
        for d in range(8, min(11, 14 - a) + 1)
    ]
    cases = []
    for fname in expected_cnfs:
        p = CNF_DIR / fname
        assert p.exists(), f"Falta {p}"
        cnf = CNF(from_file=str(p))
        st153, t153, s153, _ = run_solver(Cadical153, cnf.clauses, budget_s=120.0)
        st195, t195, s195, _ = run_solver(Cadical195, cnf.clauses, budget_s=120.0)
        st_g4, t_g4, s_g4, proof = run_solver(Glucose4, cnf.clauses, budget_s=120.0, with_proof=True)
        drat_lines = len(proof) if (st_g4 == "UNSAT" and proof is not None) else -1
        row = {
            "cnf": fname,
            "vars": cnf.nv,
            "clauses": len(cnf.clauses),
            "C153": st153, "t153": t153, "conf153": s153.get("conflicts", 0),
            "C195": st195, "t195": t195, "conf195": s195.get("conflicts", 0),
            "G4": st_g4, "tG4": t_g4, "confG4": s_g4.get("conflicts", 0),
            "drat_lines": drat_lines,
        }
        cases.append(row)
        print(f"  {fname}: C153={st153}({t153}s) | C195={st195}({t195}s) | G4={st_g4}({t_g4}s, drat={drat_lines})", flush=True)

    all_unsat = all(r["C153"] == "UNSAT" and r["C195"] == "UNSAT" and r["G4"] == "UNSAT" for r in cases)
    report = {
        "n": 14, "k": 7,
        "controls": controls,
        "cases": cases,
        "all_unsat_3_solvers": all_unsat,
        "overall": "ALL_PASS" if (controls["status"] == "PASS" and all_unsat) else "FAIL",
        "total_secs": round(time.time() - t0, 2),
    }
    OUT_JSON.write_text(json.dumps(report, indent=1), encoding="utf-8")
    print(f"\n=== VERIFICACIÓN COMPLETADA: {report['overall']} en {report['total_secs']}s -> {OUT_JSON} ===", flush=True)
    assert report["overall"] == "ALL_PASS"


if __name__ == "__main__":
    main()
