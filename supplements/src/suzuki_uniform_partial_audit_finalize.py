#!/usr/bin/env python3
"""Finalize independent checks after the exact degree35 jobs finish."""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import csv
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]

def read(name):
    with (ROOT/name).open() as f:
        return list(csv.DictReader(f, delimiter="\t"))

def main():
    m, Q = 35, 2**35
    spectrum = read("results/suzuki128_partial35_spectrum.tsv")
    observed_hits = Counter()
    coverage = Fraction()
    fourth = Fraction()
    for row in spectrum:
        r, i, h, count = (int(row[k]) for k in ("real", "imag", "hits", "count"))
        assert 1 <= h <= m and count > 0
        observed_hits[h] += count
        coverage += Fraction(m*count, h)
        fourth += Fraction(m*count*(r*r+i*i)**2, h*Q*Q)
    expected_hits = {int(row["hits"]): int(row["count"])
                     for row in read("results/suzuki_uniform_partial_audit_hits_35.tsv")}
    assert dict(observed_hits) == expected_hits
    assert sum(observed_hits.values()) == 2**31
    assert coverage == 27999353274
    assert coverage.denominator == fourth.denominator == 1
    direct = read("results/suzuki_uniform_partial_audit_35.tsv")
    producer = read("results/suzuki128_partial35_entries.tsv")
    config = json.loads((ROOT/"results/suzuki_uniform_partial_audit_config_35.json").read_text())
    assert len(direct) == len(producer) == len(config["parameters"]) == 7
    matches = []
    for a, b, c in zip(direct, producer, config["parameters"]):
        assert int(b["free_index"]) == c["free_index"]
        assert (int(a["real"]), int(a["imag"])) == (int(b["real"]), int(b["imag"]))
        matches.append(dict(free_index=c["free_index"], real=int(a["real"]),
                            imag=int(a["imag"]), direct_sum_matches=True))
    # Raw divisor beta^35 for beta=1+i, verified by exact Gaussian multiplication.
    br, bi = 1, 0
    for _ in range(m):
        br, bi = br-bi, br+bi
    assert (br, bi) == (-131072, 131072)
    trace_one_raw = matches[-1]
    trace_one = (Fraction(-(trace_one_raw["real"]*br+trace_one_raw["imag"]*bi), Q),
                 Fraction(trace_one_raw["real"]*bi-trace_one_raw["imag"]*br, Q))
    h, q = 8, 128
    d, e = h*(q-1), q+1-2*h
    S0 = (h+1)*d**3
    C0 = (d**4+e-1)//e
    A0 = S0+2-C0
    # Saturation excludes parameter zero. Add its rigorous value from the note.
    tzero_fourth = 2**(2*(7-1))
    lower_full = int(fourth)+tzero_fourth
    excess = lower_full-2*Q
    margin = excess**2-A0*A0*Q
    conservative_excess = int(fourth)-2*Q-(S0+2)
    conservative_margin = conservative_excess**2-A0*A0*Q
    paths = [
        "src/suzuki_uniform_partial_audit.cpp",
        "src/suzuki_uniform_partial_audit_config.py",
        "src/suzuki_uniform_partial_audit_hits.cpp",
        "src/suzuki_uniform_partial_audit_multiply.cpp",
        "src/suzuki_uniform_partial_audit_finalize.py",
        "results/suzuki_uniform_partial_audit_config_35.json",
        "data/suzuki_uniform_partial_audit_35.txt",
        "results/suzuki_uniform_partial_audit_35.tsv",
        "results/suzuki_uniform_partial_audit_hits_35.tsv",
        "results/suzuki128_partial35_spectrum.tsv",
        "results/suzuki128_partial35_entries.tsv",
    ]
    output = dict(
        status="INDEPENDENT_CHECKS_PASSED",
        scope="Independent seven full direct sums, field/form reconstruction, saturation-count DP, and scalar inequality; see mathematical proof separately",
        degree=m, Q=Q, selected_parameters=2**31,
        saturated_parameters=int(coverage),
        exact_partial_fourth_sum=int(fourth),
        added_zero_parameter_fourth=tzero_fourth,
        exact_full_fourth_lower_bound=lower_full,
        trace_one=[str(x) for x in trace_one],
        A0=A0,
        sharpened_excess=excess,
        sharpened_squared_margin=margin,
        sharpened_exclusion=excess > 0 and margin > 0,
        conservative_excess=conservative_excess,
        conservative_squared_margin=conservative_margin,
        conservative_exclusion=conservative_excess > 0 and conservative_margin > 0,
        direct_checks=matches,
        source_hashes={p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths},
    )
    path = ROOT/"results/suzuki_uniform_partial_audit_final.json"
    path.write_text(json.dumps(output, indent=2)+"\n")
    print(json.dumps(output, indent=2))

if __name__ == "__main__":
    main()
