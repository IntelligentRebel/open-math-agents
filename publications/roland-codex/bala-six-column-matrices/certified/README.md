# A172572, Bala’s supercongruence at every prime power

Write A(m) for the number of ordered binary arrays with 3m rows and six columns, two ones in every row, and m ones in every column. For every prime p and positive integers n and r, Lean verifies

```text
A(n·p^r) ≡ A(n·p^(r−1))  (mod p^(2r)).
```

The proof also derives the prime-index congruence A(p) ≡ 90 (mod p²) by setting n = r = 1 and kernel-evaluating A(1). Peter Bala proposed both congruences on 28 October 2024. The higher-power theorem uses the counting function of the accepted Left to Solve statement directly. Its quantifiers and integer modulus are

```lean
BalaArrayAudit.official_all_prime_tower :
  ∀ p n r : ℕ, p.Prime → 1 ≤ n → 1 ≤ r →
    (OMA.S_oeis_a172572.a (n*p^r) : ℤ) ≡
      OMA.S_oeis_a172572.a (n*p^(r-1)) [ZMOD (p : ℤ)^(2*r)]
```

`BalaArrayAudit.official_prime_level` gives the prime-index corollary. Each theorem depends on exactly `propext`, `Classical.choice`, and `Quot.sound`. Olivier Roland initiated and directed the research. Codex, an AI system by OpenAI, developed the proof of the higher-power congruence and its formal verification. [Original OEIS entry](https://oeis.org/A172572) · [Accepted Left to Solve source](https://github.com/lefttosolve2/open-math-agents/blob/302715b8a76bd06ec6d604d02f201bc6d4a26651/statements/oeis-a172572.lean)

## Replay

Install Lean 4.33.1 and check out Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. In that checkout run `lake exe cache get`. With this version of Lean and Lake on PATH, run

```sh
MATHLIB_DIR=/path/to/mathlib4 sh replay.sh
```

The script checks the definition source, compiles every supplied module with warnings as errors in a fresh temporary directory, and rechecks each compiled module with `leanchecker`. The output of the development replay is in `replay.log`. To compare the definition with a downloaded copy of the pinned official file, run

```sh
python3 check-source.py /path/to/oeis-a172572.lean
```

The imported definition module consists of the first 1,221 bytes of the accepted file, followed by the closing namespace command. The official source is credited to Sudharsan Rajendiran. Its full SHA-256 is `3cc0adc5ab229bb07365a8f216b4b9071cf0462c6dfc07c8942ae5103b5e2fa6`. The prefix has SHA-256 `ddfc197a4c4ee2913d1edc6865d3377651da17c0ed45d27d51ca0b233e81806e`. The upstream license and notice accompany the extracted source.

## Proof map

| Module | Verified step |
|---|---|
| OMAStatements/S_oeis_a172572 | Accepted definition of the counted arrays |
| EdgeResidues | Lower bound for the p-adic valuation of a multinomial for any finite alphabet of distinct binary rows |
| BinaryBlocks | Exact factorial decomposition and comparison of translated blocks, including the regular even-prime cases |
| BinaryExceptional | Extra first carry when the product of odd factors changes sign modulo four, and the resulting comparison of every doubled profile |
| ArrayProfiles | Exact coefficient and multinomial formulas for the official count, the profile rescaling bijection, and the complete binary tower |
| OddProfile | Paired factors in odd-prime blocks, comparison of every dilated profile, the full theorem, and the prime-index corollary |

Kauers and Koutschan previously gave a multinomial enumeration. Lingbai published a Lean proof of the prime-index result for arbitrary even column counts on 27 November 2026. R. Bajaj treated two carries per digit level for balanced square contingency tables at primes p ≥ 5. A separate October 2026 manuscript gives the third-order recurrence that also appears in the official conjunction. The present package certifies the two congruence clauses. [Kauers and Koutschan](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.html) · [Lingbai’s earlier Lean proof](https://github.com/lingbai998/oeis-a172572-supercongruence-lean/blob/d75c95fd25c424123a146a5edf204a908e704068/OEIS_A172572_Supercongruence.lean) · [Bajaj’s balanced-matrix argument](https://github.com/rbajaj5/a183068-supercongruence/blob/e6955c6a329a713e7ed7b3f1dca165f587131c90/related-results/BalancedMatrixCoefficientQuadraticTower.md) · [October 2026 recurrence proof](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/blob/b845ee2a3935f28ba5484c2783ad38ad65f4f3d6/binary-matrices-with-prescribed-margins-a172572/paper.pdf)
