# A Minimal Non-Multiplicity-Free Permutation in S_14 and a Disproof of the Billey-Pawlowski Conjecture (OEIS A224287)

**Authors:** Shubham Milind Phal and Gemini (Google DeepMind)  
**License:** Apache-2.0  
**Toolchain:** `leanprover/lean4:v4.35.0-rc2` (Mathlib `v4.35.0-rc2`)

## Overview

This repository provides a self-contained, purely deductive Lean 4 / Mathlib disproof of
Conjecture 3 of Sara C. Billey and Brendan Pawlowski (*J. Combin. Theory Ser. A* **127** (2014),
85-120, `doi:10.1016/j.jcta.2014.05.003`; `arXiv:1304.7870v2`) and the conjecture recorded in
[OEIS A224287](https://oeis.org/A224287) (Sara Billey, April 4, 2013; restated open in Billey,
Gao, and Pawlowski, `arXiv:2506.21064v1`, June 26, 2025, and entry `P0045` of B. E. Tenner's
*Database of Permutation Pattern Avoidance*).

We refute the $S_{11}$ pattern bound, even when strengthened to $k \le 13$, by proving that the
$321$-avoiding permutation

$$w_{14} = [4, 5, 6, 1, 2, 3, 9, 10, 13, 14, 7, 8, 11, 12] \in S_{14}$$

(with $21$ inversions and Stanley symmetric function $s_{(3,3,3)}\, s_{(4,4,2,2)}$) is not
multiplicity-free---admitting two distinct Edelman-Greene tableaux on the staircase
$(6, 5, 4, 3, 2, 1)$---whereas every pattern $v \in S_k$ ($k \le 13$) contained in $w_{14}$ is
multiplicity-free, via a complete first-principles Edelman-Greene proof of the
rectangle-plus-fat-hook criterion (matching the rectangle-by-fat-hook case of Stembridge, *Ann.
Comb.* **5** (2001), 113-121, Theorem 3.1). The qualitative finiteness question remains open.

## Repository Structure

| Path | Lines | Description |
|---|---:|---|
| `OeisA224287.lean` | 6,488 | Complete disproof using 4 Mathlib imports: `multiplicityFree_rect_directSum_fatHook_iff` (`#L6176`), `exists_minimal_non_multiplicityFree_14` (`#L6437`), and `oeis_a224287` (`#L6456`) |
| `Challenge.lean` | 207 | Standalone pure-Mathlib statement module for independent `comparator` verification |
| `Solution.lean` | 3 | Solution entry module importing `OeisA224287` |
| `comparator.json` | 17 | Configuration for kernel + `nanoda` verification of all 3 exported theorems |
| `paper/oeis_a224287.tex` / `.pdf` | 26 pp | Self-contained AMS mathematical exposition aligned with the Lean 4 declarations |
| `formalization.yaml` | — | Palomar metadata record (schema `v0.4`) |

## Building and Verification

```bash
lake exe cache get
lake build
```

All three exported theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`, with
zero `sorry`, zero custom axioms, and zero computational reflection.
