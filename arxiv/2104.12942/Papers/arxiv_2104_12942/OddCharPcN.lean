module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqiang Wang, Dabin Zheng, "Several
   classes of PcN power functions over finite fields", arXiv:2104.12942 (v1),
   https://arxiv.org/abs/2104.12942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12942.OddCharOneModFour
public import Papers.arxiv_2104_12942.OddCharThreeModFour

/-!
# Classification of $(-1)$-$\mathrm{PcN}$ Power Functions in Odd Characteristic

This module re-exports the odd-characteristic $(-1)$-$\mathrm{PcN}$ classification theorems of
Wang and Zheng (`arXiv:2104.12942v1`):

- `OddCharThreeModFour`: `oddChar_three_mod_four_isPcN_iff` and
  `oddChar_three_mod_four_examples` ($p^m \equiv 3 \pmod{4}$).
- `OddCharOneModFour`: `oddChar_one_mod_four_isPcN` and
  `oddChar_one_mod_four_examples` ($p^m \equiv 1 \pmod{4}$).

## Main declarations

- `oddChar_three_mod_four_isPcN_iff`, `oddChar_three_mod_four_examples`
- `oddChar_one_mod_four_isPcN`, `oddChar_one_mod_four_examples`

## Source correspondence

- `main.tex` (Section 4).

## Formalization Notes

See `Papers/arxiv_2104_12942/Errata.lean`.
-/
