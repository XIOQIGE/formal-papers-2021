module

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, Ferruh Ozbudak,
   "Complete b-symbol weight distribution of some irreducible cyclic codes", arXiv:2110.00805
   (v1), https://arxiv.org/abs/2110.00805. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Preliminaries for $b$-Symbol Weight Distributions of Irreducible Cyclic Codes

This module formalizes the foundational algebraic, field-theoretic, and coding-theoretic
preliminaries for the study of $b$-symbol Hamming weight distributions of irreducible cyclic codes
over odd-characteristic finite fields (`arXiv:2110.00805v1`, Section 2 and the extended-codeword
weight scaling identity of Section 4):

1. **Standing parameter identities and primitive element generation**: divisibility and parity
   consequences `two_dvd_N`, `even_N`, and `N_dvd_two_mul_card_sub_one` of
   $\gcd((q^r - 1)/(q - 1), N) = 2$, the strict length bound `finrank_lt_length` ($r < n$),
   primitivity `isPrimitiveRoot_pow_N` of $\eta^N$, and simple field generation
   `adjoin_pow_N_eq_top` ($\mathbb{F}_q(\eta^N) = \mathbb{F}_{q^r}$).
2. **Trace codewords, irreducible cyclic trace code, and extended codewords**: definitions and
   linearity/membership APIs for `codeword` ($c(a)$), `traceCode` ($C$), and `extCodeword`
   ($\hat{c}(a)$).
3. **Irreducibility, dimension, and minimality of $C$**: injectivity of $a \mapsto c(a)$
   (`codeword_injective`), cyclicity (`isCyclicCode_traceCode`), dimension and cardinality
   (`finrank_traceCode`, `natCard_traceCode`), generator-polynomial representation
   (`traceCode_eq_cyclicCodeOfGenPoly_div_reverse`), and minimality as a nonzero cyclic subcode
   (`isMinimalCyclic_traceCode`).
4. **Extended-to-base weight scaling**: exact $N$-fold scaling between the $b$-symbol and Hamming
   weights of $c(a)$ and $\hat{c}(a)$ (`mul_bSymbolWeight_codeword`, `mul_hammingNorm_codeword`).
5. **Projective representative set $\mathcal{P}(b)$ and square-count invariant $\mu(b)$**: linear
   independence of $\{1, \eta^N, \dots, \eta^{(b-1)N}\}$ (`linearIndependent_pow_N`), the
   projective representative set `projSet` with membership, nonvanishing, cardinality, and unique
   $\mathbb{F}_q^\times$-coset decomposition (`mem_projSet_iff`, `zero_notMem_projSet`,
   `card_projSet`, `existsUnique_units_smul_projSet`), explicit descriptions for $b = 2, 3$
   (`projSet_two`, `projSet_three`), the square-count invariant `mu`, and its exact determination
   at $b = r$ (`two_mul_mu_finrank`, `mu_finrank_eq`).
6. **Ding--Zhang--Ge $b$-symbol Singleton bound and MDS $b$-symbol codes**: the nonlinear
   $b$-symbol Singleton bound `natCard_le_pow_sub_bSymbolMinDist_add` and the `IsBSymbolMDS`
   predicate.

## Main declarations

* `Papers.arxiv_2110_00805.two_dvd_N`, `Papers.arxiv_2110_00805.even_N`,
  `Papers.arxiv_2110_00805.N_dvd_two_mul_card_sub_one`,
  `Papers.arxiv_2110_00805.finrank_lt_length`,
  `Papers.arxiv_2110_00805.isPrimitiveRoot_pow_N`,
  `Papers.arxiv_2110_00805.adjoin_pow_N_eq_top`.
* `Papers.arxiv_2110_00805.codeword`, `Papers.arxiv_2110_00805.traceCode`,
  `Papers.arxiv_2110_00805.extCodeword`.
* `Papers.arxiv_2110_00805.codeword_injective`,
  `Papers.arxiv_2110_00805.isCyclicCode_traceCode`,
  `Papers.arxiv_2110_00805.finrank_traceCode`,
  `Papers.arxiv_2110_00805.natCard_traceCode`,
  `Papers.arxiv_2110_00805.traceCode_eq_cyclicCodeOfGenPoly_div_reverse`,
  `Papers.arxiv_2110_00805.isMinimalCyclic_traceCode`.
* `Papers.arxiv_2110_00805.mul_bSymbolWeight_codeword`,
  `Papers.arxiv_2110_00805.mul_hammingNorm_codeword`.
* `Papers.arxiv_2110_00805.linearIndependent_pow_N`,
  `Papers.arxiv_2110_00805.projSet`, `Papers.arxiv_2110_00805.projSet_two`,
  `Papers.arxiv_2110_00805.projSet_three`, `Papers.arxiv_2110_00805.mu`,
  `Papers.arxiv_2110_00805.two_mul_mu_finrank`, `Papers.arxiv_2110_00805.mu_finrank_eq`.
* `Papers.arxiv_2110_00805.natCard_le_pow_sub_bSymbolMinDist_add`,
  `Papers.arxiv_2110_00805.IsBSymbolMDS`.

## Source correspondence

* `main.tex` (Section 2, lines 150--265, and Section 4,
  lines 400--409):
  * Standing assumptions (lines 152--173): `two_dvd_N`, `even_N`, `N_dvd_two_mul_card_sub_one`,
    `finrank_lt_length`, `isPrimitiveRoot_pow_N`, `adjoin_pow_N_eq_top`.
  * Ding--Zhang--Ge $b$-symbol Singleton bound and MDS $b$-symbol codes (lines 191--194):
    `natCard_le_pow_sub_bSymbolMinDist_add`, `IsBSymbolMDS`.
  * Trace codewords $c(a)$ and code $C$ (lines 195--208): `codeword`, `traceCode`.
  * Lemma 2.1 (`lemma.C.irreducible`, lines 212--214): `codeword_injective`,
    `isCyclicCode_traceCode`, `finrank_traceCode`, `natCard_traceCode`,
    `traceCode_eq_cyclicCodeOfGenPoly_div_reverse`, `isMinimalCyclic_traceCode`.
  * Definition 2.2 (`definition.set.P.b`, lines 219--226) and Example 2.1 (lines 228--238):
    `linearIndependent_pow_N`, `projSet`, `projSet_two`, `projSet_three`.
  * Definition 2.3 (`definition.mu.b`, lines 241--246): `mu`.
  * Lemma 2.4 (`lemma.determine.mu.b.is.r`, lines 249--265): `two_mul_mu_finrank`, `mu_finrank_eq`.
  * Extended codeword $\hat{c}(a)$ and equation (6) (lines 400--409): `extCodeword`,
    `mul_bSymbolWeight_codeword`, `mul_hammingNorm_codeword`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_00805

/-! ### 1. Standing Parameter Identities and Primitive Element Generation -/

section StandingParameters

/-- Under the standing hypothesis `Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2`,
`2` divides `N`. -/
theorem two_dvd_N {F E : Type*} [Fintype F] [Fintype E] {N : ℕ}
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) :
    2 ∣ N :=
  hgcd ▸ Nat.gcd_dvd_right _ N

/-- Under the standing hypothesis `Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2`,
`N` is even. -/
theorem even_N {F E : Type*} [Fintype F] [Fintype E] {N : ℕ}
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) :
    Even N :=
  even_iff_two_dvd.mpr (two_dvd_N hgcd)

/-- If `n * N = Fintype.card E - 1` and
`Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2`, then `N` divides
`2 * (Fintype.card F - 1)`. -/
theorem N_dvd_two_mul_card_sub_one {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) :
    N ∣ 2 * (Fintype.card F - 1) := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  have hcardE : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hdvd : Fintype.card F - 1 ∣ Fintype.card E - 1 := by
    rw [hcardE]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Fintype.card F) 1 (Module.finrank F E)
  set M := (Fintype.card E - 1) / (Fintype.card F - 1)
  have hM_mul : M * (Fintype.card F - 1) = n * N := by
    rw [Nat.div_mul_cancel hdvd, hnN]
  have h2M : 2 ∣ M := hgcd ▸ Nat.gcd_dvd_left M N
  have h2N : 2 ∣ N := two_dvd_N hgcd
  have hcop : Nat.Coprime (N / 2) (M / 2) := by
    have h := Nat.coprime_div_gcd_div_gcd (m := M) (n := N) (by omega)
    rw [hgcd] at h
    exact h.symm
  have hmul_half : (M / 2) * (Fintype.card F - 1) = (N / 2) * n := by
    have h2 : 2 * ((M / 2) * (Fintype.card F - 1)) = 2 * ((N / 2) * n) := by
      calc
        2 * ((M / 2) * (Fintype.card F - 1))
            = (2 * (M / 2)) * (Fintype.card F - 1) := by ring
        _ = M * (Fintype.card F - 1) := by rw [Nat.mul_div_cancel' h2M]
        _ = n * N := hM_mul
        _ = n * (2 * (N / 2)) := by rw [Nat.mul_div_cancel' h2N]
        _ = 2 * ((N / 2) * n) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  have hn_dvd : N / 2 ∣ Fintype.card F - 1 :=
    hcop.dvd_of_dvd_mul_left ⟨n, hmul_half⟩
  calc
    N = 2 * (N / 2) := (Nat.mul_div_cancel' h2N).symm
    _ ∣ 2 * (Fintype.card F - 1) := Nat.mul_dvd_mul_left 2 hn_dvd

private lemma two_mul_mul_sub_one_lt_pow_sub_one {q r : ℕ} (hq : 3 ≤ q) (hr : 3 ≤ r) :
    2 * r * (q - 1) < q ^ r - 1 := by
  induction r, hr using Nat.le_induction with
  | base =>
    have h1 : 1 ≤ q := by omega
    have h3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q h1
    zify [h1, h3]
    push_cast
    have hq3 : (0 : ℤ) ≤ (q : ℤ) - 3 := by omega
    have hpos : (0 : ℤ) < ((q : ℤ) - 3) * ((q : ℤ) ^ 2 + 3 * (q : ℤ) + 3) + 14 := by positivity
    linarith [show (q : ℤ) ^ 3 - 1 - 2 * 3 * ((q : ℤ) - 1) =
      ((q : ℤ) - 3) * ((q : ℤ) ^ 2 + 3 * (q : ℤ) + 3) + 14 by ring]
  | succ k hk ih =>
    have h1 : 1 ≤ q := by omega
    have hk1 : 1 ≤ q ^ k := Nat.one_le_pow k q h1
    have hk2 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q h1
    zify [h1, hk1, hk2] at ih ⊢
    rw [pow_succ']
    have hq3 : (0 : ℤ) ≤ (q : ℤ) - 3 := by omega
    have hqk : (0 : ℤ) ≤ (q : ℤ) ^ k := by positivity
    have hq1 : (0 : ℤ) ≤ (q : ℤ) - 1 := by omega
    have hk4 : (0 : ℤ) ≤ 4 * (k : ℤ) - 2 := by omega
    have hstep1 : (0 : ℤ) ≤ ((q : ℤ) - 3) * (q : ℤ) ^ k := mul_nonneg hq3 hqk
    have hstep2 : (0 : ℤ) ≤ (4 * (k : ℤ) - 2) * ((q : ℤ) - 1) := mul_nonneg hk4 hq1
    linarith [show (q : ℤ) * (q : ℤ) ^ k - 1 - 2 * ((k : ℤ) + 1) * ((q : ℤ) - 1) =
      ((q : ℤ) - 3) * (q : ℤ) ^ k + 3 * ((q : ℤ) ^ k - 1 - 2 * (k : ℤ) * ((q : ℤ) - 1)) +
        (4 * (k : ℤ) - 2) * ((q : ℤ) - 1) + 2 by ring]

/-- In odd characteristic `p ≠ 2`, if `r = Module.finrank F E ≥ 2`, `n * N = Fintype.card E - 1`,
and `Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2`, then `r < n`. -/
theorem finrank_lt_length {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] (hp_odd : p ≠ 2) {r n N : ℕ}
    (hr_ge : 2 ≤ r) (hdeg : Module.finrank F E = r) (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) :
    r < n := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  obtain ⟨e, _, hq⟩ := FiniteField.card F p
  have hp_ge : 3 ≤ p := by
    have hp2 := (Fact.out : p.Prime).two_le
    omega
  have hq_ge : 3 ≤ Fintype.card F := by
    calc
      3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp_ge 1
      _ ≤ p ^ (e : ℕ) := Nat.pow_le_pow_right (by omega) e.2
      _ = Fintype.card F := hq.symm
  have hcardE : Fintype.card E = Fintype.card F ^ r := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := E), hdeg]
  have hN_dvd : N ∣ 2 * (Fintype.card F - 1) := N_dvd_two_mul_card_sub_one hnN hgcd
  have hN_le : N ≤ 2 * (Fintype.card F - 1) := Nat.le_of_dvd (by omega) hN_dvd
  by_cases hr2 : r = 2
  · subst hr2
    by_cases hq3 : Fintype.card F = 3
    · have hE9 : Fintype.card E = 9 := by rw [hcardE, hq3]; rfl
      have hN4 : N ∣ 4 := by simpa [hq3] using hN_dvd
      have hgcd4 : Nat.gcd 4 N = 2 := by simpa [hE9, hq3] using hgcd
      have hN2 : N = 2 := by rw [← Nat.gcd_eq_right hN4, hgcd4]
      rw [hN2, hE9] at hnN
      omega
    · have hq4 : 4 ≤ Fintype.card F := by omega
      by_contra hle
      have hn2 : n ≤ 2 := by omega
      have hmul_le : n * N ≤ 2 * (2 * (Fintype.card F - 1)) := Nat.mul_le_mul hn2 hN_le
      rw [hnN, hcardE] at hmul_le
      have h1 : 1 ≤ Fintype.card F := by omega
      have h2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ h1
      zify [h1, h2] at hmul_le
      have hq4z : (0 : ℤ) ≤ (Fintype.card F : ℤ) - 4 := by omega
      have hqz : (0 : ℤ) ≤ (Fintype.card F : ℤ) := by positivity
      have hpos : (0 : ℤ) < ((Fintype.card F : ℤ) - 4) * (Fintype.card F : ℤ) + 3 := by
        positivity
      linarith [show (Fintype.card F : ℤ) ^ 2 - 1 - 2 * (2 * ((Fintype.card F : ℤ) - 1)) =
        ((Fintype.card F : ℤ) - 4) * (Fintype.card F : ℤ) + 3 by ring]
  · have hr3 : 3 ≤ r := by omega
    by_contra hle
    have hnr : n ≤ r := by omega
    have hmul_le : n * N ≤ 2 * r * (Fintype.card F - 1) := by
      calc
        n * N ≤ r * (2 * (Fintype.card F - 1)) := Nat.mul_le_mul hnr hN_le
        _ = 2 * r * (Fintype.card F - 1) := by ring
    have hlt := two_mul_mul_sub_one_lt_pow_sub_one hq_ge hr3
    rw [hnN, hcardE] at hmul_le
    omega

/-- If `0 < n`, `n * N = Fintype.card E - 1`, and `η` is a primitive `(Fintype.card E - 1)`-th root
of unity in `E`, then `η ^ N` is a primitive `n`-th root of unity in `E`. -/
theorem isPrimitiveRoot_pow_N {E : Type*} [Field E] [Fintype E] {n N : ℕ} (hn_pos : 0 < n)
    (hnN : n * N = Fintype.card E - 1) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    IsPrimitiveRoot (η ^ N) n := by
  have h1 : 1 < Fintype.card E := Fintype.one_lt_card
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, mul_zero] at hnN
    omega
  refine IsPrimitiveRoot.mk_of_lt (η ^ N) hn_pos ?_ fun l hl0 hln ↦ ?_
  · rw [← pow_mul, mul_comm N n, hnN]
    exact hη.pow_eq_one
  · rw [← pow_mul]
    exact hη.pow_ne_one_of_pos_of_lt (Nat.mul_pos hN_pos hl0).ne'
      (by rw [← hnN, mul_comm n N]; exact Nat.mul_lt_mul_of_pos_left hln hN_pos)

/-- If `n * N = Fintype.card E - 1`, `Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2`,
and `η` is a primitive `(Fintype.card E - 1)`-th root of unity in `E`, then `η ^ N` generates `E`
over `F`. -/
theorem adjoin_pow_N_eq_top {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    IntermediateField.adjoin F ({η ^ N} : Set E) = ⊤ := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  have hcardE_pow : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank (K := F) (V := E)
  set K : IntermediateField F E := IntermediateField.adjoin F ({η ^ N} : Set E)
  set d := Module.finrank F K
  set r := Module.finrank F E
  set q := Fintype.card F
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hE_gt : 1 < Fintype.card E := Fintype.one_lt_card
  have hd_dvd : d ∣ r := by
    simpa only [d, r, IntermediateField.finrank_top'] using
      IntermediateField.finrank_dvd_of_le_right (le_top : K ≤ ⊤)
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_le : d ≤ r := Nat.le_of_dvd Module.finrank_pos hd_dvd
  rw [IntermediateField.eq_iff_finrank_eq, IntermediateField.finrank_top']
  by_contra hdr
  have hd_lt : d < r := lt_of_le_of_ne hd_le hdr
  obtain ⟨k, hk⟩ := hd_dvd
  have hk_ge : 2 ≤ k := by
    by_contra hk_lt
    have hk_le : k ≤ 1 := by omega
    have : r ≤ d := by
      calc
        r = d * k := hk
        _ ≤ d * 1 := Nat.mul_le_mul_left d hk_le
        _ = d := mul_one d
    omega
  have hmem : η ^ N ∈ K := IntermediateField.subset_adjoin F ({η ^ N} : Set E) rfl
  have hpow_d : (η ^ N) ^ (q ^ d) = η ^ N := by
    have h := (IntermediateField.mem_iff_pow_natCard_pow_finrank K (η ^ N)).mp hmem
    rwa [Nat.card_eq_fintype_card] at h
  have hη0 : η ≠ 0 := by
    rintro rfl
    have hp := hη.pow_eq_one
    rw [zero_pow (by omega)] at hp
    exact zero_ne_one hp
  have hηN0 : η ^ N ≠ 0 := pow_ne_zero N hη0
  have hpow_sub : η ^ (N * (q ^ d - 1)) = 1 := by
    have hqd_pos : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
    apply mul_right_cancel₀ hηN0
    rw [← pow_add, ← Nat.mul_add_one, Nat.sub_add_cancel hqd_pos, pow_mul, hpow_d, one_mul]
  rw [← hnN] at hη
  have hdvd_N : n * N ∣ N * (q ^ d - 1) := hη.dvd_of_pow_eq_one (N * (q ^ d - 1)) hpow_sub
  rw [hnN, hcardE_pow] at hdvd_N
  have hdvd_qr : q ^ d - 1 ∣ q ^ r - 1 := by
    rw [hk, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ d) 1 k
  have hdvd_qd : q - 1 ∣ q ^ d - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 d
  set A := (q ^ r - 1) / (q ^ d - 1)
  have hA_mul : A * (q ^ d - 1) = q ^ r - 1 := Nat.div_mul_cancel hdvd_qr
  have hqd_sub_pos : 0 < q ^ d - 1 := by
    have h2 : 2 ≤ q ^ d := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ q ^ 1 := Nat.pow_le_pow_left hq_gt 1
        _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd_pos
    omega
  have hA_dvd_N : A ∣ N := by
    rw [← hA_mul] at hdvd_N
    exact Nat.dvd_of_mul_dvd_mul_right hqd_sub_pos hdvd_N
  have hA_dvd_M : A ∣ (Fintype.card E - 1) / (q - 1) := by
    rw [hcardE_pow]
    set B := (q ^ d - 1) / (q - 1)
    have hB_mul : B * (q - 1) = q ^ d - 1 := Nat.div_mul_cancel hdvd_qd
    have hAB : (A * B) * (q - 1) = q ^ r - 1 := by
      calc
        (A * B) * (q - 1) = A * (B * (q - 1)) := by ring
        _ = A * (q ^ d - 1) := by rw [hB_mul]
        _ = q ^ r - 1 := hA_mul
    rw [← hAB, Nat.mul_div_cancel _ (by omega)]
    exact dvd_mul_right A B
  have hA_dvd_2 : A ∣ 2 := by
    rw [← hgcd]
    exact Nat.dvd_gcd hA_dvd_M hA_dvd_N
  have hA_le_2 : A ≤ 2 := Nat.le_of_dvd (by decide) hA_dvd_2
  have hA_ge_3 : 3 ≤ A := by
    have h2d_le_r : 2 * d ≤ r := by
      rw [hk, mul_comm 2 d]
      exact Nat.mul_le_mul_left d hk_ge
    have hpow_le : q ^ (2 * d) ≤ q ^ r := Nat.pow_le_pow_right (by omega) h2d_le_r
    have hprod_le : (q ^ d + 1) * (q ^ d - 1) ≤ A * (q ^ d - 1) := by
      rw [hA_mul]
      have h1 : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
      have h2 : 1 ≤ q ^ (2 * d) := Nat.one_le_pow (2 * d) q (by omega)
      have h3 : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
      zify [h1, h2, h3] at hpow_le ⊢
      linarith [show ((q : ℤ) ^ d + 1) * ((q : ℤ) ^ d - 1) = (q : ℤ) ^ (2 * d) - 1 by
        rw [pow_mul']; ring]
    have hqd1_le : q ^ d + 1 ≤ A := Nat.le_of_mul_le_mul_right hprod_le hqd_sub_pos
    have h2_le_qd : 2 ≤ q ^ d := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ q ^ 1 := Nat.pow_le_pow_left hq_gt 1
        _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd_pos
    omega
  omega

end StandingParameters

/-! ### 2. Codewords, Trace Code, and Extended Codewords -/

section CodewordsAndCode

/-- The trace codeword `c(a) ∈ F ^ n` associated to `a ∈ E`, with `i`-th coordinate
`Algebra.trace F E (a * (η ^ N) ^ i)`. -/
noncomputable def codeword (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (n N : ℕ) (η : E) (a : E) : Fin n → F :=
  TauCeti.cyclicEvalMap n (η ^ N) (Algebra.trace F E) a

/-- Definitional expansion of `codeword`. -/
theorem codeword_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (n N : ℕ) (η : E) (a : E) :
    codeword F n N η a = TauCeti.cyclicEvalMap n (η ^ N) (Algebra.trace F E) a := rfl

/-- Coordinate evaluation of `codeword`. -/
@[simp, grind =]
theorem codeword_apply (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (n N : ℕ) (η : E) (a : E) (i : Fin n) :
    codeword F n N η a i = Algebra.trace F E (a * (η ^ N) ^ (i : ℕ)) :=
  TauCeti.cyclicEvalMap_apply n (η ^ N) (Algebra.trace F E) a i

/-- Evaluating `codeword` at `0` produces the zero word. -/
@[simp]
theorem codeword_zero (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (n N : ℕ) (η : E) :
    codeword F n N η 0 = 0 :=
  map_zero (TauCeti.cyclicEvalMap n (η ^ N) (Algebra.trace F E))

/-- `codeword` preserves addition. -/
@[simp]
theorem codeword_add (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (n N : ℕ) (η : E) (a b : E) :
    codeword F n N η (a + b) = codeword F n N η a + codeword F n N η b :=
  map_add (TauCeti.cyclicEvalMap n (η ^ N) (Algebra.trace F E)) a b

/-- `codeword` preserves `F`-scalar multiplication. -/
@[simp]
theorem codeword_smul (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (n N : ℕ) (η : E) (c : F) (a : E) :
    codeword F n N η (c • a) = c • codeword F n N η a :=
  map_smul (TauCeti.cyclicEvalMap n (η ^ N) (Algebra.trace F E)) c a

/-- The `F`-linear trace code `C = {c(a) : a ∈ E}` of length `n`. -/
noncomputable def traceCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (n N : ℕ) (η : E) : TauCeti.LinearCode F (Fin n) :=
  TauCeti.cyclicEvalCode n (η ^ N) (Algebra.trace F E)

/-- Definitional expansion of `traceCode`. -/
theorem traceCode_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (n N : ℕ) (η : E) :
    traceCode F n N η = TauCeti.cyclicEvalCode n (η ^ N) (Algebra.trace F E) := rfl

/-- Membership characterization for `traceCode`. -/
@[simp, grind =]
theorem mem_traceCode_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n N : ℕ} {η : E} {v : Fin n → F} :
    v ∈ traceCode F n N η ↔ ∃ a : E, codeword F n N η a = v :=
  TauCeti.mem_cyclicEvalCode_iff

/-- Every trace codeword `codeword F n N η a` belongs to `traceCode F n N η`. -/
theorem codeword_mem_traceCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (n N : ℕ) (η : E) (a : E) :
    codeword F n N η a ∈ traceCode F n N η :=
  TauCeti.cyclicEvalMap_mem_cyclicEvalCode n (η ^ N) (Algebra.trace F E) a

/-- The extended codeword `ĉ(a) ∈ F ^ (|E| - 1)` associated to `a ∈ E`, with `i`-th coordinate
`Algebra.trace F E (a * (η ^ N) ^ i)`. -/
noncomputable def extCodeword (F : Type*) {E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (N : ℕ) (η : E) (a : E) : Fin (Fintype.card E - 1) → F :=
  TauCeti.cyclicEvalMap (Fintype.card E - 1) (η ^ N) (Algebra.trace F E) a

/-- Definitional expansion of `extCodeword`. -/
theorem extCodeword_def (F : Type*) {E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (N : ℕ) (η : E) (a : E) :
    extCodeword F N η a =
      TauCeti.cyclicEvalMap (Fintype.card E - 1) (η ^ N) (Algebra.trace F E) a := rfl

/-- Coordinate evaluation of `extCodeword`. -/
@[simp, grind =]
theorem extCodeword_apply (F : Type*) {E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (N : ℕ) (η : E) (a : E) (i : Fin (Fintype.card E - 1)) :
    extCodeword F N η a i = Algebra.trace F E (a * (η ^ N) ^ (i : ℕ)) :=
  TauCeti.cyclicEvalMap_apply (Fintype.card E - 1) (η ^ N) (Algebra.trace F E) a i

end CodewordsAndCode

/-! ### 3. Irreducibility, Dimension, and Minimality of the Trace Code -/

section TraceCodeStructure

/-- Under the standing assumptions, the trace codeword map `a ↦ codeword F n N η a` is injective.
-/
theorem codeword_injective {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hn_pos : 0 < n) (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    Function.Injective (codeword F n N η) := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  have hpow : (η ^ N) ^ n = 1 := (isPrimitiveRoot_pow_N hn_pos hnN hη).pow_eq_one
  exact TauCeti.cyclicEvalMap_trace_injective hpow (adjoin_pow_N_eq_top hnN hgcd hη)

/-- When `0 < n`, `n * N = Fintype.card E - 1`, and `η` is a primitive `(Fintype.card E - 1)`-th
root of unity, `traceCode F n N η` is a cyclic code. -/
theorem isCyclicCode_traceCode {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]
    {n N : ℕ} (hn_pos : 0 < n) (hnN : n * N = Fintype.card E - 1) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    TauCeti.IsCyclicCode (traceCode F n N η) := by
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  have hpow : (η ^ N) ^ n = 1 := (isPrimitiveRoot_pow_N hn_pos hnN hη).pow_eq_one
  exact TauCeti.isCyclicCode_cyclicEvalCode hpow (Algebra.trace F E)

/-- Under the standing assumptions, `Module.finrank F (traceCode F n N η) = Module.finrank F E`.
-/
theorem finrank_traceCode {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hn_pos : 0 < n) (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    Module.finrank F (traceCode F n N η) = Module.finrank F E := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  have hpow : (η ^ N) ^ n = 1 := (isPrimitiveRoot_pow_N hn_pos hnN hη).pow_eq_one
  exact TauCeti.finrank_cyclicEvalCode_eq_finrank hpow (adjoin_pow_N_eq_top hnN hgcd hη)
    (Algebra.trace_ne_zero F E)

/-- Under the standing assumptions, `Nat.card (traceCode F n N η) = Fintype.card E`. -/
theorem natCard_traceCode {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hn_pos : 0 < n) (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    Nat.card (traceCode F n N η) = Fintype.card E := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  rw [Module.natCard_eq_pow_finrank (K := F) (V := traceCode F n N η),
    finrank_traceCode hn_pos hnN hgcd hη,
    ← Module.natCard_eq_pow_finrank (K := F) (V := E),
    Nat.card_eq_fintype_card]

/-- The minimal polynomial `minpoly F (η ^ N)` is irreducible over `F`, and `traceCode F n N η`
equals the cyclic code generated by `(X ^ n - 1) / (minpoly F (η ^ N)).reverse`. -/
theorem traceCode_eq_cyclicCodeOfGenPoly_div_reverse {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hn_pos : 0 < n) (hnN : n * N = Fintype.card E - 1) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    Irreducible (minpoly F (η ^ N)) ∧
      traceCode F n N η =
        TauCeti.cyclicCodeOfGenPoly n ((Polynomial.X ^ n - 1) / (minpoly F (η ^ N)).reverse) := by
  have _ : Finite E := Finite.of_fintype E
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  have hpow : (η ^ N) ^ n = 1 := (isPrimitiveRoot_pow_N hn_pos hnN hη).pow_eq_one
  refine ⟨minpoly.irreducible (Algebra.IsIntegral.isIntegral (η ^ N)), ?_⟩
  exact TauCeti.cyclicEvalCode_eq_cyclicCodeOfGenPoly_div_reverse hpow (Algebra.trace_ne_zero F E)

/-- `traceCode F n N η` is a minimal nonzero cyclic code: any nonzero cyclic linear subcode `D`
contained in `traceCode F n N η` equals `traceCode F n N η`. -/
theorem isMinimalCyclic_traceCode {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hn_pos : 0 < n) (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {D : TauCeti.LinearCode F (Fin n)}
    (hD_le : D ≤ traceCode F n N η) (hD_cyc : TauCeti.IsCyclicCode D) (hD_ne : D ≠ ⊥) :
    D = traceCode F n N η := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  have hpow : (η ^ N) ^ n = 1 := (isPrimitiveRoot_pow_N hn_pos hnN hη).pow_eq_one
  have hadj : IntermediateField.adjoin F ({η ^ N} : Set E) = ⊤ := adjoin_pow_N_eq_top hnN hgcd hη
  obtain ⟨v, hvD, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD_ne
  obtain ⟨a, rfl⟩ := mem_traceCode_iff.mp (hD_le hvD)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hv0 (codeword_zero F n N η)
  set ζ : E := (η ^ N)⁻¹
  have hpred : (η ^ N) ^ (n - 1) = ζ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hn_pos]
    exact hpow
  have hk : ∀ k : ℕ, codeword F n N η (a * ζ ^ k) ∈ D := by
    intro k
    induction k with
    | zero => simpa using hvD
    | succ k ih =>
      have hshift := hD_cyc _ ih
      rw [codeword_def, TauCeti.cyclicShift_cyclicEvalMap hpow, ← codeword_def, hpred] at hshift
      simpa only [pow_succ, mul_assoc] using hshift
  have hpoly : ∀ p : Polynomial F, codeword F n N η (a * Polynomial.aeval ζ p) ∈ D := by
    intro p
    refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun k c ↦ ?_)
    · rw [map_add, mul_add, codeword_add]
      exact D.add_mem hp hq
    · rw [Polynomial.aeval_monomial]
      have hsm : a * (algebraMap F E c * ζ ^ k) = c • (a * ζ ^ k) := by
        rw [Algebra.smul_def]
        ring
      rw [hsm, codeword_smul]
      exact D.smul_mem c (hk k)
  have hadj_zeta : IntermediateField.adjoin F ({ζ} : Set E) = ⊤ := by
    have hηN_mem : η ^ N ∈ IntermediateField.adjoin F ({ζ} : Set E) := by
      have hinv : ζ⁻¹ = η ^ N := inv_inv (η ^ N)
      rw [← hinv]
      exact inv_mem (IntermediateField.subset_adjoin F ({ζ} : Set E) rfl)
    exact eq_top_iff.mpr (hadj ▸ IntermediateField.adjoin_simple_le_iff.mpr hηN_mem)
  have hsurj : ∀ y : E, ∃ p : Polynomial F, Polynomial.aeval ζ p = y := by
    intro y
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) ζ)
    let ysub : IntermediateField.adjoin F ({ζ} : Set E) :=
      ⟨y, hadj_zeta ▸ IntermediateField.mem_top⟩
    have hrepr : ysub ∈ Submodule.span F (Set.range pb.basis) := by
      rw [pb.basis.span_eq]
      trivial
    suffices h : ∀ u : IntermediateField.adjoin F ({ζ} : Set E),
        u ∈ Submodule.span F (Set.range pb.basis) →
          ∃ p : Polynomial F, Polynomial.aeval ζ p = (u : E) from h ysub hrepr
    intro u hu
    refine Submodule.span_induction ?_ ⟨0, map_zero _⟩
      (fun u₁ u₂ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]; rfl⟩)
      (fun c u₁ _ ⟨p₁, hp₁⟩ ↦ ⟨c • p₁, by rw [map_smul, hp₁]; rfl⟩) hu
    rintro _ ⟨j, rfl⟩
    refine ⟨Polynomial.X ^ (j : ℕ), ?_⟩
    rw [map_pow, Polynomial.aeval_X, pb.basis_eq_pow j]
    change ζ ^ (j : ℕ) = (IntermediateField.adjoin F ({ζ} : Set E)).val (pb.gen ^ (j : ℕ))
    rw [map_pow, IntermediateField.adjoin.powerBasis_gen]
    rfl
  refine le_antisymm hD_le fun w hw ↦ ?_
  obtain ⟨b, rfl⟩ := mem_traceCode_iff.mp hw
  obtain ⟨p, hp⟩ := hsurj (a⁻¹ * b)
  have hmul : a * Polynomial.aeval ζ p = b := by
    rw [hp, mul_inv_cancel_left₀ ha0]
  simpa only [hmul] using hpoly p

end TraceCodeStructure

/-! ### 4. Extended-to-Base Weight Scaling -/

section ExtendedWeightScaling

private lemma pow_mod_eq_of_pow_eq_one {M : Type*} [Monoid M] {z : M} {m : ℕ}
    (hz : z ^ m = 1) (k : ℕ) :
    z ^ (k % m) = z ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

/-- The $b$-symbol weight of the extended codeword `extCodeword F N η a` is `N` times the
$b$-symbol weight of `codeword F n N η a`, for every `b : ℕ`. -/
theorem mul_bSymbolWeight_codeword {F E : Type*} [Field F] [DecidableEq F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hn_pos : 0 < n) (hnN : n * N = Fintype.card E - 1)
    {η : E} (hη_pow : η ^ (Fintype.card E - 1) = 1) (b : ℕ) (a : E) :
    N * TauCeti.bSymbolWeight b (codeword F n N η a) =
      TauCeti.bSymbolWeight b (extCodeword F N η a) := by
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  have hM_pos : 0 < Fintype.card E - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have _ : NeZero (Fintype.card E - 1) := ⟨hM_pos.ne'⟩
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, mul_zero] at hnN
    omega
  have hηN_M : (η ^ N) ^ (Fintype.card E - 1) = 1 := by
    rw [← pow_mul, mul_comm N _, pow_mul, hη_pow, one_pow]
  have hηN_n : (η ^ N) ^ n = 1 := by
    rw [← pow_mul, mul_comm N n, hnN, hη_pow]
  let π : Fin (Fintype.card E - 1) → Fin n := fun i ↦ ⟨i.1 % n, Nat.mod_lt i.1 hn_pos⟩
  have hread_eq : ∀ i : Fin (Fintype.card E - 1),
      TauCeti.bSymbolRead b (Fintype.card E - 1) (extCodeword F N η a) i =
        TauCeti.bSymbolRead b n (codeword F n N η a) (π i) := by
    intro i
    ext j
    rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val,
      extCodeword_apply, codeword_apply]
    dsimp only [π]
    rw [pow_mod_eq_of_pow_eq_one hηN_M, Nat.mod_add_mod, pow_mod_eq_of_pow_eq_one hηN_n]
  have hfib_card : ∀ r : Fin n,
      (Finset.univ.filter fun i : Fin (Fintype.card E - 1) ↦ π i = r).card = N := by
    intro r
    have hN_card : N = (Finset.univ : Finset (Fin N)).card := by simp
    rw [hN_card]
    refine Finset.card_bij
      (fun (i : Fin (Fintype.card E - 1)) _ ↦ (⟨i.1 / n, by
        have hlt : i.1 < n * N := by rw [hnN]; exact i.2
        exact Nat.div_lt_of_lt_mul (mul_comm n N ▸ hlt)⟩ : Fin N))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ hdiv ↦ ?_)
      (fun q _ ↦ ?_)
    · have hr₁ : i₁.1 % n = r.1 := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
      have hr₂ : i₂.1 % n = r.1 := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
      have hd : i₁.1 / n = i₂.1 / n := congrArg Fin.val hdiv
      exact Fin.ext ((Nat.div_add_mod i₁.1 n).symm.trans
        (by rw [hd, hr₁, ← hr₂, Nat.div_add_mod]))
    · have hlt : q.1 * n + r.1 < n * N := by
        have hq : q.1 + 1 ≤ N := q.2
        have h1 : q.1 * n + r.1 < (q.1 + 1) * n := by
          rw [add_mul, one_mul]
          exact Nat.add_lt_add_left r.2 _
        exact lt_of_lt_of_le h1 (by rw [mul_comm n N]; exact Nat.mul_le_mul_right n hq)
      refine ⟨⟨q.1 * n + r.1, by rw [← hnN]; exact hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine Fin.ext ?_
        dsimp only [π]
        rw [Nat.mul_add_mod_of_lt r.2]
      · refine Fin.ext ?_
        dsimp only
        rw [mul_comm q.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt r.2, add_zero]
  let S_base := Finset.univ.filter fun r : Fin n ↦
    TauCeti.bSymbolRead b n (codeword F n N η a) r ≠ 0
  let S_ext := Finset.univ.filter fun i : Fin (Fintype.card E - 1) ↦
    TauCeti.bSymbolRead b (Fintype.card E - 1) (extCodeword F N η a) i ≠ 0
  have hS_eq : S_ext = S_base.biUnion fun r ↦
      Finset.univ.filter fun i : Fin (Fintype.card E - 1) ↦ π i = r := by
    ext i
    simp only [S_ext, S_base, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hi
      exact ⟨π i, hread_eq i ▸ hi, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      rwa [hread_eq i]
  rw [TauCeti.bSymbolWeight_def, TauCeti.bSymbolWeight_def, hammingNorm, hammingNorm]
  change N * S_base.card = S_ext.card
  rw [hS_eq, Finset.card_biUnion]
  · simp_rw [hfib_card]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    exact hne (h1.symm.trans h2)

/-- The Hamming weight of `extCodeword F N η a` is `N` times the Hamming weight of
`codeword F n N η a`. -/
theorem mul_hammingNorm_codeword {F E : Type*} [Field F] [DecidableEq F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hn_pos : 0 < n) (hnN : n * N = Fintype.card E - 1)
    {η : E} (hη_pow : η ^ (Fintype.card E - 1) = 1) (a : E) :
    N * hammingNorm (codeword F n N η a) = hammingNorm (extCodeword F N η a) := by
  rw [← TauCeti.bSymbolWeight_one, ← TauCeti.bSymbolWeight_one]
  exact mul_bSymbolWeight_codeword hn_pos hnN hη_pow 1 a

end ExtendedWeightScaling

/-! ### 5. Projective Representative Set $\mathcal{P}(b)$ and Square-Count Invariant $\mu(b)$ -/

section ProjectiveSetAndMu

/-- For `b ≤ Module.finrank F E`, the first `b` powers `1, η ^ N, ..., η ^ ((b - 1) * N)` are
linearly independent over `F`. -/
theorem linearIndependent_pow_N {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {b : ℕ} (hb : b ≤ Module.finrank F E) :
    LinearIndependent F (fun i : Fin b ↦ (η ^ N) ^ (i : ℕ)) := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  have hadj : IntermediateField.adjoin F ({η ^ N} : Set E) = ⊤ := adjoin_pow_N_eq_top hnN hgcd hη
  have hint : IsIntegral F (η ^ N) := Algebra.IsIntegral.isIntegral (η ^ N)
  let pb := IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim = Module.finrank F E := by
    rw [← pb.finrank, hadj, IntermediateField.finrank_top']
  have hli_pow : LinearIndependent F (fun j : Fin pb.dim ↦ (η ^ N) ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_sub : ∑ j : Fin pb.dim, g j • pb.basis j = 0 := by
      apply Subtype.ext
      change (IntermediateField.adjoin F ({η ^ N} : Set E)).val
        (∑ j : Fin pb.dim, g j • pb.basis j) = 0
      rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
      rw [map_smul, pb.basis_eq_pow j, map_pow, IntermediateField.adjoin.powerBasis_gen]
      rfl
    exact Fintype.linearIndependent_iff.mp pb.basis.linearIndependent g hg_sub
  exact hli_pow.comp (Fin.castLE (hdim ▸ hb)) (Fin.castLE_injective (hdim ▸ hb))

/-- The projective representative set $\mathcal{P}(b) \subseteq E$ consisting of monic-leading
`F`-linear combinations of `1, η ^ N, ..., η ^ ((b - 1) * N)`. -/
def projSet (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (N : ℕ) (η : E) (b : ℕ) : Finset E :=
  (Finset.univ : Finset (Fin b)).biUnion fun j ↦
    (Finset.univ : Finset (Fin (b - 1 - j.1) → F)).image fun x ↦
      (η ^ N) ^ j.1 + ∑ k : Fin (b - 1 - j.1), x k • (η ^ N) ^ (j.1 + 1 + k.1)

/-- Definitional expansion of `projSet`. -/
theorem projSet_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (N : ℕ) (η : E) (b : ℕ) :
    projSet F N η b =
      (Finset.univ : Finset (Fin b)).biUnion fun j ↦
        (Finset.univ : Finset (Fin (b - 1 - j.1) → F)).image fun x ↦
          (η ^ N) ^ j.1 + ∑ k : Fin (b - 1 - j.1), x k • (η ^ N) ^ (j.1 + 1 + k.1) := rfl

private lemma sum_fin_split_at {E : Type*} [AddCommMonoid E] {b : ℕ} (j : Fin b) (f : Fin b → E) :
    ∑ m : Fin b, f m =
      (∑ m ∈ Finset.univ.filter (fun m : Fin b ↦ m.1 < j.1), f m) +
        f j +
        ∑ k : Fin (b - 1 - j.1), f ⟨j.1 + 1 + k.1, by omega⟩ := by
  classical
  have hpart : (Finset.univ : Finset (Fin b)) =
      (Finset.univ.filter fun m : Fin b ↦ m.1 < j.1) ∪
        ({j} ∪ (Finset.univ : Finset (Fin (b - 1 - j.1))).image
          fun k ↦ ⟨j.1 + 1 + k.1, by omega⟩) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      Finset.mem_singleton, Finset.mem_image, true_iff]
    rcases lt_trichotomy m.1 j.1 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr (Or.inl (Fin.ext heq))
    · refine Or.inr (Or.inr ⟨⟨m.1 - (j.1 + 1), by omega⟩, Fin.ext ?_⟩)
      dsimp only
      omega
  have hdisj1 : Disjoint (Finset.univ.filter fun m : Fin b ↦ m.1 < j.1)
      ({j} ∪ (Finset.univ : Finset (Fin (b - 1 - j.1))).image
        fun k ↦ ⟨j.1 + 1 + k.1, by omega⟩) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have hlt : m.1 < j.1 := (Finset.mem_filter.mp hm1).2
    rcases Finset.mem_union.mp hm2 with hmj | hmk
    · rw [Finset.mem_singleton.mp hmj] at hlt
      exact lt_irrefl _ hlt
    · rcases Finset.mem_image.mp hmk with ⟨k, -, rfl⟩
      dsimp only at hlt
      omega
  have hdisj2 : Disjoint ({j} : Finset (Fin b))
      ((Finset.univ : Finset (Fin (b - 1 - j.1))).image fun k ↦ ⟨j.1 + 1 + k.1, by omega⟩) := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, -, hk⟩
    have hv := congrArg Fin.val hk
    dsimp only at hv
    omega
  have hinj : Function.Injective (fun k : Fin (b - 1 - j.1) ↦
      (⟨j.1 + 1 + k.1, by omega⟩ : Fin b)) := by
    intro k₁ k₂ h
    have hv := congrArg Fin.val h
    dsimp only at hv
    exact Fin.ext (by omega)
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h), add_assoc]

/-- Characterization of `projSet`: `θ ∈ projSet F N η b` iff `θ = ∑ k : Fin b, c k • (η ^ N) ^ k`
for some `c : Fin b → F` whose first nonzero coordinate is `c j = 1`. -/
theorem mem_projSet_iff {F E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] {N : ℕ} {η : E} {b : ℕ} {θ : E} :
    θ ∈ projSet F N η b ↔
      ∃ (j : Fin b) (c : Fin b → F),
        (∀ k : Fin b, k < j → c k = 0) ∧ c j = 1 ∧ θ = ∑ k : Fin b, c k • (η ^ N) ^ (k : ℕ) := by
  classical
  constructor
  · intro hθ
    rw [projSet_def, Finset.mem_biUnion] at hθ
    obtain ⟨j, -, hx_mem⟩ := hθ
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hx_mem
    let c : Fin b → F := fun m ↦
      if hm : m.1 < j.1 then 0 else if hm_eq : m.1 = j.1 then 1 else x ⟨m.1 - (j.1 + 1), by omega⟩
    refine ⟨j, c, fun m hm ↦ ?_, ?_, ?_⟩
    · have hm' : m.1 < j.1 := hm
      simp only [c]
      split_ifs
      rfl
    · simp only [c]
      split_ifs with hlt
      · exact absurd hlt (lt_irrefl _)
      · rfl
    · rw [sum_fin_split_at j (fun m ↦ c m • (η ^ N) ^ (m : ℕ))]
      have hpre : ∑ m ∈ Finset.univ.filter (fun m : Fin b ↦ m.1 < j.1),
          c m • (η ^ N) ^ (m : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hlt : m.1 < j.1 := (Finset.mem_filter.mp hm).2
        simp only [c]
        split_ifs
        exact zero_smul _ _
      have hmid : c j • (η ^ N) ^ (j : ℕ) = (η ^ N) ^ j.1 := by
        simp only [c]
        split_ifs with hlt
        · exact absurd hlt (lt_irrefl _)
        · exact one_smul _ _
      have hpost : ∑ k : Fin (b - 1 - j.1),
          c ⟨j.1 + 1 + k.1, by omega⟩ • (η ^ N) ^ (j.1 + 1 + k.1) =
            ∑ k : Fin (b - 1 - j.1), x k • (η ^ N) ^ (j.1 + 1 + k.1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [c]
        split_ifs with h1 h2
        · omega
        · omega
        · exact congrArg (fun z ↦ z • (η ^ N) ^ (j.1 + 1 + k.1))
            (congrArg x (Fin.ext (by dsimp only; omega)))
      rw [hpre, hmid, hpost, zero_add]
  · rintro ⟨j, c, hlt, hj1, rfl⟩
    rw [projSet_def, Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ j, Finset.mem_image.mpr
      ⟨fun k ↦ c ⟨j.1 + 1 + k.1, by omega⟩, Finset.mem_univ _, ?_⟩⟩
    rw [sum_fin_split_at j (fun m ↦ c m • (η ^ N) ^ (m : ℕ))]
    have hpre : ∑ m ∈ Finset.univ.filter (fun m : Fin b ↦ m.1 < j.1),
        c m • (η ^ N) ^ (m : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [hlt m (Finset.mem_filter.mp hm).2, zero_smul]
    rw [hpre, hj1, one_smul, zero_add]

/-- When `1, η ^ N, ..., η ^ ((b - 1) * N)` are linearly independent over `F`,
`0 ∉ projSet F N η b`. -/
theorem zero_notMem_projSet {F E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] {N : ℕ} {η : E} {b : ℕ}
    (hli : LinearIndependent F (fun i : Fin b ↦ (η ^ N) ^ (i : ℕ))) :
    (0 : E) ∉ projSet F N η b := by
  intro h0
  obtain ⟨j, c, -, hj1, hc0⟩ := mem_projSet_iff.mp h0
  have hcz : c j = 0 := Fintype.linearIndependent_iff.mp hli c hc0.symm j
  exact one_ne_zero (hj1.symm.trans hcz)

/-- Every nonzero element of the span of `1, η ^ N, ..., η ^ ((b - 1) * N)` decomposes uniquely as
`u • θ` with `u : Fˣ` and `θ ∈ projSet F N η b`. -/
theorem existsUnique_units_smul_projSet {F E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] {N : ℕ} {η : E} {b : ℕ}
    (hli : LinearIndependent F (fun i : Fin b ↦ (η ^ N) ^ (i : ℕ)))
    {v : E} (hv : v ∈ Submodule.span F (Set.range fun i : Fin b ↦ (η ^ N) ^ (i : ℕ)))
    (hv0 : v ≠ 0) :
    ∃! p : Fˣ × projSet F N η b, (p.1 : F) • (p.2 : E) = v := by
  classical
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
  have hne : (Finset.univ.filter fun k : Fin b ↦ d k ≠ 0).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv0
    rw [← hd]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : d k = 0 := by
      by_contra hdk
      have hmem : k ∈ Finset.univ.filter fun k : Fin b ↦ d k ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hdk⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty k hmem
    rw [hk0, zero_smul]
  let supp := Finset.univ.filter fun k : Fin b ↦ d k ≠ 0
  let j : Fin b := supp.min' hne
  have hj_ne : d j ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem supp hne)).2
  have hj_lt : ∀ k : Fin b, k < j → d k = 0 := by
    intro k hk
    by_contra hdk
    have hmem : k ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hdk⟩
    exact not_le_of_gt hk (Finset.min'_le supp k hmem)
  let u : Fˣ := Units.mk0 (d j) hj_ne
  let c : Fin b → F := fun k ↦ (d j)⁻¹ * d k
  let θ : E := ∑ k : Fin b, c k • (η ^ N) ^ (k : ℕ)
  have hθ_mem : θ ∈ projSet F N η b := by
    refine mem_projSet_iff.mpr ⟨j, c, fun k hk ↦ ?_, ?_, rfl⟩
    · simp only [c, hj_lt k hk, mul_zero]
    · simp only [c, inv_mul_cancel₀ hj_ne]
  have huθ : (u : F) • θ = v := by
    rw [← hd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [u, c, Units.val_mk0, smul_smul, mul_inv_cancel_left₀ hj_ne]
  refine ⟨(u, ⟨θ, hθ_mem⟩), huθ, ?_⟩
  rintro ⟨u', ⟨θ', hθ'⟩⟩ hEq
  obtain ⟨j', c', hlt', hj1', rfl⟩ := mem_projSet_iff.mp hθ'
  have hlin : ∑ k : Fin b, ((u' : F) * c' k - (u : F) * c k) • (η ^ N) ^ (k : ℕ) = 0 := by
    have hsub : (u' : F) • ∑ k : Fin b, c' k • (η ^ N) ^ (k : ℕ) -
        (u : F) • ∑ k : Fin b, c k • (η ^ N) ^ (k : ℕ) = 0 := by
      rw [hEq, huθ, sub_self]
    rw [← hsub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_smul, mul_smul, mul_smul]
  have hcoeff : ∀ k : Fin b, (u' : F) * c' k = (u : F) * c k := fun k ↦
    sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hlin k)
  have hc_lt : ∀ k : Fin b, k < j → c k = 0 := fun k hk ↦ by
    simp only [c, hj_lt k hk, mul_zero]
  have hcj : c j = 1 := by simp only [c, inv_mul_cancel₀ hj_ne]
  have hj_eq : j' = j := by
    rcases lt_trichotomy j' j with h1 | h2 | h3
    · have hc := hcoeff j'
      rw [hj1', mul_one, hc_lt j' h1, mul_zero] at hc
      exact absurd hc (Units.ne_zero u')
    · exact h2
    · have hc := hcoeff j
      rw [hlt' j h3, mul_zero, hcj, mul_one] at hc
      exact absurd hc.symm (Units.ne_zero u)
  subst hj_eq
  have hu_eq : u' = u := by
    have hc := hcoeff j
    rw [hj1', mul_one, hcj, mul_one] at hc
    exact Units.ext hc
  subst hu_eq
  have hc_eq : c' = c := funext fun k ↦ mul_left_cancel₀ (Units.ne_zero u) (hcoeff k)
  subst hc_eq
  rfl

/-- Cardinality of `projSet F N η b`: both `(Fintype.card F - 1) * (projSet F N η b).card =
Fintype.card F ^ b - 1` and
`(projSet F N η b).card = (Fintype.card F ^ b - 1) / (Fintype.card F - 1)`. -/
theorem card_projSet {F E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] {N : ℕ} {η : E} {b : ℕ}
    (hli : LinearIndependent F (fun i : Fin b ↦ (η ^ N) ^ (i : ℕ))) :
    (Fintype.card F - 1) * (projSet F N η b).card = Fintype.card F ^ b - 1 ∧
      (projSet F N η b).card = (Fintype.card F ^ b - 1) / (Fintype.card F - 1) := by
  classical
  have _ : Finite F := Finite.of_fintype F
  let V : Submodule F E := Submodule.span F (Set.range fun i : Fin b ↦ (η ^ N) ^ (i : ℕ))
  have _ : Module.Finite F V := Module.Finite.span_of_finite F (Set.finite_range _)
  have _ : Finite V := Module.finite_of_finite F
  let _ := Fintype.ofFinite V
  have hV_dim : Module.finrank F V = b := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hV_card : Fintype.card V = Fintype.card F ^ b := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := V), hV_dim]
  let f : Fˣ × projSet F N η b → {v : V // v ≠ 0} := fun p ↦
    have hpV : (p.1 : F) • (p.2 : E) ∈ V := by
      obtain ⟨j, c, -, -, hc⟩ := mem_projSet_iff.mp p.2.2
      rw [hc, Finset.smul_sum]
      refine Submodule.sum_mem V fun k _ ↦ ?_
      rw [smul_smul]
      exact Submodule.smul_mem V _ (Submodule.subset_span ⟨k, rfl⟩)
    have hp0 : (⟨(p.1 : F) • (p.2 : E), hpV⟩ : V) ≠ 0 := by
      intro h0
      have hval : (p.1 : F) • (p.2 : E) = 0 := congrArg Subtype.val h0
      rcases smul_eq_zero.mp hval with hu | hθ
      · exact Units.ne_zero p.1 hu
      · exact zero_notMem_projSet hli (hθ ▸ p.2.2)
    ⟨⟨(p.1 : F) • (p.2 : E), hpV⟩, hp0⟩
  have hbij : Function.Bijective f := by
    rw [Function.bijective_iff_existsUnique]
    intro y
    have hy0 : (y.1 : E) ≠ 0 := fun h0 ↦ y.2 (Subtype.ext h0)
    obtain ⟨p, hp, huniq⟩ := existsUnique_units_smul_projSet hli y.1.2 hy0
    refine ⟨p, Subtype.ext (Subtype.ext hp), fun q hq ↦ huniq q ?_⟩
    exact congrArg (fun z : {v : V // v ≠ 0} ↦ (z.1 : E)) hq
  have hcard_eq : Nat.card (Fˣ × projSet F N η b) = Nat.card {v : V // v ≠ 0} :=
    Nat.card_congr (Equiv.ofBijective f hbij)
  have hlhs : Nat.card (Fˣ × projSet F N η b) =
      (Fintype.card F - 1) * (projSet F N η b).card := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units,
      Nat.card_eq_fintype_card, Fintype.card_coe]
  have hrhs : Nat.card {v : V // v ≠ 0} = Fintype.card F ^ b - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have herase : (Finset.univ.filter fun v : V ↦ v ≠ 0) = Finset.univ.erase (0 : V) := by
      ext v
      simp [Finset.mem_erase]
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV_card]
  have hprod : (Fintype.card F - 1) * (projSet F N η b).card = Fintype.card F ^ b - 1 := by
    rw [← hlhs, hcard_eq, hrhs]
  have hq_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  exact ⟨hprod, by rw [← hprod, Nat.mul_div_cancel_left _ hq_pos]⟩

/-- Explicit form of `projSet F N η 2`: `{1 + x • η ^ N | x ∈ F} ∪ {η ^ N}`. -/
theorem projSet_two (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (N : ℕ) (η : E) :
    projSet F N η 2 =
      ((Finset.univ : Finset F).image fun x ↦ 1 + x • η ^ N) ∪ {η ^ N} := by
  ext y
  simp only [projSet_def, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨j, x, rfl⟩
    fin_cases j <;> dsimp only
    · refine Or.inl ⟨x 0, ?_⟩
      simp
    · refine Or.inr ?_
      simp [Finset.univ_eq_empty]
  · rintro (⟨a, rfl⟩ | rfl)
    · refine ⟨0, fun _ ↦ a, ?_⟩
      simp
    · refine ⟨1, 0, ?_⟩
      simp [Finset.univ_eq_empty]

/-- Explicit form of `projSet F N η 3`:
`{1 + x₁ • η ^ N + x₂ • η ^ (2 * N) | x₁, x₂ ∈ F} ∪ {η ^ N + x • η ^ (2 * N) | x ∈ F} ∪
{η ^ (2 * N)}`. -/
theorem projSet_three (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (N : ℕ) (η : E) :
    projSet F N η 3 =
      ((Finset.univ : Finset (F × F)).image fun x ↦ 1 + x.1 • η ^ N + x.2 • η ^ (2 * N)) ∪
        ((Finset.univ : Finset F).image fun x ↦ η ^ N + x • η ^ (2 * N)) ∪
        {η ^ (2 * N)} := by
  ext y
  simp only [projSet_def, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_union, Finset.mem_singleton]
  have h2N : (η ^ N) ^ 2 = η ^ (2 * N) := by rw [← pow_mul, mul_comm]
  constructor
  · rintro ⟨j, x, rfl⟩
    rcases j with ⟨j, hj⟩
    dsimp only at x ⊢
    interval_cases j
    · refine Or.inl (Or.inl ⟨(x 0, x 1), ?_⟩)
      simp [Fin.sum_univ_two, h2N, add_assoc]
    · refine Or.inl (Or.inr ⟨x 0, ?_⟩)
      simp [h2N]
    · refine Or.inr ?_
      simp [Finset.univ_eq_empty, h2N]
  · rintro ((⟨a, rfl⟩ | ⟨a, rfl⟩) | rfl)
    · refine ⟨0, ![a.1, a.2], ?_⟩
      simp [Fin.sum_univ_two, h2N, add_assoc]
    · refine ⟨1, fun _ ↦ a, ?_⟩
      simp [h2N]
    · refine ⟨2, 0, ?_⟩
      simp [Finset.univ_eq_empty, h2N]

/-- The invariant `mu F N η b`, counting the number of elements in `projSet F N η b` that are
squares in `E`. -/
noncomputable def mu (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (N : ℕ) (η : E) (b : ℕ) : ℕ :=
  (@Finset.filter E (fun x ↦ IsSquare x) (Classical.decPred _) (projSet F N η b)).card

/-- Definitional expansion of `mu`. -/
theorem mu_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (N : ℕ) (η : E) (b : ℕ) :
    mu F N η b =
      (@Finset.filter E (fun x ↦ IsSquare x) (Classical.decPred _)
        (projSet F N η b)).card := rfl

/-- Filter-cardinality characterization of `mu` for any `DecidablePred` instance on `IsSquare`. -/
theorem mu_eq_card_filter (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (N : ℕ) (η : E) (b : ℕ)
    [DecidablePred fun x : E ↦ IsSquare x] :
    mu F N η b = ((projSet F N η b).filter fun x ↦ IsSquare x).card := by
  rw [mu_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- `mu F N η b` is at most `(projSet F N η b).card`. -/
theorem mu_le_card_projSet (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [DecidableEq E] [Algebra F E] (N : ℕ) (η : E) (b : ℕ) :
    mu F N η b ≤ (projSet F N η b).card := by
  rw [mu_def]
  exact @Finset.card_filter_le E (projSet F N η b) (fun x ↦ IsSquare x) (Classical.decPred _)

private lemma isSquare_mul_iff_of_isSquare {E : Type*} [Field E] {a : E} (ha : IsSquare a)
    (ha0 : a ≠ 0) (x : E) :
    IsSquare (a * x) ↔ IsSquare x := by
  obtain ⟨s, rfl⟩ := ha
  have hs0 : s ≠ 0 := fun h0 ↦ ha0 (by simp [h0])
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨s⁻¹ * t, ?_⟩
    calc
      x = (s * s)⁻¹ * (s * s * x) := by rw [inv_mul_cancel_left₀ (mul_ne_zero hs0 hs0)]
      _ = (s * s)⁻¹ * (t * t) := by rw [ht]
      _ = (s⁻¹ * t) * (s⁻¹ * t) := by rw [mul_inv]; ring
  · rintro ⟨t, rfl⟩
    exact ⟨s * t, by ring⟩

/-- When `Module.finrank F E` is even in odd characteristic, `2 * mu F N η (Module.finrank F E)`
equals `(projSet F N η (Module.finrank F E)).card`. -/
theorem two_mul_mu_finrank {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [CharP F p]
    (hp_odd : p ≠ 2) (heven : Even (Module.finrank F E)) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    2 * mu F N η (Module.finrank F E) = (projSet F N η (Module.finrank F E)).card := by
  classical
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  set r := Module.finrank F E
  have hli : LinearIndependent F (fun i : Fin r ↦ (η ^ N) ^ (i : ℕ)) :=
    linearIndependent_pow_N hnN hgcd hη le_rfl
  let V : Submodule F E := Submodule.span F (Set.range fun i : Fin r ↦ (η ^ N) ^ (i : ℕ))
  have hV_top : V = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hsmul_sq : ∀ (u : Fˣ) (θ : E), IsSquare ((u : F) • θ) ↔ IsSquare θ := by
    intro u θ
    rw [Algebra.smul_def]
    have hsq : IsSquare (algebraMap F E (u : F)) :=
      FiniteField.isSquare_algebraMap_of_two_dvd_finrank (even_iff_two_dvd.mp heven) (u : F)
    have hne : algebraMap F E (u : F) ≠ 0 := by
      rw [ne_eq, map_eq_zero]
      exact Units.ne_zero u
    exact isSquare_mul_iff_of_isSquare hsq hne θ
  let g : Fˣ × {θ : projSet F N η r // IsSquare (θ : E)} → {v : E // v ≠ 0 ∧ IsSquare v} :=
    fun p ↦
      ⟨(p.1 : F) • (p.2.1 : E),
        smul_ne_zero (Units.ne_zero p.1) (fun h0 ↦ zero_notMem_projSet hli (h0 ▸ p.2.1.2)),
        (hsmul_sq p.1 p.2.1).mpr p.2.2⟩
  have hbij_g : Function.Bijective g := by
    rw [Function.bijective_iff_existsUnique]
    intro y
    have hyV : (y.1 : E) ∈ V := by rw [hV_top]; exact Submodule.mem_top
    obtain ⟨p, hp, huniq⟩ := existsUnique_units_smul_projSet hli hyV y.2.1
    have hp_sq : IsSquare (p.2 : E) := by
      rw [← hsmul_sq p.1 p.2, hp]
      exact y.2.2
    refine ⟨(p.1, ⟨p.2, hp_sq⟩), Subtype.ext hp, fun q hq ↦ ?_⟩
    have hq_val : (q.1 : F) • (q.2.1 : E) = y.1 := congrArg Subtype.val hq
    have hpq : (q.1, q.2.1) = p := huniq (q.1, q.2.1) hq_val
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, ⟨q2, hq2⟩⟩
    cases hpq
    rfl
  have hsub_equiv : {θ : projSet F N η r // IsSquare (θ : E)} ≃
      ((projSet F N η r).filter fun x ↦ IsSquare x) :=
    { toFun := fun ⟨⟨x, hx⟩, hsq⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨hx, hsq⟩⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, (Finset.mem_filter.mp hx).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hlhs_card : Nat.card (Fˣ × {θ : projSet F N η r // IsSquare (θ : E)}) =
      (Fintype.card F - 1) * mu F N η r := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units,
      Nat.card_congr hsub_equiv, Nat.card_eq_fintype_card, Fintype.card_coe,
      mu_eq_card_filter]
  let h : (powMonoidHom 2 : Eˣ →* Eˣ).range → {v : E // v ≠ 0 ∧ IsSquare v} :=
    fun ⟨u, hu⟩ ↦
      ⟨(u : E), Units.ne_zero u, by
        obtain ⟨w, rfl⟩ := hu
        exact ⟨(w : E), by simp [sq]⟩⟩
  have hbij_h : Function.Bijective h := by
    refine ⟨fun ⟨u₁, _⟩ ⟨u₂, _⟩ hu ↦ Subtype.ext (Units.ext (congrArg Subtype.val hu)), ?_⟩
    rintro ⟨v, hv0, ⟨s, hs⟩⟩
    have hs0 : s ≠ 0 := fun h0 ↦ hv0 (by simp [hs, h0])
    refine ⟨⟨Units.mk0 v hv0, ⟨Units.mk0 s hs0, Units.ext ?_⟩⟩, rfl⟩
    simp [sq, hs]
  have hcharE : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have hringE : ringChar E ≠ 2 := by
    rw [ringChar.eq E p]
    exact hp_odd
  have hoddE : Odd (Fintype.card E) :=
    Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hringE)
  have h2_dvd : 2 ∣ Fintype.card E - 1 := by
    rcases hoddE with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hrhs_card : Nat.card {v : E // v ≠ 0 ∧ IsSquare v} = (Fintype.card E - 1) / 2 := by
    rw [← Nat.card_congr (Equiv.ofBijective h hbij_h), IsCyclic.card_powMonoidHom_range (G := Eˣ) 2]
    have hE_units : Nat.card Eˣ = Fintype.card E - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
    rw [hE_units, Nat.gcd_eq_right h2_dvd]
  have hprod_mu : (Fintype.card F - 1) * mu F N η r = (Fintype.card E - 1) / 2 := by
    rw [← hlhs_card, Nat.card_congr (Equiv.ofBijective g hbij_g), hrhs_card]
  have hcardE : Fintype.card E = Fintype.card F ^ r := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hmul_eq : (Fintype.card F - 1) * (2 * mu F N η r) =
      (Fintype.card F - 1) * (projSet F N η r).card := by
    calc
      (Fintype.card F - 1) * (2 * mu F N η r)
          = 2 * ((Fintype.card F - 1) * mu F N η r) := by ring
      _ = 2 * ((Fintype.card E - 1) / 2) := by rw [hprod_mu]
      _ = Fintype.card E - 1 := Nat.mul_div_cancel' h2_dvd
      _ = Fintype.card F ^ r - 1 := by rw [hcardE]
      _ = (Fintype.card F - 1) * (projSet F N η r).card := (card_projSet hli).1.symm
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt Fintype.one_lt_card) hmul_eq

/-- When `Module.finrank F E` is even in odd characteristic,
`mu F N η (Module.finrank F E) = (Fintype.card E - 1) / (2 * (Fintype.card F - 1))`. -/
theorem mu_finrank_eq {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [CharP F p]
    (hp_odd : p ≠ 2) (heven : Even (Module.finrank F E)) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) {η : E}
    (hη : IsPrimitiveRoot η (Fintype.card E - 1)) :
    mu F N η (Module.finrank F E) = (Fintype.card E - 1) / (2 * (Fintype.card F - 1)) := by
  have _ : Finite F := Finite.of_fintype F
  have _ : Finite E := Finite.of_fintype E
  set r := Module.finrank F E
  have hli : LinearIndependent F (fun i : Fin r ↦ (η ^ N) ^ (i : ℕ)) :=
    linearIndependent_pow_N hnN hgcd hη le_rfl
  have hcardE : Fintype.card E = Fintype.card F ^ r := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hprod : (2 * (Fintype.card F - 1)) * mu F N η r = Fintype.card E - 1 := by
    calc
      (2 * (Fintype.card F - 1)) * mu F N η r
          = (Fintype.card F - 1) * (2 * mu F N η r) := by ring
      _ = (Fintype.card F - 1) * (projSet F N η r).card := by
          rw [two_mul_mu_finrank hp_odd heven hnN hgcd hη]
      _ = Fintype.card F ^ r - 1 := (card_projSet hli).1
      _ = Fintype.card E - 1 := by rw [hcardE]
  have hpos : 0 < 2 * (Fintype.card F - 1) := by
    have hq := Fintype.one_lt_card (α := F)
    omega
  rw [← hprod, Nat.mul_div_cancel_left _ hpos]

end ProjectiveSetAndMu

/-! ### 6. Ding--Zhang--Ge $b$-Symbol Singleton Bound and MDS $b$-Symbol Codes -/

section BSymbolSingletonAndMDS

/-- **Ding--Zhang--Ge $b$-symbol Singleton bound**: for any code `C : Set (Fin n → α)` with at
least two distinct codewords, `1 ≤ b`, and `b ≤ TauCeti.bSymbolMinDist b C ≤ n`, we have
`Nat.card C ≤ Fintype.card α ^ (n - TauCeti.bSymbolMinDist b C + b)`. -/
theorem natCard_le_pow_sub_bSymbolMinDist_add {b n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} (hC : C.Nontrivial) (hb : 1 ≤ b)
    (hdb : b ≤ TauCeti.bSymbolMinDist b C) (hdn : TauCeti.bSymbolMinDist b C ≤ n) :
    Nat.card C ≤ Fintype.card α ^ (n - TauCeti.bSymbolMinDist b C + b) := by
  classical
  have _ : Finite C := Subtype.finite
  set d := TauCeti.bSymbolMinDist b C
  have hd_pos : 0 < d := (TauCeti.bSymbolMinDist_pos_iff hb).mpr hC
  set k := n - d + b
  have hk_le : k ≤ n := by omega
  let res : C → (Fin k → α) := fun x i ↦ x.1 ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩
  have hinj : Function.Injective res := by
    intro x y hxy
    by_contra hne
    have hxval : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hd_le : d ≤ TauCeti.bSymbolDist b x.1 y.1 := TauCeti.bSymbolMinDist_le x.2 y.2 hxval
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - d < i.1
    have hsub : (Finset.univ.filter fun i : Fin n ↦
        TauCeti.bSymbolRead b n x.1 i ≠ TauCeti.bSymbolRead b n y.1 i) ⊆ S := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hle
      have hi_le : i.1 ≤ n - d := Nat.not_lt.mp hle
      apply hi.2
      ext j
      have _ : NeZero n := ⟨by omega⟩
      rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val]
      have hij_lt : i.1 + j.1 < k := by
        have hj : j.1 < b := j.2
        omega
      have hij_n : i.1 + j.1 < n := lt_of_lt_of_le hij_lt hk_le
      have hidx : (⟨(i.1 + j.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(⟨i.1 + j.1, hij_lt⟩ : Fin k).1, lt_of_lt_of_le hij_lt hk_le⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hij_n)
      rw [hidx]
      exact congrFun hxy ⟨i.1 + j.1, hij_lt⟩
    have hS_card : S.card = d - 1 := by
      refine (Finset.card_bij
        (fun i hi ↦ (⟨i.1 - (n - d + 1), by
          have h1 : n - d < i.1 := (Finset.mem_filter.mp hi).2
          have h2 : i.1 < n := i.2
          omega⟩ : Fin (d - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        (fun t _ ↦ ?_)).trans (by simp)
      · have h1 : n - d < i₁.1 := (Finset.mem_filter.mp hi₁).2
        have h2 : n - d < i₂.1 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)
      · refine ⟨⟨n - d + 1 + t.1, by have := t.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; have ht : t.1 < d - 1 := t.2; omega⟩,
          Fin.ext ?_⟩
        dsimp only
        omega
    have hdist_le : TauCeti.bSymbolDist b x.1 y.1 ≤ d - 1 := by
      rw [TauCeti.bSymbolDist_def, hammingDist, ← hS_card]
      exact Finset.card_le_card hsub
    omega
  calc
    Nat.card C ≤ Nat.card (Fin k → α) := Nat.card_le_card_of_injective res hinj
    _ = Fintype.card α ^ k := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- A code `C : Set (Fin n → α)` is a **maximum distance separable (MDS) $b$-symbol code** if it
has at least two distinct codewords, `1 ≤ b ≤ TauCeti.bSymbolMinDist b C`, and `C` attains the
Ding--Zhang--Ge $b$-symbol Singleton bound
`Nat.card C = Fintype.card α ^ (n - TauCeti.bSymbolMinDist b C + b)`. -/
def IsBSymbolMDS (b : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) : Prop :=
  C.Nontrivial ∧ 1 ≤ b ∧ b ≤ TauCeti.bSymbolMinDist b C ∧
    Nat.card C = Fintype.card α ^ (n - TauCeti.bSymbolMinDist b C + b)

/-- Definitional expansion of `IsBSymbolMDS`. -/
theorem isBSymbolMDS_def (b : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) :
    IsBSymbolMDS b C =
      (C.Nontrivial ∧ 1 ≤ b ∧ b ≤ TauCeti.bSymbolMinDist b C ∧
        Nat.card C = Fintype.card α ^ (n - TauCeti.bSymbolMinDist b C + b)) := rfl

/-- Characterization of `IsBSymbolMDS b C`. -/
@[simp, grind =]
theorem isBSymbolMDS_iff {b n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} :
    IsBSymbolMDS b C ↔
      C.Nontrivial ∧ 1 ≤ b ∧ b ≤ TauCeti.bSymbolMinDist b C ∧
        Nat.card C = Fintype.card α ^ (n - TauCeti.bSymbolMinDist b C + b) := Iff.rfl

end BSymbolSingletonAndMDS

end Papers.arxiv_2110_00805
