module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "Bressoud's identities
   for even moduli. New companions and related positivity results", arXiv:2111.13994,
   https://arxiv.org/abs/2111.13994, DOI: https://doi.org/10.1016/j.disc.2022.113104. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.BressoudLimits
public import Papers.arxiv_2111_13994.AnalyticTransforms
public import Papers.arxiv_2111_13994.Defs
public import Papers.arxiv_2111_13994.DoublyBounded
public import Papers.arxiv_2111_13994.FodaQuanoBressoud

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bressoud Even-Moduli Identities, Theorem 1.2, and Modulo $2 v (2 v + 1)$ Companions

This module formalizes Bressoud's even-moduli $q$-series identity `\eqref{1.1}`, `Theorem 1.2`
(`\label{T1.1}`, `\eqref{1.3}`) together with its positivity consequence `\eqref{1.4}` and analytic
limit `\eqref{1.5}`, and the new companion polynomial and analytic identities
`\eqref{1.7}`–`\eqref{1.9}` from Sections 1, 2, and 5 of Alexander Berkovich, *Bressoud's
identities for even moduli. New companions and related positivity results*, `arXiv:2111.13994`
(`main.tex`) under standard Lean axioms.

## Main declarations

- **Bressoud's even-moduli $q$-series identity (`\eqref{1.1}`)**:
  - `Papers.arxiv_2111_13994.bressoudEvenDenom`,
    `Papers.arxiv_2111_13994.bressoudEvenDenom_ne_zero`: the denominator product
    $(q; q)_{n_1} \cdots (q; q)_{n_{v - 2}} (q^2; q^2)_{n_{v - 1}}$ and its nonvanishing for
    $\lVert q \rVert < 1$.
  - `Papers.arxiv_2111_13994.summable_bressoud_even_moduli`,
    `Papers.arxiv_2111_13994.bressoud_even_moduli_identity`: summability and $L \to \infty$
    evaluation of `\eqref{1.1}` for $2 \le v$, $1 \le i \le v$, and $\lVert q \rVert < 1$.
- **`Theorem 1.2` (`\label{T1.1}`, `\eqref{1.3}`), positivity `\eqref{1.4}`, and companion
  `\eqref{1.5}`**:
  - `Papers.arxiv_2111_13994.hasNonnegCoeffs_qTrinom_1_3`,
    `Papers.arxiv_2111_13994.finite_support_theorem1_1_term`,
    `Papers.arxiv_2111_13994.theorem1_1_sum_range`,
    `Papers.arxiv_2111_13994.theorem1_1_identity`: polynomial identity `\eqref{1.3}` in both
    bounded-outer / `finsum`-inner and unrestricted joint `finsum` forms for $2 \le v$ and
    $\Delta < v$.
  - `Papers.arxiv_2111_13994.bressoudG_theorem1_1_eq_finsum`,
    `Papers.arxiv_2111_13994.hasNonnegCoeffs_theorem1_1_bressoudG`,
    `Papers.arxiv_2111_13994.isBressoudAdmissible_1_4`: Bressoud $G$-polynomial positivity
    `\eqref{1.4}` and admissibility in `Conjecture 1.1`.
  - `Papers.arxiv_2111_13994.summable_companion_1_5`,
    `Papers.arxiv_2111_13994.companion_1_5`: summability and modulus-$2 v (2 v + 1)$ infinite
    product identity `\eqref{1.5}`.
- **Companion identities `\eqref{1.7}`–`\eqref{1.9}` and $v = 1$ boundary disproof**:
  - `Papers.arxiv_2111_13994.finite_support_companion_1_7_term`,
    `Papers.arxiv_2111_13994.companion_1_7_sum_range`,
    `Papers.arxiv_2111_13994.companion_1_7_identity`: companion polynomial identity `\eqref{1.7}`
    for $2 \le v$ and $\Delta < v$.
  - `Papers.arxiv_2111_13994.not_hasNonnegCoeffs_1_8_v_eq_one`,
    `Papers.arxiv_2111_13994.bressoudG_companion_1_8_eq_finsum`,
    `Papers.arxiv_2111_13994.hasNonnegCoeffs_companion_1_8_bressoudG`,
    `Papers.arxiv_2111_13994.isBressoudAdmissible_1_8`: counterexample at $(v, \Delta, L) =
    (1, 0, 2)$ and repaired positivity and admissibility `\eqref{1.8}` for $2 \le v$.
  - `Papers.arxiv_2111_13994.summable_companion_1_9`,
    `Papers.arxiv_2111_13994.companion_1_9`,
    `Papers.arxiv_2111_13994.intended_domain_witness_1_4_and_1_8`: summability and
    modulus-$2 v (2 v + 1)$ companion identity `\eqref{1.9}`, plus intended-domain witness.

## Source correspondence

Coverage of `main.tex` (`arXiv:2111.13994`):
- `\eqref{1.1}` (`lines 91–97`): `Papers.arxiv_2111_13994.bressoudEvenDenom`,
  `Papers.arxiv_2111_13994.bressoudEvenDenom_ne_zero`,
  `Papers.arxiv_2111_13994.summable_bressoud_even_moduli`,
  `Papers.arxiv_2111_13994.bressoud_even_moduli_identity`.
- `Theorem 1.2` (`\label{T1.1}`, `\eqref{1.3}`, `lines 181–195`, `398–400`):
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_qTrinom_1_3`,
  `Papers.arxiv_2111_13994.finite_support_theorem1_1_term`,
  `Papers.arxiv_2111_13994.theorem1_1_sum_range`,
  `Papers.arxiv_2111_13994.theorem1_1_identity`.
- `\eqref{1.4}` (`lines 198–204`): `Papers.arxiv_2111_13994.bressoudG_theorem1_1_eq_finsum`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_theorem1_1_bressoudG`,
  `Papers.arxiv_2111_13994.isBressoudAdmissible_1_4`.
- `\eqref{1.5}` (`lines 206–214`): `Papers.arxiv_2111_13994.summable_companion_1_5`,
  `Papers.arxiv_2111_13994.companion_1_5`.
- `\eqref{1.7}` (`lines 224–232`, `728–730`):
  `Papers.arxiv_2111_13994.finite_support_companion_1_7_term`,
  `Papers.arxiv_2111_13994.companion_1_7_sum_range`,
  `Papers.arxiv_2111_13994.companion_1_7_identity`.
- `\eqref{1.8}` (`lines 233–239`):
  `Papers.arxiv_2111_13994.not_hasNonnegCoeffs_1_8_v_eq_one`,
  `Papers.arxiv_2111_13994.bressoudG_companion_1_8_eq_finsum`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_companion_1_8_bressoudG`,
  `Papers.arxiv_2111_13994.isBressoudAdmissible_1_8`.
- `\eqref{1.9}` (`lines 241–251`): `Papers.arxiv_2111_13994.summable_companion_1_9`,
  `Papers.arxiv_2111_13994.companion_1_9`.

## Formalization Notes

- In `\eqref{1.7}`–`\eqref{1.9}` (`lines 224–249`), the text states $0 \le \Delta < v$ without
  repeating the standing hypothesis $v \ge 2$ of `\eqref{1.1}` (inherited via `\eqref{1.6}`): at
  $(v, \Delta, L) = (1, 0, 2)$, $G(2, 2, 3/2, 3/2, 2, X) = 1 + X + 2 X^2 - X^3 + X^4$ in
  `\eqref{1.8}` has $X^3$-coefficient `-1`.
  `Papers.arxiv_2111_13994.not_hasNonnegCoeffs_1_8_v_eq_one` proves this $v = 1$ failure, and
  `Papers.arxiv_2111_13994.companion_1_7_identity`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_companion_1_8_bressoudG`, and
  `Papers.arxiv_2111_13994.companion_1_9` establish the sharp $v \ge 2$ results.
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue QSeries
open scoped Polynomial

/-! ### Part 1: Bressoud's even-moduli $q$-series identity `\eqref{1.1}` -/

section BressoudEvenModuli

/-- Denominator product $(q; q)_{n_1} \cdots (q; q)_{n_{d - 1}} (q^2; q^2)_{n_d}$ for Bressoud's
even-moduli $q$-series (`\eqref{1.1}`, $d = v - 1$), returning `1` when $d = 0$. -/
def bressoudEvenDenom {A : Type*} [CommRing A] (q : A) {d : ℕ} (n : Fin d → ℕ) : A :=
  if hd : 0 < d then
    (∏ j : Fin (d - 1), TauCeti.qPochhammer q q (n ⟨j.1, by omega⟩)) *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n ⟨d - 1, by omega⟩)
  else 1

/-- Explicit unfolding of `bressoudEvenDenom`. -/
lemma bressoudEvenDenom_def {A : Type*} [CommRing A] (q : A) {d : ℕ} (n : Fin d → ℕ) :
    bressoudEvenDenom q n =
      if hd : 0 < d then
        (∏ j : Fin (d - 1), TauCeti.qPochhammer q q (n ⟨j.1, by omega⟩)) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n ⟨d - 1, by omega⟩)
      else 1 := by rfl

/-- Explicit unfolding of `bressoudEvenDenom` for $0 < d$. -/
lemma bressoudEvenDenom_of_pos {A : Type*} [CommRing A] {d : ℕ} (hd : 0 < d) (q : A)
    (n : Fin d → ℕ) :
    bressoudEvenDenom q n =
      (∏ j : Fin (d - 1), TauCeti.qPochhammer q q (n ⟨j.1, by omega⟩)) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n ⟨d - 1, by omega⟩) := by
  unfold bressoudEvenDenom; split_ifs; rfl

/-- One-variable specialization `bressoudEvenDenom q n = (q^2; q^2)_{n_0}` on `Fin 1 → ℕ`. -/
@[simp]
lemma bressoudEvenDenom_one {A : Type*} [CommRing A] (q : A) (n : Fin 1 → ℕ) :
    bressoudEvenDenom q n = TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n 0) := by
  rw [bressoudEvenDenom_of_pos (by omega : 0 < 1)]; simp

/-- Nonvanishing of `bressoudEvenDenom q n` over any normed field `𝕜` when $\lVert q \rVert < 1$. -/
lemma bressoudEvenDenom_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {d : ℕ}
    (n : Fin d → ℕ) : bressoudEvenDenom q n ≠ 0 := by
  rw [bressoudEvenDenom_def]
  split_ifs with hd
  · have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq _)
      (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 _)
  · exact one_ne_zero

private lemma sum_le_quadTailExp {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ) :
    ∑ r : Fin d, n r ≤ quadTailExp n := by
  have h0 : ∑ r : Fin d, n r ≤ (tailSum n ⟨0, hd⟩) ^ 2 := by
    rw [tailSum_zero_eq_sum hd n]; exact Nat.le_self_pow (by decide) _
  rw [quadTailExp_def]
  exact h0.trans (Finset.single_le_sum (f := fun j : Fin d ↦ (tailSum n j) ^ 2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))

private lemma prod_le_pow_const {m : ℕ} (f : Fin m → ℝ) (hf0 : ∀ j, 0 ≤ f j) {B : ℝ}
    (hB : ∀ j, f j ≤ B) : (∏ j : Fin m, f j) ≤ B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hB 0) (ih (fun j ↦ f j.succ) (fun j ↦ hf0 j.succ) (fun j ↦ hB j.succ))
      (Finset.prod_nonneg fun _ _ ↦ hf0 _) ((hf0 0).trans (hB 0))

private lemma exists_norm_fodaQuanoProd_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {d : ℕ} (hd : 0 < d) (Δ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ) (n : Fin d → ℕ), ‖fodaQuanoProd q Δ k n‖ ≤ C := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := exists_norm_qBinomZ_le hq
  obtain ⟨B₂, hB₂_pos, hB₂⟩ := exists_norm_qBinomZ_le hq2
  refine ⟨B₂ * B₁ ^ (d - 1), by positivity, fun k n ↦ ?_⟩
  rw [fodaQuanoProd_of_pos hd, norm_mul, norm_prod]
  exact mul_le_mul (hB₂ _ _)
    (prod_le_pow_const _ (fun _ ↦ norm_nonneg _) fun _ ↦ hB₁ _ _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hB₂_pos.le

private lemma tendsto_fodaQuanoProd_atTop {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {d : ℕ} (hd : 0 < d) (Δ : ℕ) (n : Fin d → ℕ) :
    Filter.Tendsto (fun L : ℕ ↦ fodaQuanoProd q Δ (L : ℤ) n) Filter.atTop
      (nhds (bressoudEvenDenom q n)⁻¹) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hlast : Filter.Tendsto
      (fun L : ℕ ↦
        qBinomZ (q ^ 2) ((L : ℤ) - (prefixTailSum n (d - 1) : ℤ)) (n ⟨d - 1, by omega⟩ : ℤ))
      Filter.atTop (nhds (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n ⟨d - 1, by omega⟩))⁻¹) := by
    have h := tendsto_qBinomZ_add_const_left_atTop hq2
      (-(prefixTailSum n (d - 1) : ℤ)) (n ⟨d - 1, by omega⟩ : ℤ)
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h
    exact h.congr fun L ↦ by rw [sub_eq_add_neg]
  have h2atTop : Filter.Tendsto (fun L : ℕ ↦ 2 * L) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun L hL ↦ by omega⟩
  have hprod : Filter.Tendsto
      (fun L : ℕ ↦ ∏ j : Fin (d - 1),
        qBinomZ q ((n ⟨j.1, by omega⟩ : ℤ) + 2 * (L : ℤ) -
          2 * (prefixTailSum n (j.1 + 1) : ℤ) + (min Δ (d - 1 - j.1) : ℤ))
          (n ⟨j.1, by omega⟩ : ℤ))
      Filter.atTop (nhds (∏ j : Fin (d - 1), (TauCeti.qPochhammer q q (n ⟨j.1, by omega⟩))⁻¹)) := by
    refine tendsto_finsetProd _ fun j _ ↦ ?_
    let u : ℤ := (n ⟨j.1, by omega⟩ : ℤ) - 2 * (prefixTailSum n (j.1 + 1) : ℤ) +
      (min Δ (d - 1 - j.1) : ℤ)
    have h := (tendsto_qBinomZ_add_const_left_atTop hq u (n ⟨j.1, by omega⟩ : ℤ)).comp h2atTop
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, Function.comp_def] at h
    exact h.congr fun L ↦ by congr 1; dsimp [u]; omega
  have hmul := hlast.mul hprod
  rw [show (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n ⟨d - 1, by omega⟩))⁻¹ *
      (∏ j : Fin (d - 1), (TauCeti.qPochhammer q q (n ⟨j.1, by omega⟩))⁻¹) =
      (bressoudEvenDenom q n)⁻¹ by
    rw [bressoudEvenDenom_of_pos hd, mul_comm _ (TauCeti.qPochhammer (q ^ 2) _ _), mul_inv,
      Finset.prod_inv_distrib]] at hmul
  exact hmul.congr fun L ↦ (fodaQuanoProd_of_pos hd q Δ (L : ℤ) n).symm

private lemma finsum_eq_tsum_of_finite_support {α M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] (f : α → M) (hf : (Function.support f).Finite) :
    (∑ᶠ x, f x) = ∑' x, f x := by
  rw [finsum_eq_sum f hf, tsum_eq_sum (s := hf.toFinset)]
  intro x hx; simpa [Set.Finite.mem_toFinset, Function.mem_support] using hx

private lemma quad_add_lin_nonneg {A : ℕ} {B : ℤ} (hB : -(A : ℤ) < B ∧ B < (A : ℤ)) (j : ℤ) :
    0 ≤ (A : ℤ) * j ^ 2 + B * j := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hpos : 0 < (-j) * ((A : ℤ) * (-j) - B) := mul_pos (by omega) (by nlinarith)
    linarith [show (-j) * ((A : ℤ) * (-j) - B) = (A : ℤ) * j ^ 2 + B * j by ring]
  · simp
  · have hpos : 0 < j * ((A : ℤ) * j + B) := mul_pos hj (by nlinarith)
    linarith [show j * ((A : ℤ) * j + B) = (A : ℤ) * j ^ 2 + B * j by ring]

private lemma neg_one_natAbs_mul_pow_eq {K : Type*} [Field K] (q : K) {A : ℕ} {B : ℤ}
    (hB : -(A : ℤ) < B ∧ B < (A : ℤ)) (j : ℤ) :
    (-1 : K) ^ j.natAbs * q ^ ((A : ℤ) * j ^ 2 + B * j).natAbs =
      (-1 : K) ^ j * q ^ ((A : ℤ) * j ^ 2 + B * j) := by
  rw [neg_one_pow_natAbs_eq_zpow, ← zpow_natCast q, Int.natAbs_of_nonneg (quad_add_lin_nonneg hB j)]

private lemma summable_norm_natAbs_quad {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {A : ℕ} (hA : 0 < A) (B : ℤ) (hB : -(A : ℤ) < B ∧ B < (A : ℤ)) :
    Summable fun j : ℤ ↦ ‖(-1 : 𝕜) ^ j.natAbs * q ^ ((A : ℤ) * j ^ 2 + B * j).natAbs‖ :=
  (summable_norm_pow_quad_add_linear hq hA B).congr fun j ↦
    congrArg norm (neg_one_natAbs_mul_pow_eq q hB j).symm

private lemma tsum_natAbs_quad_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {A : ℕ} (hA : 0 < A) (B : ℤ) (hB : -(A : ℤ) < B ∧ B < (A : ℤ)) :
    (∑' j : ℤ, (-1 : 𝕜) ^ j.natAbs * q ^ ((A : ℤ) * j ^ 2 + B * j).natAbs) =
      TauCeti.qPochhammerInf (q ^ (2 * A)) (q ^ (2 * A)) *
        TauCeti.qPochhammerInf (q ^ (A - B).toNat) (q ^ (2 * A)) *
        TauCeti.qPochhammerInf (q ^ (A + B).toNat) (q ^ (2 * A)) := by
  rw [← tsum_neg_one_pow_pow_quad_eq_qPochhammerInf hq hA B hB]
  exact tsum_congr fun j ↦ neg_one_natAbs_mul_pow_eq q hB j

private lemma quad_v_Δ_nonneg {v Δ : ℕ} (hΔ : Δ < v) (j : ℤ) :
    0 ≤ (v : ℤ) * j * j + (Δ : ℤ) * j := by
  have h := quad_add_lin_nonneg (A := v) (B := (Δ : ℤ)) ⟨by omega, by omega⟩ j
  linarith [show (v : ℤ) * j ^ 2 = (v : ℤ) * j * j by ring]

private lemma parity_quad_nonneg {v Δ : ℕ} (hΔ : Δ < v) (j : ℤ) :
    0 ≤ 2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * (Δ : ℤ) * j := by
  have h := mul_nonneg (by positivity : (0 : ℤ) ≤ 2 * (v : ℤ)) (quad_v_Δ_nonneg hΔ j)
  linarith [show 2 * (v : ℤ) * ((v : ℤ) * j * j + (Δ : ℤ) * j) =
    2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * (Δ : ℤ) * j by ring]

private lemma natAbs_add_eq_of_nonneg {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = z) :
    x.natAbs + y.natAbs = z.natAbs := by omega

private lemma toNat_eq_of_intCast_eq {z : ℤ} {n : ℕ} (h : z = (n : ℤ)) : z.toNat = n := by
  rw [h]; exact Int.toNat_natCast n

private lemma natCast_natAbs_rat_of_nonneg {e : ℤ} (h : 0 ≤ e) :
    ((e.natAbs : ℕ) : ℚ) = (e : ℚ) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]

/-- Summability of Bressoud's even-moduli $q$-series (`\eqref{1.1}`) on `Fin (v - 1) → ℕ` over any
complete normed field `𝕜` when $\lVert q \rVert < 1$ and $2 \le v$. -/
theorem summable_bressoud_even_moduli {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {v : ℕ} (hv : 2 ≤ v) (i : ℕ) :
    Summable fun n : Fin (v - 1) → ℕ ↦
      q ^ (quadTailExp n + linTailExp i n) / bressoudEvenDenom q n := by
  have hd : 0 < v - 1 := by omega
  obtain ⟨C, _, hC⟩ := exists_norm_fodaQuanoProd_le hq hd 0
  have hinv_le : ∀ n : Fin (v - 1) → ℕ, ‖(bressoudEvenDenom q n)⁻¹‖ ≤ C := fun n ↦
    le_of_tendsto (tendsto_fodaQuanoProd_atTop hq hd 0 n).norm
      (Filter.Eventually.of_forall fun L ↦ hC (L : ℤ) n)
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pow_fin_sum (norm_nonneg q) hq (v - 1)).mul_left C)).of_norm
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  have hexp : ∑ r : Fin (v - 1), n r ≤ quadTailExp n + linTailExp i n :=
    (sum_le_quadTailExp hd n).trans (Nat.le_add_right _ _)
  exact (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp) (hinv_le n)
    (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)).trans_eq (by ring)

/-- Bressoud's even-moduli $q$-series identity `\eqref{1.1}` (`lines 91–97`) over any complete
normed field `𝕜`: for $\lVert q \rVert < 1$, $2 \le v$, and $1 \le i \le v$,
$$\sum_{n \in \mathbb{N}^{v - 1}}
  \frac{q^{\sum_{j = 1}^{v - 1} N_j^2 + \sum_{t = i}^{v - 1} N_t}}
    {(q)_{n_1} \cdots (q)_{n_{v - 2}} (q^2; q^2)_{n_{v - 1}}}
  = \frac{(q^{2 v}, q^i, q^{2 v - i}; q^{2 v})_\infty}{(q)_\infty}.$$ -/
theorem bressoud_even_moduli_identity {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {v i : ℕ} (hv : 2 ≤ v) (hi1 : 1 ≤ i) (hiv : i ≤ v) :
    (∑' n : Fin (v - 1) → ℕ,
        q ^ (quadTailExp n + linTailExp i n) / bressoudEvenDenom q n) =
      (TauCeti.qPochhammerInf (q ^ (2 * v)) (q ^ (2 * v)) *
          TauCeti.qPochhammerInf (q ^ i) (q ^ (2 * v)) *
          TauCeti.qPochhammerInf (q ^ (2 * v - i)) (q ^ (2 * v))) /
        TauCeti.qPochhammerInf q q := by
  have hd : 0 < v - 1 := by omega
  have hv_pos : 0 < v := by omega
  let Δ : ℕ := v - i
  have hB : -(v : ℤ) < (Δ : ℤ) ∧ (Δ : ℤ) < (v : ℤ) := ⟨by omega, by omega⟩
  obtain ⟨C, _, hC⟩ := exists_norm_fodaQuanoProd_le hq hd Δ
  obtain ⟨B₀, _, hB₀⟩ := exists_norm_qBinomZ_le hq
  let f_lhs : ℕ → (Fin (v - 1) → ℕ) → 𝕜 := fun L n ↦
    q ^ (quadTailExp n + linTailExp i n) * fodaQuanoProd q Δ (L : ℤ) n
  let f_rhs : ℕ → ℤ → 𝕜 := fun L j ↦
    (-1 : 𝕜) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs *
      qBinomZ q (2 * (L : ℤ) + (Δ : ℤ)) ((L : ℤ) - (v : ℤ) * j)
  have hstep : ∀ L : ℕ, (∑' n, f_lhs L n) = ∑' j, f_rhs L j := fun L ↦ by
    rw [← finsum_eq_tsum_of_finite_support _ (finite_support_mul_fodaQuanoProd hd q Δ L _),
      ← finsum_eq_tsum_of_finite_support _ (finite_support_mul_qBinomZ_parity q _ hv_pos L Δ)]
    exact fodaQuano_identity q hv hi1 hiv L
  have hlhs : Filter.Tendsto (fun L : ℕ ↦ ∑' n, f_lhs L n) Filter.atTop
      (nhds (∑' n : Fin (v - 1) → ℕ,
        q ^ (quadTailExp n + linTailExp i n) / bressoudEvenDenom q n)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_pow_fin_sum (norm_nonneg q) hq (v - 1)).mul_left C) (fun n ↦ ?_) ?_
    · simpa only [f_lhs, div_eq_mul_inv] using
        (tendsto_const_nhds (x := q ^ (quadTailExp n + linTailExp i n))).mul
          (tendsto_fodaQuanoProd_atTop hq hd Δ n)
    · refine Filter.Eventually.of_forall fun L n ↦ ?_
      dsimp only [f_lhs]; rw [norm_mul, norm_pow]
      have hexp : ∑ r : Fin (v - 1), n r ≤ quadTailExp n + linTailExp i n :=
        (sum_le_quadTailExp hd n).trans (Nat.le_add_right _ _)
      exact (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp) (hC (L : ℤ) n)
        (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)).trans_eq (by ring)
  have hrhs : Filter.Tendsto (fun L : ℕ ↦ ∑' j, f_rhs L j) Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (q ^ (2 * v)) (q ^ (2 * v)) *
          TauCeti.qPochhammerInf (q ^ i) (q ^ (2 * v)) *
          TauCeti.qPochhammerInf (q ^ (2 * v - i)) (q ^ (2 * v))) /
        TauCeti.qPochhammerInf q q)) := by
    have hsq : ∀ j : ℤ, (v : ℤ) * j * j + (Δ : ℤ) * j = (v : ℤ) * j ^ 2 + (Δ : ℤ) * j :=
      fun _ ↦ by ring
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop) (f := f_rhs)
      (g := fun j : ℤ ↦ ((-1 : 𝕜) ^ j.natAbs * q ^ ((v : ℤ) * j ^ 2 + (Δ : ℤ) * j).natAbs) *
        (TauCeti.qPochhammerInf q q)⁻¹)
      ((summable_norm_natAbs_quad hq hv_pos (Δ : ℤ) hB).mul_left B₀) (fun j ↦ ?_) ?_
    · rwa [tsum_mul_right, tsum_natAbs_quad_eq_qPochhammerInf hq hv_pos (Δ : ℤ) hB,
        show ((v : ℤ) - (Δ : ℤ)).toNat = i by omega,
        show ((v : ℤ) + (Δ : ℤ)).toNat = 2 * v - i by omega, ← div_eq_mul_inv] at ht
    · dsimp only [f_rhs]; rw [hsq j]
      exact (tendsto_const_nhds.mul (tendsto_qBinomZ_two_mul_add_atTop hq (Δ : ℤ)
        (-((v : ℤ) * j)))).congr fun L ↦ by rw [sub_eq_add_neg]
    · refine Filter.Eventually.of_forall fun L j ↦ ?_
      dsimp only [f_rhs]; rw [hsq j, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hB₀ _ _) (norm_nonneg _)).trans_eq (by ring)
  exact tendsto_nhds_unique hlhs (hrhs.congr fun L ↦ (hstep L).symm)

end BressoudEvenModuli

/-! ### Part 2: `Theorem 1.2` (`\label{T1.1}`, `\eqref{1.3}`), positivity `\eqref{1.4}`, and limit
`\eqref{1.5}` -/

section Theorem1_1AndCompanions

private abbrev parityMultiBox (v L : ℕ) : Finset (ℕ × ℕ × (Fin (v - 1) → ℕ)) :=
  (Finset.range (L + 1)).product
    ((Finset.range (L + 1)).product
      (Fintype.piFinset fun _ : Fin (v - 1) ↦ Finset.range (L + 1)))

private lemma support_parity_multi_subset {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 2 ≤ v)
    (Δ L : ℕ) (tExp : (Fin (v - 1) → ℕ) → ℕ) :
    Function.support
        (fun p : ℕ × ℕ × (Fin (v - 1) → ℕ) ↦
          q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) + tExp p.2.2) *
            qTrinomPair q L p.1 (2 * p.2.1 + Δ) *
            fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2) ⊆
      (parityMultiBox v L : Set (ℕ × ℕ × (Fin (v - 1) → ℕ))) := by
  have hd : 0 < v - 1 := by omega
  rintro ⟨m, k, n⟩ hp
  rw [Function.mem_support] at hp
  dsimp only at hp
  by_contra hnot
  simp only [parityMultiBox, Finset.mem_coe, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_range, Fintype.mem_piFinset] at hnot
  by_cases hm : m < L + 1
  · by_cases hk : k < L + 1
    · push Not at hnot
      obtain ⟨r, hr⟩ := hnot hm hk
      have hsum : L + 1 ≤ ∑ s : Fin (v - 1), n s :=
        hr.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
      have hgt : (k : ℤ) < ((∑ s : Fin (v - 1), n s : ℕ) : ℤ) := by omega
      exact hp (by rw [fodaQuanoProd_eq_zero_of_lt_sum hd q Δ (k : ℤ) n hgt, mul_zero])
    · have hgt : (L : ℤ) - (m : ℤ) < 2 * (k : ℤ) + (Δ : ℤ) := by omega
      exact hp (by rw [qTrinomPair_def, qBinomZ_of_lt q hgt, mul_zero, mul_zero, zero_mul])
  · have hgt : (L : ℤ) < (m : ℤ) := by omega
    exact hp (by rw [qTrinomPair_def, qBinomZ_of_lt q hgt, zero_mul, mul_zero, zero_mul])

private lemma finsum_parity_multi_eq_sum_range {A : Type*} [CommRing A] (q : A) {v : ℕ}
    (hv : 2 ≤ v) (Δ L : ℕ) (tExp : (Fin (v - 1) → ℕ) → ℕ) :
    (∑ᶠ p : ℕ × ℕ × (Fin (v - 1) → ℕ),
        q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) + tExp p.2.2) *
          qTrinomPair q L p.1 (2 * p.2.1 + Δ) * fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2) =
      ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        ∑ᶠ n : Fin (v - 1) → ℕ,
          q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k) + tExp n) *
            qTrinomPair q L m (2 * k + Δ) * fodaQuanoProd q Δ (k : ℤ) n := by
  have hd : 0 < v - 1 := by omega
  rw [finsum_eq_sum_of_support_subset _ (support_parity_multi_subset q hv Δ L tExp)]
  simp only [parityMultiBox, Finset.product_eq_sprod, Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  exact (finsum_mul_fodaQuanoProd_eq_sum hd q Δ k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _).symm

private lemma sum_range_parity_multi_factor {A : Type*} [CommRing A] (q : A) {v : ℕ}
    (hv : 2 ≤ v) (Δ L : ℕ) (tExp : (Fin (v - 1) → ℕ) → ℕ) :
    (∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        ∑ᶠ n : Fin (v - 1) → ℕ,
          q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k) + tExp n) *
            qTrinomPair q L m (2 * k + Δ) * fodaQuanoProd q Δ (k : ℤ) n) =
      ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) * qTrinomPair q L m (2 * k + Δ) *
          (∑ᶠ n : Fin (v - 1) → ℕ, q ^ tExp n * fodaQuanoProd q Δ (k : ℤ) n) := by
  have hd : 0 < v - 1 := by omega
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [finsum_mul_fodaQuanoProd_eq_sum hd q Δ k hkL,
    finsum_mul_fodaQuanoProd_eq_sum hd q Δ k hkL, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_add]; ring

private lemma summable_norm_parity_multi {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {v : ℕ} (hv : 2 ≤ v) (Δ : ℕ) (tExp : (Fin (v - 1) → ℕ) → ℕ)
    (ht : ∀ n, quadTailExp n ≤ tExp n) :
    Summable fun p : ℕ × ℕ × (Fin (v - 1) → ℕ) ↦
      ‖q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) + tExp p.2.2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2.1 + Δ))⁻¹ *
        fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2‖ := by
  have hd : 0 < v - 1 := by omega
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_inv_qPochhammer_le hq
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_norm_fodaQuanoProd_le hq hd Δ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((summable_pow_prod_fin_sum (norm_nonneg q) hq (v - 1)).mul_left (C₁ * C₁ * C₂))
  rw [norm_mul, norm_mul, norm_pow, mul_inv, norm_mul]
  have h1 : p.1 + p.2.1 ≤ (p.1 + p.2.1) ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : ∑ r : Fin (v - 1), p.2.2 r ≤ tExp p.2.2 := (sum_le_quadTailExp hd p.2.2).trans (ht _)
  have hexp : p.1 + p.2.1 + ∑ r : Fin (v - 1), p.2.2 r ≤
      (p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) + tExp p.2.2 := by omega
  have hqpow := pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  have hp12 : ‖(TauCeti.qPochhammer q q p.1)⁻¹‖ *
      ‖(TauCeti.qPochhammer q q (2 * p.2.1 + Δ))⁻¹‖ ≤ C₁ * C₁ :=
    mul_le_mul (hC₁ p.1) (hC₁ (2 * p.2.1 + Δ)) (norm_nonneg _) hC₁_pos.le
  exact (mul_le_mul (mul_le_mul hqpow hp12 (by positivity) (by positivity))
    (hC₂ (p.2.1 : ℤ) p.2.2) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma tsum_parity_multi_eq_iter {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {v : ℕ} (hv : 2 ≤ v) (Δ : ℕ) (tExp : (Fin (v - 1) → ℕ) → ℕ)
    (ht : ∀ n, quadTailExp n ≤ tExp n) :
    (∑' p : ℕ × ℕ × (Fin (v - 1) → ℕ),
        q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) + tExp p.2.2) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2.1 + Δ))⁻¹ *
          fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2) =
      ∑' m : ℕ, ∑' k : ℕ,
        q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) *
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (2 * k + Δ))⁻¹ *
          (∑ᶠ n : Fin (v - 1) → ℕ, q ^ tExp n * fodaQuanoProd q Δ (k : ℤ) n) := by
  have hd : 0 < v - 1 := by omega
  have hsumm := (summable_norm_parity_multi hq hv Δ tExp ht).of_norm
  rw [hsumm.tsum_prod]
  refine tsum_congr fun m ↦ ?_
  have hsumm_m := hsumm.comp_injective (i := fun c : ℕ × (Fin (v - 1) → ℕ) ↦ (m, c))
    fun _ _ h ↦ (Prod.mk.inj h).2
  dsimp only [Function.comp_def] at hsumm_m
  rw [hsumm_m.tsum_prod]
  refine tsum_congr fun k ↦ ?_
  rw [finsum_eq_tsum_of_finite_support _ (finite_support_mul_fodaQuanoProd hd q Δ k _),
    ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [pow_add]; ring

/-- Coefficient nonnegativity (`line 193`) of the $q$-trinomial factor pair
$\binom{L}{m, n}_X = \binom{L}{m}_X \binom{L - m}{n}_X \in R[X]$ over any ordered semiring `R`. -/
theorem hasNonnegCoeffs_qTrinom_1_3 (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (L m n : ℤ) :
    (qTrinomPair (Polynomial.X : R[X]) L m n).HasNonnegCoeffs := by
  simpa only [polyQTrinomPair_def] using hasNonnegCoeffs_polyQTrinomPair R L m n

/-- Finite support of the joint `(m, k, n)` summand of `Theorem 1.2` (`\label{T1.1}`, `\eqref{1.3}`)
on `ℕ × ℕ × (Fin (v - 1) → ℕ)` over any commutative ring `A` when $2 \le v$. -/
theorem finite_support_theorem1_1_term {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 2 ≤ v)
    (Δ L : ℕ) :
    (Function.support fun p : ℕ × ℕ × (Fin (v - 1) → ℕ) ↦
      q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) +
          quadTailExp p.2.2 + linTailExp (v - Δ) p.2.2) *
        qTrinomPair q L p.1 (2 * p.2.1 + Δ) *
        fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2).Finite :=
  (parityMultiBox v L).finite_toSet.subset <| by
    simpa only [add_assoc] using
      support_parity_multi_subset q hv Δ L (fun n ↦ quadTailExp n + linTailExp (v - Δ) n)

/-- Bounded-outer / `finsum`-inner form of `Theorem 1.2` (`\label{T1.1}`, `\eqref{1.3}`,
`lines 181–195` and `398–400`) over any commutative ring `A` for $2 \le v$, $\Delta < v$, and
$L \in \mathbb{N}$. -/
theorem theorem1_1_sum_range {A : Type*} [CommRing A] (q : A) {v Δ : ℕ} (hv : 2 ≤ v)
    (hΔ : Δ < v) (L : ℕ) :
    (∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        ∑ᶠ n : Fin (v - 1) → ℕ,
          q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k) +
              quadTailExp n + linTailExp (v - Δ) n) *
            qTrinomPair q L m (2 * k + Δ) * fodaQuanoProd q Δ (k : ℤ) n) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((2 * (v : ℤ) + 1) * (v : ℤ) * j * j +
              (2 * (v : ℤ) + 1) * (Δ : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - (Δ : ℤ) - 2 * (v : ℤ) * j) := by
  have hrew :
      (∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
          ∑ᶠ n : Fin (v - 1) → ℕ,
            q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k) +
                quadTailExp n + linTailExp (v - Δ) n) *
              qTrinomPair q L m (2 * k + Δ) * fodaQuanoProd q Δ (k : ℤ) n) =
        ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
          q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) * qTrinomPair q L m (2 * k + Δ) *
            (∑ᶠ n : Fin (v - 1) → ℕ,
              q ^ (quadTailExp n + linTailExp (v - Δ) n) * fodaQuanoProd q Δ (k : ℤ) n) := by
    simpa only [add_assoc] using
      sum_range_parity_multi_factor q hv Δ L (fun n ↦ quadTailExp n + linTailExp (v - Δ) n)
  rw [hrew]
  let α : ℤ → A := fun j ↦ (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs
  have hF : ∀ k : ℕ,
      (∑ᶠ n : Fin (v - 1) → ℕ,
        q ^ (quadTailExp n + linTailExp (v - Δ) n) * fodaQuanoProd q Δ (k : ℤ) n) =
      ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j) := fun k ↦ by
    simpa only [α, show v - (v - Δ) = Δ by omega] using
      fodaQuano_identity q hv (by omega : 1 ≤ v - Δ) (by omega : v - Δ ≤ v) k
  rw [sum_parityKernel_finsum q hΔ L α _ hF]
  refine finsum_congr fun j ↦ ?_
  dsimp only [α]
  rw [mul_assoc ((-1 : A) ^ j.natAbs), ← pow_add,
    natAbs_add_eq_of_nonneg (quad_v_Δ_nonneg hΔ j) (parity_quad_nonneg hΔ j)
      (z := (2 * (v : ℤ) + 1) * (v : ℤ) * j * j + (2 * (v : ℤ) + 1) * (Δ : ℤ) * j) (by ring)]

/-- `Theorem 1.2` (`\label{T1.1}`, `\eqref{1.3}`, `lines 181–195` and `398–400`): unrestricted
joint `finsum` polynomial refinement over any commutative ring `A` for $2 \le v$, $\Delta < v$,
and $L \in \mathbb{N}$. -/
theorem theorem1_1_identity {A : Type*} [CommRing A] (q : A) {v Δ : ℕ} (hv : 2 ≤ v)
    (hΔ : Δ < v) (L : ℕ) :
    (∑ᶠ p : ℕ × ℕ × (Fin (v - 1) → ℕ),
        q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) +
            quadTailExp p.2.2 + linTailExp (v - Δ) p.2.2) *
          qTrinomPair q L p.1 (2 * p.2.1 + Δ) *
          fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((2 * (v : ℤ) + 1) * (v : ℤ) * j * j +
              (2 * (v : ℤ) + 1) * (Δ : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - (Δ : ℤ) - 2 * (v : ℤ) * j) := by
  have h1 :
      (∑ᶠ p : ℕ × ℕ × (Fin (v - 1) → ℕ),
          q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) +
              quadTailExp p.2.2 + linTailExp (v - Δ) p.2.2) *
            qTrinomPair q L p.1 (2 * p.2.1 + Δ) * fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2) =
        ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
          ∑ᶠ n : Fin (v - 1) → ℕ,
            q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k) +
                quadTailExp n + linTailExp (v - Δ) n) *
              qTrinomPair q L m (2 * k + Δ) * fodaQuanoProd q Δ (k : ℤ) n := by
    simpa only [add_assoc] using
      finsum_parity_multi_eq_sum_range q hv Δ L (fun n ↦ quadTailExp n + linTailExp (v - Δ) n)
  exact h1.trans (theorem1_1_sum_range q hv hΔ L)

/-- Identification of Bressoud's alternating $q$-binomial polynomial in `\eqref{1.4}` (`line 200`)
with the bilateral `finsum` right-hand side of `Theorem 1.2` for $\Delta < v$. -/
theorem bressoudG_theorem1_1_eq_finsum {A : Type*} [CommRing A] (q : A) {v Δ : ℕ}
    (hΔ : Δ < v) (L : ℕ) :
    bressoudG q ((L : ℤ) - (Δ : ℤ)) ((L : ℤ) + (Δ : ℤ))
        (((v + Δ : ℕ) : ℚ) * (1 + 1 / (2 * (v : ℚ))))
        (((v - Δ : ℕ) : ℚ) * (1 + 1 / (2 * (v : ℚ)))) (2 * v) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((2 * (v : ℤ) + 1) * (v : ℤ) * j * j +
              (2 * (v : ℤ) + 1) * (Δ : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - (Δ : ℤ) - 2 * (v : ℤ) * j) := by
  have hK : 0 < 2 * v := by omega
  have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let α : ℚ := ((v + Δ : ℕ) : ℚ) * (1 + 1 / (2 * (v : ℚ)))
  let β : ℚ := ((v - Δ : ℕ) : ℚ) * (1 + 1 / (2 * (v : ℚ)))
  have ha : α * ((2 * v : ℕ) : ℚ) = (((v + Δ) * (2 * v + 1) : ℕ) : ℚ) := by
    dsimp [α]; push_cast; field_simp [hvQ]
  have hb : β * ((2 * v : ℕ) : ℚ) = (((v - Δ) * (2 * v + 1) : ℕ) : ℚ) := by
    dsimp [β]; push_cast [Nat.cast_sub hΔ.le]; field_simp [hvQ]
  rw [bressoudG_eq_finsum q _ _ α β hK]
  refine finsum_congr fun j ↦ ?_
  let e : ℤ := (2 * (v : ℤ) + 1) * (v : ℤ) * j * j + (2 * (v : ℤ) + 1) * (Δ : ℤ) * j
  have hnn : 0 ≤ e := by dsimp [e]; linarith [quad_v_Δ_nonneg hΔ j, parity_quad_nonneg hΔ j]
  have hexp : bressoudExp α β (2 * v) j = e.natAbs := by
    have hQ : ((bressoudExp α β (2 * v) j : ℕ) : ℚ) = ((e.natAbs : ℕ) : ℚ) := by
      rw [bressoudExp_nonneg_of_mul ha hb j, bressoudExpRat_def, natCast_natAbs_rat_of_nonneg hnn]
      dsimp [α, β, e]; push_cast [Nat.cast_sub hΔ.le]; field_simp [hvQ]; ring
    exact_mod_cast hQ
  rw [hexp, show ((L : ℤ) - (Δ : ℤ)) + ((L : ℤ) + (Δ : ℤ)) = 2 * (L : ℤ) by ring,
    show ((L : ℤ) - (Δ : ℤ)) - ((2 * v : ℕ) : ℤ) * j =
      (L : ℤ) - (Δ : ℤ) - 2 * (v : ℤ) * j by push_cast; ring]

/-- Polynomial positivity `\eqref{1.4}` (`lines 198–202`): for $2 \le v$, $\Delta < v$, and
$L \in \mathbb{N}$, $G(L - \Delta, L + \Delta, (v + \Delta)(1 + \frac{1}{2 v}),
(v - \Delta)(1 + \frac{1}{2 v}), 2 v, X) \in R[X]$ has nonnegative coefficients over any ordered
commutative ring `R`. -/
theorem hasNonnegCoeffs_theorem1_1_bressoudG (R : Type*) [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {v Δ : ℕ} (hv : 2 ≤ v) (hΔ : Δ < v) (L : ℕ) :
    (polyBressoudG R ((L : ℤ) - (Δ : ℤ)) ((L : ℤ) + (Δ : ℤ))
        (((v + Δ : ℕ) : ℚ) * (1 + 1 / (2 * (v : ℚ))))
        (((v - Δ : ℕ) : ℚ) * (1 + 1 / (2 * (v : ℚ)))) (2 * v)).HasNonnegCoeffs := by
  have hd : 0 < v - 1 := by omega
  rw [polyBressoudG_def, bressoudG_theorem1_1_eq_finsum _ hΔ L,
    ← theorem1_1_sum_range (Polynomial.X : R[X]) hv hΔ L]
  refine Polynomial.HasNonnegCoeffs.sum _ fun m _ ↦
    Polynomial.HasNonnegCoeffs.sum _ fun k hk ↦ ?_
  rw [finsum_mul_fodaQuanoProd_eq_sum hd (Polynomial.X : R[X]) Δ k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  exact Polynomial.HasNonnegCoeffs.sum _ fun n _ ↦
    ((Polynomial.hasNonnegCoeffs_X_pow _).mul
      (hasNonnegCoeffs_qTrinom_1_3 R L m (2 * k + Δ))).mul
      (hasNonnegCoeffs_fodaQuanoProd R Δ (k : ℤ) n)

/-- Admissibility of `\eqref{1.4}` in Bressoud's `Conjecture 1.1` (`line 203`) for $2 \le v$,
$\Delta < v$, and $\Delta \le L$. -/
theorem isBressoudAdmissible_1_4 {v Δ L : ℕ} (hv : 2 ≤ v) (hΔ : Δ < v) (hΔL : Δ ≤ L) :
    IsBressoudAdmissible ((L : ℤ) - (Δ : ℤ)) ((L : ℤ) + (Δ : ℤ))
      (((v + Δ : ℕ) : ℚ) * (1 + 1 / (2 * (v : ℚ))))
      (((v - Δ : ℕ) : ℚ) * (1 + 1 / (2 * (v : ℚ)))) (2 * v) := by
  rw [isBressoudAdmissible_of_ne_two (by omega : 2 * v ≠ 2)]
  have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv2Q : (2 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
  have hΔQ : (Δ : ℚ) + 1 ≤ (v : ℚ) := by exact_mod_cast hΔ
  have hΔ0 : (0 : ℚ) ≤ (Δ : ℚ) := Nat.cast_nonneg Δ
  refine ⟨by omega, by omega, by omega,
    ⟨(v + Δ) * (2 * v + 1), (v - Δ) * (2 * v + 1), ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · push_cast; field_simp [hvQ]
  · push_cast [Nat.cast_sub hΔ.le]; field_simp [hvQ]
  · push_cast [Nat.cast_sub hΔ.le]; field_simp [hvQ]; nlinarith
  · push_cast [Nat.cast_sub hΔ.le]; field_simp [hvQ]; nlinarith
  · push_cast [Nat.cast_sub hΔ.le]; field_simp [hvQ]; nlinarith
  · push_cast [Nat.cast_sub hΔ.le]; field_simp [hvQ]; nlinarith

/-- Summability of the joint series `\eqref{1.5}` on `ℕ × ℕ × (Fin (v - 1) → ℕ)` over any
complete normed field `𝕜` when $\lVert q \rVert < 1$ and $2 \le v$. -/
theorem summable_companion_1_5 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {v : ℕ} (hv : 2 ≤ v) (Δ : ℕ) :
    Summable fun p : ℕ × ℕ × (Fin (v - 1) → ℕ) ↦
      q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) +
          quadTailExp p.2.2 + linTailExp (v - Δ) p.2.2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2.1 + Δ))⁻¹ *
        fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2 := by
  simpa only [add_assoc] using (summable_norm_parity_multi hq hv Δ
    (fun n ↦ quadTailExp n + linTailExp (v - Δ) n) (fun _ ↦ Nat.le_add_right _ _)).of_norm

/-- Modulus-$2 v (2 v + 1)$ companion identity `\eqref{1.5}` (`lines 206–214`) over any complete
normed field `𝕜`: for $\lVert q \rVert < 1$, $2 \le v$, and $\Delta < v$, the $L \to \infty$
limit of `Theorem 1.2` evaluates to
$$\frac{(q^{2 v (2 v + 1)}, q^{(2 v + 1)(v - \Delta)}, q^{(2 v + 1)(v + \Delta)};
  q^{2 v (2 v + 1)})_\infty}{(q)_\infty}.$$ -/
theorem companion_1_5 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {v Δ : ℕ} (hv : 2 ≤ v) (hΔ : Δ < v) :
    (∑' p : ℕ × ℕ × (Fin (v - 1) → ℕ),
        q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) +
            quadTailExp p.2.2 + linTailExp (v - Δ) p.2.2) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2.1 + Δ))⁻¹ *
          fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2) =
      (TauCeti.qPochhammerInf (q ^ (2 * v * (2 * v + 1))) (q ^ (2 * v * (2 * v + 1))) *
          TauCeti.qPochhammerInf (q ^ ((2 * v + 1) * (v - Δ))) (q ^ (2 * v * (2 * v + 1))) *
          TauCeti.qPochhammerInf (q ^ ((2 * v + 1) * (v + Δ))) (q ^ (2 * v * (2 * v + 1)))) /
        TauCeti.qPochhammerInf q q := by
  have hiter :
      (∑' p : ℕ × ℕ × (Fin (v - 1) → ℕ),
          q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) +
              quadTailExp p.2.2 + linTailExp (v - Δ) p.2.2) *
            (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2.1 + Δ))⁻¹ *
            fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2) =
        ∑' m : ℕ, ∑' k : ℕ,
          q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) *
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (2 * k + Δ))⁻¹ *
            (∑ᶠ n : Fin (v - 1) → ℕ,
              q ^ (quadTailExp n + linTailExp (v - Δ) n) * fodaQuanoProd q Δ (k : ℤ) n) := by
    simpa only [add_assoc] using tsum_parity_multi_eq_iter hq hv Δ
      (fun n ↦ quadTailExp n + linTailExp (v - Δ) n) (fun _ ↦ Nat.le_add_right _ _)
  rw [hiter]
  have hA₀ : 0 < v * (2 * v + 1) := mul_pos (by omega) (by omega)
  have hB₀ :
      -(((v * (2 * v + 1) : ℕ) : ℤ)) < (2 * (v : ℤ) + 1) * (Δ : ℤ) ∧
        (2 * (v : ℤ) + 1) * (Δ : ℤ) < ((v * (2 * v + 1) : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    exact ⟨by nlinarith, by nlinarith⟩
  let α : ℤ → 𝕜 := fun j ↦ (-1 : 𝕜) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs
  have hexp : ∀ j : ℤ,
      ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs +
        (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * (Δ : ℤ) * j).natAbs =
      (((v * (2 * v + 1) : ℕ) : ℤ) * j ^ 2 + ((2 * (v : ℤ) + 1) * (Δ : ℤ)) * j).natAbs :=
    fun j ↦ natAbs_add_eq_of_nonneg (quad_v_Δ_nonneg hΔ j) (parity_quad_nonneg hΔ j)
      (by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring)
  have hα : Summable fun j : ℤ ↦
      ‖α j‖ * ‖q‖ ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs :=
    (summable_norm_natAbs_quad hq hA₀ ((2 * (v : ℤ) + 1) * (Δ : ℤ)) hB₀).congr fun j ↦ by
      dsimp only [α]; rw [← hexp j, pow_add, ← mul_assoc, norm_mul, norm_pow]
  have hF : ∀ k : ℕ,
      (∑ᶠ n : Fin (v - 1) → ℕ,
        q ^ (quadTailExp n + linTailExp (v - Δ) n) * fodaQuanoProd q Δ (k : ℤ) n) =
      ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j) := fun k ↦ by
    simpa only [α, show v - (v - Δ) = Δ by omega] using
      fodaQuano_identity q hv (by omega : 1 ≤ v - Δ) (by omega : v - Δ ≤ v) k
  rw [tsum_parityKernel_finsum_iter_eq hq hΔ α _ hα hF,
    show (∑' j : ℤ, α j * q ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs) =
        ∑' j : ℤ, (-1 : 𝕜) ^ j.natAbs *
          q ^ (((v * (2 * v + 1) : ℕ) : ℤ) * j ^ 2 +
            ((2 * (v : ℤ) + 1) * (Δ : ℤ)) * j).natAbs from
      tsum_congr fun j ↦ by dsimp only [α]; rw [mul_assoc, ← pow_add, hexp j],
    tsum_natAbs_quad_eq_qPochhammerInf hq hA₀ ((2 * (v : ℤ) + 1) * (Δ : ℤ)) hB₀,
    show 2 * (v * (2 * v + 1)) = 2 * v * (2 * v + 1) by ring,
    toNat_eq_of_intCast_eq (n := (2 * v + 1) * (v - Δ))
      (by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        Nat.cast_sub hΔ.le]; ring),
    toNat_eq_of_intCast_eq (n := (2 * v + 1) * (v + Δ))
      (by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring),
    mul_comm (TauCeti.qPochhammerInf q q)⁻¹, ← div_eq_mul_inv]

end Theorem1_1AndCompanions

/-! ### Part 3: Companion identities `\eqref{1.7}`–`\eqref{1.9}` and $v = 1$ boundary disproof -/

section SecondCompanionFamily

/-- Finite support of the joint `(m, k, n)` summand of `\eqref{1.7}` on
`ℕ × ℕ × (Fin (v - 1) → ℕ)` over any commutative ring `A` when $2 \le v$. -/
theorem finite_support_companion_1_7_term {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 2 ≤ v)
    (Δ L : ℕ) :
    (Function.support fun p : ℕ × ℕ × (Fin (v - 1) → ℕ) ↦
      q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) + quadTailExp p.2.2) *
        qTrinomPair q L p.1 (2 * p.2.1 + Δ) *
        fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2).Finite :=
  (parityMultiBox v L).finite_toSet.subset (support_parity_multi_subset q hv Δ L quadTailExp)

/-- Bounded-outer / `finsum`-inner form of the companion polynomial identity `\eqref{1.7}`
(`lines 224–232` and `728–730`) over any commutative ring `A` for $2 \le v$, $\Delta < v$, and
$L \in \mathbb{N}$. -/
theorem companion_1_7_sum_range {A : Type*} [CommRing A] (q : A) {v Δ : ℕ} (hv : 2 ≤ v)
    (hΔ : Δ < v) (L : ℕ) :
    (∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        ∑ᶠ n : Fin (v - 1) → ℕ,
          q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k) + quadTailExp n) *
            qTrinomPair q L m (2 * k + Δ) * fodaQuanoProd q Δ (k : ℤ) n) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((2 * (v : ℤ) + 1) * (v : ℤ) * j * j +
              2 * (v : ℤ) * (Δ : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - (Δ : ℤ) - 2 * (v : ℤ) * j) := by
  rw [sum_range_parity_multi_factor q hv Δ L quadTailExp]
  let α : ℤ → A := fun j ↦ (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs
  have hF : ∀ k : ℕ,
      (∑ᶠ n : Fin (v - 1) → ℕ, q ^ quadTailExp n * fodaQuanoProd q Δ (k : ℤ) n) =
      ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j) := fun k ↦ by
    simpa only [α, show v - (v - Δ) = Δ by omega] using
      refinement_1_6 q hv (by omega : 1 ≤ v - Δ) (by omega : v - Δ ≤ v) k
  rw [sum_parityKernel_finsum q hΔ L α _ hF]
  refine finsum_congr fun j ↦ ?_
  dsimp only [α]
  have h1 : 0 ≤ (v : ℤ) * j * j := by
    simpa only [mul_assoc] using mul_nonneg (Nat.cast_nonneg v) (mul_self_nonneg j)
  rw [mul_assoc ((-1 : A) ^ j.natAbs), ← pow_add,
    natAbs_add_eq_of_nonneg h1 (parity_quad_nonneg hΔ j)
      (z := (2 * (v : ℤ) + 1) * (v : ℤ) * j * j + 2 * (v : ℤ) * (Δ : ℤ) * j) (by ring)]

/-- Companion polynomial identity `\eqref{1.7}` (`lines 224–232` and `728–730`) in unrestricted
joint `finsum` form over any commutative ring `A` for $2 \le v$, $\Delta < v$, and
$L \in \mathbb{N}$. -/
theorem companion_1_7_identity {A : Type*} [CommRing A] (q : A) {v Δ : ℕ} (hv : 2 ≤ v)
    (hΔ : Δ < v) (L : ℕ) :
    (∑ᶠ p : ℕ × ℕ × (Fin (v - 1) → ℕ),
        q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) + quadTailExp p.2.2) *
          qTrinomPair q L p.1 (2 * p.2.1 + Δ) *
          fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((2 * (v : ℤ) + 1) * (v : ℤ) * j * j +
              2 * (v : ℤ) * (Δ : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - (Δ : ℤ) - 2 * (v : ℤ) * j) :=
  (finsum_parity_multi_eq_sum_range q hv Δ L quadTailExp).trans
    (companion_1_7_sum_range q hv hΔ L)

/-- Boundary counterexample to `\eqref{1.8}` at $(v, \Delta, L) = (1, 0, 2)$ (`line 233` states
$0 \le \Delta < v$ without repeating $v \ge 2$): $G(2, 2, 3/2, 3/2, 2, X) =
1 + X + 2 X^2 - X^3 + X^4$ fails coefficient nonnegativity in $\mathbb{Z}[X]$. -/
theorem not_hasNonnegCoeffs_1_8_v_eq_one :
    ¬ (polyBressoudG ℤ ((2 : ℤ) - (0 : ℤ)) ((2 : ℤ) + (0 : ℤ))
        ((1 : ℚ) + 0 + 1 / 2) ((1 : ℚ) - 0 + 1 / 2) (2 * 1)).HasNonnegCoeffs := by
  have heq :
      polyBressoudG ℤ ((2 : ℤ) - (0 : ℤ)) ((2 : ℤ) + (0 : ℤ))
          ((1 : ℚ) + 0 + 1 / 2) ((1 : ℚ) - 0 + 1 / 2) (2 * 1) =
        polyBressoudG ℤ 2 2 (3 / 2) (3 / 2) 2 := by norm_num
  rw [heq]
  exact not_hasNonnegCoeffs_polyBressoudG_two_two_three_halves_two

/-- Identification of Bressoud's alternating $q$-binomial polynomial in `\eqref{1.8}` (`line 235`)
with the bilateral `finsum` right-hand side of `\eqref{1.7}` for $\Delta < v$. -/
theorem bressoudG_companion_1_8_eq_finsum {A : Type*} [CommRing A] (q : A) {v Δ : ℕ}
    (hΔ : Δ < v) (L : ℕ) :
    bressoudG q ((L : ℤ) - (Δ : ℤ)) ((L : ℤ) + (Δ : ℤ))
        ((v : ℚ) + (Δ : ℚ) + 1 / 2) ((v : ℚ) - (Δ : ℚ) + 1 / 2) (2 * v) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((2 * (v : ℤ) + 1) * (v : ℤ) * j * j +
              2 * (v : ℤ) * (Δ : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - (Δ : ℤ) - 2 * (v : ℤ) * j) := by
  have hK : 0 < 2 * v := by omega
  let α : ℚ := (v : ℚ) + (Δ : ℚ) + 1 / 2
  let β : ℚ := (v : ℚ) - (Δ : ℚ) + 1 / 2
  have ha : α * ((2 * v : ℕ) : ℚ) = ((2 * v * (v + Δ) + v : ℕ) : ℚ) := by
    dsimp [α]; push_cast; ring
  have hb : β * ((2 * v : ℕ) : ℚ) = ((2 * v * (v - Δ) + v : ℕ) : ℚ) := by
    dsimp [β]; push_cast [Nat.cast_sub hΔ.le]; ring
  rw [bressoudG_eq_finsum q _ _ α β hK]
  refine finsum_congr fun j ↦ ?_
  let e : ℤ := (2 * (v : ℤ) + 1) * (v : ℤ) * j * j + 2 * (v : ℤ) * (Δ : ℤ) * j
  have h1 : 0 ≤ (v : ℤ) * j * j := by
    simpa only [mul_assoc] using mul_nonneg (Nat.cast_nonneg v) (mul_self_nonneg j)
  have hnn : 0 ≤ e := by dsimp [e]; linarith [h1, parity_quad_nonneg hΔ j]
  have hexp : bressoudExp α β (2 * v) j = e.natAbs := by
    have hQ : ((bressoudExp α β (2 * v) j : ℕ) : ℚ) = ((e.natAbs : ℕ) : ℚ) := by
      rw [bressoudExp_nonneg_of_mul ha hb j, bressoudExpRat_def, natCast_natAbs_rat_of_nonneg hnn]
      dsimp [α, β, e]; push_cast; ring
    exact_mod_cast hQ
  rw [hexp, show ((L : ℤ) - (Δ : ℤ)) + ((L : ℤ) + (Δ : ℤ)) = 2 * (L : ℤ) by ring,
    show ((L : ℤ) - (Δ : ℤ)) - ((2 * v : ℕ) : ℤ) * j =
      (L : ℤ) - (Δ : ℤ) - 2 * (v : ℤ) * j by push_cast; ring]

/-- Repaired companion positivity `\eqref{1.8}` (`lines 233–237`): for $2 \le v$, $\Delta < v$, and
$L \in \mathbb{N}$, $G(L - \Delta, L + \Delta, v + \Delta + 1/2, v - \Delta + 1/2, 2 v, X) \in R[X]$
has nonnegative coefficients over any ordered commutative ring `R`. -/
theorem hasNonnegCoeffs_companion_1_8_bressoudG (R : Type*) [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {v Δ : ℕ} (hv : 2 ≤ v) (hΔ : Δ < v) (L : ℕ) :
    (polyBressoudG R ((L : ℤ) - (Δ : ℤ)) ((L : ℤ) + (Δ : ℤ))
        ((v : ℚ) + (Δ : ℚ) + 1 / 2) ((v : ℚ) - (Δ : ℚ) + 1 / 2) (2 * v)).HasNonnegCoeffs := by
  have hd : 0 < v - 1 := by omega
  rw [polyBressoudG_def, bressoudG_companion_1_8_eq_finsum _ hΔ L,
    ← companion_1_7_sum_range (Polynomial.X : R[X]) hv hΔ L]
  refine Polynomial.HasNonnegCoeffs.sum _ fun m _ ↦
    Polynomial.HasNonnegCoeffs.sum _ fun k hk ↦ ?_
  rw [finsum_mul_fodaQuanoProd_eq_sum hd (Polynomial.X : R[X]) Δ k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  exact Polynomial.HasNonnegCoeffs.sum _ fun n _ ↦
    ((Polynomial.hasNonnegCoeffs_X_pow _).mul
      (hasNonnegCoeffs_qTrinom_1_3 R L m (2 * k + Δ))).mul
      (hasNonnegCoeffs_fodaQuanoProd R Δ (k : ℤ) n)

/-- Admissibility of `\eqref{1.8}` in Bressoud's `Conjecture 1.1` (`line 238`) for $2 \le v$,
$\Delta < v$, and $\Delta \le L$. -/
theorem isBressoudAdmissible_1_8 {v Δ L : ℕ} (hv : 2 ≤ v) (hΔ : Δ < v) (hΔL : Δ ≤ L) :
    IsBressoudAdmissible ((L : ℤ) - (Δ : ℤ)) ((L : ℤ) + (Δ : ℤ))
      ((v : ℚ) + (Δ : ℚ) + 1 / 2) ((v : ℚ) - (Δ : ℚ) + 1 / 2) (2 * v) := by
  rw [isBressoudAdmissible_of_ne_two (by omega : 2 * v ≠ 2)]
  have hv2Q : (2 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
  have hΔQ : (Δ : ℚ) + 1 ≤ (v : ℚ) := by exact_mod_cast hΔ
  have hΔ0 : (0 : ℚ) ≤ (Δ : ℚ) := Nat.cast_nonneg Δ
  refine ⟨by omega, by omega, by omega,
    ⟨2 * v * (v + Δ) + v, 2 * v * (v - Δ) + v, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · push_cast; ring
  · push_cast [Nat.cast_sub hΔ.le]; ring
  · linarith
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

/-- Summability of the joint companion series `\eqref{1.9}` on
`ℕ × ℕ × (Fin (v - 1) → ℕ)` over any complete normed field `𝕜` when $\lVert q \rVert < 1$ and
$2 \le v$. -/
theorem summable_companion_1_9 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {v : ℕ} (hv : 2 ≤ v) (Δ : ℕ) :
    Summable fun p : ℕ × ℕ × (Fin (v - 1) → ℕ) ↦
      q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) + quadTailExp p.2.2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2.1 + Δ))⁻¹ *
        fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2 :=
  (summable_norm_parity_multi hq hv Δ quadTailExp fun _ ↦ le_rfl).of_norm

/-- Modulus-$2 v (2 v + 1)$ companion identity `\eqref{1.9}` (`lines 241–251`) over any complete
normed field `𝕜`: for $\lVert q \rVert < 1$, $2 \le v$, and $\Delta < v$, the $L \to \infty$
limit of `\eqref{1.7}` evaluates to
$$\frac{(q^{2 v (2 v + 1)}, q^{v (2 v + 1 - 2 \Delta)}, q^{v (2 v + 1 + 2 \Delta)};
  q^{2 v (2 v + 1)})_\infty}{(q)_\infty}.$$ -/
theorem companion_1_9 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {v Δ : ℕ} (hv : 2 ≤ v) (hΔ : Δ < v) :
    (∑' p : ℕ × ℕ × (Fin (v - 1) → ℕ),
        q ^ ((p.1 + p.2.1) ^ 2 + p.2.1 ^ 2 + Δ * (p.1 + 2 * p.2.1) + quadTailExp p.2.2) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2.1 + Δ))⁻¹ *
          fodaQuanoProd q Δ (p.2.1 : ℤ) p.2.2) =
      (TauCeti.qPochhammerInf (q ^ (2 * v * (2 * v + 1))) (q ^ (2 * v * (2 * v + 1))) *
          TauCeti.qPochhammerInf (q ^ (v * (2 * v + 1 - 2 * Δ))) (q ^ (2 * v * (2 * v + 1))) *
          TauCeti.qPochhammerInf (q ^ (v * (2 * v + 1 + 2 * Δ))) (q ^ (2 * v * (2 * v + 1)))) /
        TauCeti.qPochhammerInf q q := by
  rw [tsum_parity_multi_eq_iter hq hv Δ quadTailExp fun _ ↦ le_rfl]
  have hA₀ : 0 < v * (2 * v + 1) := mul_pos (by omega) (by omega)
  have hB₀ :
      -(((v * (2 * v + 1) : ℕ) : ℤ)) < 2 * (v : ℤ) * (Δ : ℤ) ∧
        2 * (v : ℤ) * (Δ : ℤ) < ((v * (2 * v + 1) : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    exact ⟨by nlinarith, by nlinarith⟩
  let α : ℤ → 𝕜 := fun j ↦ (-1 : 𝕜) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs
  have hexp : ∀ j : ℤ,
      ((v : ℤ) * j * j).natAbs +
        (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * (Δ : ℤ) * j).natAbs =
      (((v * (2 * v + 1) : ℕ) : ℤ) * j ^ 2 + (2 * (v : ℤ) * (Δ : ℤ)) * j).natAbs := fun j ↦ by
    have h1 : 0 ≤ (v : ℤ) * j * j := by
      simpa only [mul_assoc] using mul_nonneg (Nat.cast_nonneg v) (mul_self_nonneg j)
    exact natAbs_add_eq_of_nonneg h1 (parity_quad_nonneg hΔ j)
      (by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring)
  have hα : Summable fun j : ℤ ↦
      ‖α j‖ * ‖q‖ ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs :=
    (summable_norm_natAbs_quad hq hA₀ (2 * (v : ℤ) * (Δ : ℤ)) hB₀).congr fun j ↦ by
      dsimp only [α]; rw [← hexp j, pow_add, ← mul_assoc, norm_mul, norm_pow]
  have hF : ∀ k : ℕ,
      (∑ᶠ n : Fin (v - 1) → ℕ, q ^ quadTailExp n * fodaQuanoProd q Δ (k : ℤ) n) =
      ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j) := fun k ↦ by
    simpa only [α, show v - (v - Δ) = Δ by omega] using
      refinement_1_6 q hv (by omega : 1 ≤ v - Δ) (by omega : v - Δ ≤ v) k
  rw [tsum_parityKernel_finsum_iter_eq hq hΔ α _ hα hF,
    show (∑' j : ℤ, α j * q ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs) =
        ∑' j : ℤ, (-1 : 𝕜) ^ j.natAbs *
          q ^ (((v * (2 * v + 1) : ℕ) : ℤ) * j ^ 2 + (2 * (v : ℤ) * (Δ : ℤ)) * j).natAbs from
      tsum_congr fun j ↦ by dsimp only [α]; rw [mul_assoc, ← pow_add, hexp j],
    tsum_natAbs_quad_eq_qPochhammerInf hq hA₀ (2 * (v : ℤ) * (Δ : ℤ)) hB₀,
    show 2 * (v * (2 * v + 1)) = 2 * v * (2 * v + 1) by ring,
    toNat_eq_of_intCast_eq (n := v * (2 * v + 1 - 2 * Δ))
      (by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        Nat.cast_sub (by omega : 2 * Δ ≤ 2 * v + 1)]; ring),
    toNat_eq_of_intCast_eq (n := v * (2 * v + 1 + 2 * Δ))
      (by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring),
    mul_comm (TauCeti.qPochhammerInf q q)⁻¹, ← div_eq_mul_inv]

/-- Non-degenerate intended-domain witness at $(v, \Delta, L) = (2, 1, 2)$ ($v \ge 2$,
$0 < \Delta < v$, $\Delta \le L$) jointly instantiating both Bressoud admissibility and polynomial
coefficient nonnegativity for `\eqref{1.4}` and `\eqref{1.8}`. -/
theorem intended_domain_witness_1_4_and_1_8 :
    IsBressoudAdmissible 1 3 (15 / 4) (5 / 4) 4 ∧
      (polyBressoudG ℤ 1 3 (15 / 4) (5 / 4) 4).HasNonnegCoeffs ∧
      IsBressoudAdmissible 1 3 (7 / 2) (3 / 2) 4 ∧
      (polyBressoudG ℤ 1 3 (7 / 2) (3 / 2) 4).HasNonnegCoeffs := by
  have ha1 :=
    isBressoudAdmissible_1_4 (v := 2) (Δ := 1) (L := 2) (by decide) (by decide) (by decide)
  have hp1 := hasNonnegCoeffs_theorem1_1_bressoudG ℤ (v := 2) (Δ := 1) (by decide) (by decide) 2
  have ha2 :=
    isBressoudAdmissible_1_8 (v := 2) (Δ := 1) (L := 2) (by decide) (by decide) (by decide)
  have hp2 := hasNonnegCoeffs_companion_1_8_bressoudG ℤ (v := 2) (Δ := 1) (by decide) (by decide) 2
  norm_num at ha1 hp1 ha2 hp2
  exact ⟨ha1, hp1, ha2, hp2⟩

end SecondCompanionFamily

end Papers.arxiv_2111_13994
