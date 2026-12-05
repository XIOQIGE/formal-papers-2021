module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "On the
   growth and zeros of polynomials attached to arithmetic functions", arXiv:2101.04654,
   https://arxiv.org/abs/2101.04654. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04654.ImprovementA
public import Papers.arxiv_2101_04654.ImprovementB

/-!
# Comparing Improvement A and Improvement B, and the Constant-One Toy Example

Formalization of Section 2.3 (comparing the threshold constants $\kappa_{1,\varepsilon}$ and
$\kappa_{2,\varepsilon}$ from Improvements A and B) and Section 3.1 (the toy example
$g(n) = 1$, yielding the explicit product formula for $P_n^{\mathbf{1}, h}(x)$) of Heim and
Neuhauser (`arXiv:2101.04654`).

## Main declarations

* `summable_gTwoTerm_of_summable_gOneTerm`, `gOneRadius_le_gTwoRadius`: comparison of summability
  and convergence radii between $G_1$ and $G_2$.
* `gTwoSeries_le_gOneSeries`: the comparison bound
  $G_2(T) \le (1 + |g(2)| T) G_1(T) - |g(2)| T$.
* `kappaB_le_kappaA`, `exists_improvementB_le_kappaA`, `sInf_kappaB_le_sInf_kappaA`: proof that
  every admissible Improvement A pair $(\varepsilon_1, T)$ yields an admissible Improvement B pair
  $(\varepsilon_2, T)$ with $\kappa_{2,\varepsilon_2} \le \kappa_{1,\varepsilon_1}$, so the
  infimal Improvement B constant never exceeds the infimal Improvement A constant.
* `constOneSeq`: the constant-$1$ sequence $g(n) = 1$.
* `gTwoSeries_constOneSeq`, `gTwoRadius_constOneSeq`: vanishing of $G_2$ and infinite radius of
  convergence for $g \equiv 1$.
* `norm_eval_attachedPoly_constOne_bounds_eps`, `norm_eval_attachedPoly_constOne_eq_step`,
  `norm_eval_attachedPoly_constOne_eq_prod`, `eval_attachedPoly_constOne_eq_prod`,
  `attachedPoly_constOne_eq_prod`: Section 3.1 limit derivation from Improvement B and the closed
  product formula for $P_n^{\mathbf{1}, h}(x)$.

## Source correspondence

* `main.tex` (`arXiv:2101.04654`):
  * Section 2.3 ("Comparing Improvement A and Improvement B", L507–546):
    `summable_gTwoTerm_of_summable_gOneTerm`, `gOneRadius_le_gTwoRadius`,
    `gTwoSeries_le_gOneSeries`, `kappaB_le_kappaA`, `exists_improvementB_le_kappaA`,
    `sInf_kappaB_le_sInf_kappaA`.
  * Section 3.1 ("Toy example", L563–594):
    `constOneSeq`, `gTwoSeries_constOneSeq`, `gTwoRadius_constOneSeq`,
    `norm_eval_attachedPoly_constOne_bounds_eps`, `norm_eval_attachedPoly_constOne_eq_step`,
    `norm_eval_attachedPoly_constOne_eq_prod`, `eval_attachedPoly_constOne_eq_prod`,
    `attachedPoly_constOne_eq_prod`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04654

open Polynomial
open scoped ENNReal

section CompareAB

private lemma gTwoTerm_le_add_gOneTerm (g : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    gTwoTerm g T k ≤
      (if k < 2 then 0 else gOneTerm g T k) +
        (if k < 2 then 0 else ‖g 2‖ * T * gOneTerm g T (k - 1)) := by
  by_cases hk : k < 2
  · simp [gTwoTerm_lt_two, hk]
  · have hk2 : 2 ≤ k := Nat.not_lt.mp hk
    have hk1 : 1 ≤ k := by omega
    have hkm1 : 1 ≤ k - 1 := by omega
    have hk_eq : k - 1 + 1 = k := by omega
    simp only [hk, ↓reduceIte, gTwoTerm_of_two_le g T hk2, gOneTerm_of_one_le g T hk1,
      gOneTerm_of_one_le g T hkm1, hk_eq]
    have htri : ‖g (k + 1) - g 2 * g k‖ ≤ ‖g (k + 1)‖ + ‖g 2‖ * ‖g k‖ := by
      simpa [norm_mul] using norm_sub_le (g (k + 1)) (g 2 * g k)
    have hpow : T * (‖g k‖ * T ^ (k - 1)) = ‖g k‖ * T ^ k := by
      have hpow' : T * T ^ (k - 1) = T ^ k := by
        rw [← pow_succ', hk_eq]
      calc
        T * (‖g k‖ * T ^ (k - 1)) = ‖g k‖ * (T * T ^ (k - 1)) := by ring
        _ = ‖g k‖ * T ^ k := by rw [hpow']
    calc
      ‖g (k + 1) - g 2 * g k‖ * T ^ k
          ≤ (‖g (k + 1)‖ + ‖g 2‖ * ‖g k‖) * T ^ k :=
        mul_le_mul_of_nonneg_right htri (pow_nonneg hT k)
      _ = ‖g (k + 1)‖ * T ^ k + ‖g 2‖ * (‖g k‖ * T ^ k) := by ring
      _ = ‖g (k + 1)‖ * T ^ k + ‖g 2‖ * T * (‖g k‖ * T ^ (k - 1)) := by
        rw [← hpow]
        ring

/-- Summability of `gOneTerm g T` for `0 ≤ T` implies summability of `gTwoTerm g T`. -/
theorem summable_gTwoTerm_of_summable_gOneTerm {g : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable (gOneTerm g T)) :
    Summable (gTwoTerm g T) := by
  have hs1 : Summable fun k : ℕ ↦ if k < 2 then 0 else gOneTerm g T k := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hs
    · split_ifs
      · exact le_rfl
      · exact gOneTerm_nonneg g hT k
    · split_ifs
      · exact gOneTerm_nonneg g hT k
      · exact le_rfl
  have hs_shift : Summable fun k : ℕ ↦ ‖g 2‖ * T * gOneTerm g T (k - 1) := by
    have hshift : Summable fun k : ℕ ↦ gOneTerm g T (k - 1) := by
      rw [← summable_nat_add_iff 1]
      simpa using hs
    exact hshift.mul_left (‖g 2‖ * T)
  have hs2 : Summable fun k : ℕ ↦ if k < 2 then 0 else ‖g 2‖ * T * gOneTerm g T (k - 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hs_shift
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (norm_nonneg _) hT) (gOneTerm_nonneg g hT (k - 1))
    · split_ifs
      · exact mul_nonneg (mul_nonneg (norm_nonneg _) hT) (gOneTerm_nonneg g hT (k - 1))
      · exact le_rfl
  exact Summable.of_nonneg_of_le (gTwoTerm_nonneg g hT)
    (gTwoTerm_le_add_gOneTerm g hT) (hs1.add hs2)

/-- The radius of convergence of $G_1$ never exceeds that of $G_2$. -/
theorem gOneRadius_le_gTwoRadius (g : ℕ → ℂ) : gOneRadius g ≤ gTwoRadius g := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hr_ne_top : r ≠ ⊤ := ne_top_of_lt hr
  have hr_eq : ENNReal.ofReal r.toReal = r := ENNReal.ofReal_toReal hr_ne_top
  rw [← hr_eq] at hr ⊢
  have hs1 : Summable (gOneTerm g r.toReal) :=
    summable_gOneTerm_of_lt_radius ENNReal.toReal_nonneg hr
  exact le_gTwoRadius_of_summable ENNReal.toReal_nonneg
    (summable_gTwoTerm_of_summable_gOneTerm ENNReal.toReal_nonneg hs1)

/-- Comparison estimate between the two growth series:
$G_2(T) \le (1 + |g(2)| T) G_1(T) - |g(2)| T$ for `0 ≤ T` whenever `gOneTerm g T` is summable. -/
theorem gTwoSeries_le_gOneSeries {g : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable (gOneTerm g T)) :
    gTwoSeries g T ≤ (1 + ‖g 2‖ * T) * gOneSeries g T - ‖g 2‖ * T := by
  have hs2 : Summable (gTwoTerm g T) := summable_gTwoTerm_of_summable_gOneTerm hT hs
  have hs_tail1 : Summable fun k : ℕ ↦ if k < 2 then 0 else gOneTerm g T k := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hs
    · split_ifs
      · exact le_rfl
      · exact gOneTerm_nonneg g hT k
    · split_ifs
      · exact gOneTerm_nonneg g hT k
      · exact le_rfl
  have hs_shift : Summable fun k : ℕ ↦ ‖g 2‖ * T * gOneTerm g T (k - 1) := by
    have hshift : Summable fun k : ℕ ↦ gOneTerm g T (k - 1) := by
      rw [← summable_nat_add_iff 1]
      simpa using hs
    exact hshift.mul_left (‖g 2‖ * T)
  have hs_tail2 : Summable fun k : ℕ ↦ if k < 2 then 0 else ‖g 2‖ * T * gOneTerm g T (k - 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hs_shift
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (norm_nonneg _) hT) (gOneTerm_nonneg g hT (k - 1))
    · split_ifs
      · exact mul_nonneg (mul_nonneg (norm_nonneg _) hT) (gOneTerm_nonneg g hT (k - 1))
      · exact le_rfl
  have hsum1 :
      ∑' k : ℕ, (if k < 2 then 0 else gOneTerm g T k) = gOneSeries g T - ‖g 2‖ * T := by
    have h1 := hs.tsum_eq_zero_add
    have hs1 : Summable fun k : ℕ ↦ gOneTerm g T (k + 1) := (summable_nat_add_iff 1).mpr hs
    have h2 := hs1.tsum_eq_zero_add
    have h1' := hs_tail1.tsum_eq_zero_add
    have hs1' : Summable fun k : ℕ ↦ if k + 1 < 2 then 0 else gOneTerm g T (k + 1) :=
      (summable_nat_add_iff 1).mpr hs_tail1
    have h2' := hs1'.tsum_eq_zero_add
    have htail_eq :
        (fun k : ℕ ↦ if k + 1 + 1 < 2 then 0 else gOneTerm g T (k + 1 + 1)) =
          fun k : ℕ ↦ gOneTerm g T (k + 1 + 1) := by
      ext k
      simp
    rw [h1', h2', htail_eq]
    simp only [Nat.zero_lt_two, ↓reduceIte, zero_add, Nat.reduceLT]
    rw [gOneSeries_def, h1, h2, gOneTerm_zero, zero_add, gOneTerm_of_one_le g T le_rfl, pow_one]
    ring
  have hsum2 :
      ∑' k : ℕ, (if k < 2 then 0 else ‖g 2‖ * T * gOneTerm g T (k - 1)) =
        ‖g 2‖ * T * gOneSeries g T := by
    have h1' := hs_tail2.tsum_eq_zero_add
    have hs1' : Summable fun k : ℕ ↦
        if k + 1 < 2 then 0 else ‖g 2‖ * T * gOneTerm g T (k + 1 - 1) :=
      (summable_nat_add_iff 1).mpr hs_tail2
    have h2' := hs1'.tsum_eq_zero_add
    have htail_eq :
        (fun k : ℕ ↦ if k + 1 + 1 < 2 then 0 else ‖g 2‖ * T * gOneTerm g T (k + 1 + 1 - 1)) =
          fun k : ℕ ↦ ‖g 2‖ * T * gOneTerm g T (k + 1) := by
      ext k
      simp
    rw [h1', h2', htail_eq]
    simp only [Nat.zero_lt_two, ↓reduceIte, zero_add, Nat.reduceLT, tsum_mul_left]
    rw [gOneSeries_def, hs.tsum_eq_zero_add, gOneTerm_zero, zero_add]
  calc
    gTwoSeries g T
        = ∑' k : ℕ, gTwoTerm g T k := gTwoSeries_def g T
    _ ≤ ∑' k : ℕ, ((if k < 2 then 0 else gOneTerm g T k) +
          (if k < 2 then 0 else ‖g 2‖ * T * gOneTerm g T (k - 1))) :=
      hs2.tsum_le_tsum (gTwoTerm_le_add_gOneTerm g hT) (hs_tail1.add hs_tail2)
    _ = (∑' k : ℕ, if k < 2 then 0 else gOneTerm g T k) +
          ∑' k : ℕ, (if k < 2 then 0 else ‖g 2‖ * T * gOneTerm g T (k - 1)) :=
      hs_tail1.tsum_add hs_tail2
    _ = (gOneSeries g T - ‖g 2‖ * T) + ‖g 2‖ * T * gOneSeries g T := by rw [hsum1, hsum2]
    _ = (1 + ‖g 2‖ * T) * gOneSeries g T - ‖g 2‖ * T := by ring

private lemma kappaB_le_kappaA_aux (g : ℕ → ℂ) {ε₁ ε₂ T : ℝ} (hε₁ : ε₁ < 1) (hT : 0 < T)
    (hε₂ : ε₂ ≤ (1 + ‖g 2‖ * T) * ε₁ - ‖g 2‖ * T) :
    ε₂ < 1 ∧ kappaB g ε₂ T ≤ kappaA ε₁ T := by
  have h1ε₁ : 0 < 1 - ε₁ := sub_pos.mpr hε₁
  have hfac : 0 < 1 + ‖g 2‖ * T := by positivity
  have hid : 1 - ((1 + ‖g 2‖ * T) * ε₁ - ‖g 2‖ * T) = (1 - ε₁) * (1 + ‖g 2‖ * T) := by ring
  have h1ε₂ : (1 - ε₁) * (1 + ‖g 2‖ * T) ≤ 1 - ε₂ := by linarith
  have h1ε₂_pos : 0 < 1 - ε₂ := lt_of_lt_of_le (mul_pos h1ε₁ hfac) h1ε₂
  refine ⟨sub_pos.mp h1ε₂_pos, ?_⟩
  rw [kappaB_def, kappaA_def]
  have hinv_le : 1 / (1 - ε₂) ≤ 1 / ((1 - ε₁) * (1 + ‖g 2‖ * T)) :=
    one_div_le_one_div_of_le (mul_pos h1ε₁ hfac) h1ε₂
  have hnum_nonneg : 0 ≤ 1 / T + ‖g 2‖ := by positivity
  have hrew : 1 / T + ‖g 2‖ = (1 + ‖g 2‖ * T) * (1 / T) := by
    field_simp [hT.ne']
  calc
    1 / (1 - ε₂) * (1 / T + ‖g 2‖)
        ≤ 1 / ((1 - ε₁) * (1 + ‖g 2‖ * T)) * (1 / T + ‖g 2‖) :=
      mul_le_mul_of_nonneg_right hinv_le hnum_nonneg
    _ = 1 / ((1 - ε₁) * (1 + ‖g 2‖ * T)) * ((1 + ‖g 2‖ * T) * (1 / T)) := by rw [hrew]
    _ = 1 / (1 - ε₁) * (1 / T) := by field_simp [h1ε₁.ne', hfac.ne', hT.ne']

/-- Section 2.3 comparison between Improvements A and B: for `ε₁ < 1`, `0 < T` with
`ENNReal.ofReal T < gOneRadius g`, and any `ε₂` satisfying
`(1 + ‖g 2‖ * T) * gOneSeries g T - ‖g 2‖ * T ≤ ε₂ ≤ (1 + ‖g 2‖ * T) * ε₁ - ‖g 2‖ * T`,
we have `0 ≤ ε₂`, `ε₂ < 1`, `ENNReal.ofReal T < gTwoRadius g`, `gTwoSeries g T ≤ ε₂`, and
`kappaB g ε₂ T ≤ kappaA ε₁ T`. -/
theorem kappaB_le_kappaA (g : ℕ → ℂ) {ε₁ ε₂ T : ℝ}
    (hε₁₁ : ε₁ < 1) (hT : 0 < T) (hR : ENNReal.ofReal T < gOneRadius g)
    (hε₂_low : (1 + ‖g 2‖ * T) * gOneSeries g T - ‖g 2‖ * T ≤ ε₂)
    (hε₂_high : ε₂ ≤ (1 + ‖g 2‖ * T) * ε₁ - ‖g 2‖ * T) :
    0 ≤ ε₂ ∧ ε₂ < 1 ∧ ENNReal.ofReal T < gTwoRadius g ∧
      gTwoSeries g T ≤ ε₂ ∧ kappaB g ε₂ T ≤ kappaA ε₁ T := by
  have hs1 : Summable (gOneTerm g T) := summable_gOneTerm_of_lt_radius hT.le hR
  have hg2T : ‖g 2‖ * T ≤ gOneSeries g T := norm_mul_le_gOneSeries hT.le hs1
  have hε₂_nonneg : 0 ≤ ε₂ := by
    have hfac : 0 ≤ 1 + ‖g 2‖ * T := by positivity
    calc
      0 ≤ (‖g 2‖ * T) ^ 2 := sq_nonneg _
      _ = (1 + ‖g 2‖ * T) * (‖g 2‖ * T) - ‖g 2‖ * T := by ring
      _ ≤ (1 + ‖g 2‖ * T) * gOneSeries g T - ‖g 2‖ * T := by
        linarith [mul_le_mul_of_nonneg_left hg2T hfac]
      _ ≤ ε₂ := hε₂_low
  have hcmp := kappaB_le_kappaA_aux g hε₁₁ hT hε₂_high
  have hR₂ : ENNReal.ofReal T < gTwoRadius g := lt_of_lt_of_le hR (gOneRadius_le_gTwoRadius g)
  have hG₂ : gTwoSeries g T ≤ ε₂ := (gTwoSeries_le_gOneSeries hT.le hs1).trans hε₂_low
  exact ⟨hε₂_nonneg, hcmp.1, hR₂, hG₂, hcmp.2⟩

/-- Every admissible Improvement A parameter pair `(ε₁, T)` yields an admissible Improvement B
parameter pair `(ε₂, T)` with the same `T` and `kappaB g ε₂ T ≤ kappaA ε₁ T` (in fact equality
at the upper endpoint `ε₂ = (1 + ‖g 2‖ * T) * ε₁ - ‖g 2‖ * T`). -/
theorem exists_improvementB_le_kappaA {g : ℕ → ℂ} {ε₁ T : ℝ} (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ < 1)
    (hT : 0 < T) (hR : ENNReal.ofReal T < gOneRadius g) (hG : gOneSeries g T ≤ ε₁) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ < 1 ∧ ENNReal.ofReal T < gTwoRadius g ∧
      gTwoSeries g T ≤ ε₂ ∧ kappaB g ε₂ T ≤ kappaA ε₁ T := by
  let ε₂ : ℝ := (1 + ‖g 2‖ * T) * ε₁ - ‖g 2‖ * T
  have hs1 : Summable (gOneTerm g T) := summable_gOneTerm_of_lt_radius hT.le hR
  have hg2T_le : ‖g 2‖ * T ≤ ε₁ := (norm_mul_le_gOneSeries hT.le hs1).trans hG
  have hε₂_pos : 0 < ε₂ := by
    have h1ε₁ : 0 < 1 - ε₁ := sub_pos.mpr hε₁₁
    have hsq : 0 < ε₁ ^ 2 := sq_pos_of_pos hε₁₀
    dsimp [ε₂]
    nlinarith
  have hcmp := kappaB_le_kappaA_aux g hε₁₁ hT (ε₂ := ε₂) le_rfl
  have hR₂ : ENNReal.ofReal T < gTwoRadius g := lt_of_lt_of_le hR (gOneRadius_le_gTwoRadius g)
  have hG₂ : gTwoSeries g T ≤ ε₂ := by
    have hfac : 0 ≤ 1 + ‖g 2‖ * T := by positivity
    calc
      gTwoSeries g T ≤ (1 + ‖g 2‖ * T) * gOneSeries g T - ‖g 2‖ * T :=
        gTwoSeries_le_gOneSeries hT.le hs1
      _ ≤ (1 + ‖g 2‖ * T) * ε₁ - ‖g 2‖ * T := by nlinarith
      _ = ε₂ := rfl
  exact ⟨ε₂, hε₂_pos, hcmp.1, hR₂, hG₂, hcmp.2⟩

/-- The infimum of all admissible Improvement B constants `kappaB g ε T` is at most the infimum of
all admissible Improvement A constants `kappaA ε T`, whenever the Improvement A admissible set is
nonempty. -/
theorem sInf_kappaB_le_sInf_kappaA {g : ℕ → ℂ}
    (hne : ({κ : ℝ | ∃ ε T : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < T ∧ ENNReal.ofReal T < gOneRadius g ∧
      gOneSeries g T ≤ ε ∧ κ = kappaA ε T}).Nonempty) :
    sInf {κ : ℝ | ∃ ε T : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < T ∧ ENNReal.ofReal T < gTwoRadius g ∧
      gTwoSeries g T ≤ ε ∧ κ = kappaB g ε T} ≤
    sInf {κ : ℝ | ∃ ε T : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < T ∧ ENNReal.ofReal T < gOneRadius g ∧
      gOneSeries g T ≤ ε ∧ κ = kappaA ε T} := by
  have hbddB : BddBelow {κ : ℝ | ∃ ε T : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < T ∧
      ENNReal.ofReal T < gTwoRadius g ∧ gTwoSeries g T ≤ ε ∧ κ = kappaB g ε T} := by
    refine ⟨0, ?_⟩
    rintro κ ⟨ε, T, _, hε₁, hT, _, _, rfl⟩
    rw [kappaB_def]
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
    positivity
  refine le_csInf hne ?_
  rintro κ₁ ⟨ε₁, T, hε₁₀, hε₁₁, hT, hR, hG, rfl⟩
  obtain ⟨ε₂, hε₂₀, hε₂₁, hR₂, hG₂, hle⟩ :=
    exists_improvementB_le_kappaA hε₁₀ hε₁₁ hT hR hG
  exact (csInf_le hbddB ⟨ε₂, T, hε₂₀, hε₂₁, hT, hR₂, hG₂, rfl⟩).trans hle

end CompareAB

section ToyExample

/-- The constant-`1` arithmetic sequence $g(n) = 1$ for all $n \in \mathbb{N}$. -/
def constOneSeq (K : Type*) [One K] : ℕ → K :=
  fun _ ↦ 1

/-- Evaluation of `constOneSeq`. -/
@[simp]
theorem constOneSeq_apply (K : Type*) [One K] (n : ℕ) : constOneSeq K n = 1 := by
  rfl

/-- Every term of the second growth series vanishes for `g = constOneSeq ℂ`. -/
@[simp]
theorem gTwoTerm_constOneSeq (T : ℝ) (k : ℕ) : gTwoTerm (constOneSeq ℂ) T k = 0 := by
  rw [gTwoTerm_def]
  split_ifs <;> simp

/-- The second growth series $G_2(T)$ vanishes identically for `g = constOneSeq ℂ`. -/
@[simp]
theorem gTwoSeries_constOneSeq (T : ℝ) : gTwoSeries (constOneSeq ℂ) T = 0 := by
  rw [gTwoSeries_def]
  simp

/-- The second growth series of `constOneSeq ℂ` has infinite radius of convergence. -/
theorem gTwoRadius_constOneSeq : gTwoRadius (constOneSeq ℂ) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hr_ne_top : r ≠ ⊤ := ne_top_of_lt hr
  rw [← ENNReal.ofReal_toReal hr_ne_top]
  refine le_gTwoRadius_of_summable ENNReal.toReal_nonneg ?_
  rw [show gTwoTerm (constOneSeq ℂ) r.toReal = 0 from funext (gTwoTerm_constOneSeq _)]
  exact summable_zero

/-- Section 3.1 Improvement B bounds for $g(n) = 1$: for $0 < \varepsilon < 1$, $n \ge 1$, and
$|x| > \frac{1}{1 - \varepsilon} h(n - 1)$,
$\frac{|x + h(n-1)| - \varepsilon |x|}{h(n)} |P_{n-1}^{\mathbf{1},h}(x)| < |P_n^{\mathbf{1},h}(x)|
< \frac{|x + h(n-1)| + \varepsilon |x|}{h(n)} |P_{n-1}^{\mathbf{1},h}(x)|$. -/
theorem norm_eval_attachedPoly_constOne_bounds_eps {h : ℕ → ℝ} {ε : ℝ} {n : ℕ} {x : ℂ}
    (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k) (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hn : 1 ≤ n) (hx : (1 / (1 - ε)) * h (n - 1) < ‖x‖) :
    ((‖x + (h (n - 1) : ℂ)‖ - ε * ‖x‖) / h n) *
          ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ <
        ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) n).eval x‖ ∧
      ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) n).eval x‖ <
        ((‖x + (h (n - 1) : ℂ)‖ + ε * ‖x‖) / h n) *
          ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hhn1_nonneg : 0 ≤ h (n - 1) := by
    cases hn1 : n - 1 with
    | zero => simp [hh₀]
    | succ m => exact (hh_pos (m + 1) (Nat.succ_pos m)).le
  have hgap : 0 < (1 - ε) * ‖x‖ - h (n - 1) := by
    have hmul := mul_lt_mul_of_pos_left hx h1ε
    rw [← mul_assoc, mul_one_div_cancel h1ε.ne', one_mul] at hmul
    linarith
  let T : ℝ := (2 * h (n - 1) + 1) / ((1 - ε) * ‖x‖ - h (n - 1))
  have hT_pos : 0 < T := by positivity
  have hR : ENNReal.ofReal T < gTwoRadius (constOneSeq ℂ) := by
    rw [gTwoRadius_constOneSeq]
    exact ENNReal.ofReal_lt_top
  have hG : gTwoSeries (constOneSeq ℂ) T ≤ ε := by
    rw [gTwoSeries_constOneSeq]
    exact hε₀.le
  have hx_B : kappaB (constOneSeq ℂ) ε T * h (n - 1) < ‖x‖ := by
    rw [kappaB_def, constOneSeq_apply, norm_one]
    have hmul_T : (1 / T) * h (n - 1) < (1 - ε) * ‖x‖ - h (n - 1) := by
      have h1 : (1 / T) * h (n - 1) =
          (h (n - 1) / (2 * h (n - 1) + 1)) * ((1 - ε) * ‖x‖ - h (n - 1)) := by
        dsimp [T]
        field_simp [hgap.ne']
      rw [h1]
      have hfrac : h (n - 1) / (2 * h (n - 1) + 1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      simpa using mul_lt_mul_of_pos_right hfrac hgap
    have hsum : (1 / T + 1) * h (n - 1) < (1 - ε) * ‖x‖ := by linarith
    calc
      1 / (1 - ε) * (1 / T + 1) * h (n - 1)
          = (1 / (1 - ε)) * ((1 / T + 1) * h (n - 1)) := by ring
      _ < (1 / (1 - ε)) * ((1 - ε) * ‖x‖) := mul_lt_mul_of_pos_left hsum (one_div_pos.mpr h1ε)
      _ = ‖x‖ := by field_simp [h1ε.ne']
  have hb := norm_eval_attachedPoly_bounds_B (g := constOneSeq ℂ) (h := h) (ε := ε) (T := T)
    (constOneSeq_apply ℂ 1) hh₀ hh_pos hh_mono hε₀ hε₁ hT_pos hR hG hn hx_B
  simpa [constOneSeq_apply] using hb

/-- Letting $\varepsilon \to 0^+$ in the Improvement B bounds for $g(n) = 1$: for $n \ge 1$ and
$|x| > h(n - 1)$,
$|P_n^{\mathbf{1},h}(x)| = \frac{|x + h(n - 1)|}{h(n)} |P_{n-1}^{\mathbf{1},h}(x)|$. -/
theorem norm_eval_attachedPoly_constOne_eq_step {h : ℕ → ℝ} {n : ℕ} {x : ℂ}
    (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k) (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hn : 1 ≤ n) (hx : h (n - 1) < ‖x‖) :
    ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) n).eval x‖ =
      (‖x + (h (n - 1) : ℂ)‖ / h n) *
        ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ := by
  set a : ℝ := ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) n).eval x‖
  set b : ℝ := (‖x + (h (n - 1) : ℂ)‖ / h n) *
    ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖
  set c : ℝ := (‖x‖ / h n) *
    ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖
  have hhn1_nonneg : 0 ≤ h (n - 1) := by
    cases hn1 : n - 1 with
    | zero => simp [hh₀]
    | succ m => exact (hh_pos (m + 1) (Nat.succ_pos m)).le
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hhn1_nonneg hx
  have hhn_pos : 0 < h n := hh_pos n hn
  have hc_nonneg : 0 ≤ c := by positivity
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < 1 - h (n - 1) / ‖x‖ →
      b - ε * c < a ∧ a < b + ε * c := by
    intro ε hε₀ hε_lt
    have hε₁ : ε < 1 := by
      have hdiv_nonneg : 0 ≤ h (n - 1) / ‖x‖ := div_nonneg hhn1_nonneg hx_pos.le
      linarith
    have hx_eps : (1 / (1 - ε)) * h (n - 1) < ‖x‖ := by
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
      have hdiv : h (n - 1) / ‖x‖ < 1 - ε := by linarith
      have hmul : h (n - 1) < (1 - ε) * ‖x‖ := (div_lt_iff₀ hx_pos).mp hdiv
      calc
        (1 / (1 - ε)) * h (n - 1) < (1 / (1 - ε)) * ((1 - ε) * ‖x‖) :=
          mul_lt_mul_of_pos_left hmul (one_div_pos.mpr h1ε)
        _ = ‖x‖ := by field_simp [h1ε.ne']
    have hb := norm_eval_attachedPoly_constOne_bounds_eps hh₀ hh_pos hh_mono hε₀ hε₁ hn hx_eps
    constructor
    · have hl : ((‖x + (h (n - 1) : ℂ)‖ - ε * ‖x‖) / h n) *
          ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ = b - ε * c := by
        dsimp [b, c]
        ring
      linarith [hb.1]
    · have hr : ((‖x + (h (n - 1) : ℂ)‖ + ε * ‖x‖) / h n) *
          ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ = b + ε * c := by
        dsimp [b, c]
        ring
      linarith [hb.2]
  have hgap : 0 < 1 - h (n - 1) / ‖x‖ := by
    rw [sub_pos, div_lt_one hx_pos]
    exact hx
  have hle : a ≤ b := by
    by_contra hgt
    push Not at hgt
    let ε : ℝ := min ((1 - h (n - 1) / ‖x‖) / 2) ((a - b) / (c + 1))
    have hε₀ : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hε_lt : ε < 1 - h (n - 1) / ‖x‖ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_c : ε * c < a - b := by
      have h1 : ε ≤ (a - b) / (c + 1) := min_le_right _ _
      have h2 : ε * (c + 1) ≤ a - b := (le_div_iff₀ (by linarith)).mp h1
      nlinarith
    linarith [(h_eps ε hε₀ hε_lt).2]
  have hge : b ≤ a := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := min ((1 - h (n - 1) / ‖x‖) / 2) ((b - a) / (c + 1))
    have hε₀ : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hε_lt : ε < 1 - h (n - 1) / ‖x‖ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_c : ε * c < b - a := by
      have h1 : ε ≤ (b - a) / (c + 1) := min_le_right _ _
      have h2 : ε * (c + 1) ≤ b - a := (le_div_iff₀ (by linarith)).mp h1
      nlinarith
    linarith [(h_eps ε hε₀ hε_lt).1]
  exact le_antisymm hle hge

/-- Explicit norm product formula for $P_n^{\mathbf{1}, h}(x)$ when $|x| > h(n - 1)$:
$|P_n^{\mathbf{1},h}(x)| = \prod_{k=0}^{n-1} \frac{|x + h(k)|}{h(k + 1)}$. -/
theorem norm_eval_attachedPoly_constOne_eq_prod {h : ℕ → ℝ} {n : ℕ} {x : ℂ}
    (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k) (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hx : h (n - 1) < ‖x‖) :
    ‖(attachedPoly (constOneSeq ℂ) (fun k ↦ (h k : ℂ)) n).eval x‖ =
      ∏ k ∈ Finset.range n, ‖x + (h k : ℂ)‖ / h (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep := norm_eval_attachedPoly_constOne_eq_step hh₀ hh_pos hh_mono (Nat.succ_pos m) hx
    have hmono : h (m - 1) ≤ h m := by
      cases m with
      | zero => exact le_rfl
      | succ k =>
        cases k with
        | zero =>
          simp only [Nat.add_sub_cancel, hh₀]
          exact (hh_pos 1 le_rfl).le
        | succ j =>
          exact hh_mono (j + 1) (Nat.succ_pos j)
    have hxm : h (m - 1) < ‖x‖ := lt_of_le_of_lt hmono (by simpa using hx)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hstep
    rw [hstep, ih hxm, Finset.prod_range_succ, mul_comm]

/-- Exact evaluation product formula for $P_n^{\mathbf{1}, h}(x)$ over any field `K` with
`h 0 = 0` and `h k ≠ 0` for `1 ≤ k ≤ n`:
$P_n^{\mathbf{1},h}(x) = \frac{\prod_{k=0}^{n-1} (x + h(k))}{\prod_{k=1}^{n} h(k)}$. -/
theorem eval_attachedPoly_constOne_eq_prod {K : Type*} [Field K] {h : ℕ → K} {n : ℕ}
    (hh₀ : h 0 = 0) (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) (x : K) :
    (attachedPoly (constOneSeq K) h n).eval x =
      (∏ k ∈ Finset.range n, (x + h k)) / ∏ k ∈ Finset.Icc 1 n, h k := by
  induction n with
  | zero => simp
  | succ m ih =>
    have ihm : (attachedPoly (constOneSeq K) h m).eval x =
        (∏ k ∈ Finset.range m, (x + h k)) / ∏ k ∈ Finset.Icc 1 m, h k :=
      ih fun k hk1 hkm ↦ hh k hk1 (hkm.trans (Nat.le_succ m))
    have hprod_icc : ∏ k ∈ Finset.Icc 1 (m + 1), h k =
        h (m + 1) * ∏ k ∈ Finset.Icc 1 m, h k := by
      have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.prod_insert (by simp [Finset.mem_Icc])]
    cases m with
    | zero =>
      rw [attachedPoly_one_of_one (constOneSeq_apply K 1)]
      simp only [zero_add, eval_mul, eval_C, eval_X, Finset.range_one, Finset.prod_singleton,
        hh₀, add_zero, Finset.Icc_self, div_eq_mul_inv, mul_comm]
    | succ r =>
      have hshift := eval_attachedPoly_sub_shift (g := constOneSeq K) (h := h) (n := r + 1)
        (Nat.succ_pos r) (constOneSeq_apply K 1) (hh (r + 1) (Nat.succ_pos r) (by omega)) x
      have hsum0 : ∑ k ∈ Finset.Icc 2 (r + 1),
          (constOneSeq K (k + 1) - constOneSeq K 2 * constOneSeq K k) *
            (attachedPoly (constOneSeq K) h (r + 1 - k)).eval x = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [constOneSeq_apply]
      rw [hsum0, mul_zero, constOneSeq_apply, one_mul, sub_eq_zero] at hshift
      rw [hshift, ihm, hprod_icc, Finset.prod_range_succ (fun k ↦ x + h k) (r + 1)]
      ring

/-- Exact polynomial factorization of $P_n^{\mathbf{1}, h}(X)$ over any field `K` with `h 0 = 0`
and `h k ≠ 0` for `1 ≤ k ≤ n`:
$P_n^{\mathbf{1}, h}(X) = \prod_{k=0}^{n-1} C(h(k + 1)^{-1}) (X + C(h(k)))$. -/
theorem attachedPoly_constOne_eq_prod {K : Type*} [Field K] {h : ℕ → K} {n : ℕ}
    (hh₀ : h 0 = 0) (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    attachedPoly (constOneSeq K) h n =
      ∏ k ∈ Finset.range n, C (h (k + 1))⁻¹ * (X + C (h k)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have ihm := ih fun k hk1 hkm ↦ hh k hk1 (hkm.trans (Nat.le_succ m))
    cases m with
    | zero =>
      rw [attachedPoly_one_of_one (constOneSeq_apply K 1)]
      simp [hh₀]
    | succ r =>
      have hstep : attachedPoly (constOneSeq K) h (r + 2) =
          C (h (r + 2))⁻¹ * (X + C (h (r + 1))) * attachedPoly (constOneSeq K) h (r + 1) := by
        have hs1 := attachedPoly_succ (constOneSeq K) h (r + 1)
        have hs0 := attachedPoly_succ (constOneSeq K) h r
        have hIcc : Finset.Icc 1 (r + 2) = insert 1 (Finset.Icc 2 (r + 2)) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hImg : Finset.Icc 2 (r + 2) = (Finset.Icc 1 (r + 1)).image (· + 1) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_image]
          constructor
          · intro hk
            exact ⟨k - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩
            omega
        have hsum_eq :
            ∑ k ∈ Finset.Icc 1 (r + 2),
                C (constOneSeq K k) * attachedPoly (constOneSeq K) h (r + 2 - k) =
              attachedPoly (constOneSeq K) h (r + 1) +
                ∑ j ∈ Finset.Icc 1 (r + 1),
                  C (constOneSeq K j) * attachedPoly (constOneSeq K) h (r + 1 - j) := by
          rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), hImg,
            Finset.sum_image (fun _ _ _ _ heq ↦ Nat.succ.inj heq)]
          simp only [constOneSeq_apply, map_one, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsub : r + 2 - (j + 1) = r + 1 - j := by omega
          rw [hsub]
        have hh_ne : h (r + 1) ≠ 0 := hh (r + 1) (Nat.succ_pos r) (by omega)
        have hX_sum :
            X * ∑ j ∈ Finset.Icc 1 (r + 1),
                C (constOneSeq K j) * attachedPoly (constOneSeq K) h (r + 1 - j) =
              C (h (r + 1)) * attachedPoly (constOneSeq K) h (r + 1) := by
          have hmul := congrArg (C (h (r + 1)) * ·) hs0
          rw [← mul_assoc, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hh_ne, map_one, one_mul] at hmul
          exact hmul.symm
        calc
          attachedPoly (constOneSeq K) h (r + 2)
              = C (h (r + 2))⁻¹ * X *
                  (attachedPoly (constOneSeq K) h (r + 1) +
                    ∑ j ∈ Finset.Icc 1 (r + 1),
                      C (constOneSeq K j) * attachedPoly (constOneSeq K) h (r + 1 - j)) := by
            rw [hs1, hsum_eq]
          _ = C (h (r + 2))⁻¹ * (X * attachedPoly (constOneSeq K) h (r + 1) +
                X * ∑ j ∈ Finset.Icc 1 (r + 1),
                  C (constOneSeq K j) * attachedPoly (constOneSeq K) h (r + 1 - j)) := by ring
          _ = C (h (r + 2))⁻¹ * (X * attachedPoly (constOneSeq K) h (r + 1) +
                C (h (r + 1)) * attachedPoly (constOneSeq K) h (r + 1)) := by rw [hX_sum]
          _ = C (h (r + 2))⁻¹ * (X + C (h (r + 1))) *
                attachedPoly (constOneSeq K) h (r + 1) := by ring
      rw [hstep, ihm,
        Finset.prod_range_succ (fun k ↦ C (h (k + 1))⁻¹ * (X + C (h k))) (r + 1), mul_comm]

end ToyExample

end Papers.arxiv_2101_04654
