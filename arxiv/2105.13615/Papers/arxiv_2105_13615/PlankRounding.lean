module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Yehuda, Amir Yehudayoff, "A Lower Bound
   for Essential Covers of the Cube", arXiv:2105.13615 (v1), https://arxiv.org/abs/2105.13615,
   DOI: https://doi.org/10.1007/s00493-024-00093-4. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13615.Defs

import PaperLib.Probability.Concentration.Bennett
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Plank Lemma, Linear-Algebraic Rounding, and Bernstein Concentration

This module formalizes the geometric, linear-algebraic, and probabilistic rounding tools from
Section 2.4 (`Phase III`) of Gal Yehuda and Amir Yehudayoff,
*A lower bound for essential covers of the cube* (`arXiv:2105.13615v1`), proved under standard
Lean axioms on canonical `Mathlib` and `PaperLib` carriers:

1. **Bang's plank lemma** (`exists_bang_signVec`): Given a finite real symmetric matrix
   `M : Matrix κ κ ℝ` with `1`s on the diagonal, shifts `γ : κ → ℝ`, and `θ ≥ 0`, there exists a
   sign vector `ε : κ → ℝ` satisfying `SignCube.IsSignVec ε` and `θ ≤ |θ * (M *ᵥ ε) i - γ i|` for
   every `i : κ`, deduced from `Matrix.IsSymm.exists_bangSign_mulVec_sub_ge`.
2. **Linear-algebraic vertex rounding** (`exists_linear_rounding`): Given a finite family of
   vectors `V' : κ → ι → ℝ` and a point `z ∈ [-1, 1]^ι`, there exists `w ∈ [-1, 1]^ι` preserving
   `w ⬝ᵥ V' i = z ⬝ᵥ V' i` for all `i : κ` with at most `Fintype.card κ` coordinates strictly
   inside `(-1, 1)`.
3. **Bernstein concentration inequalities** (`bernstein_one_sided_le_of_bound_two`,
   `bernstein_two_sided_le`, `bernstein_two_sided_le_of_bound_two`): One-sided and two-sided
   exponential tail bounds for finite sums of bounded mean-zero mutually independent random
   variables, specialized from Bennett's inequality
   (`PaperLib.Probability.Concentration.Bennett`).

## Main declarations

- `Papers.arxiv_2105_13615.exists_bang_signVec`
- `Papers.arxiv_2105_13615.exists_linear_rounding`
- `Papers.arxiv_2105_13615.bernstein_one_sided_le_of_bound_two`
- `Papers.arxiv_2105_13615.bernstein_two_sided_le`
- `Papers.arxiv_2105_13615.bernstein_two_sided_le_of_bound_two`

## Source correspondence

- `main.tex`, Section 2.4 (`Phase III`):
  - Lemma 8 (``): `exists_bang_signVec`.
  - Claim 9 (``): `exists_linear_rounding`.
  - Theorem 10 (`Bernstein`, `main.tex:475-477` and `485-488`):
    `bernstein_one_sided_le_of_bound_two`, `bernstein_two_sided_le`,
    `bernstein_two_sided_le_of_bound_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13615

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Finset Matrix

/-! ### 1. Bang's plank lemma -/

section BangLemma

/-- Let `M : Matrix κ κ ℝ` be a finite symmetric real matrix with `1`s on the diagonal, let
`γ : κ → ℝ` be arbitrary shifts, and let `θ ≥ 0`. Then there exists `ε : κ → ℝ` in `{-1, 1}^κ`
(`SignCube.IsSignVec ε`) such that `θ ≤ |θ * (M *ᵥ ε) i - γ i|` for every `i : κ`. -/
theorem exists_bang_signVec {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ i : κ, M i i = 1)
    (γ : κ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ ε : κ → ℝ, SignCube.IsSignVec ε ∧
      ∀ i : κ, θ ≤ |θ * (M *ᵥ ε) i - γ i| := by
  obtain ⟨ε, hε, hbang⟩ := hM_symm.exists_bangSign_mulVec_sub_ge (fun _ : κ ↦ hθ) γ
  refine ⟨ε, (SignCube.isSignVec_iff ε).mpr hε, fun i ↦ ?_⟩
  have hbi := hbang i
  have hsmul : (M *ᵥ fun j : κ ↦ θ * ε j) i = θ * (M *ᵥ ε) i := by
    change (M *ᵥ (θ • ε)) i = θ * (M *ᵥ ε) i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hM_diag i, one_mul, hsmul] at hbi
  exact hbi

end BangLemma

/-! ### 2. Linear-algebraic vertex rounding -/

section LinearRounding

/-- The finite set of fractional coordinates of `w : ι → ℝ` strictly different from `1` and
`-1`. -/
private noncomputable def nonTightCoords {ι : Type*} [Fintype ι] (w : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun j : ι ↦ w j ≠ 1 ∧ w j ≠ -1)

/-- Single dimension-reduction step for `exists_linear_rounding`: when
`Fintype.card κ < (nonTightCoords w).card`, moving along a nonzero vector in the kernel of `V'`
supported on `nonTightCoords w` hits `±1` at a new coordinate while staying inside `[-1, 1]^ι`
and preserving all inner products `w ⬝ᵥ V' i`. -/
private lemma exists_linear_rounding_step {κ ι : Type*} [Fintype κ] [Fintype ι]
    (V' : κ → ι → ℝ) {w : ι → ℝ} (hw_box : ∀ j : ι, |w j| ≤ 1)
    (hm_lt : Fintype.card κ < (nonTightCoords w).card) :
    ∃ w' : ι → ℝ,
      (∀ i : κ, w' ⬝ᵥ V' i = w ⬝ᵥ V' i) ∧
      (∀ j : ι, |w' j| ≤ 1) ∧
      (nonTightCoords w').card < (nonTightCoords w).card := by
  classical
  let N₀ : Finset ι := nonTightCoords w
  let T : (N₀ → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun u i ↦ ∑ j : N₀, u j * V' i j.1
      map_add' := fun u₁ u₂ ↦ by
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext i
        simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hfinrank : Module.finrank ℝ (κ → ℝ) < Module.finrank ℝ (N₀ → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hm_lt
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfinrank
  obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff (LinearMap.ker T)).mp hker
  let uExt : ι → ℝ := fun j ↦ if hj : j ∈ N₀ then u ⟨j, hj⟩ else 0
  have hu_dot : ∀ i : κ, uExt ⬝ᵥ V' i = 0 := by
    intro i
    rw [dotProduct]
    have hsub : ∑ j : ι, uExt j * V' i j = ∑ j ∈ N₀, uExt j * V' i j := by
      refine (Finset.sum_subset (Finset.subset_univ N₀) fun j _ hjN ↦ ?_).symm
      simp [uExt, hjN]
    rw [hsub, ← Finset.sum_coe_sort N₀ (fun j ↦ uExt j * V' i j)]
    have hcoe : (∑ j : N₀, uExt j.1 * V' i j.1) = T u i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [uExt, j.2]
    rw [hcoe]
    exact congrFun (LinearMap.mem_ker.mp hu_mem) i
  have hu_exists : ∃ j₀ : N₀, u j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu_ne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hu_exists
  let S : Finset ι := N₀.filter (fun j ↦ uExt j ≠ 0)
  have hS_ne : S.Nonempty := by
    refine ⟨j₀.1, Finset.mem_filter.mpr ⟨j₀.2, ?_⟩⟩
    simpa [uExt, j₀.2] using hj₀
  let stepMax : ι → ℝ := fun j ↦
    if 0 < uExt j then (1 - w j) / uExt j else (-1 - w j) / uExt j
  have hstep_pos : ∀ j ∈ S, 0 < stepMax j := by
    intro j hj
    obtain ⟨hjN, hju⟩ := Finset.mem_filter.mp hj
    have hbounds := abs_le.mp (hw_box j)
    obtain ⟨hne1, hnem1⟩ := (Finset.mem_filter.mp hjN).2
    have hlt1 : w j < 1 := lt_of_le_of_ne hbounds.2 hne1
    have hgtm1 : -1 < w j := lt_of_le_of_ne hbounds.1 (Ne.symm hnem1)
    dsimp only [stepMax]
    split_ifs with hpos
    · exact div_pos (sub_pos.mpr hlt1) hpos
    · have hneg : uExt j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hju
      exact div_pos_of_neg_of_neg (by linarith) hneg
  let t : ℝ := S.inf' hS_ne stepMax
  have ht_pos : 0 < t := (Finset.lt_inf'_iff hS_ne).mpr hstep_pos
  obtain ⟨jStar, hjStar_mem, hjStar_eq⟩ := Finset.exists_mem_eq_inf' hS_ne stepMax
  let w' : ι → ℝ := fun j ↦ w j + t * uExt j
  have hw'_box : ∀ j : ι, |w' j| ≤ 1 := by
    intro j
    by_cases hju : uExt j = 0
    · simp [w', hju, hw_box j]
    · by_cases hjN : j ∈ N₀
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hjN, hju⟩
        have htle : t ≤ stepMax j := Finset.inf'_le stepMax hjS
        have hbounds := abs_le.mp (hw_box j)
        dsimp only [stepMax] at htle
        rw [abs_le]
        split_ifs at htle with hpos
        · have hmul : t * uExt j ≤ 1 - w j := (le_div_iff₀ hpos).mp htle
          have hnn : 0 ≤ t * uExt j := mul_nonneg ht_pos.le hpos.le
          refine ⟨?_, ?_⟩ <;> dsimp only [w'] <;> linarith
        · have hneg : uExt j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hju
          have hmul : -1 - w j ≤ t * uExt j := (le_div_iff_of_neg hneg).mp htle
          have hnp : t * uExt j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hneg.le
          refine ⟨?_, ?_⟩ <;> dsimp only [w'] <;> linarith
      · exact False.elim (hju (by simp [uExt, hjN]))
  have hjStar_tight : jStar ∉ nonTightCoords w' := by
    obtain ⟨_, hju⟩ := Finset.mem_filter.mp hjStar_mem
    have ht_eq : t = stepMax jStar := hjStar_eq
    dsimp only [stepMax] at ht_eq
    simp only [nonTightCoords, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not]
    split_ifs at ht_eq with hpos
    · left
      dsimp only [w']
      rw [ht_eq, div_mul_cancel₀ _ hpos.ne']
      ring
    · right
      dsimp only [w']
      rw [ht_eq, div_mul_cancel₀ _ hju]
      ring
  have hsub_N₀ : nonTightCoords w' ⊆ N₀ := by
    intro j hj
    by_contra hjN
    have hju : uExt j = 0 := by simp [uExt, hjN]
    have hwj : w' j = w j := by simp [w', hju]
    have hj_orig : j ∈ N₀ := by
      simp only [N₀, nonTightCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [← hwj]
    exact hjN hj_orig
  have hssub : nonTightCoords w' ⊂ N₀ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub_N₀, fun heq ↦ hjStar_tight ?_⟩
    rw [heq]
    exact (Finset.mem_filter.mp hjStar_mem).1
  refine ⟨w', fun i ↦ ?_, hw'_box, Finset.card_lt_card hssub⟩
  have hadd : w' = w + t • uExt := rfl
  rw [hadd, add_dotProduct, smul_dotProduct, smul_eq_mul, hu_dot i, mul_zero, add_zero]

/-- Given a finite family of vectors `V' : κ → ι → ℝ` and a point `z : ι → ℝ` in the unit cube
`[-1, 1]^ι`, there exists `w : ι → ℝ` in `[-1, 1]^ι` preserving all inner products
`w ⬝ᵥ V' i = z ⬝ᵥ V' i` (`i : κ`) such that at most `Fintype.card κ` coordinates of `w` differ
from `±1`. -/
theorem exists_linear_rounding {κ ι : Type*} [Fintype κ] [Fintype ι]
    (V' : κ → ι → ℝ) {z : ι → ℝ} (hz : ∀ j : ι, |z j| ≤ 1) :
    ∃ w : ι → ℝ,
      (∀ i : κ, w ⬝ᵥ V' i = z ⬝ᵥ V' i) ∧
      (∀ j : ι, |w j| ≤ 1) ∧
      (Finset.univ.filter (fun j : ι ↦ w j ≠ 1 ∧ w j ≠ -1)).card ≤ Fintype.card κ := by
  suffices h : ∀ (k : ℕ) (w : ι → ℝ),
      (∀ i : κ, w ⬝ᵥ V' i = z ⬝ᵥ V' i) →
      (∀ j : ι, |w j| ≤ 1) →
      (nonTightCoords w).card = k →
      ∃ w' : ι → ℝ,
        (∀ i : κ, w' ⬝ᵥ V' i = z ⬝ᵥ V' i) ∧
        (∀ j : ι, |w' j| ≤ 1) ∧
        (nonTightCoords w').card ≤ Fintype.card κ from
    h (nonTightCoords z).card z (fun _ ↦ rfl) hz rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hw_dot hw_box hk
    by_cases hle : (nonTightCoords w).card ≤ Fintype.card κ
    · exact ⟨w, hw_dot, hw_box, hle⟩
    · obtain ⟨w', hw'_step, hw'_box, hcard_lt⟩ :=
        exists_linear_rounding_step V' hw_box (Nat.lt_of_not_ge hle)
      exact ih (nonTightCoords w').card (hk ▸ hcard_lt) w'
        (fun i ↦ (hw'_step i).trans (hw_dot i)) hw'_box rfl

end LinearRounding

/-! ### 3. Bernstein concentration inequalities -/

section BernsteinConcentration

/-- Sharp one-sided Bernstein upper-tail bound for mutually independent centered `L²(μ)` random
variables bounded almost everywhere from above by `b > 0`, deduced from Bennett's inequality. -/
private lemma bernstein_one_sided_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {b t : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hb_pos : 0 < b) (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-t ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * t / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set v : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv_nonneg : 0 ≤ v :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · rw [h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX hv0.symm ht]
    positivity
  · exact (h_indep.measureReal_sum_ge_le_exp_bennettRate hX hmean hb hb_pos hv_pos ht.le).trans
      (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos ht.le)

/-- One-sided Bernstein concentration inequality for mutually independent mean-zero random
variables `(X i)_{i ∈ s}` satisfying `|X i| ≤ 2` almost everywhere: for every `t > 0`,
`μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ exp (-t ^ 2 / (2 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ + 2 * t))`. -/
theorem bernstein_one_sided_le_of_bound_two {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {t : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ 2)
    (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-t ^ 2 / (2 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + 2 * t)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable 2 (by simpa using hb i hi)
  have hup : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ 2 := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω using (le_abs_self _).trans hω
  refine (bernstein_one_sided_le h_indep hL2 hmean hup (by norm_num) ht).trans
    (Real.exp_le_exp.mpr ?_)
  set v : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)
  have hden_pos : 0 < 2 * (v + 2 * t / 3) := by positivity
  have hdiv : t ^ 2 / (2 * v + 2 * t) ≤ t ^ 2 / (2 * (v + 2 * t / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)
  simpa only [neg_div] using neg_le_neg hdiv

/-- Sharp two-sided Bernstein concentration inequality: for mutually independent mean-zero random
variables `(X i)_{i ∈ s}` bounded almost everywhere by `|X i| ≤ b` (`0 < b`), and every `t > 0`,
`μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-t ^ 2 / (2 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ +
b * t / 3)))`. -/
theorem bernstein_two_sided_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {b t : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hb_pos : 0 < b) (ht : 0 < t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * t / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by simpa using hb i hi)
  have hup : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω using (le_abs_self _).trans hω
  have hlow : ∀ i ∈ s, ∀ᵐ ω ∂μ, -X i ω ≤ b := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω using (neg_le_abs _).trans hω
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hupper := bernstein_one_sided_le h_indep hL2 hmean hup hb_pos ht
  have hlower := bernstein_one_sided_le hneg_indep (fun i hi ↦ (hL2 i hi).neg)
    (fun i hi ↦ by simpa [integral_neg] using hmean i hi) hlow hb_pos ht
  simp only [neg_sq, Finset.sum_neg_distrib] at hlower
  have hsub : {ω | t ≤ |∑ i ∈ s, X i ω|} ⊆
      {ω | t ≤ ∑ i ∈ s, X i ω} ∪ {ω | t ≤ -∑ i ∈ s, X i ω} := fun ω hω ↦ by
    simpa only [Set.mem_union, Set.mem_ofPred_eq] using le_abs.mp hω
  calc
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|}
      ≤ μ.real ({ω | t ≤ ∑ i ∈ s, X i ω} ∪ {ω | t ≤ -∑ i ∈ s, X i ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ ∑ i ∈ s, X i ω} + μ.real {ω | t ≤ -∑ i ∈ s, X i ω} :=
      measureReal_union_le _ _
    _ ≤ _ := (add_le_add hupper hlower).trans_eq (by ring)

/-- Two-sided Bernstein concentration inequality for mutually independent mean-zero random
variables `(X i)_{i ∈ s}` satisfying `|X i| ≤ 2` almost everywhere: for every `t > 0`,
`μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-t ^ 2 / (2 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ + 2 * t))`.
-/
theorem bernstein_two_sided_le_of_bound_two {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {t : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ 2)
    (ht : 0 < t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + 2 * t)) := by
  refine (bernstein_two_sided_le h_indep hX hmean hb (by norm_num) ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  set v : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)
  have hden_pos : 0 < 2 * (v + 2 * t / 3) := by positivity
  have hdiv : t ^ 2 / (2 * v + 2 * t) ≤ t ^ 2 / (2 * (v + 2 * t / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)
  simpa only [neg_div] using neg_le_neg hdiv

end BernsteinConcentration

end Papers.arxiv_2105_13615
