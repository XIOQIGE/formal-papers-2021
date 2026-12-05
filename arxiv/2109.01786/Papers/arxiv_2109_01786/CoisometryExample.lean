module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.Ya. Helemskii, T. Oikhberg, "Free and
   projective generalized multinormed spaces", arXiv:2109.01786 (v1),
   https://arxiv.org/abs/2109.01786v1, DOI: https://doi.org/10.1016/j.jmaa.2022.126660. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2109_01786.Defs
public import Papers.arxiv_2109_01786.L1SumAndMin
public import Papers.arxiv_2109_01786.LpEquivalence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# An `L_1^0(0, 1)`-Strict Coisometry That Fails To Be an `L_1(0, 1)`-Strict Coisometry

This module formalizes the Section 3 example (`\label{r:coisometries}`) of Helemskii and Oikhberg
(*Free and projective generalized multinormed spaces*, arXiv:2109.01786v1) showing that an
`L_1^0(0, 1)`-strict coisometry between Bochner `L_1(0, 1)`-spaces need not be an
`L_1(0, 1)`-strict coisometry, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Specifically, let `I = [0, 2π)`, `G = ℓ_1(I)`, `E = ℓ_2^2` (`EuclideanSpace ℝ (Fin 2)`), and equip
`G` and `E` with their Bochner `L_1(0, 1)`-space structures `bochnerL1LSpace` over Lebesgue measure
`μ` restricted to `(0, 1)`:
1. The continuous linear operator `coisomCLM : G →L[ℝ] E` sending the basis vector `g_t` to
   `(cos t, sin t)` has norm at most `1` and is a Banach-space strict coisometry.
2. Restricting to `L_1^0(0, 1)` via `lpToLp0LSpace`, `coisomCLM` is `L_1^0(0, 1)`-strictly
   coisometric (`coisomCLM_isLp0StrictlyCoisometric`).
3. Every norm-one vector `y ∈ G` mapping to `(cos t, sin t)` has support contained in the two-point
   set `{t, antipodeAngle t}` (`coisomCLM_support_subset_pair`).
4. The unit-norm tensor `circleTensor = cos(2π·) ⊗ e_0 + sin(2π·) ⊗ e_1 ∈ L_1(0, 1) ⊗ E` admits no
   lifting of norm at most `1` in `L_1(0, 1) ⊗ G`, because any algebraic tensor in `L_1(0, 1) ⊗ G`
   uses only finitely many vectors in `G` (each of countable support in `I`), whereas `(0, 1)` has
   positive Lebesgue measure (`coisomCLM_not_isLpStrictlyCoisometric`).

## Main declarations

- `Papers.arxiv_2109_01786.unitIntervalMeasure`: Lebesgue measure restricted to `(0, 1)`.
- `Papers.arxiv_2109_01786.circleVec`: unit circle vector `(cos θ, sin θ)` in
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2109_01786.coisomCLM`: the Banach-space strict coisometry
  `τ : ℓ_1([0, 2π)) →L[ℝ] EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2109_01786.coisomCLM_exists_norm_eq`: Banach-space strict coisometry property of
  `coisomCLM`.
- `Papers.arxiv_2109_01786.coisomCLM_isLp0StrictlyCoisometric`: `coisomCLM` is
  `L_1^0(0, 1)`-strictly coisometric.
- `Papers.arxiv_2109_01786.antipodeAngle`,
  `Papers.arxiv_2109_01786.coisomCLM_support_subset_pair`:
  sharp two-point support bound `{t, antipodeAngle t}` for norm-one fibers of `coisomCLM`.
- `Papers.arxiv_2109_01786.circleTensor`,
  `Papers.arxiv_2109_01786.coisomCLM_not_isLpStrictlyCoisometric`: failure of
  `L_1(0, 1)`-strict coisometricity of `coisomCLM`.
- `Papers.arxiv_2109_01786.exists_lp0StrictlyCoisometric_not_lpStrictlyCoisometric`: existence of
  an `L_1^0(0, 1)`-strict coisometry that is not an `L_1(0, 1)`-strict coisometry.

## Source correspondence

- `\label{r:coisometries}` (L1286–1293): `unitIntervalMeasure`, `circleVec`, `coisomCLM`,
  `coisomCLM_norm_le_one`, `coisomCLM_isLContractive`, `coisomCLM_exists_norm_eq`.
- `\label{r:coisometries}` (L1294): `exists_lp0_lift_eq_tensorNorm`,
  `coisomCLM_isLp0StrictlyCoisometric`.
- `\label{r:coisometries}` (L1296–1300): `antipodeAngle`, `coisomCLM_support_subset_pair`,
  `coisomCLM_exists_norm_one_antipodal_ne_single`.
- `\label{r:coisometries}` (L1302–1305): `cosUnitLp`, `sinUnitLp`, `circleTensor`,
  `circleTensor_tensorNorm`, `coisomCLM_not_isLpStrictlyCoisometric`,
  `exists_lp0StrictlyCoisometric_not_lpStrictlyCoisometric`.

## Formalization Notes

- `\label{r:coisometries}` (`arXiv:2109.01786v1`, L1296–1300): the intermediate step states that if
  `‖y‖ = 1` and `τ y = cos t e_1 + sin t e_2` for `t ∈ [0, 2π)`, then `y = g_t`. In fact, for the
  antipodal angle `t' = t ± π ∈ [0, 2π)`, the vector `y = -g_{t'}` also satisfies `‖y‖ = 1` and
  `τ y = -(cos t' e_1 + sin t' e_2) = cos t e_1 + sin t e_2` (established in
  `coisomCLM_exists_norm_one_antipodal_ne_single` at `t = 0`, `t' = π`). Replacing `{t}` by the
  two-point set `{t, antipodeAngle t}` (`coisomCLM_support_subset_pair`) preserves countability of
  the preimage in `(0, 1)` and yields the main claim (`coisomCLM_not_isLpStrictlyCoisometric`)
  without any extra hypothesis.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2109_01786

section CircleAndOperator

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
abbrev unitIntervalMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)

/-- The half-open angle interval `[0, 2π)`. -/
abbrev AngleIco : Set ℝ :=
  Set.Ico (0 : ℝ) (2 * Real.pi)

/-- The unit vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def circleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (Real.cos θ) + EuclideanSpace.single 1 (Real.sin θ)

/-- Definitional equality for `circleVec`. -/
theorem circleVec_def (θ : ℝ) :
    circleVec θ =
      EuclideanSpace.single 0 (Real.cos θ) + EuclideanSpace.single 1 (Real.sin θ) := by
  unfold circleVec; rfl

/-- Zeroth coordinate of `circleVec θ`. -/
@[simp, grind =]
theorem circleVec_zero (θ : ℝ) : circleVec θ 0 = Real.cos θ := by
  rw [circleVec_def]
  simp

/-- First coordinate of `circleVec θ`. -/
@[simp, grind =]
theorem circleVec_one (θ : ℝ) : circleVec θ 1 = Real.sin θ := by
  rw [circleVec_def]
  simp

/-- Real inner product of `circleVec θ` with an arbitrary vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_circleVec_left (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪circleVec θ, v⟫ = Real.cos θ * v 0 + Real.sin θ * v 1 := by
  rw [circleVec_def, inner_add_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp

/-- Real inner product of two circle vectors: `⟪circleVec α, circleVec β⟫ = cos (α - β)`. -/
@[simp]
theorem inner_circleVec_circleVec (α β : ℝ) :
    ⟪circleVec α, circleVec β⟫ = Real.cos (α - β) := by
  rw [inner_circleVec_left, circleVec_zero, circleVec_one, Real.cos_sub]

/-- Every `circleVec θ` has Euclidean norm `1`. -/
@[simp]
theorem norm_circleVec (θ : ℝ) : ‖circleVec θ‖ = 1 := by
  have hsq : ‖circleVec θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_circleVec_circleVec, sub_self, Real.cos_zero]
  nlinarith [norm_nonneg (circleVec θ)]

private theorem summable_norm_lp_one (y : lp (fun _ : AngleIco ↦ ℝ) 1) :
    Summable fun t : AngleIco ↦ ‖y t‖ := by
  simpa using (lp.memℓp y).summable zero_lt_one

private theorem norm_lp_one_eq_tsum (y : lp (fun _ : AngleIco ↦ ℝ) 1) :
    ‖y‖ = ∑' t : AngleIco, ‖y t‖ := by
  have h := lp.norm_eq_tsum_rpow (p := 1) (by simp) y
  simpa using h

private theorem summable_coisomTerm (y : lp (fun _ : AngleIco ↦ ℝ) 1) :
    Summable fun t : AngleIco ↦ y t • circleVec t.1 := by
  refine Summable.of_norm ?_
  have heq : (fun t : AngleIco ↦ ‖y t • circleVec t.1‖) = fun t : AngleIco ↦ ‖y t‖ := by
    ext t
    rw [norm_smul, norm_circleVec, mul_one]
  rw [heq]
  exact summable_norm_lp_one y

private def coisomLinearMap :
    lp (fun _ : AngleIco ↦ ℝ) 1 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := ∑' t : AngleIco, y t • circleVec t.1
  map_add' y₁ y₂ := by
    have heq : (fun t : AngleIco ↦ (y₁ + y₂) t • circleVec t.1) =
        fun t : AngleIco ↦ y₁ t • circleVec t.1 + y₂ t • circleVec t.1 := by
      ext t; simp [add_smul]
    rw [heq, (summable_coisomTerm y₁).tsum_add (summable_coisomTerm y₂)]
  map_smul' c y := by
    dsimp only [RingHom.id_apply]
    have heq : (fun t : AngleIco ↦ (c • y) t • circleVec t.1) =
        fun t : AngleIco ↦ c • (y t • circleVec t.1) := by
      ext t; simp [mul_smul]
    rw [heq, (summable_coisomTerm y).tsum_const_smul c]

/-- The continuous linear coisometry `τ : ℓ_1([0, 2π)) →L[ℝ] EuclideanSpace ℝ (Fin 2)` sending
`y` to `∑' t : [0, 2π), y t • circleVec t`. -/
def coisomCLM :
    lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  coisomLinearMap.mkContinuous 1 fun y ↦ by
    rw [one_mul, norm_lp_one_eq_tsum]
    calc ‖∑' t : AngleIco, y t • circleVec t.1‖
        ≤ ∑' t : AngleIco, ‖y t • circleVec t.1‖ :=
          norm_tsum_le_tsum_norm (summable_coisomTerm y).norm
      _ = ∑' t : AngleIco, ‖y t‖ := by
          refine tsum_congr fun t ↦ ?_
          rw [norm_smul, norm_circleVec, mul_one]

/-- Evaluation formula for `coisomCLM`. -/
@[simp, grind =]
theorem coisomCLM_apply (y : lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1) :
    coisomCLM y = ∑' t : Set.Ico (0 : ℝ) (2 * Real.pi), y t • circleVec t.1 := by
  unfold coisomCLM coisomLinearMap; rfl

/-- Definitional characterization of `coisomCLM` on vectors. -/
theorem coisomCLM_def :
    ⇑coisomCLM = fun y : lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1 ↦
      ∑' t : Set.Ico (0 : ℝ) (2 * Real.pi), y t • circleVec t.1 := by
  ext1 y; exact coisomCLM_apply y

/-- Action of `coisomCLM` on scaled canonical basis elements `lp.single 1 t c`. -/
theorem coisomCLM_single (t : Set.Ico (0 : ℝ) (2 * Real.pi)) (c : ℝ) :
    coisomCLM (lp.single 1 t c) = c • circleVec t.1 := by
  rw [coisomCLM_apply, tsum_eq_single t]
  · simp
  · intro s hst
    have h0 : (lp.single (E := fun _ : AngleIco ↦ ℝ) 1 t c) s = 0 :=
      lp.single_apply_ne (E := fun _ : AngleIco ↦ ℝ) 1 t c hst
    rw [h0, zero_smul]

/-- Action of `coisomCLM` on unit canonical basis elements `g_t = lp.single 1 t 1`. -/
theorem coisomCLM_single_one (t : Set.Ico (0 : ℝ) (2 * Real.pi)) :
    coisomCLM (lp.single 1 t 1) = circleVec t.1 := by
  rw [coisomCLM_single, one_smul]

/-- `coisomCLM` is a contraction (`‖coisomCLM‖ ≤ 1`). -/
theorem coisomCLM_norm_le_one : ‖coisomCLM‖ ≤ 1 := by
  unfold coisomCLM
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `coisomCLM` is `L`-contractive between Bochner `L_1` spaces for any measure `ν`. -/
theorem coisomCLM_isLContractive {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    IsLContractive
      (bochnerL1LSpace ℝ ν (lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1))
      (bochnerL1LSpace ℝ ν (EuclideanSpace ℝ (Fin 2)))
      coisomCLM.toLinearMap :=
  isLContractive_bochnerL1LSpace coisomCLM_norm_le_one

/-- Polar decomposition on `EuclideanSpace ℝ (Fin 2)`: every vector `x` has the form
`‖x‖ • circleVec θ` for some angle `θ ∈ [0, 2π)`. -/
theorem exists_angle_mem_Ico_smul_circleVec (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), x = ‖x‖ • circleVec θ := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, ?_⟩
    simp
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
      have hinner : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hinner
      simpa [pow_two, mul_comm] using hinner
    let c : ℝ := x 0 / ‖x‖
    let s : ℝ := x 1 / ‖x‖
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      field_simp [hr.ne']
      exact hsq
    have hc_le : |c| ≤ 1 :=
      (sq_le_one_iff_abs_le_one c).mp (by nlinarith [sq_nonneg s])
    have hc_bounds : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc_le
    let α : ℝ := Real.arccos c
    have hcosα : Real.cos α = c := Real.cos_arccos hc_bounds.1 hc_bounds.2
    have hsinα : Real.sin α = |s| := by
      rw [Real.sin_arccos]
      have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [h1, Real.sqrt_sq_eq_abs]
    by_cases hs : 0 ≤ s
    · refine ⟨α, ⟨Real.arccos_nonneg c, (Real.arccos_le_pi c).trans_lt ?_⟩, ?_⟩
      · linarith [Real.pi_pos]
      · ext i
        fin_cases i
        · simp [hcosα, c, mul_div_cancel₀ _ hr.ne']
        · simp [hsinα, abs_of_nonneg hs, s, mul_div_cancel₀ _ hr.ne']
    · push Not at hs
      have hα_pos : 0 < α := by
        refine lt_of_le_of_ne (Real.arccos_nonneg c) fun h0 ↦ ?_
        have hc1 : c = 1 := by
          rw [← hcosα, ← h0, Real.cos_zero]
        nlinarith
      refine ⟨2 * Real.pi - α, ⟨?_, ?_⟩, ?_⟩
      · linarith [Real.arccos_le_pi c, Real.pi_pos]
      · linarith
      · have hcos' : Real.cos (2 * Real.pi - α) = c := by
          have heq : 2 * Real.pi - α = -α + 2 * Real.pi := by ring
          rw [heq, Real.cos_add_two_pi, Real.cos_neg, hcosα]
        have hsin' : Real.sin (2 * Real.pi - α) = s := by
          have heq : 2 * Real.pi - α = -α + 2 * Real.pi := by ring
          rw [heq, Real.sin_add_two_pi, Real.sin_neg, hsinα, abs_of_neg hs, neg_neg]
        ext i
        fin_cases i
        · simp [hcos', c, mul_div_cancel₀ _ hr.ne']
        · simp [hsin', s, mul_div_cancel₀ _ hr.ne']

/-- `coisomCLM` is a Banach-space strict coisometry: every `x ∈ EuclideanSpace ℝ (Fin 2)` admits a
preimage `y ∈ ℓ_1([0, 2π))` with `coisomCLM y = x` and `‖y‖ = ‖x‖`. -/
theorem coisomCLM_exists_norm_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ y : lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1,
      coisomCLM y = x ∧ ‖y‖ = ‖x‖ := by
  obtain ⟨θ, hθ, hx⟩ := exists_angle_mem_Ico_smul_circleVec x
  refine ⟨lp.single 1 ⟨θ, hθ⟩ ‖x‖, ?_, ?_⟩
  · rw [coisomCLM_single]
    exact hx.symm
  · rw [lp.norm_single zero_lt_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]

/-- Exact operator norm of `coisomCLM`: `‖coisomCLM‖ = 1`. -/
@[simp]
theorem coisomCLM_norm : ‖coisomCLM‖ = 1 := by
  refine le_antisymm coisomCLM_norm_le_one ?_
  let t₀ : AngleIco := ⟨0, ⟨le_rfl, Real.two_pi_pos⟩⟩
  have h1 : ‖lp.single (E := fun _ : AngleIco ↦ ℝ) 1 t₀ 1‖ = 1 := by simp
  have h2 : ‖coisomCLM (lp.single 1 t₀ 1)‖ = 1 := by
    rw [coisomCLM_single_one, norm_circleVec]
  have hle := coisomCLM.le_opNorm (lp.single 1 t₀ 1)
  rwa [h1, h2, mul_one] at hle

end CircleAndOperator

section Lp0StrictCoisometry

private theorem exists_fin_sum_tmul_simple {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : LpSimple ℝ 1 μ ⊗[ℝ] E) :
    ∃ (n : ℕ) (η : Fin n → LpSimple ℝ 1 μ) (z : Fin n → E),
      u = ∑ k : Fin n, η k ⊗ₜ[ℝ] z k := by
  induction u using TensorProduct.inductionOn with
  | tmul η z => exact ⟨1, fun _ ↦ η, fun _ ↦ z, by simp⟩
  | add u₁ u₂ h₁ h₂ =>
      obtain ⟨n₁, η₁, z₁, rfl⟩ := h₁
      obtain ⟨n₂, η₂, z₂, rfl⟩ := h₂
      refine ⟨n₁ + n₂, Fin.append η₁ η₂, Fin.append z₁ z₂, ?_⟩
      simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Exact norm-preserving lifting of every tensor in `LpSimple ℝ 1 μ ⊗[ℝ] EuclideanSpace ℝ (Fin 2)`
along `coisomCLM` for any measure `μ`. -/
theorem exists_lp0_lift_eq_tensorNorm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u₀ : LpSimple ℝ 1 μ ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ v₀ : LpSimple ℝ 1 μ ⊗[ℝ] lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1,
      lTensorMap (LpSimple ℝ 1 μ) coisomCLM.toLinearMap v₀ = u₀ ∧
        (lpToLp0LSpace (bochnerL1LSpace ℝ μ
          (lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1))).tensorNorm v₀ =
        (lpToLp0LSpace (bochnerL1LSpace ℝ μ (EuclideanSpace ℝ (Fin 2)))).tensorNorm u₀ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨n, η, z, rfl⟩ := exists_fin_sum_tmul_simple u₀
  obtain ⟨ν, hν⟩ := lpSimple_isProperlyPresented (p := 1) η
  have hμi : ∀ i : Fin ν.card, μ (ν.sets i) ≠ ∞ := fun i ↦
    (ν.measure_ne_top_or_top i).resolve_right ENNReal.one_ne_top
  let indS : Fin ν.card → LpSimple ℝ 1 μ := fun i ↦
    ⟨indicatorConstLp 1 (ν.measurableSet i) (hμi i) (1 : ℝ),
      indicatorConstLp_mem_lpSimpleSubmodule (ν.measurableSet i) (hμi i) (1 : ℝ)⟩
  have hdecomp : ∀ k : Fin n, ∃ c : Fin ν.card → ℝ,
      η k = ∑ i : Fin ν.card, c i • indS i := by
    intro k
    have hmem : (η k : Lp ℝ 1 μ) ∈ partitionSubmodule ℝ 1 μ ν :=
      (mem_partitionSimpleSubmodule_iff ℝ 1 μ ν).mp (hν k)
    rw [partitionSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, Subtype.ext ?_⟩
    rw [← hc, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul]
    congr 1
    exact indicatorLp_eq_indicatorConstLp (𝕜 := ℝ) (μ := μ) (p := 1)
      (ν.measurableSet i) (hμi i) (1 : ℝ)
  choose c hc using hdecomp
  let x : Fin ν.card → EuclideanSpace ℝ (Fin 2) := fun i ↦ ∑ k : Fin n, c k i • z k
  have hu₀_eq : (∑ k : Fin n, η k ⊗ₜ[ℝ] z k) = ∑ i : Fin ν.card, indS i ⊗ₜ[ℝ] x i := by
    calc (∑ k : Fin n, η k ⊗ₜ[ℝ] z k)
        = ∑ k : Fin n, (∑ i : Fin ν.card, c k i • indS i) ⊗ₜ[ℝ] z k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
      _ = ∑ k : Fin n, ∑ i : Fin ν.card, indS i ⊗ₜ[ℝ] (c k i • z k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun i _ ↦ TensorProduct.smul_tmul _ _ _
      _ = ∑ i : Fin ν.card, ∑ k : Fin n, indS i ⊗ₜ[ℝ] (c k i • z k) := Finset.sum_comm
      _ = ∑ i : Fin ν.card, indS i ⊗ₜ[ℝ] x i :=
          Finset.sum_congr rfl fun i _ ↦ (TensorProduct.tmul_sum _ _ _).symm
  choose y hy_eq hy_norm using fun i : Fin ν.card ↦ coisomCLM_exists_norm_eq (x i)
  let v₀ : LpSimple ℝ 1 μ ⊗[ℝ] lp (fun _ : AngleIco ↦ ℝ) 1 :=
    ∑ i : Fin ν.card, indS i ⊗ₜ[ℝ] y i
  refine ⟨v₀, ?_, ?_⟩
  · rw [hu₀_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lTensorMap_tmul, ContinuousLinearMap.coe_coe, hy_eq i]
  · rw [hu₀_eq, lpToLp0LSpace_tensorNorm, lpToLp0LSpace_tensorNorm]
    have hv_sub :
        LinearMap.rTensor (lp (fun _ : AngleIco ↦ ℝ) 1) (LpSimpleSubmodule ℝ 1 μ).subtype v₀ =
          ∑ i : Fin ν.card,
            indicatorConstLp 1 (ν.measurableSet i) (hμi i) (1 : ℝ) ⊗ₜ[ℝ] y i := by
      dsimp [v₀]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ rfl
    have hu_sub :
        LinearMap.rTensor (EuclideanSpace ℝ (Fin 2)) (LpSimpleSubmodule ℝ 1 μ).subtype
          (∑ i : Fin ν.card, indS i ⊗ₜ[ℝ] x i) =
          ∑ i : Fin ν.card,
            indicatorConstLp 1 (ν.measurableSet i) (hμi i) (1 : ℝ) ⊗ₜ[ℝ] x i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hv_sub, hu_sub,
      bochnerL1LSpace_norm_sum_indicatorConst Finset.univ ν.sets ν.measurableSet hμi
        ν.pairwise_disjoint y,
      bochnerL1LSpace_norm_sum_indicatorConst Finset.univ ν.sets ν.measurableSet hμi
        ν.pairwise_disjoint x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy_norm i]

/-- `coisomCLM` is `L_1^0(0, 1)`-strictly coisometric between the restricted Bochner `L_1(0, 1)`
structures on `ℓ_1([0, 2π))` and `EuclideanSpace ℝ (Fin 2)`. -/
theorem coisomCLM_isLp0StrictlyCoisometric :
    IsLStrictlyCoisometric
      (lpToLp0LSpace (bochnerL1LSpace ℝ unitIntervalMeasure
        (lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1)))
      (lpToLp0LSpace (bochnerL1LSpace ℝ unitIntervalMeasure
        (EuclideanSpace ℝ (Fin 2))))
      coisomCLM.toLinearMap := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  rw [isLStrictlyCoisometric_iff]
  refine ⟨?_, fun u₀ hu₀ ↦ ?_⟩
  · rw [isLContractive_lpToLp0_iff]
    exact coisomCLM_isLContractive unitIntervalMeasure
  · obtain ⟨v₀, hv_map, hv_norm⟩ := exists_lp0_lift_eq_tensorNorm unitIntervalMeasure u₀
    exact ⟨v₀, hv_norm.le.trans hu₀, hv_map⟩

end Lp0StrictCoisometry

section UnitSphereSupport

/-- The antipodal angle `t ± π` inside `[0, 2π)`. -/
def antipodeAngle (t : ℝ) : ℝ :=
  if t < Real.pi then t + Real.pi else t - Real.pi

/-- Definitional equality for `antipodeAngle`. -/
theorem antipodeAngle_def (t : ℝ) :
    antipodeAngle t = if t < Real.pi then t + Real.pi else t - Real.pi := by
  unfold antipodeAngle; rfl

/-- `antipodeAngle` maps `[0, 2π)` into `[0, 2π)`. -/
theorem antipodeAngle_mem_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    antipodeAngle t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  rw [antipodeAngle_def]
  rcases ht with ⟨ht0, ht2⟩
  split_ifs with hlt <;> constructor <;> linarith [Real.pi_pos]

private theorem eq_or_eq_antipodeAngle_of_abs_cos_sub {t s : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hcos : |Real.cos (t - s)| = 1) :
    s = t ∨ s = antipodeAngle t := by
  have hcos_sq : Real.cos (t - s) ^ 2 = 1 := by
    rw [← sq_abs, hcos, one_pow]
  have hsin_sq : Real.sin (t - s) ^ 2 = 0 := by
    linarith [Real.sin_sq_add_cos_sq (t - s)]
  have hsin : Real.sin (t - s) = 0 := sq_eq_zero_iff.mp hsin_sq
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  rcases ht with ⟨ht0, ht2⟩
  rcases hs with ⟨hs0, hs2⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_gt : (-2 : ℤ) < k := by
    exact_mod_cast (by nlinarith : (-2 : ℝ) < (k : ℝ))
  have hk_lt : k < (2 : ℤ) := by
    exact_mod_cast (by nlinarith : (k : ℝ) < (2 : ℝ))
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · right
    have hts : t - s = -Real.pi := by simpa using hk.symm
    have hlt : t < Real.pi := by linarith
    rw [antipodeAngle_def, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    linarith
  · left
    have hts : t - s = 0 := by simpa using hk.symm
    linarith
  · right
    have hts : t - s = Real.pi := by simpa using hk.symm
    have hnlt : ¬ t < Real.pi := by linarith
    rw [antipodeAngle_def, ite_eq_right_iff.mpr fun h ↦ (hnlt h).elim]
    linarith

/-- Sharp unit-sphere fiber support lemma: if `‖y‖ = 1` and `coisomCLM y = circleVec t` for
`t ∈ [0, 2π)`, then every `s ∈ [0, 2π)` in the support of `y` satisfies
`s = t ∨ s = antipodeAngle t`, and at least one such `s` has `y s ≠ 0`. -/
theorem coisomCLM_support_subset_pair
    {y : lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1} {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (hnorm : ‖y‖ = 1)
    (hy : coisomCLM y = circleVec t) :
    (∀ s : Set.Ico (0 : ℝ) (2 * Real.pi), y s ≠ 0 → s.1 = t ∨ s.1 = antipodeAngle t) ∧
      ∃ s : Set.Ico (0 : ℝ) (2 * Real.pi),
        y s ≠ 0 ∧ (s.1 = t ∨ s.1 = antipodeAngle t) := by
  have hsum_abs : Summable fun s : AngleIco ↦ |y s| := by
    simpa [Real.norm_eq_abs] using summable_norm_lp_one y
  have htsum_abs : (∑' s : AngleIco, |y s|) = 1 := by
    have h := norm_lp_one_eq_tsum y
    simpa [Real.norm_eq_abs, hnorm] using h.symm
  let φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (circleVec t)
  have hhasSum : HasSum (fun s : AngleIco ↦ φ (y s • circleVec s.1)) (φ (coisomCLM y)) := by
    rw [coisomCLM_apply]
    exact (summable_coisomTerm y).hasSum.mapL φ
  have hterm : (fun s : AngleIco ↦ φ (y s • circleVec s.1)) =
      fun s : AngleIco ↦ y s * Real.cos (t - s.1) := by
    ext s
    change ⟪circleVec t, y s • circleVec s.1⟫ = y s * Real.cos (t - s.1)
    rw [real_inner_smul_right, inner_circleVec_circleVec]
  rw [hterm, hy] at hhasSum
  have hφt : φ (circleVec t) = 1 := by
    change ⟪circleVec t, circleVec t⟫ = 1
    rw [inner_circleVec_circleVec, sub_self, Real.cos_zero]
  rw [hφt] at hhasSum
  let d : AngleIco → ℝ := fun s ↦ |y s| - y s * Real.cos (t - s.1)
  have hd_nonneg : ∀ s : AngleIco, 0 ≤ d s := fun s ↦ by
    dsimp [d]
    have h1 : y s * Real.cos (t - s.1) ≤ |y s * Real.cos (t - s.1)| := le_abs_self _
    rw [abs_mul] at h1
    have h2 : |y s| * |Real.cos (t - s.1)| ≤ |y s| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    linarith
  have hd_sum : Summable d := hsum_abs.sub hhasSum.summable
  have hd_tsum : (∑' s : AngleIco, d s) = 0 := by
    rw [hsum_abs.tsum_sub hhasSum.summable, htsum_abs, hhasSum.tsum_eq, sub_self]
  have hsupp : ∀ s : AngleIco, y s ≠ 0 → s.1 = t ∨ s.1 = antipodeAngle t := by
    intro s hys
    have hds_le : d s ≤ ∑' s' : AngleIco, d s' :=
      hd_sum.le_tsum s fun s' _ ↦ hd_nonneg s'
    have hds_zero : d s = 0 := le_antisymm (hds_le.trans_eq hd_tsum) (hd_nonneg s)
    have heq : y s * Real.cos (t - s.1) = |y s| := by
      dsimp [d] at hds_zero; linarith
    have habs_eq : |y s| * |Real.cos (t - s.1)| = |y s| * 1 := by
      rw [← abs_mul, heq, abs_abs, mul_one]
    have hcos1 : |Real.cos (t - s.1)| = 1 :=
      mul_left_cancel₀ (abs_ne_zero.mpr hys) habs_eq
    exact eq_or_eq_antipodeAngle_of_abs_cos_sub ht s.2 hcos1
  refine ⟨hsupp, ?_⟩
  have hy_ne : y ≠ 0 := by
    intro h0; subst h0; simp at hnorm
  have hex : ∃ s : AngleIco, y s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy_ne (lp.ext (funext hall))
  obtain ⟨s, hys⟩ := hex
  exact ⟨s, hys, hsupp s hys⟩

/-- Explicit antipodal counterexample at `t = 0`: the vector `y = -g_π ∈ ℓ_1([0, 2π))` satisfies
`‖y‖ = 1` and `coisomCLM y = circleVec 0`, yet `y ≠ g_0`. -/
theorem coisomCLM_exists_norm_one_antipodal_ne_single :
    let t₀ : Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨0, ⟨le_rfl, Real.two_pi_pos⟩⟩
    ∃ y : lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1,
      ‖y‖ = 1 ∧ coisomCLM y = circleVec t₀.1 ∧ y ≠ lp.single 1 t₀ 1 := by
  intro t₀
  let t_pi : AngleIco := ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩⟩
  let y : lp (fun _ : AngleIco ↦ ℝ) 1 := lp.single 1 t_pi (-1)
  refine ⟨y, ?_, ?_, ?_⟩
  · simp [y]
  · rw [coisomCLM_single]
    ext i
    fin_cases i <;> simp [t_pi, t₀]
  · intro heq
    have h0 : y t₀ = (lp.single (E := fun _ : AngleIco ↦ ℝ) 1 t₀ 1) t₀ :=
      congrArg (fun z : lp (fun _ : AngleIco ↦ ℝ) 1 ↦ z t₀) heq
    have hne : t₀ ≠ t_pi := by
      intro h; exact Real.pi_ne_zero (congrArg Subtype.val h).symm
    rw [lp.single_apply_ne 1 t_pi (-1) hne, lp.single_apply_self] at h0
    exact zero_ne_one h0

end UnitSphereSupport

section NotLpStrictlyCoisometric

private theorem unitIntervalMeasure_univ : unitIntervalMeasure Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

private theorem isFiniteMeasure_unitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- `s ↦ cos (2π s)` belongs to `ℒ^1` on `(0, 1)`. -/
theorem memLp_cos_two_pi :
    MemLp (fun s : ℝ ↦ Real.cos (2 * Real.pi * s)) 1 unitIntervalMeasure := by
  let _ : IsFiniteMeasure unitIntervalMeasure := isFiniteMeasure_unitIntervalMeasure
  refine MemLp.of_bound ?_ 1 (Filter.Eventually.of_forall fun s ↦ ?_)
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _

/-- `s ↦ sin (2π s)` belongs to `ℒ^1` on `(0, 1)`. -/
theorem memLp_sin_two_pi :
    MemLp (fun s : ℝ ↦ Real.sin (2 * Real.pi * s)) 1 unitIntervalMeasure := by
  let _ : IsFiniteMeasure unitIntervalMeasure := isFiniteMeasure_unitIntervalMeasure
  refine MemLp.of_bound ?_ 1 (Filter.Eventually.of_forall fun s ↦ ?_)
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _

/-- The function `s ↦ cos (2π s)` in `Lp ℝ 1 unitIntervalMeasure`. -/
def cosUnitLp : Lp ℝ 1 unitIntervalMeasure :=
  memLp_cos_two_pi.toLp fun s ↦ Real.cos (2 * Real.pi * s)

/-- Definitional equality for `cosUnitLp`. -/
theorem cosUnitLp_def :
    cosUnitLp = memLp_cos_two_pi.toLp fun s ↦ Real.cos (2 * Real.pi * s) := by
  unfold cosUnitLp; rfl

/-- The function `s ↦ sin (2π s)` in `Lp ℝ 1 unitIntervalMeasure`. -/
def sinUnitLp : Lp ℝ 1 unitIntervalMeasure :=
  memLp_sin_two_pi.toLp fun s ↦ Real.sin (2 * Real.pi * s)

/-- Definitional equality for `sinUnitLp`. -/
theorem sinUnitLp_def :
    sinUnitLp = memLp_sin_two_pi.toLp fun s ↦ Real.sin (2 * Real.pi * s) := by
  unfold sinUnitLp; rfl

/-- The rotating unit-circle tensor `cos(2π·) ⊗ e_0 + sin(2π·) ⊗ e_1` in
`Lp ℝ 1 unitIntervalMeasure ⊗[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
def circleTensor : Lp ℝ 1 unitIntervalMeasure ⊗[ℝ] EuclideanSpace ℝ (Fin 2) :=
  cosUnitLp ⊗ₜ[ℝ] EuclideanSpace.single 0 (1 : ℝ) +
    sinUnitLp ⊗ₜ[ℝ] EuclideanSpace.single 1 (1 : ℝ)

/-- Definitional equality for `circleTensor`. -/
theorem circleTensor_def :
    circleTensor =
      cosUnitLp ⊗ₜ[ℝ] EuclideanSpace.single 0 (1 : ℝ) +
        sinUnitLp ⊗ₜ[ℝ] EuclideanSpace.single 1 (1 : ℝ) := by
  unfold circleTensor; rfl

private theorem coeFn_bochnerMap_circleTensor :
    ⇑(bochnerMap ℝ unitIntervalMeasure (EuclideanSpace ℝ (Fin 2)) circleTensor) =ᵐ[
      unitIntervalMeasure] fun s ↦ circleVec (2 * Real.pi * s) := by
  have hcos_ae : ⇑cosUnitLp =ᵐ[unitIntervalMeasure] fun s ↦ Real.cos (2 * Real.pi * s) := by
    rw [cosUnitLp_def]
    exact memLp_cos_two_pi.coeFn_toLp
  have hsin_ae : ⇑sinUnitLp =ᵐ[unitIntervalMeasure] fun s ↦ Real.sin (2 * Real.pi * s) := by
    rw [sinUnitLp_def]
    exact memLp_sin_two_pi.coeFn_toLp
  rw [circleTensor_def, map_add]
  filter_upwards [
    Lp.coeFn_add
      (bochnerMap ℝ unitIntervalMeasure (EuclideanSpace ℝ (Fin 2))
        (cosUnitLp ⊗ₜ[ℝ] EuclideanSpace.single 0 (1 : ℝ)))
      (bochnerMap ℝ unitIntervalMeasure (EuclideanSpace ℝ (Fin 2))
        (sinUnitLp ⊗ₜ[ℝ] EuclideanSpace.single 1 (1 : ℝ))),
    coeFn_bochnerMap_tmul cosUnitLp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)),
    coeFn_bochnerMap_tmul sinUnitLp (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
    hcos_ae, hsin_ae] with s hadd hcos_tmul hsin_tmul hcos hsin
  rw [hadd, Pi.add_apply, hcos_tmul, hsin_tmul, hcos, hsin]
  ext i
  fin_cases i <;> simp

/-- `circleTensor` has unit norm in
`bochnerL1LSpace ℝ unitIntervalMeasure (EuclideanSpace ℝ (Fin 2))`. -/
theorem circleTensor_tensorNorm :
    (bochnerL1LSpace ℝ unitIntervalMeasure (EuclideanSpace ℝ (Fin 2))).tensorNorm circleTensor =
      1 := by
  rw [bochnerL1LSpace_tensorNorm, Lp.norm_def,
    eLpNorm_congr_ae coeFn_bochnerMap_circleTensor]
  have hsm : AEStronglyMeasurable (fun s : ℝ ↦ circleVec (2 * Real.pi * s))
      unitIntervalMeasure := by
    have heq_vec : (fun s : ℝ ↦ circleVec (2 * Real.pi * s)) =
        fun s : ℝ ↦ Real.cos (2 * Real.pi * s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.sin (2 * Real.pi * s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext s i
      fin_cases i <;> simp
    rw [heq_vec]
    have hcont : Continuous fun s : ℝ ↦
        Real.cos (2 * Real.pi * s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.sin (2 * Real.pi * s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const).add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const)
    exact hcont.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hsm]
  have henorm : (fun s : ℝ ↦ ‖circleVec (2 * Real.pi * s)‖ₑ) = fun _ ↦ (1 : ℝ≥0∞) := by
    ext s
    rw [← ofReal_norm, norm_circleVec, ENNReal.ofReal_one]
  rw [henorm, lintegral_const, unitIntervalMeasure_univ, mul_one, ENNReal.toReal_one]

private theorem exists_fin_sum_tmul_l1 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Lp ℝ 1 unitIntervalMeasure ⊗[ℝ] E) :
    ∃ (N : ℕ) (ζ : Fin N → Lp ℝ 1 unitIntervalMeasure) (y : Fin N → E),
      v = ∑ k : Fin N, ζ k ⊗ₜ[ℝ] y k := by
  induction v using TensorProduct.inductionOn with
  | tmul ζ y => exact ⟨1, fun _ ↦ ζ, fun _ ↦ y, by simp⟩
  | add v₁ v₂ h₁ h₂ =>
      obtain ⟨N₁, ζ₁, y₁, rfl⟩ := h₁
      obtain ⟨N₂, ζ₂, y₂, rfl⟩ := h₂
      refine ⟨N₁ + N₂, Fin.append ζ₁ ζ₂, Fin.append y₁ y₂, ?_⟩
      simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem countable_support_lp_one (y : lp (fun _ : AngleIco ↦ ℝ) 1) :
    {t : AngleIco | y t ≠ 0}.Countable := by
  let f : AngleIco → ℝ≥0 := fun t ↦ ‖y t‖₊
  have hf : Summable f := by
    rw [← NNReal.summable_coe]
    exact summable_norm_lp_one y
  have hsupp : {t : AngleIco | y t ≠ 0} = Function.support f := by
    ext t
    simp [f, Function.mem_support]
  rw [hsupp]
  exact Summable.countable_support_nnreal f hf

/-- `circleTensor` admits no lifting in `Lp ℝ 1 unitIntervalMeasure ⊗[ℝ] ℓ_1([0, 2π))` of norm at
most `1`. -/
theorem not_exists_norm_le_one_lift_circleTensor :
    ¬ ∃ v : Lp ℝ 1 unitIntervalMeasure ⊗[ℝ] lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1,
      (bochnerL1LSpace ℝ unitIntervalMeasure
        (lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1)).tensorNorm v ≤ 1 ∧
      lTensorMap (Lp ℝ 1 unitIntervalMeasure) coisomCLM.toLinearMap v = circleTensor := by
  let _ : IsFiniteMeasure unitIntervalMeasure := isFiniteMeasure_unitIntervalMeasure
  rintro ⟨v, hv_norm, hv_map⟩
  obtain ⟨N, ζ, y, rfl⟩ := exists_fin_sum_tmul_l1 v
  let V : ℝ → lp (fun _ : AngleIco ↦ ℝ) 1 := fun s ↦ ∑ k : Fin N, ζ k s • y k
  have hmap_sum :
      lTensorMap (Lp ℝ 1 unitIntervalMeasure) coisomCLM.toLinearMap
        (∑ k : Fin N, ζ k ⊗ₜ[ℝ] y k) =
        ∑ k : Fin N, ζ k ⊗ₜ[ℝ] coisomCLM (y k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hae_coisom : ∀ᵐ s ∂unitIntervalMeasure, coisomCLM (V s) = circleVec (2 * Real.pi * s) := by
    have h1 := coeFn_bochnerMap_sum (μ := unitIntervalMeasure) Finset.univ ζ
      (fun k ↦ coisomCLM (y k))
    rw [← hmap_sum, hv_map] at h1
    filter_upwards [h1.symm.trans coeFn_bochnerMap_circleTensor] with s hs
    have hlin : coisomCLM (V s) = ∑ k : Fin N, ζ k s • coisomCLM (y k) := by
      dsimp [V]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul coisomCLM (ζ k s) (y k)
    exact hlin.trans hs
  have hae_ge : ∀ᵐ s ∂unitIntervalMeasure, (1 : ℝ) ≤ ‖V s‖ := by
    filter_upwards [hae_coisom] with s hs
    have h1 : (1 : ℝ) = ‖coisomCLM (V s)‖ := by rw [hs, norm_circleVec]
    calc (1 : ℝ) = ‖coisomCLM (V s)‖ := h1
      _ ≤ ‖coisomCLM‖ * ‖V s‖ := coisomCLM.le_opNorm (V s)
      _ ≤ 1 * ‖V s‖ := mul_le_mul_of_nonneg_right coisomCLM_norm_le_one (norm_nonneg _)
      _ = ‖V s‖ := one_mul _
  have hint_V : Integrable (fun s ↦ ‖V s‖) unitIntervalMeasure := by
    have hboch := Lp.memLp (bochnerMap ℝ unitIntervalMeasure (lp (fun _ : AngleIco ↦ ℝ) 1)
      (∑ k : Fin N, ζ k ⊗ₜ[ℝ] y k))
    exact ((memLp_one_iff_integrable.mp hboch).congr
      (coeFn_bochnerMap_sum Finset.univ ζ y)).norm
  have hint_one : Integrable (fun _ : ℝ ↦ (1 : ℝ)) unitIntervalMeasure := integrable_const 1
  have hint_eq : (∫ _ : ℝ, (1 : ℝ) ∂unitIntervalMeasure) = ∫ s, ‖V s‖ ∂unitIntervalMeasure := by
    have hint1 : (∫ _ : ℝ, (1 : ℝ) ∂unitIntervalMeasure) = 1 := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, unitIntervalMeasure_univ,
        ENNReal.toReal_one]
    have hle1 : (∫ s, ‖V s‖ ∂unitIntervalMeasure) ≤ 1 := by
      rwa [← bochnerL1LSpace_tensorNorm_eq_integral]
    have hge1 : (∫ _ : ℝ, (1 : ℝ) ∂unitIntervalMeasure) ≤ ∫ s, ‖V s‖ ∂unitIntervalMeasure :=
      integral_mono_ae hint_one hint_V hae_ge
    linarith
  have hae_norm : ∀ᵐ s ∂unitIntervalMeasure, ‖V s‖ = 1 := by
    have heq := (integral_eq_iff_of_ae_le hint_one hint_V hae_ge).mp hint_eq
    filter_upwards [heq] with s hs
    exact hs.symm
  let S_val : Set ℝ := ⋃ k : Fin N, Subtype.val '' {t : AngleIco | y k t ≠ 0}
  have hS_cnt : S_val.Countable :=
    Set.countable_iUnion fun k ↦ (countable_support_lp_one (y k)).image Subtype.val
  let Bad : Set ℝ :=
    ((fun θ : ℝ ↦ θ / (2 * Real.pi)) '' S_val) ∪
      ((fun θ : ℝ ↦ (θ - Real.pi) / (2 * Real.pi)) '' S_val) ∪
      ((fun θ : ℝ ↦ (θ + Real.pi) / (2 * Real.pi)) '' S_val)
  have hBad_cnt : Bad.Countable :=
    ((hS_cnt.image _).union (hS_cnt.image _)).union (hS_cnt.image _)
  have hBad_zero : (volume : Measure ℝ) Bad = 0 := hBad_cnt.measure_zero volume
  have hae_vol : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.Ioo (0 : ℝ) 1 → s ∈ Bad := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_coisom, hae_norm, ae_restrict_mem measurableSet_Ioo] with
      s hcois hnorm hs_mem
    rcases hs_mem with ⟨hs0, hs1⟩
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have ht_mem : 2 * Real.pi * s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by positivity, by nlinarith⟩
    obtain ⟨_, u_s, hu_ne, hu_ang⟩ := coisomCLM_support_subset_pair ht_mem hnorm hcois
    have hex_k : ∃ k : Fin N, y k u_s ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu_ne
      have hV_app : ∀ K : Finset (Fin N),
          (∑ k ∈ K, ζ k s • y k) u_s = ∑ k ∈ K, ζ k s * y k u_s := by
        intro K
        induction K using Finset.induction with
        | empty => rfl
        | insert k K hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk]
            change ζ k s * y k u_s + (∑ j ∈ K, ζ j s • y j) u_s = _
            rw [ih]
      dsimp [V]
      rw [hV_app Finset.univ]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hall k, mul_zero]
    obtain ⟨k, hyk⟩ := hex_k
    have hu_S : u_s.1 ∈ S_val := Set.mem_iUnion.mpr ⟨k, u_s, hyk, rfl⟩
    rcases hu_ang with hu_eq | hu_ant
    · left; left
      refine ⟨u_s.1, hu_S, ?_⟩
      rw [hu_eq]
      field_simp [h2pi_pos.ne']
    · rw [antipodeAngle_def] at hu_ant
      split_ifs at hu_ant with hlt
      · left; right
        refine ⟨u_s.1, hu_S, ?_⟩
        rw [hu_ant]
        field_simp [h2pi_pos.ne']
        ring
      · right
        refine ⟨u_s.1, hu_S, ?_⟩
        rw [hu_ant]
        field_simp [h2pi_pos.ne']
        ring
  have hdiff_zero : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1 \ Bad) = 0 := by
    have h0 := ae_iff.mp hae_vol
    have heq : {s : ℝ | ¬ (s ∈ Set.Ioo (0 : ℝ) 1 → s ∈ Bad)} = Set.Ioo (0 : ℝ) 1 \ Bad := by
      ext s
      exact not_imp
    rwa [← heq]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (Set.Ioo (0 : ℝ) 1 \ Bad) ∪ Bad := fun s hs ↦ by
    by_cases hB : s ∈ Bad
    · exact Or.inr hB
    · exact Or.inl ⟨hs, hB⟩
  have hvol_le : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) ≤ 0 := by
    calc (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1)
        ≤ (volume : Measure ℝ) ((Set.Ioo (0 : ℝ) 1 \ Bad) ∪ Bad) := measure_mono hsub
      _ ≤ (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1 \ Bad) + (volume : Measure ℝ) Bad :=
          measure_union_le _ _
      _ = 0 := by rw [hdiff_zero, hBad_zero, add_zero]
  have hvol_one : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ioo]
    simp
  rw [hvol_one] at hvol_le
  exact zero_lt_one.not_ge hvol_le

/-- `coisomCLM` is NOT `L_1(0, 1)`-strictly coisometric between the Bochner `L_1(0, 1)` structures
on `ℓ_1([0, 2π))` and `EuclideanSpace ℝ (Fin 2)`. -/
theorem coisomCLM_not_isLpStrictlyCoisometric :
    ¬ IsLStrictlyCoisometric
      (bochnerL1LSpace ℝ unitIntervalMeasure
        (lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1))
      (bochnerL1LSpace ℝ unitIntervalMeasure
        (EuclideanSpace ℝ (Fin 2)))
      coisomCLM.toLinearMap := by
  intro h
  rw [isLStrictlyCoisometric_iff] at h
  have hmem : (bochnerL1LSpace ℝ unitIntervalMeasure
      (EuclideanSpace ℝ (Fin 2))).tensorNorm circleTensor ≤ 1 := by
    rw [circleTensor_tensorNorm]
  exact not_exists_norm_le_one_lift_circleTensor (h.2 circleTensor hmem)

/-- **Main counterexample**: for `μ` the Lebesgue measure on `(0, 1)`, there exist Banach spaces
`G` and `E` equipped with `L_1(0, 1)`-space structures and a Banach-space strict coisometry
`τ : G →L[ℝ] E` that is `L_1^0(0, 1)`-strictly coisometric under `lpToLp0LSpace` yet fails to be
`L_1(0, 1)`-strictly coisometric. -/
theorem exists_lp0StrictlyCoisometric_not_lpStrictlyCoisometric :
    ∃ (G E : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
      (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (S_G : LSpace ℝ (Lp ℝ 1 unitIntervalMeasure) G)
      (S_E : LSpace ℝ (Lp ℝ 1 unitIntervalMeasure) E)
      (τ : G →L[ℝ] E),
      (∀ x : E, ∃ y : G, τ y = x ∧ ‖y‖ = ‖x‖) ∧
      IsLStrictlyCoisometric (lpToLp0LSpace S_G) (lpToLp0LSpace S_E) τ.toLinearMap ∧
      ¬ IsLStrictlyCoisometric S_G S_E τ.toLinearMap :=
  ⟨lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1,
    EuclideanSpace ℝ (Fin 2),
    inferInstance, inferInstance, inferInstance, inferInstance,
    bochnerL1LSpace ℝ unitIntervalMeasure (lp (fun _ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦ ℝ) 1),
    bochnerL1LSpace ℝ unitIntervalMeasure (EuclideanSpace ℝ (Fin 2)),
    coisomCLM,
    coisomCLM_exists_norm_eq,
    coisomCLM_isLp0StrictlyCoisometric,
    coisomCLM_not_isLpStrictlyCoisometric⟩

end NotLpStrictlyCoisometric

end Papers.arxiv_2109_01786

end
