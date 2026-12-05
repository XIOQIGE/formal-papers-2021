module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay S. Rane, "A note on the 2-dual space
   of $L^p[0,1]$", arXiv:2106.04394, https://arxiv.org/abs/2106.04394. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04394.KernelSpaces

import TauCeti.MeasureTheory.Integral.Prod

/-!
# Theorem 2.1: Isometric Linear Embedding of `Y^q` and `Y^∞` into the `(2, 1)`-Dual

This module formalizes the forward isometric embedding direction of Theorem 2.1 of Akshay S. Rane,
*A note on the 2-dual space of `L^p[0, 1]`*, `arXiv:2106.04394v1`: for `1 ≤ p < ∞` and Hölder
conjugate `q` (`1 / p + 1 / q = 1`, covering both `1 < p < ∞` and `p = 1, q = ∞`), every kernel
`θ ∈ Y_{[0,1] \times [0,1]}^q` induces a bounded bilinear `2`-functional
`f_θ(x, y) = ∫_0^1 y(v) (∫_0^1 x(u) θ(u, v) du) dv` on `(L^p[0, 1], ‖·‖_p)` whose
`(2, 1)`-operator norm equals `‖θ‖_{Y^q}`, yielding a canonical linear isometry embedding
`LpKernelSpace p q →ₗᵢ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ p volume) ℝ`.

Surjectivity and the full isometric equivalence `Y^\infty ≃ₗᵢ[ℝ] (2, 1)-dual` at `p = 1, q = ∞`
(`main.tex`, line 266) are proved in `Papers.arxiv_2106_04394.L1KernelDual`. The disproof of
surjectivity for `2 ≤ p < ∞` (in particular `p = 2, q = 2`) is formalized in
`Papers.arxiv_2106_04394.Theorem21Counterexample`.

## Main declarations

* `Papers.arxiv_2106_04394.bilinToContinuousMultilinearMap`,
  `Papers.arxiv_2106_04394.bilinToContinuousMultilinearMap_apply`,
  `Papers.arxiv_2106_04394.norm_bilinToContinuousMultilinearMap`:
  isometric conversion from curried continuous bilinear forms `E →L[ℝ] E →L[ℝ] ℝ` to
  `ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ`.
* `Papers.arxiv_2106_04394.lpKernelToCLM`, `Papers.arxiv_2106_04394.lpKernelToCLM_apply`,
  `Papers.arxiv_2106_04394.lpKernelToBilin`, `Papers.arxiv_2106_04394.lpKernelToBilin_apply`,
  `Papers.arxiv_2106_04394.lpKernelToBilin_eq_iterated_integral`,
  `Papers.arxiv_2106_04394.lpKernelToBilin_eq_iterated_integral_swap`,
  `Papers.arxiv_2106_04394.norm_lpKernelToBilin`,
  `Papers.arxiv_2106_04394.lpKernelSpaceToBilinLI`,
  `Papers.arxiv_2106_04394.lpKernelSpaceToBilinLI_mk`,
  `Papers.arxiv_2106_04394.lpKernelSpaceInftyToBilinLI`:
  Theorem 2.1 (and its `p = 1, q = ∞` case): isometric linear embedding of `Y^q` (`Y^\infty`)
  into the `(2, 1)`-dual space of `L^p[0, 1]`.

## Source correspondence

* Section 2, Theorem 2.1 (`main.tex`, lines 218--266): isometric linear embedding of
  `Y_{[0,1] \times [0,1]}^q` (`1 < p < ∞`) and isometric identification of
  `Y_{[0,1] \times [0,1]}^\infty` with the `(2, 1)`-dual space of `L^1[0, 1]` (reading the
  `‖y‖_q` typo in line 233 as `‖y‖_p`, matching line 228).

## Formalization notes

* Theorem 2.1 (`main.tex`, lines 218--264) claims that the kernel representation map from
  `Y_{[0,1] \times [0,1]}^q` to the `(2, 1)`-dual space of `(L^p[0, 1], ‖·‖_p)` is bijective for
  `1 < p < ∞`. Surjectivity fails for every `2 ≤ p < ∞` (in particular `p = 2, q = 2`); see
  `Papers.arxiv_2106_04394.Theorem21Counterexample` and
  `Papers/arxiv_2106_04394/README.md` (`## Formalization Notes`).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_04394

/-- Conversion from a curried continuous bilinear form `E →L[ℝ] E →L[ℝ] ℝ` to a continuous
`2`-multilinear functional `ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ`. -/
def bilinToContinuousMultilinearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ :=
  MultilinearMap.mkContinuous
    { toFun := fun x ↦ B (x 0) (x 1)
      map_update_add' := fun x i u v ↦ by
        fin_cases i <;> simp [Function.update_self, map_add]
      map_update_smul' := fun x i c u ↦ by
        fin_cases i <;> simp [Function.update_self, map_smul] }
    ‖B‖
    (fun x ↦ by
      rw [Real.norm_eq_abs, Fin.prod_univ_two, ← mul_assoc]
      exact B.le_opNorm₂ (x 0) (x 1))

@[simp, grind =]
theorem bilinToContinuousMultilinearMap_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) (x : Fin 2 → E) :
    bilinToContinuousMultilinearMap B x = B (x 0) (x 1) := by
  simp [bilinToContinuousMultilinearMap]

/-- Isometric equality `‖bilinToContinuousMultilinearMap B‖ = ‖B‖`. -/
theorem norm_bilinToContinuousMultilinearMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖bilinToContinuousMultilinearMap B‖ = ‖B‖ := by
  refine le_antisymm (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg B) fun x ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound B (norm_nonneg _) fun u ↦
      ContinuousLinearMap.opNorm_le_bound (B u) (mul_nonneg (norm_nonneg _) (norm_nonneg u))
        fun v ↦ ?_)
  · rw [bilinToContinuousMultilinearMap_apply, Real.norm_eq_abs, Fin.prod_univ_two, ← mul_assoc]
    exact B.le_opNorm₂ (x 0) (x 1)
  · simpa only [bilinToContinuousMultilinearMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.prod_univ_two, mul_assoc] using (bilinToContinuousMultilinearMap B).le_opNorm ![u, v]

/-! ### Isometric Linear Embedding of `Y^q` and `Y^∞` into the `(2, 1)`-Dual -/

section KernelToBilin

variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

private lemma abs_integral_lpKernelOp_mul_le (θ : I × I → ℝ) (hθ : IsLpKernel p q θ)
    (x y : Lp ℝ p (volume : Measure I)) :
    |∫ v : I, (lpKernelOp p q θ hθ x) v * y v| ≤ lpKernelNormFun p q θ * ‖x‖ * ‖y‖ := by
  have hholder : |∫ v : I, (lpKernelOp p q θ hθ x) v * y v| ≤
      ‖lpKernelOp p q θ hθ x‖ * ‖y‖ := by
    simpa only [mul_comm] using
      abs_integral_mul_le_norm_mul_norm (p := p) (q := q) y (lpKernelOp p q θ hθ x)
  calc |∫ v : I, (lpKernelOp p q θ hθ x) v * y v|
      ≤ ‖lpKernelOp p q θ hθ x‖ * ‖y‖ := hholder
    _ ≤ (‖lpKernelOp p q θ hθ‖ * ‖x‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right ((lpKernelOp p q θ hθ).le_opNorm x) (norm_nonneg y)
    _ = lpKernelNormFun p q θ * ‖x‖ * ‖y‖ := by rw [norm_lpKernelOp θ hθ]

/-- Continuous bilinear form `(x, y) ↦ ∫ v, (T_θ x)(v) * y(v)` on `L^p[0, 1]`. -/
def lpKernelToCLM (θ : I × I → ℝ) (hθ : IsLpKernel p q θ) :
    Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ p (volume : Measure I) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y ↦ ∫ v : I, (lpKernelOp p q θ hθ x) v * y v)
      (fun x₁ x₂ y ↦ by
        rw [map_add]
        have h1 : Integrable (fun v : I ↦ (lpKernelOp p q θ hθ x₁) v * y v) volume := by
          simpa only [mul_comm] using
            integrable_mul_unitInterval (p := p) (q := q) y (lpKernelOp p q θ hθ x₁)
        have h2 : Integrable (fun v : I ↦ (lpKernelOp p q θ hθ x₂) v * y v) volume := by
          simpa only [mul_comm] using
            integrable_mul_unitInterval (p := p) (q := q) y (lpKernelOp p q θ hθ x₂)
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (lpKernelOp p q θ hθ x₁) (lpKernelOp p q θ hθ x₂)] with v hv
        rw [hv, Pi.add_apply, add_mul])
      (fun c x y ↦ by
        rw [map_smul, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (lpKernelOp p q θ hθ x)] with v hv
        rw [hv, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun x y₁ y₂ ↦ by
        have h1 : Integrable (fun v : I ↦ (lpKernelOp p q θ hθ x) v * y₁ v) volume := by
          simpa only [mul_comm] using
            integrable_mul_unitInterval (p := p) (q := q) y₁ (lpKernelOp p q θ hθ x)
        have h2 : Integrable (fun v : I ↦ (lpKernelOp p q θ hθ x) v * y₂ v) volume := by
          simpa only [mul_comm] using
            integrable_mul_unitInterval (p := p) (q := q) y₂ (lpKernelOp p q θ hθ x)
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add y₁ y₂] with v hv
        rw [hv, Pi.add_apply, mul_add])
      (fun c x y ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c y] with v hv
        rw [hv, Pi.smul_apply, smul_eq_mul]; ring))
    (lpKernelNormFun p q θ)
    (fun x y ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
      exact abs_integral_lpKernelOp_mul_le p q θ hθ x y)

@[simp, grind =]
theorem lpKernelToCLM_apply (θ : I × I → ℝ) (hθ : IsLpKernel p q θ)
    (x y : Lp ℝ p (volume : Measure I)) :
    lpKernelToCLM p q θ hθ x y = ∫ v : I, (lpKernelOp p q θ hθ x) v * y v := by
  simp [lpKernelToCLM]

/-- The bounded bilinear `2`-functional `f_θ(x, y) = ∫ v, (T_θ x)(v) * y(v)` on `L^p[0, 1]`
associated to a kernel `hθ : IsLpKernel p q θ`. -/
def lpKernelToBilin (θ : I × I → ℝ) (hθ : IsLpKernel p q θ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ p (volume : Measure I)) ℝ :=
  bilinToContinuousMultilinearMap (lpKernelToCLM p q θ hθ)

@[simp, grind =]
theorem lpKernelToBilin_apply (θ : I × I → ℝ) (hθ : IsLpKernel p q θ)
    (x : Fin 2 → Lp ℝ p (volume : Measure I)) :
    lpKernelToBilin p q θ hθ x = ∫ v : I, (lpKernelOp p q θ hθ (x 0)) v * (x 1) v := by
  simp [lpKernelToBilin, bilinToContinuousMultilinearMap_apply]

/-- Iterated integral formula
`f_θ ![x, y] = ∫ v : I, y v * ∫ u : I, x u * θ (u, v)` matching `main.tex` line 228. -/
theorem lpKernelToBilin_eq_iterated_integral (θ : I × I → ℝ) (hθ : IsLpKernel p q θ)
    (x y : Lp ℝ p (volume : Measure I)) :
    lpKernelToBilin p q θ hθ ![x, y] = ∫ v : I, y v * ∫ u : I, x u * θ (u, v) := by
  rw [lpKernelToBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpKernelOp θ hθ x] with v hv
  rw [hv, lpKernelIntegral_def, mul_comm]

/-- Swapped iterated integral formula `f_θ ![x, y] = ∫ u : I, ∫ v : I, x u * y v * θ (u, v)`
under an explicit joint product-integrability hypothesis on `I × I`. -/
theorem lpKernelToBilin_eq_iterated_integral_swap (θ : I × I → ℝ) (hθ : IsLpKernel p q θ)
    (x y : Lp ℝ p (volume : Measure I))
    (hint : Integrable (fun z : I × I ↦ x z.1 * y z.2 * θ z) volume) :
    lpKernelToBilin p q θ hθ ![x, y] = ∫ u : I, ∫ v : I, x u * y v * θ (u, v) := by
  rw [lpKernelToBilin_eq_iterated_integral p q θ hθ x y]
  have hint' : Integrable (fun z : I × I ↦ x z.1 * y z.2 * θ z)
      ((volume : Measure I).prod (volume : Measure I)) := by
    rwa [← Measure.volume_eq_prod I I]
  rw [← integral_prod (fun z : I × I ↦ x z.1 * y z.2 * θ z) hint',
    integral_prod_symm (fun z : I × I ↦ x z.1 * y z.2 * θ z) hint']
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ by ring)

/-- **Theorem 2.1 (isometry)**: for `1 ≤ p < ∞` and Hölder conjugate `q` (covering both
`1 < p < ∞` and `p = 1, q = ∞`), the `(2, 1)`-operator norm of `lpKernelToBilin p q θ hθ`
equals `lpKernelNormFun p q θ`. -/
theorem norm_lpKernelToBilin (hp : p ≠ ∞) (θ : I × I → ℝ) (hθ : IsLpKernel p q θ) :
    ‖lpKernelToBilin p q θ hθ‖ = lpKernelNormFun p q θ := by
  have hnonneg : 0 ≤ lpKernelNormFun p q θ := by
    rw [← norm_lpKernelOp θ hθ]; exact norm_nonneg _
  refine le_antisymm
    (ContinuousMultilinearMap.opNorm_le_bound hnonneg fun x ↦ by
      rw [lpKernelToBilin_apply, Real.norm_eq_abs, Fin.prod_univ_two, ← mul_assoc]
      exact abs_integral_lpKernelOp_mul_le p q θ hθ (x 0) (x 1))
    ?_
  rw [← norm_lpKernelOp θ hθ]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let e : Lp ℝ q (volume : Measure I) ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ p (volume : Measure I)) :=
    Lp.dualEquivOfHolderConjugate ℝ (volume : Measure I) q p hp
  rw [← e.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg x)) fun y ↦ ?_
  rw [Lp.dualEquivOfHolderConjugate_apply hp, Real.norm_eq_abs]
  have hle := (lpKernelToBilin p q θ hθ).le_opNorm ![x, y]
  rw [lpKernelToBilin_apply, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.prod_univ_two, ← mul_assoc] at hle
  exact hle

/-- Linear map assigning to each kernel `θ ∈ lpKernelSubmodule p q` its bounded bilinear
`2`-functional `lpKernelToBilin p q θ.1 _`. -/
private def lpKernelToBilinLM :
    lpKernelSubmodule p q →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ p (volume : Measure I)) ℝ where
  toFun θ := lpKernelToBilin p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2)
  map_add' θ₁ θ₂ := by
    ext x
    simp only [lpKernelToBilin_apply, add_apply]
    have hop_lm := congrFun (congrArg DFunLike.coe ((lpKernelOpLM p q).map_add θ₁ θ₂)) (x 0)
    simp only [lpKernelOpLM_apply, add_apply] at hop_lm
    rw [hop_lm]
    have h1 : Integrable (fun v : I ↦
        (lpKernelOp p q θ₁.1 ((mem_lpKernelSubmodule_iff p q).mp θ₁.2) (x 0)) v * (x 1) v)
        volume := by
      simpa only [mul_comm] using
        integrable_mul_unitInterval (p := p) (q := q) (x 1)
          (lpKernelOp p q θ₁.1 ((mem_lpKernelSubmodule_iff p q).mp θ₁.2) (x 0))
    have h2 : Integrable (fun v : I ↦
        (lpKernelOp p q θ₂.1 ((mem_lpKernelSubmodule_iff p q).mp θ₂.2) (x 0)) v * (x 1) v)
        volume := by
      simpa only [mul_comm] using
        integrable_mul_unitInterval (p := p) (q := q) (x 1)
          (lpKernelOp p q θ₂.1 ((mem_lpKernelSubmodule_iff p q).mp θ₂.2) (x 0))
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add
      (lpKernelOp p q θ₁.1 ((mem_lpKernelSubmodule_iff p q).mp θ₁.2) (x 0))
      (lpKernelOp p q θ₂.1 ((mem_lpKernelSubmodule_iff p q).mp θ₂.2) (x 0))] with v hv
    rw [hv, Pi.add_apply, add_mul]
  map_smul' c θ := by
    ext x
    simp only [lpKernelToBilin_apply, smul_apply]
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    have hop_lm := congrFun (congrArg DFunLike.coe ((lpKernelOpLM p q).map_smul c θ)) (x 0)
    simp only [lpKernelOpLM_apply, smul_apply] at hop_lm
    rw [hop_lm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c
      (lpKernelOp p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) (x 0))] with v hv
    rw [hv, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma ker_lpKernelOpLM_le_ker_lpKernelToBilinLM :
    LinearMap.ker (lpKernelOpLM p q) ≤ LinearMap.ker (lpKernelToBilinLM p q) := by
  intro θ hker
  rw [LinearMap.mem_ker] at hker ⊢
  ext x
  have hop0 := congrFun (congrArg DFunLike.coe hker) (x 0)
  simp only [lpKernelOpLM_apply, zero_apply] at hop0
  rw [lpKernelToBilinLM, LinearMap.coe_mk, AddHom.coe_mk, lpKernelToBilin_apply, hop0, zero_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ q volume] with v hv
  rw [hv, Pi.zero_apply, zero_mul]

/-- **Theorem 2.1 (isometric linear embedding)**: canonical linear isometry embedding
`LpKernelSpace p q` (`Y_{[0,1] \times [0,1]}^q` for `1 < p < ∞`, and `Y^\infty` for `p = 1`) into
the `(2, 1)`-dual space
`ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ p (volume : Measure I)) ℝ`. -/
def lpKernelSpaceToBilinLI (hp : p ≠ ∞) :
    LpKernelSpace p q →ₗᵢ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ p (volume : Measure I)) ℝ where
  toFun := Submodule.liftQ _ (lpKernelToBilinLM p q) (ker_lpKernelOpLM_le_ker_lpKernelToBilinLM p q)
  map_add' x y := (Submodule.liftQ _ _ _).map_add x y
  map_smul' c x := (Submodule.liftQ _ _ _).map_smul c x
  norm_map' ζ := by
    obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective _ ζ
    change ‖Submodule.liftQ _ (lpKernelToBilinLM p q)
      (ker_lpKernelOpLM_le_ker_lpKernelToBilinLM p q) (Submodule.Quotient.mk θ)‖ =
      ‖(Submodule.Quotient.mk θ : LpKernelSpace p q)‖
    rw [Submodule.liftQ_apply]
    change ‖lpKernelToBilin p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2)‖ =
      ‖(Submodule.Quotient.mk θ : LpKernelSpace p q)‖
    rw [norm_lpKernelToBilin p q hp θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2),
      norm_mk_lpKernelSpace p q θ]

@[simp, grind =]
theorem lpKernelSpaceToBilinLI_mk (hp : p ≠ ∞) (θ : lpKernelSubmodule p q) :
    lpKernelSpaceToBilinLI p q hp (Submodule.Quotient.mk θ) =
      lpKernelToBilin p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) := by
  change Submodule.liftQ _ (lpKernelToBilinLM p q)
    (ker_lpKernelOpLM_le_ker_lpKernelToBilinLM p q) (Submodule.Quotient.mk θ) = _
  rw [Submodule.liftQ_apply]
  rfl

/-- **Theorem 2.1 (`p = 1, q = ∞` case)**: canonical linear isometry embedding of
`Y_{[0,1] \times [0,1]}^\infty` (`LpKernelSpace 1 ∞`) into the `(2, 1)`-dual space of `L^1[0, 1]`.
-/
def lpKernelSpaceInftyToBilinLI :
    LpKernelSpace 1 ∞ →ₗᵢ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ :=
  lpKernelSpaceToBilinLI 1 ∞ ENNReal.one_ne_top

@[simp, grind =]
theorem lpKernelSpaceInftyToBilinLI_apply (ζ : LpKernelSpace 1 ∞) :
    lpKernelSpaceInftyToBilinLI ζ = lpKernelSpaceToBilinLI 1 ∞ ENNReal.one_ne_top ζ := by
  unfold lpKernelSpaceInftyToBilinLI; rfl

end KernelToBilin

end Papers.arxiv_2106_04394

end
