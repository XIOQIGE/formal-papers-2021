module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charao, Alessandra Piske, Ryo
   Ikehata, "A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and
   decay rates", arXiv:2104.08468, https://arxiv.org/abs/2104.08468, DOI:
   https://doi.org/10.3934/dcds.2021189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_08468.LogSobolevSpaces
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Graph Space `Y2Graph`, Energy Space, and Operator `A`

Graph-norm Hilbert structure `Y2Graph` on $Y^2(\mathbb{R}^n)$, the phase-space energy Hilbert space
`EnergySpace` ($X = Y^2 \times Y^1$), and the unbounded variational operator $A : D(A) \to Y^1$
with its domain and Fourier-symbol characterization (`arXiv:2104.08468`, Section 2.1).

## Main declarations

- **Graph norm & energy space**: `graphWeight`, `Y2Graph`, `Y2Graph.weightedLp`,
  `Y2Graph.weightedEquiv`, `y2GraphEquiv`, `y2GraphToY1`, `EnergySpace`,
  `completeSpace_energySpace`.
- **Variational operator `A`**: `HasOpA`, `hasOpA_iff_inner_y2Graph`, `DomA`, `zero_mem_domA`,
  `opA_unique`, `opA`, `hasOpA_opA`, `eq_opA_of_hasOpA`, `opA_add`, `opA_sub`, `opA_smul`,
  `coeFn_paperFourierLp_opA`, `domA_subset_memY_three`, `norm_opA_equiv_yNorm_three`,
  `exists_norm_opA_le`, `memY_three_subset_domA`.
- **Higher-order operators `(I + L)` and `L^{1/2} : Y^2 → Y^1`**: `oneAddLogLaplacian`,
  `oneAddLogLaplacianToY2`, `invOneAddLogLaplacian_oneAddLogLaplacian`,
  `oneAddLogLaplacian_invOneAddLogLaplacianToY2`, `memY_two_logLaplacian_of_memY_four`,
  `oneAddLogLaplacian_logLaplacian_yIncl`, `invOneAddLogLaplacian_logLaplacian_oneAdd`,
  `logLaplacianSqrtToY1`, `logLaplacianSqrt_logLaplacianSqrtToY1`,
  `inv_two_pi_pow_mul_norm_sq_ySpace_one`, `inv_two_pi_pow_mul_norm_sq_logLaplacianSqrtToY1`,
  `inner_ySpace_one_add_logLaplacianSqrtToY1_of_eq`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Graph inner product on $Y^2$ and energy Hilbert space $X = Y^2 \times Y^1$
    (Section 2.1, lines 411, 473, 584, 610): `graphWeight`, `Y2Graph`, `y2GraphEquiv`,
    `EnergySpace`, `completeSpace_energySpace`.
  - Variational definition of $A$ and domain $D(A)$ (lines 471--475):
    `HasOpA`, `DomA`, `zero_mem_domA`, `opA`.
  - Lemma 2.7 (uniqueness of $Au$, lines 476--498): `opA_unique`.
  - Lemma 2.8 ($D(A) \subset Y^3$, Fourier symbol of $A$, and $\|Au\|_{Y^1} \le c \|u\|_{Y^3}$,
    lines 500--534): `coeFn_paperFourierLp_opA`, `domA_subset_memY_three`,
    `norm_opA_equiv_yNorm_three`, `exists_norm_opA_le`.
  - Lemma 2.9 ($Y^3 \subset D(A)$ via Lax--Milgram, lines 536--575): `memY_three_subset_domA`.
  - Operators $(I + L)$ and $L^{1/2}$ supporting `\eqref{eq2}` and total energy $E(t)$
    (Section 2.1, lines 391--403): `oneAddLogLaplacian`, `oneAddLogLaplacianToY2`,
    `logLaplacianSqrtToY1`, `inner_ySpace_one_add_logLaplacianSqrtToY1_of_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2104_08468

private theorem logWeight_le_of_mem_ball {n k : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hm : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) :
    logWeight ξ ≤ Real.log (1 + (k : ℝ) ^ 2) := by
  have hlt : ‖ξ‖ < (k : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hm
  exact Real.log_le_log (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)
    (by linarith [sq_le_sq' (by linarith [norm_nonneg ξ]) hlt.le])

/-- Strong measurability of `ξ ↦ shiftedLogWeight ξ ^ δ` with respect to Lebesgue measure. -/
theorem aestronglyMeasurable_shiftedLogWeight_rpow (n : ℕ) (δ : ℝ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ shiftedLogWeight ξ ^ δ) volume :=
  (Continuous.rpow_const (continuous_shiftedLogWeight n) fun ξ ↦
    Or.inl (shiftedLogWeight_pos ξ).ne').aestronglyMeasurable

private theorem norm_mulLpCLM_apply_le {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {C : ℝ}
    (hC0 : 0 ≤ C) (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖mulLpCLM m C hC0 hm hC g‖ ≤ C * ‖g‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC0 (norm_nonneg _))
  rw [← integral_norm_sq_eq_norm_sq, mul_pow, ← integral_norm_sq_eq_norm_sq,
    ← integral_const_mul]
  refine integral_mono_ae (integrable_norm_sq_lp _)
    ((integrable_norm_sq_lp g).const_mul (C ^ 2)) ?_
  filter_upwards [coeFn_mulLpCLM hC0 hm hC g, hC] with ξ hξ₁ hξ₂
  rw [hξ₁, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (m ξ)]) hξ₂)
    (sq_nonneg _)

/-! ### Graph inner product `Y2Graph` and energy space `EnergySpace` -/

/-- The graph frequency weight $1 + \log(1+|\xi|^2) + \log^2(1+|\xi|^2)$ on `ℝⁿ`, corresponding
to the inner product $(u, \psi) + (L^{1/2} u, L^{1/2} \psi) + (L u, L \psi)$ on $Y^2$. -/
def graphWeight {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + logWeight ξ + logWeight ξ ^ 2

/-- Definitional unfolding of `graphWeight`. -/
theorem graphWeight_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    graphWeight ξ = 1 + logWeight ξ + logWeight ξ ^ 2 := by
  rfl

/-- Lower bound `1 ≤ graphWeight ξ` for all `ξ`. -/
theorem one_le_graphWeight {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 1 ≤ graphWeight ξ := by
  rw [graphWeight_def]; nlinarith [logWeight_nonneg ξ]

/-- Strict positivity `0 < graphWeight ξ` for all `ξ`. -/
theorem graphWeight_pos {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 0 < graphWeight ξ :=
  zero_lt_one.trans_le (one_le_graphWeight ξ)

/-- Comparison `shiftedLogWeight ξ ≤ graphWeight ξ` for all `ξ`. -/
theorem shiftedLogWeight_le_graphWeight {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    shiftedLogWeight ξ ≤ graphWeight ξ := by
  rw [shiftedLogWeight_def, graphWeight_def, logWeight_def]
  nlinarith [sq_nonneg (Real.log (1 + ‖ξ‖ ^ 2))]

/-- Upper quadratic comparison `graphWeight ξ ≤ shiftedLogWeight ξ ^ 2`. -/
theorem graphWeight_le_shiftedLogWeight_sq {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    graphWeight ξ ≤ shiftedLogWeight ξ ^ 2 := by
  have hw := logWeight_nonneg ξ
  rw [logWeight_def] at hw; rw [graphWeight_def, shiftedLogWeight_def, logWeight_def]; nlinarith

/-- Lower quadratic comparison `(1 / 2) * shiftedLogWeight ξ ^ 2 ≤ graphWeight ξ`. -/
theorem half_shiftedLogWeight_sq_le_graphWeight {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 / 2) * shiftedLogWeight ξ ^ 2 ≤ graphWeight ξ := by
  rw [graphWeight_def, shiftedLogWeight_def, logWeight_def]
  nlinarith [sq_nonneg (Real.log (1 + ‖ξ‖ ^ 2))]

/-- Continuity of `graphWeight`. -/
theorem continuous_graphWeight (n : ℕ) : Continuous (graphWeight (n := n)) :=
  (continuous_const.add (continuous_logWeight n)).add ((continuous_logWeight n).pow 2)

/-- `Y^2(ℝⁿ)` equipped with the equivalent graph inner product
$\int_{\mathbb{R}^n} (1 + w(\xi) + w(\xi)^2) \overline{\hat{f}(\xi)} \hat{g}(\xi)\,d\xi$. -/
@[ext]
structure Y2Graph (n : ℕ) where
  /-- Underlying `YSpace n 2` element. -/
  toY2 : YSpace n 2

namespace Y2Graph

/-- Bounded multiplier $\sqrt{1 + w + w^2} / (1 + w)$ on $L^2(\mathbb{R}^n)$. -/
def ratioCLM (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  mulLpCLM (fun ξ ↦ ((Real.sqrt (graphWeight ξ) / shiftedLogWeight ξ : ℝ) : ℂ)) 1 zero_le_one
    (Complex.continuous_ofReal.comp (((continuous_graphWeight n).sqrt).div
      (continuous_shiftedLogWeight n) fun ξ ↦ (shiftedLogWeight_pos ξ).ne')).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      have hw := shiftedLogWeight_pos ξ
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hw.le),
        div_le_one hw]
      exact (Real.sqrt_le_sqrt (graphWeight_le_shiftedLogWeight_sq ξ)).trans_eq
        (Real.sqrt_sq hw.le))

/-- Inverse bounded multiplier $(1 + w) / \sqrt{1 + w + w^2}$ on $L^2(\mathbb{R}^n)$. -/
def ratioInvCLM (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  mulLpCLM (fun ξ ↦ ((shiftedLogWeight ξ / Real.sqrt (graphWeight ξ) : ℝ) : ℂ))
    (Real.sqrt 2) (Real.sqrt_nonneg _)
    (Complex.continuous_ofReal.comp ((continuous_shiftedLogWeight n).div
      ((continuous_graphWeight n).sqrt) fun ξ ↦
        (Real.sqrt_pos.2 (graphWeight_pos ξ)).ne')).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      have hw := shiftedLogWeight_pos ξ; have hg := graphWeight_pos ξ
      have hsg : 0 < Real.sqrt (graphWeight ξ) := Real.sqrt_pos.2 hg
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hw.le hsg.le), div_le_iff₀ hsg]
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hsg.le)
      rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hg.le]
      linarith [half_shiftedLogWeight_sq_le_graphWeight ξ])

/-- Operator bound `‖ratioCLM n h‖ ≤ 1 * ‖h‖`. -/
theorem norm_ratioCLM_le {n : ℕ}
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖ratioCLM n h‖ ≤ 1 * ‖h‖ := by
  unfold ratioCLM
  exact norm_mulLpCLM_apply_le zero_le_one _ _ h

/-- Operator bound `‖ratioInvCLM n h‖ ≤ √2 * ‖h‖`. -/
theorem norm_ratioInvCLM_le {n : ℕ}
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖ratioInvCLM n h‖ ≤ Real.sqrt 2 * ‖h‖ := by
  unfold ratioInvCLM
  exact norm_mulLpCLM_apply_le (Real.sqrt_nonneg _) _ _ h

/-- Left-inverse identity `ratioInvCLM n (ratioCLM n h) = h`. -/
theorem ratioInvCLM_ratioCLM {n : ℕ}
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ratioInvCLM n (ratioCLM n h) = h := by
  apply Lp.ext; unfold ratioInvCLM ratioCLM
  filter_upwards [coeFn_mulLpCLM (Real.sqrt_nonneg 2) _ _ _,
    coeFn_mulLpCLM zero_le_one _ _ h] with ξ h1 h2
  rw [h1, h2, ← mul_assoc, show ((shiftedLogWeight ξ / Real.sqrt (graphWeight ξ) : ℝ) : ℂ) *
    ((Real.sqrt (graphWeight ξ) / shiftedLogWeight ξ : ℝ) : ℂ) = 1 by
      norm_cast; field_simp [(shiftedLogWeight_pos ξ).ne',
        (Real.sqrt_pos.2 (graphWeight_pos ξ)).ne'], one_mul]

/-- Right-inverse identity `ratioCLM n (ratioInvCLM n h) = h`. -/
theorem ratioCLM_ratioInvCLM {n : ℕ}
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ratioCLM n (ratioInvCLM n h) = h := by
  apply Lp.ext; unfold ratioCLM ratioInvCLM
  filter_upwards [coeFn_mulLpCLM zero_le_one _ _ _,
    coeFn_mulLpCLM (Real.sqrt_nonneg 2) _ _ h] with ξ h1 h2
  rw [h1, h2, ← mul_assoc, show ((Real.sqrt (graphWeight ξ) / shiftedLogWeight ξ : ℝ) : ℂ) *
    ((shiftedLogWeight ξ / Real.sqrt (graphWeight ξ) : ℝ) : ℂ) = 1 by
      norm_cast; field_simp [(shiftedLogWeight_pos ξ).ne',
        (Real.sqrt_pos.2 (graphWeight_pos ξ)).ne'], one_mul]

/-- Graph-weighted frequency representation `Y2Graph n → Lp ℂ 2 volume`. -/
def weightedLp {n : ℕ} (f : Y2Graph n) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ratioCLM n (YSpace.weightedLp f.toY2)

/-- Almost-everywhere evaluation of `Y2Graph.weightedLp`. -/
theorem coeFn_weightedLp {n : ℕ} (f : Y2Graph n) :
    (⇑(weightedLp f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.sqrt (graphWeight ξ) : ℂ) * paperFourierLp n f.toY2.toLp ξ := by
  unfold weightedLp ratioCLM
  filter_upwards [coeFn_mulLpCLM zero_le_one _ _ (YSpace.weightedLp f.toY2),
    YSpace.coeFn_weightedLp f.toY2] with ξ h1 h2
  rw [h1, h2, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, ← mul_assoc,
    show ((Real.sqrt (graphWeight ξ) / shiftedLogWeight ξ : ℝ) : ℂ) *
      (shiftedLogWeight ξ : ℂ) = (Real.sqrt (graphWeight ξ) : ℂ) by
        norm_cast; exact div_mul_cancel₀ _ (shiftedLogWeight_pos ξ).ne']

/-- Injectivity of `Y2Graph.weightedLp`. -/
theorem weightedLp_injective {n : ℕ} : Function.Injective (weightedLp (n := n)) := by
  intro f g hfg; apply Y2Graph.ext; apply YSpace.weightedLp_injective
  simpa only [weightedLp, ratioInvCLM_ratioCLM] using congrArg (ratioInvCLM n) hfg

/-- Additive commutative group structure on `Y2Graph n`. -/
instance instAddCommGroup {n : ℕ} : AddCommGroup (Y2Graph n) where
  zero := ⟨0⟩; add f g := ⟨f.toY2 + g.toY2⟩; neg f := ⟨-f.toY2⟩; sub f g := ⟨f.toY2 - g.toY2⟩
  nsmul k f := ⟨k • f.toY2⟩; zsmul z f := ⟨z • f.toY2⟩
  nsmul_zero _ := Y2Graph.ext (zero_nsmul _); nsmul_succ k _ := Y2Graph.ext (succ_nsmul _ k)
  zsmul_zero' _ := Y2Graph.ext (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' k _ := Y2Graph.ext (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k _ := Y2Graph.ext (SubNegMonoid.zsmul_neg' k _)
  add_assoc _ _ _ := Y2Graph.ext (add_assoc _ _ _)
  zero_add _ := Y2Graph.ext (zero_add _); add_zero _ := Y2Graph.ext (add_zero _)
  add_comm _ _ := Y2Graph.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Y2Graph.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := Y2Graph.ext (neg_add_cancel _)

/-- Complex module structure on `Y2Graph n`. -/
instance instModuleComplex {n : ℕ} : Module ℂ (Y2Graph n) where
  smul c f := ⟨c • f.toY2⟩; one_smul _ := Y2Graph.ext (one_smul ℂ _)
  mul_smul c d _ := Y2Graph.ext (mul_smul c d _); smul_zero c := Y2Graph.ext (smul_zero c)
  smul_add c _ _ := Y2Graph.ext (smul_add c _ _); add_smul c d _ := Y2Graph.ext (add_smul c d _)
  zero_smul _ := Y2Graph.ext (zero_smul ℂ _)

@[simp, grind =] theorem toY2_zero {n : ℕ} : (0 : Y2Graph n).toY2 = 0 := by rfl
@[simp, grind =] theorem toY2_add {n : ℕ} (f g : Y2Graph n) : (f + g).toY2 = f.toY2 + g.toY2 := by
  rfl
@[simp, grind =] theorem toY2_neg {n : ℕ} (f : Y2Graph n) : (-f).toY2 = -f.toY2 := by rfl
@[simp, grind =] theorem toY2_sub {n : ℕ} (f g : Y2Graph n) : (f - g).toY2 = f.toY2 - g.toY2 := by
  rfl
@[simp, grind =] theorem toY2_smul_complex {n : ℕ} (c : ℂ) (f : Y2Graph n) :
    (c • f).toY2 = c • f.toY2 := by rfl
@[simp, grind =] theorem weightedLp_zero {n : ℕ} : weightedLp (0 : Y2Graph n) = 0 := by
  simp [weightedLp]
@[simp, grind =] theorem weightedLp_add {n : ℕ} (f g : Y2Graph n) :
    weightedLp (f + g) = weightedLp f + weightedLp g := by simp [weightedLp]
@[simp, grind =] theorem weightedLp_sub {n : ℕ} (f g : Y2Graph n) :
    weightedLp (f - g) = weightedLp f - weightedLp g := by simp [weightedLp]
@[simp, grind =] theorem weightedLp_smul {n : ℕ} (c : ℂ) (f : Y2Graph n) :
    weightedLp (c • f) = c • weightedLp f := by simp [weightedLp]

/-- Normed additive group structure on `Y2Graph n` induced by `weightedLp`. -/
instance instNormedAddCommGroup {n : ℕ} : NormedAddCommGroup (Y2Graph n) where
  norm f := ‖weightedLp f‖; dist f g := ‖weightedLp f - weightedLp g‖
  dist_self _ := by simp
  dist_comm _ _ := norm_sub_rev _ _
  dist_triangle _ _ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  eq_of_dist_eq_zero h := weightedLp_injective (sub_eq_zero.1 (norm_eq_zero.1 h))
  dist_eq f g := by
    change ‖weightedLp f - weightedLp g‖ = ‖weightedLp (-f + g)‖
    rw [neg_add_eq_sub, weightedLp_sub, norm_sub_rev]

/-- Complex normed space structure on `Y2Graph n`. -/
instance instNormedSpaceComplex {n : ℕ} : NormedSpace ℂ (Y2Graph n) where
  norm_smul_le c f := by
    change ‖weightedLp (c • f)‖ ≤ ‖c‖ * ‖weightedLp f‖; rw [weightedLp_smul, norm_smul]

/-- Real normed space structure on `Y2Graph n` obtained by scalar restriction. -/
instance instNormedSpaceReal {n : ℕ} : NormedSpace ℝ (Y2Graph n) :=
  NormedSpace.restrictScalars ℝ ℂ (Y2Graph n)

/-- Complex inner product space structure on `Y2Graph n` pulled back along `weightedLp`. -/
instance instInnerProductSpaceComplex {n : ℕ} : InnerProductSpace ℂ (Y2Graph n) where
  inner f g := ⟪weightedLp f, weightedLp g⟫_ℂ
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (𝕜 := ℂ) (weightedLp f)
  conj_inner_symm f g := inner_conj_symm (weightedLp f) (weightedLp g)
  add_left f g h := by
    change ⟪weightedLp (f + g), weightedLp h⟫_ℂ = _; rw [weightedLp_add, inner_add_left]
  smul_left f g c := by
    change ⟪weightedLp (c • f), weightedLp g⟫_ℂ = _; rw [weightedLp_smul, inner_smul_left]

/-- Real inner product space structure on `Y2Graph n` obtained from the complex inner product. -/
instance instInnerProductSpaceReal {n : ℕ} : InnerProductSpace ℝ (Y2Graph n) :=
  InnerProductSpace.complexToReal

/-- Squared norm integral on `Y2Graph n`. -/
theorem norm_sq_eq_integral {n : ℕ} (f : Y2Graph n) :
    ‖f‖ ^ 2 = ∫ ξ : EuclideanSpace ℝ (Fin n),
      graphWeight ξ * ‖paperFourierLp n f.toY2.toLp ξ‖ ^ 2 := by
  change ‖weightedLp f‖ ^ 2 = _; rw [← integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_weightedLp f] with ξ hξ
  rw [hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (graphWeight_pos ξ).le]

private theorem ae_graphWeight_inner_eq {n : ℕ} (f g : Y2Graph n) :
    (fun ξ ↦ ⟪weightedLp f ξ, weightedLp g ξ⟫_ℂ) =ᵐ[volume]
      fun ξ ↦ (graphWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n f.toY2.toLp ξ) *
        paperFourierLp n g.toY2.toLp ξ := by
  filter_upwards [coeFn_weightedLp f, coeFn_weightedLp g] with ξ hf hg
  rw [hf, hg, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : (Real.sqrt (graphWeight ξ) : ℂ) * (Real.sqrt (graphWeight ξ) : ℂ) =
      (graphWeight ξ : ℂ) := by norm_cast; exact Real.mul_self_sqrt (graphWeight_pos ξ).le
  linear_combination (starRingEnd ℂ (paperFourierLp n f.toY2.toLp ξ) *
    paperFourierLp n g.toY2.toLp ξ) * hsq

/-- Integrability of the graph-weighted pointwise Hermitian product of Fourier transforms. -/
theorem integrable_graphWeight_inner {n : ℕ} (f g : Y2Graph n) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (graphWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n f.toY2.toLp ξ) *
        paperFourierLp n g.toY2.toLp ξ) :=
  (L2.integrable_inner (𝕜 := ℂ) (weightedLp f) (weightedLp g)).congr (ae_graphWeight_inner_eq f g)

/-- Integral representation of the complex inner product on `Y2Graph n`. -/
theorem inner_eq_integral {n : ℕ} (f g : Y2Graph n) :
    ⟪f, g⟫_ℂ = ∫ ξ : EuclideanSpace ℝ (Fin n),
      (graphWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n f.toY2.toLp ξ) *
        paperFourierLp n g.toY2.toLp ξ :=
  (L2.inner_def (weightedLp f) (weightedLp g)).trans
    (integral_congr_ae (ae_graphWeight_inner_eq f g))

private theorem integrable_ySpace_one_inner {n : ℕ} (f g : YSpace n 1) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (shiftedLogWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ) *
        paperFourierLp n g.toLp ξ) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (YSpace.weightedLp f) (YSpace.weightedLp g)).congr ?_
  filter_upwards [YSpace.coeFn_weightedLp f, YSpace.coeFn_weightedLp g] with ξ hf hg
  rw [hf, hg, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : ((shiftedLogWeight ξ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      ((shiftedLogWeight ξ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = (shiftedLogWeight ξ : ℂ) := by
    norm_cast; rw [← Real.rpow_add (shiftedLogWeight_pos ξ), add_halves, Real.rpow_one]
  linear_combination (starRingEnd ℂ (paperFourierLp n f.toLp ξ) *
    paperFourierLp n g.toLp ξ) * hsq

/-- The `Y2Graph` inner product scaled by `(2π)^{-n}` equals
`(L f, L g)_{L²} + (L^{1/2} f, L^{1/2} g)_{L²} + (f, g)_{L²}`. -/
theorem inner_eq_l2 {n : ℕ} (f g : Y2Graph n) :
    (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ * ⟪f, g⟫_ℂ =
      ⟪logLaplacian f.toY2, logLaplacian g.toY2⟫_ℂ +
        ⟪logLaplacianSqrt (YSpace.yIncl (by norm_num) f.toY2),
          logLaplacianSqrt (YSpace.yIncl (by norm_num) g.toY2)⟫_ℂ +
        ⟪f.toY2.toLp, g.toY2.toLp⟫_ℂ := by
  have h1 := inner_ySpace_one_eq (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) f.toY2)
    (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) g.toY2)
  rw [YSpace.inner_eq_integral, YSpace.toLp_yIncl, YSpace.toLp_yIncl] at h1
  simp only [Real.rpow_one] at h1
  rw [inner_eq_integral, inner_logLaplacian, add_assoc, add_comm (⟪logLaplacianSqrt _, _⟫_ℂ),
    ← h1, ← mul_add]
  congr 1
  have hint1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((logWeight ξ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (paperFourierLp n f.toY2.toLp ξ) *
        paperFourierLp n g.toY2.toLp ξ) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (paperFourierLp n (logLaplacian f.toY2))
      (paperFourierLp n (logLaplacian g.toY2))).congr ?_
    filter_upwards [coeFn_paperFourierLp_logLaplacian f.toY2,
      coeFn_paperFourierLp_logLaplacian g.toY2] with ξ hf hg
    rw [hf, hg, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; push_cast; ring
  have hint2 := integrable_ySpace_one_inner (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) f.toY2)
    (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) g.toY2)
  simp only [YSpace.toLp_yIncl] at hint2
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [graphWeight_def, shiftedLogWeight_def, logWeight_def]; push_cast; ring

/-- Linear isometry equivalence `Y2Graph n ≃ₗᵢ[ℂ] Lp ℂ 2 volume`. -/
def weightedEquiv (n : ℕ) :
    Y2Graph n ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearIsometryEquiv.ofSurjective
    ({ toFun := weightedLp, map_add' := weightedLp_add, map_smul' := weightedLp_smul,
       norm_map' := fun _ ↦ rfl } : Y2Graph n →ₗᵢ[ℂ] _) fun h ↦
    ⟨⟨(YSpace.yWeightedEquiv (by norm_num : (0 : ℝ) ≤ 2)).symm (ratioInvCLM n h)⟩, by
      change ratioCLM n (YSpace.weightedLp
        ((YSpace.yWeightedEquiv (by norm_num : (0 : ℝ) ≤ 2)).symm (ratioInvCLM n h))) = h
      rw [← YSpace.yWeightedEquiv_apply (by norm_num : (0 : ℝ) ≤ 2),
        LinearIsometryEquiv.apply_symm_apply, ratioCLM_ratioInvCLM]⟩

/-- Completeness of `Y2Graph n`. -/
instance instCompleteSpace (n : ℕ) : CompleteSpace (Y2Graph n) :=
  (weightedEquiv n).toIsometryEquiv.completeSpace_iff.2 inferInstance

end Y2Graph

/-- Continuous linear equivalence `Y2Graph n ≃L[ℂ] YSpace n 2`. -/
def y2GraphEquiv (n : ℕ) : Y2Graph n ≃L[ℂ] YSpace n 2 where
  toFun := Y2Graph.toY2; invFun := Y2Graph.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun :=
    (LinearMap.mkContinuous
      ({ toFun := Y2Graph.toY2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        Y2Graph n →ₗ[ℂ] YSpace n 2) (Real.sqrt 2) fun f ↦ by
      change ‖YSpace.weightedLp f.toY2‖ ≤ Real.sqrt 2 * ‖Y2Graph.weightedLp f‖
      rw [← Y2Graph.ratioInvCLM_ratioCLM (YSpace.weightedLp f.toY2)]
      exact Y2Graph.norm_ratioInvCLM_le _).continuous
  continuous_invFun :=
    (LinearMap.mkContinuous
      ({ toFun := Y2Graph.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        YSpace n 2 →ₗ[ℂ] Y2Graph n) 1 fun f ↦
      Y2Graph.norm_ratioCLM_le (YSpace.weightedLp f)).continuous

@[simp, grind =] theorem y2GraphEquiv_apply {n : ℕ} (f : Y2Graph n) :
    y2GraphEquiv n f = f.toY2 := by rfl
@[simp, grind =] theorem y2GraphEquiv_symm_apply {n : ℕ} (f : YSpace n 2) :
    (y2GraphEquiv n).symm f = Y2Graph.mk f := by rfl

/-- Continuous inclusion `Y2Graph n →L[ℂ] YSpace n 1` with operator norm at most `1`. -/
def y2GraphToY1 (n : ℕ) : Y2Graph n →L[ℂ] YSpace n 1 :=
  (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2)).comp (y2GraphEquiv n).toContinuousLinearMap

@[simp, grind =] theorem y2GraphToY1_apply {n : ℕ} (f : Y2Graph n) :
    y2GraphToY1 n f = YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) f.toY2 := by rfl

/-- Underlying `L²` element of `y2GraphToY1 n f`. -/
theorem toLp_y2GraphToY1 {n : ℕ} (f : Y2Graph n) :
    (y2GraphToY1 n f).toLp = f.toY2.toLp := by rfl

/-- Real inner product space structure on `YSpace n δ` obtained from its complex inner product. -/
scoped instance instInnerProductSpaceRealYSpace {n : ℕ} {δ : ℝ} :
    InnerProductSpace ℝ (YSpace n δ) :=
  InnerProductSpace.complexToReal

/-- The energy Hilbert space $X = Y^2 \times Y^1$ equipped with the `ℓ²` product norm on
`Y2Graph n × YSpace n 1`. -/
abbrev EnergySpace (n : ℕ) := WithLp 2 (Y2Graph n × YSpace n 1)

/-- Completeness of `EnergySpace n`. -/
theorem completeSpace_energySpace (n : ℕ) : CompleteSpace (EnergySpace n) := by
  have : CompleteSpace (YSpace n 1) := YSpace.completeSpace_ySpace zero_le_one
  infer_instance

/-! ### Variational operator `A`, Fourier symbol, and domain characterization -/

/-- Variational defining relation of $A u = y$ for $u \in Y^2$ and $y \in Y^1$:
$(Lu, L\psi) + (L^{1/2}u, L^{1/2}\psi) + (u, \psi) = (y, \psi) + (L^{1/2}y, L^{1/2}\psi)$
for all $\psi \in Y^2$. -/
def HasOpA {n : ℕ} (u : YSpace n 2) (y : YSpace n 1) : Prop :=
  ∀ ψ : YSpace n 2,
    ⟪logLaplacian u, logLaplacian ψ⟫_ℂ +
      ⟪logLaplacianSqrt (YSpace.yIncl (by norm_num) u),
        logLaplacianSqrt (YSpace.yIncl (by norm_num) ψ)⟫_ℂ +
      ⟪u.toLp, ψ.toLp⟫_ℂ =
    ⟪y.toLp, ψ.toLp⟫_ℂ +
      ⟪logLaplacianSqrt y, logLaplacianSqrt (YSpace.yIncl (by norm_num) ψ)⟫_ℂ

/-- Definitional unfolding of `HasOpA`. -/
theorem hasOpA_def {n : ℕ} (u : YSpace n 2) (y : YSpace n 1) :
    HasOpA u y ↔
      ∀ ψ : YSpace n 2,
        ⟪logLaplacian u, logLaplacian ψ⟫_ℂ +
          ⟪logLaplacianSqrt (YSpace.yIncl (by norm_num) u),
            logLaplacianSqrt (YSpace.yIncl (by norm_num) ψ)⟫_ℂ +
          ⟪u.toLp, ψ.toLp⟫_ℂ =
        ⟪y.toLp, ψ.toLp⟫_ℂ +
          ⟪logLaplacianSqrt y, logLaplacianSqrt (YSpace.yIncl (by norm_num) ψ)⟫_ℂ := by
  rfl

/-- Equivalent inner-product characterization of `HasOpA u y` in `Y2Graph n` and `YSpace n 1`. -/
theorem hasOpA_iff_inner_y2Graph {n : ℕ} {u : YSpace n 2} {y : YSpace n 1} :
    HasOpA u y ↔
      ∀ ψ : YSpace n 2,
        ⟪Y2Graph.mk u, Y2Graph.mk ψ⟫_ℂ =
          ⟪y, YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) ψ⟫_ℂ := by
  have hpi : (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
  constructor <;> intro h ψ
  · have hψ := h ψ
    have h1 := inner_ySpace_one_eq y (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) ψ)
    rw [YSpace.toLp_yIncl] at h1
    rw [← Y2Graph.inner_eq_l2 (Y2Graph.mk u) (Y2Graph.mk ψ), ← h1] at hψ
    exact mul_left_cancel₀ hpi hψ
  · have h1 := inner_ySpace_one_eq y (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) ψ)
    rw [YSpace.toLp_yIncl] at h1
    rw [← Y2Graph.inner_eq_l2 (Y2Graph.mk u) (Y2Graph.mk ψ), ← h1, h ψ]

/-- Domain $D(A) \subset Y^2$ of the variational operator $A$. -/
@[expose]
def DomA (n : ℕ) : Set (YSpace n 2) := {u : YSpace n 2 | ∃ y : YSpace n 1, HasOpA u y}

@[simp, grind =]
theorem mem_domA_iff {n : ℕ} {u : YSpace n 2} :
    u ∈ DomA n ↔ ∃ y : YSpace n 1, HasOpA u y :=
  Iff.rfl

/-- The zero element belongs to `DomA n`. -/
theorem zero_mem_domA (n : ℕ) : (0 : YSpace n 2) ∈ DomA n :=
  ⟨0, hasOpA_iff_inner_y2Graph.2 fun ψ ↦ by change ⟪(0 : Y2Graph n), Y2Graph.mk ψ⟫_ℂ = _; simp⟩

/-- Uniqueness of the variational image: for any $u \in Y^2$, at most one $y \in Y^1$ satisfies
`HasOpA u y`. -/
theorem opA_unique {n : ℕ} {u : YSpace n 2} {y₁ y₂ : YSpace n 1}
    (h₁ : HasOpA u y₁) (h₂ : HasOpA u y₂) : y₁ = y₂ := by
  rw [hasOpA_iff_inner_y2Graph] at h₁ h₂
  have horth : ∀ ψ : YSpace n 2, ⟪y₁ - y₂, YSpace.yIncl (by norm_num) ψ⟫_ℂ = 0 := fun ψ ↦ by
    rw [inner_sub_left, ← h₁ ψ, ← h₂ ψ, sub_self]
  have hdense := YSpace.denseRange_yIncl (n := n) zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (congrFun
    (hdense.equalizer (continuous_const.inner continuous_id) continuous_const (funext horth))
    (y₁ - y₂)))

/-- The operator $A : D(A) \to Y^1$ sending `hu : u ∈ DomA n` to the unique `y : YSpace n 1`
satisfying `HasOpA u y`. -/
def opA {n : ℕ} {u : YSpace n 2} (hu : u ∈ DomA n) : YSpace n 1 := Classical.choose hu

/-- `opA hu` satisfies the variational relation `HasOpA u (opA hu)`. -/
theorem hasOpA_opA {n : ℕ} {u : YSpace n 2} (hu : u ∈ DomA n) : HasOpA u (opA hu) :=
  Classical.choose_spec hu

/-- Any `y` satisfying `HasOpA u y` equals `opA hu`. -/
theorem eq_opA_of_hasOpA {n : ℕ} {u : YSpace n 2} {y : YSpace n 1}
    (hu : u ∈ DomA n) (hy : HasOpA u y) : y = opA hu := opA_unique hy (hasOpA_opA hu)

/-- Additivity of `opA` on `DomA n`. -/
theorem opA_add {n : ℕ} {u v : YSpace n 2} (hu : u ∈ DomA n) (hv : v ∈ DomA n)
    (huv : u + v ∈ DomA n) : opA huv = opA hu + opA hv := by
  refine (eq_opA_of_hasOpA huv (hasOpA_iff_inner_y2Graph.2 fun ψ ↦ ?_)).symm
  change ⟪Y2Graph.mk u + Y2Graph.mk v, Y2Graph.mk ψ⟫_ℂ = _
  rw [inner_add_left, inner_add_left, hasOpA_iff_inner_y2Graph.1 (hasOpA_opA hu) ψ,
    hasOpA_iff_inner_y2Graph.1 (hasOpA_opA hv) ψ]

/-- Subtraction law for `opA` on `DomA n`. -/
theorem opA_sub {n : ℕ} {u v : YSpace n 2} (hu : u ∈ DomA n) (hv : v ∈ DomA n)
    (huv : u - v ∈ DomA n) : opA huv = opA hu - opA hv := by
  refine (eq_opA_of_hasOpA huv (hasOpA_iff_inner_y2Graph.2 fun ψ ↦ ?_)).symm
  change ⟪Y2Graph.mk u - Y2Graph.mk v, Y2Graph.mk ψ⟫_ℂ = _
  rw [inner_sub_left, inner_sub_left, hasOpA_iff_inner_y2Graph.1 (hasOpA_opA hu) ψ,
    hasOpA_iff_inner_y2Graph.1 (hasOpA_opA hv) ψ]

/-- Complex linearity of `opA` with respect to scalar multiplication. -/
theorem opA_smul {n : ℕ} (c : ℂ) {u : YSpace n 2} (hu : u ∈ DomA n) (hcu : c • u ∈ DomA n) :
    opA hcu = c • opA hu := by
  refine (eq_opA_of_hasOpA hcu (hasOpA_iff_inner_y2Graph.2 fun ψ ↦ ?_)).symm
  change ⟪c • Y2Graph.mk u, Y2Graph.mk ψ⟫_ℂ = _
  rw [inner_smul_left, inner_smul_left, hasOpA_iff_inner_y2Graph.1 (hasOpA_opA hu) ψ]

private theorem ae_eq_zero_of_integral_conj_mul_eq_zero {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hball : ∀ k : ℕ,
      MemLp ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)).indicator h) 2 volume)
    (hint : ∀ ψ : YSpace n 2,
      Integrable (fun ξ ↦ starRingEnd ℂ (h ξ) * paperFourierLp n ψ.toLp ξ) ∧
      ∫ ξ, starRingEnd ℂ (h ξ) * paperFourierLp n ψ.toLp ξ = 0) :
    h =ᵐ[volume] 0 := by
  have hk_zero : ∀ k : ℕ,
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)).indicator
        (fun ξ ↦ ‖h ξ‖ ^ 2) =ᵐ[volume] 0 := fun k ↦ by
    set g := (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)).indicator h
    let f := (paperFourierLp n).symm ((hball k).toLp g)
    have hfhat : (⇑(paperFourierLp n f) : _ → ℂ) =ᵐ[volume] g := by
      dsimp only [f]; rw [ContinuousLinearEquiv.apply_symm_apply]; exact MemLp.coeFn_toLp _
    have hmem2 : MemY 2 f := by
      rw [memY_iff_memLp_weighted]
      refine ((hball k).norm.const_mul (1 + Real.log (1 + (k : ℝ) ^ 2))).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_shiftedLogWeight_rpow n (2 / 2))).mul
          (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [hfhat] with ξ hξ
      rw [hξ, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (shiftedLogWeight_pos ξ).le]
      by_cases hm : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)
      · exact mul_le_mul_of_nonneg_right
          (by rw [shiftedLogWeight_def, ← logWeight_def]; linarith [logWeight_le_of_mem_ball hm])
          (norm_nonneg _)
      · simp [g, hm]
    obtain ⟨hi, h0⟩ := hint ⟨f, hmem2⟩
    have hre : ∫ ξ : EuclideanSpace ℝ (Fin n),
        (starRingEnd ℂ (h ξ) * paperFourierLp n f ξ).re = 0 := by
      change ∫ ξ, Complex.reCLM (starRingEnd ℂ (h ξ) * paperFourierLp n f ξ) = 0
      rw [Complex.reCLM.integral_comp_comm hi, h0, map_zero]
    have hae_eq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (starRingEnd ℂ (h ξ) * paperFourierLp n f ξ).re) =ᵐ[volume]
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)).indicator (fun ξ ↦ ‖h ξ‖ ^ 2) := by
      filter_upwards [hfhat] with ξ hξ; rw [hξ]
      by_cases hm : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)
      · simp only [g, indicator_of_mem hm]
        rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      · simp [g, hm]
    exact (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      ((Complex.reCLM.integrable_comp hi).congr hae_eq)).1
        (by rw [← integral_congr_ae hae_eq, hre])
  filter_upwards [ae_all_iff.2 hk_zero] with ξ hξ
  have hm : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((Nat.floor ‖ξ‖ + 1 : ℕ) : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right]; simpa using Nat.lt_floor_add_one ‖ξ‖
  have h0 : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((Nat.floor ‖ξ‖ + 1 : ℕ) : ℝ)).indicator
      (fun ξ ↦ ‖h ξ‖ ^ 2) ξ = 0 := hξ (Nat.floor ‖ξ‖ + 1)
  rw [indicator_of_mem hm] at h0; exact norm_eq_zero.1 (sq_eq_zero_iff.1 h0)

/-- Almost-everywhere Fourier multiplier representation of $A$:
$\widehat{Au}(\xi) = \frac{1 + w(\xi) + w(\xi)^2}{1 + w(\xi)} \hat{u}(\xi)$. -/
theorem coeFn_paperFourierLp_opA {n : ℕ} {u : YSpace n 2} (hu : u ∈ DomA n) :
    (⇑(paperFourierLp n (opA hu).toLp) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((graphWeight ξ / shiftedLogWeight ξ : ℝ) : ℂ) *
        paperFourierLp n u.toLp ξ) := by
  set y := opA hu
  set h : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    (graphWeight ξ : ℂ) * paperFourierLp n u.toLp ξ -
      (shiftedLogWeight ξ : ℂ) * paperFourierLp n y.toLp ξ
  have hball : ∀ k : ℕ,
      MemLp ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)).indicator h) 2 volume :=
    fun k ↦ by
      set M : ℝ := 1 + Real.log (1 + (k : ℝ) ^ 2) + Real.log (1 + (k : ℝ) ^ 2) ^ 2
      have hM : 0 ≤ M := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 by nlinarith); nlinarith
      refine (((Lp.memLp (paperFourierLp n u.toLp)).norm.const_mul M).add
        ((Lp.memLp (paperFourierLp n y.toLp)).norm.const_mul M)).mono'
        ((((Complex.continuous_ofReal.comp (continuous_graphWeight n)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)).sub
          ((Complex.continuous_ofReal.comp
            (continuous_shiftedLogWeight n)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable _))).indicator measurableSet_ball)
        (Eventually.of_forall fun ξ ↦ ?_)
      by_cases hm : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)
      · rw [indicator_of_mem hm]
        have hgM : graphWeight ξ ≤ M := by
          rw [graphWeight_def]; nlinarith [logWeight_nonneg ξ, logWeight_le_of_mem_ball hm]
        have hsM := (shiftedLogWeight_le_graphWeight ξ).trans hgM
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (graphWeight_pos ξ).le,
          Real.norm_of_nonneg (shiftedLogWeight_pos ξ).le]
        exact add_le_add (mul_le_mul_of_nonneg_right hgM (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hsM (norm_nonneg _))
      · rw [indicator_of_notMem hm, norm_zero]
        exact add_nonneg (mul_nonneg hM (norm_nonneg _)) (mul_nonneg hM (norm_nonneg _))
  have hint : ∀ ψ : YSpace n 2,
      Integrable (fun ξ ↦ starRingEnd ℂ (h ξ) * paperFourierLp n ψ.toLp ξ) ∧
      ∫ ξ, starRingEnd ℂ (h ξ) * paperFourierLp n ψ.toLp ξ = 0 := fun ψ ↦ by
    have hi1 := Y2Graph.integrable_graphWeight_inner (Y2Graph.mk u) (Y2Graph.mk ψ)
    have hi2 := Y2Graph.integrable_ySpace_one_inner y (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) ψ)
    simp only [YSpace.toLp_yIncl] at hi2
    rw [show (fun ξ ↦ starRingEnd ℂ (h ξ) * paperFourierLp n ψ.toLp ξ) =
      fun ξ ↦ (graphWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n u.toLp ξ) *
          paperFourierLp n ψ.toLp ξ -
        (shiftedLogWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n y.toLp ξ) *
          paperFourierLp n ψ.toLp ξ from
      funext fun ξ ↦ by simp only [h, map_sub, map_mul, Complex.conj_ofReal]; ring]
    refine ⟨hi1.sub hi2, ?_⟩; rw [integral_sub hi1 hi2]
    have heq := hasOpA_iff_inner_y2Graph.1 (hasOpA_opA hu) ψ
    rw [Y2Graph.inner_eq_integral, YSpace.inner_eq_integral] at heq
    simp only [Real.rpow_one, YSpace.toLp_yIncl] at heq; exact sub_eq_zero.2 heq
  filter_upwards [ae_eq_zero_of_integral_conj_mul_eq_zero hball hint] with ξ hξ
  have hw : (shiftedLogWeight ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (shiftedLogWeight_pos ξ).ne'
  push_cast; rw [div_mul_eq_mul_div, eq_div_iff hw, mul_comm, (sub_eq_zero.1 hξ).symm]

private theorem shiftedLogWeight_cube_bounds {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    shiftedLogWeight ξ ^ (3 : ℝ) ≤
      4 * (shiftedLogWeight ξ * (graphWeight ξ / shiftedLogWeight ξ) ^ 2) ∧
    shiftedLogWeight ξ * (graphWeight ξ / shiftedLogWeight ξ) ^ 2 ≤
      shiftedLogWeight ξ ^ (3 : ℝ) := by
  have hw := shiftedLogWeight_pos ξ
  rw [show shiftedLogWeight ξ ^ (3 : ℝ) = shiftedLogWeight ξ ^ 3 by
      exact_mod_cast Real.rpow_natCast (shiftedLogWeight ξ) 3,
    show shiftedLogWeight ξ * (graphWeight ξ / shiftedLogWeight ξ) ^ 2 =
      graphWeight ξ ^ 2 / shiftedLogWeight ξ by field_simp [hw.ne']]
  refine ⟨by rw [← mul_div_assoc, le_div_iff₀ hw]
             nlinarith [half_shiftedLogWeight_sq_le_graphWeight ξ],
    by rw [div_le_iff₀ hw]
       nlinarith [graphWeight_le_shiftedLogWeight_sq ξ, (graphWeight_pos ξ).le]⟩

private theorem ae_opA_weighted_sq_eq {n : ℕ} {u : YSpace n 2} (hu : u ∈ DomA n) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      shiftedLogWeight ξ ^ (1 : ℝ) * ‖paperFourierLp n (opA hu).toLp ξ‖ ^ 2 =
        (shiftedLogWeight ξ * (graphWeight ξ / shiftedLogWeight ξ) ^ 2) *
          ‖paperFourierLp n u.toLp ξ‖ ^ 2 := by
  filter_upwards [coeFn_paperFourierLp_opA hu] with ξ hξ
  rw [hξ, Real.rpow_one, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (graphWeight_pos ξ).le (shiftedLogWeight_pos ξ).le), mul_assoc]

/-- Every element of `DomA n` belongs to the logarithmic Sobolev space $Y^3$. -/
theorem domA_subset_memY_three {n : ℕ} {u : YSpace n 2} (hu : u ∈ DomA n) :
    MemY 3 u.toLp := by
  refine ((opA hu).memY.const_mul 4).mono' ((aestronglyMeasurable_shiftedLogWeight_rpow n 3).mul
    ((Lp.aestronglyMeasurable (paperFourierLp n u.toLp)).norm.pow 2)) ?_
  filter_upwards [ae_opA_weighted_sq_eq hu] with ξ hξ
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _)
    (sq_nonneg _)), hξ]
  nlinarith [(shiftedLogWeight_cube_bounds ξ).1, sq_nonneg ‖paperFourierLp n u.toLp ξ‖]

/-- Two-sided norm equivalence `yNorm 3 u.toLp ≤ 2 * ‖opA hu‖` and `‖opA hu‖ ≤ yNorm 3 u.toLp`
for all `u ∈ DomA n`. -/
theorem norm_opA_equiv_yNorm_three {n : ℕ} {u : YSpace n 2} (hu : u ∈ DomA n) :
    yNorm 3 u.toLp ≤ 2 * ‖opA hu‖ ∧ ‖opA hu‖ ≤ yNorm 3 u.toLp := by
  have hu3 := domA_subset_memY_three hu
  refine ⟨le_of_sq_le_sq ?_ (by positivity), le_of_sq_le_sq ?_ (yNorm_nonneg _ _)⟩
  · rw [yNorm_sq, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, yNormSq_def,
      YSpace.norm_sq_eq_yNormSq, yNormSq_def, ← integral_const_mul]
    refine integral_mono_ae hu3 ((opA hu).memY.const_mul 4) ?_
    filter_upwards [ae_opA_weighted_sq_eq hu] with ξ hξ
    rw [hξ]; nlinarith [(shiftedLogWeight_cube_bounds ξ).1, sq_nonneg ‖paperFourierLp n u.toLp ξ‖]
  · rw [yNorm_sq, YSpace.norm_sq_eq_yNormSq, yNormSq_def, yNormSq_def]
    refine integral_mono_ae (opA hu).memY hu3 ?_
    filter_upwards [ae_opA_weighted_sq_eq hu] with ξ hξ
    rw [hξ]; nlinarith [(shiftedLogWeight_cube_bounds ξ).2, sq_nonneg ‖paperFourierLp n u.toLp ξ‖]

/-- Uniform upper bound: there exists $c > 0$ such that $\|Au\|_{Y^1} \le c \|u\|_{Y^3}$ for all
$u \in D(A)$. -/
theorem exists_norm_opA_le (n : ℕ) :
    ∃ c > 0, ∀ (u : YSpace n 2) (hu : u ∈ DomA n), ‖opA hu‖ ≤ c * yNorm 3 u.toLp :=
  ⟨1, zero_lt_one, fun _ hu ↦ by rw [one_mul]; exact (norm_opA_equiv_yNorm_three hu).2⟩

/-- Domain inclusion $Y^3 \subset D(A)$: every $u \in Y^2$ with `MemY 3 u.toLp` belongs to
`DomA n`, proved via the Lax--Milgram theorem on `YSpace n 1`. -/
theorem memY_three_subset_domA {n : ℕ} {u : YSpace n 2} (hu3 : MemY 3 u.toLp) :
    u ∈ DomA n := by
  have : CompleteSpace (YSpace n 1) := YSpace.completeSpace_ySpace zero_le_one
  let u3 : YSpace n 3 := ⟨u.toLp, hu3⟩
  let c : ℝ := ((2 * Real.pi) ^ n)⁻¹
  let a : YSpace n 1 →L[ℝ] YSpace n 1 →L[ℝ] ℝ := c • innerSL ℝ
  have hcoerc : IsCoercive a := ⟨c, by positivity, fun φ ↦ by
    change c * ‖φ‖ * ‖φ‖ ≤ c * ⟪φ, φ⟫_ℝ; rw [real_inner_self_eq_norm_mul_norm, mul_assoc]⟩
  let G : StrongDual ℝ (YSpace n 1) := Complex.reCLM.comp
    ((((innerSL ℂ (logLaplacianPowThreeHalves u3)).comp logLaplacianSqrt +
      (innerSL ℂ (logLaplacianSqrt (YSpace.yIncl (by norm_num) u))).comp logLaplacianSqrt +
      (innerSL ℂ u.toLp).comp (YSpace.yToL2 zero_le_one))).restrictScalars ℝ)
  obtain ⟨y, hy, -⟩ := hcoerc.existsUnique_forall_eq G
  refine ⟨y, fun ψ ↦ ?_⟩
  have hre : ∀ φ : YSpace n 2,
      (⟪logLaplacian u, logLaplacian φ⟫_ℂ +
        ⟪logLaplacianSqrt (YSpace.yIncl (by norm_num) u),
          logLaplacianSqrt (YSpace.yIncl (by norm_num) φ)⟫_ℂ +
        ⟪u.toLp, φ.toLp⟫_ℂ).re =
      (⟪y.toLp, φ.toLp⟫_ℂ +
        ⟪logLaplacianSqrt y,
          logLaplacianSqrt (YSpace.yIncl (by norm_num) φ)⟫_ℂ).re := fun φ ↦ by
    have hψ := hy (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) φ)
    have h1 := congrArg Complex.re
      (inner_ySpace_one_eq y (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) φ))
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, YSpace.toLp_yIncl] at h1
    have ha_eq : a y (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) φ) =
        (⟪y.toLp, φ.toLp⟫_ℂ +
          ⟪logLaplacianSqrt y,
            logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) φ)⟫_ℂ).re := h1
    rw [← ha_eq, hψ]
    have h32 := inner_logLaplacianPowThreeHalves_sqrt u3 φ
    rw [show YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) u3 = u from YSpace.ext rfl] at h32
    change (⟪logLaplacian u, logLaplacian φ⟫_ℂ + _ + _).re =
      (⟪logLaplacianPowThreeHalves u3,
          logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) φ)⟫_ℂ +
        _ + ⟪u.toLp, (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) φ).toLp⟫_ℂ).re
    rw [h32, YSpace.toLp_yIncl]; rfl
  apply Complex.ext
  · exact hre ψ
  · have him := hre (Complex.I • ψ)
    simp only [map_smul, YSpace.toLp_smul_complex, inner_smul_right, Complex.add_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at him
    simp only [Complex.add_im]; linarith

/-! ### Operators `I + L`, `L^{1/2} : Y^2 → Y^1`, and `Y^1` inner-product identities -/

/-- The bounded operator $I + L : Y^2 \to L^2(\mathbb{R}^n)$ with Fourier symbol
$1 + \log(1 + |\xi|^2)$. -/
def oneAddLogLaplacian {n : ℕ} :
    YSpace n 2 →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  YSpace.yToL2 (by norm_num) + logLaplacian

@[simp, grind =]
theorem oneAddLogLaplacian_apply {n : ℕ} (f : YSpace n 2) :
    oneAddLogLaplacian f = f.toLp + logLaplacian f := by
  unfold oneAddLogLaplacian
  rfl

/-- Almost-everywhere Fourier symbol of `oneAddLogLaplacian`:
$\widehat{(I + L)f}(\xi) = (1 + \log(1+|\xi|^2))\hat{f}(\xi)$. -/
theorem coeFn_paperFourierLp_oneAddLogLaplacian {n : ℕ} (f : YSpace n 2) :
    (⇑(paperFourierLp n (oneAddLogLaplacian f)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (shiftedLogWeight ξ : ℂ) * paperFourierLp n f.toLp ξ := by
  rw [oneAddLogLaplacian_apply, map_add]
  filter_upwards [Lp.coeFn_add (paperFourierLp n f.toLp) (paperFourierLp n (logLaplacian f)),
    coeFn_paperFourierLp_logLaplacian f] with ξ ha hb
  simp only [Pi.add_apply] at ha
  rw [ha, hb, shiftedLogWeight_def, logWeight_def]
  push_cast
  ring

/-- For `u ∈ Y^4`, `(I + L) u` lies in `Y^2`. -/
theorem memY_two_oneAddLogLaplacian {n : ℕ} (u : YSpace n 4) :
    MemY 2 (oneAddLogLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u)) := by
  rw [memY_iff_memLp_weighted]
  refine (Lp.memLp (YSpace.weightedLp u)).ae_eq ?_
  filter_upwards [coeFn_paperFourierLp_oneAddLogLaplacian
      (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u),
    YSpace.coeFn_weightedLp u] with ξ h1 h2
  rw [h1, h2, YSpace.toLp_yIncl, show (2 : ℝ) / 2 = 1 by norm_num,
    show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_one, Real.rpow_two, ← mul_assoc]
  push_cast
  ring

/-- The operator $I + L$ viewed as an isometric map `Y^4 →L[ℂ] Y^2`. -/
def oneAddLogLaplacianToY2 {n : ℕ} : YSpace n 4 →L[ℂ] YSpace n 2 :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
        ⟨oneAddLogLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u),
          memY_two_oneAddLogLaplacian u⟩
       map_add' := fun u v ↦ YSpace.ext (map_add
         (oneAddLogLaplacian.comp (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4))) u v)
       map_smul' := fun c u ↦ YSpace.ext (map_smul
         (oneAddLogLaplacian.comp (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4))) c u) } :
      YSpace n 4 →ₗ[ℂ] YSpace n 2)
    1
    (fun u ↦ by
      rw [one_mul, YSpace.norm_eq_yNorm, YSpace.norm_eq_yNorm, yNorm_def, yNorm_def]
      change Real.sqrt (yNormSq 2
          (oneAddLogLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u))) ≤
        Real.sqrt (yNormSq 4 u.toLp)
      refine Real.sqrt_le_sqrt (le_of_eq ?_)
      rw [yNormSq_def, yNormSq_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_paperFourierLp_oneAddLogLaplacian
        (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u)] with ξ hξ
      have hw := shiftedLogWeight_pos ξ
      rw [hξ, YSpace.toLp_yIncl, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg hw.le, ← mul_assoc,
        show shiftedLogWeight ξ ^ (2 : ℝ) * shiftedLogWeight ξ ^ 2 =
          shiftedLogWeight ξ ^ (4 : ℝ) by
          rw [← Real.rpow_natCast (shiftedLogWeight ξ) 2, ← Real.rpow_add hw]; norm_num])

@[simp, grind =]
theorem toLp_oneAddLogLaplacianToY2 {n : ℕ} (u : YSpace n 4) :
    (oneAddLogLaplacianToY2 u).toLp =
      oneAddLogLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u) := by
  unfold oneAddLogLaplacianToY2
  rfl

/-- Left inverse `(I + L)^{-1} ((I + L) f) = f` on `Y^2`. -/
theorem invOneAddLogLaplacian_oneAddLogLaplacian {n : ℕ} (f : YSpace n 2) :
    invOneAddLogLaplacian (oneAddLogLaplacian f) = f.toLp := by
  apply (paperFourierLp n).injective; apply Lp.ext
  filter_upwards [coeFn_paperFourierLp_invOneAddLogLaplacian (oneAddLogLaplacian f),
    coeFn_paperFourierLp_oneAddLogLaplacian f] with ξ h1 h2
  rw [h1, h2, ← mul_assoc]
  have hcancel : (((shiftedLogWeight ξ)⁻¹ : ℝ) : ℂ) * (shiftedLogWeight ξ : ℂ) = 1 := by
    norm_cast; exact inv_mul_cancel₀ (shiftedLogWeight_pos ξ).ne'
  rw [hcancel, one_mul]

/-- Right inverse `(I + L) ((I + L)^{-1} g) = g` on `L²`. -/
theorem oneAddLogLaplacian_invOneAddLogLaplacianToY2 {n : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    oneAddLogLaplacian (invOneAddLogLaplacianToY2 g) = g := by
  apply (paperFourierLp n).injective; apply Lp.ext
  filter_upwards [coeFn_paperFourierLp_oneAddLogLaplacian (invOneAddLogLaplacianToY2 g),
    coeFn_paperFourierLp_invOneAddLogLaplacian g] with ξ h1 h2
  rw [h1, toLp_invOneAddLogLaplacianToY2, h2, ← mul_assoc]
  have hcancel : (shiftedLogWeight ξ : ℂ) * (((shiftedLogWeight ξ)⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast; exact mul_inv_cancel₀ (shiftedLogWeight_pos ξ).ne'
  rw [hcancel, one_mul]

/-- For `u ∈ Y^4`, `L u` lies in `Y^2`. -/
theorem memY_two_logLaplacian_of_memY_four {n : ℕ} (u : YSpace n 4) :
    MemY 2 (logLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u)) := by
  refine u.memY.mono' ((aestronglyMeasurable_shiftedLogWeight_rpow n 2).mul
    ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
  filter_upwards [coeFn_paperFourierLp_logLaplacian
    (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u)] with ξ hξ
  have hw := shiftedLogWeight_pos ξ
  have hnn : 0 ≤ shiftedLogWeight ξ ^ (2 : ℝ) *
      ‖paperFourierLp n (logLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u)) ξ‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hw.le _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn, hξ, YSpace.toLp_yIncl, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (logWeight_nonneg ξ), ← mul_assoc, Real.rpow_two]
  have hle : shiftedLogWeight ξ ^ 2 * logWeight ξ ^ 2 ≤ shiftedLogWeight ξ ^ (4 : ℝ) := by
    rw [show shiftedLogWeight ξ ^ (4 : ℝ) = shiftedLogWeight ξ ^ 2 * shiftedLogWeight ξ ^ 2 by
      rw [← Real.rpow_natCast (shiftedLogWeight ξ) 2, ← Real.rpow_add hw]; norm_num]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (logWeight_nonneg ξ) (logWeight_le_shiftedLogWeight ξ) 2) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Commutativity `(I + L)(L u) = L((I + L) u)` for `u ∈ Y^4`. -/
theorem oneAddLogLaplacian_logLaplacian_yIncl {n : ℕ} (u : YSpace n 4) :
    oneAddLogLaplacian ⟨logLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u),
        memY_two_logLaplacian_of_memY_four u⟩ =
      logLaplacian (oneAddLogLaplacianToY2 u) := by
  apply (paperFourierLp n).injective; apply Lp.ext
  filter_upwards [coeFn_paperFourierLp_oneAddLogLaplacian
      ⟨logLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u),
        memY_two_logLaplacian_of_memY_four u⟩,
    coeFn_paperFourierLp_logLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u),
    coeFn_paperFourierLp_logLaplacian (oneAddLogLaplacianToY2 u),
    coeFn_paperFourierLp_oneAddLogLaplacian
      (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u)] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, toLp_oneAddLogLaplacianToY2, h4, YSpace.toLp_yIncl]
  ring

/-- Cancellation `(I + L)^{-1} (L (I + L) u) = L u` for `u ∈ Y^4`. -/
theorem invOneAddLogLaplacian_logLaplacian_oneAdd {n : ℕ} (u : YSpace n 4) :
    invOneAddLogLaplacian (logLaplacian (oneAddLogLaplacianToY2 u)) =
      logLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) u) := by
  rw [← oneAddLogLaplacian_logLaplacian_yIncl u, invOneAddLogLaplacian_oneAddLogLaplacian]

/-- For `u ∈ Y^2`, `L^{1/2} u` belongs to `Y^1`. -/
theorem memY_one_logLaplacianSqrt_of_memY_two {n : ℕ} (u : YSpace n 2) :
    MemY 1 (logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u)) := by
  refine u.memY.mono' ((aestronglyMeasurable_shiftedLogWeight_rpow n 1).mul
    ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
  filter_upwards [coeFn_paperFourierLp_logLaplacianSqrt
    (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u)] with ξ hξ
  have hw := shiftedLogWeight_pos ξ
  have hnn : 0 ≤ shiftedLogWeight ξ ^ (1 : ℝ) *
      ‖paperFourierLp n (logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u)) ξ‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hw.le _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn, hξ, YSpace.toLp_yIncl, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (logWeight_nonneg ξ), ← mul_assoc,
    Real.rpow_one, Real.rpow_two]
  have hle : shiftedLogWeight ξ * logWeight ξ ≤ shiftedLogWeight ξ ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (logWeight_le_shiftedLogWeight ξ) hw.le
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- The square-root operator $L^{1/2}$ viewed as a bounded linear map `Y^2 →L[ℂ] Y^1`. -/
def logLaplacianSqrtToY1 {n : ℕ} : YSpace n 2 →L[ℂ] YSpace n 1 :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
        ⟨logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u),
          memY_one_logLaplacianSqrt_of_memY_two u⟩
       map_add' := fun u v ↦ YSpace.ext (map_add
         (logLaplacianSqrt.comp (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2))) u v)
       map_smul' := fun c u ↦ YSpace.ext (map_smul
         (logLaplacianSqrt.comp (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2))) c u) } :
      YSpace n 2 →ₗ[ℂ] YSpace n 1)
    1
    (fun u ↦ by
      rw [one_mul, YSpace.norm_eq_yNorm, YSpace.norm_eq_yNorm, yNorm_def, yNorm_def]
      change Real.sqrt (yNormSq 1
          (logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u))) ≤
        Real.sqrt (yNormSq 2 u.toLp)
      refine Real.sqrt_le_sqrt (integral_mono_ae
        (memY_one_logLaplacianSqrt_of_memY_two u) u.memY ?_)
      filter_upwards [coeFn_paperFourierLp_logLaplacianSqrt
        (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u)] with ξ hξ
      have hw := shiftedLogWeight_pos ξ
      rw [hξ, YSpace.toLp_yIncl, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (logWeight_nonneg ξ), ← mul_assoc,
        Real.rpow_one, Real.rpow_two]
      have hle : shiftedLogWeight ξ * logWeight ξ ≤ shiftedLogWeight ξ ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (logWeight_le_shiftedLogWeight ξ) hw.le
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _))

@[simp, grind =]
theorem toLp_logLaplacianSqrtToY1 {n : ℕ} (u : YSpace n 2) :
    (logLaplacianSqrtToY1 u).toLp =
      logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u) := by
  unfold logLaplacianSqrtToY1
  rfl

/-- Composition `L^{1/2} (L^{1/2} u) = L u` for `u ∈ Y^2`. -/
theorem logLaplacianSqrt_logLaplacianSqrtToY1 {n : ℕ} (u : YSpace n 2) :
    logLaplacianSqrt (logLaplacianSqrtToY1 u) = logLaplacian u := by
  apply (paperFourierLp n).injective; apply Lp.ext
  filter_upwards [coeFn_paperFourierLp_logLaplacianSqrt (logLaplacianSqrtToY1 u),
    coeFn_paperFourierLp_logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u),
    coeFn_paperFourierLp_logLaplacian u] with ξ h1 h2 h3
  rw [h1, toLp_logLaplacianSqrtToY1, h2, YSpace.toLp_yIncl, h3, ← mul_assoc]
  have hsq : (Real.sqrt (logWeight ξ) : ℂ) * (Real.sqrt (logWeight ξ) : ℂ) =
      (logWeight ξ : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (logWeight_nonneg ξ)
  rw [hsq]

/-- Scaled `Y^1` squared-norm identity:
`(2π)^{-n} ‖v‖_{Y^1}² = ‖v‖_{L²}² + ‖L^{1/2} v‖_{L²}²`. -/
theorem inv_two_pi_pow_mul_norm_sq_ySpace_one {n : ℕ} (v : YSpace n 1) :
    ((2 * Real.pi) ^ n)⁻¹ * ‖v‖ ^ 2 = ‖v.toLp‖ ^ 2 + ‖logLaplacianSqrt v‖ ^ 2 := by
  have h1 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  have h2 : (⟪v.toLp, v.toLp⟫_ℂ).re = ‖v.toLp‖ ^ 2 := by
    simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) v.toLp).symm
  have h3 : (⟪logLaplacianSqrt v, logLaplacianSqrt v⟫_ℂ).re = ‖logLaplacianSqrt v‖ ^ 2 := by
    simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) (logLaplacianSqrt v)).symm
  have h := congrArg Complex.re (inner_ySpace_one_eq v v)
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.add_re, h1, h2, h3] at h
  exact h

/-- Scaled `Y^1` squared-norm identity on `L^{1/2} u` for `u ∈ Y^2`:
`(2π)^{-n} ‖L^{1/2} u‖_{Y^1}² = ‖L^{1/2} u‖_{L²}² + ‖L u‖_{L²}²`. -/
theorem inv_two_pi_pow_mul_norm_sq_logLaplacianSqrtToY1 {n : ℕ} (u : YSpace n 2) :
    ((2 * Real.pi) ^ n)⁻¹ * ‖logLaplacianSqrtToY1 u‖ ^ 2 =
      ‖logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u)‖ ^ 2 +
        ‖logLaplacian u‖ ^ 2 := by
  rw [inv_two_pi_pow_mul_norm_sq_ySpace_one (logLaplacianSqrtToY1 u),
    toLp_logLaplacianSqrtToY1, logLaplacianSqrt_logLaplacianSqrtToY1 u]

/-- Key `Y^1` inner-product dissipation identity for `u, v ∈ Y^2` and `w ∈ Y^1` satisfying
`w = -L u - (I + L)^{-1} v`:
`(2π)^{-n} (⟪v, w⟫_{Y^1,ℝ} + ⟪L^{1/2} u, L^{1/2} v⟫_{Y^1,ℝ}) = -‖v‖_{L²}²`. -/
theorem inner_ySpace_one_add_logLaplacianSqrtToY1_of_eq {n : ℕ}
    (u v : YSpace n 2) {w : YSpace n 1}
    (hw : w.toLp = -logLaplacian u - invOneAddLogLaplacian v.toLp) :
    ((2 * Real.pi) ^ n)⁻¹ *
        (⟪YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) v, w⟫_ℝ +
          ⟪logLaplacianSqrtToY1 u, logLaplacianSqrtToY1 v⟫_ℝ) =
      -‖v.toLp‖ ^ 2 := by
  have hpi : (((2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  have hint1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((shiftedLogWeight ξ ^ (1 : ℝ) : ℝ) : ℂ) *
        starRingEnd ℂ (paperFourierLp n (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) v).toLp ξ) *
        paperFourierLp n w.toLp ξ) := by
    refine (L2.integrable_inner (𝕜 := ℂ)
      (YSpace.weightedLp (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) v))
      (YSpace.weightedLp w)).congr ?_
    filter_upwards [YSpace.coeFn_weightedLp (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) v),
      YSpace.coeFn_weightedLp w] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hsq : ((shiftedLogWeight ξ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        ((shiftedLogWeight ξ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) =
        ((shiftedLogWeight ξ ^ (1 : ℝ) : ℝ) : ℂ) := by
      norm_cast
      rw [← Real.rpow_add (shiftedLogWeight_pos ξ), add_halves]
      simp only [Real.rpow_one, pow_one]
    linear_combination (starRingEnd ℂ
      (paperFourierLp n (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) v).toLp ξ) *
      paperFourierLp n w.toLp ξ) * hsq
  have hint2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((shiftedLogWeight ξ ^ (1 : ℝ) : ℝ) : ℂ) *
        starRingEnd ℂ (paperFourierLp n (logLaplacianSqrtToY1 v).toLp ξ) *
        paperFourierLp n (logLaplacianSqrtToY1 u).toLp ξ) := by
    refine (L2.integrable_inner (𝕜 := ℂ)
      (YSpace.weightedLp (logLaplacianSqrtToY1 v))
      (YSpace.weightedLp (logLaplacianSqrtToY1 u))).congr ?_
    filter_upwards [YSpace.coeFn_weightedLp (logLaplacianSqrtToY1 v),
      YSpace.coeFn_weightedLp (logLaplacianSqrtToY1 u)] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hsq : ((shiftedLogWeight ξ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        ((shiftedLogWeight ξ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) =
        ((shiftedLogWeight ξ ^ (1 : ℝ) : ℝ) : ℂ) := by
      norm_cast
      rw [← Real.rpow_add (shiftedLogWeight_pos ξ), add_halves]
      simp only [Real.rpow_one, pow_one]
    linear_combination (starRingEnd ℂ (paperFourierLp n (logLaplacianSqrtToY1 v).toLp ξ) *
      paperFourierLp n (logLaplacianSqrtToY1 u).toLp ξ) * hsq
  have hcw : (⇑(paperFourierLp n w.toLp) : _ → ℂ) =ᵐ[volume] fun ξ ↦
      -(logWeight ξ : ℂ) * paperFourierLp n u.toLp ξ -
        (((shiftedLogWeight ξ)⁻¹ : ℝ) : ℂ) * paperFourierLp n v.toLp ξ := by
    rw [hw, map_sub, map_neg]
    filter_upwards [Lp.coeFn_sub (-paperFourierLp n (logLaplacian u))
        (paperFourierLp n (invOneAddLogLaplacian v.toLp)),
      Lp.coeFn_neg (paperFourierLp n (logLaplacian u)),
      coeFn_paperFourierLp_logLaplacian u,
      coeFn_paperFourierLp_invOneAddLogLaplacian v.toLp] with ξ ha hb hc hd
    simp only [Pi.sub_apply, Pi.neg_apply] at ha hb
    rw [ha, hb, hc, hd]
    ring
  have hsum_int : ∫ ξ : EuclideanSpace ℝ (Fin n),
      (((shiftedLogWeight ξ ^ (1 : ℝ) : ℝ) : ℂ) *
          starRingEnd ℂ (paperFourierLp n (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) v).toLp ξ) *
          paperFourierLp n w.toLp ξ +
        ((shiftedLogWeight ξ ^ (1 : ℝ) : ℝ) : ℂ) *
          starRingEnd ℂ (paperFourierLp n (logLaplacianSqrtToY1 v).toLp ξ) *
          paperFourierLp n (logLaplacianSqrtToY1 u).toLp ξ) =
      -(((((2 * Real.pi) ^ n : ℝ) : ℂ) * ((‖v.toLp‖ ^ 2 : ℝ) : ℂ))) := by
    have hcongr : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((shiftedLogWeight ξ ^ (1 : ℝ) : ℝ) : ℂ) *
            starRingEnd ℂ
              (paperFourierLp n (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) v).toLp ξ) *
            paperFourierLp n w.toLp ξ +
          ((shiftedLogWeight ξ ^ (1 : ℝ) : ℝ) : ℂ) *
            starRingEnd ℂ (paperFourierLp n (logLaplacianSqrtToY1 v).toLp ξ) *
            paperFourierLp n (logLaplacianSqrtToY1 u).toLp ξ) =ᵐ[volume]
        fun ξ ↦ -((‖paperFourierLp n v.toLp ξ‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [hcw,
        coeFn_paperFourierLp_logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) v),
        coeFn_paperFourierLp_logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u)]
        with ξ hwξ hvL huL
      rw [Real.rpow_one, YSpace.toLp_yIncl, toLp_logLaplacianSqrtToY1,
        toLp_logLaplacianSqrtToY1, hwξ, hvL, huL, YSpace.toLp_yIncl, YSpace.toLp_yIncl, map_mul,
        Complex.conj_ofReal]
      have hsw : (shiftedLogWeight ξ : ℂ) * (((shiftedLogWeight ξ)⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast; exact mul_inv_cancel₀ (shiftedLogWeight_pos ξ).ne'
      have hsqL : (Real.sqrt (logWeight ξ) : ℂ) * (Real.sqrt (logWeight ξ) : ℂ) =
          (logWeight ξ : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (logWeight_nonneg ξ)
      have hv_conj : starRingEnd ℂ (paperFourierLp n v.toLp ξ) * paperFourierLp n v.toLp ξ =
          ((‖paperFourierLp n v.toLp ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
      calc
        (shiftedLogWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n v.toLp ξ) *
              (-(logWeight ξ : ℂ) * paperFourierLp n u.toLp ξ -
                (((shiftedLogWeight ξ)⁻¹ : ℝ) : ℂ) * paperFourierLp n v.toLp ξ) +
            (shiftedLogWeight ξ : ℂ) *
              ((Real.sqrt (logWeight ξ) : ℂ) * starRingEnd ℂ (paperFourierLp n v.toLp ξ)) *
              ((Real.sqrt (logWeight ξ) : ℂ) * paperFourierLp n u.toLp ξ)
          = ((shiftedLogWeight ξ : ℂ) * (((shiftedLogWeight ξ)⁻¹ : ℝ) : ℂ)) *
                (-(starRingEnd ℂ (paperFourierLp n v.toLp ξ) * paperFourierLp n v.toLp ξ)) +
              (shiftedLogWeight ξ : ℂ) *
                ((Real.sqrt (logWeight ξ) : ℂ) * (Real.sqrt (logWeight ξ) : ℂ) -
                  (logWeight ξ : ℂ)) *
                (starRingEnd ℂ (paperFourierLp n v.toLp ξ) * paperFourierLp n u.toLp ξ) := by ring
        _ = -((‖paperFourierLp n v.toLp ξ‖ ^ 2 : ℝ) : ℂ) := by
              simp only [hsw, hsqL, sub_self, mul_zero, zero_mul, add_zero, one_mul, hv_conj]
    have hofReal : (∫ ξ : EuclideanSpace ℝ (Fin n),
        ((‖paperFourierLp n v.toLp ξ‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourierLp n v.toLp ξ‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (μ := volume)
    rw [integral_congr_ae hcongr, integral_neg, hofReal, integral_norm_sq_paperFourierLp]
    push_cast
    ring
  have hc_eq : (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ *
      (⟪YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) v, w⟫_ℂ +
        ⟪logLaplacianSqrtToY1 v, logLaplacianSqrtToY1 u⟫_ℂ) = -((‖v.toLp‖ ^ 2 : ℝ) : ℂ) := by
    rw [YSpace.inner_eq_integral, YSpace.inner_eq_integral, ← integral_add hint1 hint2, hsum_int]
    simp only [mul_neg, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  have hre := congrArg Complex.re hc_eq
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re] at hre
  change ((2 * Real.pi) ^ n)⁻¹ *
      (⟪YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) v, w⟫_ℝ +
        ⟪logLaplacianSqrtToY1 v, logLaplacianSqrtToY1 u⟫_ℝ) = -‖v.toLp‖ ^ 2 at hre
  rwa [real_inner_comm (logLaplacianSqrtToY1 u) (logLaplacianSqrtToY1 v)] at hre

end Papers.arxiv_2104_08468
