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

public import «Papers».arxiv_2104_08468.FunctionSpaces
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Logarithmic Sobolev Spaces `Y^δ` and Logarithmic-Laplacian Operators

Hilbert spaces `YSpace n δ` ($Y^\delta$), Sobolev embedding chains (`main.tex:110–112, 194`) via
Mathlib's `BesselPotentialSpace` (`H^{s}(E)`), combined initial-data norm `initialDataNorm`
($I_{0,l}$), and the logarithmic-Laplacian operators $L$, $L^{1/2}$, $L^{3/2}$, $I + L$, and
$(I+L)^{-1}$ on `EuclideanSpace ℝ (Fin n)` (`arXiv:2104.08468`).

## Main declarations

- **Logarithmic Sobolev spaces & embeddings**: `MemY`, `yNormSq`, `yNorm`, `YSpace`,
  `YSpace.weightedLp`, `YSpace.yWeightedMap`, `YSpace.yWeightedEquiv`,
  `YSpace.completeSpace_ySpace`, `YSpace.yIncl`, `YSpace.yToL2`, `YSpace.denseRange_yIncl`,
  `besselToL2`, `besselPotentialToYSpace`, `sobolevInclusion_memY`, `besselPotentialToYSpaceOne`,
  `sobolev_ySpaceOne_l2_embeddings`, `initialDataNorm`.
- **Operators**: `yWeightedMultiplierCLM`, `logLaplacian`, `logLaplacianSqrt`,
  `logLaplacianPowThreeHalves`, `invOneAddLogLaplacian`, `invOneAddLogLaplacianToY2`,
  `inner_logLaplacianSqrt`, `inner_logLaplacian`, `inner_logLaplacianPowThreeHalves_sqrt`,
  `inner_ySpace_one_eq`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Operator $L$, $L^{1/2}$, graph norm, and continuous embedding chain
    $H^s(\mathbb{R}^n) \hookrightarrow D(L^{1/2}) \hookrightarrow L^2(\mathbb{R}^n)$ for $s > 0$
    (Section 1, lines 91–116): `logLaplacian`, `logLaplacianSqrt`, `inner_ySpace_one_eq`,
    `besselPotentialToYSpaceOne`, `sobolev_ySpaceOne_l2_embeddings`.
  - Spaces $Y^\delta$, Remark 1.1 ($H^\delta \subset Y^\delta \subset L^2$ for $\delta \ge 0$), and
    $I_{0,l}$ (Section 1, lines 189–200): `MemY`, `yNorm`, `YSpace`, `besselPotentialToYSpace`,
    `sobolevInclusion_memY`, `initialDataNorm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set TemperedDistribution Topology
open scoped BesselPotentialSpace ENNReal FourierTransform InnerProductSpace RealInnerProductSpace
  SchwartzMap

namespace Papers.arxiv_2104_08468

/-! ### Logarithmic Sobolev spaces `Y^δ` -/

/-- Membership in the logarithmic Sobolev space $Y^\delta$ (`main.tex:190`):
$\int_{\mathbb{R}^n} (1 + \log(1 + |\xi|^2))^\delta |\hat{f}(\xi)|^2\,d\xi < \infty$. -/
def MemY {n : ℕ} (δ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
    shiftedLogWeight ξ ^ δ * ‖paperFourierLp n f ξ‖ ^ 2)

/-- Squared `Y^δ` norm
$\int_{\mathbb{R}^n} (1 + \log(1 + |\xi|^2))^\delta |\hat{f}(\xi)|^2\,d\xi$. -/
def yNormSq {n : ℕ} (δ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin n), shiftedLogWeight ξ ^ δ * ‖paperFourierLp n f ξ‖ ^ 2

/-- `Y^δ` norm
$\left(\int (1 + \log(1 + |\xi|^2))^\delta |\hat{f}(\xi)|^2\,d\xi\right)^{1/2}$. -/
def yNorm {n : ℕ} (δ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  Real.sqrt (yNormSq δ f)

/-- Definitional unfolding of `yNormSq`. -/
theorem yNormSq_def {n : ℕ} (δ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    yNormSq δ f =
      ∫ ξ : EuclideanSpace ℝ (Fin n), shiftedLogWeight ξ ^ δ * ‖paperFourierLp n f ξ‖ ^ 2 :=
  rfl

/-- Definitional unfolding of `yNorm`. -/
theorem yNorm_def {n : ℕ} (δ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    yNorm δ f = Real.sqrt (yNormSq δ f) :=
  rfl

/-- `yNormSq δ f` is nonnegative. -/
theorem yNormSq_nonneg {n : ℕ} (δ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : 0 ≤ yNormSq δ f :=
  integral_nonneg fun ξ ↦ mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le δ) (sq_nonneg _)

/-- `yNorm δ f` is nonnegative. -/
theorem yNorm_nonneg {n : ℕ} (δ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : 0 ≤ yNorm δ f :=
  Real.sqrt_nonneg _

/-- `(yNorm δ f) ^ 2 = yNormSq δ f`. -/
@[simp, grind =]
theorem yNorm_sq {n : ℕ} (δ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    yNorm δ f ^ 2 = yNormSq δ f :=
  Real.sq_sqrt (yNormSq_nonneg δ f)

/-- Every `L²` function belongs to `Y^0`. -/
theorem memY_zero {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : MemY 0 f := by
  simpa [MemY] using integrable_norm_sq_lp (paperFourierLp n f)

/-- `yNormSq 0 f = (2π)^n * ‖f‖ ^ 2`. -/
theorem yNormSq_zero_eq {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    yNormSq 0 f = (2 * Real.pi) ^ n * ‖f‖ ^ 2 := by
  simpa [yNormSq] using integral_norm_sq_paperFourierLp f

/-- Monotonicity of `MemY`: if `δ₁ ≤ δ₂` and `f ∈ Y^{δ₂}`, then `f ∈ Y^{δ₁}`. -/
theorem memY_mono {n : ℕ} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hf : MemY δ₂ f) :
    MemY δ₁ f := by
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ shiftedLogWeight ξ ^ δ₁ * ‖paperFourierLp n f ξ‖ ^ 2) volume :=
    ((Continuous.rpow_const (continuous_shiftedLogWeight n) fun ξ ↦
      Or.inl (shiftedLogWeight_pos ξ).ne').aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable (paperFourierLp n f)).norm.pow 2)
  refine hf.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
  have hnn : 0 ≤ shiftedLogWeight ξ ^ δ₁ * ‖paperFourierLp n f ξ‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_shiftedLogWeight ξ) h) (sq_nonneg _)

/-- Monotonicity of `yNormSq`: if `δ₁ ≤ δ₂` and `f ∈ Y^{δ₂}`, then
`yNormSq δ₁ f ≤ yNormSq δ₂ f`. -/
theorem yNormSq_mono {n : ℕ} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hf : MemY δ₂ f) :
    yNormSq δ₁ f ≤ yNormSq δ₂ f := by
  refine integral_mono (memY_mono h hf) hf fun ξ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_shiftedLogWeight ξ) h) (sq_nonneg _)

/-- For `0 ≤ δ` and `f ∈ Y^δ`, `(2π)^n * ‖f‖ ^ 2 ≤ yNormSq δ f`. -/
theorem two_pi_pow_mul_norm_sq_le_yNormSq {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hf : MemY δ f) :
    (2 * Real.pi) ^ n * ‖f‖ ^ 2 ≤ yNormSq δ f := by
  rw [← yNormSq_zero_eq]
  exact yNormSq_mono hδ hf

/-- `MemY δ f` is equivalent to `MemLp (fun ξ ↦ (shiftedLogWeight ξ ^ (δ / 2) : ℂ) * f̂ ξ) 2`. -/
theorem memY_iff_memLp_weighted {n : ℕ} {δ : ℝ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} :
    MemY δ f ↔
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) * paperFourierLp n f ξ) 2 volume := by
  have hw_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Continuous.rpow_const (continuous_shiftedLogWeight n) fun ξ ↦
        Or.inl (shiftedLogWeight_pos ξ).ne')
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) * paperFourierLp n f ξ) volume :=
    hw_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hfun : (fun ξ ↦ ‖((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) * paperFourierLp n f ξ‖ ^ 2) =
      fun ξ ↦ shiftedLogWeight ξ ^ δ * ‖paperFourierLp n f ξ‖ ^ 2 := by
    ext ξ
    have hw_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
    rw [norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le _),
      ← Real.rpow_natCast (shiftedLogWeight ξ ^ (δ / 2)) 2, ← Real.rpow_mul hw_pos.le]
    have hexp : δ / 2 * (2 : ℕ) = δ := by norm_num
    rw [hexp]
  rw [memLp_two_iff_integrable_sq_norm hmeas, hfun, MemY]

/-- `0 ∈ Y^δ`. -/
theorem memY_zero_fun {n : ℕ} (δ : ℝ) :
    MemY δ (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
  rw [memY_iff_memLp_weighted]
  refine (MemLp.zero (p := 2) (μ := volume)).ae_eq ?_
  filter_upwards [show (⇑(paperFourierLp n 0) : _ → ℂ) =ᵐ[volume] 0 from by
    simpa only [map_zero] using Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))]
    with ξ hξ
  simp

/-- `Y^δ` is closed under addition. -/
theorem memY_add {n : ℕ} {δ : ℝ}
    {f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : MemY δ f) (hg : MemY δ g) : MemY δ (f + g) := by
  rw [memY_iff_memLp_weighted] at hf hg ⊢
  refine (hf.add hg).ae_eq ?_
  filter_upwards [show (⇑(paperFourierLp n (f + g)) : _ → ℂ) =ᵐ[volume]
      fun ξ ↦ paperFourierLp n f ξ + paperFourierLp n g ξ from by
    rw [map_add]; exact Lp.coeFn_add _ _] with ξ hξ
  simp only [Pi.add_apply, hξ, mul_add]

/-- `Y^δ` is closed under complex scalar multiplication. -/
theorem memY_smul {n : ℕ} {δ : ℝ} (c : ℂ)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : MemY δ f) : MemY δ (c • f) := by
  rw [memY_iff_memLp_weighted] at hf ⊢
  refine (hf.const_mul c).ae_eq ?_
  filter_upwards [show (⇑(paperFourierLp n (c • f)) : _ → ℂ) =ᵐ[volume]
      fun ξ ↦ c * paperFourierLp n f ξ from by
    rw [map_smul]; exact Lp.coeFn_smul c _] with ξ hξ
  simp only [hξ]
  ring

/-- `Y^δ` is closed under negation. -/
theorem memY_neg {n : ℕ} {δ : ℝ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : MemY δ f) : MemY δ (-f) := by
  simpa using memY_smul (-1 : ℂ) hf

/-- `Y^δ` is closed under subtraction. -/
theorem memY_sub {n : ℕ} {δ : ℝ}
    {f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : MemY δ f) (hg : MemY δ g) : MemY δ (f - g) := by
  rw [sub_eq_add_neg]
  exact memY_add hf (memY_neg hg)

/-- The logarithmic Sobolev space $Y^\delta$ on `EuclideanSpace ℝ (Fin n)`, realized as a
complex Hilbert space with norm `yNorm δ`. -/
@[ext]
structure YSpace (n : ℕ) (δ : ℝ) where
  /-- Underlying `L²(ℝⁿ, ℂ)` element. -/
  toLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
  /-- Weighted frequency integrability `MemY δ toLp`. -/
  memY : MemY δ toLp

namespace YSpace

/-- Weighted frequency representation `YSpace n δ → Lp ℂ 2 volume` sending `f` to
`ξ ↦ (1 + log(1 + ‖ξ‖²))^{δ/2} f̂(ξ)`. -/
def weightedLp {n : ℕ} {δ : ℝ} (f : YSpace n δ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memY_iff_memLp_weighted.1 f.memY).toLp _

/-- Almost-everywhere evaluation of `weightedLp`. -/
theorem coeFn_weightedLp {n : ℕ} {δ : ℝ} (f : YSpace n δ) :
    (⇑(weightedLp f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) * paperFourierLp n f.toLp ξ :=
  MemLp.coeFn_toLp _

/-- `weightedLp` is injective for every real `δ`. -/
theorem weightedLp_injective {n : ℕ} {δ : ℝ} :
    Function.Injective (weightedLp (n := n) (δ := δ)) := by
  intro f g hfg
  apply YSpace.ext
  apply (paperFourierLp n).injective
  apply Lp.ext
  have hae : (⇑(weightedLp f) : _ → ℂ) =ᵐ[volume] (⇑(weightedLp g) : _ → ℂ) := by
    rw [hfg]
  filter_upwards [coeFn_weightedLp f, coeFn_weightedLp g, hae] with ξ hf hg heq
  have h1 : ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) * paperFourierLp n f.toLp ξ =
      ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) * paperFourierLp n g.toLp ξ := by
    rw [← hf, ← hg, heq]
  have hw_ne : ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (shiftedLogWeight_pos ξ) _).ne'
  exact mul_left_cancel₀ hw_ne h1

/-- Norm of `weightedLp f` in `L²` equals `yNorm δ f.toLp`. -/
theorem norm_weightedLp_eq_yNorm {n : ℕ} {δ : ℝ} (f : YSpace n δ) :
    ‖weightedLp f‖ = yNorm δ f.toLp := by
  rw [yNorm_def]
  have hsq : ‖weightedLp f‖ ^ 2 = yNormSq δ f.toLp := by
    rw [← integral_norm_sq_eq_norm_sq, yNormSq_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weightedLp f] with ξ hξ
    have hw_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
    rw [hξ, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le _),
      ← Real.rpow_natCast (shiftedLogWeight ξ ^ (δ / 2)) 2, ← Real.rpow_mul hw_pos.le]
    have hexp : δ / 2 * (2 : ℕ) = δ := by norm_num
    rw [hexp]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- `AddCommGroup` structure on `YSpace n δ`. -/
instance instAddCommGroup {n : ℕ} {δ : ℝ} : AddCommGroup (YSpace n δ) where
  zero := ⟨0, memY_zero_fun δ⟩
  add f g := ⟨f.toLp + g.toLp, memY_add f.memY g.memY⟩
  neg f := ⟨-f.toLp, memY_neg f.memY⟩
  sub f g := ⟨f.toLp - g.toLp, memY_sub f.memY g.memY⟩
  nsmul k f := ⟨k • f.toLp, by
    rw [← Nat.cast_smul_eq_nsmul ℂ k f.toLp]
    exact memY_smul (k : ℂ) f.memY⟩
  zsmul z f := ⟨z • f.toLp, by
    rw [← Int.cast_smul_eq_zsmul ℂ z f.toLp]
    exact memY_smul (z : ℂ) f.memY⟩
  nsmul_zero f := YSpace.ext (zero_nsmul f.toLp)
  nsmul_succ k f := YSpace.ext (succ_nsmul f.toLp k)
  zsmul_zero' f := YSpace.ext (SubNegMonoid.zsmul_zero' f.toLp)
  zsmul_succ' k f := YSpace.ext (SubNegMonoid.zsmul_succ' k f.toLp)
  zsmul_neg' k f := YSpace.ext (SubNegMonoid.zsmul_neg' k f.toLp)
  add_assoc f g h := YSpace.ext (add_assoc f.toLp g.toLp h.toLp)
  zero_add f := YSpace.ext (zero_add f.toLp)
  add_zero f := YSpace.ext (add_zero f.toLp)
  add_comm f g := YSpace.ext (add_comm f.toLp g.toLp)
  sub_eq_add_neg f g := YSpace.ext (sub_eq_add_neg f.toLp g.toLp)
  neg_add_cancel f := YSpace.ext (neg_add_cancel f.toLp)

/-- `Module ℂ` structure on `YSpace n δ`. -/
instance instModuleComplex {n : ℕ} {δ : ℝ} : Module ℂ (YSpace n δ) where
  smul c f := ⟨c • f.toLp, memY_smul c f.memY⟩
  one_smul f := YSpace.ext (one_smul ℂ f.toLp)
  mul_smul c d f := YSpace.ext (mul_smul c d f.toLp)
  smul_zero c := YSpace.ext (smul_zero c)
  smul_add c f g := YSpace.ext (smul_add c f.toLp g.toLp)
  add_smul c d f := YSpace.ext (add_smul c d f.toLp)
  zero_smul f := YSpace.ext (zero_smul ℂ f.toLp)

@[simp, grind =] theorem toLp_zero {n : ℕ} {δ : ℝ} : (0 : YSpace n δ).toLp = 0 := rfl
@[simp, grind =] theorem toLp_add {n : ℕ} {δ : ℝ} (f g : YSpace n δ) :
    (f + g).toLp = f.toLp + g.toLp := rfl
@[simp, grind =] theorem toLp_neg {n : ℕ} {δ : ℝ} (f : YSpace n δ) : (-f).toLp = -f.toLp := rfl
@[simp, grind =] theorem toLp_sub {n : ℕ} {δ : ℝ} (f g : YSpace n δ) :
    (f - g).toLp = f.toLp - g.toLp := rfl
@[simp, grind =] theorem toLp_smul_complex {n : ℕ} {δ : ℝ} (c : ℂ) (f : YSpace n δ) :
    (c • f).toLp = c • f.toLp := rfl

/-- `weightedLp` preserves `0`. -/
@[simp, grind =]
theorem weightedLp_zero {n : ℕ} {δ : ℝ} : weightedLp (0 : YSpace n δ) = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_weightedLp (0 : YSpace n δ),
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))] with ξ h1 h2
  rw [h1, h2, toLp_zero, map_zero]
  exact mul_eq_zero_of_right _ (by simp)

/-- `weightedLp` preserves addition. -/
@[simp, grind =]
theorem weightedLp_add {n : ℕ} {δ : ℝ} (f g : YSpace n δ) :
    weightedLp (f + g) = weightedLp f + weightedLp g := by
  apply Lp.ext
  filter_upwards [coeFn_weightedLp (f + g), coeFn_weightedLp f, coeFn_weightedLp g,
    Lp.coeFn_add (weightedLp f) (weightedLp g),
    show (⇑(paperFourierLp n (f.toLp + g.toLp)) : _ → ℂ) =ᵐ[volume]
        fun ξ ↦ paperFourierLp n f.toLp ξ + paperFourierLp n g.toLp ξ from by
      rw [map_add]; exact Lp.coeFn_add _ _] with ξ h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 ⊢
  rw [h1, toLp_add, h5, h4, h2, h3, mul_add]

/-- `weightedLp` preserves subtraction. -/
@[simp, grind =]
theorem weightedLp_sub {n : ℕ} {δ : ℝ} (f g : YSpace n δ) :
    weightedLp (f - g) = weightedLp f - weightedLp g := by
  apply Lp.ext
  filter_upwards [coeFn_weightedLp (f - g), coeFn_weightedLp f, coeFn_weightedLp g,
    Lp.coeFn_sub (weightedLp f) (weightedLp g),
    show (⇑(paperFourierLp n (f.toLp - g.toLp)) : _ → ℂ) =ᵐ[volume]
        fun ξ ↦ paperFourierLp n f.toLp ξ - paperFourierLp n g.toLp ξ from by
      rw [map_sub]; exact Lp.coeFn_sub _ _] with ξ h1 h2 h3 h4 h5
  simp only [Pi.sub_apply] at h4 ⊢
  rw [h1, toLp_sub, h5, h4, h2, h3, mul_sub]

/-- `weightedLp` preserves complex scalar multiplication. -/
@[simp, grind =]
theorem weightedLp_smul {n : ℕ} {δ : ℝ} (c : ℂ) (f : YSpace n δ) :
    weightedLp (c • f) = c • weightedLp f := by
  apply Lp.ext
  filter_upwards [coeFn_weightedLp (c • f), coeFn_weightedLp f,
    Lp.coeFn_smul c (weightedLp f),
    show (⇑(paperFourierLp n (c • f.toLp)) : _ → ℂ) =ᵐ[volume]
        fun ξ ↦ c * paperFourierLp n f.toLp ξ from by
      rw [map_smul]; exact Lp.coeFn_smul c _] with ξ h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h3 ⊢
  rw [h1, toLp_smul_complex, h4, h3, h2]
  ring

/-- `NormedAddCommGroup` structure on `YSpace n δ`, pulled back along `weightedLp`. -/
instance instNormedAddCommGroup {n : ℕ} {δ : ℝ} : NormedAddCommGroup (YSpace n δ) where
  norm f := ‖weightedLp f‖
  dist f g := ‖weightedLp f - weightedLp g‖
  dist_self f := by simp
  dist_comm f g := norm_sub_rev _ _
  dist_triangle f g h := norm_sub_le_norm_sub_add_norm_sub _ _ _
  eq_of_dist_eq_zero {f g} h := weightedLp_injective (sub_eq_zero.1 (norm_eq_zero.1 h))
  dist_eq f g := by
    change ‖weightedLp f - weightedLp g‖ = ‖weightedLp (-f + g)‖
    rw [neg_add_eq_sub, weightedLp_sub, norm_sub_rev]

/-- `NormedSpace ℂ` structure on `YSpace n δ`. -/
instance instNormedSpaceComplex {n : ℕ} {δ : ℝ} : NormedSpace ℂ (YSpace n δ) where
  norm_smul_le c f := by
    change ‖weightedLp (c • f)‖ ≤ ‖c‖ * ‖weightedLp f‖
    rw [weightedLp_smul, norm_smul]

/-- `NormedSpace ℝ` structure on `YSpace n δ` via restriction of scalars from `ℂ`. -/
instance instNormedSpaceReal {n : ℕ} {δ : ℝ} : NormedSpace ℝ (YSpace n δ) :=
  NormedSpace.restrictScalars ℝ ℂ (YSpace n δ)

/-- `InnerProductSpace ℂ` structure on `YSpace n δ`, pulled back along `weightedLp`. -/
instance instInnerProductSpaceComplex {n : ℕ} {δ : ℝ} : InnerProductSpace ℂ (YSpace n δ) where
  inner f g := ⟪weightedLp f, weightedLp g⟫_ℂ
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (𝕜 := ℂ) (weightedLp f)
  conj_inner_symm f g := inner_conj_symm (weightedLp f) (weightedLp g)
  add_left f g h := by
    change ⟪weightedLp (f + g), weightedLp h⟫_ℂ =
      ⟪weightedLp f, weightedLp h⟫_ℂ + ⟪weightedLp g, weightedLp h⟫_ℂ
    rw [weightedLp_add, inner_add_left]
  smul_left f g c := by
    change ⟪weightedLp (c • f), weightedLp g⟫_ℂ =
      starRingEnd ℂ c * ⟪weightedLp f, weightedLp g⟫_ℂ
    rw [weightedLp_smul, inner_smul_left]

/-- The `YSpace n δ` norm equals `yNorm δ f.toLp`. -/
theorem norm_eq_yNorm {n : ℕ} {δ : ℝ} (f : YSpace n δ) : ‖f‖ = yNorm δ f.toLp :=
  norm_weightedLp_eq_yNorm f

/-- The squared `YSpace n δ` norm equals `yNormSq δ f.toLp`. -/
theorem norm_sq_eq_yNormSq {n : ℕ} {δ : ℝ} (f : YSpace n δ) : ‖f‖ ^ 2 = yNormSq δ f.toLp := by
  rw [norm_eq_yNorm, yNorm_sq]

/-- Inner product on `YSpace n δ` pulled back from `weightedLp`. -/
theorem inner_eq_inner_weightedLp {n : ℕ} {δ : ℝ} (f g : YSpace n δ) :
    ⟪f, g⟫_ℂ = ⟪weightedLp f, weightedLp g⟫_ℂ :=
  rfl

/-- Integral representation of the complex inner product on `YSpace n δ`. -/
theorem inner_eq_integral {n : ℕ} {δ : ℝ} (f g : YSpace n δ) :
    ⟪f, g⟫_ℂ =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        ((shiftedLogWeight ξ ^ δ : ℝ) : ℂ) *
          starRingEnd ℂ (paperFourierLp n f.toLp ξ) * paperFourierLp n g.toLp ξ := by
  rw [inner_eq_inner_weightedLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_weightedLp f, coeFn_weightedLp g] with ξ hf hg
  have hw_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
  rw [hf, hg, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) *
      ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) = ((shiftedLogWeight ξ ^ δ : ℝ) : ℂ) := by
    norm_cast
    rw [← Real.rpow_add hw_pos, add_halves]
  calc
    ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) * paperFourierLp n g.toLp ξ *
        (((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ))
      = (((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) * ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ)) *
          starRingEnd ℂ (paperFourierLp n f.toLp ξ) * paperFourierLp n g.toLp ξ := by ring
    _ = ((shiftedLogWeight ξ ^ δ : ℝ) : ℂ) *
          starRingEnd ℂ (paperFourierLp n f.toLp ξ) * paperFourierLp n g.toLp ξ := by rw [hsq]

/-- Linear isometry `YSpace n δ →ₗᵢ[ℂ] Lp ℂ 2 volume` given by `weightedLp`. -/
def yWeightedMap (n : ℕ) (δ : ℝ) :
    YSpace n δ →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) where
  toFun := weightedLp
  map_add' := weightedLp_add
  map_smul' := weightedLp_smul
  norm_map' _ := rfl

@[simp, grind =]
theorem yWeightedMap_apply {n : ℕ} {δ : ℝ} (f : YSpace n δ) :
    yWeightedMap n δ f = weightedLp f :=
  rfl

/-- For `0 ≤ δ`, `yWeightedMap n δ` is a `LinearIsometryEquiv` onto `Lp ℂ 2 volume`. -/
def yWeightedEquiv {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    YSpace n δ ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  let invWeight : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ξ ↦ ((shiftedLogWeight ξ ^ (-(δ / 2)) : ℝ) : ℂ)
  have hmeas : AEStronglyMeasurable invWeight volume :=
    (Complex.continuous_ofReal.comp
      (Continuous.rpow_const (continuous_shiftedLogWeight n) fun ξ ↦
        Or.inl (shiftedLogWeight_pos ξ).ne')).aestronglyMeasurable
  have hbd : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), ‖invWeight ξ‖ ≤ 1 :=
    Eventually.of_forall fun ξ ↦ by
      dsimp only [invWeight]
      rw [Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_shiftedLogWeight ξ) (by linarith)
  have hsurj : Function.Surjective (yWeightedMap n δ) := by
    intro h
    let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      (paperFourierLp n).symm (mulLp invWeight 1 hmeas hbd h)
    have hmem : MemY δ g := by
      rw [memY_iff_memLp_weighted]
      refine (Lp.memLp h).ae_eq ?_
      have hfg : (⇑(paperFourierLp n g) : _ → ℂ) =ᵐ[volume]
          fun ξ ↦ invWeight ξ * h ξ := by
        dsimp only [g]
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact coeFn_mulLp hmeas hbd h
      filter_upwards [hfg] with ξ hξ
      have hw_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
      rw [hξ]
      dsimp only [invWeight]
      rw [← mul_assoc]
      have hcancel : ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) *
          ((shiftedLogWeight ξ ^ (-(δ / 2)) : ℝ) : ℂ) = 1 := by
        norm_cast
        rw [← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero]
      rw [hcancel, one_mul]
    refine ⟨⟨g, hmem⟩, ?_⟩
    apply Lp.ext
    rw [yWeightedMap_apply]
    have hfg : (⇑(paperFourierLp n g) : _ → ℂ) =ᵐ[volume] fun ξ ↦ invWeight ξ * h ξ := by
      dsimp only [g]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact coeFn_mulLp hmeas hbd h
    filter_upwards [coeFn_weightedLp ⟨g, hmem⟩, hfg] with ξ h1 h2
    have hw_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
    rw [h1, h2]
    dsimp only [invWeight]
    rw [← mul_assoc]
    have hcancel : ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) *
        ((shiftedLogWeight ξ ^ (-(δ / 2)) : ℝ) : ℂ) = 1 := by
      norm_cast
      rw [← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero]
    rw [hcancel, one_mul]
  LinearIsometryEquiv.ofSurjective (yWeightedMap n δ) hsurj

@[simp, grind =]
theorem yWeightedEquiv_apply {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (f : YSpace n δ) :
    yWeightedEquiv hδ f = weightedLp f :=
  rfl

/-- Completeness of `YSpace n δ` for all `δ ≥ 0`. -/
theorem completeSpace_ySpace {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) : CompleteSpace (YSpace n δ) :=
  (yWeightedEquiv hδ).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Continuous inclusion `YSpace n δ₂ →L[ℂ] YSpace n δ₁` whenever `δ₁ ≤ δ₂`. -/
def yIncl {n : ℕ} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) : YSpace n δ₂ →L[ℂ] YSpace n δ₁ :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨f.toLp, memY_mono h f.memY⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : YSpace n δ₂ →ₗ[ℂ] YSpace n δ₁)
    1
    (fun f ↦ by
      rw [one_mul, norm_eq_yNorm, norm_eq_yNorm, yNorm_def, yNorm_def]
      exact Real.sqrt_le_sqrt (yNormSq_mono h f.memY))

@[simp, grind =]
theorem toLp_yIncl {n : ℕ} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) (f : YSpace n δ₂) :
    (yIncl h f).toLp = f.toLp :=
  rfl

/-- Continuous inclusion `YSpace n δ →L[ℂ] Lp ℂ 2 volume` for `0 ≤ δ`. -/
def yToL2 {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    YSpace n δ →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    ({ toFun := YSpace.toLp
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      YSpace n δ →ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    ((2 * Real.pi) ^ (-(n : ℝ) / 2))
    (fun f ↦ by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hsq : ‖f.toLp‖ ^ 2 ≤ ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖f‖) ^ 2 := by
        rw [mul_pow, norm_sq_eq_yNormSq,
          ← Real.rpow_natCast ((2 * Real.pi) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul h2pi.le,
          show -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) by norm_num, Real.rpow_neg h2pi.le,
          Real.rpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
        exact two_pi_pow_mul_norm_sq_le_yNormSq hδ f.memY
      exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (norm_nonneg _)))

@[simp, grind =]
theorem yToL2_apply {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (f : YSpace n δ) :
    yToL2 hδ f = f.toLp :=
  rfl

/-- Density of `Y^{δ₂}` in `Y^{δ₁}` for `0 ≤ δ₁ ≤ δ₂`. -/
theorem denseRange_yIncl {n : ℕ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hle : δ₁ ≤ δ₂) :
    DenseRange (yIncl (n := n) hle) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  set h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := yWeightedEquiv hδ₁ f
  let trunc : ℕ → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun k ξ ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)).indicator h ξ
  have hball_meas : ∀ k : ℕ,
      MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) :=
    fun _ ↦ measurableSet_ball
  have htrunc_mem : ∀ k : ℕ, MemLp (trunc k) 2 volume := fun k ↦
    (Lp.memLp h).indicator (hball_meas k).nullMeasurableSet
  let h_k : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    fun k ↦ (htrunc_mem k).toLp (trunc k)
  have htend : Tendsto (fun k : ℕ ↦ ‖h - h_k k‖ ^ 2) atTop (𝓝 0) := by
    have hsq_eq : ∀ k : ℕ, ‖h - h_k k‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          if ‖ξ‖ < (k : ℝ) then (0 : ℝ) else ‖h ξ‖ ^ 2 := by
      intro k
      rw [← integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub h (h_k k), MemLp.coeFn_toLp (htrunc_mem k)] with ξ h1 h2
      simp only [Pi.sub_apply] at h1
      rw [h1, h2]
      dsimp only [trunc]
      by_cases hlt : ‖ξ‖ < (k : ℝ)
      · have hm : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        simp [hm, hlt]
      · have hm : ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        simp [hm, hlt]
    simp_rw [hsq_eq]
    rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) by simp]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖h ξ‖ ^ 2)
      (fun k ↦ ?_) (integrable_norm_sq_lp h) (fun k ↦ Eventually.of_forall fun ξ ↦ ?_)
      (Eventually.of_forall fun ξ ↦ ?_)
    · have hs : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ < (k : ℝ)} :=
        measurableSet_lt (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable
          measurable_const
      exact AEStronglyMeasurable.piecewise hs.nullMeasurableSet aestronglyMeasurable_const
        ((Lp.aestronglyMeasurable h).norm.pow 2).restrict
    · split_ifs
      · simp
      · simp [Real.norm_of_nonneg (sq_nonneg _)]
    · refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor ‖ξ‖ + 1) fun k hk ↦ ?_
      have hlt : ‖ξ‖ < (k : ℝ) := by
        have h1 : ‖ξ‖ < (Nat.floor ‖ξ‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖ξ‖
        have h2 : (Nat.floor ‖ξ‖ + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      simp [hlt]
  have hev : ∀ᶠ k : ℕ in atTop, ‖h - h_k k‖ ^ 2 < ε ^ 2 :=
    htend.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  obtain ⟨k, hk⟩ := hev.exists
  let g₁ : YSpace n δ₁ := (yWeightedEquiv hδ₁).symm (h_k k)
  have hmem₂ : MemY δ₂ g₁.toLp := by
    have hhw : (⇑(weightedLp g₁) : _ → ℂ) =ᵐ[volume] trunc k := by
      have h1 : weightedLp g₁ = h_k k := by
        simpa only [yWeightedEquiv_apply] using (yWeightedEquiv hδ₁).apply_symm_apply (h_k k)
      rw [h1]
      exact MemLp.coeFn_toLp (htrunc_mem k)
    have hmeas : AEStronglyMeasurable
        (fun ξ ↦ shiftedLogWeight ξ ^ δ₂ * ‖paperFourierLp n g₁.toLp ξ‖ ^ 2) volume :=
      ((Continuous.rpow_const (continuous_shiftedLogWeight n) fun ξ ↦
        Or.inl (shiftedLogWeight_pos ξ).ne').aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable (paperFourierLp n g₁.toLp)).norm.pow 2)
    set M : ℝ := (1 + Real.log (1 + (k : ℝ) ^ 2)) ^ (δ₂ - δ₁)
    have hlogk : 0 ≤ Real.log (1 + (k : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have hM_nn : 0 ≤ M := Real.rpow_nonneg (by linarith) _
    refine ((integrable_norm_sq_lp (h_k k)).const_mul M).mono' hmeas ?_
    filter_upwards [coeFn_weightedLp g₁, hhw, MemLp.coeFn_toLp (htrunc_mem k)] with ξ hw1 hw2 hhk
    have hw_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
    have hnn : 0 ≤ shiftedLogWeight ξ ^ δ₂ * ‖paperFourierLp n g₁.toLp ξ‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hw_pos.le _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hsq_w : ‖weightedLp g₁ ξ‖ ^ 2 =
        shiftedLogWeight ξ ^ δ₁ * ‖paperFourierLp n g₁.toLp ξ‖ ^ 2 := by
      rw [hw1, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le _),
        ← Real.rpow_natCast (shiftedLogWeight ξ ^ (δ₁ / 2)) 2, ← Real.rpow_mul hw_pos.le,
        show δ₁ / 2 * (2 : ℕ) = δ₁ by norm_num]
    have hhk_eq : ‖h_k k ξ‖ ^ 2 = ‖weightedLp g₁ ξ‖ ^ 2 := by rw [hw2, hhk]
    rw [hhk_eq]
    by_cases hlt : ‖ξ‖ < (k : ℝ)
    · have hlog : shiftedLogWeight ξ ≤ 1 + Real.log (1 + (k : ℝ) ^ 2) := by
        rw [shiftedLogWeight_def]
        have hsq_le : ‖ξ‖ ^ 2 ≤ (k : ℝ) ^ 2 := sq_le_sq' (by linarith [norm_nonneg ξ]) hlt.le
        have h1le : 1 + ‖ξ‖ ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by linarith
        linarith [Real.log_le_log (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2) h1le]
      have hrp : shiftedLogWeight ξ ^ (δ₂ - δ₁) ≤ M :=
        Real.rpow_le_rpow hw_pos.le hlog (sub_nonneg.2 hle)
      calc
        shiftedLogWeight ξ ^ δ₂ * ‖paperFourierLp n g₁.toLp ξ‖ ^ 2
          = shiftedLogWeight ξ ^ (δ₂ - δ₁) *
              (shiftedLogWeight ξ ^ δ₁ * ‖paperFourierLp n g₁.toLp ξ‖ ^ 2) := by
                rw [← mul_assoc, ← Real.rpow_add hw_pos, sub_add_cancel]
        _ = shiftedLogWeight ξ ^ (δ₂ - δ₁) * ‖weightedLp g₁ ξ‖ ^ 2 := by rw [hsq_w]
        _ ≤ M * ‖weightedLp g₁ ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hrp (sq_nonneg _)
    · have hm : ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have hw0 : weightedLp g₁ ξ = 0 := by rw [hw2]; simp [trunc, hm]
      have hhat0 : paperFourierLp n g₁.toLp ξ = 0 := by
        rw [hw0] at hw1
        have hw_ne : ((shiftedLogWeight ξ ^ (δ₁ / 2) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hw_pos _).ne'
        exact (mul_eq_zero.1 hw1.symm).resolve_left hw_ne
      simp [hhat0, hw0]
  refine ⟨⟨g₁.toLp, hmem₂⟩, ?_⟩
  rw [dist_eq_norm]
  have hdist : ‖f - yIncl hle ⟨g₁.toLp, hmem₂⟩‖ = ‖h - h_k k‖ := by
    have heq : yIncl hle ⟨g₁.toLp, hmem₂⟩ = g₁ := YSpace.ext rfl
    rw [heq]
    calc
      ‖f - g₁‖ = ‖yWeightedEquiv hδ₁ (f - g₁)‖ := ((yWeightedEquiv hδ₁).norm_map _).symm
      _ = ‖h - h_k k‖ := by
            rw [map_sub]
            simp only [h, g₁, LinearIsometryEquiv.apply_symm_apply]
  rw [hdist]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hk

end YSpace

/-! ### Canonical Sobolev embeddings `H^δ ↪ Y^δ ↪ L²` and `H^s ↪ D(L^{1/2}) ↪ L²` -/

private lemma coeFn_paperFourierLp_eq_coeFn_fourier {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(paperFourierLp n f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        ((2 * Real.pi)⁻¹ • ξ) := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [paperFourierLp_apply, Lp.bochnerPlancherelEquivEuclideanSpace_def,
    Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  change (⇑((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
      Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin n)) ℂ (2 * Real.pi)⁻¹ hc
        (𝓕 f)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
      (Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin n)) ℂ (2 * Real.pi)⁻¹ hc (𝓕 f)),
    Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc (𝓕 f)] with ξ hsm hdil
  rw [hsm, Pi.smul_apply, hdil, finrank_euclideanSpace_fin, smul_eq_mul, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, abs_of_pos (inv_pos.2 hpi), Real.inv_rpow hpi.le,
    ← Real.rpow_neg hpi.le, ← Real.rpow_add hpi, add_neg_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]

/-- Canonical continuous embedding `H^{s}(ℝⁿ) →L[ℂ] L²(ℝⁿ, ℂ)` for `0 ≤ s` obtained via
`BesselPotentialSpace.inclusion`. -/
def besselToL2 {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    H^{s}(EuclideanSpace ℝ (Fin n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (BesselPotentialSpace.toLpₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ 0
    2).toLinearIsometry.toContinuousLinearMap.comp (BesselPotentialSpace.inclusion hs)

@[simp, grind =]
theorem besselToL2_apply {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    besselToL2 hs u = (BesselPotentialSpace.inclusion hs u).toLp := by
  simp [besselToL2]

/-- The `L²` function `besselToL2 hs u` represents the tempered distribution `u.toDistr`. -/
theorem toTemperedDistribution_besselToL2 {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    ((besselToL2 hs u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = u.toDistr := by
  have h0 := (BesselPotentialSpace.inclusion hs u).bessel_toDistr_eq_toLp
  rw [besselPotential_zero, ContinuousLinearMap.id_apply,
    BesselPotentialSpace.toDistr_inclusion hs u] at h0
  rw [besselToL2_apply]
  exact h0.symm

/-- `besselToL2 hs` is injective for every `0 ≤ s`. -/
theorem besselToL2_injective {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (besselToL2 (n := n) hs) := by
  intro u v huv
  apply BesselPotentialSpace.ext
  rw [← toTemperedDistribution_besselToL2 hs u, ← toTemperedDistribution_besselToL2 hs v, huv]

private lemma coeFn_fourier_besselToL2 {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    (⇑(𝓕 (besselToL2 hs u) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun η ↦ (((1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) η := by
  set E := EuclideanSpace ℝ (Fin n)
  set w : E → ℂ := fun η ↦ (((1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hw_le : ∀ η : E, ‖w η‖ ≤ 1 := fun η ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs) zero_le_two)
  set G₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 u.toLp
  have hmem : MemLp (fun η ↦ w η * G₀ η) 2 (volume : Measure E) :=
    (Lp.memLp G₀).of_le ((hw.1.continuous.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable G₀)) (.of_forall fun η ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw_le η))
  have hG₀ : smulLeftCLM ℂ (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) =
      G₀ := by
    rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply, u.bessel_toDistr_eq_toLp,
      Lp.fourier_toTemperedDistribution_eq]
  have hdistr : ((𝓕 (besselToL2 hs u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (hmem.toLp (fun η ↦ w η * G₀ η) : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, toTemperedDistribution_besselToL2 hs u]
    have hsm1 : 𝓕 u.toDistr = smulLeftCLM ℂ w G₀ := by
      have hconst : (fun _ : E ↦ (1 : ℂ)) =
          (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) * w := by
        ext η
        rw [Pi.mul_apply]
        dsimp only [w]
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2),
          show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
      have h1 : 𝓕 u.toDistr = smulLeftCLM ℂ (fun _ : E ↦ (1 : ℂ)) (𝓕 u.toDistr) := by
        rw [smulLeftCLM_const, one_smul]
      rw [h1, hconst, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) hw, hG₀]
    rw [hsm1]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun η hη ↦ by simp only [hη, smul_eq_mul])
  have hEq : (𝓕 (besselToL2 hs u) : Lp ℂ 2 (volume : Measure E)) =
      hmem.toLp (fun η ↦ w η * G₀ η) := by
    apply LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
    exact hdistr
  exact (Lp.ext_iff.mp hEq).trans hmem.coeFn_toLp

private lemma coeFn_paperFourierLp_besselToL2 {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    (⇑(paperFourierLp n (besselToL2 hs u)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
          ((2 * Real.pi)⁻¹ • ξ) := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • ξ)
      volume volume := Measure.quasiMeasurePreserving_smul volume hc
  filter_upwards [coeFn_paperFourierLp_eq_coeFn_fourier (besselToL2 hs u),
    hqmp.ae_eq_comp (coeFn_fourier_besselToL2 hs u)] with ξ h1 h2
  exact h1.trans h2

/-- Weighted logarithmic Sobolev bound for `besselToL2 hs u` under a pointwise symbol bound. -/
theorem yNormSq_besselToL2_le {n : ℕ} {δ s : ℝ} (hs : 0 ≤ s) {C : ℝ}
    (hbound : ∀ ξ : EuclideanSpace ℝ (Fin n),
      shiftedLogWeight ξ ^ δ * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s) ≤ C)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    MemY δ (besselToL2 hs u) ∧
      yNormSq δ (besselToL2 hs u) ≤ C * (2 * Real.pi) ^ n * ‖u‖ ^ 2 := by
  set E := EuclideanSpace ℝ (Fin n)
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hpi : 0 < 2 * Real.pi := by positivity
  set G_dil : Lp ℂ 2 (volume : Measure E) :=
    (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
      Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc (𝓕 u.toLp)
  have hG_dil_ae : (⇑G_dil : E → ℂ) =ᵐ[volume] fun ξ ↦
      (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ((2 * Real.pi)⁻¹ • ξ) := by
    filter_upwards [Lp.coeFn_smul (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
        (Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc (𝓕 u.toLp)),
      Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc (𝓕 u.toLp)] with ξ h1 h2
    rw [h1, Pi.smul_apply, h2, finrank_euclideanSpace_fin, smul_eq_mul, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul, abs_of_pos (inv_pos.2 hpi), Real.inv_rpow hpi.le,
      ← Real.rpow_neg hpi.le, ← Real.rpow_add hpi, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one, one_mul]
  have hG_dil_norm : ‖G_dil‖ ^ 2 = (2 * Real.pi) ^ n * ‖u‖ ^ 2 := by
    have hnorm : ‖G_dil‖ = (2 * Real.pi) ^ ((n : ℝ) / 2) * ‖u‖ := by
      dsimp only [G_dil]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        LinearIsometryEquiv.norm_map, BesselPotentialSpace.norm_fourier_toLp_eq]
    rw [hnorm, mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul hpi.le, show (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) by norm_num, Real.rpow_natCast]
  have hint_dom : Integrable (fun ξ : E ↦ C * ‖G_dil ξ‖ ^ 2) :=
    (integrable_norm_sq_lp G_dil).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun ξ : E ↦ shiftedLogWeight ξ ^ δ * ‖paperFourierLp n (besselToL2 hs u) ξ‖ ^ 2) volume :=
    ((Continuous.rpow_const (continuous_shiftedLogWeight n) fun ξ ↦
      Or.inl (shiftedLogWeight_pos ξ).ne').aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  have hae_le : ∀ᵐ ξ ∂volume,
      ‖shiftedLogWeight ξ ^ δ * ‖paperFourierLp n (besselToL2 hs u) ξ‖ ^ 2‖ ≤
        C * ‖G_dil ξ‖ ^ 2 := by
    filter_upwards [coeFn_paperFourierLp_besselToL2 hs u, hG_dil_ae] with ξ h1 h2
    have hnn : 0 ≤ shiftedLogWeight ξ ^ δ * ‖paperFourierLp n (besselToL2 hs u) ξ‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn, h1, ← h2, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast (_ ^ (-s / 2)) 2,
      ← Real.rpow_mul (by positivity), show (-s / 2) * (2 : ℕ) = -s by norm_num, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound ξ) (sq_nonneg _)
  have hmem : MemY δ (besselToL2 hs u) := hint_dom.mono' hmeas hae_le
  refine ⟨hmem, ?_⟩
  have hmono := integral_mono_ae hmem hint_dom (hae_le.mono fun ξ hξ ↦ ?_)
  · rw [integral_const_mul, integral_norm_sq_eq_norm_sq, hG_dil_norm] at hmono
    exact hmono.trans_eq (by ring)
  · have hnn : 0 ≤ shiftedLogWeight ξ ^ δ * ‖paperFourierLp n (besselToL2 hs u) ξ‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _) (sq_nonneg _)
    rwa [Real.norm_of_nonneg hnn] at hξ

/-- Pointwise symbol comparison `(1 + log(1 + |ξ|²))^δ (1 + |(2π)⁻¹ ξ|²)^{-δ} ≤ (2π)^{2δ}`
for `δ ≥ 0`. -/
theorem shiftedLogWeight_rpow_mul_neg_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    shiftedLogWeight ξ ^ δ * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-δ) ≤
      (2 * Real.pi) ^ (2 * δ) := by
  have hpi1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
    have : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hnorm : ‖ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpi.le)]
    field_simp [hpi.ne']
  have h1 : shiftedLogWeight ξ ≤ (2 * Real.pi) ^ 2 * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) := by
    calc
      shiftedLogWeight ξ ≤ 1 + ‖ξ‖ ^ 2 := shiftedLogWeight_le_one_add_norm_sq ξ
      _ = 1 + (2 * Real.pi) ^ 2 * ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by rw [hnorm]
      _ ≤ (2 * Real.pi) ^ 2 * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) := by linarith
  have h2 : shiftedLogWeight ξ ^ δ ≤
      (2 * Real.pi) ^ (2 * δ) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ δ := by
    have hpow := Real.rpow_le_rpow (shiftedLogWeight_pos ξ).le h1 hδ
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul hpi.le, Nat.cast_ofNat] at hpow
    exact hpow
  have hcancel : (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ δ *
      (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-δ) = 1 := by
    rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  calc
    shiftedLogWeight ξ ^ δ * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-δ)
      ≤ ((2 * Real.pi) ^ (2 * δ) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ δ) *
          (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-δ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 * Real.pi) ^ (2 * δ) := by rw [mul_assoc, hcancel, mul_one]

/-- Remark 1.1 (`main.tex:194`): continuous linear embedding
`H^{δ}(ℝⁿ) →L[ℂ] Y^{δ}` for `δ ≥ 0`, preserving the underlying tempered distribution. -/
def besselPotentialToYSpace {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    H^{δ}(EuclideanSpace ℝ (Fin n)) →L[ℂ] YSpace n δ :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
        ⟨besselToL2 hδ u, (yNormSq_besselToL2_le hδ
          (shiftedLogWeight_rpow_mul_neg_le hδ) u).1⟩
       map_add' := fun u v ↦ YSpace.ext (map_add (besselToL2 hδ) u v)
       map_smul' := fun c u ↦ YSpace.ext (map_smul (besselToL2 hδ) c u) } :
      H^{δ}(EuclideanSpace ℝ (Fin n)) →ₗ[ℂ] YSpace n δ)
    ((2 * Real.pi) ^ (δ + (n : ℝ) / 2))
    (fun u ↦ by
      have hpi : 0 < 2 * Real.pi := by positivity
      have hle := (yNormSq_besselToL2_le hδ
        (shiftedLogWeight_rpow_mul_neg_le hδ) u).2
      have hsq : yNormSq δ (besselToL2 hδ u) ≤
          ((2 * Real.pi) ^ (δ + (n : ℝ) / 2) * ‖u‖) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ (δ + (n : ℝ) / 2)) 2,
          ← Real.rpow_mul hpi.le, show (δ + (n : ℝ) / 2) * (2 : ℕ) = 2 * δ + (n : ℝ) by ring,
          Real.rpow_add hpi, Real.rpow_natCast]
        exact hle
      change ‖(⟨besselToL2 hδ u, _⟩ : YSpace n δ)‖ ≤ _
      rw [YSpace.norm_eq_yNorm, yNorm_def]
      exact Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (norm_nonneg _), hsq⟩)

@[simp, grind =]
theorem besselPotentialToYSpace_toLp {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (u : H^{δ}(EuclideanSpace ℝ (Fin n))) :
    (besselPotentialToYSpace hδ u).toLp = besselToL2 hδ u :=
  rfl

/-- `besselPotentialToYSpace hδ` preserves the underlying tempered distribution. -/
theorem toTemperedDistribution_besselPotentialToYSpace {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (u : H^{δ}(EuclideanSpace ℝ (Fin n))) :
    ((besselPotentialToYSpace hδ u).toLp : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = u.toDistr :=
  toTemperedDistribution_besselToL2 hδ u

/-- `besselPotentialToYSpace hδ` is injective for every `δ ≥ 0`. -/
theorem besselPotentialToYSpace_injective {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    Function.Injective (besselPotentialToYSpace (n := n) hδ) := by
  intro u v huv
  exact besselToL2_injective hδ (congrArg YSpace.toLp huv)

/-- Remark 1.1 (`main.tex:194`): for `δ ≥ 0`, both inclusions in the chain
$H^\delta(\mathbb{R}^n) \hookrightarrow Y^\delta \hookrightarrow L^2(\mathbb{R}^n)$ hold
continuously and injectively on `BesselPotentialSpace`, `YSpace n δ`, and `Lp ℂ 2 volume`. -/
theorem sobolevInclusion_memY {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    Function.Injective (besselPotentialToYSpace (n := n) hδ) ∧
      Function.Injective (YSpace.yToL2 (n := n) hδ) ∧
      (∀ u : H^{δ}(EuclideanSpace ℝ (Fin n)),
        YSpace.yToL2 hδ (besselPotentialToYSpace hδ u) = besselToL2 hδ u ∧
          yNorm δ (besselToL2 hδ u) ≤ (2 * Real.pi) ^ (δ + (n : ℝ) / 2) * ‖u‖) ∧
      (∀ v : YSpace n δ, (2 * Real.pi) ^ n * ‖YSpace.yToL2 hδ v‖ ^ 2 ≤ yNormSq δ v.toLp) := by
  refine ⟨besselPotentialToYSpace_injective hδ, fun v₁ v₂ h ↦ YSpace.ext h, fun u ↦ ?_,
    fun v ↦ two_pi_pow_mul_norm_sq_le_yNormSq hδ v.memY⟩
  have hle := (besselPotentialToYSpace hδ).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (by positivity) _) u
  rw [YSpace.norm_eq_yNorm, besselPotentialToYSpace_toLp] at hle
  exact ⟨rfl, hle⟩

/-- Pointwise comparison `shiftedLogWeight ξ * (1 + |(2π)⁻¹ ξ|²)^{-s} ≤ max 1 s⁻¹ * (2π)^{2s}`
for `s > 0`. -/
theorem shiftedLogWeight_le_max_inv_mul_rpow {n : ℕ} {s : ℝ} (hs : 0 < s)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    shiftedLogWeight ξ * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s) ≤
      max (1 : ℝ) s⁻¹ * (2 * Real.pi) ^ (2 * s) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have ha1 : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  have ha_pos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hlog : 1 + Real.log (1 + ‖ξ‖ ^ 2) ≤ max (1 : ℝ) s⁻¹ * (1 + ‖ξ‖ ^ 2) ^ s := by
    have hlog_eq : Real.log (1 + ‖ξ‖ ^ 2) = s⁻¹ * Real.log ((1 + ‖ξ‖ ^ 2) ^ s) := by
      rw [Real.log_rpow ha_pos, inv_mul_cancel_left₀ hs.ne']
    have hlog_le : Real.log ((1 + ‖ξ‖ ^ 2) ^ s) ≤ (1 + ‖ξ‖ ^ 2) ^ s - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha_pos s)
    have hrpow1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ s := Real.one_le_rpow ha1 hs.le
    rcases le_or_gt 1 s with hs1 | hs1
    · have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      have h1 : 1 + Real.log (1 + ‖ξ‖ ^ 2) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hs.le)]
      exact h1.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · have hinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1.le
      have h1 : 1 + Real.log (1 + ‖ξ‖ ^ 2) ≤ s⁻¹ * (1 + ‖ξ‖ ^ 2) ^ s := by
        have hstep := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hs.le)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hnorm : ‖ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpi.le)]
    field_simp [hpi.ne']
  have hpi1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
    have : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  have hrpow_comp : (1 + ‖ξ‖ ^ 2) ^ s ≤
      (2 * Real.pi) ^ (2 * s) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s := by
    have hbase : 1 + ‖ξ‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) := by
      rw [hnorm]; linarith
    have hpow := Real.rpow_le_rpow ha_pos.le hbase hs.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 * Real.pi) 2,
      ← Real.rpow_mul hpi.le, Nat.cast_ofNat] at hpow
    exact hpow
  have hcancel : (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s *
      (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s) = 1 := by
    rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  rw [shiftedLogWeight_def]
  calc
    (1 + Real.log (1 + ‖ξ‖ ^ 2)) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s)
      ≤ (max (1 : ℝ) s⁻¹ * (1 + ‖ξ‖ ^ 2) ^ s) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
    _ ≤ (max (1 : ℝ) s⁻¹ * ((2 * Real.pi) ^ (2 * s) * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s)) *
          (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_comp (by positivity)) (by positivity)
    _ = max (1 : ℝ) s⁻¹ * (2 * Real.pi) ^ (2 * s) := by
          rw [mul_assoc, mul_assoc, hcancel, mul_one]

/-- Continuous linear embedding `H^{s}(ℝⁿ) →L[ℂ] YSpace n 1` (`D(L^{1/2})`) for every `s > 0`
(`main.tex:110–112`). -/
def besselPotentialToYSpaceOne {n : ℕ} {s : ℝ} (hs : 0 < s) :
    H^{s}(EuclideanSpace ℝ (Fin n)) →L[ℂ] YSpace n 1 :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
        ⟨besselToL2 hs.le u, (yNormSq_besselToL2_le hs.le
          (fun ξ ↦ (Real.rpow_one (shiftedLogWeight ξ)).symm ▸
            shiftedLogWeight_le_max_inv_mul_rpow hs ξ)
          u).1⟩
       map_add' := fun u v ↦ YSpace.ext (map_add (besselToL2 hs.le) u v)
       map_smul' := fun c u ↦ YSpace.ext (map_smul (besselToL2 hs.le) c u) } :
      H^{s}(EuclideanSpace ℝ (Fin n)) →ₗ[ℂ] YSpace n 1)
    (Real.sqrt (max (1 : ℝ) s⁻¹ * (2 * Real.pi) ^ (2 * s) * (2 * Real.pi) ^ n))
    (fun u ↦ by
      have hle := (yNormSq_besselToL2_le hs.le
        (fun ξ ↦ (Real.rpow_one (shiftedLogWeight ξ)).symm ▸
          shiftedLogWeight_le_max_inv_mul_rpow hs ξ)
        u).2
      change ‖(⟨besselToL2 hs.le u, _⟩ : YSpace n 1)‖ ≤ _
      rw [YSpace.norm_eq_yNorm, yNorm_def]
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
      calc
        yNormSq 1 (besselToL2 hs.le u)
          ≤ max (1 : ℝ) s⁻¹ * (2 * Real.pi) ^ (2 * s) * (2 * Real.pi) ^ n * ‖u‖ ^ 2 := hle
        _ = (Real.sqrt (max (1 : ℝ) s⁻¹ * (2 * Real.pi) ^ (2 * s) * (2 * Real.pi) ^ n) *
              ‖u‖) ^ 2 := by
            rw [mul_pow _ ‖u‖ 2, Real.sq_sqrt (by positivity)])

@[simp, grind =]
theorem besselPotentialToYSpaceOne_toLp {n : ℕ} {s : ℝ} (hs : 0 < s)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    (besselPotentialToYSpaceOne hs u).toLp = besselToL2 hs.le u :=
  rfl

/-- `besselPotentialToYSpaceOne hs` is injective for every `s > 0`. -/
theorem besselPotentialToYSpaceOne_injective {n : ℕ} {s : ℝ} (hs : 0 < s) :
    Function.Injective (besselPotentialToYSpaceOne (n := n) hs) := by
  intro u v huv
  exact besselToL2_injective hs.le (congrArg YSpace.toLp huv)

/-- Continuous embedding chain $H^s(\mathbb{R}^n) \hookrightarrow D(L^{1/2}) = Y^1 \hookrightarrow
L^2(\mathbb{R}^n)$ for every $s > 0$ (`main.tex:110–112`). -/
theorem sobolev_ySpaceOne_l2_embeddings {n : ℕ} {s : ℝ} (hs : 0 < s) :
    Function.Injective (besselPotentialToYSpaceOne (n := n) hs) ∧
      Function.Injective (YSpace.yToL2 (n := n) (le_of_lt zero_lt_one)) ∧
      ((YSpace.yToL2 (n := n) (le_of_lt zero_lt_one)).comp
        (besselPotentialToYSpaceOne hs) = besselToL2 hs.le) ∧
      (∀ u : H^{s}(EuclideanSpace ℝ (Fin n)),
        ((YSpace.yToL2 (le_of_lt zero_lt_one)
          (besselPotentialToYSpaceOne hs u) : Lp ℂ 2 (volume : Measure _)) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = u.toDistr) :=
  ⟨besselPotentialToYSpaceOne_injective hs, fun _ _ h ↦ YSpace.ext h,
    ContinuousLinearMap.ext fun _ ↦ rfl, fun u ↦ toTemperedDistribution_besselToL2 hs.le u⟩

/-- The combined initial-data norm
$I_{0,l} = \sqrt{\|u_0\|_{1,1}^2 + \|u_1\|_{1,1}^2 + \|u_0\|_{Y^{l+1}}^2 + \|u_1\|_{Y^l}^2}$
from `\eqref{defiI_0}` (`main.tex:198, 1403`). -/
def initialDataNorm {n : ℕ} (l : ℝ)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  Real.sqrt (l1WeightedNorm 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
    l1WeightedNorm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
    yNormSq (l + 1) u₀ + yNormSq l u₁)

/-- Definitional unfolding of `initialDataNorm`. -/
theorem initialDataNorm_def {n : ℕ} (l : ℝ)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    initialDataNorm l u₀ u₁ =
      Real.sqrt (l1WeightedNorm 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
        l1WeightedNorm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
        yNormSq (l + 1) u₀ + yNormSq l u₁) :=
  rfl

/-- `initialDataNorm l u₀ u₁` is nonnegative. -/
theorem initialDataNorm_nonneg {n : ℕ} (l : ℝ)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    0 ≤ initialDataNorm l u₀ u₁ :=
  Real.sqrt_nonneg _

/-- Squared formula for `initialDataNorm`. -/
theorem initialDataNorm_sq {n : ℕ} (l : ℝ)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    initialDataNorm l u₀ u₁ ^ 2 =
      l1WeightedNorm 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
        l1WeightedNorm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
        yNormSq (l + 1) u₀ + yNormSq l u₁ := by
  rw [initialDataNorm_def, Real.sq_sqrt]
  have h1 := yNormSq_nonneg (l + 1) u₀
  have h2 := yNormSq_nonneg l u₁
  positivity

/-! ### Logarithmic-Laplacian operators `L`, `L^{1/2}`, `L^{3/2}`, and `(I + L)^{-1}` -/

/-- Weighted Fourier multiplier `YSpace n δ →L[ℂ] Lp ℂ 2 volume` for a measurable symbol `m`
dominated by `C * (1 + log(1 + |ξ|²))^{δ/2}`. -/
def yWeightedMultiplierCLM {n : ℕ} (δ : ℝ) (m : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : AEStronglyMeasurable m volume) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C * shiftedLogWeight ξ ^ (δ / 2)) :
    YSpace n δ →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  let q : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ξ ↦ m ξ * ((shiftedLogWeight ξ ^ (-(δ / 2)) : ℝ) : ℂ)
  have hq_meas : AEStronglyMeasurable q volume :=
    hm.mul (Complex.continuous_ofReal.comp
      (Continuous.rpow_const (continuous_shiftedLogWeight n) fun ξ ↦
        Or.inl (shiftedLogWeight_pos ξ).ne')).aestronglyMeasurable
  have hq_bd : ∀ᵐ ξ, ‖q ξ‖ ≤ C := by
    filter_upwards [hC] with ξ hξ
    have hw_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
    dsimp only [q]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le _)]
    calc
      ‖m ξ‖ * shiftedLogWeight ξ ^ (-(δ / 2))
        ≤ (C * shiftedLogWeight ξ ^ (δ / 2)) * shiftedLogWeight ξ ^ (-(δ / 2)) :=
            mul_le_mul_of_nonneg_right hξ (Real.rpow_nonneg hw_pos.le _)
      _ = C * (shiftedLogWeight ξ ^ (δ / 2) * shiftedLogWeight ξ ^ (-(δ / 2))) := by ring
      _ = C := by rw [← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  (paperFourierLp n).symm.toContinuousLinearMap.comp
    ((mulLpCLM q C hC0 hq_meas hq_bd).comp (YSpace.yWeightedMap n δ).toContinuousLinearMap)

/-- Almost-everywhere Fourier symbol of `yWeightedMultiplierCLM`. -/
theorem coeFn_paperFourierLp_yWeightedMultiplierCLM {n : ℕ} {δ : ℝ}
    {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : AEStronglyMeasurable m volume) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C * shiftedLogWeight ξ ^ (δ / 2)) (f : YSpace n δ) :
    (⇑(paperFourierLp n (yWeightedMultiplierCLM δ m hm C hC0 hC f)) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * paperFourierLp n f.toLp ξ := by
  dsimp only [yWeightedMultiplierCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometry.coe_toContinuousLinearMap]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  filter_upwards [coeFn_mulLpCLM hC0 _ _ (YSpace.yWeightedMap n δ f),
    YSpace.coeFn_weightedLp f] with ξ h1 h2
  have hw_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
  rw [h1, YSpace.yWeightedMap_apply, h2]
  have hcancel : ((shiftedLogWeight ξ ^ (-(δ / 2)) : ℝ) : ℂ) *
      ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) = 1 := by
    norm_cast
    rw [← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero]
  calc
    m ξ * ((shiftedLogWeight ξ ^ (-(δ / 2)) : ℝ) : ℂ) *
        (((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ) * paperFourierLp n f.toLp ξ)
      = m ξ * (((shiftedLogWeight ξ ^ (-(δ / 2)) : ℝ) : ℂ) *
          ((shiftedLogWeight ξ ^ (δ / 2) : ℝ) : ℂ)) * paperFourierLp n f.toLp ξ := by ring
    _ = m ξ * paperFourierLp n f.toLp ξ := by rw [hcancel, mul_one]

/-- The logarithmic-Laplacian operator $L = \log(I - \Delta) : Y^2 \to L^2(\mathbb{R}^n)$
with Fourier symbol $\log(1 + |\xi|^2)$. -/
def logLaplacian {n : ℕ} :
    YSpace n 2 →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  yWeightedMultiplierCLM 2 (fun ξ ↦ (logWeight ξ : ℂ))
    (Complex.continuous_ofReal.comp (continuous_logWeight n)).aestronglyMeasurable 1 zero_le_one
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (logWeight_nonneg ξ),
        show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, one_mul]
      exact logWeight_le_shiftedLogWeight ξ)

/-- Almost-everywhere Fourier symbol of `logLaplacian`:
$\widehat{Lf}(\xi) = \log(1+|\xi|^2)\hat{f}(\xi)$. -/
theorem coeFn_paperFourierLp_logLaplacian {n : ℕ} (f : YSpace n 2) :
    (⇑(paperFourierLp n (logLaplacian f)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (logWeight ξ : ℂ) * paperFourierLp n f.toLp ξ :=
  coeFn_paperFourierLp_yWeightedMultiplierCLM _ zero_le_one _ f

/-- The square-root operator $L^{1/2} : Y^1 \to L^2(\mathbb{R}^n)$ with Fourier symbol
$\sqrt{\log(1 + |\xi|^2)}$. -/
def logLaplacianSqrt {n : ℕ} :
    YSpace n 1 →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  yWeightedMultiplierCLM 1 (fun ξ ↦ (Real.sqrt (logWeight ξ) : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuous_logWeight n).sqrt)).aestronglyMeasurable 1 zero_le_one
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul,
        ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (logWeight_le_shiftedLogWeight ξ))

/-- Almost-everywhere Fourier symbol of `logLaplacianSqrt`:
$\widehat{L^{1/2}f}(\xi) = \sqrt{\log(1+|\xi|^2)}\hat{f}(\xi)$. -/
theorem coeFn_paperFourierLp_logLaplacianSqrt {n : ℕ} (f : YSpace n 1) :
    (⇑(paperFourierLp n (logLaplacianSqrt f)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.sqrt (logWeight ξ) : ℂ) * paperFourierLp n f.toLp ξ :=
  coeFn_paperFourierLp_yWeightedMultiplierCLM _ zero_le_one _ f

/-- The three-halves power $L^{3/2} : Y^3 \to L^2(\mathbb{R}^n)$ with Fourier symbol
$\log(1 + |\xi|^2)^{3/2}$. -/
def logLaplacianPowThreeHalves {n : ℕ} :
    YSpace n 3 →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  yWeightedMultiplierCLM 3 (fun ξ ↦ ((logWeight ξ ^ (3 / 2 : ℝ) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuous_logWeight n).rpow_const fun _ ↦ Or.inr (by norm_num))).aestronglyMeasurable
    1 zero_le_one
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (logWeight_nonneg ξ) _),
        one_mul]
      exact Real.rpow_le_rpow (logWeight_nonneg ξ) (logWeight_le_shiftedLogWeight ξ) (by norm_num))

/-- Almost-everywhere Fourier symbol of `logLaplacianPowThreeHalves`. -/
theorem coeFn_paperFourierLp_logLaplacianPowThreeHalves {n : ℕ} (f : YSpace n 3) :
    (⇑(paperFourierLp n (logLaplacianPowThreeHalves f)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((logWeight ξ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * paperFourierLp n f.toLp ξ :=
  coeFn_paperFourierLp_yWeightedMultiplierCLM _ zero_le_one _ f

/-- The bounded resolvent operator $(I + L)^{-1} : L^2(\mathbb{R}^n) \to L^2(\mathbb{R}^n)$ with
Fourier symbol $(1 + \log(1 + |\xi|^2))^{-1}$. -/
def invOneAddLogLaplacian {n : ℕ} :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  fourierMulCLM (fun ξ ↦ (((shiftedLogWeight ξ)⁻¹ : ℝ) : ℂ)) 1 zero_le_one
    (Complex.continuous_ofReal.comp
      ((continuous_shiftedLogWeight n).inv₀ fun ξ ↦
        (shiftedLogWeight_pos ξ).ne')).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (shiftedLogWeight_pos ξ).le)]
      exact inv_le_one_of_one_le₀ (one_le_shiftedLogWeight ξ))

/-- Almost-everywhere Fourier symbol of `invOneAddLogLaplacian`:
$\widehat{(I+L)^{-1} f}(\xi) = (1 + \log(1+|\xi|^2))^{-1} \hat{f}(\xi)$. -/
theorem coeFn_paperFourierLp_invOneAddLogLaplacian {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(paperFourierLp n (invOneAddLogLaplacian f)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((shiftedLogWeight ξ)⁻¹ : ℝ) : ℂ) * paperFourierLp n f ξ :=
  coeFn_paperFourierLp_fourierMulCLM zero_le_one _ _ f

/-- For any `f : Lp ℂ 2 volume`, `(I + L)^{-1} f` lies in `Y^2`. -/
theorem memY_two_invOneAddLogLaplacian {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemY 2 (invOneAddLogLaplacian f) := by
  rw [memY_iff_memLp_weighted]
  refine (Lp.memLp (paperFourierLp n f)).ae_eq ?_
  filter_upwards [coeFn_paperFourierLp_invOneAddLogLaplacian f] with ξ hξ
  rw [hξ, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, ← mul_assoc]
  have hcancel : (shiftedLogWeight ξ : ℂ) * (((shiftedLogWeight ξ)⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast
    exact mul_inv_cancel₀ (shiftedLogWeight_pos ξ).ne'
  rw [hcancel, one_mul]

/-- The resolvent $(I + L)^{-1}$ lifted to a bounded linear operator `L² → Y^2`. -/
def invOneAddLogLaplacianToY2 {n : ℕ} :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ] YSpace n 2 :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨invOneAddLogLaplacian f, memY_two_invOneAddLogLaplacian f⟩
       map_add' := fun f g ↦ YSpace.ext (map_add invOneAddLogLaplacian f g)
       map_smul' := fun c f ↦ YSpace.ext (map_smul invOneAddLogLaplacian c f) } :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →ₗ[ℂ] YSpace n 2)
    ((2 * Real.pi) ^ ((n : ℝ) / 2))
    (fun f ↦ by
      rw [YSpace.norm_eq_yNorm, yNorm_def]
      have hsq : yNormSq 2 (invOneAddLogLaplacian f) =
          ((2 * Real.pi) ^ ((n : ℝ) / 2) * ‖f‖) ^ 2 := by
        rw [yNormSq_def]
        have hEq : (∫ ξ : EuclideanSpace ℝ (Fin n),
            shiftedLogWeight ξ ^ (2 : ℝ) * ‖paperFourierLp n (invOneAddLogLaplacian f) ξ‖ ^ 2) =
            ∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourierLp n f ξ‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_paperFourierLp_invOneAddLogLaplacian f] with ξ hξ
          have hw_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
          rw [hξ, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), Real.rpow_two, ← mul_assoc,
            inv_pow, mul_inv_cancel₀ (sq_pos_of_pos hw_pos).ne', one_mul]
        rw [hEq, integral_norm_sq_paperFourierLp]
        have hrhs : ((2 * Real.pi) ^ ((n : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ n := by
          rw [← Real.rpow_natCast ((2 * Real.pi) ^ ((n : ℝ) / 2)) 2,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
            show (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) by norm_num, Real.rpow_natCast]
        rw [mul_pow ((2 * Real.pi) ^ ((n : ℝ) / 2)) ‖f‖ 2, hrhs]
      change Real.sqrt (yNormSq 2 (invOneAddLogLaplacian f)) ≤ _
      rw [hsq, Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _))])

@[simp, grind =]
theorem toLp_invOneAddLogLaplacianToY2 {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (invOneAddLogLaplacianToY2 f).toLp = invOneAddLogLaplacian f :=
  rfl

/-- Inner product identity `(L^{1/2} f, L^{1/2} g)_{L²} = (2π)^{-n} ∫ log(1+|ξ|²) conj(f̂) ĝ`. -/
theorem inner_logLaplacianSqrt {n : ℕ} (f g : YSpace n 1) :
    ⟪logLaplacianSqrt f, logLaplacianSqrt g⟫_ℂ =
      (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ *
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          (logWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ) *
            paperFourierLp n g.toLp ξ := by
  have hpi : (((2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  have hpl := inner_paperFourierLp (logLaplacianSqrt f) (logLaplacianSqrt g)
  have hinv : ⟪logLaplacianSqrt f, logLaplacianSqrt g⟫_ℂ =
      (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ *
        ⟪paperFourierLp n (logLaplacianSqrt f), paperFourierLp n (logLaplacianSqrt g)⟫_ℂ := by
    rw [hpl, inv_mul_cancel_left₀ hpi]
  rw [hinv, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_paperFourierLp_logLaplacianSqrt f,
    coeFn_paperFourierLp_logLaplacianSqrt g] with ξ hf hg
  rw [hf, hg, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : (Real.sqrt (logWeight ξ) : ℂ) * (Real.sqrt (logWeight ξ) : ℂ) = (logWeight ξ : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (logWeight_nonneg ξ)
  calc
    (Real.sqrt (logWeight ξ) : ℂ) * paperFourierLp n g.toLp ξ *
        ((Real.sqrt (logWeight ξ) : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ))
      = ((Real.sqrt (logWeight ξ) : ℂ) * (Real.sqrt (logWeight ξ) : ℂ)) *
          starRingEnd ℂ (paperFourierLp n f.toLp ξ) * paperFourierLp n g.toLp ξ := by ring
    _ = (logWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ) *
          paperFourierLp n g.toLp ξ := by rw [hsq]

/-- Inner product identity `(L f, L g)_{L²} = (2π)^{-n} ∫ (log(1+|ξ|²))² conj(f̂) ĝ`. -/
theorem inner_logLaplacian {n : ℕ} (f g : YSpace n 2) :
    ⟪logLaplacian f, logLaplacian g⟫_ℂ =
      (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ *
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          ((logWeight ξ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ) *
            paperFourierLp n g.toLp ξ := by
  have hpi : (((2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  have hpl := inner_paperFourierLp (logLaplacian f) (logLaplacian g)
  have hinv : ⟪logLaplacian f, logLaplacian g⟫_ℂ =
      (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ *
        ⟪paperFourierLp n (logLaplacian f), paperFourierLp n (logLaplacian g)⟫_ℂ := by
    rw [hpl, inv_mul_cancel_left₀ hpi]
  rw [hinv, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_paperFourierLp_logLaplacian f,
    coeFn_paperFourierLp_logLaplacian g] with ξ hf hg
  rw [hf, hg, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- Inner product identity `(L^{3/2} f, L^{1/2} g)_{L²} = (L f, L g)_{L²}` for
`f ∈ Y^3`, `g ∈ Y^2`. -/
theorem inner_logLaplacianPowThreeHalves_sqrt {n : ℕ} (f : YSpace n 3) (g : YSpace n 2) :
    ⟪logLaplacianPowThreeHalves f, logLaplacianSqrt (YSpace.yIncl (by norm_num) g)⟫_ℂ =
      ⟪logLaplacian (YSpace.yIncl (by norm_num) f), logLaplacian g⟫_ℂ := by
  have hpi : (((2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  have h1 := inner_paperFourierLp (logLaplacianPowThreeHalves f)
    (logLaplacianSqrt (YSpace.yIncl (by norm_num) g))
  have h2 := inner_paperFourierLp (logLaplacian (YSpace.yIncl (by norm_num) f)) (logLaplacian g)
  apply mul_left_cancel₀ hpi
  rw [← h1, ← h2, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_paperFourierLp_logLaplacianPowThreeHalves f,
    coeFn_paperFourierLp_logLaplacianSqrt (YSpace.yIncl (by norm_num) g),
    coeFn_paperFourierLp_logLaplacian (YSpace.yIncl (by norm_num) f),
    coeFn_paperFourierLp_logLaplacian g] with ξ h1f h1g h2f h2g
  rw [h1f, h1g, h2f, h2g, RCLike.inner_apply, RCLike.inner_apply, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, YSpace.toLp_yIncl, YSpace.toLp_yIncl]
  have hprod : (Real.sqrt (logWeight ξ) : ℂ) * ((logWeight ξ ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
      (logWeight ξ : ℂ) * (logWeight ξ : ℂ) := by
    norm_cast
    rw [Real.sqrt_eq_rpow]
    rcases eq_or_lt_of_le (logWeight_nonneg ξ) with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), zero_mul, zero_mul]
    · rw [← Real.rpow_add hpos, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num,
        Real.rpow_natCast, sq]
  calc
    (Real.sqrt (logWeight ξ) : ℂ) * paperFourierLp n g.toLp ξ *
        (((logWeight ξ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ))
      = ((Real.sqrt (logWeight ξ) : ℂ) * ((logWeight ξ ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
          (paperFourierLp n g.toLp ξ * starRingEnd ℂ (paperFourierLp n f.toLp ξ)) := by ring
    _ = ((logWeight ξ : ℂ) * (logWeight ξ : ℂ)) *
          (paperFourierLp n g.toLp ξ * starRingEnd ℂ (paperFourierLp n f.toLp ξ)) := by rw [hprod]
    _ = (logWeight ξ : ℂ) * paperFourierLp n g.toLp ξ *
          ((logWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ)) := by ring

/-- The `Y^1` inner product scaled by `(2π)^{-n}` equals
`(f, g)_{L²} + (L^{1/2} f, L^{1/2} g)_{L²}`. -/
theorem inner_ySpace_one_eq {n : ℕ} (f g : YSpace n 1) :
    (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ * ⟪f, g⟫_ℂ =
      ⟪f.toLp, g.toLp⟫_ℂ + ⟪logLaplacianSqrt f, logLaplacianSqrt g⟫_ℂ := by
  have hpi : (((2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  have hL2 : ⟪f.toLp, g.toLp⟫_ℂ =
      (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ *
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          starRingEnd ℂ (paperFourierLp n f.toLp ξ) * paperFourierLp n g.toLp ξ := by
    have hpl := inner_paperFourierLp f.toLp g.toLp
    rw [show ⟪f.toLp, g.toLp⟫_ℂ =
        (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ * ⟪paperFourierLp n f.toLp, paperFourierLp n g.toLp⟫_ℂ
      from by rw [hpl, inv_mul_cancel_left₀ hpi], L2.inner_def]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, mul_comm]
  rw [YSpace.inner_eq_integral, hL2, inner_logLaplacianSqrt, ← mul_add]
  congr 1
  have hint1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      starRingEnd ℂ (paperFourierLp n f.toLp ξ) * paperFourierLp n g.toLp ξ) := by
    have h := L2.integrable_inner (𝕜 := ℂ) (paperFourierLp n f.toLp) (paperFourierLp n g.toLp)
    exact h.congr (Eventually.of_forall fun ξ ↦ by dsimp only; rw [RCLike.inner_apply, mul_comm])
  have hint2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (logWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ) *
        paperFourierLp n g.toLp ξ) := by
    have h := L2.integrable_inner (𝕜 := ℂ) (paperFourierLp n (logLaplacianSqrt f))
      (paperFourierLp n (logLaplacianSqrt g))
    refine h.congr ?_
    filter_upwards [coeFn_paperFourierLp_logLaplacianSqrt f,
      coeFn_paperFourierLp_logLaplacianSqrt g] with ξ hf hg
    rw [hf, hg, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hsq : (Real.sqrt (logWeight ξ) : ℂ) * (Real.sqrt (logWeight ξ) : ℂ) =
        (logWeight ξ : ℂ) := by norm_cast; exact Real.mul_self_sqrt (logWeight_nonneg ξ)
    calc
      (Real.sqrt (logWeight ξ) : ℂ) * paperFourierLp n g.toLp ξ *
          ((Real.sqrt (logWeight ξ) : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ))
        = ((Real.sqrt (logWeight ξ) : ℂ) * (Real.sqrt (logWeight ξ) : ℂ)) *
            starRingEnd ℂ (paperFourierLp n f.toLp ξ) * paperFourierLp n g.toLp ξ := by ring
      _ = (logWeight ξ : ℂ) * starRingEnd ℂ (paperFourierLp n f.toLp ξ) *
            paperFourierLp n g.toLp ξ := by rw [hsq]
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Real.rpow_one, shiftedLogWeight_def, logWeight_def]
  push_cast
  ring

end Papers.arxiv_2104_08468
