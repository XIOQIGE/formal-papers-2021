module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# One-Dimensional Mode Operators, Biot–Savart Inversion, and Agmon Bounds

Mode-by-mode functional-analytic operators on $L^2(\mathbb{R}; \mathbb{C})$ for horizontal Fourier
modes of linearized 2D planar Poiseuille flow on $\mathbb{T} \times \mathbb{R}$, built on
`MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ` under standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Space, conjugation, multipliers: `ModeL2`, `modeFourier`, `modeConj`, `modeFourierMultiplier`
- Sobolev predicates and differential operators: `MemModeH1`, `MemModeH2`, `modeDerivY`,
  `modeDerivY2`, `modeLaplacian`, `norm_modeLaplacian_sq`, `inner_modeLaplacian_left`
- Inverse Laplacian and Biot–Savart ($j \ne 0$): `invModeLaplacian`, `modeStreamDx`,
  `modeStreamDy`, `norm_modeStreamGrad_sq_le`, `norm_sq_le_modeStreamGrad_mul_grad`
- Spatial weights, Poiseuille operator, classical/weak derivatives, $C^1$ product rule:
  `MemModeY`, `MemModeY2`, `modeMulY`, `modeMulY2`, `MemModePoiseuilleDomain`,
  `modePoiseuilleApply`, `re_inner_modePoiseuilleApply_self`, `dense_memModePoiseuilleDomain`,
  `memModeH1_iff_weakDeriv`, `memModeH1_mul_of_contDiff_bounded`
- Sharp 1D Agmon and Biot–Savart $L^\infty$ bounds: `eLpNorm_top_sq_le_norm_mul_modeDerivY`,
  `eLpNorm_top_modeStreamGrad_sq_le`, `eLpNorm_top_modeStreamGrad_sq_le_of_memModeH1`
- Witnesses: `modeGaussian`, `memModePoiseuilleDomain_modeGaussian`, `exists_not_memModeH1`

## Source correspondence

- Mode notation $\nabla_k = (ik, \partial_y)$, $\Delta_k = -k^2 + \partial_y^2$ (ll. 150–155)
  and `\eqref{IVP linearized}` (ll. 176–185): `modeDerivY`, `modeLaplacian`, `invModeLaplacian`,
  `modeStreamDx`, `modeStreamDy`, `modePoiseuilleApply`, `re_inner_modePoiseuilleApply_self`
- 1D Agmon and Biot–Savart $L^\infty$ bounds `\eqref{prima stima grad psi}` (l. 414) and
  `\eqref{seconda stima grad psi}` (l. 418): `eLpNorm_top_sq_le_norm_mul_modeDerivY`,
  `eLpNorm_top_modeStreamGrad_sq_le`, `eLpNorm_top_modeStreamGrad_sq_le_of_memModeH1`

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter
open scoped ENNReal FourierTransform InnerProductSpace
/-! ### 1. Mode Hilbert Space, Unitary Fourier Transform, Conjugation, and Multipliers -/
/-- The complex Hilbert space $L^2(\mathbb{R}; \mathbb{C})$ carrying a single horizontal mode. -/
abbrev ModeL2 : Type := Lp ℂ 2 (volume : Measure ℝ)
/-- The unitary $L^2$ Fourier transform on `ModeL2`. -/
abbrev modeFourier : ModeL2 ≃ₗᵢ[ℂ] ModeL2 := MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ
/-- Pointwise complex conjugation on `ModeL2` as a continuous $\mathbb{R}$-linear operator. -/
def modeConj : ModeL2 →L[ℝ] ModeL2 :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)
lemma modeConj_def :
    modeConj = Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ) := rfl
/-- Almost-everywhere evaluation formula for `modeConj`. -/
theorem coeFn_modeConj (w : ModeL2) :
    (modeConj w : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ starRingEnd ℂ (w y) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL w
/-- Complex conjugation preserves the $L^2$ norm on `ModeL2`. -/
@[simp, grind =] theorem norm_modeConj (w : ModeL2) : ‖modeConj w‖ = ‖w‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  exact (eLpNorm_congr_ae (coeFn_modeConj w)).trans <| eLpNorm_congr_norm_ae
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w))
    (Lp.aestronglyMeasurable w) (.of_forall fun y ↦ by simp)
/-- Complex conjugation on `ModeL2` is an involution. -/
@[simp, grind =] theorem modeConj_modeConj (w : ModeL2) : modeConj (modeConj w) = w :=
  Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_modeConj (modeConj w), coeFn_modeConj w] with y h1 h2
    rw [h1, h2, RingHomCompTriple.comp_apply, RingHom.id_apply]
/-- Complex conjugation is conjugate-linear with respect to complex scalar multiplication. -/
theorem modeConj_smul_complex (c : ℂ) (w : ModeL2) :
    modeConj (c • w) = starRingEnd ℂ c • modeConj w := Lp.ext_iff.mpr <| by
  filter_upwards [coeFn_modeConj (c • w), Lp.coeFn_smul c w,
    Lp.coeFn_smul (starRingEnd ℂ c) (modeConj w), coeFn_modeConj w] with y h1 h2 h3 h4
  simp [h1, h2, h3, h4]
/-- Complex conjugation swaps arguments in the complex $L^2$ inner product. -/
theorem inner_modeConj (u v : ModeL2) : ⟪modeConj u, modeConj v⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_modeConj u, coeFn_modeConj v] with y hu hv
  rw [hu, hv]; simp [RCLike.inner_apply, mul_comm]
private lemma ae_eq_comp_neg {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    (fun ξ : ℝ ↦ f (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ g (-ξ) := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (show (-1 : ℝ) ≠ 0 by norm_num)).ae_eq_comp h] with ξ hξ
  simpa only [Function.comp_apply, neg_smul, one_smul] using hξ
private def modeReflect : ModeL2 →ₗᵢ[ℂ] ModeL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (Neg.neg : ℝ → ℝ) (Measure.measurePreserving_neg volume)
private theorem coeFn_modeReflect (w : ModeL2) :
    (modeReflect w : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦ w (-ξ) :=
  Lp.coeFn_compMeasurePreserving w (Measure.measurePreserving_neg volume)
private lemma coeFn_modeFourier_toLp {g : ℝ → ℂ} (hg1 : Integrable g volume)
    (hg2 : MemLp g 2 volume) : (modeFourier (hg2.toLp g) : ℝ → ℂ) =ᵐ[volume] 𝓕 g :=
  hg1.coeFn_fourier_toLp hg2
private theorem modeFourier_modeConj_eq (w : ModeL2) :
    modeFourier (modeConj w) = modeConj (modeReflect (modeFourier w)) := by
  refine DenseRange.induction_on
    (p := fun g ↦ modeFourier (modeConj g) = modeConj (modeReflect (modeFourier g)))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) w
    (isClosed_eq (modeFourier.continuous.comp modeConj.continuous) (modeConj.continuous.comp
      (modeReflect.continuous.comp modeFourier.continuous))) fun φ ↦ ?_
  change modeFourier (modeConj (φ.toLp 2 volume)) =
    modeConj (modeReflect (modeFourier (φ.toLp 2 volume)))
  have hg1 : Integrable (fun y : ℝ ↦ starRingEnd ℂ (φ y)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp φ.integrable
  have hg2 : MemLp (fun y : ℝ ↦ starRingEnd ℂ (φ y)) 2 volume :=
    (φ.memLp 2 volume).mono hg1.aestronglyMeasurable (.of_forall fun y ↦ by simp)
  have hconj : modeConj (φ.toLp 2 volume) = hg2.toLp _ := Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_modeConj (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
      hg2.coeFn_toLp] with y h1 h2 h3; rw [h1, h2, h3]
  have hφ : φ.toLp 2 volume = (φ.memLp 2 volume).toLp (φ : ℝ → ℂ) :=
    Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
  refine Lp.ext_iff.mpr ?_
  filter_upwards [hconj ▸ coeFn_modeFourier_toLp hg1 hg2,
    coeFn_modeConj (modeReflect (modeFourier (φ.toLp 2 volume))),
    coeFn_modeReflect (modeFourier (φ.toLp 2 volume)),
    ae_eq_comp_neg (hφ ▸ coeFn_modeFourier_toLp φ.integrable (φ.memLp 2 volume))]
    with ξ hξL hξ1 hξ2 hξ3
  rw [hξL, hξ1, hξ2, hξ3, Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]; congr 2
  simp only [inner_neg_right, Complex.ofReal_neg, neg_neg, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, mul_neg]
/-- Fourier transform of a conjugated mode:
$\widehat{\bar{w}}(\xi) = \overline{\hat{w}(-\xi)}$ almost everywhere. -/
theorem coeFn_modeFourier_modeConj (w : ModeL2) :
    (modeFourier (modeConj w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ starRingEnd ℂ (modeFourier w (-ξ)) := by
  rw [modeFourier_modeConj_eq]
  filter_upwards [coeFn_modeConj (modeReflect (modeFourier w)),
    coeFn_modeReflect (modeFourier w)] with ξ h1 h2
  rw [h1, h2]
private lemma norm_sq_eq_integral (w : ModeL2) : ‖w‖ ^ 2 = ∫ y : ℝ, ‖w y‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) w, L2.inner_def, ← integral_re (L2.integrable_inner w w)]
  exact integral_congr_ae (.of_forall fun y ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (w y))
private lemma norm_sq_eq_integral_fourier (w : ModeL2) :
    ‖w‖ ^ 2 = ∫ ξ : ℝ, ‖modeFourier w ξ‖ ^ 2 := by
  rw [← modeFourier.norm_map w, norm_sq_eq_integral]
private lemma integrable_sq_norm_fourier (w : ModeL2) :
    Integrable (fun ξ : ℝ ↦ ‖modeFourier w ξ‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
private lemma modeEq_of_fourier_ae {u v : ModeL2}
    (h : (modeFourier u : ℝ → ℂ) =ᵐ[volume] modeFourier v) : u = v :=
  modeFourier.injective (Lp.ext_iff.mpr h)
private lemma real_smul_eq_complex_smul (c : ℝ) (w : ModeL2) : c • w = (c : ℂ) • w :=
  Lp.ext_iff.mpr <| by
    filter_upwards [Lp.coeFn_smul c w, Lp.coeFn_smul (c : ℂ) w] with y h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
private lemma mul_conj_eq_norm_sq (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.conj_mul']; norm_cast
/-- Bounded Fourier multiplier $w \mapsto \mathcal{F}^{-1}(m \cdot \mathcal{F} w)$ on `ModeL2` for
an essentially bounded measurable symbol $m : \mathbb{R} \to \mathbb{C}$. -/
def modeFourierMultiplier (m : ℝ → ℂ) (hm_meas : AEStronglyMeasurable m volume)
    (M : ℝ) (hM : 0 ≤ M) (hm_bound : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ M) : ModeL2 →L[ℂ] ModeL2 :=
  have hmem : ∀ w : ModeL2, MemLp (fun ξ : ℝ ↦ m ξ * modeFourier w ξ) 2 volume := fun w ↦
    ((Lp.memLp (modeFourier w)).const_smul M).mono (hm_meas.mul (Lp.aestronglyMeasurable _)) <| by
      filter_upwards [hm_bound] with ξ hξ
      rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun w ↦ modeFourier.symm ((hmem w).toLp (fun ξ : ℝ ↦ m ξ * modeFourier w ξ))
      map_add' := fun u v ↦ modeFourier.injective <| by
        conv_lhs => rw [modeFourier.apply_symm_apply]
        conv_rhs => rw [map_add, modeFourier.apply_symm_apply, modeFourier.apply_symm_apply]
        apply Lp.ext_iff.mpr
        filter_upwards [(hmem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _), (hmem u).coeFn_toLp,
          (hmem v).coeFn_toLp,
          map_add modeFourier u v ▸ Lp.coeFn_add (modeFourier u) (modeFourier v)]
          with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c w ↦ modeFourier.injective <| by
        rw [RingHom.id_apply]; conv_lhs => rw [modeFourier.apply_symm_apply]
        conv_rhs => rw [map_smul, modeFourier.apply_symm_apply]
        apply Lp.ext_iff.mpr
        filter_upwards [(hmem (c • w)).coeFn_toLp, Lp.coeFn_smul c ((hmem w).toLp _),
          (hmem w).coeFn_toLp, map_smul modeFourier c w ▸ Lp.coeFn_smul c (modeFourier w)]
          with ξ h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    M fun w ↦ by
      change ‖modeFourier.symm ((hmem w).toLp (fun ξ : ℝ ↦ m ξ * modeFourier w ξ))‖ ≤ M * ‖w‖
      rw [modeFourier.symm.norm_map, Lp.norm_def, ← modeFourier.norm_map w, Lp.norm_def]
      have he : eLpNorm ((hmem w).toLp (fun ξ : ℝ ↦ m ξ * modeFourier w ξ)) 2 volume ≤
          ENNReal.ofReal M * eLpNorm (modeFourier w) 2 volume :=
        (eLpNorm_congr_ae (hmem w).coeFn_toLp).trans_le <|
          (eLpNorm_mono_ae (g := M • (modeFourier w : ℝ → ℂ)) (hmem w).aestronglyMeasurable <| by
            filter_upwards [hm_bound] with ξ hξ
            rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM]
            exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)).trans_eq <| by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]
      have hle := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) he
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hle
section MultiplierAPI
variable (m : ℝ → ℂ) (hm_meas : AEStronglyMeasurable m volume) (M : ℝ) (hM : 0 ≤ M)
variable (hm_bound : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ M)
/-- Almost-everywhere Fourier-side formula for `modeFourierMultiplier`. -/
theorem coeFn_modeFourier_modeFourierMultiplier (w : ModeL2) :
    (modeFourier (modeFourierMultiplier m hm_meas M hM hm_bound w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ m ξ * modeFourier w ξ := by
  unfold modeFourierMultiplier
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [modeFourier.apply_symm_apply]; exact MemLp.coeFn_toLp _
/-- Operator-norm bound for a bounded Fourier multiplier on `ModeL2`. -/
theorem norm_modeFourierMultiplier_le : ‖modeFourierMultiplier m hm_meas M hM hm_bound‖ ≤ M := by
  unfold modeFourierMultiplier; exact LinearMap.mkContinuous_norm_le _ hM _
end MultiplierAPI
/-! ### 2. Frequency-Space Sobolev Predicates and Differential Operators -/
section WeightHelpers
variable (g : ℝ → ℂ) {u v w a b ab an ac z : ModeL2}
private lemma memLp_weight_zero : MemLp (fun x ↦ g x * (0 : ModeL2) x) 2 volume :=
  (MemLp.zero (p := 2) (μ := volume)).ae_eq <|
    (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).mono fun x hx ↦ by dsimp only; rw [hx]; simp
private lemma memLp_weight_add (hu : MemLp (fun x ↦ g x * u x) 2 volume)
    (hv : MemLp (fun x ↦ g x * v x) 2 volume) : MemLp (fun x ↦ g x * (u + v) x) 2 volume :=
  (hu.add hv).ae_eq <| by
    filter_upwards [Lp.coeFn_add u v] with x hx; simp only [Pi.add_apply, hx, mul_add]
private lemma memLp_weight_neg (hw : MemLp (fun x ↦ g x * w x) 2 volume) :
    MemLp (fun x ↦ g x * (-w) x) 2 volume :=
  hw.neg.ae_eq <| (Lp.coeFn_neg w).mono fun x hx ↦ by simp only [Pi.neg_apply, hx, mul_neg]
private lemma memLp_weight_smul (c : ℂ) (hw : MemLp (fun x ↦ g x * w x) 2 volume) :
    MemLp (fun x ↦ g x * (c • w) x) 2 volume := (hw.const_smul c).ae_eq <| by
  filter_upwards [Lp.coeFn_smul c w] with x hx; simp only [Pi.smul_apply, smul_eq_mul, hx]; ring
private lemma memLp_linear_of_sq (hw : MemLp (fun x : ℝ ↦ ((x : ℂ) ^ 2) * w x) 2 volume) :
    MemLp (fun x : ℝ ↦ (x : ℂ) * w x) 2 volume :=
  ((Lp.memLp w).norm.add hw.norm).mono'
    (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w))
    (.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, ← one_add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (|x| - 1)]) (norm_nonneg _))
private lemma ae_mul_zero (hz : (z : ℝ → ℂ) =ᵐ[volume] fun x ↦ g x * (0 : ModeL2) x) : z = 0 :=
  Lp.ext_iff.mpr <| by
    filter_upwards [hz, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2; rw [h1, h2]; simp
private lemma ae_mul_add (hab : (ab : ℝ → ℂ) =ᵐ[volume] fun x ↦ g x * (u + v) x)
    (ha : (a : ℝ → ℂ) =ᵐ[volume] fun x ↦ g x * u x)
    (hb : (b : ℝ → ℂ) =ᵐ[volume] fun x ↦ g x * v x) : ab = a + b := Lp.ext_iff.mpr <| by
  filter_upwards [hab, Lp.coeFn_add a b, ha, hb, Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
private lemma ae_mul_neg (han : (an : ℝ → ℂ) =ᵐ[volume] fun x ↦ g x * (-w) x)
    (ha : (a : ℝ → ℂ) =ᵐ[volume] fun x ↦ g x * w x) : an = -a := Lp.ext_iff.mpr <| by
  filter_upwards [han, Lp.coeFn_neg a, ha, Lp.coeFn_neg w] with x h1 h2 h3 h4
  rw [h1, h2, Pi.neg_apply, h3, h4, Pi.neg_apply, mul_neg]
private lemma ae_mul_smul (c : ℂ) (hac : (ac : ℝ → ℂ) =ᵐ[volume] fun x ↦ g x * (c • w) x)
    (ha : (a : ℝ → ℂ) =ᵐ[volume] fun x ↦ g x * w x) : ac = c • a := Lp.ext_iff.mpr <| by
  filter_upwards [hac, Lp.coeFn_smul c a, ha, Lp.coeFn_smul c w] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
private lemma fourier_mul_zero
    (hz : (modeFourier z : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ g ξ * modeFourier 0 ξ) : z = 0 :=
  modeFourier.injective <| by rw [map_zero] at hz ⊢; exact ae_mul_zero g hz
private lemma fourier_mul_add
    (hab : (modeFourier ab : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ g ξ * modeFourier (u + v) ξ)
    (ha : (modeFourier a : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ g ξ * modeFourier u ξ)
    (hb : (modeFourier b : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ g ξ * modeFourier v ξ) : ab = a + b :=
  modeFourier.injective <| by rw [map_add] at hab ⊢; exact ae_mul_add g hab ha hb
private lemma fourier_mul_neg
    (han : (modeFourier an : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ g ξ * modeFourier (-w) ξ)
    (ha : (modeFourier a : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ g ξ * modeFourier w ξ) : an = -a :=
  modeFourier.injective <| by rw [map_neg] at han ⊢; exact ae_mul_neg g han ha
private lemma fourier_mul_smul (c : ℂ)
    (hac : (modeFourier ac : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ g ξ * modeFourier (c • w) ξ)
    (ha : (modeFourier a : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ g ξ * modeFourier w ξ) : ac = c • a :=
  modeFourier.injective <| by rw [map_smul] at hac ⊢; exact ae_mul_smul g c hac ha
end WeightHelpers
/-- Frequency-space $H^1(\mathbb{R})$ membership predicate: $\xi \hat{w}(\xi) \in L^2$. -/
def MemModeH1 (w : ModeL2) : Prop := MemLp (fun ξ : ℝ ↦ (ξ : ℂ) * modeFourier w ξ) 2 volume
@[simp, grind =] lemma memModeH1_iff (w : ModeL2) :
    MemModeH1 w ↔ MemLp (fun ξ : ℝ ↦ (ξ : ℂ) * modeFourier w ξ) 2 volume := Iff.rfl
/-- Frequency-space $H^2(\mathbb{R})$ membership predicate: $\xi^2 \hat{w}(\xi) \in L^2$. -/
def MemModeH2 (w : ModeL2) : Prop := MemLp (fun ξ : ℝ ↦ ((ξ : ℂ) ^ 2) * modeFourier w ξ) 2 volume
@[simp, grind =] lemma memModeH2_iff (w : ModeL2) :
    MemModeH2 w ↔ MemLp (fun ξ : ℝ ↦ ((ξ : ℂ) ^ 2) * modeFourier w ξ) 2 volume := Iff.rfl
/-- Every $H^2$ mode belongs to $H^1$. -/
theorem memModeH1_of_memModeH2 {w : ModeL2} (hw : MemModeH2 w) : MemModeH1 w :=
  memLp_linear_of_sq hw
/-- First vertical derivative $\partial_y$ on `ModeL2` (multiplier $2\pi i \xi$ on `MemModeH1`,
totalized to `0` outside). -/
def modeDerivY (w : ModeL2) : ModeL2 :=
  @dite ModeL2 (MemModeH1 w) (Classical.propDecidable _)
    (fun h ↦ modeFourier.symm ((h.const_mul (2 * Real.pi * Complex.I)).toLp
      (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I) * ((ξ : ℂ) * modeFourier w ξ)))) (fun _ ↦ 0)
/-- Second vertical derivative $\partial_y^2$ on `ModeL2` (multiplier $-(2\pi \xi)^2$ on
`MemModeH2`, totalized to `0` outside). -/
def modeDerivY2 (w : ModeL2) : ModeL2 :=
  @dite ModeL2 (MemModeH2 w) (Classical.propDecidable _)
    (fun h ↦ modeFourier.symm
      (((h.const_mul (-(((2 * Real.pi : ℝ) : ℂ) ^ 2))).ae_eq
        (.of_forall fun ξ ↦ by push_cast; ring)).toLp
        (fun ξ : ℝ ↦ -(((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) * modeFourier w ξ)))
    (fun _ ↦ 0)
section SobolevAndDerivAPI
variable {u v w : ModeL2}
theorem memModeH1_zero : MemModeH1 0 := by rw [memModeH1_iff, map_zero]; exact memLp_weight_zero _
theorem memModeH1_add (hu : MemModeH1 u) (hv : MemModeH1 v) : MemModeH1 (u + v) := by
  rw [memModeH1_iff, map_add]; exact memLp_weight_add _ hu hv
theorem memModeH1_neg (hw : MemModeH1 w) : MemModeH1 (-w) := by
  rw [memModeH1_iff, map_neg]; exact memLp_weight_neg _ hw
theorem memModeH1_sub (hu : MemModeH1 u) (hv : MemModeH1 v) : MemModeH1 (u - v) :=
  sub_eq_add_neg u v ▸ memModeH1_add hu (memModeH1_neg hv)
theorem memModeH1_smul (c : ℂ) (hw : MemModeH1 w) : MemModeH1 (c • w) := by
  rw [memModeH1_iff, map_smul]; exact memLp_weight_smul _ c hw
theorem memModeH1_smul_real (c : ℝ) (hw : MemModeH1 w) : MemModeH1 (c • w) :=
  real_smul_eq_complex_smul c w ▸ memModeH1_smul (c : ℂ) hw
theorem memModeH1_modeConj (hw : MemModeH1 w) : MemModeH1 (modeConj w) :=
  (hw.comp_measurePreserving (Measure.measurePreserving_neg volume)).mono
    (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) <| by
      filter_upwards [coeFn_modeFourier_modeConj w] with ξ hξ; rw [hξ]; simp
theorem memModeH2_zero : MemModeH2 0 := by rw [memModeH2_iff, map_zero]; exact memLp_weight_zero _
theorem memModeH2_add (hu : MemModeH2 u) (hv : MemModeH2 v) : MemModeH2 (u + v) := by
  rw [memModeH2_iff, map_add]; exact memLp_weight_add _ hu hv
theorem memModeH2_neg (hw : MemModeH2 w) : MemModeH2 (-w) := by
  rw [memModeH2_iff, map_neg]; exact memLp_weight_neg _ hw
theorem memModeH2_sub (hu : MemModeH2 u) (hv : MemModeH2 v) : MemModeH2 (u - v) :=
  sub_eq_add_neg u v ▸ memModeH2_add hu (memModeH2_neg hv)
theorem memModeH2_smul (c : ℂ) (hw : MemModeH2 w) : MemModeH2 (c • w) := by
  rw [memModeH2_iff, map_smul]; exact memLp_weight_smul _ c hw
theorem memModeH2_smul_real (c : ℝ) (hw : MemModeH2 w) : MemModeH2 (c • w) :=
  real_smul_eq_complex_smul c w ▸ memModeH2_smul (c : ℂ) hw
theorem memModeH2_modeConj (hw : MemModeH2 w) : MemModeH2 (modeConj w) :=
  (hw.comp_measurePreserving (Measure.measurePreserving_neg volume)).mono
    ((Complex.continuous_ofReal.pow 2).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) <| by
      filter_upwards [coeFn_modeFourier_modeConj w] with ξ hξ; rw [hξ]; simp
/-- Almost-everywhere Fourier-side formula for `modeDerivY` on `MemModeH1`. -/
theorem coeFn_modeFourier_modeDerivY (hw : MemModeH1 w) :
    (modeFourier (modeDerivY w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) * modeFourier w ξ := by
  rw [modeDerivY, dite_eq_left hw, modeFourier.apply_symm_apply]
  filter_upwards [(hw.const_mul (2 * Real.pi * Complex.I)).coeFn_toLp] with ξ hξ
  rw [hξ]; ring
@[simp] theorem modeDerivY_zero : modeDerivY 0 = 0 :=
  fourier_mul_zero (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ))
    (coeFn_modeFourier_modeDerivY memModeH1_zero)
theorem modeDerivY_add (hu : MemModeH1 u) (hv : MemModeH1 v) :
    modeDerivY (u + v) = modeDerivY u + modeDerivY v :=
  fourier_mul_add (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ))
    (coeFn_modeFourier_modeDerivY (memModeH1_add hu hv))
    (coeFn_modeFourier_modeDerivY hu) (coeFn_modeFourier_modeDerivY hv)
theorem modeDerivY_neg (hw : MemModeH1 w) : modeDerivY (-w) = -modeDerivY w :=
  fourier_mul_neg (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ))
    (coeFn_modeFourier_modeDerivY (memModeH1_neg hw)) (coeFn_modeFourier_modeDerivY hw)
theorem modeDerivY_sub (hu : MemModeH1 u) (hv : MemModeH1 v) :
    modeDerivY (u - v) = modeDerivY u - modeDerivY v := by
  rw [sub_eq_add_neg, modeDerivY_add hu (memModeH1_neg hv), modeDerivY_neg hv, sub_eq_add_neg]
theorem modeDerivY_smul (c : ℂ) (hw : MemModeH1 w) : modeDerivY (c • w) = c • modeDerivY w :=
  fourier_mul_smul (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ)) c
    (coeFn_modeFourier_modeDerivY (memModeH1_smul c hw)) (coeFn_modeFourier_modeDerivY hw)
theorem modeDerivY_modeConj (hw : MemModeH1 w) :
    modeDerivY (modeConj w) = modeConj (modeDerivY w) := modeEq_of_fourier_ae <| by
  filter_upwards [coeFn_modeFourier_modeDerivY (memModeH1_modeConj hw),
    coeFn_modeFourier_modeConj (modeDerivY w), coeFn_modeFourier_modeConj w,
    ae_eq_comp_neg (coeFn_modeFourier_modeDerivY hw)] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    map_neg]; ring
/-- Skew-symmetry: $\langle \partial_y u, v \rangle = -\langle u, \partial_y v \rangle$. -/
theorem inner_modeDerivY_left (hu : MemModeH1 u) (hv : MemModeH1 v) :
    ⟪modeDerivY u, v⟫_ℂ = -⟪u, modeDerivY v⟫_ℂ := by
  rw [← modeFourier.inner_map_map (modeDerivY u) v, ← modeFourier.inner_map_map u (modeDerivY v),
    L2.inner_def, L2.inner_def, ← integral_neg]; refine integral_congr_ae ?_
  filter_upwards [coeFn_modeFourier_modeDerivY hu, coeFn_modeFourier_modeDerivY hv] with ξ h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
/-- Skew-symmetry corollary: $\mathrm{Re}\,\langle \partial_y w, w \rangle = 0$ for $w \in H^1$. -/
theorem re_inner_modeDerivY_self (hw : MemModeH1 w) : (⟪modeDerivY w, w⟫_ℂ).re = 0 := by
  have h := inner_modeDerivY_left hw hw; rw [← inner_conj_symm w (modeDerivY w)] at h
  have hre := congrArg Complex.re h; simp only [Complex.neg_re, Complex.conj_re] at hre; linarith
/-- Characterization of $H^2$ via $H^1$: $w \in H^2$ iff $w \in H^1$ and $\partial_y w \in H^1$. -/
theorem memModeH2_iff_memModeH1_modeDerivY :
    MemModeH2 w ↔ MemModeH1 w ∧ MemModeH1 (modeDerivY w) :=
  ⟨fun hw2 ↦ ⟨memModeH1_of_memModeH2 hw2, (hw2.const_mul (2 * Real.pi * Complex.I)).ae_eq <| by
      filter_upwards [coeFn_modeFourier_modeDerivY (memModeH1_of_memModeH2 hw2)] with ξ hξ
      rw [hξ]; ring⟩,
   fun ⟨hw1, hdw⟩ ↦ (hdw.const_mul ((2 * Real.pi * Complex.I)⁻¹)).ae_eq <| by
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      filter_upwards [coeFn_modeFourier_modeDerivY hw1] with ξ hξ
      rw [hξ, show (2 * Real.pi * Complex.I)⁻¹ *
            ((ξ : ℂ) * ((2 * Real.pi * Complex.I * (ξ : ℂ)) * modeFourier w ξ)) =
          ((2 * Real.pi * Complex.I)⁻¹ * (2 * Real.pi * Complex.I)) *
            ((ξ : ℂ) ^ 2 * modeFourier w ξ) by ring, inv_mul_cancel₀ hpi, one_mul]⟩
/-- Almost-everywhere Fourier-side formula for `modeDerivY2` on `MemModeH2`. -/
theorem coeFn_modeFourier_modeDerivY2 (hw : MemModeH2 w) :
    (modeFourier (modeDerivY2 w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ -(((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) * modeFourier w ξ := by
  rw [modeDerivY2, dite_eq_left hw, modeFourier.apply_symm_apply]
  exact MemLp.coeFn_toLp _
/-- Consistency identity $\partial_y^2 w = \partial_y (\partial_y w)$ for $w \in H^2$. -/
theorem modeDerivY2_eq_modeDerivY_modeDerivY (hw : MemModeH2 w) :
    modeDerivY2 w = modeDerivY (modeDerivY w) := modeEq_of_fourier_ae <| by
  have ⟨hw1, hdw⟩ := memModeH2_iff_memModeH1_modeDerivY.mp hw
  filter_upwards [coeFn_modeFourier_modeDerivY2 hw, coeFn_modeFourier_modeDerivY hdw,
    coeFn_modeFourier_modeDerivY hw1] with ξ h1 h2 h3
  rw [h1, h2, h3]
  have halg : (2 * Real.pi * Complex.I * (ξ : ℂ)) * (2 * Real.pi * Complex.I * (ξ : ℂ)) =
      -(((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) := by
    push_cast; linear_combination ((2 * Real.pi * (ξ : ℂ)) ^ 2) * Complex.I_mul_I
  rw [← mul_assoc, halg]
@[simp] theorem modeDerivY2_zero : modeDerivY2 0 = 0 :=
  fourier_mul_zero (fun ξ : ℝ ↦ -(((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2))
    (coeFn_modeFourier_modeDerivY2 memModeH2_zero)
theorem modeDerivY2_add (hu : MemModeH2 u) (hv : MemModeH2 v) :
    modeDerivY2 (u + v) = modeDerivY2 u + modeDerivY2 v :=
  fourier_mul_add (fun ξ : ℝ ↦ -(((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2))
    (coeFn_modeFourier_modeDerivY2 (memModeH2_add hu hv))
    (coeFn_modeFourier_modeDerivY2 hu) (coeFn_modeFourier_modeDerivY2 hv)
theorem modeDerivY2_neg (hw : MemModeH2 w) : modeDerivY2 (-w) = -modeDerivY2 w :=
  fourier_mul_neg (fun ξ : ℝ ↦ -(((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2))
    (coeFn_modeFourier_modeDerivY2 (memModeH2_neg hw)) (coeFn_modeFourier_modeDerivY2 hw)
theorem modeDerivY2_sub (hu : MemModeH2 u) (hv : MemModeH2 v) :
    modeDerivY2 (u - v) = modeDerivY2 u - modeDerivY2 v := by
  rw [sub_eq_add_neg, modeDerivY2_add hu (memModeH2_neg hv), modeDerivY2_neg hv, sub_eq_add_neg]
theorem modeDerivY2_smul (c : ℂ) (hw : MemModeH2 w) : modeDerivY2 (c • w) = c • modeDerivY2 w :=
  fourier_mul_smul (fun ξ : ℝ ↦ -(((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2)) c
    (coeFn_modeFourier_modeDerivY2 (memModeH2_smul c hw)) (coeFn_modeFourier_modeDerivY2 hw)
theorem modeDerivY2_modeConj (hw : MemModeH2 w) :
    modeDerivY2 (modeConj w) = modeConj (modeDerivY2 w) := by
  have ⟨hw1, hdw⟩ := memModeH2_iff_memModeH1_modeDerivY.mp hw
  rw [modeDerivY2_eq_modeDerivY_modeDerivY (memModeH2_modeConj hw),
    modeDerivY2_eq_modeDerivY_modeDerivY hw, modeDerivY_modeConj hw1, modeDerivY_modeConj hdw]
/-- Integration by parts: $\langle \partial_y^2 u, v \rangle =
-\langle \partial_y u, \partial_y v \rangle$. -/
theorem inner_modeDerivY2_left (hu : MemModeH2 u) (hv : MemModeH1 v) :
    ⟪modeDerivY2 u, v⟫_ℂ = -⟪modeDerivY u, modeDerivY v⟫_ℂ :=
  modeDerivY2_eq_modeDerivY_modeDerivY hu ▸
    inner_modeDerivY_left (memModeH2_iff_memModeH1_modeDerivY.mp hu).2 hv
/-- Energy identity $\langle \partial_y^2 w, w \rangle = -\|\partial_y w\|^2$ for $w \in H^2$. -/
theorem inner_modeDerivY2_self (hw : MemModeH2 w) :
    ⟪modeDerivY2 w, w⟫_ℂ = -((‖modeDerivY w‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_modeDerivY2_left hw (memModeH1_of_memModeH2 hw)]; simp [inner_self_eq_norm_sq_to_K]
end SobolevAndDerivAPI
/-- Modewise Laplacian $\Delta_j = -j^2 + \partial_y^2$ on `ModeL2`. -/
def modeLaplacian (j : ℤ) (w : ModeL2) : ModeL2 := -((j : ℂ) ^ 2) • w + modeDerivY2 w
lemma modeLaplacian_def (j : ℤ) (w : ModeL2) :
    modeLaplacian j w = -((j : ℂ) ^ 2) • w + modeDerivY2 w := rfl
section ModeLaplacianAPI
variable (j : ℤ) {u v w : ModeL2}
/-- Explicit expansion of `modeLaplacian j w` for $w \in H^2$. -/
theorem modeLaplacian_eq (_hw : MemModeH2 w) :
    modeLaplacian j w = -((j : ℂ) ^ 2) • w + modeDerivY2 w := rfl
/-- Almost-everywhere Fourier-side formula for `modeLaplacian j w` on `MemModeH2`. -/
theorem coeFn_modeFourier_modeLaplacian (hw : MemModeH2 w) :
    (modeFourier (modeLaplacian j w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ -(((j : ℂ) ^ 2) + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) * modeFourier w ξ := by
  rw [modeLaplacian_def, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (-((j : ℂ) ^ 2) • modeFourier w) (modeFourier (modeDerivY2 w)),
    Lp.coeFn_smul (-((j : ℂ) ^ 2)) (modeFourier w), coeFn_modeFourier_modeDerivY2 hw]
    with ξ h1 h2 h3
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3]; ring
@[simp] theorem modeLaplacian_zero : modeLaplacian j 0 = 0 := by simp [modeLaplacian_def]
@[simp] theorem modeLaplacian_zero_mode (w : ModeL2) : modeLaplacian 0 w = modeDerivY2 w := by
  simp [modeLaplacian_def]
@[simp] theorem modeLaplacian_neg_mode (w : ModeL2) : modeLaplacian (-j) w = modeLaplacian j w := by
  simp [modeLaplacian_def]
theorem modeLaplacian_add (hu : MemModeH2 u) (hv : MemModeH2 v) :
    modeLaplacian j (u + v) = modeLaplacian j u + modeLaplacian j v := by
  simp only [modeLaplacian_def, smul_add, modeDerivY2_add hu hv]; abel
theorem modeLaplacian_neg (hw : MemModeH2 w) : modeLaplacian j (-w) = -modeLaplacian j w := by
  simp only [modeLaplacian_def, smul_neg, modeDerivY2_neg hw]; abel
theorem modeLaplacian_sub (hu : MemModeH2 u) (hv : MemModeH2 v) :
    modeLaplacian j (u - v) = modeLaplacian j u - modeLaplacian j v := by
  rw [sub_eq_add_neg, modeLaplacian_add j hu (memModeH2_neg hv), modeLaplacian_neg j hv,
    sub_eq_add_neg]
theorem modeLaplacian_smul (c : ℂ) (hw : MemModeH2 w) :
    modeLaplacian j (c • w) = c • modeLaplacian j w := by
  simp only [modeLaplacian_def, modeDerivY2_smul c hw, smul_add, smul_comm (-((j : ℂ) ^ 2)) c w]
theorem modeLaplacian_modeConj (hw : MemModeH2 w) :
    modeLaplacian j (modeConj w) = modeConj (modeLaplacian j w) := by
  rw [modeLaplacian_def, modeLaplacian_def, map_add, modeConj_smul_complex,
    modeDerivY2_modeConj hw]; simp
/-- Exact Plancherel expansion of $\|\Delta_j w\|^2$ for $w \in H^2$. -/
theorem norm_modeLaplacian_sq (hw : MemModeH2 w) :
    ‖modeLaplacian j w‖ ^ 2 =
      (j : ℝ) ^ 4 * ‖w‖ ^ 2 + 2 * (j : ℝ) ^ 2 * ‖modeDerivY w‖ ^ 2 + ‖modeDerivY2 w‖ ^ 2 := by
  have h01 : Integrable (fun ξ : ℝ ↦ (j : ℝ) ^ 4 * ‖modeFourier w ξ‖ ^ 2 +
      2 * (j : ℝ) ^ 2 * ‖modeFourier (modeDerivY w) ξ‖ ^ 2) volume :=
    ((integrable_sq_norm_fourier w).const_mul _).add
      ((integrable_sq_norm_fourier (modeDerivY w)).const_mul _)
  rw [norm_sq_eq_integral_fourier (modeLaplacian j w), norm_sq_eq_integral_fourier w,
    norm_sq_eq_integral_fourier (modeDerivY w), norm_sq_eq_integral_fourier (modeDerivY2 w),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_sq_norm_fourier w).const_mul _)
      ((integrable_sq_norm_fourier (modeDerivY w)).const_mul _),
    ← integral_add h01 (integrable_sq_norm_fourier (modeDerivY2 w))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_modeFourier_modeLaplacian j hw,
    coeFn_modeFourier_modeDerivY (memModeH1_of_memModeH2 hw),
    coeFn_modeFourier_modeDerivY2 hw] with ξ hL hD1 hD2
  rw [hL, hD1, hD2, show -(((j : ℂ) ^ 2) + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) =
      (-(((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ)) : ℂ) by push_cast; ring,
    show 2 * Real.pi * Complex.I * (ξ : ℂ) =
      Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) by push_cast; ring]
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]; ring
/-- Integration by parts for $\Delta_j$:
$\langle \Delta_j u, v \rangle = -(j^2 \langle u, v \rangle +
\langle \partial_y u, \partial_y v \rangle)$. -/
theorem inner_modeLaplacian_left (hu : MemModeH2 u) (hv : MemModeH1 v) :
    ⟪modeLaplacian j u, v⟫_ℂ =
      -((((j : ℝ) ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ + ⟪modeDerivY u, modeDerivY v⟫_ℂ) := by
  rw [modeLaplacian_def, inner_add_left, inner_smul_left, inner_modeDerivY2_left hu hv]
  simp only [map_neg, map_pow, map_intCast, Complex.ofReal_pow, Complex.ofReal_intCast]; ring
/-- Quadratic form: $\langle \Delta_j w, w \rangle = -(j^2 \|w\|^2 + \|\partial_y w\|^2)$. -/
theorem inner_modeLaplacian_self (hw : MemModeH2 w) :
    ⟪modeLaplacian j w, w⟫_ℂ = -((((j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2 : ℝ)) : ℂ) := by
  rw [inner_modeLaplacian_left j hw (memModeH1_of_memModeH2 hw)]
  simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  rfl
end ModeLaplacianAPI
/-! ### 3. Bounded Inverse Laplacian and Biot–Savart Operators (`j ≠ 0`) -/
private lemma denom_pos {j : ℤ} (hj : j ≠ 0) (ξ : ℝ) : 0 < (j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj)) (sq_nonneg _)
/-- Bounded inverse mode Laplacian $\Delta_j^{-1}$ (multiplier $-(j^2 + (2\pi\xi)^2)^{-1}$ for
$j \ne 0$, and $0$ for $j = 0$). -/
def invModeLaplacian (j : ℤ) : ModeL2 →L[ℂ] ModeL2 :=
  if hj : j ≠ 0 then
    have hden : ∀ ξ : ℝ, 0 < (j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 := fun ξ ↦
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj)) (sq_nonneg _)
    modeFourierMultiplier (fun ξ : ℝ ↦ -(((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹)
      ((Complex.continuous_ofReal.comp
        (continuous_const.add ((continuous_const.mul continuous_id).pow 2))).inv₀
        (fun ξ ↦ Complex.ofReal_ne_zero.mpr (hden ξ).ne')).neg.aestronglyMeasurable
      ((j : ℝ) ^ 2)⁻¹ (by positivity) (.of_forall fun ξ ↦ by
        rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hden ξ).le]
        exact inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj))
          (le_add_of_nonneg_right (sq_nonneg _)))
  else 0
/-- Modewise horizontal Biot–Savart operator $\partial_x \Delta_j^{-1} = i j \Delta_j^{-1}$. -/
def modeStreamDx (j : ℤ) : ModeL2 →L[ℂ] ModeL2 := (Complex.I * (j : ℂ)) • invModeLaplacian j
/-- Modewise vertical Biot–Savart operator $\partial_y \Delta_j^{-1}$ (multiplier
$-2\pi i \xi / (j^2 + (2\pi \xi)^2)$ for $j \ne 0$, and $0$ for $j = 0$). -/
def modeStreamDy (j : ℤ) : ModeL2 →L[ℂ] ModeL2 :=
  if hj : j ≠ 0 then
    have hden : ∀ ξ : ℝ, 0 < (j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 := fun ξ ↦
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj)) (sq_nonneg _)
    modeFourierMultiplier
      (fun ξ : ℝ ↦ -(2 * Real.pi * Complex.I * (ξ : ℂ)) *
        (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹)
      (((continuous_const.mul Complex.continuous_ofReal).neg).mul
        ((Complex.continuous_ofReal.comp
          (continuous_const.add ((continuous_const.mul continuous_id).pow 2))).inv₀
          (fun ξ ↦ Complex.ofReal_ne_zero.mpr (hden ξ).ne'))).aestronglyMeasurable
      (2 * |(j : ℝ)|)⁻¹ (by positivity) (.of_forall fun ξ ↦ by
        have hj_abs : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
        rw [show -(2 * Real.pi * Complex.I * (ξ : ℂ)) =
            -(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) by push_cast; ring,
          norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hden ξ).le,
          ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (hden ξ) (by positivity)]
        nlinarith [sq_nonneg (|(j : ℝ)| - |2 * Real.pi * ξ|), sq_abs (j : ℝ),
          sq_abs (2 * Real.pi * ξ)])
  else 0
@[simp] lemma invModeLaplacian_zero_mode : invModeLaplacian 0 = 0 := by simp [invModeLaplacian]
@[simp] lemma modeStreamDx_zero_mode : modeStreamDx 0 = 0 := by simp [modeStreamDx]
@[simp] lemma modeStreamDy_zero_mode : modeStreamDy 0 = 0 := by simp [modeStreamDy]
section BiotSavartAPI
variable {j : ℤ}
theorem coeFn_modeFourier_invModeLaplacian (hj : j ≠ 0) (w : ModeL2) :
    (modeFourier (invModeLaplacian j w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ -(((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹ * modeFourier w ξ := by
  rw [invModeLaplacian, dite_eq_left hj]; exact coeFn_modeFourier_modeFourierMultiplier _ _ _ _ _ w
theorem coeFn_modeFourier_modeStreamDx (hj : j ≠ 0) (w : ModeL2) :
    (modeFourier (modeStreamDx j w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ -(Complex.I * (j : ℂ)) *
        (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹ * modeFourier w ξ := by
  change (modeFourier ((Complex.I * (j : ℂ)) • invModeLaplacian j w) : ℝ → ℂ) =ᵐ[volume] _
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (Complex.I * (j : ℂ)) (modeFourier (invModeLaplacian j w)),
    coeFn_modeFourier_invModeLaplacian hj w] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]; ring
theorem coeFn_modeFourier_modeStreamDy (hj : j ≠ 0) (w : ModeL2) :
    (modeFourier (modeStreamDy j w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ -(2 * Real.pi * Complex.I * (ξ : ℂ)) *
        (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹ * modeFourier w ξ := by
  rw [modeStreamDy, dite_eq_left hj]; exact coeFn_modeFourier_modeFourierMultiplier _ _ _ _ _ w
/-- For $j \ne 0$, $\Delta_j^{-1} w \in H^2$. -/
theorem memModeH2_invModeLaplacian (hj : j ≠ 0) (w : ModeL2) :
    MemModeH2 (invModeLaplacian j w) :=
  (Lp.memLp (modeFourier w)).mono
    ((Complex.continuous_ofReal.pow 2).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) <| by
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      filter_upwards [coeFn_modeFourier_invModeLaplacian hj w] with ξ hξ
      rw [hξ, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_neg,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (denom_pos hj ξ).le, ← mul_assoc]
      have hxi : ξ ^ 2 ≤ (2 * Real.pi * ξ) ^ 2 := by
        rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg ξ) (by nlinarith)
      have hle : ξ ^ 2 * ((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (denom_pos hj ξ)]; linarith [sq_nonneg (j : ℝ)]
      nlinarith [norm_nonneg (modeFourier w ξ)]
/-- For $j \ne 0$, $\partial_x \Delta_j^{-1} w \in H^1$. -/
theorem memModeH1_modeStreamDx (hj : j ≠ 0) (w : ModeL2) : MemModeH1 (modeStreamDx j w) :=
  memModeH1_smul _ (memModeH1_of_memModeH2 (memModeH2_invModeLaplacian hj w))
/-- For $j \ne 0$, $\partial_y \Delta_j^{-1} w \in H^1$. -/
theorem memModeH1_modeStreamDy (hj : j ≠ 0) (w : ModeL2) : MemModeH1 (modeStreamDy j w) :=
  (Lp.memLp (modeFourier w)).mono
    (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) <| by
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      filter_upwards [coeFn_modeFourier_modeStreamDy hj w] with ξ hξ
      rw [hξ, ← mul_assoc, show -(2 * Real.pi * Complex.I * (ξ : ℂ)) =
          -(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) by push_cast; ring,
        norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (denom_pos hj ξ).le]
      have hxi : |ξ| ≤ |2 * Real.pi * ξ| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]; exact le_mul_of_one_le_left (abs_nonneg ξ) h2pi
      have hle : |ξ| * (|2 * Real.pi * ξ| * ((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) ≤ 1 := by
        rw [← mul_assoc]
        have hmul : |ξ| * |2 * Real.pi * ξ| ≤ (2 * Real.pi * ξ) ^ 2 := by
          rw [← sq_abs (2 * Real.pi * ξ), sq]
          exact mul_le_mul_of_nonneg_right hxi (abs_nonneg _)
        rw [← div_eq_mul_inv, div_le_one (denom_pos hj ξ)]; linarith [sq_nonneg (j : ℝ)]
      nlinarith [norm_nonneg (modeFourier w ξ)]
/-- Vertical derivative of $\Delta_j^{-1} w$ equals `modeStreamDy j w` for $j \ne 0$. -/
theorem modeDerivY_invModeLaplacian_eq_modeStreamDy (hj : j ≠ 0) (w : ModeL2) :
    modeDerivY (invModeLaplacian j w) = modeStreamDy j w := modeEq_of_fourier_ae <| by
  filter_upwards [coeFn_modeFourier_modeDerivY
      (memModeH1_of_memModeH2 (memModeH2_invModeLaplacian hj w)),
    coeFn_modeFourier_invModeLaplacian hj w, coeFn_modeFourier_modeStreamDy hj w] with ξ h1 h2 h3
  rw [h1, h2, h3]; ring
/-- Vertical derivative of `modeStreamDx j w` equals $i j \cdot \mathrm{modeStreamDy}\;j\;w$. -/
theorem modeDerivY_modeStreamDx_eq (hj : j ≠ 0) (w : ModeL2) :
    modeDerivY (modeStreamDx j w) = (Complex.I * (j : ℂ)) • modeStreamDy j w := by
  change modeDerivY ((Complex.I * (j : ℂ)) • invModeLaplacian j w) = _
  rw [modeDerivY_smul _ (memModeH1_of_memModeH2 (memModeH2_invModeLaplacian hj w)),
    modeDerivY_invModeLaplacian_eq_modeStreamDy hj w]
/-- Divergence identity
$i j (\partial_x \Delta_j^{-1} w) + \partial_y (\partial_y \Delta_j^{-1} w) = w$ ($j \ne 0$). -/
theorem modeDerivY_modeStreamDy_add_eq (hj : j ≠ 0) (w : ModeL2) :
    (Complex.I * (j : ℂ)) • modeStreamDx j w + modeDerivY (modeStreamDy j w) = w :=
  modeEq_of_fourier_ae <| by
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add ((Complex.I * (j : ℂ)) • modeFourier (modeStreamDx j w))
        (modeFourier (modeDerivY (modeStreamDy j w))),
      Lp.coeFn_smul (Complex.I * (j : ℂ)) (modeFourier (modeStreamDx j w)),
      coeFn_modeFourier_modeStreamDx hj w,
      coeFn_modeFourier_modeDerivY (memModeH1_modeStreamDy hj w),
      coeFn_modeFourier_modeStreamDy hj w] with ξ h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, h5]
    have hden : (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (denom_pos hj ξ).ne'
    have hnum : (Complex.I * (j : ℂ)) * (-(Complex.I * (j : ℂ))) +
        (2 * Real.pi * Complex.I * (ξ : ℂ)) * (-(2 * Real.pi * Complex.I * (ξ : ℂ))) =
        (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination -((j : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2) *
        Complex.I_mul_I
    calc _ = ((Complex.I * (j : ℂ)) * (-(Complex.I * (j : ℂ))) +
              (2 * Real.pi * Complex.I * (ξ : ℂ)) * (-(2 * Real.pi * Complex.I * (ξ : ℂ)))) *
              (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹ * modeFourier w ξ := by ring
      _ = modeFourier w ξ := by rw [hnum, mul_inv_cancel₀ hden, one_mul]
/-- Right inverse property $\Delta_j (\Delta_j^{-1} w) = w$ for $j \ne 0$. -/
theorem modeLaplacian_invModeLaplacian (hj : j ≠ 0) (w : ModeL2) :
    modeLaplacian j (invModeLaplacian j w) = w := modeEq_of_fourier_ae <| by
  filter_upwards [coeFn_modeFourier_modeLaplacian j (memModeH2_invModeLaplacian hj w),
    coeFn_modeFourier_invModeLaplacian hj w] with ξ h1 h2
  have hden : (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (denom_pos hj ξ).ne'
  rw [h1, h2, show ((j : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) =
      (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) by push_cast; ring]
  linear_combination (modeFourier w ξ) * (mul_inv_cancel₀ hden)
/-- Left inverse property $\Delta_j^{-1} (\Delta_j w) = w$ for $j \ne 0$ and $w \in H^2$. -/
theorem invModeLaplacian_modeLaplacian (hj : j ≠ 0) {w : ModeL2} (hw : MemModeH2 w) :
    invModeLaplacian j (modeLaplacian j w) = w := modeEq_of_fourier_ae <| by
  filter_upwards [coeFn_modeFourier_invModeLaplacian hj (modeLaplacian j w),
    coeFn_modeFourier_modeLaplacian j hw] with ξ h1 h2
  have hden : (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (denom_pos hj ξ).ne'
  rw [h1, h2, show ((j : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) =
      (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) by push_cast; ring]
  linear_combination (modeFourier w ξ) * (inv_mul_cancel₀ hden)
/-- Operator-norm bound $\|\Delta_j^{-1}\| \le j^{-2}$ for $j \ne 0$. -/
theorem norm_invModeLaplacian_le (hj : j ≠ 0) : ‖invModeLaplacian j‖ ≤ ((j : ℝ) ^ 2)⁻¹ := by
  rw [invModeLaplacian, dite_eq_left hj]; exact norm_modeFourierMultiplier_le _ _ _ _ _
/-- Operator-norm bound $\|\partial_x \Delta_j^{-1}\| \le |j|^{-1}$ for $j \ne 0$. -/
theorem norm_modeStreamDx_le (hj : j ≠ 0) : ‖modeStreamDx j‖ ≤ |(j : ℝ)|⁻¹ := by
  have hj_abs : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
  rw [modeStreamDx, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  exact (mul_le_mul_of_nonneg_left (norm_invModeLaplacian_le hj) hj_abs.le).trans_eq <| by
    rw [← sq_abs (j : ℝ), sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hj_abs.ne', one_mul]
/-- Operator-norm bound $\|\partial_y \Delta_j^{-1}\| \le (2 |j|)^{-1}$ for $j \ne 0$. -/
theorem norm_modeStreamDy_le (hj : j ≠ 0) : ‖modeStreamDy j‖ ≤ (2 * |(j : ℝ)|)⁻¹ := by
  rw [modeStreamDy, dite_eq_left hj]; exact norm_modeFourierMultiplier_le _ _ _ _ _
end BiotSavartAPI
private lemma norm_modeStreamGrad_sq_eq_integral {j : ℤ} (hj : j ≠ 0) (w : ModeL2) :
    ‖modeStreamDx j w‖ ^ 2 + ‖modeStreamDy j w‖ ^ 2 =
      ∫ ξ : ℝ, ((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹ * ‖modeFourier w ξ‖ ^ 2 := by
  rw [norm_sq_eq_integral_fourier (modeStreamDx j w),
    norm_sq_eq_integral_fourier (modeStreamDy j w),
    ← integral_add (integrable_sq_norm_fourier _) (integrable_sq_norm_fourier _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_modeFourier_modeStreamDx hj w,
    coeFn_modeFourier_modeStreamDy hj w] with ξ h1 h2
  rw [h1, h2, show -(2 * Real.pi * Complex.I * (ξ : ℂ)) =
      -(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) by push_cast; ring]
  have hden := denom_pos hj ξ
  have hden' : (j : ℝ) ^ 2 + 2 ^ 2 * Real.pi ^ 2 * ξ ^ 2 ≠ 0 := by positivity
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
    Real.norm_eq_abs, norm_inv, inv_pow, mul_pow, sq_abs]
  field_simp [hden.ne', hden']
/-- Elliptic gradient bound
$j^2 (\|\partial_x \Delta_j^{-1} w\|^2 + \|\partial_y \Delta_j^{-1} w\|^2) \le \|w\|^2$. -/
theorem norm_modeStreamGrad_sq_le {j : ℤ} (hj : j ≠ 0) (w : ModeL2) :
    (j : ℝ) ^ 2 * (‖modeStreamDx j w‖ ^ 2 + ‖modeStreamDy j w‖ ^ 2) ≤ ‖w‖ ^ 2 := by
  rw [norm_modeStreamGrad_sq_eq_integral hj w, ← integral_const_mul, norm_sq_eq_integral_fourier w]
  have hbd : ∀ ξ, (j : ℝ) ^ 2 * (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹ * ‖modeFourier w ξ‖ ^ 2) ≤
      ‖modeFourier w ξ‖ ^ 2 := fun ξ ↦ by
    have hle : (j : ℝ) ^ 2 * ((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (denom_pos hj ξ)]; linarith [sq_nonneg (2 * Real.pi * ξ)]
    rw [← mul_assoc]; nlinarith [sq_nonneg ‖modeFourier w ξ‖]
  refine integral_mono ((integrable_sq_norm_fourier w).mono'
    (aestronglyMeasurable_const.mul (((continuous_const.add
      ((continuous_const.mul continuous_id).pow 2)).inv₀
      (fun ξ ↦ (denom_pos hj ξ).ne')).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.pow 2))) (.of_forall fun ξ ↦ by
        have := denom_pos hj ξ; rw [Real.norm_of_nonneg (by positivity)]; exact hbd ξ))
    (integrable_sq_norm_fourier w) hbd
/-- Skew-symmetry of the nonlocal stream term:
$\mathrm{Re}\,\langle \partial_x \Delta_j^{-1} w, w \rangle = 0$. -/
theorem re_inner_modeStreamDx_self (j : ℤ) (w : ModeL2) : (⟪modeStreamDx j w, w⟫_ℂ).re = 0 := by
  by_cases hj : j = 0; · subst hj; simp
  · rw [← modeFourier.inner_map_map, L2.inner_def]
    change Complex.reCLM (∫ ξ : ℝ, ⟪modeFourier (modeStreamDx j w) ξ, modeFourier w ξ⟫_ℂ) = 0
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    have hzero : (fun ξ : ℝ ↦ (⟪modeFourier (modeStreamDx j w) ξ, modeFourier w ξ⟫_ℂ).re) =ᵐ[volume]
        fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [coeFn_modeFourier_modeStreamDx hj w] with ξ hξ
      rw [hξ, RCLike.inner_apply, show modeFourier w ξ * starRingEnd ℂ (-(Complex.I * (j : ℂ)) *
          (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹ * modeFourier w ξ) =
          Complex.I * ((((j : ℝ) * ((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹ *
            ‖modeFourier w ξ‖ ^ 2 : ℝ)) : ℂ) by
        simp only [map_mul, map_neg, Complex.conj_I, map_intCast, map_inv₀, Complex.conj_ofReal]
        calc _ = Complex.I * (j : ℂ) * (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹ *
                  (modeFourier w ξ * starRingEnd ℂ (modeFourier w ξ)) := by ring
          _ = _ := by rw [mul_conj_eq_norm_sq]; push_cast; ring,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp only [Complex.reCLM_apply]; rw [integral_congr_ae hzero, integral_zero]
section BiotSavartSymmetries
variable (j : ℤ) (w : ModeL2)
theorem invModeLaplacian_neg_mode : invModeLaplacian (-j) w = invModeLaplacian j w := by
  by_cases hj : j = 0; · subst hj; simp
  · exact modeEq_of_fourier_ae <| by
      filter_upwards [coeFn_modeFourier_invModeLaplacian (neg_ne_zero.mpr hj) w,
        coeFn_modeFourier_invModeLaplacian hj w] with ξ h1 h2; rw [h1, h2]; simp
theorem modeStreamDx_neg_mode : modeStreamDx (-j) w = -modeStreamDx j w := by
  change (Complex.I * ((-j : ℤ) : ℂ)) • invModeLaplacian (-j) w =
    -((Complex.I * (j : ℂ)) • invModeLaplacian j w)
  rw [invModeLaplacian_neg_mode, Int.cast_neg, mul_neg, neg_smul]
theorem modeStreamDy_neg_mode : modeStreamDy (-j) w = modeStreamDy j w := by
  by_cases hj : j = 0; · subst hj; simp
  · exact modeEq_of_fourier_ae <| by
      filter_upwards [coeFn_modeFourier_modeStreamDy (neg_ne_zero.mpr hj) w,
        coeFn_modeFourier_modeStreamDy hj w] with ξ h1 h2; rw [h1, h2]; simp
theorem invModeLaplacian_modeConj :
    invModeLaplacian j (modeConj w) = modeConj (invModeLaplacian j w) := by
  by_cases hj : j = 0; · subst hj; simp
  · exact modeEq_of_fourier_ae <| by
      filter_upwards [coeFn_modeFourier_invModeLaplacian hj (modeConj w),
        coeFn_modeFourier_modeConj (invModeLaplacian j w), coeFn_modeFourier_modeConj w,
        ae_eq_comp_neg (coeFn_modeFourier_invModeLaplacian hj w)] with ξ h1 h2 h3 h4
      rw [h1, h2, h3, h4]; simp [map_ofNat]
theorem modeStreamDx_modeConj : modeStreamDx j (modeConj w) = modeConj (modeStreamDx (-j) w) := by
  rw [modeStreamDx_neg_mode, map_neg]
  change (Complex.I * (j : ℂ)) • invModeLaplacian j (modeConj w) =
    -modeConj ((Complex.I * (j : ℂ)) • invModeLaplacian j w)
  rw [invModeLaplacian_modeConj, modeConj_smul_complex]; simp
theorem modeStreamDy_modeConj : modeStreamDy j (modeConj w) = modeConj (modeStreamDy j w) := by
  by_cases hj : j = 0; · subst hj; simp
  · rw [← modeDerivY_invModeLaplacian_eq_modeStreamDy hj,
      ← modeDerivY_invModeLaplacian_eq_modeStreamDy hj, invModeLaplacian_modeConj,
      modeDerivY_modeConj (memModeH1_of_memModeH2 (memModeH2_invModeLaplacian hj w))]
end BiotSavartSymmetries
private lemma integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x : ℝ, f x * g x ≤ Real.sqrt (∫ x : ℝ, f x ^ 2) * Real.sqrt (∫ x : ℝ, g x ^ 2) := by
  have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g))
  have hinner : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x : ℝ, f x * g x :=
    (L2.inner_def _ _).trans <| integral_congr_ae <| by
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
      rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
  have hnsq : ∀ {h : ℝ → ℝ} (hh : MemLp h 2 volume), ‖hh.toLp h‖ ^ 2 = ∫ x : ℝ, h x ^ 2 :=
    fun hh ↦ (real_inner_self_eq_norm_sq _).symm.trans <| (L2.inner_def _ _).trans <|
      integral_congr_ae <| by
        filter_upwards [hh.coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hinner, ← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← Real.sqrt_sq (norm_nonneg (hg.toLp g)),
    hnsq hf, hnsq hg] at hcs; exact hcs
private lemma memLp_sqrt_sq_add_mul_fourier {w : ModeL2} (hw : MemModeH1 w) (a : ℝ) :
    MemLp (fun ξ : ℝ ↦ Real.sqrt (a ^ 2 + (2 * Real.pi * ξ) ^ 2) * ‖modeFourier w ξ‖) 2 volume ∧
      ∫ ξ : ℝ, (Real.sqrt (a ^ 2 + (2 * Real.pi * ξ) ^ 2) * ‖modeFourier w ξ‖) ^ 2 =
        a ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2 := by
  have hsq : (fun ξ : ℝ ↦ (Real.sqrt (a ^ 2 +
    (2 * Real.pi * ξ) ^ 2) * ‖modeFourier w ξ‖) ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ a ^ 2 * ‖modeFourier w ξ‖ ^ 2 + ‖modeFourier (modeDerivY w) ξ‖ ^ 2 := by
    filter_upwards [coeFn_modeFourier_modeDerivY hw] with ξ hξ
    rw [mul_pow, Real.sq_sqrt (by positivity), hξ,
      show 2 * Real.pi * Complex.I * (ξ : ℂ) =
        Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) by push_cast; ring]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ Real.sqrt (a ^ 2 + (2 * Real.pi * ξ) ^ 2) * ‖modeFourier w ξ‖) volume :=
    ((continuous_const.add ((continuous_const.mul continuous_id).pow 2)).sqrt).aestronglyMeasurable
      |>.mul (Lp.aestronglyMeasurable _).norm
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr <|
    (((integrable_sq_norm_fourier w).const_mul (a ^ 2)).add
      (integrable_sq_norm_fourier (modeDerivY w))).congr <| by
        filter_upwards [hsq] with ξ hξ
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, sq_abs, hξ],
    ?_⟩
  rw [integral_congr_ae hsq, integral_add ((integrable_sq_norm_fourier w).const_mul _)
      (integrable_sq_norm_fourier (modeDerivY w)), integral_const_mul,
    ← norm_sq_eq_integral_fourier w, ← norm_sq_eq_integral_fourier (modeDerivY w)]
/-- Modewise interpolation inequality between $\|\nabla_j \Delta_j^{-1} w\|$, $\|w\|$, and
$\|\nabla_j w\|$ for $j \ne 0$ and $w \in H^1$. -/
theorem norm_sq_le_modeStreamGrad_mul_grad {j : ℤ} (hj : j ≠ 0) {w : ModeL2} (hw : MemModeH1 w) :
    ‖w‖ ^ 2 ≤ Real.sqrt (‖modeStreamDx j w‖ ^ 2 + ‖modeStreamDy j w‖ ^ 2) *
        Real.sqrt ((j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2) := by
  let f : ℝ → ℝ := fun ξ ↦ (Real.sqrt ((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2))⁻¹ * ‖modeFourier w ξ‖
  have hf_sq : ∀ ξ, f ξ ^ 2 = ((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹ * ‖modeFourier w ξ‖ ^ 2 :=
    fun ξ ↦ by dsimp only [f]; rw [mul_pow, inv_pow, Real.sq_sqrt (denom_pos hj ξ).le]
  have hf_meas : AEStronglyMeasurable f volume :=
    ((continuous_const.add ((continuous_const.mul continuous_id).pow 2)).sqrt.inv₀
      (fun ξ ↦ (Real.sqrt_pos.mpr (denom_pos hj ξ)).ne')).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _).norm
  have hf_mem : MemLp f 2 volume := (memLp_two_iff_integrable_sq_norm hf_meas).mpr <|
    ((integrable_sq_norm_fourier w).const_mul ((j : ℝ) ^ 2)⁻¹).mono' (hf_meas.norm.pow 2)
      (.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, hf_sq]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj))
          (le_add_of_nonneg_right (sq_nonneg _))) (sq_nonneg _))
  obtain ⟨hg_mem, hInt_g⟩ := memLp_sqrt_sq_add_mul_fourier hw (j : ℝ)
  have hcs := integral_mul_le_sqrt_mul_sqrt hf_mem hg_mem
  rw [(integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only [f]; field_simp [(Real.sqrt_pos.mpr (denom_pos hj ξ)).ne'])).trans
      (norm_sq_eq_integral_fourier w).symm,
    (integral_congr_ae (.of_forall hf_sq)).trans (norm_modeStreamGrad_sq_eq_integral hj w).symm,
    hInt_g] at hcs
  exact hcs
/-! ### 4. Spatial Weights, Poiseuille Operator, Classical/Weak Derivatives, and Product Rule -/
/-- Spatial first-moment membership predicate: $y w(y) \in L^2(\mathbb{R}; \mathbb{C})$. -/
def MemModeY (w : ModeL2) : Prop := MemLp (fun y : ℝ ↦ (y : ℂ) * w y) 2 volume
@[simp, grind =] lemma memModeY_iff (w : ModeL2) :
    MemModeY w ↔ MemLp (fun y : ℝ ↦ (y : ℂ) * w y) 2 volume := Iff.rfl
/-- Spatial second-moment membership predicate: $y^2 w(y) \in L^2(\mathbb{R}; \mathbb{C})$. -/
def MemModeY2 (w : ModeL2) : Prop := MemLp (fun y : ℝ ↦ ((y : ℂ) ^ 2) * w y) 2 volume
@[simp, grind =] lemma memModeY2_iff (w : ModeL2) :
    MemModeY2 w ↔ MemLp (fun y : ℝ ↦ ((y : ℂ) ^ 2) * w y) 2 volume := Iff.rfl
/-- Every mode with $y^2 w \in L^2$ also satisfies $y w \in L^2$. -/
theorem memModeY_of_memModeY2 {w : ModeL2} (hw : MemModeY2 w) : MemModeY w := memLp_linear_of_sq hw
/-- Multiplication by $y$ on `ModeL2` (totalized to `0` outside `MemModeY`). -/
def modeMulY (w : ModeL2) : ModeL2 :=
  @dite ModeL2 (MemModeY w) (Classical.propDecidable _)
    (fun h ↦ h.toLp (fun y : ℝ ↦ (y : ℂ) * w y)) (fun _ ↦ 0)
/-- Multiplication by $y^2$ on `ModeL2` (totalized to `0` outside `MemModeY2`). -/
def modeMulY2 (w : ModeL2) : ModeL2 :=
  @dite ModeL2 (MemModeY2 w) (Classical.propDecidable _)
    (fun h ↦ h.toLp (fun y : ℝ ↦ ((y : ℂ) ^ 2) * w y)) (fun _ ↦ 0)
section WeightOps
variable {u v w : ModeL2}
theorem memModeY_zero : MemModeY 0 := memLp_weight_zero _
theorem memModeY_add (hu : MemModeY u) (hv : MemModeY v) : MemModeY (u + v) :=
    memLp_weight_add _ hu hv
theorem memModeY_neg (hw : MemModeY w) : MemModeY (-w) := memLp_weight_neg _ hw
theorem memModeY_sub (hu : MemModeY u) (hv : MemModeY v) : MemModeY (u - v) :=
  sub_eq_add_neg u v ▸ memModeY_add hu (memModeY_neg hv)
theorem memModeY_smul (c : ℂ) (hw : MemModeY w) : MemModeY (c • w) := memLp_weight_smul _ c hw
theorem memModeY_modeConj (hw : MemModeY w) : MemModeY (modeConj w) :=
  hw.mono (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) <| by
    filter_upwards [coeFn_modeConj w] with y hy; simp [hy]
theorem memModeY2_zero : MemModeY2 0 := memLp_weight_zero _
theorem memModeY2_add (hu : MemModeY2 u) (hv : MemModeY2 v) : MemModeY2 (u + v) :=
  memLp_weight_add _ hu hv
theorem memModeY2_neg (hw : MemModeY2 w) : MemModeY2 (-w) := memLp_weight_neg _ hw
theorem memModeY2_sub (hu : MemModeY2 u) (hv : MemModeY2 v) : MemModeY2 (u - v) :=
  sub_eq_add_neg u v ▸ memModeY2_add hu (memModeY2_neg hv)
theorem memModeY2_smul (c : ℂ) (hw : MemModeY2 w) : MemModeY2 (c • w) := memLp_weight_smul _ c hw
theorem memModeY2_modeConj (hw : MemModeY2 w) : MemModeY2 (modeConj w) :=
  hw.mono ((Complex.continuous_ofReal.pow 2).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable _)) <| by filter_upwards [coeFn_modeConj w] with y hy; simp [hy]
theorem coeFn_modeMulY (hw : MemModeY w) :
    (modeMulY w : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (y : ℂ) * w y :=
  by rw [modeMulY, dite_eq_left hw]; exact hw.coeFn_toLp
theorem coeFn_modeMulY2 (hw : MemModeY2 w) :
    (modeMulY2 w : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ ((y : ℂ) ^ 2) * w y :=
  by rw [modeMulY2, dite_eq_left hw]; exact hw.coeFn_toLp
@[simp] theorem modeMulY_zero : modeMulY 0 = 0 := ae_mul_zero _ (coeFn_modeMulY memModeY_zero)
theorem modeMulY_add (hu : MemModeY u) (hv : MemModeY v) : modeMulY (u + v) =
    modeMulY u + modeMulY v :=
  ae_mul_add _ (coeFn_modeMulY (memModeY_add hu hv)) (coeFn_modeMulY hu) (coeFn_modeMulY hv)
theorem modeMulY_neg (hw : MemModeY w) : modeMulY (-w) = -modeMulY w :=
  ae_mul_neg _ (coeFn_modeMulY (memModeY_neg hw)) (coeFn_modeMulY hw)
theorem modeMulY_sub (hu : MemModeY u) (hv : MemModeY v) :
    modeMulY (u - v) = modeMulY u - modeMulY v := by
  rw [sub_eq_add_neg, modeMulY_add hu (memModeY_neg hv), modeMulY_neg hv, sub_eq_add_neg]
theorem modeMulY_smul (c : ℂ) (hw : MemModeY w) : modeMulY (c • w) = c • modeMulY w :=
  ae_mul_smul _ c (coeFn_modeMulY (memModeY_smul c hw)) (coeFn_modeMulY hw)
theorem modeMulY_modeConj (hw : MemModeY w) : modeMulY (modeConj w) = modeConj (modeMulY w) :=
  Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_modeMulY (memModeY_modeConj hw), coeFn_modeConj (modeMulY w),
      coeFn_modeConj w, coeFn_modeMulY hw] with y h1 h2 h3 h4; simp [h1, h2, h3, h4]
@[simp] theorem modeMulY2_zero : modeMulY2 0 = 0 := ae_mul_zero _ (coeFn_modeMulY2 memModeY2_zero)
theorem modeMulY2_add (hu : MemModeY2 u) (hv : MemModeY2 v) :
    modeMulY2 (u + v) = modeMulY2 u + modeMulY2 v :=
  ae_mul_add _ (coeFn_modeMulY2 (memModeY2_add hu hv)) (coeFn_modeMulY2 hu) (coeFn_modeMulY2 hv)
theorem modeMulY2_neg (hw : MemModeY2 w) : modeMulY2 (-w) = -modeMulY2 w :=
  ae_mul_neg _ (coeFn_modeMulY2 (memModeY2_neg hw)) (coeFn_modeMulY2 hw)
theorem modeMulY2_sub (hu : MemModeY2 u) (hv : MemModeY2 v) :
    modeMulY2 (u - v) = modeMulY2 u - modeMulY2 v := by
  rw [sub_eq_add_neg, modeMulY2_add hu (memModeY2_neg hv), modeMulY2_neg hv, sub_eq_add_neg]
theorem modeMulY2_smul (c : ℂ) (hw : MemModeY2 w) : modeMulY2 (c • w) = c • modeMulY2 w :=
  ae_mul_smul _ c (coeFn_modeMulY2 (memModeY2_smul c hw)) (coeFn_modeMulY2 hw)
theorem modeMulY2_modeConj (hw : MemModeY2 w) :
    modeMulY2 (modeConj w) = modeConj (modeMulY2 w) := Lp.ext_iff.mpr <| by
  filter_upwards [coeFn_modeMulY2 (memModeY2_modeConj hw), coeFn_modeConj (modeMulY2 w),
    coeFn_modeConj w, coeFn_modeMulY2 hw] with y h1 h2 h3 h4; simp [h1, h2, h3, h4]
/-- Skew-symmetry of $i j y^2$: $\mathrm{Re}\,\langle i j y^2 w, w \rangle = 0$
for $w \in \mathrm{MemModeY2}$. -/
theorem re_inner_I_mul_modeMulY2_self (j : ℤ) (hw : MemModeY2 w) :
    (⟪(Complex.I * (j : ℂ)) • modeMulY2 w, w⟫_ℂ).re = 0 := by
  have him : (⟪modeMulY2 w, w⟫_ℂ).im = 0 := by
    rw [L2.inner_def]; change Complex.imCLM (∫ y : ℝ, ⟪modeMulY2 w y, w y⟫_ℂ) = 0
    rw [← Complex.imCLM.integral_comp_comm (L2.integrable_inner _ _)]
    have hzero : (fun y : ℝ ↦ (⟪modeMulY2 w y, w y⟫_ℂ).im) =ᵐ[volume] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [coeFn_modeMulY2 hw] with y hy
      rw [hy, RCLike.inner_apply, map_mul, map_pow, Complex.conj_ofReal,
        show w y * ((y : ℂ) ^ 2 * starRingEnd ℂ (w y)) = (((y ^ 2 * ‖w y‖ ^ 2 : ℝ)) : ℂ) by
          rw [mul_left_comm, mul_conj_eq_norm_sq]; push_cast; ring, Complex.ofReal_im]
    simp only [Complex.imCLM_apply]; rw [integral_congr_ae hzero, integral_zero]
  rw [inner_smul_left]; simp only [Complex.mul_re, map_mul, Complex.conj_I, map_intCast,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
    Complex.intCast_im, him]; ring
end WeightOps
/-- Domain predicate for $\mathcal{L}_{\nu, j}$: $H^2$ for $j = 0$ and
$H^2 \cap \{y^2 w \in L^2\}$ for $j \ne 0$. -/
def MemModePoiseuilleDomain (j : ℤ) (w : ModeL2) : Prop := MemModeH2 w ∧ (j ≠ 0 → MemModeY2 w)
@[simp, grind =] lemma memModePoiseuilleDomain_iff (j : ℤ) (w : ModeL2) :
    MemModePoiseuilleDomain j w ↔ MemModeH2 w ∧ (j ≠ 0 → MemModeY2 w) := Iff.rfl
/-- Action of the $j$-th linearized Poiseuille mode operator
$\mathcal{L}_{\nu, j} w = \nu \Delta_j w - i j y^2 w + 2 \partial_x \Delta_j^{-1} w$. -/
def modePoiseuilleApply (ν : ℝ) (j : ℤ) (w : ModeL2) : ModeL2 :=
  (ν : ℂ) • modeLaplacian j w - (Complex.I * (j : ℂ)) • modeMulY2 w + (2 : ℂ) • modeStreamDx j w
lemma modePoiseuilleApply_def (ν : ℝ) (j : ℤ) (w : ModeL2) :
    modePoiseuilleApply ν j w =
      (ν : ℂ) • modeLaplacian j w - (Complex.I * (j : ℂ)) • modeMulY2 w +
        (2 : ℂ) • modeStreamDx j w := rfl
section PoiseuilleAPI
variable {j : ℤ} {u v w : ModeL2}
theorem memModePoiseuilleDomain_zero (j : ℤ) : MemModePoiseuilleDomain j 0 :=
  ⟨memModeH2_zero, fun _ ↦ memModeY2_zero⟩
theorem memModePoiseuilleDomain_add (hu : MemModePoiseuilleDomain j u)
    (hv : MemModePoiseuilleDomain j v) : MemModePoiseuilleDomain j (u + v) :=
  ⟨memModeH2_add hu.1 hv.1, fun hj ↦ memModeY2_add (hu.2 hj) (hv.2 hj)⟩
theorem memModePoiseuilleDomain_neg (hw : MemModePoiseuilleDomain j w) :
    MemModePoiseuilleDomain j (-w) := ⟨memModeH2_neg hw.1, fun hj ↦ memModeY2_neg (hw.2 hj)⟩
theorem memModePoiseuilleDomain_sub (hu : MemModePoiseuilleDomain j u)
    (hv : MemModePoiseuilleDomain j v) : MemModePoiseuilleDomain j (u - v) :=
  ⟨memModeH2_sub hu.1 hv.1, fun hj ↦ memModeY2_sub (hu.2 hj) (hv.2 hj)⟩
theorem memModePoiseuilleDomain_smul (c : ℂ) (hw : MemModePoiseuilleDomain j w) :
    MemModePoiseuilleDomain j (c • w) :=
  ⟨memModeH2_smul c hw.1, fun hj ↦ memModeY2_smul c (hw.2 hj)⟩
theorem memModePoiseuilleDomain_modeConj (hw : MemModePoiseuilleDomain j w) :
    MemModePoiseuilleDomain (-j) (modeConj w) :=
  ⟨memModeH2_modeConj hw.1, fun hnj ↦ memModeY2_modeConj (hw.2 (neg_ne_zero.mp hnj))⟩
@[simp] theorem modePoiseuilleApply_zero_mode (ν : ℝ) (w : ModeL2) :
    modePoiseuilleApply ν 0 w = (ν : ℂ) • modeDerivY2 w := by simp [modePoiseuilleApply_def]
theorem modePoiseuilleApply_add (ν : ℝ) (hu : MemModePoiseuilleDomain j u)
    (hv : MemModePoiseuilleDomain j v) :
    modePoiseuilleApply ν j (u + v) = modePoiseuilleApply ν j u + modePoiseuilleApply ν j v := by
  by_cases hj : j = 0
  · subst hj; simp only [modePoiseuilleApply_zero_mode, modeDerivY2_add hu.1 hv.1, smul_add]
  · simp only [modePoiseuilleApply_def, modeLaplacian_add j hu.1 hv.1,
      modeMulY2_add (hu.2 hj) (hv.2 hj), map_add, smul_add]; abel
theorem modePoiseuilleApply_smul (ν : ℝ) (c : ℂ) (hw : MemModePoiseuilleDomain j w) :
    modePoiseuilleApply ν j (c • w) = c • modePoiseuilleApply ν j w := by
  by_cases hj : j = 0
  · subst hj; simp only [modePoiseuilleApply_zero_mode, modeDerivY2_smul c hw.1, smul_comm (ν : ℂ)]
  · simp only [modePoiseuilleApply_def, modeLaplacian_smul j c hw.1,
      modeMulY2_smul c (hw.2 hj), map_smul, smul_add, smul_sub,
      smul_comm (ν : ℂ) c, smul_comm (Complex.I * (j : ℂ)) c, smul_comm (2 : ℂ) c]
theorem modePoiseuilleApply_modeConj (ν : ℝ) (hw : MemModePoiseuilleDomain (-j) w) :
    modePoiseuilleApply ν j (modeConj w) = modeConj (modePoiseuilleApply ν (-j) w) := by
  by_cases hj : j = 0
  · subst hj; simp only [neg_zero, modePoiseuilleApply_zero_mode, modeDerivY2_modeConj hw.1,
      modeConj_smul_complex, Complex.conj_ofReal]
  · rw [modePoiseuilleApply_def, modePoiseuilleApply_def, map_add, map_sub,
      modeConj_smul_complex, modeConj_smul_complex, modeConj_smul_complex,
      modeLaplacian_modeConj j hw.1, modeLaplacian_neg_mode j w,
      modeMulY2_modeConj (hw.2 (neg_ne_zero.mpr hj)), modeStreamDx_modeConj j w]; simp [map_ofNat]
/-- Energy dissipation: $\mathrm{Re}\,\langle \mathcal{L}_{\nu, j} w, w \rangle =
-\nu (j^2 \|w\|^2 + \|\partial_y w\|^2)$. -/
theorem re_inner_modePoiseuilleApply_self (ν : ℝ) (hw : MemModePoiseuilleDomain j w) :
    (⟪modePoiseuilleApply ν j w, w⟫_ℂ).re =
      -ν * ((j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2) := by
  have hadv : (⟪(Complex.I * (j : ℂ)) • modeMulY2 w, w⟫_ℂ).re = 0 := by
    by_cases hj : j = 0; · subst hj; simp
    · exact re_inner_I_mul_modeMulY2_self j (hw.2 hj)
  rw [modePoiseuilleApply_def, inner_add_left, inner_sub_left,
    inner_smul_left (modeLaplacian j w) w (ν : ℂ),
    inner_smul_left (modeStreamDx j w) w (2 : ℂ), inner_modeLaplacian_self j hw.1]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_ofReal,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, map_ofNat,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hadv, re_inner_modeStreamDx_self]; ring
end PoiseuilleAPI
/-! #### Classical $C^1$/$C^2$ bridge, Schwartz density, weak derivatives, and $C^1$ product rule -/
section ClassicalBridge
variable {f : ℝ → ℂ}
/-- Classical $C^1$ bridge: $f \in C^1 \cap L^1 \cap L^2$ with $f' \in L^1 \cap L^2$ lies in
`MemModeH1`. -/
theorem memModeH1_of_contDiff (hf : ContDiff ℝ 1 f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hdf1 : Integrable (deriv f) volume)
    (hdf2 : MemLp (deriv f) 2 volume) : MemModeH1 (hf2.toLp f) :=
  ((Lp.memLp (modeFourier (hdf2.toLp (deriv f)))).const_mul ((2 * Real.pi * Complex.I)⁻¹)).ae_eq <|
    by
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      filter_upwards [coeFn_modeFourier_toLp hf1 hf2, coeFn_modeFourier_toLp hdf1 hdf2] with ξ h1 h2
      have hder := congrFun (Real.fourier_deriv hf1 (hf.differentiable one_ne_zero) hdf1) ξ
      rw [h1, h2, hder, smul_eq_mul, ← mul_assoc, ← mul_assoc,
        show (2 * Real.pi * Complex.I)⁻¹ * (2 * Real.pi * Complex.I) = 1 from inv_mul_cancel₀ hpi,
        one_mul]
/-- Classical $C^1$ bridge: `modeDerivY` agrees with `deriv` on $C^1$ functions. -/
theorem modeDerivY_of_contDiff (hf : ContDiff ℝ 1 f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hdf1 : Integrable (deriv f) volume)
    (hdf2 : MemLp (deriv f) 2 volume) : modeDerivY (hf2.toLp f) = hdf2.toLp (deriv f) :=
  modeEq_of_fourier_ae <| by
    filter_upwards [coeFn_modeFourier_modeDerivY (memModeH1_of_contDiff hf hf1 hf2 hdf1 hdf2),
      coeFn_modeFourier_toLp hf1 hf2, coeFn_modeFourier_toLp hdf1 hdf2] with ξ h1 h2 h3
    rw [h1, h2, h3, congrFun (Real.fourier_deriv hf1 (hf.differentiable one_ne_zero) hdf1) ξ,
      smul_eq_mul]
/-- Classical $C^2$ bridge: $f \in C^2$ with $f, f', f'' \in L^1 \cap L^2$ lies in `MemModeH2`. -/
theorem memModeH2_of_contDiff (hf : ContDiff ℝ 2 f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hdf1 : Integrable (deriv f) volume)
    (hdf2 : MemLp (deriv f) 2 volume) (hd2f1 : Integrable (deriv (deriv f)) volume)
    (hd2f2 : MemLp (deriv (deriv f)) 2 volume) : MemModeH2 (hf2.toLp f) :=
  memModeH2_iff_memModeH1_modeDerivY.mpr ⟨memModeH1_of_contDiff (hf.of_le one_le_two) hf1 hf2 hdf1
    hdf2, modeDerivY_of_contDiff (hf.of_le one_le_two) hf1 hf2 hdf1 hdf2 ▸
      memModeH1_of_contDiff (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
        hdf1 hdf2 hd2f1 hd2f2⟩
/-- Classical $C^2$ bridge: `modeDerivY2` agrees with `deriv ∘ deriv` on $C^2$ functions. -/
theorem modeDerivY2_of_contDiff (hf : ContDiff ℝ 2 f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hdf1 : Integrable (deriv f) volume)
    (hdf2 : MemLp (deriv f) 2 volume) (hd2f1 : Integrable (deriv (deriv f)) volume)
    (hd2f2 : MemLp (deriv (deriv f)) 2 volume) :
    modeDerivY2 (hf2.toLp f) = hd2f2.toLp (deriv (deriv f)) := by
  rw [modeDerivY2_eq_modeDerivY_modeDerivY
      (memModeH2_of_contDiff hf hf1 hf2 hdf1 hdf2 hd2f1 hd2f2),
    modeDerivY_of_contDiff (hf.of_le one_le_two) hf1 hf2 hdf1 hdf2]
  exact modeDerivY_of_contDiff
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2 hdf1 hdf2 hd2f1 hd2f2
end ClassicalBridge
private lemma schwartz_toLp_eq (φ : SchwartzMap ℝ ℂ) :
    φ.toLp 2 volume = (φ.memLp 2 volume).toLp (φ : ℝ → ℂ) :=
  Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
/-- Every Schwartz function belongs to `MemModeH2`. -/
theorem memModeH2_schwartz (φ : SchwartzMap ℝ ℂ) : MemModeH2 (φ.toLp 2 volume) :=
  let d := SchwartzMap.derivCLM ℂ ℂ
  schwartz_toLp_eq φ ▸ memModeH2_of_contDiff (φ.smooth 2) φ.integrable (φ.memLp 2 volume)
    (d φ).integrable ((d φ).memLp 2 volume) (d (d φ)).integrable ((d (d φ)).memLp 2 volume)
/-- On Schwartz functions, `modeDerivY` equals the $L^2$ class of `SchwartzMap.derivCLM`. -/
theorem modeDerivY_schwartz (φ : SchwartzMap ℝ ℂ) :
    modeDerivY (φ.toLp 2 volume) = (SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume := by
  rw [schwartz_toLp_eq, schwartz_toLp_eq]
  exact modeDerivY_of_contDiff (φ.smooth 1) φ.integrable (φ.memLp 2 volume)
    (SchwartzMap.derivCLM ℂ ℂ φ).integrable ((SchwartzMap.derivCLM ℂ ℂ φ).memLp 2 volume)
/-- Every Schwartz function belongs to `MemModeY2`. -/
theorem memModeY2_schwartz (φ : SchwartzMap ℝ ℂ) : MemModeY2 (φ.toLp 2 volume) := by
  have htg : Function.HasTemperateGrowth (fun y : ℝ ↦ (y : ℂ) ^ 2) := by fun_prop
  refine ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ 2) φ).memLp 2 volume).ae_eq ?_
  filter_upwards [φ.coeFn_toLp 2 volume] with y hy
  simp [SchwartzMap.smulLeftCLM_apply_apply htg, hy]
/-- Every Schwartz function belongs to `MemModePoiseuilleDomain j` for every $j \in \mathbb{Z}$. -/
theorem memModePoiseuilleDomain_schwartz (j : ℤ) (φ : SchwartzMap ℝ ℂ) :
    MemModePoiseuilleDomain j (φ.toLp 2 volume) :=
  ⟨memModeH2_schwartz φ, fun _ ↦ memModeY2_schwartz φ⟩
/-- The Poiseuille mode domain is dense in `ModeL2` for every $j \in \mathbb{Z}$. -/
theorem dense_memModePoiseuilleDomain (j : ℤ) :
    Dense {w : ModeL2 | MemModePoiseuilleDomain j w} := by
  refine (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).mono ?_
  rintro _ ⟨φ, rfl⟩; exact memModePoiseuilleDomain_schwartz j φ
private lemma exists_schwartz_modeFourier_eq (ψ : SchwartzMap ℝ ℂ) :
    ∃ φ : SchwartzMap ℝ ℂ, modeFourier (φ.toLp 2 volume) = ψ.toLp 2 volume :=
  ⟨𝓕⁻ ψ, by change 𝓕 ((𝓕⁻ ψ).toLp 2 volume) = ψ.toLp 2 volume
            rw [SchwartzMap.toLp_fourier_eq, FourierInvPair.fourier_fourierInv_eq]⟩
/-- Weak-derivative characterization of `MemModeH1` and `modeDerivY` against Schwartz tests. -/
theorem memModeH1_iff_weakDeriv {u v : ModeL2} :
    (MemModeH1 u ∧ modeDerivY u = v) ↔
      ∀ φ : SchwartzMap ℝ ℂ,
        ⟪u, modeDerivY (φ.toLp 2 volume)⟫_ℂ = -⟪v, φ.toLp 2 volume⟫_ℂ := by
  refine ⟨fun ⟨hu, huv⟩ φ ↦ huv ▸ by
    rw [inner_modeDerivY_left hu (memModeH1_of_memModeH2 (memModeH2_schwartz φ)), neg_neg],
    fun hpair ↦ ?_⟩
  let h : ℝ → ℂ := fun ξ ↦
    starRingEnd ℂ (modeFourier v ξ - (2 * Real.pi * Complex.I * (ξ : ℂ)) * modeFourier u ξ)
  have hh_loc : LocallyIntegrable h volume := by
    have hxu : LocallyIntegrable
        (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) * modeFourier u ξ) volume :=
      ((Lp.memLp (modeFourier u)).locallyIntegrable one_le_two).continuous_mul
        (continuous_const.mul Complex.continuous_ofReal)
    exact locallyIntegrableOn_univ.mp <|
      Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp <|
        locallyIntegrableOn_univ.mpr <|
          ((Lp.memLp (modeFourier v)).locallyIntegrable one_le_two).sub hxu
  have hh_zero : ∀ᵐ ξ ∂volume, h ξ = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_loc fun χ hχ hχc ↦ by
      let ψ : SchwartzMap ℝ ℂ :=
        (hχc.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχ)
      obtain ⟨φ, hφ_eq⟩ := exists_schwartz_modeFourier_eq ψ
      have hp := hpair φ
      rw [← modeFourier.inner_map_map u, ← modeFourier.inner_map_map v, hφ_eq,
        L2.inner_def, L2.inner_def] at hp
      rw [← show ∫ ξ : ℝ, (⟪modeFourier v ξ, (ψ.toLp 2 volume) ξ⟫_ℂ +
          ⟪modeFourier u ξ, modeFourier (modeDerivY (φ.toLp 2 volume)) ξ⟫_ℂ) = 0 by
        rw [integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _), hp, add_neg_cancel]]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_modeFourier_modeDerivY (memModeH1_of_memModeH2 (memModeH2_schwartz φ)),
        hφ_eq ▸ ψ.coeFn_toLp 2 volume, ψ.coeFn_toLp 2 volume] with ξ ha hb hc
      dsimp only [h]
      rw [ha, hb, hc]
      simp only [Complex.real_smul, RCLike.inner_apply, map_sub, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]
      change (χ ξ : ℂ) * _ =
        (χ ξ : ℂ) * _ + (2 * Real.pi * Complex.I * (ξ : ℂ) * (χ ξ : ℂ)) * _; ring
  have hv_eq : (modeFourier v : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) * modeFourier u ξ :=
    hh_zero.mono fun ξ hξ ↦ sub_eq_zero.mp ((starRingEnd ℂ).injective (by simpa [h] using hξ))
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hu_h1 : MemModeH1 u :=
    ((Lp.memLp (modeFourier v)).const_mul ((2 * Real.pi * Complex.I)⁻¹)).ae_eq
    (hv_eq.mono fun ξ hξ ↦ by
      rw [hξ, ← mul_assoc, ← mul_assoc,
        show (2 * Real.pi * Complex.I)⁻¹ * (2 * Real.pi * Complex.I) = 1 from inv_mul_cancel₀ hpi,
        one_mul])
  exact ⟨hu_h1, modeEq_of_fourier_ae ((coeFn_modeFourier_modeDerivY hu_h1).trans hv_eq.symm)⟩
/-- Multiplying an $L^2$ mode by a bounded measurable real function stays in $L^2$. -/
theorem memLp_ofReal_mul_of_bounded {χ : ℝ → ℝ} (hχ_meas : AEStronglyMeasurable χ volume)
    {M : ℝ} (hM : ∀ y : ℝ, |χ y| ≤ M) (w : ModeL2) :
    MemLp (fun y : ℝ ↦ (χ y : ℂ) * w y) 2 volume :=
  ((Lp.memLp w).const_smul M).mono
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hχ_meas).mul
      (Lp.aestronglyMeasurable w)) (.of_forall fun y ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg ((abs_nonneg (χ 0)).trans (hM 0))]
        exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))
/-- Bounded $C^1$ multiplier product rule in `MemModeH1`: multiplying $w \in H^1$ by a $C^1$
real function $\chi$ with bounded value and derivative yields a mode in `MemModeH1` whose
derivative is $\chi' w + \chi \partial_y w$ almost everywhere. -/
theorem memModeH1_mul_of_contDiff_bounded {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ_bdd : ∃ M : ℝ, ∀ y : ℝ, |χ y| ≤ M ∧ |deriv χ y| ≤ M) {w u : ModeL2} (hw : MemModeH1 w)
    (hu : (u : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (χ y : ℂ) * w y) :
    MemModeH1 u ∧ (modeDerivY u : ℝ → ℂ) =ᵐ[volume]
        fun y : ℝ ↦ ((deriv χ y : ℝ) : ℂ) * w y + (χ y : ℂ) * modeDerivY w y := by
  obtain ⟨M, hM⟩ := hχ_bdd
  have hM0 : 0 ≤ M := (abs_nonneg (χ 0)).trans (hM 0).1
  have hχc : Continuous χ := hχ.continuous
  have hdχc : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hv_mem : MemLp (fun y : ℝ ↦ ((deriv χ y : ℝ) : ℂ) * w y + (χ y : ℂ) * modeDerivY w y)
      2 volume :=
    (memLp_ofReal_mul_of_bounded hdχc.aestronglyMeasurable (fun y ↦ (hM y).2) w).add
      (memLp_ofReal_mul_of_bounded hχc.aestronglyMeasurable (fun y ↦ (hM y).1) (modeDerivY w))
  suffices hmain : MemModeH1 u ∧ modeDerivY u = hv_mem.toLp _ from
    ⟨hmain.1, hmain.2 ▸ hv_mem.coeFn_toLp⟩
  rw [memModeH1_iff_weakDeriv]; intro φ
  have hbdd (a : ℝ → ℝ) (b : SchwartzMap ℝ ℂ) (ha : Continuous a) (hba : ∀ y, |a y| ≤ M) :
      Integrable (fun y : ℝ ↦ (a y : ℂ) * b y) volume ∧
        MemLp (fun y : ℝ ↦ (a y : ℂ) * b y) 2 volume :=
    have hm := ((Complex.continuous_ofReal.comp ha).mul b.continuous).aestronglyMeasurable
    have hpt (y) : ‖(a y : ℂ) * b y‖ ≤ M * ‖b y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hba y) (norm_nonneg _)
    ⟨(b.integrable.norm.const_mul M).mono' hm (.of_forall hpt),
      ((b.memLp 2 volume).const_smul M).mono hm (.of_forall fun y ↦ by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM0]; exact hpt y)⟩
  let ψ : ℝ → ℂ := fun y ↦ (χ y : ℂ) * φ y
  have hψ_c1 : ContDiff ℝ 1 ψ := (Complex.ofRealCLM.contDiff.comp hχ).mul (φ.smooth 1)
  have hdψ_eq : deriv ψ = fun y : ℝ ↦ ((deriv χ y : ℝ) : ℂ) * φ y + (χ y : ℂ) * deriv φ y :=
    funext fun y ↦
      (((hχ.differentiable one_ne_zero y).hasDerivAt.ofReal_comp).mul (φ.hasDerivAt y)).deriv
  obtain ⟨hψ1, hψ2⟩ := hbdd χ φ hχc (fun y ↦ (hM y).1)
  obtain ⟨hd1a, hd2a⟩ := hbdd (deriv χ) φ hdχc (fun y ↦ (hM y).2)
  obtain ⟨hd1b, hd2b⟩ := hbdd χ (SchwartzMap.derivCLM ℂ ℂ φ) hχc (fun y ↦ (hM y).1)
  have hdψ1 : Integrable (deriv ψ) volume := hdψ_eq ▸ hd1a.add hd1b
  have hdψ2 : MemLp (deriv ψ) 2 volume := hdψ_eq ▸ hd2a.add hd2b
  have hibp := inner_modeDerivY_left hw (memModeH1_of_contDiff hψ_c1 hψ1 hψ2 hdψ1 hdψ2)
  rw [modeDerivY_of_contDiff hψ_c1 hψ1 hψ2 hdψ1 hdψ2, L2.inner_def, L2.inner_def] at hibp
  have hsum : ∫ y : ℝ, (⟪u y, modeDerivY (φ.toLp 2 volume) y⟫_ℂ +
      ⟪(hv_mem.toLp _) y, (φ.toLp 2 volume) y⟫_ℂ) = 0 := by
    rw [← show ∫ y : ℝ, (⟪modeDerivY w y, (hψ2.toLp ψ) y⟫_ℂ +
        ⟪w y, (hdψ2.toLp (deriv ψ)) y⟫_ℂ) = 0 by
      rw [integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _), hibp, neg_add_cancel]]
    refine integral_congr_ae ?_
    filter_upwards [hu, hv_mem.coeFn_toLp, modeDerivY_schwartz φ ▸
      (SchwartzMap.derivCLM ℂ ℂ φ).coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume, hψ2.coeFn_toLp,
      hdψ2.coeFn_toLp] with y h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6, hdψ_eq]; dsimp only [ψ, SchwartzMap.derivCLM_apply]
    simp only [RCLike.inner_apply, map_add, map_mul, Complex.conj_ofReal]; ring
  rw [integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)] at hsum
  rw [L2.inner_def, L2.inner_def]; exact eq_neg_of_add_eq_zero_left hsum
/-! ### 5. Sharp 1D Agmon Inequality and Modewise Biot–Savart $L^\infty$ Bounds -/
private lemma integral_inv_sq_add_two_pi_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ ξ : ℝ, (a ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹ = (2 * a)⁻¹ := by
  have hrew : (fun ξ : ℝ ↦ (a ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) =
      fun ξ ↦ a⁻¹ ^ 2 * (1 + ((2 * Real.pi / a) * ξ) ^ 2)⁻¹ := by ext ξ; field_simp [ha.ne']
  have hc : 0 < 2 * Real.pi / a := by positivity
  rw [hrew, integral_const_mul,
    Measure.integral_comp_mul_left (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (2 * Real.pi / a),
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_inv, abs_of_pos hc]
  field_simp [ha.ne', Real.pi_ne_zero]
private lemma agmon_fourier_l1_bound {w : ModeL2} (hw : MemModeH1 w) {a : ℝ} (ha : 0 < a) :
    Integrable (modeFourier w : ℝ → ℂ) volume ∧
      (∫ ξ : ℝ, ‖modeFourier w ξ‖) ^ 2 ≤
        (2 * a)⁻¹ * (a ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2) := by
  have hpos : ∀ ξ : ℝ, 0 < a ^ 2 + (2 * Real.pi * ξ) ^ 2 := fun ξ ↦ by positivity
  let f : ℝ → ℝ := fun ξ ↦ (Real.sqrt (a ^ 2 + (2 * Real.pi * ξ) ^ 2))⁻¹
  have hf_sq : ∀ ξ, f ξ ^ 2 = (a ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹ := fun ξ ↦ by
    dsimp only [f]; rw [inv_pow, Real.sq_sqrt (hpos ξ).le]
  have hf_meas : AEStronglyMeasurable f volume :=
    ((continuous_const.add ((continuous_const.mul continuous_id).pow 2)).sqrt.inv₀
      (fun ξ ↦ (Real.sqrt_pos.mpr (hpos ξ)).ne')).aestronglyMeasurable
  have hf_mem : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hf_meas]
    have hrew : (fun ξ : ℝ ↦ (a ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) =
        fun ξ ↦ a⁻¹ ^ 2 * (1 + ((2 * Real.pi / a) * ξ) ^ 2)⁻¹ := by ext ξ; field_simp [ha.ne']
    exact (hrew ▸ (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _).congr
      (.of_forall fun ξ ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs, hf_sq])
  obtain ⟨hg_mem, hInt_g⟩ := memLp_sqrt_sq_add_mul_fourier hw a
  have hfg : ∀ ξ, f ξ * (Real.sqrt (a ^ 2 + (2 * Real.pi * ξ) ^ 2) * ‖modeFourier w ξ‖) =
      ‖modeFourier w ξ‖ := fun ξ ↦ by
    dsimp only [f]; rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos ξ)).ne', one_mul]
  refine ⟨(integrable_norm_iff (Lp.aestronglyMeasurable _)).mp
    ((hf_mem.integrable_mul hg_mem).congr (.of_forall hfg)), ?_⟩
  have hcs := integral_mul_le_sqrt_mul_sqrt hf_mem hg_mem
  rw [integral_congr_ae (.of_forall hfg), (integral_congr_ae (.of_forall hf_sq)).trans
    (integral_inv_sq_add_two_pi_mul_sq ha), hInt_g] at hcs
  exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hcs 2).trans_eq <| by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
private theorem modeFourier_symm_eq_modeReflect_modeFourier (g : ModeL2) :
    modeFourier.symm g = modeReflect (modeFourier g) := by
  refine DenseRange.induction_on
    (p := fun v ↦ modeFourier.symm v = modeReflect (modeFourier v))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g
    (isClosed_eq modeFourier.symm.continuous (modeReflect.continuous.comp modeFourier.continuous))
    fun φ ↦ ?_
  change 𝓕⁻ (φ.toLp 2 volume) = modeReflect (𝓕 (φ.toLp 2 volume))
  rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [(𝓕⁻ φ).coeFn_toLp 2 volume, coeFn_modeReflect ((𝓕 φ).toLp 2 volume),
    ae_eq_comp_neg ((𝓕 φ).coeFn_toLp 2 volume)] with y h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourier_coe]
private lemma eLpNorm_top_le_fourierInv_bound {w : ModeL2} (hw : MemModeH1 w) :
    eLpNorm w ⊤ volume ≤ ENNReal.ofReal (∫ ξ : ℝ, ‖modeFourier w ξ‖) := by
  have hu2 : MemLp (modeFourier w : ℝ → ℂ) 2 volume := Lp.memLp (modeFourier w)
  have hinv_eq : w = modeReflect (modeFourier (hu2.toLp (modeFourier w : ℝ → ℂ))) := by
    rw [show hu2.toLp (modeFourier w : ℝ → ℂ) = modeFourier w from Lp.ext_iff.mpr hu2.coeFn_toLp,
      ← modeFourier_symm_eq_modeReflect_modeFourier, modeFourier.symm_apply_apply]
  have hinv : (w : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ 𝓕 (modeFourier w : ℝ → ℂ) (-y) := by
    conv_lhs => rw [hinv_eq]
    exact (coeFn_modeReflect _).trans
      (ae_eq_comp_neg ((agmon_fourier_l1_bound hw zero_lt_one).1.coeFn_fourier_toLp hu2))
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable w)]; refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [hinv] with y hy
  rw [hy, Real.fourier_eq]
  exact (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [Circle.norm_smul])
/-- Every mode in `MemModeH1` is essentially bounded ($L^\infty$). -/
theorem eLpNorm_top_ne_top_of_memModeH1 {w : ModeL2} (hw : MemModeH1 w) : eLpNorm w ⊤ volume ≠ ⊤ :=
  ((eLpNorm_top_le_fourierInv_bound hw).trans_lt ENNReal.ofReal_lt_top).ne
/-- **Sharp 1D Agmon inequality** (sharp constant $1$):
$\|w\|_{L^\infty}^2 \le \|w\|_{L^2} \|\partial_y w\|_{L^2}$ for all $w \in H^1(\mathbb{R})$. -/
theorem eLpNorm_top_sq_le_norm_mul_modeDerivY {w : ModeL2} (hw : MemModeH1 w) :
    (eLpNorm w ⊤ volume).toReal ^ 2 ≤ ‖w‖ * ‖modeDerivY w‖ := by
  have hle_C : (eLpNorm w ⊤ volume).toReal ≤ ∫ ξ : ℝ, ‖modeFourier w ξ‖ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNorm_top_le_fourierInv_bound hw)).trans_eq
      (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _))
  have hparam : ∀ a > 0, (eLpNorm w ⊤ volume).toReal ^ 2 ≤
      (a / 2) * ‖w‖ ^ 2 + (2 * a)⁻¹ * ‖modeDerivY w‖ ^ 2 := fun a ha ↦
    calc _ ≤ (∫ ξ : ℝ, ‖modeFourier w ξ‖) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle_C 2
      _ ≤ (2 * a)⁻¹ * (a ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2) := (agmon_fourier_l1_bound hw ha).2
      _ = _ := by field_simp [ha.ne']
  by_cases hw0 : ‖w‖ = 0
  · obtain rfl : w = 0 := norm_eq_zero.mp hw0
    rw [(eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume)).trans eLpNorm_zero]; simp
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    by_cases hdw0 : ‖modeDerivY w‖ = 0
    · rw [hdw0, mul_zero]; by_contra hgt; push Not at hgt
      have hbd := hparam ((eLpNorm w ⊤ volume).toReal ^ 2 / ‖w‖ ^ 2) (by positivity)
      rw [hdw0, zero_pow two_ne_zero, mul_zero, add_zero,
        show (eLpNorm w ⊤ volume).toReal ^ 2 / ‖w‖ ^ 2 / 2 * ‖w‖ ^ 2 =
          (eLpNorm w ⊤ volume).toReal ^ 2 / 2 by field_simp [hw_pos.ne']] at hbd; linarith
    · have hdw_pos : 0 < ‖modeDerivY w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdw0)
      exact (hparam (‖modeDerivY w‖ / ‖w‖) (by positivity)).trans_eq <| by
        field_simp [hw_pos.ne', hdw_pos.ne']; ring
private lemma norm_modeDerivY_modeStreamDx_le {j : ℤ} (hj : j ≠ 0) (w : ModeL2) :
    ‖modeDerivY (modeStreamDx j w)‖ ≤ ‖w‖ := by
  have hj_abs : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
  rw [modeDerivY_modeStreamDx_eq hj w, norm_smul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast]
  calc |(j : ℝ)| * ‖modeStreamDy j w‖ ≤ |(j : ℝ)| * ((2 * |(j : ℝ)|)⁻¹ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ w).trans
          (mul_le_mul_of_nonneg_right (norm_modeStreamDy_le hj) (norm_nonneg w))) hj_abs.le
    _ = (1 / 2) * ‖w‖ := by field_simp [hj_abs.ne']
    _ ≤ ‖w‖ := by linarith [norm_nonneg w]
private lemma norm_modeDerivY_modeStreamDy_le {j : ℤ} (hj : j ≠ 0) (w : ModeL2) :
    ‖modeDerivY (modeStreamDy j w)‖ ≤ ‖w‖ := by
  have hsq : ‖modeDerivY (modeStreamDy j w)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_eq_integral_fourier (modeDerivY (modeStreamDy j w)), norm_sq_eq_integral_fourier w]
    refine integral_mono_ae (integrable_sq_norm_fourier _) (integrable_sq_norm_fourier _) ?_
    filter_upwards [coeFn_modeFourier_modeDerivY (memModeH1_modeStreamDy hj w),
      coeFn_modeFourier_modeStreamDy hj w] with ξ h1 h2
    have hpt : ‖modeFourier (modeDerivY (modeStreamDy j w)) ξ‖ ≤ ‖modeFourier w ξ‖ := by
      rw [h1, h2, show 2 * Real.pi * Complex.I * (ξ : ℂ) =
          Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) by push_cast; ring]
      simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_inv, abs_of_nonneg (denom_pos hj ξ).le]
      have hsqt : |2| * |Real.pi| * |ξ| * (|2| * |Real.pi| * |ξ|) = (2 * Real.pi * ξ) ^ 2 := by
        rw [abs_of_pos (zero_lt_two' ℝ), abs_of_pos Real.pi_pos,
          show 2 * Real.pi * |ξ| * (2 * Real.pi * |ξ|) = (2 * Real.pi) ^ 2 * |ξ| ^ 2 by ring,
          sq_abs]; ring
      rw [← mul_assoc, ← mul_assoc, hsqt, ← div_eq_mul_inv]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one (denom_pos hj ξ)).mpr (le_add_of_nonneg_left (sq_nonneg _)))
    exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
  nlinarith [norm_nonneg (modeDerivY (modeStreamDy j w)), norm_nonneg w]
private lemma ae_norm_le_eLpNorm_top {u : ModeL2} (hu : eLpNorm u ⊤ volume ≠ ⊤) :
    ∀ᵐ y ∂volume, ‖u y‖ ≤ (eLpNorm u ⊤ volume).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := (u : ℝ → ℂ)) (μ := volume)] with y hy
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at hy
  simpa [eNorm_eq_nnNorm] using ENNReal.toReal_mono hu hy
private lemma eLpNorm_top_pair_le {u v : ModeL2}
    (hu : eLpNorm u ⊤ volume ≠ ⊤) (hv : eLpNorm v ⊤ volume ≠ ⊤) :
    eLpNorm (fun y : ℝ ↦ Real.sqrt (‖u y‖ ^ 2 + ‖v y‖ ^ 2)) ⊤ volume ≤
      ENNReal.ofReal (Real.sqrt
        ((eLpNorm u ⊤ volume).toReal ^ 2 + (eLpNorm v ⊤ volume).toReal ^ 2)) := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.sqrt (‖u y‖ ^ 2 + ‖v y‖ ^ 2)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable u).norm.pow 2).add ((Lp.aestronglyMeasurable v).norm.pow 2))
  rw [eLpNorm_exponent_top hmeas]; refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_norm_le_eLpNorm_top hu, ae_norm_le_eLpNorm_top hv] with y hyu hyv
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hyu 2)
    (pow_le_pow_left₀ (norm_nonneg _) hyv 2))
section StreamLinfty
variable {j : ℤ}
/-- Modewise $L^\infty$ bound for $\partial_x \Delta_j^{-1} w$ when $j \ne 0$. -/
theorem eLpNorm_top_modeStreamDx_sq_le (hj : j ≠ 0) (w : ModeL2) :
    (eLpNorm (modeStreamDx j w) ⊤ volume).toReal ^ 2 ≤ ‖modeStreamDx j w‖ * ‖w‖ :=
  (eLpNorm_top_sq_le_norm_mul_modeDerivY (memModeH1_modeStreamDx hj w)).trans
    (mul_le_mul_of_nonneg_left (norm_modeDerivY_modeStreamDx_le hj w) (norm_nonneg _))
/-- Modewise $L^\infty$ bound for $\partial_y \Delta_j^{-1} w$ when $j \ne 0$. -/
theorem eLpNorm_top_modeStreamDy_sq_le (hj : j ≠ 0) (w : ModeL2) :
    (eLpNorm (modeStreamDy j w) ⊤ volume).toReal ^ 2 ≤ ‖modeStreamDy j w‖ * ‖w‖ :=
  (eLpNorm_top_sq_le_norm_mul_modeDerivY (memModeH1_modeStreamDy hj w)).trans
    (mul_le_mul_of_nonneg_left (norm_modeDerivY_modeStreamDy_le hj w) (norm_nonneg _))
/-- The Euclidean norm of $\nabla_j \Delta_j^{-1} w$ is essentially bounded for $j \ne 0$. -/
theorem eLpNorm_top_modeStreamGrad_ne_top (hj : j ≠ 0) (w : ModeL2) :
    eLpNorm (fun y : ℝ ↦ Real.sqrt (‖modeStreamDx j w y‖ ^ 2 + ‖modeStreamDy j w y‖ ^ 2))
      ⊤ volume ≠ ⊤ :=
  ((eLpNorm_top_pair_le (eLpNorm_top_ne_top_of_memModeH1 (memModeH1_modeStreamDx hj w))
    (eLpNorm_top_ne_top_of_memModeH1 (memModeH1_modeStreamDy hj w))).trans_lt
      ENNReal.ofReal_lt_top).ne
/-- First modewise Biot–Savart $L^\infty$ bound `\eqref{prima stima grad psi}` ($j \ne 0$). -/
theorem eLpNorm_top_modeStreamGrad_sq_le (hj : j ≠ 0) (w : ModeL2) :
    (eLpNorm (fun y : ℝ ↦ Real.sqrt (‖modeStreamDx j w y‖ ^ 2 + ‖modeStreamDy j w y‖ ^ 2))
        ⊤ volume).toReal ^ 2 ≤
      2 * Real.sqrt (‖modeStreamDx j w‖ ^ 2 + ‖modeStreamDy j w‖ ^ 2) * ‖w‖ := by
  have h1 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNorm_top_pair_le
    (eLpNorm_top_ne_top_of_memModeH1 (memModeH1_modeStreamDx hj w))
    (eLpNorm_top_ne_top_of_memModeH1 (memModeH1_modeStreamDy hj w)))).trans_eq
    (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
  have hsq := (pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2).trans_eq (Real.sq_sqrt (by positivity))
  have hdx : ‖modeStreamDx j w‖ ≤ Real.sqrt (‖modeStreamDx j w‖ ^ 2 + ‖modeStreamDy j w‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖modeStreamDy j w‖]))
  have hdy : ‖modeStreamDy j w‖ ≤ Real.sqrt (‖modeStreamDx j w‖ ^ 2 + ‖modeStreamDy j w‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖modeStreamDx j w‖]))
  linarith [eLpNorm_top_modeStreamDx_sq_le hj w, eLpNorm_top_modeStreamDy_sq_le hj w,
    mul_le_mul_of_nonneg_right hdx (norm_nonneg w), mul_le_mul_of_nonneg_right hdy (norm_nonneg w)]
/-- Second modewise Biot–Savart $L^\infty$ bound `\eqref{seconda stima grad psi}` ($j \ne 0$,
$w \in H^1$). -/
theorem eLpNorm_top_modeStreamGrad_sq_le_of_memModeH1 (hj : j ≠ 0) {w : ModeL2} (hw : MemModeH1 w) :
    (eLpNorm (fun y : ℝ ↦ Real.sqrt (‖modeStreamDx j w y‖ ^ 2 + ‖modeStreamDy j w y‖ ^ 2))
        ⊤ volume).toReal ^ 2 ≤
      2 * (‖modeStreamDx j w‖ ^ 2 + ‖modeStreamDy j w‖ ^ 2) ^ ((3 : ℝ) / 4) *
        ((j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2) ^ ((1 : ℝ) / 4) := by
  set A : ℝ := ‖modeStreamDx j w‖ ^ 2 + ‖modeStreamDy j w‖ ^ 2
  set B : ℝ := (j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hinterp : ‖w‖ ≤ A ^ ((1 : ℝ) / 4) * B ^ ((1 : ℝ) / 4) :=
    ((Real.sqrt_sq (norm_nonneg w)).symm.le.trans
      (Real.sqrt_le_sqrt (norm_sq_le_modeStreamGrad_mul_grad hj hw))).trans_eq <| by
        rw [Real.sqrt_mul (Real.sqrt_nonneg A), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hA, ← Real.rpow_mul hB]; norm_num
  have hpow : A ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4) = A ^ ((3 : ℝ) / 4) := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · rw [← hA0]; norm_num
    · rw [← Real.rpow_add hApos]; norm_num
  calc _ ≤ 2 * Real.sqrt A * ‖w‖ := eLpNorm_top_modeStreamGrad_sq_le hj w
    _ ≤ 2 * Real.sqrt A * (A ^ ((1 : ℝ) / 4) * B ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hinterp (by positivity)
    _ = 2 * A ^ ((3 : ℝ) / 4) * B ^ ((1 : ℝ) / 4) := by rw [Real.sqrt_eq_rpow, ← hpow]; ring
end StreamLinfty
/-! ### 6. Non-Vacuity and Sharpness Witnesses -/
/-- Standard unit Gaussian mode $y \mapsto e^{-y^2/2}$ in `ModeL2`. -/
def modeGaussian : ModeL2 :=
  (show MemLp (fun y : ℝ ↦ (Real.exp (-(y ^ 2) / 2) : ℂ)) 2 volume by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    exact (integrable_exp_neg_mul_sq zero_lt_one).congr (.of_forall fun y ↦ by
      dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← Real.exp_nat_mul]; congr 1; ring)).toLp _
theorem coeFn_modeGaussian :
    (modeGaussian : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (Real.exp (-(y ^ 2) / 2) : ℂ) :=
  MemLp.coeFn_toLp _
/-- Non-vacuity witness: `modeGaussian` is nonzero in `ModeL2`. -/
theorem modeGaussian_ne_zero : modeGaussian ≠ 0 := fun hzero ↦ by
  have h0 := congrFun (Measure.eq_of_ae_eq (coeFn_modeGaussian.symm.trans
    (hzero ▸ Lp.coeFn_zero ℂ 2 volume)) (by fun_prop) continuous_const) 0
  have hre := congrArg Complex.re h0; norm_num at hre
private lemma modeGaussian_eq_schwartz :
    modeGaussian = (SchwartzMap.gaussian (V := ℝ) (b := ((1 / 2 : ℝ) : ℂ))
      (by norm_num)).toLp 2 volume := by
  let gs := SchwartzMap.gaussian (V := ℝ) (b := ((1 / 2 : ℝ) : ℂ)) (by norm_num)
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_modeGaussian, gs.coeFn_toLp 2 volume] with y h1 h2
  rw [h1, h2, show (gs : ℝ → ℂ) y = (Real.exp (-(1 / 2 * ‖y‖ ^ 2)) : ℂ) from
    congrFun (SchwartzMap.coe_gaussian_ofReal (c := 1 / 2) (by norm_num)) y]
  simp only [Real.norm_eq_abs, sq_abs]; congr 2; ring
/-- `modeGaussian` belongs to `MemModeY2`. -/
theorem memModeY2_modeGaussian : MemModeY2 modeGaussian :=
  modeGaussian_eq_schwartz ▸ memModeY2_schwartz _
/-- `modeGaussian` belongs to `MemModeH2`. -/
theorem memModeH2_modeGaussian : MemModeH2 modeGaussian :=
  modeGaussian_eq_schwartz ▸ memModeH2_schwartz _
/-- Non-vacuity witness: `modeGaussian` lies in `MemModePoiseuilleDomain j` for every $j$. -/
theorem memModePoiseuilleDomain_modeGaussian (j : ℤ) : MemModePoiseuilleDomain j modeGaussian :=
  ⟨memModeH2_modeGaussian, fun _ ↦ memModeY2_modeGaussian⟩
private lemma memLp_inv_sqrt_one_add_sq :
    MemLp (fun y : ℝ ↦ (((Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ)) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr <| integrable_inv_one_add_sq.congr
    (.of_forall fun y ↦ by
      dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by positivity)])
/-- Negative witness: `MemModeY` is a proper predicate on `ModeL2`. -/
theorem exists_not_memModeY : ∃ w : ModeL2, ¬ MemModeY w := by
  refine ⟨memLp_inv_sqrt_one_add_sq.toLp _, fun hw ↦ ?_⟩
  have hint : Integrable (fun y : ℝ ↦ y ^ 2 / (1 + y ^ 2)) volume :=
    ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw).congr <| by
      filter_upwards [memLp_inv_sqrt_one_add_sq.coeFn_toLp] with y hy
      rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by positivity),
        div_eq_mul_inv]
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Ici (1 : ℝ)) volume :=
    hint.integrableOn.mono' aestronglyMeasurable_const <| by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [show (1 : ℝ) ≤ y from hy]
  rw [integrableOn_const_iff] at hconst
  have hlt : volume (Set.Ici (1 : ℝ)) < ⊤ := hconst.resolve_left (by norm_num)
  rw [Real.volume_Ici] at hlt; exact lt_irrefl ⊤ hlt
/-- Negative witness: `MemModeY2` is a proper predicate on `ModeL2`. -/
theorem exists_not_memModeY2 : ∃ w : ModeL2, ¬ MemModeY2 w :=
  let ⟨w, hw⟩ := exists_not_memModeY; ⟨w, fun hw2 ↦ hw (memModeY_of_memModeY2 hw2)⟩
/-- Negative witness: `MemModeH1` is a proper predicate on `ModeL2`. -/
theorem exists_not_memModeH1 : ∃ w : ModeL2, ¬ MemModeH1 w :=
  let ⟨u, hu⟩ := exists_not_memModeY
  ⟨modeFourier.symm u, fun h ↦ hu (by rwa [memModeH1_iff, modeFourier.apply_symm_apply] at h)⟩
/-- Negative witness: `MemModeH2` is a proper predicate on `ModeL2`. -/
theorem exists_not_memModeH2 : ∃ w : ModeL2, ¬ MemModeH2 w :=
  let ⟨w, hw⟩ := exists_not_memModeH1; ⟨w, fun hw2 ↦ hw (memModeH1_of_memModeH2 hw2)⟩
end Papers.arxiv_2108_11602
