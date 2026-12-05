module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Paolo Novati, "Exponentially
   convergent trapezoidal rules to approximate fractional powers of operators", arXiv:2107.05860
   (v1), https://arxiv.org/abs/2107.05860, DOI: https://doi.org/10.1007/s10915-022-01837-4.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_05860.Basic
public import PaperLib.Analysis.Spectral.GroundStatePerturbation.Basic
public import PaperLib.Analysis.UnboundedOperator.Multiplication
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Powers of Unbounded Self-Adjoint Operators and Resolvent Quadrature

This module formalizes the unbounded self-adjoint operator framework, negative fractional powers
$\mathcal{L}^{-\alpha}$, eigenbasis spectral expansions, Balakrishnan–Dunford–Taylor resolvent
integral representations, operator trapezoidal quadrature rules, spectral supremum and eigenvalue
error bounds, and concrete operator witnesses from Sections 1, 2, 3, and 4.5 of Lidia Aceto and
Paolo Novati, *"Exponentially convergent trapezoidal rules to approximate fractional powers of
operators"* (`arXiv:2107.05860v1`), under standard Lean axioms.

All abstract operator definitions and theorems are formulated universe-polymorphically on
arbitrary complex Hilbert spaces `H` (without finite-dimensionality or separability restrictions)
for possibly unbounded self-adjoint operators `L : H →ₗ.[ℂ] H` satisfying
$\sigma(\mathcal{L}) \subseteq [1, +\infty)$, represented canonically via `L.HasLowerBound 1` and
linked to `LinearPMap.rpow` and `LinearPMap.realSpectralPVM`.

## Main declarations

* `hasLowerBound_one_iff_realSpectrum_subset`, `hasLowerBound_one_iff_spectrum_subset`:
  equivalence between `L.HasLowerBound 1`, `L.realSpectrum ⊆ Set.Ici 1`, and
  $\sigma(\mathcal{L}) \subseteq [1, +\infty)$.
* `negFracPowerSymbol`, `opNegFracPower`, `opNegFracPower_toPMap_eq_rpow`: bounded negative
  fractional power $\mathcal{L}^{-\alpha} : H \to_L[\mathbb{C}] H$ and its `LinearPMap.rpow`
  bridge.
* `hasSum_opNegFracPower_of_hilbertBasis`, `opNegFracPower_eq_tsum_of_hilbertBasis`: eigenbasis
  spectral series $\mathcal{L}^{-\alpha} g = \sum_j \mu_j^{-\alpha} \langle \varphi_j, g \rangle
  \varphi_j$ (``, L135).
* `invOneAddSmul`, `opNegFracPower_eq_integral_invOneAddSmul`: scaled operator resolvent
  $(\mathcal{I} + s \mathcal{L})^{-1}$ and exact Bochner integral formula (``, L156).
* `opFracQuad`, `opFracError`, `opFracError_le_of_scalarFracError_le`,
  `opFracError_le_mul_of_quadError_le`, `scalarFracError_le_opFracError_of_eigenvector`: operator
  quadrature rule, operator error (``, L347), uniform spectral bounds, and
  unit-eigenvector lower bounds.
* `benchmarkOp`, `unboundedSeqOp`: artificial benchmark operator $\mathrm{diag}(1, \dots, 100)^8$
  (`L476`, ``) and genuinely unbounded diagonal operator on $\ell^2(\mathbb{N},
  \mathbb{C})$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2107_05860

open Complex Filter MeasureTheory Quadrature Set TauCeti
open scoped InnerProductSpace LinearPMap ENNReal Topology

/-! ### Bounded Borel symbols for fractional powers, resolvents, and quadrature -/

/-- Bounded Borel symbol $r \mapsto \max(r, 1)^{-\alpha}$ on $\mathbb{R}$ for $\alpha \ge 0$. -/
noncomputable def negFracPowerSymbol (α : ℝ) (hα : 0 ≤ α) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (((max r 1) ^ (-α) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp ((measurable_id.max measurable_const).pow_const _))
    ⟨1, zero_le_one, fun r ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (Real.rpow_nonneg (zero_le_one.trans (le_max_right r 1)) (-α))]
      exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_right r 1) (neg_nonpos.mpr hα)⟩

@[simp, grind =] theorem negFracPowerSymbol_apply (α : ℝ) (hα : 0 ≤ α) (r : ℝ) :
    negFracPowerSymbol α hα r = (((max r 1) ^ (-α) : ℝ) : ℂ) := by
  exact BoundedBorelFunction.ofFunction_apply ..

/-- Bounded Borel symbol for $(\mathcal{I} + s \mathcal{L})^{-1}$, equal to
$r \mapsto (1 + s \max(r, 1))^{-1}$ for $s \ge 0$ and $1$ for $s < 0$. -/
noncomputable def invOneAddSmulSymbol (s : ℝ) : BoundedBorelFunction ℝ :=
  if hs : 0 ≤ s then
    BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (((1 + s * max r 1)⁻¹ : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.add (measurable_const.mul (measurable_id.max measurable_const))).inv))
      ⟨1, zero_le_one, fun r ↦ by
        have hd : 1 ≤ 1 + s * max r 1 := by nlinarith [le_max_right r 1]
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hd))]
        exact inv_le_one_of_one_le₀ hd⟩
  else 1

@[simp, grind =] theorem invOneAddSmulSymbol_apply (s r : ℝ) :
    invOneAddSmulSymbol s r = if 0 ≤ s then (((1 + s * max r 1)⁻¹ : ℝ) : ℂ) else 1 := by
  unfold invOneAddSmulSymbol; split_ifs with hs <;> simp

theorem invOneAddSmulSymbol_of_nonneg {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    invOneAddSmulSymbol s r = (((1 + s * max r 1)⁻¹ : ℝ) : ℂ) := by simp [hs]

theorem invOneAddSmulSymbol_of_nonpos {s : ℝ} (hs : s ≤ 0) (r : ℝ) :
    invOneAddSmulSymbol s r = 1 := by
  by_cases h0 : 0 ≤ s <;> simp [h0, le_antisymm hs]

/-- Bounded Borel symbol of $\mathcal{Q}_{M,N,h}^\alpha(g_{\mathcal{L},\psi})$. -/
noncomputable def opFracQuadSymbol (α : ℝ) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) :
    BoundedBorelFunction ℝ :=
  ((2 * Real.sin (α * Real.pi) / Real.pi * h : ℝ) : ℂ) • ∑ ℓ ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    ((ψ (ℓ * h) ^ (2 * α - 1) * deriv ψ (ℓ * h) : ℝ) : ℂ) • invOneAddSmulSymbol (ψ (ℓ * h) ^ 2)

theorem opFracQuadSymbol_def (α : ℝ) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) :
    opFracQuadSymbol α M N h ψ =
      ((2 * Real.sin (α * Real.pi) / Real.pi * h : ℝ) : ℂ) • ∑ ℓ ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        ((ψ (ℓ * h) ^ (2 * α - 1) * deriv ψ (ℓ * h) : ℝ) : ℂ) •
          invOneAddSmulSymbol (ψ (ℓ * h) ^ 2) := by rfl

/-- Pointwise evaluation of `opFracQuadSymbol` matches `scalarFracQuad` at $\max(r, 1)$. -/
@[simp, grind =] theorem opFracQuadSymbol_apply (α : ℝ) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    opFracQuadSymbol α M N h ψ r =
      ((scalarFracQuad α M N h
        (transformedIntegrand (scalarResolventIntegrand α (max r 1)) ψ) : ℝ) : ℂ) := by
  have hsum : ∀ (s : Finset ℤ) (F : ℤ → BoundedBorelFunction ℝ),
      (∑ ℓ ∈ s, F ℓ) r = ∑ ℓ ∈ s, F ℓ r := fun s F ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [opFracQuadSymbol_def, BoundedBorelFunction.smul_apply, hsum, scalarFracQuad_def,
    sincQuadTrunc_def]
  simp only [BoundedBorelFunction.smul_apply, invOneAddSmulSymbol_of_nonneg (sq_nonneg _),
    transformedIntegrand_apply, scalarResolventIntegrand_apply, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma clm_ext_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S T : E →L[ℂ] E} (h : ∀ x : E, ⟪x, S x⟫_ℂ = ⟪x, T x⟫_ℂ) : S = T := by
  have hlin : S.toLinearMap = T.toLinearMap :=
    (ext_inner_map S.toLinearMap T.toLinearMap).mp fun x ↦ by
      simpa only [ContinuousLinearMap.coe_coe, inner_conj_symm] using
        congrArg (starRingEnd ℂ) (h x)
  ext x; exact LinearMap.congr_fun hlin x

/-! ### Spectral lower bound and negative fractional power $\mathcal{L}^{-\alpha}$ -/

section AbstractOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `L.HasLowerBound c` is equivalent to `L.realSpectrum ⊆ Set.Ici c`. -/
theorem hasLowerBound_iff_realSpectrum_subset_Ici {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (c : ℝ) : L.HasLowerBound c ↔ L.realSpectrum ⊆ Set.Ici c :=
  L.hasLowerBound_iff_forall_realSpectrum hL c

/-- `L.HasLowerBound 1` is equivalent to `L.realSpectrum ⊆ Set.Ici 1`. -/
theorem hasLowerBound_one_iff_realSpectrum_subset {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) :
    L.HasLowerBound 1 ↔ L.realSpectrum ⊆ Set.Ici 1 :=
  hasLowerBound_iff_realSpectrum_subset_Ici hL 1

/-- Equivalence between `L.HasLowerBound 1` and $\sigma(\mathcal{L}) \subseteq [1, +\infty)$. -/
theorem hasLowerBound_one_iff_spectrum_subset {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) :
    L.HasLowerBound 1 ↔ ∀ z ∈ L.spectrum, z.im = 0 ∧ 1 ≤ z.re := by
  rw [L.hasLowerBound_iff_forall_realSpectrum hL 1]
  refine ⟨fun h z hz ↦ ?_, fun h r hr ↦ (h (r : ℂ) (LinearPMap.mem_realSpectrum_iff.mp hr)).2⟩
  have him : z.im = 0 := hL.spectrum_subset_im_eq_zero hz
  have hz_eq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [him])
  exact ⟨him, h z.re (LinearPMap.mem_realSpectrum_iff.mpr (hz_eq ▸ hz))⟩

private lemma ae_ge_one_realSpectralPVM {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) : ∀ᶠ r in (L.realSpectralPVM hL).ae, 1 ≤ r := by
  have hproj : (L.realSpectralPVM hL).proj (Set.Iio 1) measurableSet_Iio = 0 := by
    rw [← L.spectralPVM_eq_realSpectralPVM hL]
    exact (L.hasLowerBound_iff_spectralPVM_proj_Iio_eq_zero hL 1).mp hL_lb
  have hmem :=
    ((L.realSpectralPVM hL).proj_eq_zero_iff_compl_mem_ae (Set.Iio 1) measurableSet_Iio).mp hproj
  rwa [Set.compl_Iio] at hmem

private lemma pvm_integral_apply_eigenvector {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (f : BoundedBorelFunction ℝ) {v : L.domain} {lam : ℝ} (hv : L v = (lam : ℂ) • (v : H)) :
    (L.realSpectralPVM hL).integral f (v : H) = f lam • (v : H) := by
  set P := L.realSpectralPVM hL
  have hm : MeasurableSet ({lam} : Set ℝ) := measurableSet_singleton lam
  have hPv : P.proj {lam} hm (v : H) = (v : H) := by
    rw [show P = L.spectralPVM hL from (L.spectralPVM_eq_realSpectralPVM hL).symm]
    exact (L.spectralPVM_proj_singleton_eq_self_iff hL lam (v : H)).mpr ⟨v.2, hv⟩
  have hmul : f * BoundedBorelFunction.indicator {lam} hm 1 =
      f lam • BoundedBorelFunction.indicator {lam} hm 1 := by
    ext r; by_cases hr : r = lam <;> simp [hr]
  calc P.integral f (v : H) = P.integral f (P.proj {lam} hm (v : H)) := by rw [hPv]
    _ = P.integral (f * BoundedBorelFunction.indicator {lam} hm 1) (v : H) := by
          rw [← P.integral_indicator hm, ← mul_apply_eq_comp, ← map_mul]
    _ = f lam • P.proj {lam} hm (v : H) := by
          rw [hmul, _root_.map_smul, P.integral_indicator hm, _root_.smul_apply]
    _ = f lam • (v : H) := by rw [hPv]

/-- Bounded negative fractional power $\mathcal{L}^{-\alpha} : H \to_L[\mathbb{C}] H$ for
$\alpha \ge 0$ (totalized to $0$ for $\alpha < 0$). -/
noncomputable def opNegFracPower (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (α : ℝ) : H →L[ℂ] H :=
  if hα : 0 ≤ α then (L.realSpectralPVM hL).integral (negFracPowerSymbol α hα) else 0

theorem opNegFracPower_def (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (α : ℝ) :
    opNegFracPower L hL α =
      if hα : 0 ≤ α then (L.realSpectralPVM hL).integral (negFracPowerSymbol α hα) else 0 :=
  by rfl

theorem opNegFracPower_of_nonneg {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) {α : ℝ} (hα : 0 ≤ α) :
    opNegFracPower L hL α = (L.realSpectralPVM hL).integral (negFracPowerSymbol α hα) := by
  rw [opNegFracPower_def]; split_ifs; rfl

@[simp] theorem opNegFracPower_of_neg {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) {α : ℝ}
    (hα : α < 0) : opNegFracPower L hL α = 0 := by
  rw [opNegFracPower_def]; split_ifs with h; · linarith
  rfl

@[simp] theorem opNegFracPower_zero {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) :
    opNegFracPower L hL 0 = 1 := by
  rw [opNegFracPower_of_nonneg hL le_rfl, show negFracPowerSymbol 0 le_rfl = 1 by ext; simp,
    map_one]

/-- Bridge to canonical `LinearPMap.rpow` for `L.HasLowerBound 1` and `0 ≤ α`. -/
theorem opNegFracPower_toPMap_eq_rpow {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {α : ℝ} (hα : 0 ≤ α) :
    ((opNegFracPower L hL α : H →ₗ[ℂ] H).toPMap ⊤) =
      L.rpow hL (hL_lb.isNonnegative zero_le_one) (-α) := by
  have hmeas : Measurable (fun r : ℝ ↦ (max r 1) ^ (-α)) :=
    (measurable_id.max measurable_const).pow_const (-α)
  have hae : (fun r : ℝ ↦ (max r 0) ^ (-α)) =ᶠ[(L.spectralPVM hL).ae]
      fun r : ℝ ↦ (max r 1) ^ (-α) := by
    rw [L.spectralPVM_eq_realSpectralPVM hL]
    filter_upwards [ae_ge_one_realSpectralPVM hL hL_lb] with r hr
    rw [max_eq_left (zero_le_one.trans hr), max_eq_left hr]
  rw [LinearPMap.rpow_def, LinearPMap.borelFunc_congr_ae hL _ hmeas hae,
    LinearPMap.borelFunc_eq_integral_of_bdd hL hmeas zero_le_one (fun r ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_right r 1)) (-α))]
      exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_right r 1) (neg_nonpos.mpr hα)),
    L.spectralPVM_eq_realSpectralPVM hL, opNegFracPower_of_nonneg hL hα]
  rfl

/-- `opNegFracPower L hL α` is self-adjoint for every `α : ℝ`. -/
theorem isSelfAdjoint_opNegFracPower {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (α : ℝ) :
    IsSelfAdjoint (opNegFracPower L hL α) := by
  by_cases hα : 0 ≤ α
  · rw [opNegFracPower_of_nonneg hL hα]
    change star ((L.realSpectralPVM hL).integral (negFracPowerSymbol α hα)) = _
    rw [← map_star]; congr 1; ext r; simp
  · rw [opNegFracPower_of_neg hL (lt_of_not_ge hα)]; exact IsSelfAdjoint.zero _

/-- `opNegFracPower L hL α` is a positive bounded operator (`0 ≤ opNegFracPower L hL α`). -/
theorem opNegFracPower_nonneg {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (α : ℝ) :
    0 ≤ opNegFracPower L hL α := by
  by_cases hα : 0 ≤ α
  · have hsa := isSelfAdjoint_opNegFracPower hL α
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
    have hsym : ⟪opNegFracPower L hL α x, x⟫_ℂ = ⟪x, opNegFracPower L hL α x⟫_ℂ :=
      hsa.isSymmetric x x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hsym,
      opNegFracPower_of_nonneg hL hα, ← (L.realSpectralPVM hL).integral_diag_eq_inner_integral,
      show (fun r : ℝ ↦ (negFracPowerSymbol α hα r : ℂ)) =
        fun r : ℝ ↦ (((max r 1) ^ (-α) : ℝ) : ℂ) from funext fun r ↦ by simp,
      integral_complex_ofReal, Complex.ofReal_re]
    exact integral_nonneg fun r ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_right r 1)) (-α)
  · rw [opNegFracPower_of_neg hL (lt_of_not_ge hα)]

/-- Operator-norm bound `‖opNegFracPower L hL α‖ ≤ 1`. -/
theorem norm_opNegFracPower_le_one {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (α : ℝ) :
    ‖opNegFracPower L hL α‖ ≤ 1 := by
  by_cases hα : 0 ≤ α
  · rw [opNegFracPower_of_nonneg hL hα]
    refine (L.realSpectralPVM hL).norm_integral_le zero_le_one fun r ↦ ?_
    rw [negFracPowerSymbol_apply, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_right r 1)) (-α))]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_right r 1) (neg_nonpos.mpr hα)
  · rw [opNegFracPower_of_neg hL (lt_of_not_ge hα), norm_zero]; exact zero_le_one

/-! ### Eigenbasis spectral series (``, L135–137) -/

/-- An orthonormal Hilbert eigenbasis with eigenvalues `μ j ≥ c` implies `L.HasLowerBound c`. -/
theorem hasLowerBound_of_hilbertBasis {ι : Type*} {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (e : HilbertBasis ι ℂ H) {μ : ι → ℝ}
    (he : ∀ j, ∃ hj : e j ∈ L.domain, L ⟨e j, hj⟩ = (μ j : ℂ) • e j)
    {c : ℝ} (hμ : ∀ j, c ≤ μ j) : L.HasLowerBound c := by
  rw [L.hasLowerBound_iff_spectralPVM_proj_Iio_eq_zero hL c, L.spectralPVM_eq_realSpectralPVM hL]
  ext x
  rw [L.realSpectralPVM_proj_eq_tsum_of_hilbertBasis hL e he (Set.Iio c) measurableSet_Iio x,
    _root_.zero_apply]
  exact (tsum_congr fun j ↦ by simp [show μ j ∉ Set.Iio c from not_lt.mpr (hμ j)]).trans tsum_zero

/-- An orthonormal eigenbasis with eigenvalues `μ j ≥ 1` implies `L.HasLowerBound 1`. -/
theorem hasLowerBound_one_of_hilbertBasis {ι : Type*} {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (e : HilbertBasis ι ℂ H) {μ : ι → ℝ}
    (he : ∀ j, ∃ hj : e j ∈ L.domain, L ⟨e j, hj⟩ = (μ j : ℂ) • e j) (hμ : ∀ j, 1 ≤ μ j) :
    L.HasLowerBound 1 :=
  hasLowerBound_of_hilbertBasis hL e he hμ

/-- Unconditional Hilbert-space series expansion of $\mathcal{L}^{-\alpha} g$ (``,
L135): $\mathcal{L}^{-\alpha} g = \sum_j \mu_j^{-\alpha} \langle \varphi_j, g \rangle
\varphi_j$. -/
theorem hasSum_opNegFracPower_of_hilbertBasis {ι : Type*} {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (e : HilbertBasis ι ℂ H) {μ : ι → ℝ}
    (he : ∀ j, ∃ hj : e j ∈ L.domain, L ⟨e j, hj⟩ = (μ j : ℂ) • e j)
    (hμ : ∀ j, 1 ≤ μ j) {α : ℝ} (hα : 0 ≤ α) (g : H) :
    HasSum (fun j : ι ↦ ((μ j ^ (-α) : ℝ) : ℂ) • ⟪e j, g⟫_ℂ • e j)
      (opNegFracPower L hL α g) := by
  refine (e.hasSum_repr (opNegFracPower L hL α g)).congr_fun fun j ↦ ?_
  rw [HilbertBasis.repr_apply_apply, opNegFracPower_of_nonneg hL hα,
    L.inner_eigenbasis_integral_realSpectralPVM hL e he (negFracPowerSymbol α hα) g j,
    negFracPowerSymbol_apply, max_eq_left (hμ j), mul_smul]

/-- `tsum` form of the eigenbasis spectral expansion `` (L135). -/
theorem opNegFracPower_eq_tsum_of_hilbertBasis {ι : Type*} {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (e : HilbertBasis ι ℂ H) {μ : ι → ℝ}
    (he : ∀ j, ∃ hj : e j ∈ L.domain, L ⟨e j, hj⟩ = (μ j : ℂ) • e j)
    (hμ : ∀ j, 1 ≤ μ j) {α : ℝ} (hα : 0 ≤ α) (g : H) :
    opNegFracPower L hL α g = ∑' j : ι, ((μ j ^ (-α) : ℝ) : ℂ) • ⟪e j, g⟫_ℂ • e j :=
  (hasSum_opNegFracPower_of_hilbertBasis hL e he hμ hα g).tsum_eq.symm

/-! ### Scaled resolvent $(\mathcal{I} + s \mathcal{L})^{-1}$ and integral `` -/

/-- For `L.HasLowerBound 1` and `s > 0`, `-(s⁻¹ : ℂ)` lies in `L.resolventSet`. -/
theorem neg_inv_mem_resolventSet {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {s : ℝ} (hs : 0 < s) : -(s⁻¹ : ℂ) ∈ L.resolventSet := by
  simpa [Complex.ofReal_inv] using
    (hL_lb.isNonnegative zero_le_one).neg_ofReal_mem_resolventSet hL (inv_pos.mpr hs)

/-- Scaled bounded operator resolvent $(\mathcal{I} + s \mathcal{L})^{-1}$, equal to `1` for
$s \le 0$ and $(-s^{-1}) (-s^{-1} \mathcal{I} - \mathcal{L})^{-1}$ for $s > 0$. -/
noncomputable def invOneAddSmul (L : H →ₗ.[ℂ] H) (_hL : IsSelfAdjoint L)
    (_hL_lb : L.HasLowerBound 1) (s : ℝ) : H →L[ℂ] H :=
  if s ≤ 0 then 1 else (-(s⁻¹ : ℝ) : ℂ) • L.resolvent (-(s⁻¹ : ℂ))

theorem invOneAddSmul_def (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hL_lb : L.HasLowerBound 1)
    (s : ℝ) : invOneAddSmul L hL hL_lb s =
      if s ≤ 0 then 1 else (-(s⁻¹ : ℝ) : ℂ) • L.resolvent (-(s⁻¹ : ℂ)) := by rfl

theorem invOneAddSmul_of_nonpos {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {s : ℝ} (hs : s ≤ 0) : invOneAddSmul L hL hL_lb s = 1 := by
  rw [invOneAddSmul_def]; split_ifs; rfl

theorem invOneAddSmul_of_pos {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {s : ℝ} (hs : 0 < s) :
    invOneAddSmul L hL hL_lb s = (-(s⁻¹ : ℝ) : ℂ) • L.resolvent (-(s⁻¹ : ℂ)) := by
  rw [invOneAddSmul_def]; split_ifs with h; · linarith
  rfl

@[simp] theorem invOneAddSmul_zero {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) : invOneAddSmul L hL hL_lb 0 = 1 :=
  invOneAddSmul_of_nonpos hL hL_lb le_rfl

/-- For `s > 0`, `invOneAddSmul L hL hL_lb s` maps every vector `y : H` into `L.domain`. -/
theorem invOneAddSmul_mem_domain {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {s : ℝ} (hs : 0 < s) (y : H) :
    invOneAddSmul L hL hL_lb s y ∈ L.domain := by
  rw [invOneAddSmul_of_pos hL hL_lb hs, _root_.smul_apply]
  exact Submodule.smul_mem _ _
    (LinearPMap.resolvent_mem_domain (neg_inv_mem_resolventSet hL hL_lb hs) y)

/-- Right-inverse identity $(\mathcal{I} + s \mathcal{L})(\mathcal{I} + s \mathcal{L})^{-1} y = y$
for $s > 0$. -/
theorem add_smul_apply_invOneAddSmul {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {s : ℝ} (hs : 0 < s) (y : H) :
    invOneAddSmul L hL hL_lb s y +
      (s : ℂ) • L ⟨invOneAddSmul L hL hL_lb s y, invOneAddSmul_mem_domain hL hL_lb hs y⟩ = y := by
  have hz := neg_inv_mem_resolventSet hL hL_lb hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  set u : L.domain := ⟨L.resolvent (-(s⁻¹ : ℂ)) y, LinearPMap.resolvent_mem_domain hz y⟩
  have hsub : (⟨invOneAddSmul L hL hL_lb s y,
      invOneAddSmul_mem_domain hL hL_lb hs y⟩ : L.domain) = (-(s⁻¹ : ℝ) : ℂ) • u := by
    ext; simp [invOneAddSmul_of_pos hL hL_lb hs, u]
  have hmul : (s : ℂ) * (-(s⁻¹ : ℝ) : ℂ) = -1 := by push_cast; field_simp [hs0]
  have hcast : (-(s⁻¹ : ℝ) : ℂ) = -(s : ℂ)⁻¹ := by push_cast; rfl
  rw [hsub, LinearPMap.map_smul, invOneAddSmul_of_pos hL hL_lb hs, _root_.smul_apply]
  change (-(s⁻¹ : ℝ) : ℂ) • (u : H) + (s : ℂ) • ((-(s⁻¹ : ℝ) : ℂ) • L u) = y
  rw [smul_smul, hmul, neg_one_smul, hcast]
  simpa [u, sub_eq_add_neg] using LinearPMap.smul_sub_apply_resolvent hz y

/-- Left-inverse identity $(\mathcal{I} + s \mathcal{L})^{-1} (x + s \mathcal{L} x) = x$ for
$s > 0$ and $x \in \mathcal{D}(\mathcal{L})$. -/
theorem invOneAddSmul_add_smul_apply {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {s : ℝ} (hs : 0 < s) (x : L.domain) :
    invOneAddSmul L hL hL_lb s ((x : H) + (s : ℂ) • L x) = (x : H) := by
  have hz := neg_inv_mem_resolventSet hL hL_lb hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h1 : -(s : ℂ) * -(s : ℂ)⁻¹ = 1 := by field_simp [hs0]
  have h2 : (-(s⁻¹ : ℝ) : ℂ) * -(s : ℂ) = 1 := by push_cast; field_simp [hs0]
  have hrew : (x : H) + (s : ℂ) • L x = -(s : ℂ) • (-(s⁻¹ : ℂ) • (x : H) - L x) := by
    rw [smul_sub, smul_smul, h1, one_smul]; module
  rw [invOneAddSmul_of_pos hL hL_lb hs, hrew, ContinuousLinearMap.map_smul, _root_.smul_apply,
    LinearPMap.resolvent_smul_sub_apply hz x, smul_smul, mul_comm, h2, one_smul]

/-- Spectral PVM representation of `invOneAddSmul`. -/
theorem invOneAddSmul_eq_integral_realSpectralPVM {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) (s : ℝ) :
    invOneAddSmul L hL hL_lb s = (L.realSpectralPVM hL).integral (invOneAddSmulSymbol s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [invOneAddSmul_of_nonpos hL hL_lb hs,
      show invOneAddSmulSymbol s = 1 by ext r; exact invOneAddSmulSymbol_of_nonpos hs r, map_one]
  · rw [invOneAddSmul_of_pos hL hL_lb hs]
    have hres :=
      (hL_lb.isNonnegative zero_le_one).spectralPVM_resolvent_neg_ofReal hL (inv_pos.mpr hs)
    rw [L.spectralPVM_eq_realSpectralPVM hL, Complex.ofReal_inv] at hres
    rw [← hres, ← _root_.map_smul]
    refine (L.realSpectralPVM hL).integral_congr_ae ?_
    filter_upwards [ae_ge_one_realSpectralPVM hL hL_lb] with r hr
    rw [BoundedBorelFunction.smul_apply, LinearPMap.nonnegResolventSymbol_apply,
      invOneAddSmulSymbol_of_nonneg hs.le, max_eq_left (zero_le_one.trans hr), max_eq_left hr]
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hd1 : -((s⁻¹ : ℝ) : ℂ) - (r : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith [inv_pos.mpr hs]
    have hd2 : (1 : ℂ) + (s : ℂ) * (r : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; nlinarith
    have hd3 : (-1 : ℂ) - (s : ℂ) * (r : ℂ) ≠ 0 := fun h0 ↦ hd2 (by linear_combination -h0)
    push_cast; field_simp [hs0, hd1, hd2, hd3]; ring

/-- `invOneAddSmul L hL hL_lb s` is self-adjoint. -/
theorem isSelfAdjoint_invOneAddSmul {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) (s : ℝ) : IsSelfAdjoint (invOneAddSmul L hL hL_lb s) := by
  rw [invOneAddSmul_eq_integral_realSpectralPVM hL hL_lb s]
  change star ((L.realSpectralPVM hL).integral (invOneAddSmulSymbol s)) = _
  rw [← map_star]; congr 1; ext r
  rw [BoundedBorelFunction.star_apply, invOneAddSmulSymbol_apply]; split_ifs <;> simp

/-- Norm bound `‖invOneAddSmul L hL hL_lb s‖ ≤ (1 + s)⁻¹` for `s ≥ 0`. -/
theorem norm_invOneAddSmul_le {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖invOneAddSmul L hL hL_lb s‖ ≤ (1 + s)⁻¹ := by
  rw [invOneAddSmul_eq_integral_realSpectralPVM hL hL_lb s]
  refine (L.realSpectralPVM hL).norm_integral_le (by positivity) fun r ↦ ?_
  rw [invOneAddSmulSymbol_of_nonneg hs, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by nlinarith [le_max_right r 1]))]
  exact inv_anti₀ (by linarith) (by nlinarith [le_max_right r 1])

/-- Integrability of `scalarResolventIntegrand α lam` on `(0, +∞)` for `α ∈ (0, 1)`, `lam > 0`. -/
theorem integrableOn_scalarResolventIntegrand {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) : IntegrableOn (scalarResolventIntegrand α lam) (Set.Ioi 0) volume := by
  by_contra hnot
  have hint := integral_scalarResolventIntegrand hα0 hα1 hlam
  rw [IntegrableOn] at hnot; rw [integral_undef hnot, mul_zero] at hint
  exact (Real.rpow_pos_of_pos hlam (-α)).ne' hint.symm

private lemma norm_invOneAddSmul_sub_le {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 ≤ s₂) :
    ‖invOneAddSmul L hL hL_lb s₁ - invOneAddSmul L hL hL_lb s₂‖ ≤ s₁⁻¹ * |s₁ - s₂| := by
  rw [invOneAddSmul_eq_integral_realSpectralPVM hL hL_lb s₁,
    invOneAddSmul_eq_integral_realSpectralPVM hL hL_lb s₂, ← map_sub]
  refine (L.realSpectralPVM hL).norm_integral_le (by positivity) fun r ↦ ?_
  rw [BoundedBorelFunction.sub_apply, invOneAddSmulSymbol_of_nonneg hs₁.le,
    invOneAddSmulSymbol_of_nonneg hs₂, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set m : ℝ := max r 1
  have hm : 1 ≤ m := le_max_right r 1
  have hd1 : 0 < 1 + s₁ * m := by positivity
  have hd2 : 0 < 1 + s₂ * m := by positivity
  rw [inv_sub_inv hd1.ne' hd2.ne', abs_div, abs_of_pos (mul_pos hd1 hd2),
    show |1 + s₂ * m - (1 + s₁ * m)| = |s₁ - s₂| * m by
      rw [show 1 + s₂ * m - (1 + s₁ * m) = -(s₁ - s₂) * m by ring, abs_mul, abs_neg,
        abs_of_pos (zero_lt_one.trans_le hm)],
    div_le_iff₀ (mul_pos hd1 hd2)]
  have hsm : s₁ * m ≤ (1 + s₁ * m) * (1 + s₂ * m) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1 + s₂ * m + s₁ * s₂ * m ^ 2)).trans_eq (by ring)
  have hprod : m ≤ s₁⁻¹ * ((1 + s₁ * m) * (1 + s₂ * m)) := by
    simpa [inv_mul_cancel_left₀ hs₁.ne'] using
      mul_le_mul_of_nonneg_left hsm (inv_nonneg.mpr hs₁.le)
  linarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg (s₁ - s₂))]

/-- `s ↦ invOneAddSmul L hL hL_lb s` is continuous on `(0, +∞)`. -/
theorem continuousOn_invOneAddSmul_Ioi {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) : ContinuousOn (invOneAddSmul L hL hL_lb) (Set.Ioi 0) := by
  intro s₁ hs₁
  have hs₁_pos : 0 < s₁ := hs₁
  rw [Metric.continuousWithinAt_iff]
  refine fun ε hε ↦ ⟨s₁ * ε, mul_pos hs₁_pos hε, fun s₂ hs₂ hdist ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖invOneAddSmul L hL hL_lb s₁ - invOneAddSmul L hL hL_lb s₂‖
      ≤ s₁⁻¹ * |s₁ - s₂| := norm_invOneAddSmul_sub_le hL hL_lb hs₁_pos (le_of_lt hs₂)
    _ = s₁⁻¹ * dist s₂ s₁ := by rw [Real.dist_eq, abs_sub_comm]
    _ < s₁⁻¹ * (s₁ * ε) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hs₁_pos)
    _ = ε := inv_mul_cancel_left₀ hs₁_pos.ne' ε

/-- Continuity on `(0, +∞)` of the operator resolvent integrand. -/
theorem continuousOn_opResolventIntegrand {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) (α : ℝ) :
    ContinuousOn
      (fun t : ℝ ↦ ((t ^ (2 * α - 1) : ℝ) : ℂ) • invOneAddSmul L hL hL_lb (t ^ 2))
      (Set.Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (ne_of_gt ht))).smul
    ((continuousOn_invOneAddSmul_Ioi hL hL_lb).comp (continuous_pow 2).continuousOn
      fun _ ht ↦ sq_pos_of_pos ht)

/-- Bochner integrability on `(0, +∞)` in `H →L[ℂ] H` of
$t \mapsto t^{2\alpha - 1} (\mathcal{I} + t^2 \mathcal{L})^{-1}$ for $\alpha \in (0, 1)$. -/
theorem integrableOn_opResolventIntegrand {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn
      (fun t : ℝ ↦ ((t ^ (2 * α - 1) : ℝ) : ℂ) • invOneAddSmul L hL hL_lb (t ^ 2))
      (Set.Ioi 0) volume := by
  have hmeas := (continuousOn_opResolventIntegrand hL hL_lb α).aestronglyMeasurable
    (μ := volume) measurableSet_Ioi
  refine (integrableOn_scalarResolventIntegrand hα0 hα1 zero_lt_one).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
    scalarResolventIntegrand_apply, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_invOneAddSmul_le hL hL_lb (sq_nonneg t))
    (Real.rpow_nonneg ht.le _)

/-- **Exact Operator Integral Representation** (``, L156): for $\alpha \in (0, 1)$
and `L.HasLowerBound 1`, $\mathcal{L}^{-\alpha} = \frac{2\sin(\alpha\pi)}{\pi}
\int_0^{+\infty} t^{2\alpha - 1} (\mathcal{I} + t^2 \mathcal{L})^{-1}\,\mathrm{d}t$. -/
theorem opNegFracPower_eq_integral_invOneAddSmul {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    opNegFracPower L hL α =
      ((2 * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) •
        ∫ t in Set.Ioi (0 : ℝ),
          ((t ^ (2 * α - 1) : ℝ) : ℂ) • invOneAddSmul L hL hL_lb (t ^ 2) := by
  refine clm_ext_inner_self fun x ↦ ?_
  set P := L.realSpectralPVM hL
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  set ν : Measure ℝ := P.diag x
  let Φ : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)
  have hΦ : ∀ B : H →L[ℂ] H, Φ B = ⟪x, B x⟫_ℂ := fun _ ↦ rfl
  have hIntOp : Integrable
      (fun t : ℝ ↦ ((t ^ (2 * α - 1) : ℝ) : ℂ) • invOneAddSmul L hL hL_lb (t ^ 2)) μ :=
    integrableOn_opResolventIntegrand hL hL_lb hα0 hα1
  rw [opNegFracPower_of_nonneg hL hα0.le, ← P.integral_diag_eq_inner_integral,
    _root_.smul_apply, inner_smul_right, ← hΦ, ← Φ.integral_comp_comm hIntOp]
  let K : ℝ → ℝ → ℂ := fun t r ↦
    if 0 < t then ((scalarResolventIntegrand α (max r 1) t : ℝ) : ℂ) else 0
  let b : ℝ → ℝ := fun t ↦ if 0 < t then scalarResolventIntegrand α 1 t else 0
  have hb_int : Integrable b μ :=
    (integrableOn_scalarResolventIntegrand hα0 hα1 zero_lt_one).congr_fun
      (fun t (ht : 0 < t) ↦ by simp [b, ht]) measurableSet_Ioi
  have hK_meas : Measurable (Function.uncurry K) := by
    change Measurable fun p : ℝ × ℝ ↦
      if 0 < p.1 then ((scalarResolventIntegrand α (max p.2 1) p.1 : ℝ) : ℂ) else 0
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
    simp_rw [scalarResolventIntegrand_apply]
    exact Complex.continuous_ofReal.measurable.comp
      ((measurable_fst.pow_const (2 * α - 1)).mul
        (measurable_const.add
          ((measurable_fst.pow_const 2).mul (measurable_snd.max measurable_const))).inv)
  have hK_int : Integrable (Function.uncurry K) (μ.prod ν) := by
    refine (hb_int.comp_fst ν).mono' hK_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, K, b]; split_ifs with ht
    · have hd1 : 0 < 1 + p.1 ^ 2 * 1 := by positivity
      have hd2 : 1 + p.1 ^ 2 * 1 ≤ 1 + p.1 ^ 2 * max p.2 1 := by
        nlinarith [le_max_right p.2 1, sq_nonneg p.1]
      rw [Complex.norm_real, scalarResolventIntegrand_apply, scalarResolventIntegrand_apply,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
          (inv_nonneg.mpr (hd1.le.trans hd2)))]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hd1 hd2) (Real.rpow_nonneg ht.le _)
    · simp
  have hstep1 : (∫ t : ℝ, Φ (((t ^ (2 * α - 1) : ℝ) : ℂ) • invOneAddSmul L hL hL_lb (t ^ 2)) ∂μ) =
      ∫ t : ℝ, ∫ r : ℝ, K t r ∂ν ∂μ := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
    dsimp only
    rw [hΦ, _root_.smul_apply, inner_smul_right,
      invOneAddSmul_eq_integral_realSpectralPVM hL hL_lb (t ^ 2),
      ← P.integral_diag_eq_inner_integral, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun r ↦ by
      dsimp only [K]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, invOneAddSmulSymbol_of_nonneg (sq_nonneg t),
        scalarResolventIntegrand_apply, Complex.ofReal_mul])
  rw [hstep1, integral_integral_swap hK_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  have hK_eq : (∫ t : ℝ, K t r ∂μ) =
      ((∫ t : ℝ in Set.Ioi (0 : ℝ), scalarResolventIntegrand α (max r 1) t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
      simp [K, ht])
  rw [hK_eq, ← Complex.ofReal_mul,
    integral_scalarResolventIntegrand hα0 hα1 (zero_lt_one.trans_le (le_max_right r 1)),
    negFracPowerSymbol_apply]

/-! ### Operator trapezoidal quadrature rule & spectral error bounds (``) -/

/-- Operator truncated trapezoidal quadrature rule
$\mathcal{Q}_{M,N,h}^\alpha(g_{\mathcal{L},\psi})$ approximating $\mathcal{L}^{-\alpha}$. -/
noncomputable def opFracQuad (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) (α : ℝ) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) : H →L[ℂ] H :=
  ((2 * Real.sin (α * Real.pi) / Real.pi * h : ℝ) : ℂ) • ∑ ℓ ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    ((ψ (ℓ * h) ^ (2 * α - 1) * deriv ψ (ℓ * h) : ℝ) : ℂ) •
      invOneAddSmul L hL hL_lb (ψ (ℓ * h) ^ 2)

theorem opFracQuad_def (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) (α : ℝ) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) :
    opFracQuad L hL hL_lb α M N h ψ =
      ((2 * Real.sin (α * Real.pi) / Real.pi * h : ℝ) : ℂ) • ∑ ℓ ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        ((ψ (ℓ * h) ^ (2 * α - 1) * deriv ψ (ℓ * h) : ℝ) : ℂ) •
          invOneAddSmul L hL hL_lb (ψ (ℓ * h) ^ 2) := by rfl

/-- Spectral PVM integral representation of `opFracQuad`. -/
theorem opFracQuad_eq_integral_realSpectralPVM {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) (α : ℝ) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) :
    opFracQuad L hL hL_lb α M N h ψ =
      (L.realSpectralPVM hL).integral (opFracQuadSymbol α M N h ψ) := by
  rw [opFracQuad_def, opFracQuadSymbol_def, _root_.map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [_root_.map_smul, invOneAddSmul_eq_integral_realSpectralPVM hL hL_lb]

/-- Operator fractional-power quadrature error (``, L347):
$E_{M,N,h}(\mathcal{L}) = \left\Vert \mathcal{L}^{-\alpha} -
\mathcal{Q}_{M,N,h}^\alpha(g_{\mathcal{L},\psi}) \right\Vert_{\mathcal{H} \to \mathcal{H}}$. -/
noncomputable def opFracError (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) (α : ℝ) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ‖opNegFracPower L hL α - opFracQuad L hL hL_lb α M N h ψ‖

theorem opFracError_def (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) (α : ℝ) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) :
    opFracError L hL hL_lb α M N h ψ =
      ‖opNegFracPower L hL α - opFracQuad L hL hL_lb α M N h ψ‖ := by rfl

@[simp] theorem opFracError_nonneg (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) (α : ℝ) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) :
    0 ≤ opFracError L hL hL_lb α M N h ψ := norm_nonneg _

/-- Spectral PVM symbol representation of
$\mathcal{L}^{-\alpha} - \mathcal{Q}_{M,N,h}^\alpha(g_{\mathcal{L},\psi})$. -/
theorem opNegFracPower_sub_opFracQuad_eq_integral {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {α : ℝ} (hα : 0 ≤ α) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) :
    opNegFracPower L hL α - opFracQuad L hL hL_lb α M N h ψ =
      (L.realSpectralPVM hL).integral (negFracPowerSymbol α hα - opFracQuadSymbol α M N h ψ) := by
  rw [opNegFracPower_of_nonneg hL hα, opFracQuad_eq_integral_realSpectralPVM hL hL_lb, ← map_sub]

/-- **Uniform Spectral Error Bound (via `scalarFracError`)**: if $E_{M,N,h}(\lambda) \le B$ for
every $\lambda \ge 1$, then $E_{M,N,h}(\mathcal{L}) \le B$. -/
theorem opFracError_le_of_scalarFracError_le {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {α : ℝ} (hα : 0 ≤ α) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ) {B : ℝ}
    (hB : ∀ lam : ℝ, 1 ≤ lam →
      scalarFracError α M N h (transformedIntegrand (scalarResolventIntegrand α lam) ψ) lam ≤ B) :
    opFracError L hL hL_lb α M N h ψ ≤ B := by
  have hB0 : 0 ≤ B := (scalarFracError_nonneg _ _ _ _ _ 1).trans (hB 1 le_rfl)
  rw [opFracError_def, opNegFracPower_sub_opFracQuad_eq_integral hL hL_lb hα]
  refine (L.realSpectralPVM hL).norm_integral_le hB0 fun r ↦ ?_
  rw [BoundedBorelFunction.sub_apply, negFracPowerSymbol_apply, opFracQuadSymbol_apply,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← scalarFracError_def]
  exact hB (max r 1) (le_max_right r 1)

/-- **Uniform Spectral Error Bound (via `quadError`)** (L460, L1105): for $\alpha \in (0, 1)$ and
a monotone diffeomorphism $\psi : \mathbb{R} \to (0, +\infty)$, if
$\mathcal{E}_{M,N,h}(g_{\lambda,\psi}) \le E$ for all $\lambda \ge 1$, then
$E_{M,N,h}(\mathcal{L}) \le \frac{2\sin(\alpha\pi)}{\pi} E$. -/
theorem opFracError_le_mul_of_quadError_le {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (M N : ℕ) (h : ℝ)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (hψ' : ∀ x : ℝ, 0 < deriv ψ x)
    (h0 : Tendsto ψ atBot (𝓝 0)) (htop : Tendsto ψ atTop atTop) {E : ℝ}
    (hE : ∀ lam : ℝ, 1 ≤ lam →
      quadError M N h (transformedIntegrand (scalarResolventIntegrand α lam) ψ) ≤ E) :
    opFracError L hL hL_lb α M N h ψ ≤ (2 * Real.sin (α * Real.pi) / Real.pi) * E := by
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  refine opFracError_le_of_scalarFracError_le hL hL_lb hα0.le M N h ψ fun lam hlam ↦ ?_
  rw [scalarFracError_transformedIntegrand hα0 hα1 (zero_lt_one.trans_le hlam) M N h hψ hψ' h0
    htop]
  exact mul_le_mul_of_nonneg_left (hE lam hlam) (by positivity)

/-- Action of $\mathcal{L}^{-\alpha}$ on an eigenvector with eigenvalue $\lambda \ge 1$. -/
theorem opNegFracPower_apply_eigenvector {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) {α : ℝ}
    (hα : 0 ≤ α) {v : L.domain} {lam : ℝ} (hlam : 1 ≤ lam) (hv : L v = (lam : ℂ) • (v : H)) :
    opNegFracPower L hL α (v : H) = ((lam ^ (-α) : ℝ) : ℂ) • (v : H) := by
  rw [opNegFracPower_of_nonneg hL hα, pvm_integral_apply_eigenvector hL _ hv,
    negFracPowerSymbol_apply, max_eq_left hlam]

/-- Action of $\mathcal{Q}_{M,N,h}^\alpha(g_{\mathcal{L},\psi})$ on an eigenvector with
eigenvalue $\lambda \ge 1$. -/
theorem opFracQuad_apply_eigenvector {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) (α : ℝ) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ)
    {v : L.domain} {lam : ℝ} (hlam : 1 ≤ lam) (hv : L v = (lam : ℂ) • (v : H)) :
    opFracQuad L hL hL_lb α M N h ψ (v : H) =
      ((scalarFracQuad α M N h
        (transformedIntegrand (scalarResolventIntegrand α lam) ψ) : ℝ) : ℂ) • (v : H) := by
  rw [opFracQuad_eq_integral_realSpectralPVM hL hL_lb, pvm_integral_apply_eigenvector hL _ hv,
    opFracQuadSymbol_apply, max_eq_left hlam]

/-- Action of $\mathcal{L}^{-\alpha} - \mathcal{Q}_{M,N,h}^\alpha$ on an eigenvector with
eigenvalue $\lambda \ge 1$. -/
theorem opNegFracPower_sub_opFracQuad_apply_eigenvector {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {α : ℝ} (hα : 0 ≤ α) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ)
    {v : L.domain} {lam : ℝ} (hlam : 1 ≤ lam) (hv : L v = (lam : ℂ) • (v : H)) :
    (opNegFracPower L hL α - opFracQuad L hL hL_lb α M N h ψ) (v : H) =
      ((lam ^ (-α) - scalarFracQuad α M N h
        (transformedIntegrand (scalarResolventIntegrand α lam) ψ) : ℝ) : ℂ) • (v : H) := by
  rw [_root_.sub_apply, opNegFracPower_apply_eigenvector hL hα hlam hv,
    opFracQuad_apply_eigenvector hL hL_lb α M N h ψ hlam hv, ← sub_smul, Complex.ofReal_sub]

/-- **Eigenvalue Lower Bound on `opFracError`**: for any unit eigenvector
$v \in \mathcal{D}(\mathcal{L})$ with $\mathcal{L} v = \lambda v$ ($\lambda \ge 1$),
$E_{M,N,h}(\lambda) \le E_{M,N,h}(\mathcal{L})$. -/
theorem scalarFracError_le_opFracError_of_eigenvector {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_lb : L.HasLowerBound 1) {α : ℝ} (hα : 0 ≤ α) (M N : ℕ) (h : ℝ) (ψ : ℝ → ℝ)
    {v : L.domain} (hv_norm : ‖(v : H)‖ = 1) {lam : ℝ} (hlam : 1 ≤ lam)
    (hv : L v = (lam : ℂ) • (v : H)) :
    scalarFracError α M N h (transformedIntegrand (scalarResolventIntegrand α lam) ψ) lam ≤
      opFracError L hL hL_lb α M N h ψ := by
  have hev := opNegFracPower_sub_opFracQuad_apply_eigenvector hL hL_lb hα M N h ψ hlam hv
  calc scalarFracError α M N h (transformedIntegrand (scalarResolventIntegrand α lam) ψ) lam
      = ‖((lam ^ (-α) - scalarFracQuad α M N h
          (transformedIntegrand (scalarResolventIntegrand α lam) ψ) : ℝ) : ℂ) • (v : H)‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one, scalarFracError_def]
    _ = ‖(opNegFracPower L hL α - opFracQuad L hL hL_lb α M N h ψ) (v : H)‖ := by rw [← hev]
    _ ≤ ‖opNegFracPower L hL α - opFracQuad L hL hL_lb α M N h ψ‖ * ‖(v : H)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = opFracError L hL hL_lb α M N h ψ := by rw [hv_norm, mul_one, opFracError_def]

end AbstractOperator

/-! ### Concrete operator witnesses: `` (L476) and unbounded $\ell^2(\mathbb{N})$ -/

/-- Diagonal eigenvalues $(j + 1)^8$ ($j \in \{0, \dots, 99\}$) of `benchmarkOp`. -/
def benchmarkEigenval (j : Fin 100) : ℝ := (j.1 + 1 : ℝ) ^ (8 : ℕ)

theorem benchmarkEigenval_def (j : Fin 100) :
    benchmarkEigenval j = (j.1 + 1 : ℝ) ^ (8 : ℕ) := by rfl

theorem one_le_benchmarkEigenval (j : Fin 100) : 1 ≤ benchmarkEigenval j := by
  rw [benchmarkEigenval_def]; exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j.1])

theorem benchmarkEigenval_le (j : Fin 100) : benchmarkEigenval j ≤ (10 : ℝ) ^ (16 : ℕ) := by
  rw [benchmarkEigenval_def]
  have hj : (j.1 : ℝ) + 1 ≤ 100 := by exact_mod_cast j.2
  exact (pow_le_pow_left₀ (by positivity) hj 8).trans_eq (by norm_num)

private noncomputable def benchmarkCLM :
    EuclideanSpace ℂ (Fin 100) →L[ℂ] EuclideanSpace ℂ (Fin 100) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun j : Fin 100 ↦ (benchmarkEigenval j : ℂ) * v.ofLp j
      map_add' := fun _ _ ↦ by ext j; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext j; simp; ring }

private lemma isSelfAdjoint_benchmarkCLM : IsSelfAdjoint benchmarkCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, benchmarkCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_mul, Complex.conj_ofReal]; ring

/-- Artificial benchmark operator $\mathcal{L} = [\mathrm{diag}(1, 2, \dots, 100)]^8$ on
`EuclideanSpace ℂ (Fin 100)` (``, L476). -/
noncomputable def benchmarkOp :
    EuclideanSpace ℂ (Fin 100) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 100) :=
  benchmarkCLM.toLinearMap.toPMap ⊤

@[simp] theorem benchmarkOp_domain : benchmarkOp.domain = ⊤ := by rfl

theorem mem_benchmarkOp_domain (v : EuclideanSpace ℂ (Fin 100)) : v ∈ benchmarkOp.domain := by
  rw [benchmarkOp_domain]; trivial

@[simp] theorem benchmarkOp_apply (v : benchmarkOp.domain) (j : Fin 100) :
    (benchmarkOp v).ofLp j =
      (benchmarkEigenval j : ℂ) * (v : EuclideanSpace ℂ (Fin 100)).ofLp j := by rfl

/-- `benchmarkOp` is self-adjoint on `EuclideanSpace ℂ (Fin 100)`. -/
theorem isSelfAdjoint_benchmarkOp : IsSelfAdjoint benchmarkOp :=
  LinearPMap.isSelfAdjoint_toPMap_top isSelfAdjoint_benchmarkCLM

/-- `benchmarkOp` satisfies `benchmarkOp.HasLowerBound 1`. -/
theorem hasLowerBound_benchmarkOp : benchmarkOp.HasLowerBound 1 := by
  intro v
  rw [one_mul, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hmul : (benchmarkOp v).ofLp j *
      (starRingEnd ℂ) ((v : EuclideanSpace ℂ (Fin 100)).ofLp j) =
      ((benchmarkEigenval j * ‖(v : EuclideanSpace ℂ (Fin 100)).ofLp j‖ ^ 2 : ℝ) : ℂ) := by
    rw [benchmarkOp_apply, mul_assoc, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_mul]
  rw [RCLike.inner_apply, hmul, Complex.ofReal_re]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_benchmarkEigenval j)

/-- Spectral inclusion $\sigma(\mathcal{L}) \cap \mathbb{R} \subseteq [1, 10^{16}]$ for
`benchmarkOp` (``, L476). -/
theorem benchmarkOp_realSpectrum_subset :
    benchmarkOp.realSpectrum ⊆ Set.Icc 1 ((10 : ℝ) ^ (16 : ℕ)) := by
  intro r hr
  refine ⟨(hasLowerBound_one_iff_realSpectrum_subset isSelfAdjoint_benchmarkOp).mp
    hasLowerBound_benchmarkOp hr, ?_⟩
  by_contra hgt; push Not at hgt
  set c : ℝ := r - (10 : ℝ) ^ (16 : ℕ)
  have hc : 0 < c := sub_pos.mpr hgt
  have hres : (r : ℂ) ∈ benchmarkOp.resolventSet := by
    refine isSelfAdjoint_benchmarkOp.mem_resolventSet_of_norm_le hc fun x ↦ ?_
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_le : c ≤ r - benchmarkEigenval j := by linarith [benchmarkEigenval_le j]
    have hcoord : ((r : ℂ) • (x : EuclideanSpace ℂ (Fin 100)) - benchmarkOp x).ofLp j =
        ((r - benchmarkEigenval j : ℝ) : ℂ) * (x : EuclideanSpace ℂ (Fin 100)).ofLp j := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, benchmarkOp_apply, smul_eq_mul,
        Complex.ofReal_sub]; ring
    rw [hcoord, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc.le.trans hj_le), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hj_le 2) (sq_nonneg _)
  exact (benchmarkOp.mem_spectrum_iff (r : ℂ)).mp (LinearPMap.mem_realSpectrum_iff.mp hr) hres

/-- Standard basis eigenvector action of `benchmarkOp` at index `j : Fin 100`. -/
theorem benchmarkOp_single (j : Fin 100) :
    benchmarkOp ⟨EuclideanSpace.single j (1 : ℂ), mem_benchmarkOp_domain _⟩ =
      (benchmarkEigenval j : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
  ext k; rw [benchmarkOp_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hkj : k = j <;> simp [hkj]

/-- Action of `benchmarkOp` at $j = 0$ ($\lambda = 1$). -/
theorem benchmarkOp_single_zero :
    benchmarkOp ⟨EuclideanSpace.single (0 : Fin 100) (1 : ℂ), mem_benchmarkOp_domain _⟩ =
      (1 : ℂ) • EuclideanSpace.single (0 : Fin 100) (1 : ℂ) := by
  rw [benchmarkOp_single]; congr 1; simp [benchmarkEigenval_def]

/-- Action of `benchmarkOp` at $j = 99$ ($\lambda = 100^8 = 10^{16}$). -/
theorem benchmarkOp_single_last :
    benchmarkOp ⟨EuclideanSpace.single (99 : Fin 100) (1 : ℂ), mem_benchmarkOp_domain _⟩ =
      (((10 : ℝ) ^ (16 : ℕ) : ℝ) : ℂ) • EuclideanSpace.single (99 : Fin 100) (1 : ℂ) := by
  rw [benchmarkOp_single]; congr 1; simp only [benchmarkEigenval_def]; norm_num

/-- Genuinely unbounded self-adjoint operator on $\ell^2(\mathbb{N}, \mathbb{C})$ with diagonal
entries $n + 1$ ($n \in \mathbb{N}$). -/
noncomputable def unboundedSeqOp : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ))

theorem unboundedSeqOp_def :
    unboundedSeqOp = MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ)) := by rfl

@[simp] theorem unboundedSeqOp_apply (f : unboundedSeqOp.domain) (n : ℕ) :
    unboundedSeqOp f n = ((n + 1 : ℝ) : ℂ) * (f : lp (fun _ : ℕ ↦ ℂ) 2) n := by rfl

/-- `unboundedSeqOp` is self-adjoint on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isSelfAdjoint_unboundedSeqOp : IsSelfAdjoint unboundedSeqOp :=
  MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal (fun n : ℕ ↦ (n + 1 : ℝ))

/-- Canonical orthonormal Hilbert basis `n ↦ lp.single 2 n 1` of `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def lpStdHilbertBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

@[simp, grind =] theorem lpStdHilbertBasis_apply (n : ℕ) :
    lpStdHilbertBasis n = lp.single 2 n (1 : ℂ) := by
  exact (HilbertBasis.repr_symm_single lpStdHilbertBasis n).symm

/-- Every standard basis vector `lpStdHilbertBasis n` belongs to `unboundedSeqOp.domain` with
eigenvalue `n + 1`. -/
theorem unboundedSeqOp_eigenbasis (n : ℕ) :
    ∃ hn : lpStdHilbertBasis n ∈ unboundedSeqOp.domain,
      unboundedSeqOp ⟨lpStdHilbertBasis n, hn⟩ = ((n + 1 : ℝ) : ℂ) • lpStdHilbertBasis n := by
  have hm : lpStdHilbertBasis n ∈ unboundedSeqOp.domain := by
    rw [lpStdHilbertBasis_apply, unboundedSeqOp_def]
    exact MeasureTheory.lpDiagonalOp_single_mem _ n 1
  refine ⟨hm, ?_⟩
  ext k; rw [unboundedSeqOp_apply]; dsimp only
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpStdHilbertBasis_apply]
  by_cases hkn : k = n <;> simp [lp.single_apply, hkn]

/-- `unboundedSeqOp` satisfies `unboundedSeqOp.HasLowerBound 1`. -/
theorem hasLowerBound_unboundedSeqOp : unboundedSeqOp.HasLowerBound 1 :=
  hasLowerBound_one_of_hilbertBasis isSelfAdjoint_unboundedSeqOp lpStdHilbertBasis
    unboundedSeqOp_eigenbasis fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]

/-- `unboundedSeqOp` is genuinely unbounded (`unboundedSeqOp.domain ≠ ⊤`), witnessed by the
telescoping $\ell^2$ sequence $a_n = ((n + 1)(n + 2))^{-1/2}$. -/
theorem unboundedSeqOp_domain_ne_top : unboundedSeqOp.domain ≠ ⊤ := by
  intro htop
  have htele : HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) * (n + 2 : ℝ))⁻¹) 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) 1).mpr ?_
    have hpt (n : ℕ) : ((n + 1 : ℝ) * (n + 2 : ℝ))⁻¹ = (n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ := by
      have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
      have h2 : (n + 2 : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    simp_rw [hpt]
    have hsum (N : ℕ) : (∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹)) =
        1 - (N + 1 : ℝ)⁻¹ := by
      simpa [add_assoc] using Finset.sum_range_sub' (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) N
    simp_rw [hsum]
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hmem_lp : Memℓp (fun n : ℕ ↦ ((Real.sqrt ((n + 1 : ℝ) * (n + 2 : ℝ)))⁻¹ : ℂ)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine htele.summable.congr fun n ↦ ?_
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity)]
  let f : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨fun n : ℕ ↦ ((Real.sqrt ((n + 1 : ℝ) * (n + 2 : ℝ)))⁻¹ : ℂ), hmem_lp⟩
  have hf_dom : f ∈ unboundedSeqOp.domain := by rw [htop]; trivial
  rw [unboundedSeqOp_def, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at hf_dom
  have hge (n : ℕ) : (1 / 2 : ℝ) ≤ ‖((n + 1 : ℝ) : ℂ)‖ ^ 2 * ‖(f : ℕ → ℂ) n‖ ^ 2 := by
    simp only [f, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (n + 1 : ℝ) * (n + 2 : ℝ))]
    have hd : (0 : ℝ) < (n + 1 : ℝ) * (n + 2 : ℝ) := by positivity
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
      show (n + 1 : ℝ) ^ 2 * ((n + 1 : ℝ) * (n + 2 : ℝ))⁻¹ * 2 =
        (2 * (n + 1 : ℝ) ^ 2) / ((n + 1 : ℝ) * (n + 2 : ℝ)) by ring,
      le_div_iff₀ hd]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hle0 : (1 / 2 : ℝ) ≤ 0 :=
    ge_of_tendsto hf_dom.tendsto_atTop_zero (Eventually.of_forall hge)
  norm_num at hle0

/-- Eigenbasis `HasSum` expansion `` specialized to `unboundedSeqOp`. -/
theorem unboundedSeqOp_negFracPower_hasSum {α : ℝ} (hα : 0 ≤ α)
    (g : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n : ℕ ↦ (((n + 1 : ℝ) ^ (-α) : ℝ) : ℂ) •
      ⟪lp.single 2 n (1 : ℂ), g⟫_ℂ • lp.single 2 n (1 : ℂ))
      (opNegFracPower unboundedSeqOp isSelfAdjoint_unboundedSeqOp α g) := by
  simpa only [lpStdHilbertBasis_apply] using
    hasSum_opNegFracPower_of_hilbertBasis isSelfAdjoint_unboundedSeqOp lpStdHilbertBasis
      unboundedSeqOp_eigenbasis (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hα g

/-- Eigenbasis `tsum` expansion `` specialized to `unboundedSeqOp`. -/
theorem unboundedSeqOp_negFracPower_eq_tsum {α : ℝ} (hα : 0 ≤ α)
    (g : lp (fun _ : ℕ ↦ ℂ) 2) :
    opNegFracPower unboundedSeqOp isSelfAdjoint_unboundedSeqOp α g =
      ∑' n : ℕ, (((n + 1 : ℝ) ^ (-α) : ℝ) : ℂ) •
        ⟪lp.single 2 n (1 : ℂ), g⟫_ℂ • lp.single 2 n (1 : ℂ) :=
  (unboundedSeqOp_negFracPower_hasSum hα g).tsum_eq.symm

/-- Exact operator integral representation `` specialized to `unboundedSeqOp`. -/
theorem unboundedSeqOp_negFracPower_eq_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    opNegFracPower unboundedSeqOp isSelfAdjoint_unboundedSeqOp α =
      ((2 * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) • ∫ t in Set.Ioi (0 : ℝ),
        ((t ^ (2 * α - 1) : ℝ) : ℂ) •
          invOneAddSmul unboundedSeqOp isSelfAdjoint_unboundedSeqOp hasLowerBound_unboundedSeqOp
            (t ^ 2) :=
  opNegFracPower_eq_integral_invOneAddSmul isSelfAdjoint_unboundedSeqOp
    hasLowerBound_unboundedSeqOp hα0 hα1

end Papers.arxiv_2107_05860
