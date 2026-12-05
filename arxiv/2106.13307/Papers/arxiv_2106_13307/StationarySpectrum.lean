module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.Analysis.WholeSpaceSchrodinger.EssentialSpectrum
public import Papers.arxiv_2106_13307.DysonResolvent
import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Stationary Schrödinger Operator and Real/Complex Spectral Correspondence

This module formalizes the compactly supported potential packaging `potentialC0`, the real
`H²(ℝᵈ)` and complex self-adjoint `L²(ℝᵈ, ℂ)` realizations `stationaryOp`,
`minusTwoStationaryPMap`, and `complexStationaryPMap` of `L = (1/2) Δ + v` and `-2L`, the
essential spectrum `[0, ∞)` and lower bound `-2M`, real-complex eigenvalue lifting, and
finiteness of eigenvalues above `ε > 0` from Sections 1–2 (`main.tex` lines 143–145) of
Koralov and Vainberg, *Global Limit Theorem for Parabolic Equations with a Potential*
(`arXiv:2106.13307v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped Distributions ENNReal LinearPMap NNReal SchwartzMap ZeroAtInfty

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Compactly supported continuous potentials -/

section CompactSupportPotential

variable {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}

/-- A potential whose topological support is contained in `Metric.ball 0 R` has compact support. -/
theorem hasCompactSupport_of_tsupport_subset_ball
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    HasCompactSupport v :=
  (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset
    (isClosed_tsupport v) (hv_supp.trans Metric.ball_subset_closedBall)

/-- Packaging a continuous potential `v` with `tsupport v ⊆ Metric.ball 0 R` into `C₀(ℝᵈ, ℝ)`. -/
def potentialC0 (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  ⟨⟨v, hv_cont⟩, Filter.tendsto_iff_forall_eventually_mem.mpr fun U hU ↦ by
    have hk : IsCompact (tsupport v) := hasCompactSupport_of_tsupport_subset_ball hv_supp
    filter_upwards [Filter.mem_cocompact.mpr ⟨tsupport v, hk, Set.Subset.rfl⟩] with x hx
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact mem_of_mem_nhds hU⟩

@[simp]
theorem potentialC0_apply (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (x : EuclideanSpace ℝ (Fin d)) :
    potentialC0 hv_cont hv_supp x = v x := by
  change (potentialC0 hv_cont hv_supp).toContinuousMap x = v x
  rfl

/-- Strict support radius `0 ≤ R₀ < R` and uniform bound `|v z| ≤ M` for a continuous potential
with `tsupport v ⊆ Metric.ball 0 R` (`0 < R`). -/
theorem exists_strict_support_radius_and_bound (hv_cont : Continuous v) (hR : 0 < R)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∃ R₀ M : ℝ, 0 ≤ R₀ ∧ R₀ < R ∧ 0 ≤ M ∧
      (∀ z : EuclideanSpace ℝ (Fin d), R₀ < ‖z‖ → v z = 0) ∧
      (∀ z : EuclideanSpace ℝ (Fin d), |v z| ≤ M) := by
  let V₀ := potentialC0 hv_cont hv_supp
  have hM_bd : ∀ z : Space d, |v z| ≤ ‖V₀‖ := fun z ↦ by
    rw [← potentialC0_apply hv_cont hv_supp z, ← Real.norm_eq_abs,
      ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact V₀.toBCF.norm_coe_le_norm z
  by_cases hne : (tsupport v).Nonempty
  · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
      (hasCompactSupport_of_tsupport_subset_ball hv_supp).exists_isMaxOn hne
        continuous_norm.continuousOn
    refine ⟨‖z₀‖, ‖V₀‖, norm_nonneg z₀, mem_ball_zero_iff.mp (hv_supp hz₀_mem), norm_nonneg V₀,
      fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ hz.not_ge (hz₀_max hmem), hM_bd⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨R / 2, ‖V₀‖, (half_pos hR).le, half_lt_self hR, norm_nonneg V₀,
      fun z _ ↦ image_eq_zero_of_notMem_tsupport (by simp [hne]), hM_bd⟩

end CompactSupportPotential

/-! ### 2. Stationary operator `L = (1/2) Δ + v` and its real and complexified spectra -/

section StationarySpectrum

variable {d : ℕ}

private abbrev castTopL2 (d : ℕ) :
    Lp ℝ 2 ((volume : Measure (Space d)).restrict ((⊤ : Opens (Space d)) : Set (Space d))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Space d)) :=
  TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))

private abbrev ofRealLpL (d : ℕ) :
    Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℂ 2 (volume : Measure (Space d)) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (Space d))

private abbrev reLpL (d : ℕ) :
    Lp ℂ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  Complex.reCLM.compLpL 2 (volume : Measure (Space d))

private abbrev imLpL (d : ℕ) :
    Lp ℂ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  Complex.imCLM.compLpL 2 (volume : Measure (Space d))

/-- Embedding a real `L²(ℝᵈ)` function into `L²(ℝᵈ, ℂ)` preserves its `L²` norm. -/
theorem norm_ofReal_compLp (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
  have hsq : ‖Complex.ofRealCLM.compLp f‖ ^ 2 = ‖f‖ ^ 2 := by
    have hC : ‖Complex.ofRealCLM.compLp f‖ ^ 2 = ∫ x, ‖(Complex.ofRealCLM.compLp f) x‖ ^ 2 := by
      have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (Complex.ofRealCLM.compLp f)
      rw [L2.inner_def] at h1
      have hint : Integrable (fun x ↦
          inner ℂ ((Complex.ofRealCLM.compLp f) x) ((Complex.ofRealCLM.compLp f) x)) volume :=
        L2.integrable_inner (Complex.ofRealCLM.compLp f) (Complex.ofRealCLM.compLp f)
      change Complex.reCLM (∫ a, inner ℂ ((Complex.ofRealCLM.compLp f) a)
        ((Complex.ofRealCLM.compLp f) a)) = _ at h1
      rw [← Complex.reCLM.integral_comp_comm hint] at h1
      rw [← h1]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact inner_self_eq_norm_sq (𝕜 := ℂ) ((Complex.ofRealCLM.compLp f) x)
    have hR : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [sq]
    rw [hC, hR]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Embedding real `L²(ℝᵈ)` functions into `L²(ℝᵈ, ℂ)` intertwines the real and complex inner
products. -/
theorem inner_ofReal_compLp (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪Complex.ofRealCLM.compLp f, Complex.ofRealCLM.compLp g⟫_ℂ = ((⟪f, g⟫_ℝ : ℝ) : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner f g)]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g]
    with x hf hg
  rw [hf, hg, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
    RCLike.inner_apply, RCLike.inner_apply, Complex.conj_ofReal, starRingEnd_apply,
    star_trivial, Complex.ofReal_mul]

private theorem reLpL_ofRealLpL (f : Lp ℝ 2 (volume : Measure (Space d))) :
    reLpL d (ofRealLpL d f) = f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp (ofRealLpL d f),
    Complex.ofRealCLM.coeFn_compLp f] with x h1 h2
  have h1' : (reLpL d (ofRealLpL d f) : Space d → ℝ) x = Complex.reCLM ((ofRealLpL d f) x) := h1
  have h2' : (ofRealLpL d f : Space d → ℂ) x = Complex.ofRealCLM (f x) := h2
  rw [h1', h2', Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re]

private theorem imLpL_ofRealLpL (f : Lp ℝ 2 (volume : Measure (Space d))) :
    imLpL d (ofRealLpL d f) = 0 := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLp (ofRealLpL d f),
    Complex.ofRealCLM.coeFn_compLp f, Lp.coeFn_zero ℝ 2 (volume : Measure (Space d))]
    with x h1 h2 hz
  have h1' : (imLpL d (ofRealLpL d f) : Space d → ℝ) x = Complex.imCLM ((ofRealLpL d f) x) := h1
  have h2' : (ofRealLpL d f : Space d → ℂ) x = Complex.ofRealCLM (f x) := h2
  rw [h1', h2', hz, Pi.zero_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply, Complex.ofReal_im]

private theorem ofRealLpL_re_add_I_smul_im (w : Lp ℂ 2 (volume : Measure (Space d))) :
    ofRealLpL d (reLpL d w) + Complex.I • ofRealLpL d (imLpL d w) = w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (ofRealLpL d (reLpL d w)) (Complex.I • ofRealLpL d (imLpL d w)),
    Lp.coeFn_smul Complex.I (ofRealLpL d (imLpL d w)),
    Complex.ofRealCLM.coeFn_compLp (reLpL d w), Complex.ofRealCLM.coeFn_compLp (imLpL d w),
    Complex.reCLM.coeFn_compLp w, Complex.imCLM.coeFn_compLp w]
    with x hadd hsm hc1 hc2 hre him
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul,
    show (ofRealLpL d (reLpL d w) : Space d → ℂ) x = _ from hc1,
    show (ofRealLpL d (imLpL d w) : Space d → ℂ) x = _ from hc2,
    Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
    show (reLpL d w : Space d → ℝ) x = _ from hre,
    show (imLpL d w : Space d → ℝ) x = _ from him,
    Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I, Complex.re_add_im]

private theorem reLpL_I_smul (w : Lp ℂ 2 (volume : Measure (Space d))) :
    reLpL d (Complex.I • w) = -imLpL d w := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.I • w), Lp.coeFn_smul Complex.I w,
    Lp.coeFn_neg (imLpL d w), Complex.imCLM.coeFn_compLp w] with x h1 h2 hneg h3
  change (Complex.reCLM.compLp (Complex.I • w)) x = (-imLpL d w) x
  rw [h1, h2, hneg, Pi.neg_apply, show (imLpL d w : Space d → ℝ) x = _ from h3,
    Pi.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_mul_re]

private theorem imLpL_I_smul (w : Lp ℂ 2 (volume : Measure (Space d))) :
    imLpL d (Complex.I • w) = reLpL d w := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLp (Complex.I • w), Lp.coeFn_smul Complex.I w,
    Complex.reCLM.coeFn_compLp w] with x h1 h2 h3
  change (Complex.imCLM.compLp (Complex.I • w)) x = (reLpL d w) x
  rw [h1, h2, show (reLpL d w : Space d → ℝ) x = _ from h3,
    Pi.smul_apply, smul_eq_mul, Complex.imCLM_apply, Complex.reCLM_apply, Complex.I_mul_im]

private theorem norm_reLpL_le (w : Lp ℂ 2 (volume : Measure (Space d))) :
    ‖reLpL d w‖ ≤ ‖w‖ := by
  have h1 : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  exact (Complex.reCLM.norm_compLp_le w).trans (mul_le_of_le_one_left (norm_nonneg w) h1)

private theorem norm_imLpL_le (w : Lp ℂ 2 (volume : Measure (Space d))) :
    ‖imLpL d w‖ ≤ ‖w‖ := by
  have h1 : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  exact (Complex.imCLM.norm_compLp_le w).trans (mul_le_of_le_one_left (norm_nonneg w) h1)

/-- Real `H²(ℝᵈ)` realization of the stationary elliptic operator `L = (1/2) Δ + v`. -/
def stationaryOp {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d)))) :=
  -(1 / 2 : ℝ) • TauCeti.LaplacianH2Space.realSchrodingerOp 0
    (-(2 : ℝ) • potentialC0 hv_cont hv_supp)

/-- Defining relation between `stationaryOp` and `realSchrodingerOp`. -/
theorem stationaryOp_def {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    stationaryOp hv_cont hv_supp =
      -(1 / 2 : ℝ) • TauCeti.LaplacianH2Space.realSchrodingerOp 0
        (-(2 : ℝ) • potentialC0 hv_cont hv_supp) := by
  unfold stationaryOp; rfl

/-- Explicit action `stationaryOp u = (1/2) Δ u + v u` on `TauCeti.LaplacianH2Space ℝᵈ`. -/
theorem stationaryOp_apply {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d))) :
    stationaryOp hv_cont hv_supp u =
      (1 / 2 : ℝ) • TauCeti.LaplacianH2Space.laplacianCLM u +
        TauCeti.LaplacianH2Space.mulC0CLM (potentialC0 hv_cont hv_supp) u := by
  have hneg2 : (-(2 : ℝ) • potentialC0 hv_cont hv_supp : C₀(Space d, ℝ)) =
      (-2 : ℝ) • potentialC0 hv_cont hv_supp := by ext z; simp
  rw [stationaryOp_def, _root_.smul_apply,
    TauCeti.LaplacianH2Space.realSchrodingerOp_apply,
    TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply, zero_smul, add_zero, hneg2,
    TauCeti.LaplacianH2Space.mulC0CLM_smul, _root_.smul_apply]
  module

/-- Equivalence between `L u = λ u` for `stationaryOp` and `(-Δ - 2v) u = -2λ u` for
`realSchrodingerOp`. -/
theorem stationaryOp_eq_smul_iff {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u ↔
      TauCeti.LaplacianH2Space.realSchrodingerOp 0
        (-(2 : ℝ) • potentialC0 hv_cont hv_supp) u =
        -(2 * lam) • TauCeti.LaplacianH2Space.toL2CLM u := by
  rw [stationaryOp_def, _root_.smul_apply]
  constructor
  · intro h
    have h2 := congrArg ((-2 : ℝ) • ·) h
    simpa [smul_smul, neg_smul] using h2
  · intro h
    have h2 := congrArg (-(1 / 2 : ℝ) • ·) h
    rw [h]
    module

/-- Standing spectral assumption (`main.tex` line 143): `L = (1/2) Δ + v` has at least one strictly
positive eigenvalue in `H²(ℝᵈ)`. -/
def HasPositiveEigenvalue {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∃ u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)),
    u ≠ 0 ∧ stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u

/-- Unfolding characterization of `HasPositiveEigenvalue`. -/
theorem hasPositiveEigenvalue_iff {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    HasPositiveEigenvalue hv_cont hv_supp ↔
      ∃ lam : ℝ, 0 < lam ∧ ∃ u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)),
        u ≠ 0 ∧ stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u :=
  Iff.rfl

/-- Complexified unbounded self-adjoint operator `-2L = -Δ - 2v` on `Lp ℂ 2 (volume : Measure ℝᵈ)`.
-/
def minusTwoStationaryPMap {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.schrodingerPMap 0 (-(2 : ℝ) • potentialC0 hv_cont hv_supp)

theorem minusTwoStationaryPMap_def {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    minusTwoStationaryPMap hv_cont hv_supp =
      TauCeti.schrodingerPMap 0 (-(2 : ℝ) • potentialC0 hv_cont hv_supp) := by
  unfold minusTwoStationaryPMap; rfl

/-- Self-adjointness of `minusTwoStationaryPMap` (`-Δ - 2v`) on `Lp ℂ 2 (volume : Measure ℝᵈ)`. -/
theorem isSelfAdjoint_minusTwoStationaryPMap {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    IsSelfAdjoint (minusTwoStationaryPMap hv_cont hv_supp) :=
  TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • potentialC0 hv_cont hv_supp)

/-- Complexified unbounded self-adjoint realization of `L = (1/2) Δ + v = (-1/2) (-Δ - 2v)` on
`Lp ℂ 2 (volume : Measure ℝᵈ)`. -/
def complexStationaryPMap {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ((-1 / 2 : ℝ) : ℂ) • minusTwoStationaryPMap hv_cont hv_supp

theorem complexStationaryPMap_def {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    complexStationaryPMap hv_cont hv_supp =
      ((-1 / 2 : ℝ) : ℂ) • minusTwoStationaryPMap hv_cont hv_supp := by
  unfold complexStationaryPMap; rfl

/-- Self-adjointness of `complexStationaryPMap` on `Lp ℂ 2 (volume : Measure ℝᵈ)`. -/
theorem isSelfAdjoint_complexStationaryPMap {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    IsSelfAdjoint (complexStationaryPMap hv_cont hv_supp) :=
  LinearPMap.isSelfAdjoint_real_smul (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)
    (by norm_num)

private theorem nontrivial_space [NeZero d] : Nontrivial (Space d) := by
  refine ⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ (1 : ℝ), fun h ↦ ?_⟩
  have h0 := congrArg (fun x : Space d ↦ x ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) h
  simp at h0

/-- For `d ≥ 1`, the real essential spectrum of `minusTwoStationaryPMap` (`-2L = -Δ - 2v`) is
`[0, ∞)` (corresponding to essential spectrum `(-∞, 0]` of `L`, `main.tex` line 143). -/
theorem realNonDiscreteSpectrum_minusTwoStationaryPMap [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    (minusTwoStationaryPMap hv_cont hv_supp).realNonDiscreteSpectrum = Set.Ici 0 := by
  have : Nontrivial (Space d) := nontrivial_space
  exact TauCeti.realNonDiscreteSpectrum_schrodingerPMap 0 _

private theorem schrodingerPMap_shift_domain_and_apply (δ : ℝ) (W : C₀(Space d, ℝ))
    (z : Lp ℂ 2 (volume : Measure (Space d))) :
    (z ∈ (TauCeti.schrodingerPMap δ W).domain ↔ z ∈ (TauCeti.schrodingerPMap 0 W).domain) ∧
      ∀ (hz0 : z ∈ (TauCeti.schrodingerPMap 0 W).domain),
        TauCeti.schrodingerPMap δ W ⟨z, by
          rwa [TauCeti.mem_schrodingerPMap_domain_iff,
            ← TauCeti.mem_schrodingerPMap_domain_iff 0 W]⟩ =
          TauCeti.schrodingerPMap 0 W ⟨z, hz0⟩ + ((δ : ℝ) : ℂ) • z := by
  refine ⟨by rw [TauCeti.mem_schrodingerPMap_domain_iff, TauCeti.mem_schrodingerPMap_domain_iff],
    fun hz0 ↦ ?_⟩
  have hzδ : z ∈ (TauCeti.schrodingerPMap δ W).domain := by
    rwa [TauCeti.mem_schrodingerPMap_domain_iff, ← TauCeti.mem_schrodingerPMap_domain_iff 0 W]
  have hdistr : ((TauCeti.schrodingerPMap δ W ⟨z, hzδ⟩ : Lp ℂ 2 volume) : 𝓢'(Space d, ℂ)) =
      ((TauCeti.schrodingerPMap 0 W ⟨z, hz0⟩ + ((δ : ℝ) : ℂ) • z : Lp ℂ 2 volume) :
        𝓢'(Space d, ℂ)) := by
    have hsm : (((((δ : ℝ) : ℂ) • z : Lp ℂ 2 volume) : 𝓢'(Space d, ℂ))) =
        ((δ : ℝ) : ℂ) • (z : 𝓢'(Space d, ℂ)) := by
      rw [← Lp.toTemperedDistributionCLM_apply, map_smul]; rfl
    have hadd : Lp.toTemperedDistribution (TauCeti.schrodingerPMap 0 W ⟨z, hz0⟩ +
          ((δ : ℝ) : ℂ) • z) =
        Lp.toTemperedDistribution (TauCeti.schrodingerPMap 0 W ⟨z, hz0⟩) +
          Lp.toTemperedDistribution (((δ : ℝ) : ℂ) • z) := by
      rw [← Lp.toTemperedDistributionCLM_apply, map_add]; rfl
    rw [TauCeti.schrodingerPMap_toTemperedDistribution_apply hzδ, hadd,
      TauCeti.schrodingerPMap_toTemperedDistribution_apply hz0, hsm,
      RCLike.real_smul_eq_coe_smul (K := ℂ), zero_smul, add_zero, add_assoc, add_assoc]
    congr 1
    exact add_comm _ _
  rw [← Lp.toTemperedDistributionCLM_apply, ← Lp.toTemperedDistributionCLM_apply] at hdistr
  exact LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot hdistr

private theorem isNonnegative_freeSchrodingerPMap_zero :
    (TauCeti.freeSchrodingerPMap (E := Space d) 0).IsNonnegative := by
  rw [TauCeti.freeSchrodingerPMap_def, LinearPMap.isNonnegative_unitaryConj_iff,
    LinearPMap.isNonnegative_iff]
  intro g
  let sym : Space d → ℝ := fun ξ ↦ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + 0
  have hsym_meas : Measurable sym := by dsimp [sym]; fun_prop
  rw [MeasureTheory.inner_mulRealLp_eq_integral_diag (volume : Measure (Space d)) sym hsym_meas g]
  let μg := (MeasureTheory.mulRealLpPVM (volume : Measure (Space d)) sym hsym_meas).diag
    (g : Lp ℂ 2 volume)
  have hint : Integrable (fun t : ℝ ↦ (t : ℂ)) μg := by
    have hsq : Integrable (fun t : ℝ ↦ t ^ 2) μg := by
      have hm := (MeasureTheory.mem_mulRealLp_domain_iff (volume : Measure (Space d)) sym g).mp g.2
      have h1 := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable.norm).mp hm.norm
      dsimp [μg]
      rw [MeasureTheory.mulRealLpPVM_diag]
      refine (integrable_map_measure (by fun_prop) hsym_meas.aemeasurable).mpr ?_
      rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine h1.congr (ae_of_all _ fun ξ ↦ ?_)
      simp [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h1_int : Integrable (fun t : ℝ ↦ 1 + t ^ 2) μg := (integrable_const 1).add hsq
    exact (h1_int.mono' Complex.continuous_ofReal.aestronglyMeasurable (ae_of_all _ fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [sq_nonneg (|t| - 1), sq_abs t]))
  have hre : RCLike.re (∫ t : ℝ, (t : ℂ) ∂μg) = ∫ t : ℝ, t ∂μg := by
    change Complex.reCLM (∫ t : ℝ, (t : ℂ) ∂μg) = _
    rw [← Complex.reCLM.integral_comp_comm hint]; rfl
  rw [hre]
  have hnull : μg (Set.Iio 0) = 0 := by
    dsimp [μg]; rw [MeasureTheory.mulRealLpPVM_diag, Measure.map_apply hsym_meas measurableSet_Iio,
      withDensity_apply _ (hsym_meas measurableSet_Iio)]
    have hempty : sym ⁻¹' Set.Iio 0 = ∅ := by
      ext ξ; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      dsimp [sym]; positivity
    simp [hempty]
  refine integral_nonneg_of_ae ?_
  rw [Filter.EventuallyLE, ae_iff]
  simpa [Set.Iio_def] using hnull

/-- Lower semiboundedness `-2M` of `TauCeti.schrodingerPMap 0 (-(2 : ℝ) • V₀)` when `|V₀| ≤ M`. -/
theorem hasLowerBound_schrodingerPMap_zero (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M) :
    (TauCeti.schrodingerPMap (E := EuclideanSpace ℝ (Fin d)) 0
      (-(2 : ℝ) • V₀)).HasLowerBound (-2 * M) := by
  have h0 : (TauCeti.freeSchrodingerPMap (E := Space d) 0).HasLowerBound 0 :=
    (LinearPMap.isNonnegative_def _).mp isNonnegative_freeSchrodingerPMap_zero
  have hnormV : ‖(-(2 : ℝ) • V₀ : C₀(Space d, ℝ))‖ ≤ 2 * M := by
    have hneg : (-(2 : ℝ) • V₀ : C₀(Space d, ℝ)) = (-2 : ℝ) • V₀ := by ext z; simp
    rw [hneg, norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (BoundedContinuousFunction.norm_le hM).mpr fun z ↦ by
      simpa [Real.norm_eq_abs] using hvM z
  let B := TauCeti.mulC0ComplexLpCLM (-(2 : ℝ) • V₀)
  have hB : ‖B‖ ≤ 2 * M := (TauCeti.opNorm_mulC0ComplexLpCLM_le (-(2 : ℝ) • V₀)).trans hnormV
  intro x
  have hx0 : (x : Lp ℂ 2 volume) ∈ (TauCeti.freeSchrodingerPMap (E := Space d) 0).domain :=
    (TauCeti.schrodingerPMap_domain_eq 0 (-(2 : ℝ) • V₀)) ▸ x.2
  have h1 := h0 ⟨x.1, hx0⟩
  rw [TauCeti.schrodingerPMap_apply x.2, inner_add_right, map_add]
  have hB_re : |RCLike.re (inner ℂ (x.1) (B x.1))| ≤ 2 * M * ‖x.1‖ ^ 2 := by
    calc |RCLike.re (inner ℂ (x.1) (B x.1))|
        ≤ ‖inner ℂ (x.1) (B x.1)‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖x.1‖ * ‖B x.1‖ := norm_inner_le_norm _ _
      _ ≤ ‖x.1‖ * (‖B‖ * ‖x.1‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = ‖B‖ * ‖x.1‖ ^ 2 := by ring
      _ ≤ (2 * M) * ‖x.1‖ ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  have hB_lb := (abs_le.mp hB_re).1
  linarith

/-- Every real spectral value of `TauCeti.schrodingerPMap 0 (-(2 : ℝ) • V₀)` is at least `-2M`. -/
theorem preimage_ofReal_spectrum_schrodingerPMap_subset_Ici
    (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M) :
    Complex.ofReal ⁻¹'
      (TauCeti.schrodingerPMap (E := EuclideanSpace ℝ (Fin d)) 0 (-(2 : ℝ) • V₀)).spectrum ⊆
      Set.Ici (-2 * M) :=
  fun r hr ↦ (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀)
    ).hasLowerBound_imp_bddBelow_realSpectrum (hasLowerBound_schrodingerPMap_zero V₀ hM hvM) r hr

/-- Lower spectral bound `Complex.ofReal ⁻¹' A.spectrum ⊆ [-2M, ∞)` for `minusTwoStationaryPMap`.
-/
theorem preimage_ofReal_spectrum_minusTwoStationaryPMap_subset_Ici
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R M : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    Complex.ofReal ⁻¹' (minusTwoStationaryPMap hv_cont hv_supp).spectrum ⊆ Set.Ici (-2 * M) :=
  preimage_ofReal_spectrum_schrodingerPMap_subset_Ici (potentialC0 hv_cont hv_supp) hM
    fun z ↦ by simpa using hvM z

private theorem laplacian_toTemperedDistribution_toL2 (w : TauCeti.LaplacianH2Space (Space d)) :
    Δ (Lp.toTemperedDistribution
      (ofRealLpL d (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM w)))) =
      Lp.toTemperedDistribution
        (ofRealLpL d (castTopL2 d (TauCeti.LaplacianH2Space.laplacianCLM w))) := by
  let wL2 := castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM w)
  let wLap := castTopL2 d (TauCeti.LaplacianH2Space.laplacianCLM w)
  have hw_distr : (TauCeti.LaplacianH2Space.toBesselH2CLM w).toDistr =
      Lp.toTemperedDistribution (ofRealLpL d wL2) :=
    TauCeti.LaplacianH2Space.toDistr_toBesselH2CLM w
  have hw_lp : (TauCeti.LaplacianH2Space.toBesselH2CLM w).toLp =
      ofRealLpL d wL2 - (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • ofRealLpL d wLap := by
    apply Lp.ext
    filter_upwards [TauCeti.LaplacianH2Space.toLp_toBesselH2CLM_ae w,
      Lp.coeFn_sub (ofRealLpL d wL2) ((((2 * Real.pi) ^ 2)⁻¹ : ℝ) • ofRealLpL d wLap),
      Lp.coeFn_smul (((2 * Real.pi) ^ 2)⁻¹ : ℝ) (ofRealLpL d wLap),
      Complex.ofRealCLM.coeFn_compLp wL2, Complex.ofRealCLM.coeFn_compLp wLap]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply,
      show (ofRealLpL d wL2 : Space d → ℂ) x = _ from h4,
      show (ofRealLpL d wLap : Space d → ℂ) x = _ from h5,
      Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, TauCeti.coeFn_castLpₗᵢ,
      TauCeti.coeFn_castLpₗᵢ, Complex.real_smul]
    norm_cast
  have hbes := (TauCeti.LaplacianH2Space.toBesselH2CLM w).bessel_toDistr_eq_toLp
  have hsub : Lp.toTemperedDistribution
        (ofRealLpL d wL2 - (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • ofRealLpL d wLap) =
      Lp.toTemperedDistribution (ofRealLpL d wL2) -
        Lp.toTemperedDistribution ((((2 * Real.pi) ^ 2)⁻¹ : ℝ) • ofRealLpL d wLap) := by
    rw [← Lp.toTemperedDistributionCLM_apply, map_sub]; rfl
  rw [hw_distr, hw_lp, TemperedDistribution.besselPotential_two_eq_sub_laplacian, hsub] at hbes
  have hsm : (((((2 * Real.pi) ^ 2)⁻¹ : ℝ) • ofRealLpL d wLap : Lp ℂ 2 volume) :
      𝓢'(Space d, ℂ)) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • (ofRealLpL d wLap : 𝓢'(Space d, ℂ)) := by
    rw [← Lp.toTemperedDistributionCLM_apply,
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) 2).map_smul_of_tower]; rfl
  rw [hsm] at hbes
  have hcancel := congrArg (fun T : 𝓢'(Space d, ℂ) ↦ ((2 * Real.pi) ^ 2 : ℝ) • T)
    (sub_right_inj.mp hbes)
  have hpi : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
  rw [smul_smul, mul_inv_cancel₀ hpi, one_smul, smul_smul, mul_inv_cancel₀ hpi, one_smul]
    at hcancel
  exact hcancel

/-- Embedding `w ∈ LaplacianH2Space ℝᵈ` into `Lp ℂ 2 volume` maps into the domain of
`TauCeti.schrodingerPMap δ W` and intertwines `realSchrodingerOp δ W`. -/
theorem ofReal_toL2CLM_mem_domain_and_apply (δ : ℝ)
    (W : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (w : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d))) :
    let castTop := TauCeti.castLpₗᵢ (𝕜 := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
    let wℂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      Complex.ofRealCLM.compLp (castTop (TauCeti.LaplacianH2Space.toL2CLM w))
    ∃ hw : wℂ ∈ (TauCeti.schrodingerPMap δ W).domain,
      TauCeti.schrodingerPMap δ W ⟨wℂ, hw⟩ =
        Complex.ofRealCLM.compLp (castTop (TauCeti.LaplacianH2Space.realSchrodingerOp δ W w)) := by
  intro castTop wℂ
  have hw_mem : wℂ ∈ (TauCeti.schrodingerPMap δ W).domain := by
    rw [TauCeti.mem_schrodingerPMap_domain_iff,
      show (wℂ : 𝓢'(Space d, ℂ)) = (TauCeti.LaplacianH2Space.toBesselH2CLM w).toDistr from
        (TauCeti.LaplacianH2Space.toDistr_toBesselH2CLM w).symm]
    exact (TauCeti.LaplacianH2Space.toBesselH2CLM w).memSobolev_toDistr
  refine ⟨hw_mem, ?_⟩
  let wL2 := castTop (TauCeti.LaplacianH2Space.toL2CLM w)
  let wLap := castTop (TauCeti.LaplacianH2Space.laplacianCLM w)
  have hw_mul : TauCeti.mulC0ComplexLpCLM W wℂ =
      ofRealLpL d (castTop (TauCeti.LaplacianH2Space.mulC0CLM W w)) := by
    apply Lp.ext
    filter_upwards [TauCeti.mulC0ComplexLpCLM_ae W wℂ,
      Complex.ofRealCLM.coeFn_compLp (castTop (TauCeti.LaplacianH2Space.mulC0CLM W w)),
      Complex.ofRealCLM.coeFn_compLp wL2, TauCeti.LaplacianH2Space.mulC0CLM_ae W w]
      with x h1 h2 h3 h4
    change (TauCeti.mulC0ComplexLpCLM W wℂ) x =
      (ofRealLpL d (castTop (TauCeti.LaplacianH2Space.mulC0CLM W w))) x
    rw [h1, show (ofRealLpL d (castTop (TauCeti.LaplacianH2Space.mulC0CLM W w)) : Space d → ℂ) x =
        _ from h2,
      Complex.ofRealCLM_apply, TauCeti.coeFn_castLpₗᵢ, h4, h3, Complex.ofRealCLM_apply,
      TauCeti.coeFn_castLpₗᵢ, Complex.ofReal_mul]
  have hrhs : ofRealLpL d (castTop (TauCeti.LaplacianH2Space.realSchrodingerOp δ W w)) =
      -ofRealLpL d wLap + δ • wℂ +
        ofRealLpL d (castTop (TauCeti.LaplacianH2Space.mulC0CLM W w)) := by
    rw [TauCeti.LaplacianH2Space.realSchrodingerOp_apply,
      TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply]
    simp only [map_add, map_neg, map_smul]; rfl
  have hdistr_eq : ((TauCeti.schrodingerPMap δ W ⟨wℂ, hw_mem⟩ : Lp ℂ 2 volume) : 𝓢'(Space d, ℂ)) =
      ((ofRealLpL d (castTop (TauCeti.LaplacianH2Space.realSchrodingerOp δ W w)) :
        Lp ℂ 2 volume) : 𝓢'(Space d, ℂ)) := by
    have hsm : ((δ • wℂ : Lp ℂ 2 volume) : 𝓢'(Space d, ℂ)) = δ • (wℂ : 𝓢'(Space d, ℂ)) := by
      rw [← Lp.toTemperedDistributionCLM_apply,
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) 2).map_smul_of_tower]; rfl
    have hrhs_distr : Lp.toTemperedDistribution
          (-ofRealLpL d wLap + δ • wℂ +
            ofRealLpL d (castTop (TauCeti.LaplacianH2Space.mulC0CLM W w))) =
        -Lp.toTemperedDistribution (ofRealLpL d wLap) +
          Lp.toTemperedDistribution (δ • wℂ) +
          Lp.toTemperedDistribution
            (ofRealLpL d (castTop (TauCeti.LaplacianH2Space.mulC0CLM W w))) := by
      rw [← Lp.toTemperedDistributionCLM_apply, map_add, map_add, map_neg]; rfl
    rw [TauCeti.schrodingerPMap_toTemperedDistribution_apply hw_mem,
      show (wℂ : 𝓢'(Space d, ℂ)) = Lp.toTemperedDistribution (ofRealLpL d wL2) from rfl,
      laplacian_toTemperedDistribution_toL2 w, hw_mul, hrhs, hrhs_distr, hsm]; rfl
  rw [← Lp.toTemperedDistributionCLM_apply, ← Lp.toTemperedDistributionCLM_apply] at hdistr_eq
  exact LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot hdistr_eq

/-- Real `H²` eigenvalues of `stationaryOp` correspond 1-to-1 (`r = -2λ`) to real eigenvalues of
`minusTwoStationaryPMap` (`-Δ - 2v`). -/
theorem exists_stationaryOp_eigenfunction_iff_mem_realPointSpectrum
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (lam : ℝ) :
    (∃ u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)),
      u ≠ 0 ∧ stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u) ↔
      (-2 * lam : ℝ) ∈ (minusTwoStationaryPMap hv_cont hv_supp).realPointSpectrum := by
  let W : C₀(Space d, ℝ) := -(2 : ℝ) • potentialC0 hv_cont hv_supp
  have hinj_iff :=
    TauCeti.LaplacianH2Space.injective_realSchrodingerOp_iff_ker_schrodingerPMap_eq_bot
      (E := Space d) (2 * lam) W
  have hreal : (∃ u : TauCeti.LaplacianH2Space (Space d),
      u ≠ 0 ∧ stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u) ↔
      ¬ Function.Injective (TauCeti.LaplacianH2Space.realSchrodingerOp (2 * lam) W) := by
    rw [injective_iff_map_eq_zero]
    push Not
    refine exists_congr fun u ↦ ⟨fun ⟨hne, hu⟩ ↦ ⟨?_, hne⟩, fun ⟨hu, hne⟩ ↦ ⟨hne, ?_⟩⟩
    · rw [stationaryOp_eq_smul_iff] at hu
      rw [TauCeti.LaplacianH2Space.realSchrodingerOp_apply,
        TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply]
      rw [TauCeti.LaplacianH2Space.realSchrodingerOp_apply,
        TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply, zero_smul, add_zero] at hu
      linear_combination (norm := module) hu
    · rw [stationaryOp_eq_smul_iff]
      rw [TauCeti.LaplacianH2Space.realSchrodingerOp_apply,
        TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply] at hu ⊢
      rw [zero_smul, add_zero]
      linear_combination (norm := module) hu
  have hcomp : LinearPMap.ker (TauCeti.schrodingerPMap (E := Space d) (2 * lam) W) ≠ ⊥ ↔
      (-2 * lam : ℝ) ∈ (minusTwoStationaryPMap hv_cont hv_supp).realPointSpectrum := by
    rw [ne_eq, LinearPMap.ker_eq_bot', LinearPMap.mem_realPointSpectrum_iff,
      LinearPMap.mem_pointSpectrum_iff, minusTwoStationaryPMap_def]
    push Not
    constructor
    · rintro ⟨⟨z, hz⟩, hker, hzne⟩
      have hz0 : z ∈ (TauCeti.schrodingerPMap 0 W).domain :=
        (schrodingerPMap_shift_domain_and_apply (2 * lam) W z).1.mp hz
      have happly := (schrodingerPMap_shift_domain_and_apply (2 * lam) W z).2 hz0
      have hz_eq : (⟨z, _⟩ : (TauCeti.schrodingerPMap (2 * lam) W).domain) = ⟨z, hz⟩ := rfl
      rw [hz_eq, hker] at happly
      refine ⟨⟨z, hz0⟩, fun h0 ↦ hzne (Subtype.ext h0), ?_⟩
      change TauCeti.schrodingerPMap 0 W ⟨z, hz0⟩ = ((-2 * lam : ℝ) : ℂ) • z
      rw [show ((-2 * lam : ℝ) : ℂ) = -((2 * lam : ℝ) : ℂ) by push_cast; ring, neg_smul]
      exact eq_neg_of_add_eq_zero_left happly.symm
    · rintro ⟨⟨z, hz0⟩, hzne, heig⟩
      have hzδ : z ∈ (TauCeti.schrodingerPMap (2 * lam) W).domain :=
        (schrodingerPMap_shift_domain_and_apply (2 * lam) W z).1.mpr hz0
      have happly := (schrodingerPMap_shift_domain_and_apply (2 * lam) W z).2 hz0
      change TauCeti.schrodingerPMap 0 W ⟨z, hz0⟩ = ((-2 * lam : ℝ) : ℂ) • z at heig
      rw [heig, ← add_smul, show ((-2 * lam : ℝ) : ℂ) + ((2 * lam : ℝ) : ℂ) = 0 by push_cast; ring,
        zero_smul] at happly
      exact ⟨⟨z, hzδ⟩, happly, fun h0 ↦ hzne (congrArg Subtype.val h0)⟩
  exact hreal.trans (hinj_iff.not.trans hcomp)

/-- Every eigenvalue `lam` of `stationaryOp` satisfies `lam ≤ M` whenever `|v| ≤ M`. -/
theorem stationaryOp_eigenvalue_le {v : EuclideanSpace ℝ (Fin d) → ℝ} {R M : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {lam : ℝ}
    (heig : ∃ u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)),
      u ≠ 0 ∧ stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u) :
    lam ≤ M := by
  have hpt := (exists_stationaryOp_eigenfunction_iff_mem_realPointSpectrum hv_cont hv_supp lam
    ).mp heig
  have hspec : ((-2 * lam : ℝ) : ℂ) ∈ (minusTwoStationaryPMap hv_cont hv_supp).spectrum :=
    LinearPMap.pointSpectrum_subset_spectrum _ hpt
  have hge := preimage_ofReal_spectrum_minusTwoStationaryPMap_subset_Ici hv_cont hv_supp hM hvM
    hspec
  simp only [Set.mem_Ici] at hge
  linarith

/-- Any potential supported in `Metric.ball 0 R` for which `stationaryOp` admits a positive
eigenvalue necessarily has strictly positive support radius `0 < R`. -/
theorem pos_radius_of_hasPositiveEigenvalue {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    0 < R := by
  by_contra! hR_nonpos
  obtain ⟨lam, hlam_pos, u, hu_ne, hu_eig⟩ := hpos
  have hv0 : ∀ z, |v z| ≤ 0 := fun z ↦ by
    have hnot : z ∉ tsupport v := fun hz ↦ by
      have hb := hv_supp hz
      rw [Metric.ball_eq_empty.mpr hR_nonpos] at hb
      exact hb
    rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
  linarith
    [stationaryOp_eigenvalue_le hv_cont hv_supp le_rfl hv0 (lam := lam) ⟨u, hu_ne, hu_eig⟩]

/-- For `[NeZero d]` and `lam > 0`, `lam` is an `H²(ℝᵈ)` eigenvalue of `stationaryOp` if and only
if `-2 * lam` lies in the real spectrum (equivalently, real discrete spectrum) of
`minusTwoStationaryPMap`. -/
theorem positive_eigenvalue_iff_neg_two_mul_mem_spectrum [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    {lam : ℝ} (hlam : 0 < lam) :
    ((∃ u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)),
      u ≠ 0 ∧ stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u) ↔
      ((-2 * lam : ℝ) : ℂ) ∈ (minusTwoStationaryPMap hv_cont hv_supp).spectrum) ∧
    (((-2 * lam : ℝ) : ℂ) ∈ (minusTwoStationaryPMap hv_cont hv_supp).spectrum ↔
      (-2 * lam : ℝ) ∈ (minusTwoStationaryPMap hv_cont hv_supp).realDiscreteSpectrum) := by
  let A := minusTwoStationaryPMap hv_cont hv_supp
  have hnot_ess : ((-2 * lam : ℝ) : ℂ) ∉ A.nonDiscreteSpectrum := by
    rw [← LinearPMap.mem_realNonDiscreteSpectrum_iff,
      realNonDiscreteSpectrum_minusTwoStationaryPMap hv_cont hv_supp, Set.mem_Ici]
    linarith
  have hspec_disc :
      ((-2 * lam : ℝ) : ℂ) ∈ A.spectrum ↔ (-2 * lam : ℝ) ∈ A.realDiscreteSpectrum := by
    rw [LinearPMap.mem_realDiscreteSpectrum_iff, ← A.discreteSpectrum_union_nonDiscreteSpectrum]
    exact ⟨fun h ↦ h.resolve_right hnot_ess, Or.inl⟩
  refine ⟨?_, hspec_disc⟩
  rw [exists_stationaryOp_eigenfunction_iff_mem_realPointSpectrum,
    LinearPMap.mem_realPointSpectrum_iff]
  exact ⟨fun h ↦ LinearPMap.pointSpectrum_subset_spectrum A h,
    fun hs ↦ LinearPMap.discreteSpectrum_subset_pointSpectrum A (hspec_disc.mp hs)⟩

/-- For `[NeZero d]` and every `ε > 0`, the set of eigenvalues of `stationaryOp` in `[ε, ∞)` is
finite (`main.tex` line 143). -/
theorem finite_stationaryOp_eigenvalues_ge [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hv_cont : Continuous v) (hR : 0 < R)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    {ε : ℝ} (hε : 0 < ε) :
    {lam : ℝ | ε ≤ lam ∧ ∃ u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)),
      u ≠ 0 ∧
        stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u}.Finite := by
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont hR hv_supp
  let A := minusTwoStationaryPMap hv_cont hv_supp
  let Sε := {lam : ℝ | ε ≤ lam ∧ ∃ u : TauCeti.LaplacianH2Space (Space d),
    u ≠ 0 ∧ stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u}
  let Kε : Set ℝ := Set.Icc (-2 * M) (-2 * ε) ∩ (Complex.ofReal ⁻¹' A.spectrum)
  have hclosed_spec : IsClosed (Complex.ofReal ⁻¹' A.spectrum) := by
    have hEq : A.spectrum = A.resolventSetᶜ := by ext z; exact A.mem_spectrum_iff z
    rw [hEq]
    exact A.isOpen_resolventSet.isClosed_compl.preimage Complex.continuous_ofReal
  have hK_comp : IsCompact Kε := isCompact_Icc.inter_right hclosed_spec
  have hiso : ∀ r ∈ Kε, ∃ δ > 0, Metric.ball r δ ∩ Kε ⊆ {r} := fun r ⟨hrIcc, hrS⟩ ↦ by
    have hr_neg : r < 0 := by linarith [hrIcc.2]
    have hnot_ess : (r : ℂ) ∉ A.nonDiscreteSpectrum := by
      rw [← LinearPMap.mem_realNonDiscreteSpectrum_iff,
        realNonDiscreteSpectrum_minusTwoStationaryPMap hv_cont hv_supp, Set.mem_Ici]
      linarith
    have hdisc : (r : ℂ) ∈ A.discreteSpectrum := by
      rw [← A.discreteSpectrum_union_nonDiscreteSpectrum] at hrS
      exact hrS.resolve_right hnot_ess
    obtain ⟨_, ⟨δ, hδ, hball⟩, _⟩ := LinearPMap.mem_discreteSpectrum_iff.mp hdisc
    refine ⟨δ, hδ, fun s ⟨hs_ball, _, hsS⟩ ↦ ?_⟩
    have hsC : (s : ℂ) ∈ Metric.ball (r : ℂ) δ ∩ A.spectrum := by
      refine ⟨?_, hsS⟩
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      simpa [Real.dist_eq] using hs_ball
    have hEqC : (s : ℂ) = (r : ℂ) := by simpa using hball.subset hsC
    exact Set.mem_singleton_iff.mpr (Complex.ofReal_injective hEqC)
  choose δ hδ_pos hδ_iso using hiso
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover
    (fun x : Kε ↦ Metric.ball (x : ℝ) (δ x x.2)) (fun _ ↦ Metric.isOpen_ball)
    (fun r hr ↦ Set.mem_iUnion.mpr ⟨⟨r, hr⟩, Metric.mem_ball_self (hδ_pos r hr)⟩)
  have hK_sub : Kε ⊆ ↑(F.image Subtype.val) := fun r hr ↦ by
    obtain ⟨x, hxF, hrx⟩ := Set.mem_iUnion₂.mp (hF_cov hr)
    have hEq : r = (x : ℝ) := Set.mem_singleton_iff.mp (hδ_iso x x.2 ⟨hrx, hr⟩)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxF, hEq.symm⟩)
  have hK_fin : Kε.Finite := (F.image Subtype.val).finite_toSet.subset hK_sub
  have himg_sub : (fun lam : ℝ ↦ -2 * lam) '' Sε ⊆ Kε := by
    rintro _ ⟨lam, ⟨hlam_ge, heig⟩, rfl⟩
    have hlam_le := stationaryOp_eigenvalue_le hv_cont hv_supp hM hvM heig
    have hspec := ((positive_eigenvalue_iff_neg_two_mul_mem_spectrum hv_cont hv_supp
      (hε.trans_le hlam_ge)).1).mp heig
    exact ⟨⟨by linarith, by linarith⟩, hspec⟩
  exact (hK_fin.subset himg_sub).of_finite_image
    (fun a _ b _ hab ↦ by linarith : Set.InjOn (fun lam : ℝ ↦ -2 * lam) Sε)

private theorem real_im_eigenfunction_recon_eq {v : EuclideanSpace ℝ (Fin d) → ℝ} {R Λ lam : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hinj : Function.Injective (TauCeti.LaplacianH2Space.realSchrodingerOp (E := Space d)
      (2 * Λ) (-(2 : ℝ) • potentialC0 hv_cont hv_supp)))
    {w : Lp ℂ 2 (volume : Measure (Space d))}
    (hw_dom : w ∈ (minusTwoStationaryPMap hv_cont hv_supp).domain)
    (hw_eig : minusTwoStationaryPMap hv_cont hv_supp ⟨w, hw_dom⟩ = ((-2 * lam : ℝ) : ℂ) • w)
    (uRe uIm : TauCeti.LaplacianH2Space (Space d))
    (hRe_op : TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ)
        (-(2 : ℝ) • potentialC0 hv_cont hv_supp) uRe =
      (2 : ℝ) • (castTopL2 d).symm ((Λ - lam) • reLpL d w))
    (hIm_op : TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ)
        (-(2 : ℝ) • potentialC0 hv_cont hv_supp) uIm =
      (2 : ℝ) • (castTopL2 d).symm ((Λ - lam) • imLpL d w)) :
    w = ofRealLpL d (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM uRe)) +
      Complex.I • ofRealLpL d (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM uIm)) := by
  let W : C₀(Space d, ℝ) := -(2 : ℝ) • potentialC0 hv_cont hv_supp
  obtain ⟨huRe_dom, huRe_eq⟩ := ofReal_toL2CLM_mem_domain_and_apply (2 * Λ) W uRe
  obtain ⟨huIm_dom, huIm_eq⟩ := ofReal_toL2CLM_mem_domain_and_apply (2 * Λ) W uIm
  rw [hRe_op] at huRe_eq; rw [hIm_op] at huIm_eq
  let wRecon : (TauCeti.schrodingerPMap (2 * Λ) W).domain :=
    ⟨_, huRe_dom⟩ + Complex.I • ⟨_, huIm_dom⟩
  have hw_dom_shift : w ∈ (TauCeti.schrodingerPMap (2 * Λ) W).domain :=
    (schrodingerPMap_shift_domain_and_apply (2 * Λ) W w).1.mpr hw_dom
  have hw_shift_eq : TauCeti.schrodingerPMap (2 * Λ) W ⟨w, hw_dom_shift⟩ =
      TauCeti.schrodingerPMap (2 * Λ) W wRecon := by
    have hs := (schrodingerPMap_shift_domain_and_apply (2 * Λ) W w).2 hw_dom
    have hsub : (⟨w, _⟩ : (TauCeti.schrodingerPMap (2 * Λ) W).domain) = ⟨w, hw_dom_shift⟩ := rfl
    rw [hsub] at hs
    change TauCeti.schrodingerPMap 0 W ⟨w, hw_dom⟩ = _ at hw_eig
    have hcast_re : Complex.ofRealCLM.compLp
          ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (p := 2) (volume_restrict_top_eq (d := d)))
            ((2 : ℝ) • (castTopL2 d).symm ((Λ - lam) • reLpL d w))) =
        ofRealLpL d ((2 : ℝ) • ((Λ - lam) • reLpL d w)) := by
      congr 1
      change castTopL2 d ((2 : ℝ) • (castTopL2 d).symm ((Λ - lam) • reLpL d w)) = _
      rw [map_smul, (castTopL2 d).apply_symm_apply]
    have hcast_im : Complex.ofRealCLM.compLp
          ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (p := 2) (volume_restrict_top_eq (d := d)))
            ((2 : ℝ) • (castTopL2 d).symm ((Λ - lam) • imLpL d w))) =
        ofRealLpL d ((2 : ℝ) • ((Λ - lam) • imLpL d w)) := by
      congr 1
      change castTopL2 d ((2 : ℝ) • (castTopL2 d).symm ((Λ - lam) • imLpL d w)) = _
      rw [map_smul, (castTopL2 d).apply_symm_apply]
    rw [hs, hw_eig, ← add_smul, LinearPMap.map_add, LinearPMap.map_smul, huRe_eq, huIm_eq,
      hcast_re, hcast_im, map_smul, map_smul, map_smul, map_smul]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    nth_rw 1 [← ofRealLpL_re_add_I_smul_im w]
    have h1 : (((-2 * lam : ℝ) : ℂ) + ((2 * Λ : ℝ) : ℂ)) =
        ((2 : ℝ) : ℂ) * ((Λ - lam : ℝ) : ℂ) := by push_cast; ring
    rw [smul_add, smul_smul, h1, mul_comm (((2 : ℝ) : ℂ) * ((Λ - lam : ℝ) : ℂ)) Complex.I]; rfl
  have hker_bot : LinearPMap.ker (TauCeti.schrodingerPMap (E := Space d) (2 * Λ) W) = ⊥ :=
    (TauCeti.LaplacianH2Space.injective_realSchrodingerOp_iff_ker_schrodingerPMap_eq_bot
      (2 * Λ) W).mp hinj
  have hdiff0 : (⟨w, hw_dom_shift⟩ - wRecon : (TauCeti.schrodingerPMap (2 * Λ) W).domain) = 0 :=
    (LinearPMap.ker_eq_bot'.mp hker_bot) _ (by rw [LinearPMap.map_sub, hw_shift_eq, sub_self])
  have hwRecon_coe : (wRecon : Lp ℂ 2 volume) =
      ofRealLpL d (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM uRe)) +
        Complex.I • ofRealLpL d (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM uIm)) := by
    dsimp only [wRecon]; rw [Submodule.coe_add, Submodule.coe_smul]; rfl
  exact (congrArg Subtype.val (sub_eq_zero.mp hdiff0)).trans hwRecon_coe

private theorem stationaryOp_of_shifted_realSchrodingerOp
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    {Λ lam : ℝ} (u : TauCeti.LaplacianH2Space (Space d)) (g : Lp ℝ 2 volume)
    (hug : castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u) = g)
    (huop : TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ)
        (-(2 : ℝ) • potentialC0 hv_cont hv_supp) u =
      (2 : ℝ) • (castTopL2 d).symm ((Λ - lam) • g)) :
    stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u := by
  let W : C₀(Space d, ℝ) := -(2 : ℝ) • potentialC0 hv_cont hv_supp
  rw [stationaryOp_eq_smul_iff]
  have hshift_R : TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ) W u =
      TauCeti.LaplacianH2Space.realSchrodingerOp 0 W u +
        (2 * Λ) • TauCeti.LaplacianH2Space.toL2CLM u := by
    have hA := TauCeti.LaplacianH2Space.realSchrodingerOp_apply (2 * Λ) W u
    have hB := TauCeti.LaplacianH2Space.realSchrodingerOp_apply 0 W u
    have hC := TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply (2 * Λ) u
    have hD := TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply 0 u
    rw [hA, hB, hC, hD, zero_smul, add_zero]
    exact add_right_comm (-TauCeti.LaplacianH2Space.laplacianCLM u)
      ((2 * Λ) • TauCeti.LaplacianH2Space.toL2CLM u) (TauCeti.LaplacianH2Space.mulC0CLM W u)
  change TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ) W u = _ at huop
  rw [hshift_R, ← hug, map_smul, (castTopL2 d).symm_apply_apply, smul_smul] at huop
  have heq := eq_sub_of_add_eq huop
  rw [heq, ← sub_smul]
  exact congrArg (· • TauCeti.LaplacianH2Space.toL2CLM u) (by ring)

/-- Decomposing any complex eigenfunction `w ∈ dom(-2L)` with `(-2L) w = -2λ w` into real and
imaginary `H²(ℝᵈ)` eigenfunctions of `stationaryOp` at `λ`. -/
theorem real_im_eigenfunction_of_mem_ker {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hR : 0 < R)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    {w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} {lam : ℝ}
    (hw_dom : w ∈ (minusTwoStationaryPMap hv_cont hv_supp).domain)
    (hw_eig : minusTwoStationaryPMap hv_cont hv_supp ⟨w, hw_dom⟩ = ((-2 * lam : ℝ) : ℂ) • w) :
    let castTop := TauCeti.castLpₗᵢ (𝕜 := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
    ∃ uRe uIm : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)),
      castTop (TauCeti.LaplacianH2Space.toL2CLM uRe) = Complex.reCLM.compLp w ∧
      castTop (TauCeti.LaplacianH2Space.toL2CLM uIm) = Complex.imCLM.compLp w ∧
      stationaryOp hv_cont hv_supp uRe = lam • TauCeti.LaplacianH2Space.toL2CLM uRe ∧
      stationaryOp hv_cont hv_supp uIm = lam • TauCeti.LaplacianH2Space.toL2CLM uIm := by
  intro castTop
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont hR hv_supp
  let V₀ := potentialC0 hv_cont hv_supp
  have hvM' : ∀ z, |V₀ z| ≤ M := fun z ↦ by simpa [V₀] using hvM z
  let W : C₀(Space d, ℝ) := -(2 : ℝ) • V₀
  let Λ : ℝ := M + |lam| + 1
  have hMΛ : M < Λ := by dsimp [Λ]; linarith [abs_nonneg lam]
  have h2Λ : 0 < 2 * Λ := by linarith
  have hinj := injective_realSchrodingerOp_two_mul_of_lt V₀ hM hvM' hMΛ
  obtain ⟨uRe, hRe_op⟩ : ∃ uRe : TauCeti.LaplacianH2Space (Space d),
      TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ) W uRe =
        (2 : ℝ) • (castTopL2 d).symm ((Λ - lam) • reLpL d w) :=
    ⟨(TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective h2Λ W hinj).symm _,
      TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective_apply_symm_apply h2Λ W hinj _⟩
  obtain ⟨uIm, hIm_op⟩ : ∃ uIm : TauCeti.LaplacianH2Space (Space d),
      TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ) W uIm =
        (2 : ℝ) • (castTopL2 d).symm ((Λ - lam) • imLpL d w) :=
    ⟨(TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective h2Λ W hinj).symm _,
      TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective_apply_symm_apply h2Λ W hinj _⟩
  have hw_eq := real_im_eigenfunction_recon_eq hv_cont hv_supp hinj hw_dom hw_eig
    uRe uIm hRe_op hIm_op
  have hRe_L2 : castTop (TauCeti.LaplacianH2Space.toL2CLM uRe) = reLpL d w := by
    have h1 := congrArg (reLpL d) hw_eq
    rw [map_add, reLpL_ofRealLpL, reLpL_I_smul, imLpL_ofRealLpL, neg_zero, add_zero] at h1
    exact h1.symm
  have hIm_L2 : castTop (TauCeti.LaplacianH2Space.toL2CLM uIm) = imLpL d w := by
    have h1 := congrArg (imLpL d) hw_eq
    rw [map_add, imLpL_ofRealLpL, imLpL_I_smul, reLpL_ofRealLpL, zero_add] at h1
    exact h1.symm
  exact ⟨uRe, uIm, hRe_L2, hIm_L2,
    stationaryOp_of_shifted_realSchrodingerOp hv_cont hv_supp uRe _ hRe_L2 hRe_op,
    stationaryOp_of_shifted_realSchrodingerOp hv_cont hv_supp uIm _ hIm_L2 hIm_op⟩

/-- Lifting a real `L²(ℝᵈ)` vector `f` whose complexification satisfies `(-Δ - 2v) f = -2λ f` back
to `u ∈ LaplacianH2Space ℝᵈ` with `castTop (toL2CLM u) = f` and `stationaryOp u = λ u`. -/
theorem exists_H2_eigenfunction_of_ofReal_mem_ker {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hR : 0 < R)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} {lam : ℝ}
    (hf_dom : Complex.ofRealCLM.compLp f ∈ (minusTwoStationaryPMap hv_cont hv_supp).domain)
    (hf_eig : minusTwoStationaryPMap hv_cont hv_supp ⟨Complex.ofRealCLM.compLp f, hf_dom⟩ =
      ((-2 * lam : ℝ) : ℂ) • Complex.ofRealCLM.compLp f) :
    let castTop := TauCeti.castLpₗᵢ (𝕜 := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
    ∃ u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)),
      castTop (TauCeti.LaplacianH2Space.toL2CLM u) = f ∧
        stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u := by
  intro castTop
  obtain ⟨uRe, _, hRe_L2, _, hRe_eig, _⟩ :=
    real_im_eigenfunction_of_mem_ker hv_cont hR hv_supp hf_dom hf_eig
  exact ⟨uRe, hRe_L2.trans (reLpL_ofRealLpL f), hRe_eig⟩

end StationarySpectrum

end Papers.arxiv_2106_13307
