module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Duong Ngoc Son, "An
   upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
   hypersurfaces", arXiv:2110.06704, https://arxiv.org/abs/2110.06704, DOI:
   https://doi.org/10.1090/proc/16077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2110_06704.ModeSchrodingerSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Smooth Submanifold Structure, CR Structure Equations, and Self-Adjoint Kohn Operator

Establishes the smooth embedded 3-submanifold structure of `reinhardtHypersurface γ` in `ℂ²`,
formalizes the Tanaka--Webster connection, torsion, and curvature differential forms together with
the holomorphic monomial CR kernel identities, and proves essential self-adjointness of the Kohn
Laplacian `□_b` on smooth periodic functions together with its complete orthonormal smooth
eigenbasis in `L²(M, dV)`, following Dall'Ara and Son (*An upper bound for the first positive
eigenvalue of the Kohn Laplacian on Reinhardt real hypersurfaces*, `arXiv:2110.06704v1`), proved
under standard Lean axioms.

## Main declarations

* `isEmbeddedSubmanifold_reinhardtHypersurface`: `C^∞` embedded 3-submanifold structure on `M`.
* `theta1BarForm`, `wedge2Form`, `thetaWedgeDtheta`, `omega11Form`, `tau1Form`, `dtheta1Form`,
  `domega11Form`, `dtheta1Form_eq_cartan`, `domega11Form_eq_webster`: CR coframe, contact 3-form,
  Tanaka--Webster connection/torsion forms, Cartan equation, and Webster curvature identity.
* `coframe_expansion_du`, `Z1Op_exp_xi_sub_ix`, `Z1Op_exp_eta_sub_iy`,
  `fourierModeFun_expW_eq_monomial`, `Z1BarOp_fourierMode_eq_zero_iff`,
  `kohnLaplacian_eq_zero_iff_z1Bar_eq_zero`: CR coframe expansion, monomials, and CR kernel.
* `kohnLaplacianMinOp`, `kohnLaplacianOp`, `kohnLaplacianOp_modeEmbed`,
  `isSelfAdjoint_kohnLaplacianOp`, `isEssentiallySelfAdjoint_kohnLaplacianMinOp`, `kohnEigfun`,
  `kohnHilbertBasis`, `kohnLaplacianOp_hilbertBasis`: essential self-adjointness of `□_b` and
  complete orthonormal Hilbert basis of smooth eigenfunctions on `L²(M, dV)`.

## Source correspondence

`main.tex`, Section 2 (`main.tex:124–143, 210–310`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap Manifold

namespace Papers.arxiv_2110_06704

local instance instFactTwoPiPosKohnOp : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Smooth embedded 3-submanifold structure on `reinhardtHypersurface γ` -/

private lemma finrank_real_complex_prod : Module.finrank ℝ (ℂ × ℂ) = 4 := by
  rw [Module.finrank_prod, Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
private def logNormPair (z : ℂ × ℂ) : ℝ × ℝ :=
  ((1 / 2 : ℝ) * Real.log (z.1.re ^ 2 + z.1.im ^ 2),
    (1 / 2 : ℝ) * Real.log (z.2.re ^ 2 + z.2.im ^ 2))
private lemma re_sq_add_im_sq_eq_norm_sq (w : ℂ) : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
private lemma logNormPair_eq_log_norm (z : ℂ × ℂ) :
    logNormPair z = (Real.log ‖z.1‖, Real.log ‖z.2‖) := by
  dsimp only [logNormPair]; rw [re_sq_add_im_sq_eq_norm_sq, re_sq_add_im_sq_eq_norm_sq,
    Real.log_pow, Real.log_pow]; push_cast; exact Prod.ext (by ring) (by ring)
private lemma contDiffAt_half_log_normSq {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ ↦ (1 / 2 : ℝ) * Real.log (z.re ^ 2 + z.im ^ 2)) w :=
  contDiffAt_const.mul (((Complex.reCLM.contDiff.pow 2).add
    (Complex.imCLM.contDiff.pow 2)).contDiffAt.log (by
      change w.re ^ 2 + w.im ^ 2 ≠ 0
      rw [re_sq_add_im_sq_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)))
private lemma contDiffOn_logNormPair :
    ContDiffOn ℝ ∞ logNormPair {z : ℂ × ℂ | z.1 ≠ 0 ∧ z.2 ≠ 0} := fun _ hz ↦
  (((contDiffAt_half_log_normSq hz.1).comp _ contDiffAt_fst).prodMk
    ((contDiffAt_half_log_normSq hz.2).comp _ contDiffAt_snd)).contDiffWithinAt
private lemma exists_shift_mem_Icc (γ : GeneratingCurve) (s₀ s : ℝ) :
    ∃ s₁ ∈ Set.Icc (s₀ - γ.ell / 2) (s₀ + γ.ell / 2),
      (s₁ : AddCircle γ.ell) = (s : AddCircle γ.ell) := by
  obtain ⟨t, ht, ht_eq⟩ := AddCircle.eq_coe_Ico ((s - (s₀ - γ.ell / 2) : ℝ) : AddCircle γ.ell)
  refine ⟨s₀ - γ.ell / 2 + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  change ((s₀ - γ.ell / 2 : ℝ) : AddCircle γ.ell) + (t : AddCircle γ.ell) = (s : AddCircle γ.ell)
  rw [ht_eq]
  change ((s₀ - γ.ell / 2 : ℝ) : AddCircle γ.ell) +
    (((s : AddCircle γ.ell) - ((s₀ - γ.ell / 2 : ℝ) : AddCircle γ.ell))) = (s : AddCircle γ.ell)
  exact add_sub_cancel ((s₀ - γ.ell / 2 : ℝ) : AddCircle γ.ell) (s : AddCircle γ.ell)
private lemma periodic_eq_of_addCircle_eq {α : Type*} {f : ℝ → α} {T : ℝ}
    (hper : Function.Periodic f T) {a b : ℝ} (hab : (a : AddCircle T) = (b : AddCircle T)) :
    f a = f b := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hab.symm)
  rw [zsmul_eq_mul] at hk; rw [show a = b + (k : ℝ) * T by linarith]; exact hper.int_mul k b
private lemma contDiff_linCombPair (a b x₀ y₀ : ℝ) :
    ContDiff ℝ ∞ (fun r : ℝ × ℝ ↦ a * (r.1 - x₀) + b * (r.2 - y₀)) :=
  (contDiff_const.mul (contDiff_fst.sub contDiff_const)).add
    (contDiff_const.mul (contDiff_snd.sub contDiff_const))
private lemma exists_planar_submersion_nhds (γ : GeneratingCurve) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Ico 0 γ.ell) :
    ∃ (W : Set (ℝ × ℝ)) (Ju : Set ℝ) (φ : ℝ → ℝ),
      IsOpen W ∧ (γ.xi s₀, γ.eta s₀) ∈ W ∧ IsOpen Ju ∧ (0 : ℝ) ∈ Ju ∧
      (∀ r ∈ W, γ.q s₀ * (r.1 - γ.xi s₀) + γ.p s₀ * (r.2 - γ.eta s₀) ∈ Ju) ∧
      ContDiffOn ℝ ∞ φ Ju ∧ φ 0 = 0 ∧ ∀ r ∈ W, (∃ s : ℝ, (γ.xi s, γ.eta s) = r) ↔
        (-γ.p s₀ * (r.1 - γ.xi s₀) + γ.q s₀ * (r.2 - γ.eta s₀)) -
          φ (γ.q s₀ * (r.1 - γ.xi s₀) + γ.p s₀ * (r.2 - γ.eta s₀)) = 0 := by
  set ξ₀ := γ.xi s₀; set η₀ := γ.eta s₀; set q₀ := γ.q s₀; set p₀ := γ.p s₀
  let uCoord : ℝ × ℝ → ℝ := fun r ↦ q₀ * (r.1 - ξ₀) + p₀ * (r.2 - η₀)
  let vCoord : ℝ × ℝ → ℝ := fun r ↦ -p₀ * (r.1 - ξ₀) + q₀ * (r.2 - η₀)
  let u : ℝ → ℝ := fun s ↦ uCoord (γ.xi s, γ.eta s)
  let v : ℝ → ℝ := fun s ↦ vCoord (γ.xi s, γ.eta s)
  have hu_cd := (contDiff_linCombPair q₀ p₀ ξ₀ η₀).comp (γ.xi_contDiff.prodMk γ.eta_contDiff)
  have hv_cd := (contDiff_linCombPair (-p₀) q₀ ξ₀ η₀).comp (γ.xi_contDiff.prodMk γ.eta_contDiff)
  have hu_deriv (s : ℝ) : HasDerivAt u (q₀ * γ.q s + p₀ * γ.p s) s :=
    (((γ.xi_differentiable s).hasDerivAt.sub_const ξ₀).const_mul q₀).add
      (((γ.eta_differentiable s).hasDerivAt.sub_const η₀).const_mul p₀)
  have hu_s0 : u s₀ = 0 := by dsimp only [u, uCoord, ξ₀, η₀]; ring
  have hv_s0 : v s₀ = 0 := by dsimp only [v, vCoord, ξ₀, η₀]; ring
  have hdu_s0 : HasDerivAt u 1 s₀ :=
    (hu_deriv s₀).congr_deriv (by have := γ.unitSpeed_pq s₀; dsimp only [q₀, p₀]; linarith)
  have hfderiv_s0 : HasFDerivAt u (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) s₀ :=
    hdu_s0.hasFDerivAt.congr_fderiv (by ext; simp)
  let eu := hu_cd.contDiffAt.toOpenPartialHomeomorph u hfderiv_s0 (by simp)
  have heu_coe : (eu : ℝ → ℝ) = u :=
    ContDiffAt.toOpenPartialHomeomorph_coe hu_cd.contDiffAt hfderiv_s0 (by simp)
  have hs0_src : s₀ ∈ eu.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hu_cd.contDiffAt hfderiv_s0 (by simp)
  have h0_tgt : (0 : ℝ) ∈ eu.target := hu_s0 ▸
    ContDiffAt.image_mem_toOpenPartialHomeomorph_target hu_cd.contDiffAt hfderiv_s0 (by simp)
  have hpos_open : IsOpen {s : ℝ | 0 < q₀ * γ.q s + p₀ * γ.p s} := isOpen_lt continuous_const
    ((continuous_const.mul γ.q_continuous).add (continuous_const.mul γ.p_continuous))
  have hs0_pos : s₀ ∈ {s : ℝ | 0 < q₀ * γ.q s + p₀ * γ.p s} := by
    change 0 < q₀ * γ.q s₀ + p₀ * γ.p s₀; linarith [γ.unitSpeed_pq s₀]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    Metric.isOpen_iff.mp (eu.open_source.inter hpos_open) s₀ ⟨hs0_src, hs0_pos⟩
  let δ : ℝ := min (δ₁ / 2) (γ.ell / 4); let Is : Set ℝ := Set.Ioo (s₀ - δ) (s₀ + δ)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (by linarith [γ.ell_pos])
  have hs0_Is : s₀ ∈ Is := ⟨by linarith, by linarith⟩
  have hIs_sub : Is ⊆ eu.source ∩ {s : ℝ | 0 < q₀ * γ.q s + p₀ * γ.p s} := fun s hs ↦
    hδ₁_sub (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact
      ⟨by linarith [hs.1, min_le_left (δ₁ / 2) (γ.ell / 4)],
       by linarith [hs.2, min_le_left (δ₁ / 2) (γ.ell / 4)]⟩))
  let Ju : Set ℝ := eu.target ∩ eu.symm ⁻¹' Is
  have hJu_open : IsOpen Ju := eu.isOpen_inter_preimage_symm isOpen_Ioo
  have hsymm0 : eu.symm 0 = s₀ := by rw [← hu_s0, ← heu_coe]; exact eu.left_inv hs0_src
  have h0_Ju : (0 : ℝ) ∈ Ju := ⟨h0_tgt, by rw [Set.mem_preimage, hsymm0]; exact hs0_Is⟩
  have heu_symm_cd : ContDiffOn ℝ ∞ eu.symm Ju := fun t ht ↦
    (eu.contDiffAt_symm_deriv (hIs_sub ht.2).2.ne' ht.1 (heu_coe ▸ hu_deriv (eu.symm t))
      (heu_coe ▸ hu_cd.contDiffAt)).contDiffWithinAt
  let φ : ℝ → ℝ := fun t ↦ v (eu.symm t)
  have hφ_cd : ContDiffOn ℝ ∞ φ Ju := hv_cd.comp_contDiffOn heu_symm_cd
  have hφ_zero : φ 0 = 0 := by dsimp only [φ]; rw [hsymm0, hv_s0]
  let FK : Set (ℝ × ℝ) := (fun s ↦ (γ.xi s, γ.eta s)) ''
    (Set.Icc (s₀ - γ.ell / 2) (s₀ + γ.ell / 2) ∩ Isᶜ)
  have hFK_closed : IsClosed FK := ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image
    (γ.xi_continuous.prodMk γ.eta_continuous)).isClosed
  have hp0_not_FK : (ξ₀, η₀) ∉ FK := by
    rintro ⟨s, ⟨hs_Icc, hs_not_Is⟩, hpair⟩
    obtain ⟨s', hs'_Ico, hs'_eq⟩ := AddCircle.eq_coe_Ico (s : AddCircle γ.ell)
    have hs'_s0 : s' = s₀ := γ.injOn hs'_Ico hs₀ (Prod.ext
      ((periodic_eq_of_addCircle_eq γ.xi_periodic hs'_eq).trans (Prod.ext_iff.mp hpair).1)
      ((periodic_eq_of_addCircle_eq γ.eta_periodic hs'_eq).trans (Prod.ext_iff.mp hpair).2))
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq.mp ((hs'_eq.symm.trans (by rw [hs'_s0])).symm))
    rw [zsmul_eq_mul] at hk
    have hk0 : k = 0 := by
      by_contra hkne; have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have habs : |s - s₀| = |(k : ℝ)| * γ.ell := by
        rw [show s - s₀ = (k : ℝ) * γ.ell by linarith, abs_mul, abs_of_pos γ.ell_pos]
      have hle : |s - s₀| ≤ γ.ell / 2 := abs_le.mpr ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩
      linarith [mul_le_mul_of_nonneg_right hk1 γ.ell_pos.le, γ.ell_pos]
    rw [hk0, Int.cast_zero, zero_mul] at hk; exact hs_not_Is ((show s = s₀ by linarith) ▸ hs0_Is)
  refine ⟨FKᶜ ∩ (uCoord ⁻¹' Ju), Ju, φ, hFK_closed.isOpen_compl.inter
      ((contDiff_linCombPair q₀ p₀ ξ₀ η₀).continuous.isOpen_preimage _ hJu_open),
    ⟨hp0_not_FK, by change uCoord (ξ₀, η₀) ∈ Ju; rw [show uCoord (ξ₀, η₀) = 0 by
      dsimp only [uCoord]; ring]; exact h0_Ju⟩,
    hJu_open, h0_Ju, fun _ hr ↦ hr.2, hφ_cd, hφ_zero, fun r hr ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨s, rfl⟩; obtain ⟨s₁, hs₁_Icc, hs₁_eq⟩ := exists_shift_mem_Icc γ s₀ s
    have hpair1 : (γ.xi s₁, γ.eta s₁) = (γ.xi s, γ.eta s) := Prod.ext
      (periodic_eq_of_addCircle_eq γ.xi_periodic hs₁_eq)
      (periodic_eq_of_addCircle_eq γ.eta_periodic hs₁_eq)
    have hs₁_Is : s₁ ∈ Is := by by_contra hnot; exact hr.1 ⟨s₁, ⟨hs₁_Icc, hnot⟩, hpair1⟩
    change vCoord (γ.xi s, γ.eta s) - φ (uCoord (γ.xi s, γ.eta s)) = 0; rw [← hpair1]
    change v s₁ - v (eu.symm (u s₁)) = 0; rw [← heu_coe, eu.left_inv (hIs_sub hs₁_Is).1, sub_self]
  · intro hzero; let s₁ := eu.symm (uCoord r); have hpq := γ.unitSpeed_pq s₀
    have hu_eq : u s₁ = uCoord r := by rw [← heu_coe]; exact eu.right_inv hr.2.1
    have hv_eq : v s₁ = vCoord r := by change vCoord r - v s₁ = 0 at hzero; linarith
    have h1 : γ.xi s₁ = r.1 := by
      have h : q₀ * (u s₁ - uCoord r) - p₀ * (v s₁ - vCoord r) = 0 := by rw [hu_eq, hv_eq]; ring
      dsimp only [u, v, uCoord, vCoord] at h; linear_combination h - (γ.xi s₁ - r.1) * hpq
    have h2 : γ.eta s₁ = r.2 := by
      have h : p₀ * (u s₁ - uCoord r) + q₀ * (v s₁ - vCoord r) = 0 := by rw [hu_eq, hv_eq]; ring
      dsimp only [u, v, uCoord, vCoord] at h; linear_combination h - (γ.eta s₁ - r.2) * hpq
    exact ⟨s₁, Prod.ext h1 h2⟩
/-- Every closed Reinhardt real hypersurface `reinhardtHypersurface γ` is a smooth (`C^∞`)
embedded 3-dimensional real submanifold of `ℂ × ℂ`. -/
theorem isEmbeddedSubmanifold_reinhardtHypersurface (γ : GeneratingCurve) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℂ × ℂ) (↑(⊤ : ℕ∞)) 3 (reinhardtHypersurface γ) := by
  have hdim4 := finrank_real_complex_prod
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion (by simp) (by omega) fun y₀ hy₀ ↦ ?_
  obtain ⟨s₁, x₀, w₀, rfl⟩ := hy₀
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := AddCircle.eq_coe_Ico (s₁ : AddCircle γ.ell)
  rw [show reinhardtParam γ s₁ x₀ w₀ = reinhardtParam γ s₀ x₀ w₀ by
    simp only [reinhardtParam_apply, periodic_eq_of_addCircle_eq γ.xi_periodic hs₀_eq,
      periodic_eq_of_addCircle_eq γ.eta_periodic hs₀_eq]]
  set y₀ := reinhardtParam γ s₀ x₀ w₀
  obtain ⟨W, Ju, φ, hW_open, hp0_W, _, _, hW_Ju, hφ_cd, hφ_zero, hW_iff⟩ :=
    exists_planar_submersion_nhds γ hs₀
  set ξ₀ := γ.xi s₀; set η₀ := γ.eta s₀; set q₀ := γ.q s₀; set p₀ := γ.p s₀
  let NZ : Set (ℂ × ℂ) := {z : ℂ × ℂ | z.1 ≠ 0 ∧ z.2 ≠ 0}; let U := NZ ∩ logNormPair ⁻¹' W
  have hNZ_open : IsOpen NZ := (isClosed_singleton.preimage continuous_fst).isOpen_compl.inter
    (isClosed_singleton.preimage continuous_snd).isOpen_compl
  have hU_open : IsOpen U :=
    contDiffOn_logNormPair.continuousOn.isOpen_inter_preimage hNZ_open hW_open
  have hy₀_U : y₀ ∈ U := ⟨⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _⟩, by
    rw [Set.mem_preimage, logNormPair_eq_log_norm, norm_reinhardtParam_fst,
      norm_reinhardtParam_snd, Real.log_exp, Real.log_exp]; exact hp0_W⟩
  let uMap : ℂ × ℂ → ℝ := fun z ↦ q₀ * ((logNormPair z).1 - ξ₀) + p₀ * ((logNormPair z).2 - η₀)
  let vMap : ℂ × ℂ → ℝ := fun z ↦ -p₀ * ((logNormPair z).1 - ξ₀) + q₀ * ((logNormPair z).2 - η₀)
  let g₀ : ℂ × ℂ → ℝ := fun z ↦ vMap z - φ (uMap z)
  let Lpi : ℝ →L[ℝ] (Fin (Module.finrank ℝ (ℂ × ℂ) - 3) → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let g : ℂ × ℂ → (Fin (Module.finrank ℝ (ℂ × ℂ) - 3) → ℝ) := fun z ↦ Lpi (g₀ z)
  have hL_U : ContDiffOn ℝ ∞ logNormPair U := contDiffOn_logNormPair.mono Set.inter_subset_left
  have hg₀_cd : ContDiffOn ℝ ∞ g₀ U := ((contDiff_linCombPair (-p₀) q₀ ξ₀ η₀).comp_contDiffOn
    hL_U).sub (hφ_cd.comp ((contDiff_linCombPair q₀ p₀ ξ₀ η₀).comp_contDiffOn hL_U)
      fun z hz ↦ hW_Ju (logNormPair z) hz.2)
  let i₀ : Fin (Module.finrank ℝ (ℂ × ℂ) - 3) := ⟨0, by omega⟩
  have hi₀_uniq : ∀ i : Fin (Module.finrank ℝ (ℂ × ℂ) - 3), i = i₀ :=
    fun i ↦ Fin.ext (by have := i.isLt; omega)
  have hZU : reinhardtHypersurface γ ∩ U = {z ∈ U | g z = 0} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hzM, hzU⟩ ↦ ⟨hzU, ?_⟩, fun ⟨hzU, hgz⟩ ↦ ⟨?_, hzU⟩⟩
    · obtain ⟨_, _, s, h1, h2⟩ := mem_reinhardtHypersurface_iff_log.mp hzM
      ext _; exact (hW_iff (logNormPair z) hzU.2).mp ⟨s, by rw [logNormPair_eq_log_norm, h1, h2]⟩
    · obtain ⟨s, hs⟩ := (hW_iff (logNormPair z) hzU.2).mpr (congrFun hgz i₀)
      rw [logNormPair_eq_log_norm] at hs; exact mem_reinhardtHypersurface_iff_log.mpr
        ⟨hzU.1.1, hzU.1.2, s, (Prod.ext_iff.mp hs).1.symm, (Prod.ext_iff.mp hs).2.symm⟩
  refine ⟨U, g, hU_open, hy₀_U, contMDiffOn_iff_contDiffOn.mpr (Lpi.contDiff.comp_contDiffOn
    hg₀_cd), hZU, ?_⟩
  let c : ℝ → ℂ × ℂ := fun t ↦ ((Real.exp (-p₀ * t) : ℂ) * y₀.1, (Real.exp (q₀ * t) : ℂ) * y₀.2)
  let w : ℂ × ℂ := ((-p₀ : ℂ) * y₀.1, (q₀ : ℂ) * y₀.2)
  have hc_deriv : HasDerivAt c w 0 :=
    (((((hasDerivAt_id' (0 : ℝ)).const_mul (-p₀)).exp).ofReal_comp.mul_const y₀.1).congr_deriv
      (by simp [w])).prodMk
    (((((hasDerivAt_id' (0 : ℝ)).const_mul q₀).exp).ofReal_comp.mul_const y₀.2).congr_deriv
      (by simp [w]))
  have hL_ct (t : ℝ) : logNormPair (c t) = (ξ₀ - p₀ * t, η₀ + q₀ * t) := by
    rw [logNormPair_eq_log_norm]
    have hn1 : ‖(c t).1‖ = Real.exp (ξ₀ - p₀ * t) := by
      dsimp only [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_reinhardtParam_fst, ← Real.exp_add]; congr 1; ring
    have hn2 : ‖(c t).2‖ = Real.exp (η₀ + q₀ * t) := by
      dsimp only [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_reinhardtParam_snd, ← Real.exp_add]; congr 1; ring
    rw [hn1, hn2, Real.log_exp, Real.log_exp]
  have hg0_ct (t : ℝ) : g₀ (c t) = t := by
    have hpq := γ.unitSpeed_pq s₀; dsimp only [g₀, uMap, vMap]; rw [hL_ct t]
    rw [show q₀ * (ξ₀ - p₀ * t - ξ₀) + p₀ * (η₀ + q₀ * t - η₀) = 0 by ring, hφ_zero, sub_zero]
    linear_combination t * hpq
  have hg₀_diff : DifferentiableAt ℝ g₀ y₀ :=
    (hg₀_cd.contDiffAt (hU_open.mem_nhds hy₀_U)).differentiableAt (by simp)
  have hf0 : HasFDerivAt g₀ (fderiv ℝ g₀ y₀) (c 0) := by
    rw [show c 0 = y₀ by simp [c]]; exact hg₀_diff.hasFDerivAt
  have hfw : fderiv ℝ g₀ y₀ w = 1 := (hf0.comp_hasDerivAt 0 hc_deriv).unique
    (by rw [show g₀ ∘ c = id from funext hg0_ct]; exact hasDerivAt_id' 0)
  have hfg : fderiv ℝ g y₀ = Lpi.comp (fderiv ℝ g₀ y₀) :=
    (Lpi.hasFDerivAt.comp y₀ hg₀_diff.hasFDerivAt).fderiv
  rw [mfderiv_eq_fderiv]; intro ξ; let ξ' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (g y₀) ξ
  refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm ((ξ' i₀) • w), ?_⟩
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g y₀)).injective
  simp only [ContinuousLinearMap.comp_apply, hfg, map_smul]
  ext i; rw [hi₀_uniq i]; simp [ξ', Lpi, hfw]

/-! ### Part 2: CR coframe, Tanaka--Webster connection/curvature forms & holomorphic monomials -/

/-- Conjugate dual CR coframe 1-form `θ^{\bar 1} = √(κ/2) (ds - i ξ' dx - i η' dy)` on `ℂ³`. -/
def theta1BarForm (γ : GeneratingCurve) (s : ℝ) : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun v := ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
    (v.1 - Complex.I * (γ.q s : ℂ) * v.2.1 - Complex.I * (γ.p s : ℂ) * v.2.2)
  map_add' u v := by simp; ring
  map_smul' c v := by simp; ring
theorem theta1BarForm_def (γ : GeneratingCurve) (s : ℝ) :
    ⇑(theta1BarForm γ s) = fun v : ℂ × ℂ × ℂ ↦ ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
      (v.1 - Complex.I * (γ.q s : ℂ) * v.2.1 - Complex.I * (γ.p s : ℂ) * v.2.2) := by rfl
@[simp] theorem theta1BarForm_apply (γ : GeneratingCurve) (s : ℝ) (ds dx dy : ℂ) :
    theta1BarForm γ s (ds, dx, dy) = ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
      (ds - Complex.I * (γ.q s : ℂ) * dx - Complex.I * (γ.p s : ℂ) * dy) := by rfl
private lemma sqrt_half_kappa_mul_inv_two_kappa (γ : GeneratingCurve) (s : ℝ) :
    ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) * ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  have hk := γ.kappa_pos s; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
    show γ.kappa s / 2 * (2 * γ.kappa s)⁻¹ = (1 / 2 : ℝ) ^ 2 by field_simp [hk.ne'],
    Real.sqrt_sq (by norm_num)]; norm_num
theorem theta1BarForm_Z1 (γ : GeneratingCurve) (s : ℝ) : theta1BarForm γ s (Z1Vec γ s) = 0 := by
  have hpq : ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2) = 1 := by exact_mod_cast γ.unitSpeed_pq s
  rw [Z1Vec_apply, map_smul, theta1BarForm_apply, smul_eq_mul]
  linear_combination ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
    ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) *
    (((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2) * Complex.I_sq - hpq)
theorem theta1BarForm_Z1Bar (γ : GeneratingCurve) (s : ℝ) :
    theta1BarForm γ s (Z1BarVec γ s) = 1 := by
  have hpq : ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2) = 1 := by exact_mod_cast γ.unitSpeed_pq s
  have hsq := sqrt_half_kappa_mul_inv_two_kappa γ s
  rw [Z1BarVec_apply, map_smul, theta1BarForm_apply, smul_eq_mul]
  linear_combination 2 * hsq + ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
    ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) *
    (hpq - ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2) * Complex.I_sq)
theorem theta1BarForm_reeb (γ : GeneratingCurve) (s : ℝ) :
    theta1BarForm γ s (complexifyVec (reebVec γ s)) = 0 := by
  simp only [reebVec_apply, complexifyVec_apply, theta1BarForm_apply, Complex.ofReal_zero,
    Complex.ofReal_neg]; ring
/-- Exterior wedge product `α ∧ β` of two complex 1-forms on `ℂ³` as an alternating 2-form. -/
def wedge2Form (α β : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ) : (ℂ × ℂ × ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ where
  toFun v := α (v 0) * β (v 1) - α (v 1) * β (v 0)
  map_update_add' := by intro _ v i x y; fin_cases i <;> simp <;> ring
  map_update_smul' := by intro _ v i c x; fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' := by intro v i j hv hij; fin_cases i <;> fin_cases j <;> simp_all
theorem wedge2Form_def (α β : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ) :
    ⇑(wedge2Form α β) = fun v : Fin 2 → ℂ × ℂ × ℂ ↦ α (v 0) * β (v 1) - α (v 1) * β (v 0) := by
  rfl
@[simp] theorem wedge2Form_apply (α β : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ) (u v : ℂ × ℂ × ℂ) :
    wedge2Form α β ![u, v] = α u * β v - α v * β u := by rfl
private lemma alternating2_ext {ω₁ ω₂ : (ℂ × ℂ × ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ}
    (h : ∀ u v, ω₁ ![u, v] = ω₂ ![u, v]) : ω₁ = ω₂ := by
  ext v; rw [show v = ![v 0, v 1] from funext fun i ↦ by fin_cases i <;> rfl, h]
theorem dthetaForm_eq_I_smul_wedge (γ : GeneratingCurve) (s : ℝ) :
    dthetaForm γ s = Complex.I • wedge2Form (theta1Form γ s) (theta1BarForm γ s) := by
  refine alternating2_ext fun ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ ↦ ?_
  change dthetaForm γ s ![(u1, u2, u3), (v1, v2, v3)] =
    Complex.I * wedge2Form (theta1Form γ s) (theta1BarForm γ s) ![(u1, u2, u3), (v1, v2, v3)]
  simp only [dthetaForm_apply, wedge2Form_apply, theta1Form_apply, theta1BarForm_apply]
  have hsq : ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) ^ 2 = (γ.kappa s : ℂ) / 2 := by
    norm_cast; exact Real.sq_sqrt (by linarith [γ.kappa_pos s])
  linear_combination ((γ.q s : ℂ) * (u1 * v2 - v1 * u2) + (γ.p s : ℂ) * (u1 * v3 - v1 * u3)) *
    (2 * ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq - 2 * hsq)
/-- Contact 3-form `θ ∧ dθ` on `ℂ³` as an alternating 3-form. -/
def thetaWedgeDtheta (γ : GeneratingCurve) (s : ℝ) : (ℂ × ℂ × ℂ) [⋀^Fin 3]→ₗ[ℂ] ℂ where
  toFun v := thetaFormℂ γ s (v 0) * dthetaForm γ s ![v 1, v 2] -
    thetaFormℂ γ s (v 1) * dthetaForm γ s ![v 0, v 2] +
    thetaFormℂ γ s (v 2) * dthetaForm γ s ![v 0, v 1]
  map_update_add' := by
    intro _ v i x y
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl]
      simp only [Function.update_self, Function.update_of_ne h01.symm,
        Function.update_of_ne h02.symm, map_add, dthetaForm_apply, Prod.fst_add, Prod.snd_add]
      ring
    · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl]
      simp only [Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h12.symm, map_add, dthetaForm_apply, Prod.fst_add, Prod.snd_add]
      ring
    · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl]
      simp only [Function.update_self, Function.update_of_ne h02,
        Function.update_of_ne h12, map_add, dthetaForm_apply, Prod.fst_add, Prod.snd_add]
      ring
    · omega
  map_update_smul' := by
    intro _ v i r x
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl]
      simp only [Function.update_self, Function.update_of_ne h01.symm,
        Function.update_of_ne h02.symm, map_smul, smul_eq_mul, RingHom.id_apply, dthetaForm_apply,
        Prod.smul_fst, Prod.smul_snd]; ring
    · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl]
      simp only [Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h12.symm, map_smul, smul_eq_mul, RingHom.id_apply, dthetaForm_apply,
        Prod.smul_fst, Prod.smul_snd]; ring
    · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl]
      simp only [Function.update_self, Function.update_of_ne h02,
        Function.update_of_ne h12, map_smul, smul_eq_mul, RingHom.id_apply, dthetaForm_apply,
        Prod.smul_fst, Prod.smul_snd]; ring
    · omega
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _ | _, hj⟩
    · exact absurd (Fin.ext rfl) hij
    · have hv' : v 0 = v 1 := hv; rw [hv']; simp only [dthetaForm_apply]; ring
    · have hv' : v 0 = v 2 := hv; rw [hv']; simp only [dthetaForm_apply]; ring
    · omega
    · have hv' : v 1 = v 0 := hv; rw [hv']; simp only [dthetaForm_apply]; ring
    · exact absurd (Fin.ext rfl) hij
    · have hv' : v 1 = v 2 := hv; rw [hv']; simp only [dthetaForm_apply]; ring
    · omega
    · have hv' : v 2 = v 0 := hv; rw [hv']; simp only [dthetaForm_apply]; ring
    · have hv' : v 2 = v 1 := hv; rw [hv']; simp only [dthetaForm_apply]; ring
    · exact absurd (Fin.ext rfl) hij
    · omega
    all_goals omega
theorem thetaWedgeDtheta_def (γ : GeneratingCurve) (s : ℝ) :
    ⇑(thetaWedgeDtheta γ s) = fun v : Fin 3 → ℂ × ℂ × ℂ ↦
      thetaFormℂ γ s (v 0) * dthetaForm γ s ![v 1, v 2] -
        thetaFormℂ γ s (v 1) * dthetaForm γ s ![v 0, v 2] +
        thetaFormℂ γ s (v 2) * dthetaForm γ s ![v 0, v 1] := by rfl
@[simp] theorem thetaWedgeDtheta_apply (γ : GeneratingCurve) (s : ℝ) (u v w : ℂ × ℂ × ℂ) :
    thetaWedgeDtheta γ s ![u, v, w] = thetaFormℂ γ s u * dthetaForm γ s ![v, w] -
      thetaFormℂ γ s v * dthetaForm γ s ![u, w] +
      thetaFormℂ γ s w * dthetaForm γ s ![u, v] := by rfl
theorem thetaWedgeDtheta_eq_neg_kappa_det (γ : GeneratingCurve) (s : ℝ) (u v w : ℂ × ℂ × ℂ) :
    thetaWedgeDtheta γ s ![u, v, w] = -(γ.kappa s : ℂ) *
      (u.1 * (v.2.1 * w.2.2 - w.2.1 * v.2.2) - v.1 * (u.2.1 * w.2.2 - w.2.1 * u.2.2) +
        w.1 * (u.2.1 * v.2.2 - v.2.1 * u.2.2)) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩; rcases w with ⟨w1, w2, w3⟩
  rw [thetaWedgeDtheta_apply, thetaFormℂ_apply, thetaFormℂ_apply, thetaFormℂ_apply,
    dthetaForm_apply, dthetaForm_apply, dthetaForm_apply]
  have hpq : ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2) = 1 := by exact_mod_cast γ.unitSpeed_pq s
  linear_combination -(γ.kappa s : ℂ) *
    (u1 * (v2 * w3 - w2 * v3) - v1 * (u2 * w3 - w2 * u3) + w1 * (u2 * v3 - v2 * u3)) * hpq
theorem thetaWedgeDtheta_basis (γ : GeneratingCurve) (s : ℝ) :
    thetaWedgeDtheta γ s ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] = -(γ.kappa s : ℂ) ∧
      thetaWedgeDtheta γ s ![(1, 0, 0), (0, 0, 1), (0, 1, 0)] = (γ.kappa s : ℂ) ∧
      ‖thetaWedgeDtheta γ s ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]‖ = γ.kappa s := by
  have h1 : thetaWedgeDtheta γ s ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] = -(γ.kappa s : ℂ) := by
    rw [thetaWedgeDtheta_eq_neg_kappa_det]; ring
  refine ⟨h1, by rw [thetaWedgeDtheta_eq_neg_kappa_det]; ring, ?_⟩
  rw [h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg (γ.kappa_pos s).le]
theorem neg_I_mul_thetaWedgeDtheta_frame (γ : GeneratingCurve) (s : ℝ) :
    -Complex.I *
      thetaWedgeDtheta γ s ![complexifyVec (reebVec γ s), Z1Vec γ s, Z1BarVec γ s] = 1 := by
  rw [thetaWedgeDtheta_apply, thetaFormℂ_complexifyVec, thetaForm_reeb, thetaForm_Z1,
    thetaForm_Z1Bar]; simp only [Complex.ofReal_one, one_mul, zero_mul, sub_zero, add_zero]
  exact neg_I_mul_dtheta_Z1_Z1Bar γ s
/-- Tanaka--Webster connection 1-form `ω₁¹ = (κ' / √(8 κ³)) (θ¹ - θ^{\bar 1}) - i (κ / 2) θ`. -/
def omega11Form (γ : GeneratingCurve) (s : ℝ) : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ :=
  ((deriv γ.kappa s / Real.sqrt (8 * γ.kappa s ^ 3) : ℝ) : ℂ) •
    (theta1Form γ s - theta1BarForm γ s) - (Complex.I * (γ.kappa s : ℂ) / 2) • thetaFormℂ γ s
theorem omega11Form_def (γ : GeneratingCurve) (s : ℝ) :
    omega11Form γ s = ((deriv γ.kappa s / Real.sqrt (8 * γ.kappa s ^ 3) : ℝ) : ℂ) •
      (theta1Form γ s - theta1BarForm γ s) -
      (Complex.I * (γ.kappa s : ℂ) / 2) • thetaFormℂ γ s := by
  rfl
@[simp] theorem omega11Form_apply (γ : GeneratingCurve) (s : ℝ) (v : ℂ × ℂ × ℂ) :
    omega11Form γ s v = ((deriv γ.kappa s / Real.sqrt (8 * γ.kappa s ^ 3) : ℝ) : ℂ) *
      (theta1Form γ s v - theta1BarForm γ s v) -
      (Complex.I * (γ.kappa s : ℂ) / 2) * thetaFormℂ γ s v := by rfl
theorem omega11Form_Z1 (γ : GeneratingCurve) (s : ℝ) :
    omega11Form γ s (Z1Vec γ s) = -omegaBar11Z1 γ s := by
  rw [omega11Form_apply, theta1Form_Z1, theta1BarForm_Z1, thetaForm_Z1]
  change _ = -(-((deriv γ.kappa s / Real.sqrt (8 * γ.kappa s ^ 3) : ℝ) : ℂ)); ring
theorem omega11Form_Z1Bar (γ : GeneratingCurve) (s : ℝ) :
    omega11Form γ s (Z1BarVec γ s) = omegaBar11Z1 γ s := by
  rw [omega11Form_apply, theta1Form_Z1Bar, theta1BarForm_Z1Bar, thetaForm_Z1Bar]
  change _ = -((deriv γ.kappa s / Real.sqrt (8 * γ.kappa s ^ 3) : ℝ) : ℂ); ring
theorem omega11Form_reeb (γ : GeneratingCurve) (s : ℝ) :
    omega11Form γ s (complexifyVec (reebVec γ s)) = -Complex.I * (γ.kappa s : ℂ) / 2 := by
  rw [omega11Form_apply, theta1Form_reeb, theta1BarForm_reeb, thetaFormℂ_complexifyVec,
    thetaForm_reeb, Complex.ofReal_one]; ring
/-- Tanaka--Webster pseudohermitian torsion 1-form `τ¹ = (i κ / 2) θ^{\bar 1}` on `ℂ³`. -/
def tau1Form (γ : GeneratingCurve) (s : ℝ) : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ :=
  (Complex.I * (γ.kappa s : ℂ) / 2) • theta1BarForm γ s
theorem tau1Form_def (γ : GeneratingCurve) (s : ℝ) :
    tau1Form γ s = (Complex.I * (γ.kappa s : ℂ) / 2) • theta1BarForm γ s := by rfl
@[simp] theorem tau1Form_apply (γ : GeneratingCurve) (s : ℝ) (v : ℂ × ℂ × ℂ) :
    tau1Form γ s v = (Complex.I * (γ.kappa s : ℂ) / 2) * theta1BarForm γ s v := by rfl
/-- Exterior derivative `dθ¹` of the CR coframe 1-form `θ¹` as an alternating 2-form on `ℂ³`. -/
def dtheta1Form (γ : GeneratingCurve) (s : ℝ) : (ℂ × ℂ × ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  (deriv (fun t ↦ theta1Form γ t (0, 1, 0)) s) • wedge2Form (LinearMap.fst ℂ ℂ (ℂ × ℂ))
      ((LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ))) +
    (deriv (fun t ↦ theta1Form γ t (0, 0, 1)) s) • wedge2Form (LinearMap.fst ℂ ℂ (ℂ × ℂ))
      ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ)))
theorem dtheta1Form_def (γ : GeneratingCurve) (s : ℝ) : dtheta1Form γ s =
    (deriv (fun t ↦ theta1Form γ t (0, 1, 0)) s) • wedge2Form (LinearMap.fst ℂ ℂ (ℂ × ℂ))
        ((LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ))) +
      (deriv (fun t ↦ theta1Form γ t (0, 0, 1)) s) • wedge2Form (LinearMap.fst ℂ ℂ (ℂ × ℂ))
        ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ))) := by rfl
@[simp] theorem dtheta1Form_apply (γ : GeneratingCurve) (s : ℝ) (u v : ℂ × ℂ × ℂ) :
    dtheta1Form γ s ![u, v] =
      deriv (fun t ↦ theta1Form γ t (0, 1, 0)) s * (u.1 * v.2.1 - v.1 * u.2.1) +
        deriv (fun t ↦ theta1Form γ t (0, 0, 1)) s * (u.1 * v.2.2 - v.1 * u.2.2) := by rfl
private lemma hasDerivAt_theta1Form (γ : GeneratingCurve) (s : ℝ) (v : ℂ × ℂ × ℂ) :
    HasDerivAt (fun t ↦ theta1Form γ t v)
      (((deriv γ.kappa s / (4 * Real.sqrt (γ.kappa s / 2)) : ℝ) : ℂ) *
          (v.1 + Complex.I * (γ.q s : ℂ) * v.2.1 + Complex.I * (γ.p s : ℂ) * v.2.2) +
        ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
          (Complex.I * (-(γ.kappa s : ℂ) * (γ.p s : ℂ)) * v.2.1 +
            Complex.I * ((γ.kappa s : ℂ) * (γ.q s : ℂ)) * v.2.2)) s := by
  rcases v with ⟨v1, v2, v3⟩; have hk := γ.kappa_pos s
  have hsq := ((((γ.kappa_differentiable s).hasDerivAt.div_const 2).sqrt
    (by positivity)).congr_deriv (show deriv γ.kappa s / 2 / (2 * Real.sqrt (γ.kappa s / 2)) =
      deriv γ.kappa s / (4 * Real.sqrt (γ.kappa s / 2)) by ring)).ofReal_comp
  have hq : HasDerivAt (fun t ↦ Complex.I * (γ.q t : ℂ) * v2)
      (Complex.I * (-(γ.kappa s : ℂ) * (γ.p s : ℂ)) * v2) s := by
    have h := (((γ.q_differentiable s).hasDerivAt.ofReal_comp).const_mul Complex.I).mul_const v2
    rw [γ.frenet_q_eq s] at h; exact h.congr_deriv (by push_cast; ring)
  have hp : HasDerivAt (fun t ↦ Complex.I * (γ.p t : ℂ) * v3)
      (Complex.I * ((γ.kappa s : ℂ) * (γ.q s : ℂ)) * v3) s := by
    have h := (((γ.p_differentiable s).hasDerivAt.ofReal_comp).const_mul Complex.I).mul_const v3
    rw [γ.frenet_p_eq s] at h; exact h.congr_deriv (by push_cast; ring)
  rw [show (fun t ↦ theta1Form γ t (v1, v2, v3)) = _ from funext fun t ↦ theta1Form_apply γ t _ _ _]
  exact (hsq.mul (((hasDerivAt_const s v1).add hq).add hp)).congr_deriv
    (by dsimp only [Pi.add_apply]; ring)
/-- Cartan compatibility between `theta1Form` and `dtheta1Form` on constant vector fields. -/
theorem deriv_theta1Form_sub (γ : GeneratingCurve) (s : ℝ) (u v : ℂ × ℂ × ℂ) :
    u.1 * deriv (fun t ↦ theta1Form γ t v) s - v.1 * deriv (fun t ↦ theta1Form γ t u) s =
      dtheta1Form γ s ![u, v] := by
  rw [dtheta1Form_apply, (hasDerivAt_theta1Form γ s v).deriv, (hasDerivAt_theta1Form γ s u).deriv,
    (hasDerivAt_theta1Form γ s (0, 1, 0)).deriv, (hasDerivAt_theta1Form γ s (0, 0, 1)).deriv]; ring
private lemma sqrt_eight_kappa_cube (γ : GeneratingCurve) (s : ℝ) :
    Real.sqrt (8 * γ.kappa s ^ 3) = 4 * γ.kappa s * Real.sqrt (γ.kappa s / 2) := by
  have hk := γ.kappa_pos s; rw [show 8 * γ.kappa s ^ 3 = (4 * γ.kappa s) ^ 2 * (γ.kappa s / 2) by
    ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
/-- First Cartan structure equation `dθ¹ = θ¹ ∧ ω₁¹ + θ ∧ τ¹`. -/
theorem dtheta1Form_eq_cartan (γ : GeneratingCurve) (s : ℝ) :
    dtheta1Form γ s = wedge2Form (theta1Form γ s) (omega11Form γ s) +
      wedge2Form (thetaFormℂ γ s) (tau1Form γ s) := by
  refine alternating2_ext fun ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ ↦ ?_
  rw [← deriv_theta1Form_sub, (hasDerivAt_theta1Form γ s (v1, v2, v3)).deriv,
    (hasDerivAt_theta1Form γ s (u1, u2, u3)).deriv]
  change _ = wedge2Form (theta1Form γ s) (omega11Form γ s) ![(u1, u2, u3), (v1, v2, v3)] +
    wedge2Form (thetaFormℂ γ s) (tau1Form γ s) ![(u1, u2, u3), (v1, v2, v3)]
  simp only [wedge2Form_apply, omega11Form_apply, tau1Form_apply, theta1Form_apply,
    theta1BarForm_apply, thetaFormℂ_apply]
  have hk_ne : (γ.kappa s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (γ.kappa_ne_zero s)
  have hsq_ne : ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [γ.kappa_pos s])).ne'
  have hsq_val : ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) ^ 2 = (γ.kappa s : ℂ) / 2 := by
    norm_cast; exact Real.sq_sqrt (by linarith [γ.kappa_pos s])
  rw [sqrt_eight_kappa_cube]; push_cast; field_simp [hk_ne, hsq_ne]; rw [hsq_val]; ring
private lemma omega11Form_coord_eq (γ : GeneratingCurve) (s : ℝ) (v : ℂ × ℂ × ℂ) :
    omega11Form γ s v = (Complex.I / 2) *
      (((deriv (fun r ↦ Real.log (γ.kappa r)) s : ℝ) : ℂ) *
          ((γ.q s : ℂ) * v.2.1 + (γ.p s : ℂ) * v.2.2) -
        (γ.kappa s : ℂ) * ((γ.p s : ℂ) * v.2.1 - (γ.q s : ℂ) * v.2.2)) := by
  rcases v with ⟨v1, v2, v3⟩
  have hlog : deriv (fun r ↦ Real.log (γ.kappa r)) s = deriv γ.kappa s / γ.kappa s :=
    ((γ.kappa_differentiable s).hasDerivAt.log (γ.kappa_ne_zero s)).deriv
  have hk_ne : (γ.kappa s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (γ.kappa_ne_zero s)
  have hsq_ne : ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [γ.kappa_pos s])).ne'
  rw [omega11Form_apply, theta1Form_apply, theta1BarForm_apply, thetaFormℂ_apply,
    sqrt_eight_kappa_cube, hlog]; push_cast; field_simp [hk_ne, hsq_ne]; ring
/-- Exterior derivative `dω₁¹` of the Tanaka--Webster connection 1-form on `ℂ³`. -/
def domega11Form (γ : GeneratingCurve) (s : ℝ) : (ℂ × ℂ × ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  (deriv (fun t ↦ omega11Form γ t (0, 1, 0)) s) • wedge2Form (LinearMap.fst ℂ ℂ (ℂ × ℂ))
      ((LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ))) +
    (deriv (fun t ↦ omega11Form γ t (0, 0, 1)) s) • wedge2Form (LinearMap.fst ℂ ℂ (ℂ × ℂ))
      ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ)))
theorem domega11Form_def (γ : GeneratingCurve) (s : ℝ) : domega11Form γ s =
    (deriv (fun t ↦ omega11Form γ t (0, 1, 0)) s) • wedge2Form (LinearMap.fst ℂ ℂ (ℂ × ℂ))
        ((LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ))) +
      (deriv (fun t ↦ omega11Form γ t (0, 0, 1)) s) • wedge2Form (LinearMap.fst ℂ ℂ (ℂ × ℂ))
        ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ))) := by rfl
@[simp] theorem domega11Form_apply (γ : GeneratingCurve) (s : ℝ) (u v : ℂ × ℂ × ℂ) :
    domega11Form γ s ![u, v] =
      deriv (fun t ↦ omega11Form γ t (0, 1, 0)) s * (u.1 * v.2.1 - v.1 * u.2.1) +
        deriv (fun t ↦ omega11Form γ t (0, 0, 1)) s * (u.1 * v.2.2 - v.1 * u.2.2) := by rfl
private lemma hasDerivAt_omega11Form (γ : GeneratingCurve) (s : ℝ) (v : ℂ × ℂ × ℂ) :
    HasDerivAt (fun t ↦ omega11Form γ t v) ((Complex.I / 2) *
      ((((deriv (deriv (fun r ↦ Real.log (γ.kappa r))) s : ℝ) : ℂ) - (γ.kappa s : ℂ) ^ 2) *
          ((γ.q s : ℂ) * v.2.1 + (γ.p s : ℂ) * v.2.2) -
        2 * ((deriv γ.kappa s : ℝ) : ℂ) * ((γ.p s : ℂ) * v.2.1 - (γ.q s : ℂ) * v.2.2))) s := by
  rw [show (fun t ↦ omega11Form γ t v) = _ from funext fun t ↦ omega11Form_coord_eq γ t v]
  let L : ℝ → ℝ := fun r ↦ Real.log (γ.kappa r)
  have hdL : HasDerivAt (fun t ↦ ((deriv L t : ℝ) : ℂ)) ((deriv (deriv L) s : ℝ) : ℂ) s :=
    ((((γ.kappa_contDiff.log γ.kappa_ne_zero).deriv' (n := ∞)).differentiable (by simp)
      s).hasDerivAt).ofReal_comp
  have hdL_val : deriv L s = deriv γ.kappa s / γ.kappa s :=
    ((γ.kappa_differentiable s).hasDerivAt.log (γ.kappa_ne_zero s)).deriv
  have hqp1 : HasDerivAt (fun t ↦ (γ.q t : ℂ) * v.2.1 + (γ.p t : ℂ) * v.2.2)
      ((-(γ.kappa s : ℂ) * (γ.p s : ℂ)) * v.2.1 + ((γ.kappa s : ℂ) * (γ.q s : ℂ)) * v.2.2) s := by
    have hq := ((γ.q_differentiable s).hasDerivAt.ofReal_comp).mul_const v.2.1
    have hp := ((γ.p_differentiable s).hasDerivAt.ofReal_comp).mul_const v.2.2
    rw [γ.frenet_q_eq s] at hq; rw [γ.frenet_p_eq s] at hp
    exact (hq.add hp).congr_deriv (by push_cast; ring)
  have hqp2 : HasDerivAt (fun t ↦ (γ.p t : ℂ) * v.2.1 - (γ.q t : ℂ) * v.2.2)
      (((γ.kappa s : ℂ) * (γ.q s : ℂ)) * v.2.1 - (-(γ.kappa s : ℂ) * (γ.p s : ℂ)) * v.2.2) s := by
    have hp := ((γ.p_differentiable s).hasDerivAt.ofReal_comp).mul_const v.2.1
    have hq := ((γ.q_differentiable s).hasDerivAt.ofReal_comp).mul_const v.2.2
    rw [γ.frenet_p_eq s] at hp; rw [γ.frenet_q_eq s] at hq
    exact (hp.sub hq).congr_deriv (by push_cast; ring)
  refine (((hdL.mul hqp1).sub ((γ.kappa_differentiable s).hasDerivAt.ofReal_comp.mul
    hqp2)).const_mul (Complex.I / 2)).congr_deriv ?_
  have hk_ne : (γ.kappa s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (γ.kappa_ne_zero s)
  dsimp only [L] at hdL_val ⊢; rw [hdL_val]; push_cast; field_simp [hk_ne]; ring
/-- Cartan compatibility between `omega11Form` and `domega11Form` on constant vector fields. -/
theorem deriv_omega11Form_sub (γ : GeneratingCurve) (s : ℝ) (u v : ℂ × ℂ × ℂ) :
    u.1 * deriv (fun t ↦ omega11Form γ t v) s - v.1 * deriv (fun t ↦ omega11Form γ t u) s =
      domega11Form γ s ![u, v] := by
  rw [domega11Form_apply, (hasDerivAt_omega11Form γ s v).deriv,
    (hasDerivAt_omega11Form γ s u).deriv, (hasDerivAt_omega11Form γ s (0, 1, 0)).deriv,
    (hasDerivAt_omega11Form γ s (0, 0, 1)).deriv]; ring
/-- Tanaka--Webster curvature equation identifying the `θ¹ ∧ θ^{\bar 1}` coefficient of `dω₁¹`
with `websterScalarCurvature γ s`. -/
theorem domega11Form_eq_webster (γ : GeneratingCurve) (s : ℝ) :
    domega11Form γ s =
      (websterScalarCurvature γ s : ℂ) • wedge2Form (theta1Form γ s) (theta1BarForm γ s) -
        (Complex.I * ((deriv γ.kappa s : ℝ) : ℂ) / ((Real.sqrt (2 * γ.kappa s) : ℝ) : ℂ)) •
          (wedge2Form (theta1Form γ s) (thetaFormℂ γ s) +
            wedge2Form (theta1BarForm γ s) (thetaFormℂ γ s)) := by
  refine alternating2_ext fun ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ ↦ ?_
  rw [← deriv_omega11Form_sub, (hasDerivAt_omega11Form γ s (v1, v2, v3)).deriv,
    (hasDerivAt_omega11Form γ s (u1, u2, u3)).deriv]
  change _ = (websterScalarCurvature γ s : ℂ) *
      wedge2Form (theta1Form γ s) (theta1BarForm γ s) ![(u1, u2, u3), (v1, v2, v3)] -
    (Complex.I * ((deriv γ.kappa s : ℝ) : ℂ) / ((Real.sqrt (2 * γ.kappa s) : ℝ) : ℂ)) *
      (wedge2Form (theta1Form γ s) (thetaFormℂ γ s) ![(u1, u2, u3), (v1, v2, v3)] +
        wedge2Form (theta1BarForm γ s) (thetaFormℂ γ s) ![(u1, u2, u3), (v1, v2, v3)])
  simp only [wedge2Form_apply, theta1Form_apply, theta1BarForm_apply, thetaFormℂ_apply,
    websterScalarCurvature_def]
  have hk := γ.kappa_pos s; have hk_ne : (γ.kappa s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hsq2_eq : Real.sqrt (2 * γ.kappa s) = 2 * Real.sqrt (γ.kappa s / 2) := by
    rw [show 2 * γ.kappa s = 2 ^ 2 * (γ.kappa s / 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsq_ne : ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsq_val : ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) ^ 2 = (γ.kappa s : ℂ) / 2 := by
    norm_cast; exact Real.sq_sqrt (by linarith)
  rw [hsq2_eq]; push_cast; field_simp [hk_ne, hsq_ne]; rw [hsq_val]; ring
theorem domega11Form_Z1_Z1Bar (γ : GeneratingCurve) (s : ℝ) :
    domega11Form γ s ![Z1Vec γ s, Z1BarVec γ s] = (websterScalarCurvature γ s : ℂ) := by
  rw [domega11Form_eq_webster]
  change (websterScalarCurvature γ s : ℂ) *
      wedge2Form (theta1Form γ s) (theta1BarForm γ s) ![Z1Vec γ s, Z1BarVec γ s] -
    (Complex.I * ((deriv γ.kappa s : ℝ) : ℂ) / ((Real.sqrt (2 * γ.kappa s) : ℝ) : ℂ)) *
      (wedge2Form (theta1Form γ s) (thetaFormℂ γ s) ![Z1Vec γ s, Z1BarVec γ s] +
        wedge2Form (theta1BarForm γ s) (thetaFormℂ γ s) ![Z1Vec γ s, Z1BarVec γ s]) = _
  rw [wedge2Form_apply, wedge2Form_apply, wedge2Form_apply, theta1Form_Z1, theta1Form_Z1Bar,
    theta1BarForm_Z1, theta1BarForm_Z1Bar, thetaForm_Z1, thetaForm_Z1Bar]; ring
/-- Reeb differential operator `T u = η'(s) ∂_x u - ξ'(s) ∂_y u`. -/
def reebOp (γ : GeneratingCurve) (u : ℝ → ℝ → ℝ → ℂ) (s x y : ℝ) : ℂ :=
  (γ.p s : ℂ) * partialX u s x y - (γ.q s : ℂ) * partialY u s x y
theorem reebOp_def (γ : GeneratingCurve) (u : ℝ → ℝ → ℝ → ℂ) :
    reebOp γ u = fun s x y ↦ (γ.p s : ℂ) * partialX u s x y - (γ.q s : ℂ) * partialY u s x y := by
  rfl
@[simp] theorem reebOp_apply (γ : GeneratingCurve) (u : ℝ → ℝ → ℝ → ℂ) (s x y : ℝ) :
    reebOp γ u s x y = (γ.p s : ℂ) * partialX u s x y - (γ.q s : ℂ) * partialY u s x y := by rfl
/-- Coframe expansion `du = (Z₁ u) θ¹ + (Z_{\bar 1} u) θ^{\bar 1} + (T u) θ`. -/
theorem coframe_expansion_du (γ : GeneratingCurve) (u : ℝ → ℝ → ℝ → ℂ) (s x y : ℝ)
    (v : ℂ × ℂ × ℂ) :
    v.1 * partialS u s x y + v.2.1 * partialX u s x y + v.2.2 * partialY u s x y =
      Z1Op γ u s x y * theta1Form γ s v + Z1BarOp γ u s x y * theta1BarForm γ s v +
        reebOp γ u s x y * thetaFormℂ γ s v := by
  rcases v with ⟨v1, v2, v3⟩
  rw [reebOp_apply, theta1Form_apply, theta1BarForm_apply, thetaFormℂ_apply]
  change v1 * partialS u s x y + v2 * partialX u s x y + v3 * partialY u s x y =
    (((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) * (partialS u s x y -
        Complex.I * (γ.q s : ℂ) * partialX u s x y -
        Complex.I * (γ.p s : ℂ) * partialY u s x y)) * _ +
    (((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) * (partialS u s x y +
        Complex.I * (γ.q s : ℂ) * partialX u s x y +
        Complex.I * (γ.p s : ℂ) * partialY u s x y)) * _ + _
  rw [show ((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) = (((Real.sqrt (2 * γ.kappa s))⁻¹ : ℝ) : ℂ) by simp]
  have hprod : ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
      (((Real.sqrt (2 * γ.kappa s))⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    simpa using sqrt_half_kappa_mul_inv_two_kappa γ s
  have hpq : ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2) = 1 := by exact_mod_cast γ.unitSpeed_pq s
  linear_combination
    -2 * v1 * partialS u s x y * hprod - (v2 * partialX u s x y + v3 * partialY u s x y) * hpq +
      ((γ.q s : ℂ) * partialX u s x y + (γ.p s : ℂ) * partialY u s x y) *
        ((γ.q s : ℂ) * v2 + (γ.p s : ℂ) * v3) *
        (2 * ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
          (((Real.sqrt (2 * γ.kappa s))⁻¹ : ℝ) : ℂ) * Complex.I_sq - 2 * hprod)
/-- `Z₁` annihilates `(s, x, y) ↦ exp(ξ(s) - i x)`. -/
theorem Z1Op_exp_xi_sub_ix (γ : GeneratingCurve) (s x y : ℝ) :
    Z1Op γ (fun s' x' _ ↦ Complex.exp ((γ.xi s' : ℂ) - Complex.I * (x' : ℂ))) s x y = 0 := by
  let f : ℝ → ℝ → ℝ → ℂ := fun s' x' _ ↦ Complex.exp ((γ.xi s' : ℂ) - Complex.I * (x' : ℂ))
  have hs : partialS f s x y = Complex.exp ((γ.xi s : ℂ) - Complex.I * (x : ℂ)) * (γ.q s : ℂ) :=
    ((((γ.xi_differentiable s).hasDerivAt.ofReal_comp).sub_const _).cexp).deriv
  have hx : partialX f s x y = Complex.exp ((γ.xi s : ℂ) - Complex.I * (x : ℂ)) * (-Complex.I) :=
    (((hasDerivAt_const x (γ.xi s : ℂ)).sub
      ((hasDerivAt_id' x).ofReal_comp.const_mul Complex.I)).cexp.congr_deriv (by simp)).deriv
  change ((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) * (partialS f s x y -
    Complex.I * (γ.q s : ℂ) * partialX f s x y - Complex.I * (γ.p s : ℂ) * partialY f s x y) = 0
  rw [hs, hx, show partialY f s x y = 0 from deriv_const y _]; ring_nf; rw [Complex.I_sq]; ring
/-- `Z₁` annihilates `(s, x, y) ↦ exp(η(s) - i y)`. -/
theorem Z1Op_exp_eta_sub_iy (γ : GeneratingCurve) (s x y : ℝ) :
    Z1Op γ (fun s' _ y' ↦ Complex.exp ((γ.eta s' : ℂ) - Complex.I * (y' : ℂ))) s x y = 0 := by
  let f : ℝ → ℝ → ℝ → ℂ := fun s' _ y' ↦ Complex.exp ((γ.eta s' : ℂ) - Complex.I * (y' : ℂ))
  have hs : partialS f s x y = Complex.exp ((γ.eta s : ℂ) - Complex.I * (y : ℂ)) * (γ.p s : ℂ) :=
    ((((γ.eta_differentiable s).hasDerivAt.ofReal_comp).sub_const _).cexp).deriv
  have hy : partialY f s x y = Complex.exp ((γ.eta s : ℂ) - Complex.I * (y : ℂ)) * (-Complex.I) :=
    (((hasDerivAt_const y (γ.eta s : ℂ)).sub
      ((hasDerivAt_id' y).ofReal_comp.const_mul Complex.I)).cexp.congr_deriv (by simp)).deriv
  change ((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) * (partialS f s x y -
    Complex.I * (γ.q s : ℂ) * partialX f s x y - Complex.I * (γ.p s : ℂ) * partialY f s x y) = 0
  rw [hs, show partialX f s x y = 0 from deriv_const x _, hy]; ring_nf; rw [Complex.I_sq]; ring
/-- The Fourier mode built from `expW γ m l` equals the restriction to `M` of `z^m w^l`. -/
theorem fourierModeFun_expW_eq_monomial (γ : GeneratingCurve) (m l : ℤ) (s x y : ℝ) :
    fourierModeFun m l (expW γ m l).toFun s x y =
      (reinhardtParam γ s x y).1 ^ m * (reinhardtParam γ s x y).2 ^ l := by
  change (expW γ m l).toFun s *
    Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (l : ℂ) * (y : ℂ))) = _
  rw [expW_apply, reinhardtParam_apply, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring
/-- A smooth Fourier mode `v(s) e^{i(mx + ly)}` satisfies `Z_{\bar 1} u = 0` iff it is a constant
multiple of `z^m w^l` on `M`. -/
theorem Z1BarOp_fourierMode_eq_zero_iff (γ : GeneratingCurve) (m l : ℤ) (v : SmoothPeriodic1D γ) :
    (∀ s x y, Z1BarOp γ (fourierModeFun m l v.toFun) s x y = 0) ↔
      ∃ C : ℂ, ∀ s x y, fourierModeFun m l v.toFun s x y =
        C * ((reinhardtParam γ s x y).1 ^ m * (reinhardtParam γ s x y).2 ^ l) := by
  constructor
  · intro hz
    have hz_eq : Z1BarOp γ (fourierModeFun m l v.toFun) = fun _ _ _ ↦ 0 :=
      funext fun a ↦ funext fun b ↦ funext fun c ↦ hz a b c
    have hkl (s x y : ℝ) : kohnLaplacian γ (fourierModeFun m l v.toFun) s x y = 0 := by
      change -(Z1Op γ (Z1BarOp γ (fourierModeFun m l v.toFun)) s x y -
        omegaBar11Z1 γ s * Z1BarOp γ (fourierModeFun m l v.toFun) s x y) = 0
      rw [hz_eq]
      change -(((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) * (deriv (fun _ ↦ (0 : ℂ)) s -
        Complex.I * (γ.q s : ℂ) * deriv (fun _ ↦ (0 : ℂ)) x -
        Complex.I * (γ.p s : ℂ) * deriv (fun _ ↦ (0 : ℂ)) y) - omegaBar11Z1 γ s * 0) = 0
      simp [deriv_const]
    obtain ⟨C, hC⟩ := (kohnLaplacian_fourierMode_eq_zero_iff γ m l v).mp hkl
    refine ⟨C, fun s x y ↦ ?_⟩; rw [← fourierModeFun_expW_eq_monomial]
    change v.toFun s * _ = C * ((expW γ m l).toFun s * _); rw [hC s, expW_apply]; ring
  · rintro ⟨C, hC⟩
    have hv (s : ℝ) : v.toFun s = C * Real.exp ((l : ℝ) * γ.eta s + (m : ℝ) * γ.xi s) := by
      have h0 := hC s 0 0; rw [← fourierModeFun_expW_eq_monomial] at h0
      change v.toFun s * Complex.exp (Complex.I * ((m : ℂ) * ((0 : ℝ) : ℂ) +
        (l : ℂ) * ((0 : ℝ) : ℂ))) = C * ((expW γ m l).toFun s *
        Complex.exp (Complex.I * ((m : ℂ) * ((0 : ℝ) : ℂ) + (l : ℂ) * ((0 : ℝ) : ℂ)))) at h0
      simpa [expW_apply] using h0
    intro s x y
    have hderiv : deriv v.toFun s = (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * v.toFun s := by
      rw [show v.toFun = fun t ↦ C * (Real.exp ((l : ℝ) * γ.eta t + (m : ℝ) * γ.xi t) : ℂ) from
        funext hv]
      exact (((((γ.eta_differentiable s).hasDerivAt.const_mul (l : ℝ)).add
        ((γ.xi_differentiable s).hasDerivAt.const_mul (m : ℝ))).exp.ofReal_comp.const_mul
        C).congr_deriv (by
          dsimp only [Pi.add_apply]; rw [← γ.p_apply s, ← γ.q_apply s]; push_cast; ring)).deriv
    rw [Z1BarOp_fourierMode γ m l v.toFun (v.differentiable s) x y, hderiv, sub_self,
      mul_zero, zero_mul]
private lemma zero_lift_mparam (γ : GeneratingCurve) (p : MParam γ) :
    (0 : SmoothPeriodicM γ).lift p = 0 := by
  rcases p with ⟨s0, x0, y0⟩
  induction s0 using QuotientAddGroup.induction_on with | H _ =>
  induction x0 using QuotientAddGroup.induction_on with | H _ =>
  induction y0 using QuotientAddGroup.induction_on with | H _ => rfl
/-- Global CR characterization of the kernel of `□_b` on smooth periodic functions on `M`:
`u.kohnLaplacian γ = 0 ↔ u.z1Bar γ = 0`. -/
theorem kohnLaplacian_eq_zero_iff_z1Bar_eq_zero {γ : GeneratingCurve} (u : SmoothPeriodicM γ) :
    u.kohnLaplacian γ = 0 ↔ u.z1Bar γ = 0 := by
  constructor
  · intro hkl; have hIBP := integral_kohnLaplacian_mul_star γ u u
    have hkl_zero (p : MParam γ) : kohnLaplacianLift γ u p = 0 := by
      change (u.kohnLaplacian γ).lift p = 0; rw [hkl]; exact zero_lift_mparam γ p
    simp only [hkl_zero, zero_mul, integral_zero] at hIBP
    have hzb_cont := continuous_Z1BarOpLift γ u
    have hint : Integrable (fun p : MParam γ ↦
        Z1BarOpLift γ u p * starRingEnd ℂ (Z1BarOpLift γ u p)) (volumeMeasureM γ) :=
      (hzb_cont.mul (Complex.continuous_conj.comp
        hzb_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hre0 : ∫ p : MParam γ, Complex.normSq (Z1BarOpLift γ u p) ∂volumeMeasureM γ = 0 := by
      have hre := congrArg RCLike.re hIBP.symm
      rw [← integral_re hint] at hre; simpa [Complex.mul_conj] using hre
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Complex.normSq_nonneg _)
      ((Complex.continuous_normSq.comp hzb_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hre0
    refine SmoothPeriodicM.toLp_injective (Lp.ext ?_)
    filter_upwards [(u.z1Bar γ).coeFn_toLp, (0 : SmoothPeriodicM γ).coeFn_toLp, hae] with p h1 h2 h3
    rw [h1, h2, zero_lift_mparam]; exact Complex.normSq_eq_zero.mp h3
  · intro hzb
    have hdS0 : (0 : SmoothPeriodicM γ).dS = 0 := by ext s x y; exact deriv_const s (0 : ℂ)
    have hdX0 : (0 : SmoothPeriodicM γ).dX = 0 := by ext s x y; exact deriv_const x (0 : ℂ)
    have hdY0 : (0 : SmoothPeriodicM γ).dY = 0 := by ext s x y; exact deriv_const y (0 : ℂ)
    change -(cInvSqrt2K γ * ((u.z1Bar γ).dS - cQ γ * ((u.z1Bar γ).dX) - cP γ * (u.z1Bar γ).dY) -
      cOmega11 γ * u.z1Bar γ) = 0
    rw [hzb, hdS0, hdX0, hdY0]; ext s x y
    simp only [SmoothPeriodicM.toFun_neg, SmoothPeriodicM.toFun_sub, SmoothPeriodicM.toFun_mul]
    change -(_ * ((0 : ℂ) - _ * (0 : ℂ) - _ * (0 : ℂ)) - _ * (0 : ℂ)) = (0 : ℂ); ring

/-! ### Part 3: Essential self-adjointness of `□_b` and orthonormal smooth eigenbasis -/

private lemma eq_zero_of_forall_inner_smooth_eq_zero {γ : GeneratingCurve} {g : L2M γ}
    (hg : ∀ φ : SmoothPeriodicM γ, ⟪g, φ.toLp⟫_ℂ = 0) : g = 0 := by
  have htop := Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_smoothPeriodicMSubmodule γ)
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff] at htop
  refine htop g ((Submodule.mem_orthogonal _ _).mpr ?_)
  rintro _ ⟨φ, rfl⟩; rw [inner_eq_zero_symm]; exact hg φ
private lemma kohnLaplacian_smooth_add (γ : GeneratingCurve) (u v : SmoothPeriodicM γ) :
    (u + v).kohnLaplacian γ = u.kohnLaplacian γ + v.kohnLaplacian γ :=
  SmoothPeriodicM.toLp_injective <| sub_eq_zero.mp <|
    eq_zero_of_forall_inner_smooth_eq_zero fun φ ↦ by
      rw [SmoothPeriodicM.toLp_add, inner_sub_left, inner_add_left, inner_kohnLaplacian_symm,
        inner_kohnLaplacian_symm, inner_kohnLaplacian_symm, SmoothPeriodicM.toLp_add,
        inner_add_left, sub_self]
private lemma kohnLaplacian_smooth_smul (γ : GeneratingCurve) (c : ℂ) (u : SmoothPeriodicM γ) :
    (c • u).kohnLaplacian γ = c • u.kohnLaplacian γ :=
  SmoothPeriodicM.toLp_injective <| sub_eq_zero.mp <|
    eq_zero_of_forall_inner_smooth_eq_zero fun φ ↦ by
      rw [SmoothPeriodicM.toLp_smul, inner_sub_left, inner_smul_left, inner_kohnLaplacian_symm,
        inner_kohnLaplacian_symm, SmoothPeriodicM.toLp_smul, inner_smul_left, sub_self]
/-- Minimal Kohn Laplacian `□_b` defined on `smoothPeriodicMSubmodule γ ⊂ L²(M, dV)`. -/
def kohnLaplacianMinOp (γ : GeneratingCurve) : L2M γ →ₗ.[ℂ] L2M γ where
  domain := smoothPeriodicMSubmodule γ
  toFun :=
    let e :=
      LinearEquiv.ofInjective (SmoothPeriodicM.toLpLinearMap γ) SmoothPeriodicM.toLp_injective
    let K : SmoothPeriodicM γ →ₗ[ℂ] SmoothPeriodicM γ :=
      { toFun := fun u ↦ u.kohnLaplacian γ
        map_add' := kohnLaplacian_smooth_add γ, map_smul' := kohnLaplacian_smooth_smul γ }
    (SmoothPeriodicM.toLpLinearMap γ).comp (K.comp e.symm.toLinearMap)
@[simp] theorem kohnLaplacianMinOp_domain (γ : GeneratingCurve) :
    (kohnLaplacianMinOp γ).domain = smoothPeriodicMSubmodule γ := by rfl
theorem kohnLaplacianMinOp_apply_toLp (γ : GeneratingCurve) (u : SmoothPeriodicM γ)
    (hu : u.toLp ∈ (kohnLaplacianMinOp γ).domain) :
    kohnLaplacianMinOp γ ⟨u.toLp, hu⟩ = (u.kohnLaplacian γ).toLp := by
  let e := LinearEquiv.ofInjective (SmoothPeriodicM.toLpLinearMap γ) SmoothPeriodicM.toLp_injective
  have heq : e.symm ⟨u.toLp, hu⟩ = u := e.symm_apply_apply u
  change (SmoothPeriodicM.toLpLinearMap γ) ((e.symm ⟨u.toLp, hu⟩).kohnLaplacian γ) = _
  rw [heq]; rfl
/-- Closed Kohn Laplacian `□_b` on `L²(M, dV)`, defined as the closure of `kohnLaplacianMinOp γ`. -/
def kohnLaplacianOp (γ : GeneratingCurve) : L2M γ →ₗ.[ℂ] L2M γ := (kohnLaplacianMinOp γ).closure
theorem kohnLaplacianOp_def (γ : GeneratingCurve) :
    kohnLaplacianOp γ = (kohnLaplacianMinOp γ).closure := by rfl
theorem kohnLaplacianOp_apply_toLp (γ : GeneratingCurve) (u : SmoothPeriodicM γ) :
    ∃ hu : u.toLp ∈ (kohnLaplacianOp γ).domain,
      kohnLaplacianOp γ ⟨u.toLp, hu⟩ = (u.kohnLaplacian γ).toLp := by
  have hu_min : u.toLp ∈ (kohnLaplacianMinOp γ).domain := ⟨u, rfl⟩
  have hu : u.toLp ∈ (kohnLaplacianOp γ).domain := (kohnLaplacianMinOp γ).le_closure.1 hu_min
  refine ⟨hu, ?_⟩; change (kohnLaplacianMinOp γ).closure ⟨u.toLp, hu⟩ = _
  rw [← (kohnLaplacianMinOp γ).le_closure.2 (x := ⟨u.toLp, hu_min⟩) (y := ⟨u.toLp, hu⟩) rfl,
    kohnLaplacianMinOp_apply_toLp]
theorem kohnLaplacianMinOp_isFormalAdjoint (γ : GeneratingCurve) :
    (kohnLaplacianMinOp γ).IsFormalAdjoint (kohnLaplacianMinOp γ) := by
  rintro ⟨x, ⟨u, hux⟩⟩ ⟨y, ⟨v, hvy⟩⟩
  change u.toLp = x at hux; change v.toLp = y at hvy; subst hux; subst hvy
  have hu : u.toLp ∈ (kohnLaplacianMinOp γ).domain := ⟨u, rfl⟩
  have hv : v.toLp ∈ (kohnLaplacianMinOp γ).domain := ⟨v, rfl⟩
  change ⟪kohnLaplacianMinOp γ ⟨u.toLp, hu⟩, v.toLp⟫_ℂ =
    ⟪u.toLp, kohnLaplacianMinOp γ ⟨v.toLp, hv⟩⟫_ℂ
  rw [kohnLaplacianMinOp_apply_toLp, kohnLaplacianMinOp_apply_toLp]
  exact inner_kohnLaplacian_symm γ u v
theorem kohnLaplacianOp_isFormalAdjoint (γ : GeneratingCurve) :
    (kohnLaplacianOp γ).IsFormalAdjoint (kohnLaplacianOp γ) :=
  (kohnLaplacianMinOp_isFormalAdjoint γ).closure
theorem kohnLaplacianMinOp_isNonnegative (γ : GeneratingCurve) :
    (kohnLaplacianMinOp γ).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; rintro ⟨x, ⟨u, hux⟩⟩; change u.toLp = x at hux; subst hux
  have hu : u.toLp ∈ (kohnLaplacianMinOp γ).domain := ⟨u, rfl⟩
  change 0 ≤ RCLike.re ⟪u.toLp, kohnLaplacianMinOp γ ⟨u.toLp, hu⟩⟫_ℂ
  rw [kohnLaplacianMinOp_apply_toLp, RCLike.re_to_complex, ← inner_conj_symm u.toLp]
  simpa only [Complex.conj_re] using kohnLaplacian_nonneg γ u
theorem kohnLaplacianOp_isNonnegative (γ : GeneratingCurve) :
    (kohnLaplacianOp γ).IsNonnegative := (kohnLaplacianMinOp_isNonnegative γ).closure
private lemma exists_smooth_mode_toLp (γ : GeneratingCurve) (w : SmoothPeriodic1D γ) (m l : ℤ) :
    ∃ φ : SmoothPeriodicM γ, φ.toLp = modeEmbed γ m l w.toLp ∧
      (φ.kohnLaplacian γ).toLp = modeEmbed γ m l (w.modeSchrodinger γ m l).toLp :=
  ⟨(2 * Real.pi : ℂ)⁻¹ • SmoothPeriodicM.mode γ w m l,
    by rw [SmoothPeriodicM.toLp_smul, modeEmbed_toLp],
    by rw [kohnLaplacian_smooth_smul, SmoothPeriodicM.toLp_smul, kohnLaplacian_mode_toLp, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
        one_smul]⟩
private lemma kohnLaplacianOp_modeEmbed_pair (γ : GeneratingCurve) (m l : ℤ)
    {v : L2CircleKappa γ} (hv : v ∈ (modeSchrodingerOp γ m l).domain) :
    (modeEmbed γ m l v, modeEmbed γ m l (modeSchrodingerOp γ m l ⟨v, hv⟩)) ∈
      (kohnLaplacianOp γ).graph := by
  have hc1 :=
    (modeSchrodingerMinOp_isFormalAdjoint γ m l).isClosable (dense_smoothPeriodic1DSubmodule γ)
  have hcM := (kohnLaplacianMinOp_isFormalAdjoint γ).isClosable (dense_smoothPeriodicMSubmodule γ)
  have hmem1 : (v, modeSchrodingerOp γ m l ⟨v, hv⟩) ∈
      closure ((modeSchrodingerMinOp γ m l).graph : Set (L2CircleKappa γ × L2CircleKappa γ)) := by
    have h0 : (v, modeSchrodingerOp γ m l ⟨v, hv⟩) ∈
        (modeSchrodingerMinOp γ m l).closure.graph := (modeSchrodingerOp γ m l).mem_graph ⟨v, hv⟩
    rwa [← hc1.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] at h0
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hmem1
  have hcont : Continuous (fun p : L2CircleKappa γ × L2CircleKappa γ ↦
      (modeEmbed γ m l p.1, modeEmbed γ m l p.2)) :=
    ((modeEmbed γ m l).continuous.comp continuous_fst).prodMk
      ((modeEmbed γ m l).continuous.comp continuous_snd)
  have hmemM : (modeEmbed γ m l v, modeEmbed γ m l (modeSchrodingerOp γ m l ⟨v, hv⟩)) ∈
      ((kohnLaplacianMinOp γ).graph).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto ((hcont.tendsto _).comp hseq_tend)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    obtain ⟨⟨x, ⟨w, hwx⟩⟩, hx1, hx2⟩ := (modeSchrodingerMinOp γ m l).mem_graph_iff.mp (hseq_mem k)
    change w.toLp = x at hwx; dsimp only [Function.comp_apply]; rw [← hx1, ← hx2]; subst hwx
    have hw : w.toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨w, rfl⟩
    change (modeEmbed γ m l w.toLp, modeEmbed γ m l (modeSchrodingerMinOp γ m l ⟨w.toLp, hw⟩)) ∈ _
    rw [modeSchrodingerMinOp_apply_toLp]
    obtain ⟨φ, hφ_lp, hφ_kl⟩ := exists_smooth_mode_toLp γ w m l; rw [← hφ_lp, ← hφ_kl]
    exact (kohnLaplacianMinOp γ).mem_graph_iff.mpr
      ⟨⟨φ.toLp, ⟨φ, rfl⟩⟩, rfl, kohnLaplacianMinOp_apply_toLp γ φ ⟨φ, rfl⟩⟩
  rwa [hcM.graph_closure_eq_closure_graph] at hmemM
/-- Mode domain inclusion: `modeEmbed γ m l` maps `domain (modeSchrodingerOp γ m l)` into
`domain (kohnLaplacianOp γ)`. -/
theorem modeEmbed_mem_kohnLaplacianOp_domain (γ : GeneratingCurve) (m l : ℤ)
    {v : L2CircleKappa γ} (hv : v ∈ (modeSchrodingerOp γ m l).domain) :
    modeEmbed γ m l v ∈ (kohnLaplacianOp γ).domain := by
  obtain ⟨z, hz1, -⟩ :=
    (kohnLaplacianOp γ).mem_graph_iff.mp (kohnLaplacianOp_modeEmbed_pair γ m l hv)
  dsimp only at hz1; rw [← hz1]; exact z.2
/-- Intertwining of `kohnLaplacianOp γ` and `modeSchrodingerOp γ m l` along `modeEmbed γ m l`. -/
theorem kohnLaplacianOp_modeEmbed (γ : GeneratingCurve) (m l : ℤ)
    {v : L2CircleKappa γ} (hv : v ∈ (modeSchrodingerOp γ m l).domain) :
    kohnLaplacianOp γ ⟨modeEmbed γ m l v, modeEmbed_mem_kohnLaplacianOp_domain γ m l hv⟩ =
      modeEmbed γ m l (modeSchrodingerOp γ m l ⟨v, hv⟩) := by
  obtain ⟨z, hz1, hz2⟩ :=
    (kohnLaplacianOp γ).mem_graph_iff.mp (kohnLaplacianOp_modeEmbed_pair γ m l hv)
  rw [show (⟨modeEmbed γ m l v, modeEmbed_mem_kohnLaplacianOp_domain γ m l hv⟩ :
    (kohnLaplacianOp γ).domain) = z from Subtype.ext hz1.symm, hz2]
/-- Reed--Simon deficiency injectivity for `□_b`: any `f ∈ L²(M, dV)` orthogonal to
`(c - □_b) φ` for all `φ : SmoothPeriodicM γ` with `c.im ≠ 0` vanishes identically. -/
theorem eq_zero_of_inner_smul_sub_kohnLaplacian_eq_zero (γ : GeneratingCurve) {c : ℂ}
    (hc : c.im ≠ 0) {f : L2M γ}
    (hf : ∀ φ : SmoothPeriodicM γ, ⟪f, c • φ.toLp - (φ.kohnLaplacian γ).toLp⟫_ℂ = 0) :
    f = 0 := by
  have hproj0 (m l : ℤ) : fourierModeProj γ m l f = 0 := by
    have hinner1D (x : (modeSchrodingerMinOp γ m l).domain) :
        ⟪fourierModeProj γ m l f,
          c • (x : L2CircleKappa γ) - modeSchrodingerMinOp γ m l x⟫_ℂ = 0 := by
      rcases x with ⟨x, ⟨v, hvx⟩⟩; change v.toLp = x at hvx; subst hvx
      have hv : v.toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨v, rfl⟩
      change ⟪(modeEmbed γ m l).toContinuousLinearMap.adjoint f,
        c • v.toLp - modeSchrodingerMinOp γ m l ⟨v.toLp, hv⟩⟫_ℂ = 0
      rw [modeSchrodingerMinOp_apply_toLp]
      obtain ⟨φ, hφ_lp, hφ_kl⟩ := exists_smooth_mode_toLp γ v m l
      rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
        map_sub, map_smul, ← hφ_lp, ← hφ_kl]; exact hf φ
    obtain ⟨_, hadj⟩ := LinearPMap.exists_adjoint_apply_eq_of_inner_smul_sub_eq_zero
      (dense_smoothPeriodic1DSubmodule γ) hinner1D
    have hsa_adj := (isEssentiallySelfAdjoint_modeSchrodingerMinOp γ m l).isSelfAdjoint_adjoint
    have him_conj : RCLike.im (starRingEnd ℂ c) ≠ 0 := by
      change (starRingEnd ℂ c).im ≠ 0; rw [Complex.conj_im]; exact neg_ne_zero.mpr hc
    exact hsa_adj.isFormalAdjoint.eq_zero_of_apply_eq_smul him_conj hadj
  have htop := iSup_modeSubspace_closure_eq_top γ
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff] at htop
  refine htop f ?_; rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  rintro ⟨m, l⟩; rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
  change ⟪(modeEmbed γ m l).toContinuousLinearMap v, f⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪v, fourierModeProj γ m l f⟫_ℂ = 0; rw [hproj0 m l, inner_zero_right]
private lemma surjective_smul_sub_kohnLaplacianOp (γ : GeneratingCurve) {c : ℂ} (hc : c.im ≠ 0) :
    Surjective (fun x : (kohnLaplacianOp γ).domain ↦ c • (x : L2M γ) - kohnLaplacianOp γ x) := by
  let A := kohnLaplacianOp γ
  have hcM := (kohnLaplacianMinOp_isFormalAdjoint γ).isClosable (dense_smoothPeriodicMSubmodule γ)
  let S : Submodule ℂ (L2M γ) := LinearMap.range (c • A.domain.subtype - A.toFun)
  have hS_closed : IsClosed (S : Set (L2M γ)) :=
    (kohnLaplacianOp_isFormalAdjoint γ).isClosed_range_smul_sub hcM.closure_isClosed hc
  have hS_orth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    refine eq_zero_of_inner_smul_sub_kohnLaplacian_eq_zero γ hc fun φ ↦ ?_
    obtain ⟨hφ, hφ_eq⟩ := kohnLaplacianOp_apply_toLp γ φ
    have hmem : c • φ.toLp - (φ.kohnLaplacian γ).toLp ∈ S :=
      ⟨⟨φ.toLp, hφ⟩, by change c • φ.toLp - A ⟨φ.toLp, hφ⟩ = _; rw [hφ_eq]⟩
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal S f).mp hf _ hmem)
  have hS_top : S = ⊤ := hS_closed.submodule_topologicalClosure_eq ▸
    Submodule.topologicalClosure_eq_top_iff.mpr hS_orth
  intro y; have hy : y ∈ S := by rw [hS_top]; trivial
  exact hy
theorem kohnLaplacianMinOp_closure_eq_adjoint (γ : GeneratingCurve) :
    (kohnLaplacianMinOp γ).closure = (kohnLaplacianMinOp γ)† := by
  let A := kohnLaplacianOp γ
  have hdense : Dense ((kohnLaplacianMinOp γ).domain : Set (L2M γ)) :=
    dense_smoothPeriodicMSubmodule γ
  have hc : (kohnLaplacianMinOp γ).IsClosable :=
    (kohnLaplacianMinOp_isFormalAdjoint γ).isClosable hdense
  have hdense_A : Dense (A.domain : Set (L2M γ)) :=
    LinearPMap.dense_closure_domain hdense
  have hle : A ≤ A† := (kohnLaplacianOp_isFormalAdjoint γ).le_adjoint hdense_A
  rw [← hc.adjoint_closure hdense]
  refine le_antisymm hle ⟨fun f hf ↦ ?_, fun x y hxy ↦ (hle.2 hxy.symm).symm⟩
  change f ∈ A†.domain at hf
  obtain ⟨x, hx⟩ := surjective_smul_sub_kohnLaplacianOp γ (c := Complex.I) (by simp)
    (Complex.I • f - A† ⟨f, hf⟩)
  have hx' : Complex.I • (x : L2M γ) - A x = Complex.I • f - A† ⟨f, hf⟩ := hx
  have hx_adj : (x : L2M γ) ∈ A†.domain := hle.1 x.2
  have hAx_adj : A† ⟨(x : L2M γ), hx_adj⟩ = A x := (hle.2 rfl).symm
  let w : L2M γ := f - (x : L2M γ)
  have hw_dom : w ∈ A†.domain := A†.domain.sub_mem hf hx_adj
  have hw_eig : A† ⟨w, hw_dom⟩ = Complex.I • w := by
    have hsub : (⟨w, hw_dom⟩ : A†.domain) = ⟨f, hf⟩ - ⟨(x : L2M γ), hx_adj⟩ := rfl
    have hmap : A† (⟨f, hf⟩ - ⟨(x : L2M γ), hx_adj⟩) = A† ⟨f, hf⟩ - A† ⟨(x : L2M γ), hx_adj⟩ :=
      A†.toFun.map_sub _ _
    rw [hsub, hmap, hAx_adj]
    dsimp only [w]
    rw [smul_sub]
    calc A† ⟨f, hf⟩ - A x
        = Complex.I • f - (Complex.I • f - A† ⟨f, hf⟩) - A x := by abel
      _ = Complex.I • f - (Complex.I • (x : L2M γ) - A x) - A x := by rw [← hx']
      _ = Complex.I • f - Complex.I • (x : L2M γ) := by abel
  have hw_zero : w = 0 := by
    refine eq_zero_of_inner_smul_sub_kohnLaplacian_eq_zero γ (c := -Complex.I) (by simp) fun φ ↦ ?_
    obtain ⟨hφ, hφ_eq⟩ := kohnLaplacianOp_apply_toLp γ φ
    have hadj := LinearPMap.adjoint_isFormalAdjoint hdense_A ⟨w, hw_dom⟩ ⟨φ.toLp, hφ⟩
    change ⟪A† ⟨w, hw_dom⟩, φ.toLp⟫_ℂ = ⟪w, A ⟨φ.toLp, hφ⟩⟫_ℂ at hadj
    rw [hw_eig, hφ_eq, inner_smul_left, Complex.conj_I] at hadj
    rw [inner_sub_right, inner_smul_right, ← hadj, sub_self]
  exact (sub_eq_zero.mp hw_zero) ▸ x.2
/-- Essential self-adjointness of `□_b` initially defined on `C^∞(M) ⊂ L²(M, dV)`. -/
theorem isEssentiallySelfAdjoint_kohnLaplacianMinOp (γ : GeneratingCurve) :
    (kohnLaplacianMinOp γ).IsEssentiallySelfAdjoint :=
  (LinearPMap.isEssentiallySelfAdjoint_iff_closure_eq_adjoint
    (by simpa [kohnLaplacianMinOp] using dense_smoothPeriodicMSubmodule γ)
    (kohnLaplacianMinOp_isFormalAdjoint γ)).mpr
    (kohnLaplacianMinOp_closure_eq_adjoint γ)
/-- The closed Kohn Laplacian `kohnLaplacianOp γ` is self-adjoint on `L²(M, dV)`. -/
theorem isSelfAdjoint_kohnLaplacianOp (γ : GeneratingCurve) :
    IsSelfAdjoint (kohnLaplacianOp γ) :=
  (isEssentiallySelfAdjoint_kohnLaplacianMinOp γ).isSelfAdjoint_closure
/-- Smooth normalized eigenfunction `(2π)⁻¹ ψ^{m,l}_n(s) e^{i(mx + ly)}` of `□_b` on `M`. -/
def kohnEigfun (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) : SmoothPeriodicM γ :=
  (2 * Real.pi : ℂ)⁻¹ • SmoothPeriodicM.mode γ (modeSchrodingerEigfun γ m l n) m l
theorem kohnEigfun_def (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) : kohnEigfun γ m l n =
    (2 * Real.pi : ℂ)⁻¹ • SmoothPeriodicM.mode γ (modeSchrodingerEigfun γ m l n) m l := by rfl
@[simp] theorem kohnEigfun_toFun (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) (s x y : ℝ) :
    (kohnEigfun γ m l n).toFun s x y =
      (2 * Real.pi : ℂ)⁻¹ * fourierModeFun m l (modeSchrodingerEigfun γ m l n).toFun s x y := by rfl
theorem kohnEigfun_kohnLaplacian (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    (kohnEigfun γ m l n).kohnLaplacian γ =
      (modeSchrodingerEigval γ m l n : ℂ) • kohnEigfun γ m l n :=
  SmoothPeriodicM.toLp_injective <| by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [kohnEigfun_def, kohnLaplacian_smooth_smul, SmoothPeriodicM.toLp_smul,
      kohnLaplacian_mode_toLp, modeSchrodingerEigfun_modeSchrodinger_smul,
      SmoothPeriodic1D.toLp_smul, map_smul, modeEmbed_toLp, SmoothPeriodicM.toLp_smul,
      SmoothPeriodicM.toLp_smul]
    simp only [smul_smul]; congr 1
    linear_combination
      (modeSchrodingerEigval γ m l n : ℂ) * (2 * Real.pi : ℂ)⁻¹ * inv_mul_cancel₀ hpi
private lemma orthonormal_kohnBasisFun (γ : GeneratingCurve) :
    Orthonormal ℂ (fun p : ℤ × ℤ × ℕ ↦
      modeEmbed γ p.1 p.2.1 (modeSchrodingerHilbertBasis γ p.1 p.2.1 p.2.2)) := by
  rw [orthonormal_iff_ite]; rintro ⟨m₁, l₁, n₁⟩ ⟨m₂, l₂, n₂⟩
  by_cases hml : (m₁, l₁) = (m₂, l₂)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hml
    rw [(modeEmbed γ m₁ l₁).inner_map_map,
      orthonormal_iff_ite.mp (modeSchrodingerHilbertBasis γ m₁ l₁).orthonormal n₁ n₂]
    by_cases hn : n₁ = n₂ <;> simp [hn]
  · have hne : (m₁, l₁, n₁) ≠ (m₂, l₂, n₂) := fun h ↦
      hml (Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1)
    simp only [hne, ↓reduceIte]; exact inner_modeEmbed_eq_zero γ hml _ _
private lemma dense_span_kohnBasisFun (γ : GeneratingCurve) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun p : ℤ × ℤ × ℕ ↦
      modeEmbed γ p.1 p.2.1
        (modeSchrodingerHilbertBasis γ p.1 p.2.1 p.2.2))).topologicalClosure := by
  let S := (Submodule.span ℂ (Set.range fun p : ℤ × ℤ × ℕ ↦
    modeEmbed γ p.1 p.2.1 (modeSchrodingerHilbertBasis γ p.1 p.2.1 p.2.2))).topologicalClosure
  rw [← iSup_modeSubspace_closure_eq_top γ]
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  refine iSup_le fun p ↦ ?_
  rcases p with ⟨m, l⟩
  rintro _ ⟨v, rfl⟩
  have hv_cl : v ∈ (Submodule.span ℂ
      (Set.range (modeSchrodingerHilbertBasis γ m l))).topologicalClosure := by
    rw [(modeSchrodingerHilbertBasis γ m l).dense_span]; trivial
  refine (closure_minimal ?_ (Submodule.isClosed_topologicalClosure _))
    ((modeEmbed γ m l).continuous.continuousOn.image_closure ⟨v, hv_cl, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩; induction hw using Submodule.span_induction with
  | mem _ hn =>
    rcases hn with ⟨n, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(m, l, n), rfl⟩)
  | zero => rw [map_zero]; exact S.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | smul c _ _ ha => rw [map_smul]; exact S.smul_mem c ha
/-- Complete orthonormal Hilbert basis of `L²(M, dV)` consisting of smooth eigenfunctions of
`kohnLaplacianOp γ`. -/
def kohnHilbertBasis (γ : GeneratingCurve) : HilbertBasis (ℤ × ℤ × ℕ) ℂ (L2M γ) :=
  HilbertBasis.mk (orthonormal_kohnBasisFun γ) (dense_span_kohnBasisFun γ)
@[simp] theorem kohnHilbertBasis_apply (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    kohnHilbertBasis γ (m, l, n) = modeEmbed γ m l (modeSchrodingerHilbertBasis γ m l n) :=
  congrFun (HilbertBasis.coe_mk (orthonormal_kohnBasisFun γ) (dense_span_kohnBasisFun γ)) (m, l, n)
theorem kohnEigfun_toLp (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    (kohnEigfun γ m l n).toLp = kohnHilbertBasis γ (m, l, n) := by
  rw [kohnEigfun_def, SmoothPeriodicM.toLp_smul, ← modeEmbed_toLp, modeSchrodingerEigfun_toLp,
    kohnHilbertBasis_apply]
theorem kohnHilbertBasis_mem_domain (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    kohnHilbertBasis γ (m, l, n) ∈ (kohnLaplacianOp γ).domain := by
  rw [kohnHilbertBasis_apply]
  exact modeEmbed_mem_kohnLaplacianOp_domain γ m l (modeSchrodingerHilbertBasis_mem_domain γ m l n)
theorem kohnLaplacianOp_hilbertBasis (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    kohnLaplacianOp γ ⟨kohnHilbertBasis γ (m, l, n), kohnHilbertBasis_mem_domain γ m l n⟩ =
      (modeSchrodingerEigval γ m l n : ℂ) • kohnHilbertBasis γ (m, l, n) := by
  rw [show (⟨kohnHilbertBasis γ (m, l, n), kohnHilbertBasis_mem_domain γ m l n⟩ :
      (kohnLaplacianOp γ).domain) = ⟨modeEmbed γ m l (modeSchrodingerHilbertBasis γ m l n),
        modeEmbed_mem_kohnLaplacianOp_domain γ m l
          (modeSchrodingerHilbertBasis_mem_domain γ m l n)⟩ from
    Subtype.ext (kohnHilbertBasis_apply γ m l n),
    kohnLaplacianOp_modeEmbed γ m l (modeSchrodingerHilbertBasis_mem_domain γ m l n),
    modeSchrodingerOp_hilbertBasis, map_smul, kohnHilbertBasis_apply]

end Papers.arxiv_2110_06704

end
