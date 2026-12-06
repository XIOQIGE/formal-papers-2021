module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semion Gutman, Junhong Ha, Sudeok Shon,
   "Variational setting for cracked beams and shallow arches", arXiv:2110.06406 (v1),
   https://arxiv.org/abs/2110.06406, DOI: https://doi.org/10.1007/s00419-022-02174-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2110_06406.SmoothLinearSplit
public import Papers.arxiv_2110_06406.VariationalSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Eigenvalue Methods and Physical Cracked-Beam Spectrum

Completes Section 5 and the end-to-end spectral bridges of S. Gutman, J. Ha, and S. Shon,
*Variational setting for cracked beams and shallow arches* (`arXiv:2110.06406v1`), under standard
Lean axioms, connecting the variational eigenspaces of `𝒜` to the `2 × 2` transition-matrix
determinant, the `(m + 4) × (m + 4)` Modified Shifrin determinant, the uniform arch benchmark,
dimensional natural frequencies, and a concrete two-crack intended-domain witness.

## Main declarations

* `Papers.arxiv_2110_06406.crackedEigenspace`, `eigenvalue_pos_of_ne_zero`,
  `spectralEigenfunction_mem_crackedEigenspace`, `contDiffOn_four_repValL_of_mem_crackedEigenspace`,
  `existsUnique_subintervalMode_of_mem_crackedEigenspace`.
* `Papers.arxiv_2110_06406.hingedTransitionKernel`, `transitionEigenspaceEquiv`,
  `exists_ne_zero_mem_crackedEigenspace_iff_hingedTransitionMatrix_det_eq_zero`,
  `hingedTransitionMatrix_det_spectralRoot_eq_zero`, `finrank_crackedEigenspace_le_two`.
* `Papers.arxiv_2110_06406.shifrinKernel`, `shifrinEigenspaceEquiv`,
  `exists_ne_zero_mem_crackedEigenspace_iff_shifrinMatrix_det_eq_zero`,
  `shifrinMatrix_det_eq_zero_iff_hingedTransitionMatrix_det_eq_zero`,
  `infinite_shifrinMatrix_det_eq_zero`, `eq_or_eq_neg_of_finrank_eq_one_of_norm_valH_eq_one`.
* `Papers.arxiv_2110_06406.uniformSineEigenfunction`, `spectralBeamFrequency`,
  `physicalEigenmode`, `twoCrackPartition`, `twoCrackFlexibilities`, `twoCrackArch_joint_witness`.

## Source correspondence

* `g37ar.tex` (`arXiv:2110.06406v1`):
  * `\label{var:lemma20}`, `\label{eig:eq22}`: `crackedEigenspace`, `eigenvalue_pos_of_ne_zero`,
    `contDiffOn_four_repValL_of_mem_crackedEigenspace`.
  * `\label{eig:eq4}`, `\label{eig:eq10}`:
    `existsUnique_subintervalMode_of_mem_crackedEigenspace`, `transitionEigenspaceEquiv`,
    `exists_ne_zero_mem_crackedEigenspace_iff_hingedTransitionMatrix_det_eq_zero`.
  * `\label{eig:eq23}`–`\label{eig:eq62}`: `shifrinEigenspaceEquiv`,
    `exists_ne_zero_mem_crackedEigenspace_iff_shifrinMatrix_det_eq_zero`,
    `infinite_shifrinMatrix_det_eq_zero`, `eq_or_eq_neg_of_finrank_eq_one_of_norm_valH_eq_one`.
  * `\label{var:eq70}`, `\label{figCrArch}`:
    `uniformSineEigenfunction`, `spectralBeamFrequency`, `physicalEigenmode`,
    `twoCrackPartition`, `twoCrackFlexibilities`, `twoCrackArch_joint_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter Function MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_2110_06406
open TauCeti
private local instance instFactOneLeTwoEig : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

/-! ### Section 1: Variational Eigenspace and Positive Eigenvalues -/

/-- Variational eigenspace of `𝒜` at spectral parameter `mu` in `operatorDomain P θ`. -/
@[expose] def crackedEigenspace {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (mu : ℝ) :
    Submodule ℝ (operatorDomain P θ) := LinearMap.ker
  (operatorActionH P θ - mu • ((embedH P).toLinearMap.comp (operatorDomain P θ).subtype))
/-- Definitional formula for `crackedEigenspace`. -/
theorem crackedEigenspace_def {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (mu : ℝ) :
    crackedEigenspace P θ mu = LinearMap.ker
      (operatorActionH P θ - mu • ((embedH P).toLinearMap.comp (operatorDomain P θ).subtype)) := rfl
/-- Membership in `crackedEigenspace P θ mu` holds iff `operatorActionH P θ u = mu • u.1.valH`. -/
@[simp, grind =] theorem mem_crackedEigenspace_iff {m : ℕ} {P : CrackPartition m} {θ : Fin m → ℝ}
    {mu : ℝ} {u : operatorDomain P θ} :
    u ∈ crackedEigenspace P θ mu ↔ operatorActionH P θ u = mu • u.1.valH := by
  rw [crackedEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe, embedH_apply,
    sub_eq_zero]
/-- Variational bilinear-form characterization of `crackedEigenspace P θ mu`. -/
theorem mem_crackedEigenspace_iff_crackedBilin {m : ℕ} {P : CrackPartition m} {θ : Fin m → ℝ}
    {mu : ℝ} {u : operatorDomain P θ} : u ∈ crackedEigenspace P θ mu ↔
      ∀ v : VSpace P, crackedBilin P θ u.1 v = mu * ⟪u.1.valH, v.valH⟫_ℝ := by
  rw [mem_crackedEigenspace_iff]
  refine ⟨fun h v ↦ by rw [crackedBilin_eq_inner_operatorActionH P θ u v, h, inner_smul_left,
      RCLike.conj_to_real], fun h ↦ eq_operatorActionH_of_crackedOperator_eq P θ ?_⟩
  ext v; rw [crackedOperator_def, embedDualH_apply, embedH_apply, inner_smul_left,
    RCLike.conj_to_real]; exact h v
/-- Unbounded-operator characterization of `crackedEigenspace P θ mu` via `crackedUnboundedOp`. -/
theorem mem_crackedEigenspace_iff_crackedUnboundedOp {m : ℕ} {P : CrackPartition m}
    {θ : Fin m → ℝ} {mu : ℝ} {u : operatorDomain P θ} : u ∈ crackedEigenspace P θ mu ↔
      crackedUnboundedOp P θ ⟨u.1.valH, (mem_crackedUnboundedOp_domain_iff P θ u.1.valH).mpr
        ⟨u, rfl⟩⟩ = mu • u.1.valH := by
  rw [mem_crackedEigenspace_iff, crackedUnboundedOp_apply_valH]
/-- An element `u : operatorDomain P θ` has `u.1.valH = 0` in `HSpace P` iff `u = 0`. -/
@[simp] theorem valH_eq_zero_iff_of_operatorDomain {m : ℕ} {P : CrackPartition m} {θ : Fin m → ℝ}
    (u : operatorDomain P θ) : u.1.valH = 0 ↔ u = 0 := by
  rw [← Submodule.coe_eq_zero]; exact ⟨fun h ↦ embedH_injective P
    (by rw [embedH_apply, embedH_apply, VSpace.valH_zero]; exact h), fun h ↦ by
      rw [h, VSpace.valH_zero]⟩
/-- Every nonzero element `u : operatorDomain P θ` has strictly positive `HSpace P` norm. -/
theorem norm_valH_pos_of_ne_zero {m : ℕ} {P : CrackPartition m} {θ : Fin m → ℝ}
    {u : operatorDomain P θ} (hu : u ≠ 0) : 0 < ‖u.1.valH‖ :=
  norm_pos_iff.mpr ((valH_eq_zero_iff_of_operatorDomain u).not.mpr hu)
/-- **Positivity of variational eigenvalues:** for positive flexibilities `hθ`, every eigenvalue
`mu` admitting a nonzero `u ∈ crackedEigenspace P θ mu` satisfies `0 < mu`. -/
theorem eigenvalue_pos_of_ne_zero {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {mu : ℝ} {u : operatorDomain P θ}
    (hu : u ∈ crackedEigenspace P θ mu) (hne : u ≠ 0) : 0 < mu := by
  obtain ⟨c, hc, hcoer⟩ := exists_coercive_crackedOperator P hθ
  have hpos : 0 < c * ‖u.1‖ ^ 2 :=
    mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hne (Subtype.ext h)))
  have hb := mem_crackedEigenspace_iff_crackedBilin.mp hu u.1
  rw [real_inner_self_eq_norm_sq, ← crackedOperator_def] at hb
  exact pos_of_mul_pos_left (hb ▸ hpos.trans_le (hcoer u.1)) (sq_nonneg _)
/-- Every nonzero eigenfunction at `mu` determines a unique `lam > 0` with `lam ^ 4 = mu`. -/
theorem existsUnique_pos_pow_four_eq_of_mem_crackedEigenspace {m : ℕ} (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) {mu : ℝ} {u : operatorDomain P θ}
    (hu : u ∈ crackedEigenspace P θ mu) (hne : u ≠ 0) : ∃! lam : ℝ, 0 < lam ∧ lam ^ 4 = mu := by
  have hmu : 0 < mu := eigenvalue_pos_of_ne_zero P hθ hu hne; let lam : ℝ := mu ^ ((1 : ℝ) / 4)
  have hpos : 0 < lam := Real.rpow_pos_of_pos hmu _
  have hpow : lam ^ 4 = mu := by rw [← Real.rpow_natCast lam 4, ← Real.rpow_mul hmu.le]; norm_num
  exact ⟨lam, ⟨hpos, hpow⟩, fun l ⟨hp, hq⟩ ↦
    (pow_left_inj₀ hp.le hpos.le (by decide : 4 ≠ 0)).mp (hq.trans hpow.symm)⟩
/-- When all flexibilities `θ j` are positive and `mu ≤ 0`, the eigenspace at `mu` is trivial. -/
theorem crackedEigenspace_eq_bot_of_nonpos {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {mu : ℝ} (hmu : mu ≤ 0) : crackedEigenspace P θ mu = ⊥ :=
  eq_bot_iff.mpr fun u hu ↦ by
    rw [Submodule.mem_bot]; by_contra hne; exact (eigenvalue_pos_of_ne_zero P hθ hu hne).not_ge hmu
/-- Every `spectralEigenfunction P hθ k` belongs to `crackedEigenspace` at `spectralEigenvalue`. -/
theorem spectralEigenfunction_mem_crackedEigenspace {m : ℕ} (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) :
    spectralEigenfunction P hθ k ∈ crackedEigenspace P θ (spectralEigenvalue P hθ k) := by
  rw [mem_crackedEigenspace_iff, operatorActionH_spectralEigenfunction]
/-- Every `spectralEigenfunction P hθ k` has unit norm in `HSpace P`. -/
theorem norm_valH_spectralEigenfunction {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) : ‖(spectralEigenfunction P hθ k).1.valH‖ = 1 := by
  rw [spectralEigenfunction_valH]; exact (spectralBasis P hθ).orthonormal.1 k
/-- Every `spectralEigenfunction P hθ k` is nonzero in `operatorDomain P θ`. -/
theorem spectralEigenfunction_ne_zero {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) : spectralEigenfunction P hθ k ≠ 0 := fun h ↦ by
  have hn := norm_valH_spectralEigenfunction P hθ k; simp [h] at hn

/-! ### Section 2: Subinterval `C⁴` Regularity and Mode Expansion -/

private lemma hasDerivWithinAt_of_eq_add_integral_Icc {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hf : ∀ x ∈ Set.Icc a b, f x = f a + ∫ t in a..x, g t) :
    (∀ x ∈ Set.Icc a b, HasDerivWithinAt f (g x) (Set.Icc a b) x) ∧
      Set.EqOn (derivWithin f (Set.Icc a b)) g (Set.Icc a b) := by
  let G : ℝ → ℝ := fun t ↦ g (projIcc a b hab.le t)
  have hG : Continuous G := hg.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc a b hab.le t).2
  have hF : ∀ u ∈ Set.Icc a b, f u = f a + ∫ t in a..u, G t := fun u hu ↦ by
    rw [hf u hu]; congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hu.1] at ht; dsimp only [G]
    rw [projIcc_of_mem hab.le ⟨ht.1, ht.2.trans hu.2⟩]
  have hd : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (g x) (Set.Icc a b) x := fun x hx ↦ by
    have hdG := ((hG.integral_hasStrictDerivAt a x).hasDerivAt.const_add
      (f a)).hasDerivWithinAt (s := Set.Icc a b)
    have hGx : G x = g x := by dsimp only [G]; rw [projIcc_of_mem hab.le hx]
    rw [hGx] at hdG; exact hdG.congr hF (hF x hx)
  exact ⟨hd, fun x hx ↦ (hd x hx).derivWithin (uniqueDiffOn_Icc hab x hx)⟩
private lemma contDiffOn_succ_of_eq_add_integral_Icc {a b : ℝ} (hab : a < b) {n : ℕ}
    {f g : ℝ → ℝ} (hg : ContDiffOn ℝ n g (Set.Icc a b))
    (hf : ∀ x ∈ Set.Icc a b, f x = f a + ∫ t in a..x, g t) :
    ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) f (Set.Icc a b) := by
  obtain ⟨hd, hd_eq⟩ := hasDerivWithinAt_of_eq_add_integral_Icc hab hg.continuousOn hf
  rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by norm_cast,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
  exact ⟨fun x hx ↦ (hd x hx).differentiableWithinAt, by simp, hg.congr hd_eq⟩
private lemma contDiffOn_four_of_integral_chain_Icc {a b : ℝ} (hab : a < b)
    {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} (hf₄ : ContinuousOn f₄ (Set.Icc a b))
    (h01 : ∀ x ∈ Set.Icc a b, f₀ x = f₀ a + ∫ t in a..x, f₁ t)
    (h12 : ∀ x ∈ Set.Icc a b, f₁ x = f₁ a + ∫ t in a..x, f₂ t)
    (h23 : ∀ x ∈ Set.Icc a b, f₂ x = f₂ a + ∫ t in a..x, f₃ t)
    (h34 : ∀ x ∈ Set.Icc a b, f₃ x = f₃ a + ∫ t in a..x, f₄ t) : let s := Set.Icc a b
    ContDiffOn ℝ 4 f₀ s ∧ Set.EqOn (iteratedDerivWithin 1 f₀ s) f₁ s ∧
      Set.EqOn (iteratedDerivWithin 2 f₀ s) f₂ s ∧ Set.EqOn (iteratedDerivWithin 3 f₀ s) f₃ s ∧
      Set.EqOn (iteratedDerivWithin 4 f₀ s) f₄ s := by
  intro s; have hc3 := contDiffOn_succ_of_eq_add_integral_Icc hab (contDiffOn_zero.mpr hf₄) h34
  have hc2 := contDiffOn_succ_of_eq_add_integral_Icc hab hc3 h23
  have hc1 := contDiffOn_succ_of_eq_add_integral_Icc hab hc2 h12
  have hc0 : ContDiffOn ℝ 4 f₀ s := contDiffOn_succ_of_eq_add_integral_Icc hab hc1 h01
  have d01 := (hasDerivWithinAt_of_eq_add_integral_Icc hab hc1.continuousOn h01).2
  have d12 := (hasDerivWithinAt_of_eq_add_integral_Icc hab hc2.continuousOn h12).2
  have d23 := (hasDerivWithinAt_of_eq_add_integral_Icc hab hc3.continuousOn h23).2
  have d34 := (hasDerivWithinAt_of_eq_add_integral_Icc hab hf₄ h34).2
  have step {k : ℕ} {g h : ℝ → ℝ} (hd : Set.EqOn (derivWithin g s) h s) :
      Set.EqOn (iteratedDerivWithin (k + 1) g s) (iteratedDerivWithin k h s) s :=
    fun x hx ↦ by rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hd hx]
  have one {g h : ℝ → ℝ} (hd : Set.EqOn (derivWithin g s) h s) :
      Set.EqOn (iteratedDerivWithin 1 g s) h s := fun x hx ↦ by
    rw [iteratedDerivWithin_one]; exact hd hx
  exact ⟨hc0, one d01, (step d01).trans (one d12), (step d01).trans ((step d12).trans (one d23)),
    (step d01).trans ((step d12).trans ((step d23).trans (one d34)))⟩
private lemma integral_congr_ae_Ioo {a b : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Set.Ioo a b)] g) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∫ t in a..x, f t = ∫ t in a..x, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hfg, volume.ae_ne x] with t ht hne htu
  rw [Set.uIoc_of_le hx.1] at htu; exact ht ⟨htu.1, (lt_of_le_of_ne htu.2 hne).trans_le hx.2⟩
private lemma repValL_eq_left_add_integral_repDeriv1L {m : ℕ} (P : CrackPartition m)
    (i : Fin (m + 1)) (v : PiecewiseH2 P) {x : ℝ} (hx : x ∈ P.closedSubinterval i) :
    repValL P i v ⟨x, hx⟩ = repValL P i v ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ +
      ∫ t in P.node i.castSucc..x, repDeriv1L P i v
        (projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le t) := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2)
    (P.node_lt_succ i) (TauCeti.Wkp.lowerOrder 1 (v i).wkp)
    ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ ⟨x, hx⟩
  have hae : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (v i).wkp) : ℝ → ℝ) =ᵐ[
      volume.restrict (P.subinterval i)] fun t ↦ repDeriv1L P i v
        (projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le t) := by
    simpa only [deriv1H_apply, SubintervalH2.deriv1_def] using repDeriv1L_ae_eq P i v
  rw [← repValL_eq_intervalRepresentativeL, integral_congr_ae_Ioo hae hx] at hftc; linarith
private lemma repDeriv1L_eq_left_add_integral_ae {m : ℕ} (P : CrackPartition m) (i : Fin (m + 1))
    (v : PiecewiseH2 P) {g : ℝ → ℝ} (hg : (deriv2H P v i : ℝ → ℝ) =ᵐ[volume.restrict
      (P.subinterval i)] g) {x : ℝ} (hx : x ∈ P.closedSubinterval i) :
    repDeriv1L P i v ⟨x, hx⟩ = repDeriv1L P i v
      ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ + ∫ t in P.node i.castSucc..x, g t := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2)
    (P.node_lt_succ i) (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (v i).wkp)
    ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ ⟨x, hx⟩
  have hae := (TauCeti.Wkp.gradient_derivW1pL_ae (p := 2) (a := P.node i.castSucc)
    (b := P.node i.succ) (v i).wkp).trans ((deriv2H_ae_eq_iteratedGradient_one P v i).symm.trans hg)
  rw [← TauCeti.Wkp.derivIntervalRepresentativeL_def, ← repDeriv1L_eq_derivIntervalRepresentativeL,
    integral_congr_ae_Ioo hae hx] at hftc; linarith

/-- **Subinterval `C⁴` classical regularity of eigenfunctions:** on every `P.closedSubinterval i`,
any `u ∈ crackedEigenspace P θ mu` is `ContDiffOn ℝ 4` with iterated derivatives matching
`repDeriv1L` of `u`, `repValL` and `repDeriv1L` of `bendingMomentH2`, and `mu` times `repValL`. -/
theorem contDiffOn_four_repValL_of_mem_crackedEigenspace {m : ℕ} (P : CrackPartition m)
    (θ : Fin m → ℝ) {mu : ℝ} {u : operatorDomain P θ} (hu : u ∈ crackedEigenspace P θ mu)
    (i : Fin (m + 1)) :
    let proj := projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le
    let f := fun x ↦ repValL P i u.1.toPiecewiseH2 (proj x); let m₂ := bendingMomentH2 P θ u
    ContDiffOn ℝ 4 f (P.closedSubinterval i) ∧
      (∀ t : P.closedSubinterval i,
        iteratedDerivWithin 1 f (P.closedSubinterval i) t.1 = repDeriv1L P i u.1.toPiecewiseH2 t) ∧
      (∀ t : P.closedSubinterval i,
        iteratedDerivWithin 2 f (P.closedSubinterval i) t.1 = repValL P i m₂ t) ∧
      (∀ t : P.closedSubinterval i,
        iteratedDerivWithin 3 f (P.closedSubinterval i) t.1 = repDeriv1L P i m₂ t) ∧
      (∀ t : P.closedSubinterval i, iteratedDerivWithin 4 f (P.closedSubinterval i) t.1 =
        mu * repValL P i u.1.toPiecewiseH2 t) := by
  intro proj f m₂; have hpt : ∀ t : P.closedSubinterval i, proj t.1 = t :=
    fun t ↦ projIcc_of_mem (P.node_lt_succ i).le t.2
  let t₀ : P.closedSubinterval i := ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩
  let f₁ := fun x ↦ repDeriv1L P i u.1.toPiecewiseH2 (proj x)
  let f₂ := fun x ↦ repValL P i m₂ (proj x); let f₃ := fun x ↦ repDeriv1L P i m₂ (proj x)
  let f₄ := fun x ↦ mu * f x
  have hf₄_cont : ContinuousOn f₄ (P.closedSubinterval i) := (continuous_const.mul
    ((repValL P i u.1.toPiecewiseH2).continuous.comp continuous_projIcc)).continuousOn
  have hm₂_ae : (deriv2H P u.1.toPiecewiseH2 i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] f₂ :=
    by have hval := congrArg (fun z : HSpace P ↦ z i) (valH_bendingMomentH2 P θ u).symm
       rw [VSpace.deriv2H_def] at hval; rw [hval]; exact repValL_ae_eq P i m₂
  have hf₄_ae : (deriv2H P m₂ i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] f₄ := by
    have hact : deriv2H P m₂ i = mu • valH P u.1.toPiecewiseH2 i := by
      rw [deriv2H_bendingMomentH2 P θ u, mem_crackedEigenspace_iff.mp hu, PiLp.smul_apply,
        VSpace.valH_def]
    rw [hact]; filter_upwards [Lp.coeFn_smul mu (valH P u.1.toPiecewiseH2 i),
      repValL_ae_eq P i u.1.toPiecewiseH2] with t ht1 ht2; rw [ht1, Pi.smul_apply, smul_eq_mul, ht2]
  obtain ⟨hcd, e1, e2, e3, e4⟩ := contDiffOn_four_of_integral_chain_Icc (P.node_lt_succ i)
    (f₀ := f) (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (f₄ := f₄) hf₄_cont
    (fun x hx ↦ by dsimp only [f, f₁]; rw [hpt ⟨x, hx⟩, hpt t₀]
                   exact repValL_eq_left_add_integral_repDeriv1L P i _ hx)
    (fun x hx ↦ by dsimp only [f₁]; rw [hpt ⟨x, hx⟩, hpt t₀]
                   exact repDeriv1L_eq_left_add_integral_ae P i _ hm₂_ae hx)
    (fun x hx ↦ by dsimp only [f₂, f₃]; rw [hpt ⟨x, hx⟩, hpt t₀]
                   exact repValL_eq_left_add_integral_repDeriv1L P i m₂ hx)
    (fun x hx ↦ by dsimp only [f₃]; rw [hpt ⟨x, hx⟩, hpt t₀]
                   exact repDeriv1L_eq_left_add_integral_ae P i m₂ hf₄_ae hx)
  exact ⟨hcd, fun t ↦ by have h := e1 t.2; dsimp only [f₁] at h; rwa [hpt t] at h,
    fun t ↦ by have h := e2 t.2; dsimp only [f₂] at h; rwa [hpt t] at h,
    fun t ↦ by have h := e3 t.2; dsimp only [f₃] at h; rwa [hpt t] at h,
    fun t ↦ by have h := e4 t.2; dsimp only [f₄, f] at h; rwa [hpt t] at h⟩

/-- **Subinterval mode expansion of eigenfunctions:** for `0 < lam`, every
`u ∈ crackedEigenspace P θ (lam ^ 4)` restricts on each `P.closedSubinterval i` to
`subintervalMode (P.node i.castSucc) lam c` for a unique `c : Fin 4 → ℝ`. -/
theorem existsUnique_subintervalMode_of_mem_crackedEigenspace {m : ℕ} (P : CrackPartition m)
    (θ : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) {u : operatorDomain P θ}
    (hu : u ∈ crackedEigenspace P θ (lam ^ 4)) (i : Fin (m + 1)) : ∃! c : Fin 4 → ℝ,
      ∀ t : P.closedSubinterval i,
        repValL P i u.1.toPiecewiseH2 t = subintervalMode (P.node i.castSucc) lam c t.1 := by
  let f := fun x ↦ repValL P i u.1.toPiecewiseH2
    (projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le x)
  obtain ⟨hcd, -, -, -, hode⟩ := contDiffOn_four_repValL_of_mem_crackedEigenspace P θ hu i
  have hode' : ∀ x ∈ P.closedSubinterval i,
      iteratedDerivWithin 4 f (P.closedSubinterval i) x = lam ^ 4 * f x := fun x hx ↦ by
    dsimp only [f]; rw [projIcc_of_mem (P.node_lt_succ i).le hx]; exact hode ⟨x, hx⟩
  obtain ⟨c, hc, huniq⟩ := existsUnique_subintervalMode_of_ode (P.node_lt_succ i) hlam hcd hode'
  refine ⟨c, fun t ↦ ?_, fun c' hc' ↦ huniq c' fun x hx ↦ ?_⟩
  · have h := hc t.1 t.2; rwa [projIcc_of_mem (P.node_lt_succ i).le t.2] at h
  · rw [projIcc_of_mem (P.node_lt_succ i).le hx]; exact hc' ⟨x, hx⟩
private lemma mode_derivatives_of_mem_crackedEigenspace {m : ℕ} (P : CrackPartition m)
    (θ : Fin m → ℝ) {lam : ℝ} {u : operatorDomain P θ} (hu : u ∈ crackedEigenspace P θ (lam ^ 4))
    (i : Fin (m + 1)) {c : Fin 4 → ℝ} (hc : ∀ t : P.closedSubinterval i,
      repValL P i u.1.toPiecewiseH2 t = subintervalMode (P.node i.castSucc) lam c t.1)
    (t : P.closedSubinterval i) : let w := subintervalMode (P.node i.castSucc) lam c
    repDeriv1L P i u.1.toPiecewiseH2 t = deriv w t.1 ∧
      repValL P i (bendingMomentH2 P θ u) t = iteratedDeriv 2 w t.1 ∧
      repDeriv1L P i (bendingMomentH2 P θ u) t = iteratedDeriv 3 w t.1 := by
  intro w; let f := fun x ↦ repValL P i u.1.toPiecewiseH2
    (projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le x)
  obtain ⟨-, e1, e2, e3, -⟩ := contDiffOn_four_repValL_of_mem_crackedEigenspace P θ hu i
  have hfg : Set.EqOn f w (P.closedSubinterval i) := fun x hx ↦ by
    dsimp only [f]; rw [projIcc_of_mem (P.node_lt_succ i).le hx]; exact hc ⟨x, hx⟩
  have hit : ∀ k : ℕ, iteratedDerivWithin k f (P.closedSubinterval i) t.1 =
      iteratedDeriv k w t.1 := fun k ↦ by
    rw [iteratedDerivWithin_congr hfg t.2]; exact iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (P.node_lt_succ i))
      (((contDiff_subintervalMode (P.node i.castSucc) lam c).of_le (by simp)).contDiffAt) t.2
  exact ⟨by rw [← e1 t, hit 1, iteratedDeriv_one], by rw [← e2 t, hit 2], by rw [← e3 t, hit 3]⟩

/-! ### Section 3: Transition Matrices Method and `2 × 2` Determinant Criterion -/

/-- Nullspace submodule of `hingedTransitionMatrix P θ lam` in `Fin 2 → ℝ`. -/
@[expose] def hingedTransitionKernel {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ) :
    Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (Matrix.mulVecLin (hingedTransitionMatrix P θ lam))
/-- Definitional formula for `hingedTransitionKernel`. -/
theorem hingedTransitionKernel_def {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ) :
    hingedTransitionKernel P θ lam =
      LinearMap.ker (Matrix.mulVecLin (hingedTransitionMatrix P θ lam)) := rfl
/-- Membership in `hingedTransitionKernel P θ lam` holds iff `mulVec` vanishes. -/
@[simp, grind =] theorem mem_hingedTransitionKernel_iff {m : ℕ} {P : CrackPartition m}
    {θ : Fin m → ℝ} {lam : ℝ} {v : Fin 2 → ℝ} :
    v ∈ hingedTransitionKernel P θ lam ↔ (hingedTransitionMatrix P θ lam).mulVec v = 0 := Iff.rfl

private lemma contDiff_iteratedDeriv_two_mode (xLeft lam : ℝ) (c : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (iteratedDeriv 2 (subintervalMode xLeft lam c)) := by
  rw [iteratedDeriv_eq_iterate]; exact (contDiff_subintervalMode xLeft lam c).iterate_deriv 2
private lemma deriv2H_piece_eq_valH_of_eq {m : ℕ} (P : CrackPartition m)
    (w : Fin (m + 1) → ℝ → ℝ) (hw : ∀ i, ContDiffOn ℝ 2 (w i) (P.closedSubinterval i))
    (z : PiecewiseH2 P) (hz : ∀ i (t : P.closedSubinterval i),
      repValL P i z t = deriv (deriv (w i)) t.1) :
    deriv2H P (WithLp.toLp 2 fun i ↦ SubintervalH2.ofContDiffOn P i (hw i)) = valH P z := by
  ext1 i; apply Lp.ext
  filter_upwards [SubintervalH2.deriv2_ofContDiffOn_ae P i (hw i), repValL_ae_eq P i z,
    ae_restrict_mem (measurableSet_Ioo : MeasurableSet (P.subinterval i))] with x hx1 hx2 hxi
  rw [deriv2H_apply, hx1, hx2, projIcc_of_mem (P.node_lt_succ i).le ⟨hxi.1.le, hxi.2.le⟩, hz i]
private lemma exists_eigenfunction_of_hingedTransitionKernel {m : ℕ} (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) {lam : ℝ} (hlam : 0 < lam)
    (v : hingedTransitionKernel P θ lam) : ∃ u : crackedEigenspace P θ (lam ^ 4),
      ∀ (i : Fin (m + 1)) (t : P.closedSubinterval i), repValL P i u.1.1.toPiecewiseH2 t =
        subintervalMode (P.node i.castSucc) lam
          ((chainTransitionMatrix P θ lam i).mulVec (hingedLeftEmbed v.1)) t.1 := by
  let coeff := fun i : Fin (m + 1) ↦ (chainTransitionMatrix P θ lam i).mulVec (hingedLeftEmbed v.1)
  let w := fun i : Fin (m + 1) ↦ subintervalMode (P.node i.castSucc) lam (coeff i)
  have hw_cd : ∀ i, ContDiffOn ℝ 2 (w i) (P.closedSubinterval i) := fun i ↦
    ((contDiff_subintervalMode (P.node i.castSucc) lam (coeff i)).of_le (by simp)).contDiffOn
  have hw2_cd : ∀ i, ContDiffOn ℝ 2 (iteratedDeriv 2 (w i)) (P.closedSubinterval i) := fun i ↦
    ((contDiff_iteratedDeriv_two_mode (P.node i.castSucc) lam (coeff i)).of_le (by simp)).contDiffOn
  let uX : PiecewiseH2 P := WithLp.toLp 2 fun i ↦ SubintervalH2.ofContDiffOn P i (hw_cd i)
  let m₂ : PiecewiseH2 P := WithLp.toLp 2 fun i ↦ SubintervalH2.ofContDiffOn P i (hw2_cd i)
  have hrep_u := VSpace.repValL_ofContDiffOn_piece P w hw_cd
  have hrep_m := VSpace.repValL_ofContDiffOn_piece P (fun i ↦ iteratedDeriv 2 (w i)) hw2_cd
  have hrep1_u : ∀ i (t : P.closedSubinterval i), repDeriv1L P i uX t = deriv (w i) t.1 :=
    fun i t ↦ by rw [VSpace.repDeriv1L_ofContDiffOn_piece P w hw_cd i t]
                 exact (((contDiff_subintervalMode (P.node i.castSucc) lam (coeff i)).differentiable
                   (by simp)) t.1).derivWithin (uniqueDiffOn_Icc (P.node_lt_succ i) t.1 t.2)
  have hrep1_m : ∀ i (t : P.closedSubinterval i), repDeriv1L P i m₂ t = iteratedDeriv 3 (w i) t.1 :=
    fun i t ↦ by
      rw [VSpace.repDeriv1L_ofContDiffOn_piece P (fun i ↦ iteratedDeriv 2 (w i)) hw2_cd i t,
        (((contDiff_iteratedDeriv_two_mode (P.node i.castSucc) lam (coeff i)).differentiable
          (by simp)) t.1).derivWithin (uniqueDiffOn_Icc (P.node_lt_succ i) t.1 t.2),
        ← iteratedDeriv_succ]
  obtain ⟨hw0_0, hw0_2⟩ : w 0 0 = 0 ∧ iteratedDeriv 2 (w 0) 0 = 0 := by
    dsimp only [w, coeff]
    rw [Fin.castSucc_zero, P.node_zero, chainTransitionMatrix_zero, Matrix.one_mulVec]
    exact (hingedLeft_iff_exists_hingedLeftEmbed hlam (hingedLeftEmbed v.1)).2 ⟨v.1, rfl⟩
  obtain ⟨hwpi_0, hwpi_2⟩ : w (Fin.last m) Real.pi = 0 ∧
      iteratedDeriv 2 (w (Fin.last m)) Real.pi = 0 := by
    have hv0 : (hingedTransitionMatrix P θ lam).mulVec v.1 = 0 := v.2
    rwa [hingedTransitionMatrix_mulVec, totalTransitionMatrix_def,
      rightBoundaryMatrix_mulVec_eq_zero_iff] at hv0
  have hjunc : ∀ j : Fin m, let x := P.crackPoint j; w j.succ x = w j.castSucc x ∧
      deriv (w j.succ) x - deriv (w j.castSucc) x = θ j * iteratedDeriv 2 (w j.succ) x ∧
      iteratedDeriv 2 (w j.succ) x = iteratedDeriv 2 (w j.castSucc) x ∧
      iteratedDeriv 3 (w j.succ) x = iteratedDeriv 3 (w j.castSucc) x := fun j ↦
    (coeffNext_eq_transitionMatrix_mulVec_iff P θ hlam j _ _).1
      (by dsimp only [coeff]; rw [chainTransitionMatrix_succ, Matrix.mulVec_mulVec])
  have huV : uX ∈ vSubmodule P := (mem_vSubmodule_iff P uX).2
    ⟨by rw [leftZeroValL_apply, hrep_u 0]; exact hw0_0,
      by rw [rightPiValL_apply, hrep_u (Fin.last m)]; exact hwpi_0,
      fun j ↦ by rw [jumpValL_apply, hrep_u j.succ, hrep_u j.castSucc, (hjunc j).1, sub_self]⟩
  let uV : VSpace P := ⟨⟨uX, huV⟩⟩
  have hm_val : valH P m₂ = uV.deriv2H := (deriv2H_piece_eq_valH_of_eq P w hw_cd m₂ fun i t ↦ by
    rw [hrep_m i, iteratedDeriv_succ, iteratedDeriv_one]).symm
  have hm_spring : ∀ j : Fin m, uV.jumpDeriv1 j =
      θ j * repValL P j.succ m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ :=
    fun j ↦ by
      rw [hrep_m j.succ, VSpace.jumpDeriv1_def, VSpace.toPiecewiseH2_def, jumpDeriv1L_apply]
      dsimp only; rw [hrep1_u j.succ, hrep1_u j.castSucc, (hjunc j).2.1]
  obtain ⟨hu_dom, hact⟩ := mem_operatorDomain_of_bendingMoment P hθ hm_val
    (by rw [leftZeroValL_apply, hrep_m 0]; exact hw0_2)
    (by rw [rightPiValL_apply, hrep_m (Fin.last m)]; exact hwpi_2)
    (fun j ↦ by rw [jumpDeriv1L_apply, hrep1_m j.succ, hrep1_m j.castSucc, (hjunc j).2.2.2,
                  sub_self])
    (fun j ↦ by rw [jumpValL_apply, hrep_m j.succ, hrep_m j.castSucc, (hjunc j).2.2.1, sub_self])
    hm_spring
  have hd2_m : deriv2H P m₂ = (lam ^ 4) • uV.valH := by
    rw [VSpace.valH_def, ← map_smul]; exact deriv2H_piece_eq_valH_of_eq P
      (fun i ↦ iteratedDeriv 2 (w i)) hw2_cd ((lam ^ 4) • uX) fun i t ↦ by
        rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hrep_u i, ← iteratedDeriv_succ,
          ← iteratedDeriv_succ, iteratedDeriv_four_subintervalMode]
  exact ⟨⟨⟨uV, hu_dom⟩, by rw [mem_crackedEigenspace_iff, hact, hd2_m]⟩, hrep_u⟩
private lemma eq_of_repValL_eq_crackedEigenspace {m : ℕ} {P : CrackPartition m} {θ : Fin m → ℝ}
    {mu : ℝ} {u v : crackedEigenspace P θ mu} (h : ∀ i (t : P.closedSubinterval i),
      repValL P i u.1.1.toPiecewiseH2 t = repValL P i v.1.1.toPiecewiseH2 t) : u = v := by
  apply Subtype.ext; apply Subtype.ext; apply embedH_injective P
  rw [embedH_apply, embedH_apply]; ext1 i; apply Lp.ext
  filter_upwards [repValL_ae_eq P i u.1.1.toPiecewiseH2, repValL_ae_eq P i v.1.1.toPiecewiseH2]
    with x hx1 hx2; rw [VSpace.valH_def, VSpace.valH_def, hx1, hx2, h i _]

/-- **Transition-matrix eigenspace isomorphism:** for positive crack flexibilities `hθ` and
`0 < lam`, `hingedTransitionKernel P θ lam` is linearly isomorphic to
`crackedEigenspace P θ (lam ^ 4)`. -/
def transitionEigenspaceEquiv {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {lam : ℝ} (hlam : 0 < lam) :
    hingedTransitionKernel P θ lam ≃ₗ[ℝ] crackedEigenspace P θ (lam ^ 4) := by
  let toE := fun v : hingedTransitionKernel P θ lam ↦
    (exists_eigenfunction_of_hingedTransitionKernel P hθ hlam v).choose
  have hrep := fun v : hingedTransitionKernel P θ lam ↦
    (exists_eigenfunction_of_hingedTransitionKernel P hθ hlam v).choose_spec
  have hlin (u v : Fin 2 → ℝ) : hingedLeftEmbed (u + v) = hingedLeftEmbed u + hingedLeftEmbed v :=
    by ext k; fin_cases k <;> simp
  have hsmul (a : ℝ) (u : Fin 2 → ℝ) : hingedLeftEmbed (a • u) = a • hingedLeftEmbed u :=
    by ext k; fin_cases k <;> simp
  have hnode0 : P.node (0 : Fin (m + 1)).castSucc = 0 := by rw [Fin.castSucc_zero, P.node_zero]
  let F : hingedTransitionKernel P θ lam →ₗ[ℝ] crackedEigenspace P θ (lam ^ 4) :=
    { toFun := toE
      map_add' u v := eq_of_repValL_eq_crackedEigenspace fun i t ↦ by
        change repValL P i (toE (u + v)).1.1.toPiecewiseH2 t =
          repValL P i ((toE u).1.1.toPiecewiseH2 + (toE v).1.1.toPiecewiseH2) t
        rw [map_add, ContinuousMap.add_apply, hrep, hrep, hrep, Submodule.coe_add, hlin,
          Matrix.mulVec_add, subintervalMode_add]
      map_smul' a v := eq_of_repValL_eq_crackedEigenspace fun i t ↦ by
        rw [RingHom.id_apply]; change repValL P i (toE (a • v)).1.1.toPiecewiseH2 t =
          repValL P i (a • (toE v).1.1.toPiecewiseH2) t
        rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hrep, hrep, SetLike.val_smul, hsmul,
          Matrix.mulVec_smul, subintervalMode_smul] }
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro v hv0
    have hlt0 : 0 < P.node (0 : Fin (m + 1)).succ := by simpa only [hnode0] using P.node_lt_succ 0
    have hzero : ∀ x ∈ Set.Icc 0 (P.node (0 : Fin (m + 1)).succ),
        (0 : ℝ) = subintervalMode 0 lam (hingedLeftEmbed v.1) x := fun x hx ↦ by
      have hx' : x ∈ P.closedSubinterval 0 := ⟨by rw [hnode0]; exact hx.1, hx.2⟩
      have ht := hrep v 0 ⟨x, hx'⟩
      have hrep0 : repValL P 0 (toE v).1.1.toPiecewiseH2 ⟨x, hx'⟩ = 0 := by
        change repValL P 0 (F v).1.1.toPiecewiseH2 ⟨x, hx'⟩ = 0; rw [hv0]; simp
      rw [chainTransitionMatrix_zero, Matrix.one_mulVec, hnode0] at ht; exact hrep0.symm.trans ht
    obtain ⟨_, _, huniq⟩ := existsUnique_subintervalMode_of_ode hlt0 hlam
      (contDiffOn_const (c := 0)) (fun _ _ ↦ by simp)
    have hemb0 : hingedLeftEmbed v.1 = 0 :=
      (huniq (hingedLeftEmbed v.1) hzero).trans (huniq 0 fun _ _ ↦ by simp).symm
    exact Subtype.ext (hingedLeftEmbed_injective (hemb0.trans (by ext k; fin_cases k <;> simp)))
  · intro u
    let c := fun i ↦ (existsUnique_subintervalMode_of_mem_crackedEigenspace P θ hlam u.2 i).choose
    have hc : ∀ i (t : P.closedSubinterval i),
        repValL P i u.1.1.toPiecewiseH2 t = subintervalMode (P.node i.castSucc) lam (c i) t.1 :=
      fun i ↦ (existsUnique_subintervalMode_of_mem_crackedEigenspace P θ hlam u.2 i).choose_spec.1
    have hderiv := fun i t ↦ mode_derivatives_of_mem_crackedEigenspace P θ u.2 i (hc i) t
    obtain ⟨hu0, hupi, hm0, hmpi, hju, hshear, hjmom, hspr, -⟩ :=
      boundary_and_crack_conditions_of_mem_operatorDomain P hθ u.1
    have hleft : subintervalMode 0 lam (c 0) 0 = 0 ∧
        iteratedDeriv 2 (subintervalMode 0 lam (c 0)) 0 = 0 := by
      let t0 : P.closedSubinterval 0 := ⟨0, P.zero_mem_closedSubinterval_zero⟩
      have heq0 := (hc 0 t0).symm.trans
        (by rw [← u.1.1.evalVal_eq_repValL 0 P.zero_mem_closedSubinterval_zero, hu0])
      have hd20 := (hderiv 0 t0).2.1.symm.trans (by rw [← leftZeroValL_apply, hm0])
      dsimp only [t0] at heq0 hd20; rw [hnode0] at heq0 hd20; exact ⟨heq0, hd20⟩
    obtain ⟨v0, hv0⟩ := (hingedLeft_iff_exists_hingedLeftEmbed hlam (c 0)).1 hleft
    have hstep : ∀ j : Fin m, c j.succ = (transitionMatrix P θ lam j).mulVec (c j.castSucc) :=
      fun j ↦ by
        rw [coeffNext_eq_transitionMatrix_mulVec_iff P θ hlam j]
        let tR : P.closedSubinterval j.succ := ⟨_, P.crackPoint_mem_closedSubinterval_succ j⟩
        let tL : P.closedSubinterval j.castSucc :=
          ⟨_, P.crackPoint_mem_closedSubinterval_castSucc j⟩
        have hcp : P.node j.succ.castSucc = P.crackPoint j := (P.crackPoint_def j).symm
        have hcR := hc j.succ tR; dsimp only [tR] at hcR; rw [hcp] at hcR
        obtain ⟨hd1R, hd2R, hd3R⟩ := hderiv j.succ tR; dsimp only [tR] at hd1R hd2R hd3R
        rw [hcp] at hd1R hd2R hd3R; obtain ⟨hd1L, hd2L, hd3L⟩ := hderiv j.castSucc tL
        refine ⟨hcR.symm.trans ((sub_eq_zero.mp (by rw [← jumpValL_apply]; exact hju j)).trans
            (hc j.castSucc tL)),
          by rw [← hd1R, ← hd1L, ← hd2R, ← jumpDeriv1L_apply, ← VSpace.jumpDeriv1_def]
             exact hspr j,
          hd2R.symm.trans ((sub_eq_zero.mp (by rw [← jumpValL_apply]; exact hjmom j)).trans hd2L),
          hd3R.symm.trans ((sub_eq_zero.mp
            (by rw [← jumpDeriv1L_apply]; exact hshear j)).trans hd3L)⟩
    have hchain := (chainTransitionMatrix_iff P θ lam c).1 hstep
    have hv0_ker : v0 ∈ hingedTransitionKernel P θ lam := by
      rw [mem_hingedTransitionKernel_iff, hingedTransitionMatrix_mulVec, ← hv0,
        ← totalTransitionMatrix_eq_of_step P θ lam hstep, rightBoundaryMatrix_mulVec_eq_zero_iff]
      let tPi : P.closedSubinterval (Fin.last m) := ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩
      exact ⟨(hc (Fin.last m) tPi).symm.trans
          (by rw [← u.1.1.evalVal_eq_repValL (Fin.last m) P.pi_mem_closedSubinterval_last, hupi]),
        (hderiv (Fin.last m) tPi).2.1.symm.trans (by rw [← rightPiValL_apply, hmpi])⟩
    refine ⟨⟨v0, hv0_ker⟩, eq_of_repValL_eq_crackedEigenspace fun i t ↦ ?_⟩
    change repValL P i (toE ⟨v0, hv0_ker⟩).1.1.toPiecewiseH2 t = _
    rw [hrep, hc i t, ← hv0, ← hchain i]
/-- Subinterval evaluation formula for `transitionEigenspaceEquiv`. -/
theorem repValL_transitionEigenspaceEquiv {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {lam : ℝ} (hlam : 0 < lam) (v : hingedTransitionKernel P θ lam)
    (i : Fin (m + 1)) (t : P.closedSubinterval i) :
    repValL P i (transitionEigenspaceEquiv P hθ hlam v).1.1.toPiecewiseH2 t =
      subintervalMode (P.node i.castSucc) lam
        ((chainTransitionMatrix P θ lam i).mulVec (hingedLeftEmbed v.1)) t.1 :=
  (exists_eigenfunction_of_hingedTransitionKernel P hθ hlam v).choose_spec i t
private lemma exists_ne_zero_mem_iff_of_linearEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {K : Submodule ℝ V} {E : Submodule ℝ W} (e : K ≃ₗ[ℝ] E) :
    (∃ u ∈ E, u ≠ 0) ↔ ∃ v : V, v ≠ 0 ∧ v ∈ K :=
  ⟨fun ⟨u, hu, hne⟩ ↦ ⟨(e.symm ⟨u, hu⟩).1, fun h0 ↦ hne (by
      simpa using congrArg Subtype.val ((e.symm.map_eq_zero_iff).mp (Subtype.ext h0))),
    (e.symm ⟨u, hu⟩).2⟩, fun ⟨v, hv_ne, hv_ker⟩ ↦ ⟨(e ⟨v, hv_ker⟩).1, (e ⟨v, hv_ker⟩).2, fun h ↦
      hv_ne (congrArg Subtype.val (e.map_eq_zero_iff.mp (Subtype.ext h)))⟩⟩
/-- **Transition-matrix eigenvalue theorem:** for positive crack flexibilities `hθ` and `0 < lam`,
`lam ^ 4` is an eigenvalue of `𝒜` iff `(hingedTransitionMatrix P θ lam).det = 0`. -/
theorem exists_ne_zero_mem_crackedEigenspace_iff_hingedTransitionMatrix_det_eq_zero {m : ℕ}
    (P : CrackPartition m) {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) {lam : ℝ} (hlam : 0 < lam) :
    (∃ u ∈ crackedEigenspace P θ (lam ^ 4), u ≠ 0) ↔
      (hingedTransitionMatrix P θ lam).det = 0 := by
  rw [hingedTransitionMatrix_det_eq_zero_iff]
  exact exists_ne_zero_mem_iff_of_linearEquiv (transitionEigenspaceEquiv P hθ hlam)
/-- Every `spectralRoot P hθ k` annihilates `(hingedTransitionMatrix P θ _).det`. -/
theorem hingedTransitionMatrix_det_spectralRoot_eq_zero {m : ℕ} (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) :
    (hingedTransitionMatrix P θ (spectralRoot P hθ k)).det = 0 := by
  rw [← exists_ne_zero_mem_crackedEigenspace_iff_hingedTransitionMatrix_det_eq_zero P hθ
    (spectralRoot_pos P hθ k)]; exact ⟨spectralEigenfunction P hθ k, by
      rw [← spectralEigenvalue_def]; exact spectralEigenfunction_mem_crackedEigenspace P hθ k,
    spectralEigenfunction_ne_zero P hθ k⟩
/-- Every variational eigenspace `crackedEigenspace P θ (lam ^ 4)` (`0 < lam`) has dimension `≤ 2`.
-/
theorem finrank_crackedEigenspace_le_two {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {lam : ℝ} (hlam : 0 < lam) :
    Module.finrank ℝ (crackedEigenspace P θ (lam ^ 4)) ≤ 2 := by
  rw [← (transitionEigenspaceEquiv P hθ hlam).finrank_eq]
  exact (Submodule.finrank_le (hingedTransitionKernel P θ lam)).trans_eq (by simp)

/-! ### Section 4: Modified Shifrin Method, Determinant Theorem, and Normalization -/

/-- Nullspace submodule of the `(m + 4) × (m + 4)` Modified Shifrin matrix `shifrinMatrix P θ lam`.
-/
@[expose] def shifrinKernel {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ) :
    Submodule ℝ (Fin m ⊕ Fin 4 → ℝ) := LinearMap.ker (Matrix.mulVecLin (shifrinMatrix P θ lam))
/-- Definitional formula for `shifrinKernel`. -/
theorem shifrinKernel_def {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ) :
    shifrinKernel P θ lam = LinearMap.ker (Matrix.mulVecLin (shifrinMatrix P θ lam)) := rfl
/-- Membership in `shifrinKernel P θ lam` holds iff `(shifrinMatrix P θ lam).mulVec x = 0`. -/
@[simp, grind =] theorem mem_shifrinKernel_iff {m : ℕ} {P : CrackPartition m} {θ : Fin m → ℝ}
    {lam : ℝ} {x : Fin m ⊕ Fin 4 → ℝ} :
    x ∈ shifrinKernel P θ lam ↔ (shifrinMatrix P θ lam).mulVec x = 0 := Iff.rfl

private lemma deriv2H_ofContDiffOn_eq_valH_of_evalVal {m : ℕ} (P : CrackPartition m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (hf0 : f 0 = 0) (hfpi : f Real.pi = 0)
    (w : VSpace P) (hfw : ∀ x ∈ Set.Icc 0 Real.pi, deriv (deriv f) x = w.evalVal x) :
    (VSpace.ofContDiffOn P hf hf0 hfpi).deriv2H = w.valH := by
  ext1 i; apply Lp.ext
  filter_upwards [VSpace.deriv2H_ofContDiffOn_ae P hf hf0 hfpi i, repValL_ae_eq P i w.toPiecewiseH2,
    ae_restrict_mem (measurableSet_Ioo : MeasurableSet (P.subinterval i))] with t ht1 ht2 hti
  have hts : t ∈ P.closedSubinterval i := ⟨hti.1.le, hti.2.le⟩
  rw [ht1, hfw t (P.closedSubinterval_subset_Icc i hts), VSpace.valH_def, ht2,
    projIcc_of_mem (P.node_lt_succ i).le hts, ← w.evalVal_eq_repValL i hts]
private lemma exists_eigenfunction_of_shifrinKernel {m : ℕ} (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) (lam : ℝ) (x : shifrinKernel P θ lam) :
    let delta : Fin m → ℝ := x.1 ∘ Sum.inl; let coeff : Fin 4 → ℝ := x.1 ∘ Sum.inr
    let φS := shifrinSmoothSol P lam delta coeff
    ∃ u : crackedEigenspace P θ (lam ^ 4),
      (∀ t ∈ Set.Icc 0 Real.pi, u.1.1.smoothPart.evalVal t = φS t) ∧
      u.1.1.linearPart = ∑ j : Fin m, delta j • VSpace.tent P j ∧ u.1.1.jumpDeriv1 = delta ∧
      (∀ t ∈ Set.Icc 0 Real.pi,
        u.1.1.evalVal t = φS t + ∑ j : Fin m, delta j * tentFun P j t) := by
  intro delta coeff φS
  have hmul0 : (shifrinMatrix P θ lam).mulVec (Sum.elim delta coeff) = 0 := by
    rw [Sum.elim_comp_inl_inr x.1]; exact x.2
  obtain ⟨hjmp_eq, hφ0, hd2_0, hφpi, hd2_pi⟩ :=
    (shifrinMatrix_mulVec_eq_zero_iff P θ lam delta coeff).mp hmul0
  have hφ_cd4 : ContDiff ℝ 4 φS := contDiff_shifrinSmoothSol P lam delta coeff
  have hφ_cd2 : ContDiffOn ℝ 2 φS (Set.Icc 0 Real.pi) := (hφ_cd4.of_le (by norm_num)).contDiffOn
  have hd2φ_cd : ContDiff ℝ 2 (iteratedDeriv 2 φS) := by
    rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv' 2 2 hφ_cd4
  let u_s : VSpace P := VSpace.ofContDiffOn P hφ_cd2 hφ0 hφpi
  let u_l : VSpace P := ∑ j : Fin m, delta j • VSpace.tent P j; let uV : VSpace P := u_s + u_l
  let mV : VSpace P := VSpace.ofContDiffOn P hd2φ_cd.contDiffOn hd2_0 hd2_pi
  have hus_mem := VSpace.ofContDiffOn_mem_smoothSubmodule P hφ_cd2 hφ0 hφpi
  have hul_mem : u_l ∈ piecewiseLinearSubmodule P :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (tent_mem_piecewiseLinearSubmodule P j)
  obtain ⟨hus_eq, hul_eq⟩ := smoothPart_and_linearPart_eq_of_add_eq P hus_mem hul_mem rfl
  have huV_jmp : ∀ k : Fin m, uV.jumpDeriv1 k = delta k := fun k ↦ by
    dsimp only [uV, u_s, u_l]; rw [VSpace.jumpDeriv1_add,
      VSpace.jumpDeriv1_ofContDiffOn P hφ_cd2 hφ0 hφpi k, zero_add, VSpace.jumpDeriv1_sum]
    simp_rw [VSpace.jumpDeriv1_smul, VSpace.jumpDeriv1_tent, mul_ite, mul_one, mul_zero]; simp
  have heval_uV : ∀ t ∈ Set.Icc 0 Real.pi,
      uV.evalVal t = φS t + ∑ j : Fin m, delta j * tentFun P j t := fun t ht ↦ by
    dsimp only [uV, u_s, u_l]
    rw [VSpace.evalVal_add, VSpace.evalVal_ofContDiffOn P hφ_cd2 hφ0 hφpi ht, VSpace.evalVal_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [VSpace.evalVal_smul, ← tentFun_eq_tent_evalVal P j t ht]
  have hm_val : valH P mV.toPiecewiseH2 = uV.deriv2H := by
    rw [← VSpace.valH_def, show uV.deriv2H = u_s.deriv2H by dsimp only [uV]; rw [VSpace.deriv2H_add,
      (mem_piecewiseLinearSubmodule_iff P).mp hul_mem, add_zero]]
    exact (deriv2H_ofContDiffOn_eq_valH_of_evalVal P hφ_cd2 hφ0 hφpi mV fun x hx ↦ by
      rw [VSpace.evalVal_ofContDiffOn P hd2φ_cd.contDiffOn hd2_0 hd2_pi hx,
        iteratedDeriv_succ, iteratedDeriv_one]).symm
  have hm_shear : ∀ j : Fin m, jumpDeriv1L P j mV.toPiecewiseH2 = 0 := fun j ↦ by
    simpa only [VSpace.jumpDeriv1_def] using
      VSpace.jumpDeriv1_ofContDiffOn P hd2φ_cd.contDiffOn hd2_0 hd2_pi j
  have hm_spring : ∀ j : Fin m, uV.jumpDeriv1 j =
      θ j * repValL P j.succ mV.toPiecewiseH2
        ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ :=
    fun j ↦ by
      rw [← mV.evalVal_eq_repValL j.succ (P.crackPoint_mem_closedSubinterval_succ j),
        VSpace.evalVal_ofContDiffOn P hd2φ_cd.contDiffOn hd2_0 hd2_pi
          ⟨(P.crackPoint_pos j).le, (P.crackPoint_lt_pi j).le⟩, huV_jmp j]
      linarith [hjmp_eq j]
  obtain ⟨hu_dom, hact⟩ := mem_operatorDomain_of_bendingMoment P hθ hm_val
    mV.leftZeroVal_eq_zero mV.rightPiVal_eq_zero hm_shear mV.jumpVal_eq_zero hm_spring
  have hd2_m : deriv2H P mV.toPiecewiseH2 = (lam ^ 4) • uV.valH := by
    rw [← VSpace.deriv2H_def, ← VSpace.valH_smul]
    exact deriv2H_ofContDiffOn_eq_valH_of_evalVal P hd2φ_cd.contDiffOn hd2_0 hd2_pi
      ((lam ^ 4) • uV) fun x hx ↦ by
        rw [← iteratedDeriv_succ, ← iteratedDeriv_succ, show (2 + 1 + 1 : ℕ) = 4 from rfl,
          iteratedDeriv_four_shifrinSmoothSol, VSpace.evalVal_smul, heval_uV x hx]; ring
  refine ⟨⟨⟨uV, hu_dom⟩, by rw [mem_crackedEigenspace_iff, hact, hd2_m]⟩,
    fun t ht ↦ ?_, hul_eq.symm, funext huV_jmp, heval_uV⟩
  change uV.smoothPart.evalVal t = φS t; rw [← hus_eq]
  exact VSpace.evalVal_ofContDiffOn P hφ_cd2 hφ0 hφpi ht
private lemma evalVal_eq_zero_add_integral {m : ℕ} {P : CrackPartition m} (v : VSpace P)
    {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    v.evalVal x = v.evalVal 0 + ∫ t in (0 : ℝ)..x, v.evalDeriv1 t := by
  have h := v.integral_deriv1_eq_evalVal_sub le_rfl hx.1 hx.2
  rw [← VSpace.deriv1L2_def, integral_congr_ae_Ioo v.deriv1L2_ae_eq_evalDeriv1 hx] at h; linarith
private lemma evalDeriv1_eq_zero_add_integral {m : ℕ} {P : CrackPartition m} (v : VSpace P)
    (hj : ∀ j : Fin m, v.jumpDeriv1 j = 0) {g : ℝ → ℝ}
    (hg : (v.deriv2L2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] g)
    {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    v.evalDeriv1 x = v.evalDeriv1 0 + ∫ t in (0 : ℝ)..x, g t := by
  have h := v.integral_deriv2_eq_evalDeriv1_sub_sum_jump le_rfl hx.1 hx.2
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < P.crackPoint j ∧ P.crackPoint j ≤ x),
      v.jumpDeriv1 j = 0 := Finset.sum_eq_zero fun j _ ↦ hj j
  rw [hsum, sub_zero, ← VSpace.deriv2L2_def, integral_congr_ae_Ioo hg hx] at h; linarith

/-- **Global `C⁴` regularity and nonhomogeneous ODE of the smooth Shifrin component:** for any
`u ∈ crackedEigenspace P θ (lam ^ 4)` (`0 < lam`, `hθ : ∀ j, 0 < θ j`), `u.1.smoothPart.evalVal`
is `ContDiffOn ℝ 4` on `[0, π]` and agrees on `[0, π]` with
`shifrinSmoothSol P lam u.1.jumpDeriv1 coeff` for a unique `coeff : Fin 4 → ℝ` satisfying
`(shifrinMatrix P θ lam).mulVec (Sum.elim u.1.jumpDeriv1 coeff) = 0`. -/
theorem existsUnique_shifrinSmoothSol_of_mem_crackedEigenspace {m : ℕ} (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) {lam : ℝ} (hlam : 0 < lam)
    {u : operatorDomain P θ} (hu : u ∈ crackedEigenspace P θ (lam ^ 4)) :
    ContDiffOn ℝ 4 u.1.smoothPart.evalVal (Set.Icc 0 Real.pi) ∧ ∃! coeff : Fin 4 → ℝ,
      (∀ x ∈ Set.Icc 0 Real.pi,
        u.1.smoothPart.evalVal x = shifrinSmoothSol P lam u.1.jumpDeriv1 coeff x) ∧
        (shifrinMatrix P θ lam).mulVec (Sum.elim u.1.jumpDeriv1 coeff) = 0 := by
  let us : VSpace P := u.1.smoothPart; let m₂ : PiecewiseH2 P := bendingMomentH2 P θ u
  obtain ⟨-, -, hm0, hmpi, -, hshear, hjmom, hspr, -⟩ :=
    boundary_and_crack_conditions_of_mem_operatorDomain P hθ u
  let mV : VSpace P := ⟨⟨m₂, (mem_vSubmodule_iff P m₂).2 ⟨hm0, hmpi, hjmom⟩⟩⟩
  let s : Set ℝ := Set.Icc 0 Real.pi
  let g₄ := fun x ↦ lam ^ 4 * us.evalVal x + lam ^ 4 * ∑ j : Fin m, u.1.jumpDeriv1 j * tentFun P j x
  have hlin_cont : ContinuousOn (fun x ↦ ∑ j : Fin m, u.1.jumpDeriv1 j * tentFun P j x) s :=
    u.1.linearPart.continuousOn_evalVal.congr fun x hx ↦ (u.1.evalVal_linearPart hx).symm
  have hg₄_cont : ContinuousOn g₄ s :=
    (continuousOn_const.mul us.continuousOn_evalVal).add (continuousOn_const.mul hlin_cont)
  have hmV_ae : (us.deriv2L2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] mV.evalVal := by
    have hd2 : us.deriv2L2 = mV.valL2 := by
      rw [VSpace.deriv2L2_def, VSpace.valL2_def, u.1.deriv2H_smoothPart,
        ← valH_bendingMomentH2 P θ u]; rfl
    rw [hd2]; exact mV.valL2_ae_eq_evalVal
  have hg₄_ae : (mV.deriv2L2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] g₄ := by
    have hd2_eq : mV.deriv2L2 = (lam ^ 4) • u.1.valL2 := by
      rw [VSpace.deriv2L2_def, VSpace.valL2_def, ← map_smul]; congr 1
      change deriv2H P m₂ = (lam ^ 4) • u.1.valH
      rw [deriv2H_bendingMomentH2 P θ u, mem_crackedEigenspace_iff.mp hu]
    rw [hd2_eq]; filter_upwards [Lp.coeFn_smul (lam ^ 4) u.1.valL2, u.1.valL2_ae_eq_evalVal,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 Real.pi))] with t ht1 ht2 hti
    have hsplit : u.1.evalVal t =
        us.evalVal t + ∑ j : Fin m, u.1.jumpDeriv1 j * tentFun P j t := by
      conv_lhs => rw [← u.1.smoothPart_add_linearPart]
      rw [VSpace.evalVal_add, u.1.evalVal_linearPart ⟨hti.1.le, hti.2.le⟩]
    rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, hsplit]; dsimp only [g₄]; ring
  obtain ⟨hcd, -, e2, -, e4⟩ := contDiffOn_four_of_integral_chain_Icc Real.pi_pos hg₄_cont
    (fun _ hx ↦ evalVal_eq_zero_add_integral us hx)
    (fun _ hx ↦ evalDeriv1_eq_zero_add_integral us u.1.jumpDeriv1_smoothPart hmV_ae hx)
    (fun _ hx ↦ evalVal_eq_zero_add_integral mV hx)
    (fun _ hx ↦ evalDeriv1_eq_zero_add_integral mV hshear hg₄_ae hx)
  obtain ⟨coeff, hcoeff, huniq⟩ := existsUnique_shifrinSmoothSol_of_ode P hlam u.1.jumpDeriv1 hcd
    (fun x hx ↦ e4 hx)
  have hmul : (shifrinMatrix P θ lam).mulVec (Sum.elim u.1.jumpDeriv1 coeff) = 0 := by
    let φS := shifrinSmoothSol P lam u.1.jumpDeriv1 coeff
    have hd2_eq_mV : ∀ x ∈ s, iteratedDeriv 2 φS x = mV.evalVal x := fun x hx ↦ by
      rw [← iteratedDerivWithin_eq_iteratedDeriv (n := 2) (uniqueDiffOn_Icc Real.pi_pos)
          ((contDiff_shifrinSmoothSol P lam u.1.jumpDeriv1 coeff).of_le (by norm_num)).contDiffAt
          hx, ← iteratedDerivWithin_congr (n := 2) hcoeff hx]; exact e2 hx
    rw [shifrinMatrix_mulVec_eq_zero_iff]
    refine ⟨fun j ↦ ?_, (hcoeff 0 ⟨le_rfl, Real.pi_pos.le⟩).symm.trans us.evalVal_zero_point,
      (hd2_eq_mV 0 ⟨le_rfl, Real.pi_pos.le⟩).trans mV.evalVal_zero_point,
      (hcoeff Real.pi ⟨Real.pi_pos.le, le_rfl⟩).symm.trans us.evalVal_pi,
      (hd2_eq_mV Real.pi ⟨Real.pi_pos.le, le_rfl⟩).trans mV.evalVal_pi⟩
    have hcp : P.crackPoint j ∈ s := ⟨(P.crackPoint_pos j).le, (P.crackPoint_lt_pi j).le⟩
    have hspr' : u.1.jumpDeriv1 j =
        θ j * repValL P j.succ mV.toPiecewiseH2
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ := hspr j
    rw [hd2_eq_mV (P.crackPoint j) hcp,
      mV.evalVal_eq_repValL j.succ (P.crackPoint_mem_closedSubinterval_succ j), hspr', sub_self]
  exact ⟨hcd, coeff, ⟨hcoeff, hmul⟩, fun c' hc' ↦ huniq c' hc'.1⟩
private lemma eq_of_evalVal_eq_crackedEigenspace {m : ℕ} {P : CrackPartition m} {θ : Fin m → ℝ}
    {mu : ℝ} {u v : crackedEigenspace P θ mu}
    (h : ∀ t ∈ Set.Icc 0 Real.pi, u.1.1.evalVal t = v.1.1.evalVal t) : u = v := by
  apply Subtype.ext; apply Subtype.ext; apply embedH_injective P
  rw [embedH_apply, embedH_apply]; apply (l2IntervalEquiv P).symm.injective
  rw [← VSpace.valL2_def, ← VSpace.valL2_def]; apply Lp.ext
  filter_upwards [u.1.1.valL2_ae_eq_evalVal, v.1.1.valL2_ae_eq_evalVal,
    ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 Real.pi))] with t ht1 ht2 hti
  rw [ht1, ht2, h t ⟨hti.1.le, hti.2.le⟩]

/-- **Modified Shifrin eigenspace isomorphism:** for positive crack flexibilities `hθ` and
`0 < lam`, `shifrinKernel P θ lam` is linearly isomorphic to `crackedEigenspace P θ (lam ^ 4)`. -/
def shifrinEigenspaceEquiv {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {lam : ℝ} (hlam : 0 < lam) :
    shifrinKernel P θ lam ≃ₗ[ℝ] crackedEigenspace P θ (lam ^ 4) := by
  let toE := fun x : shifrinKernel P θ lam ↦
    (exists_eigenfunction_of_shifrinKernel P hθ lam x).choose
  have hspec := fun x : shifrinKernel P θ lam ↦
    (exists_eigenfunction_of_shifrinKernel P hθ lam x).choose_spec
  let S : shifrinKernel P θ lam →ₗ[ℝ] crackedEigenspace P θ (lam ^ 4) :=
    { toFun := toE
      map_add' x y := eq_of_evalVal_eq_crackedEigenspace fun t ht ↦ by
        change (toE (x + y)).1.1.evalVal t = ((toE x).1.1 + (toE y).1.1).evalVal t
        rw [VSpace.evalVal_add, (hspec x).2.2.2 t ht, (hspec y).2.2.2 t ht,
          (hspec (x + y)).2.2.2 t ht,
          show ((x + y).1 ∘ Sum.inl) = (x.1 ∘ Sum.inl) + (y.1 ∘ Sum.inl) from rfl,
          show ((x + y).1 ∘ Sum.inr) = (x.1 ∘ Sum.inr) + (y.1 ∘ Sum.inr) from rfl]
        simp only [shifrinSmoothSol_def, shifrinComplementary_add, shifrinParticular_def,
          Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]; ring
      map_smul' a x := eq_of_evalVal_eq_crackedEigenspace fun t ht ↦ by
        rw [RingHom.id_apply]; change (toE (a • x)).1.1.evalVal t = (a • (toE x).1.1).evalVal t
        rw [VSpace.evalVal_smul, (hspec x).2.2.2 t ht, (hspec (a • x)).2.2.2 t ht,
          show ((a • x).1 ∘ Sum.inl) = a • (x.1 ∘ Sum.inl) from rfl,
          show ((a • x).1 ∘ Sum.inr) = a • (x.1 ∘ Sum.inr) from rfl]
        simp only [shifrinSmoothSol_def, shifrinComplementary_smul, shifrinParticular_def,
          Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc, mul_left_comm] }
  refine LinearEquiv.ofBijective S ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro x hx0; obtain ⟨hs, _, hjmp, _⟩ := hspec x
    have hu0 : (toE x).1.1 = 0 := by change (S x).1.1 = 0; rw [hx0]; rfl
    have hd0 : x.1 ∘ Sum.inl = 0 := by rw [← hjmp, hu0]; ext j; simp
    have hs0 : ∀ t ∈ Set.Icc 0 Real.pi, (0 : ℝ) = shifrinSmoothSol P lam 0 (x.1 ∘ Sum.inr) t :=
      fun t ht ↦ by
        have h1 := hs t ht; rwa [hu0, VSpace.smoothPart_zero, VSpace.evalVal_zero, hd0] at h1
    obtain ⟨_, _, huniq⟩ := existsUnique_shifrinSmoothSol_of_ode P hlam 0
      (contDiffOn_const (c := 0)) (fun _ _ ↦ by simp)
    have hc0 : x.1 ∘ Sum.inr = 0 := (huniq (x.1 ∘ Sum.inr) hs0).trans
      (huniq 0 fun _ _ ↦ by simp [shifrinSmoothSol_def, shifrinParticular_def]).symm
    apply Subtype.ext; rw [← Sum.elim_comp_inl_inr x.1, hd0, hc0]; ext k; rcases k <;> rfl
  · intro u; obtain ⟨_, coeff, ⟨hcoeff, hmul⟩, _⟩ :=
      existsUnique_shifrinSmoothSol_of_mem_crackedEigenspace P hθ hlam u.2
    let x : shifrinKernel P θ lam := ⟨Sum.elim u.1.1.jumpDeriv1 coeff, hmul⟩
    refine ⟨x, eq_of_evalVal_eq_crackedEigenspace fun t ht ↦ ?_⟩
    change (toE x).1.1.evalVal t = u.1.1.evalVal t
    have hsplit : u.1.1.evalVal t = u.1.1.smoothPart.evalVal t + u.1.1.linearPart.evalVal t := by
      conv_lhs => rw [← u.1.1.smoothPart_add_linearPart]; exact VSpace.evalVal_add _ _ t
    rw [(hspec x).2.2.2 t ht, hsplit, hcoeff t ht, u.1.1.evalVal_linearPart ht]; rfl
/-- Reconstruction properties of `shifrinEigenspaceEquiv`. -/
theorem shifrinEigenspaceEquiv_parts {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {lam : ℝ} (hlam : 0 < lam) (x : shifrinKernel P θ lam) :
    let u := (shifrinEigenspaceEquiv P hθ hlam x).1.1
    let delta : Fin m → ℝ := x.1 ∘ Sum.inl; let coeff : Fin 4 → ℝ := x.1 ∘ Sum.inr
    (∀ t ∈ Set.Icc 0 Real.pi, u.smoothPart.evalVal t = shifrinSmoothSol P lam delta coeff t) ∧
      u.linearPart = ∑ j : Fin m, delta j • VSpace.tent P j ∧ u.jumpDeriv1 = delta := by
  obtain ⟨hs, hl, hj, -⟩ := (exists_eigenfunction_of_shifrinKernel P hθ lam x).choose_spec
  exact ⟨hs, hl, hj⟩
/-- **Modified Shifrin determinant theorem:** for positive crack flexibilities `hθ` and `0 < lam`,
`lam ^ 4` is an eigenvalue of `𝒜` iff `(shifrinMatrix P θ lam).det = 0`. -/
theorem exists_ne_zero_mem_crackedEigenspace_iff_shifrinMatrix_det_eq_zero {m : ℕ}
    (P : CrackPartition m) {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) {lam : ℝ} (hlam : 0 < lam) :
    (∃ u ∈ crackedEigenspace P θ (lam ^ 4), u ≠ 0) ↔ (shifrinMatrix P θ lam).det = 0 := by
  rw [shifrinMatrix_det_eq_zero_iff]
  exact exists_ne_zero_mem_iff_of_linearEquiv (shifrinEigenspaceEquiv P hθ hlam)
/-- Equivalence of the Modified Shifrin and transition-matrix determinant criteria (`0 < lam`). -/
theorem shifrinMatrix_det_eq_zero_iff_hingedTransitionMatrix_det_eq_zero {m : ℕ}
    (P : CrackPartition m) {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) {lam : ℝ} (hlam : 0 < lam) :
    (shifrinMatrix P θ lam).det = 0 ↔ (hingedTransitionMatrix P θ lam).det = 0 := by
  rw [← exists_ne_zero_mem_crackedEigenspace_iff_shifrinMatrix_det_eq_zero P hθ hlam,
    exists_ne_zero_mem_crackedEigenspace_iff_hingedTransitionMatrix_det_eq_zero P hθ hlam]
/-- Every `spectralRoot P hθ k` annihilates `(shifrinMatrix P θ _).det`. -/
theorem shifrinMatrix_det_spectralRoot_eq_zero {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) :
    (shifrinMatrix P θ (spectralRoot P hθ k)).det = 0 := by
  rw [shifrinMatrix_det_eq_zero_iff_hingedTransitionMatrix_det_eq_zero P hθ
    (spectralRoot_pos P hθ k)]; exact hingedTransitionMatrix_det_spectralRoot_eq_zero P hθ k
/-- **Infinitude of positive Shifrin determinant roots:** for positive flexibilities `hθ`,
`(shifrinMatrix P θ lam).det = 0` possesses infinitely many roots `lam > 0`. -/
theorem infinite_shifrinMatrix_det_eq_zero {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) :
    { lam : ℝ | 0 < lam ∧ (shifrinMatrix P θ lam).det = 0 }.Infinite := fun hfin ↦ by
  have hsub : Set.range (spectralRoot P hθ) ⊆
      { lam : ℝ | 0 < lam ∧ (shifrinMatrix P θ lam).det = 0 } := by
    rintro _ ⟨k, rfl⟩
    exact ⟨spectralRoot_pos P hθ k, shifrinMatrix_det_spectralRoot_eq_zero P hθ k⟩
  obtain ⟨M, hM⟩ := (hfin.subset hsub).bddAbove
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_spectralRoot_atTop P hθ)) (M + 1)
  linarith [hM ⟨N, rfl⟩, hN N le_rfl]
/-- Normalization of a nonzero `u ∈ crackedEigenspace P θ mu` has unit `HSpace P` norm. -/
theorem normalize_mem_crackedEigenspace_and_norm_eq_one {m : ℕ} {P : CrackPartition m}
    {θ : Fin m → ℝ} {mu : ℝ} {u : operatorDomain P θ} (hu : u ∈ crackedEigenspace P θ mu)
    (hne : u ≠ 0) :
    (‖u.1.valH‖)⁻¹ • u ∈ crackedEigenspace P θ mu ∧ ‖((‖u.1.valH‖)⁻¹ • u).1.valH‖ = 1 := by
  have hpos : 0 < ‖u.1.valH‖ := norm_valH_pos_of_ne_zero hne; refine ⟨Submodule.smul_mem _ _ hu, ?_⟩
  rw [Submodule.coe_smul, VSpace.valH_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
/-- **Uniqueness up to sign of `H`-normalized eigenfunctions:** in any 1-dimensional variational
eigenspace, any two eigenfunctions of unit `HSpace P` norm are equal up to sign. -/
theorem eq_or_eq_neg_of_finrank_eq_one_of_norm_valH_eq_one {m : ℕ} {P : CrackPartition m}
    {θ : Fin m → ℝ} {mu : ℝ} (hdim : Module.finrank ℝ (crackedEigenspace P θ mu) = 1)
    {u v : operatorDomain P θ} (hu : u ∈ crackedEigenspace P θ mu)
    (hv : v ∈ crackedEigenspace P θ mu) (hnu : ‖u.1.valH‖ = 1) (hnv : ‖v.1.valH‖ = 1) :
    v = u ∨ v = -u := by
  have : Module.Finite ℝ (crackedEigenspace P θ mu) := Module.finite_of_finrank_eq_succ hdim
  let uE : crackedEigenspace P θ mu := ⟨u, hu⟩
  have huE_ne : uE ≠ 0 := fun h0 ↦ by
    have hn := congrArg (fun z : crackedEigenspace P θ mu ↦ ‖z.1.1.valH‖) h0; simp [uE, hnu] at hn
  have hspan : Submodule.span ℝ ({uE} : Set (crackedEigenspace P θ mu)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton huE_ne).trans hdim.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ Submodule.mem_top : (⟨v, hv⟩ : crackedEigenspace P θ mu) ∈ _)
  have hvc : v = c • u := (congrArg Subtype.val hc).symm
  have habs : |c| = 1 := by
    have hn := congrArg (fun w : operatorDomain P θ ↦ ‖w.1.valH‖) hvc
    simpa only [Submodule.coe_smul, VSpace.valH_smul, norm_smul, Real.norm_eq_abs, hnu, hnv,
      mul_one] using hn.symm
  rcases (abs_eq (zero_le_one' ℝ)).mp habs with rfl | rfl
  · exact Or.inl (by simpa using hvc)
  · exact Or.inr (by simpa using hvc)

/-! ### Section 5: Uniform Arch Benchmark, Physical Spectrum, and Two-Crack Witness -/

private lemma contDiff_sin_nat_succ (n : ℕ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ Real.sin (((n : ℝ) + 1) * x)) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
private lemma sin_nat_succ_pi (n : ℕ) : Real.sin (((n : ℝ) + 1) * Real.pi) = 0 := by
  simpa only [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (n + 1)
private lemma deriv2_sin_nat_succ (n : ℕ) (x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ Real.sin (((n : ℝ) + 1) * y))) x =
      -((n : ℝ) + 1) ^ 2 * Real.sin (((n : ℝ) + 1) * x) := by
  have heq : (fun y : ℝ ↦ Real.sin (((n : ℝ) + 1) * y)) =
      subintervalMode 0 ((n : ℝ) + 1) ![1, 0, 0, 0] := by ext y; simp [subintervalMode_def]
  rw [heq, ← iteratedDeriv_one, ← iteratedDeriv_succ', iteratedDeriv_two_subintervalMode]; simp
/-- Classical sine mode `x ↦ sin((n + 1) x)` lifted to `VSpace CrackPartition.uniformPartition`. -/
def uniformSineMode (n : ℕ) : VSpace CrackPartition.uniformPartition :=
  VSpace.ofContDiffOn CrackPartition.uniformPartition
    ((contDiff_sin_nat_succ n).of_le (by simp)).contDiffOn (by simp) (sin_nat_succ_pi n)
/-- Pointwise evaluation of `uniformSineMode n` on `[0, π]`. -/
@[simp] theorem evalVal_uniformSineMode (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    (uniformSineMode n).evalVal x = Real.sin (((n : ℝ) + 1) * x) :=
  VSpace.evalVal_ofContDiffOn CrackPartition.uniformPartition
    ((contDiff_sin_nat_succ n).of_le (by simp)).contDiffOn (by simp) (sin_nat_succ_pi n) hx
private lemma uniformSineMode_mem_operatorDomain (θ : Fin 0 → ℝ) (n : ℕ) :
    ∃ hu : uniformSineMode n ∈ operatorDomain CrackPartition.uniformPartition θ,
      operatorActionH CrackPartition.uniformPartition θ ⟨uniformSineMode n, hu⟩ =
        (((n : ℝ) + 1) ^ 4) • (uniformSineMode n).valH := by
  let PU := CrackPartition.uniformPartition; let u := uniformSineMode n
  let mV : VSpace PU := (-(((n : ℝ) + 1) ^ 2)) • u
  have hd2_u : u.deriv2H = (-(((n : ℝ) + 1) ^ 2)) • u.valH := by
    rw [← VSpace.valH_smul]; exact deriv2H_ofContDiffOn_eq_valH_of_evalVal PU
      ((contDiff_sin_nat_succ n).of_le (by simp)).contDiffOn (by simp) (sin_nat_succ_pi n) mV
      fun x hx ↦ by rw [deriv2_sin_nat_succ, VSpace.evalVal_smul, evalVal_uniformSineMode n hx]
  have hm_val : valH PU mV.toPiecewiseH2 = u.deriv2H := by
    rw [hd2_u, ← VSpace.valH_def, VSpace.valH_smul]
  obtain ⟨hu_dom, hact⟩ := mem_operatorDomain_of_bendingMoment PU (fun j ↦ j.elim0) hm_val
    mV.leftZeroVal_eq_zero mV.rightPiVal_eq_zero
    (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  refine ⟨hu_dom, hact.trans ?_⟩; change mV.deriv2H = (((n : ℝ) + 1) ^ 4) • u.valH
  rw [VSpace.deriv2H_smul, hd2_u, smul_smul]; congr 1; ring
/-- Classical sine eigenfunction `x ↦ sin((n + 1) x)` in `operatorDomain` for the uniform arch. -/
def uniformSineEigenfunction (θ : Fin 0 → ℝ) (n : ℕ) :
    operatorDomain CrackPartition.uniformPartition θ :=
  ⟨uniformSineMode n, (uniformSineMode_mem_operatorDomain θ n).choose⟩
/-- **Uniform arch sine spectrum:** for `m = 0` and every `n : ℕ`, `uniformSineEigenfunction θ n`
is a nonzero eigenfunction at `((n + 1 : ℝ) ^ 4)` with value `sin((n + 1) x)` on `[0, π]`. -/
theorem uniformSineEigenfunction_mem_crackedEigenspace (θ : Fin 0 → ℝ) (n : ℕ) :
    uniformSineEigenfunction θ n ∈
        crackedEigenspace CrackPartition.uniformPartition θ (((n : ℝ) + 1) ^ 4) ∧
      uniformSineEigenfunction θ n ≠ 0 ∧ ∀ x ∈ Set.Icc 0 Real.pi,
        (uniformSineEigenfunction θ n).1.evalVal x = Real.sin (((n : ℝ) + 1) * x) := by
  refine ⟨mem_crackedEigenspace_iff.2 (uniformSineMode_mem_operatorDomain θ n).choose_spec,
    fun h0 ↦ ?_, fun x hx ↦ evalVal_uniformSineMode n hx⟩
  let x₀ : ℝ := Real.pi / (2 * ((n : ℝ) + 1))
  have hx₀ : x₀ ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hev := congrArg (fun w : operatorDomain CrackPartition.uniformPartition θ ↦
    w.1.evalVal x₀) h0; simp only [Submodule.coe_zero, VSpace.evalVal_zero] at hev
  have hmul : ((n : ℝ) + 1) * x₀ = Real.pi / 2 := by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [x₀]; field_simp
  change (uniformSineMode n).evalVal x₀ = 0 at hev
  rw [evalVal_uniformSineMode n hx₀, hmul, Real.sin_pi_div_two] at hev; norm_num at hev

/-- Physical natural beam frequencies `ω_k = naturalBeamFrequency L E I rho A (spectralRoot ...)`.
-/
@[expose] def spectralBeamFrequency {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (L E I rho A : ℝ) (k : ℕ) : ℝ :=
  naturalBeamFrequency L E I rho A (spectralRoot P hθ k)
/-- Definitional formula for `spectralBeamFrequency`. -/
theorem spectralBeamFrequency_def {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (L E I rho A : ℝ) (k : ℕ) : spectralBeamFrequency P hθ L E I rho A k
      = naturalBeamFrequency L E I rho A (spectralRoot P hθ k) := rfl
/-- Positivity of every physical natural beam frequency `spectralBeamFrequency`. -/
theorem spectralBeamFrequency_pos {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {L E I rho A : ℝ} (hL : 0 < L) (hE : 0 < E) (hI : 0 < I)
    (hrho : 0 < rho) (hA : 0 < A) (k : ℕ) : 0 < spectralBeamFrequency P hθ L E I rho A k := by
  rw [spectralBeamFrequency_def, naturalBeamFrequency_def]
  have hrt := spectralRoot_pos P hθ k
  have hts := beamTimeScale_pos hL hE hI hrho hA; rw [beamTimeScale_def] at hts; positivity
/-- Monotonicity of the sequence of physical natural beam frequencies `k ↦ ω_k`. -/
theorem monotone_spectralBeamFrequency {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {L E I rho A : ℝ} (hL : 0 < L) (hE : 0 < E) (hI : 0 < I)
    (hrho : 0 < rho) (hA : 0 < A) : Monotone (spectralBeamFrequency P hθ L E I rho A) :=
  fun a b hab ↦ by
    rw [spectralBeamFrequency_def, spectralBeamFrequency_def, naturalBeamFrequency_def,
      naturalBeamFrequency_def]
    have hpow : spectralRoot P hθ a ^ 2 ≤ spectralRoot P hθ b ^ 2 :=
      pow_le_pow_left₀ (spectralRoot_pos P hθ a).le (monotone_spectralRoot P hθ hab) 2
    have hc := (beamTimeScale_pos hL hE hI hrho hA).le; rw [beamTimeScale_def] at hc; nlinarith
/-- Divergence `ω_k → ∞` of the physical natural beam frequencies as `k → ∞`. -/
theorem tendsto_spectralBeamFrequency_atTop {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {L E I rho A : ℝ} (hL : 0 < L) (hE : 0 < E) (hI : 0 < I)
    (hrho : 0 < rho) (hA : 0 < A) : Tendsto (spectralBeamFrequency P hθ L E I rho A) atTop atTop :=
  by have heq : spectralBeamFrequency P hθ L E I rho A =
        fun k ↦ (spectralRoot P hθ k ^ 2) * beamTimeScale L E I rho A := by
       ext k; rw [spectralBeamFrequency_def, naturalBeamFrequency_def, beamTimeScale_def]; ring
     rw [heq]; exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
       (tendsto_spectralRoot_atTop P hθ)).atTop_mul_const (beamTimeScale_pos hL hE hI hrho hA)

/-- Rescaled `k`-th physical cracked-beam eigenmode `x ↦ r φ_k(π x / L)` on `(0, L)`. -/
@[expose] def physicalEigenmode {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (L I A : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  radiusOfGyration I A * (spectralEigenfunction P hθ k).1.evalVal (Real.pi * x / L)
/-- Definitional formula for `physicalEigenmode`. -/
theorem physicalEigenmode_def {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (L I A : ℝ) (k : ℕ) (x : ℝ) : physicalEigenmode P hθ L I A k x =
      radiusOfGyration I A * (spectralEigenfunction P hθ k).1.evalVal (Real.pi * x / L) := rfl
/-- Each rescaled open physical subinterval `(L / π * x_i, L / π * x_{i+1})` lies in `(0, L)`. -/
theorem physicalSubinterval_subset_Ioo {m : ℕ} (P : CrackPartition m) {L : ℝ} (hL : 0 < L)
    (i : Fin (m + 1)) :
    Set.Ioo (L / Real.pi * P.node i.castSucc) (L / Real.pi * P.node i.succ) ⊆ Set.Ioo 0 L :=
  fun _ hx ↦ have hfac : 0 < L / Real.pi := div_pos hL Real.pi_pos
    ⟨lt_of_le_of_lt (mul_nonneg hfac.le (P.node_nonneg i.castSucc)) hx.1,
      hx.2.trans_le ((mul_le_mul_of_nonneg_left (P.node_le_pi i.succ) hfac.le).trans_eq
        (div_mul_cancel₀ L Real.pi_ne_zero))⟩

/-- **Physical cracked-beam subinterval regularity and fourth-order ODE:** on every rescaled
physical subinterval `(L / π * x_i, L / π * x_{i+1}) ⊆ (0, L)`, `physicalEigenmode` is `C⁴` and
satisfies `E * I * v''''(x) = ω_k² * ρ * A * v(x)`. -/
theorem contDiffOn_and_physical_ode_physicalEigenmode {m : ℕ} (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) {L E I rho A : ℝ} (hL : 0 < L) (hE : 0 < E)
    (hI : 0 < I) (hrho : 0 < rho) (hA : 0 < A) (k : ℕ) (i : Fin (m + 1)) :
    let subL := Set.Ioo (L / Real.pi * P.node i.castSucc) (L / Real.pi * P.node i.succ)
    let v := physicalEigenmode P hθ L I A k; let omega := spectralBeamFrequency P hθ L E I rho A k
    ContDiffOn ℝ 4 v subL ∧ ∀ x ∈ subL, E * I * iteratedDeriv 4 v x = omega ^ 2 * rho * A * v x :=
  by intro subL v omega
     have hmem_eig : spectralEigenfunction P hθ k ∈
         crackedEigenspace P θ (spectralRoot P hθ k ^ 4) := by
       rw [← spectralEigenvalue_def]; exact spectralEigenfunction_mem_crackedEigenspace P hθ k
     obtain ⟨c, hc, -⟩ := existsUnique_subintervalMode_of_mem_crackedEigenspace P θ
       (spectralRoot_pos P hθ k) hmem_eig i
     let w := subintervalMode (P.node i.castSucc) (spectralRoot P hθ k) c
     let vn := (spectralEigenfunction P hθ k).1.evalVal
     have hvn_eq_w : Set.EqOn vn w (P.closedSubinterval i) := fun y hy ↦
       ((spectralEigenfunction P hθ k).1.evalVal_eq_repValL i hy).trans (hc ⟨y, hy⟩)
     have hmap : Set.MapsTo (fun x : ℝ ↦ Real.pi * x / L) subL (P.subinterval i) := fun x hx ↦ by
       have h1 : P.node i.castSucc * L = Real.pi * (L / Real.pi * P.node i.castSucc) := by
         field_simp [Real.pi_ne_zero]
       have h2 : P.node i.succ * L = Real.pi * (L / Real.pi * P.node i.succ) := by
         field_simp [Real.pi_ne_zero]
       exact ⟨(lt_div_iff₀ hL).2 (by linarith [mul_lt_mul_of_pos_left hx.1 Real.pi_pos]),
         (div_lt_iff₀ hL).2 (by linarith [mul_lt_mul_of_pos_left hx.2 Real.pi_pos])⟩
     have hvn_cd_open : ContDiffOn ℝ 4 vn (P.subinterval i) :=
       (((contDiff_subintervalMode _ _ c).of_le (by simp)).contDiffOn).congr fun y hy ↦
         hvn_eq_w ⟨hy.1.le, hy.2.le⟩
     refine ⟨contDiffOn_const.mul (hvn_cd_open.comp
         ((contDiff_const.mul contDiff_id).div_const L).contDiffOn hmap), fun x hx ↦ ?_⟩
     let y := Real.pi * x / L; have hy : y ∈ P.subinterval i := hmap hx
     have hev : vn =ᶠ[𝓝 y] w := by
       filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz; exact hvn_eq_w hz
     have hode_y : iteratedDeriv 4 vn y = spectralRoot P hθ k ^ 4 * vn y := by
       rw [(hev.iteratedDeriv 4).self_of_nhds, iteratedDeriv_four_subintervalMode]
       exact congrArg (spectralRoot P hθ k ^ 4 * ·) (hvn_eq_w ⟨hy.1.le, hy.2.le⟩).symm
     exact (physical_ode_iff_nondim_ode_of_naturalBeamFrequency hL hE hI hrho hA
       (hvn_cd_open.contDiffAt (isOpen_Ioo.mem_nhds hy))).2 hode_y

/-- Equispaced two-crack partition of `[0, π]` with interior cracks at `π / 3` and `2 π / 3`. -/
@[expose] def twoCrackPartition : CrackPartition 2 := CrackPartition.equispacedPartition 2
/-- Definitional formula for `twoCrackPartition`. -/
theorem twoCrackPartition_def : twoCrackPartition = CrackPartition.equispacedPartition 2 := rfl
/-- First interior crack location `π / 3` of `twoCrackPartition`. -/
@[simp] theorem twoCrackPartition_crackPoint_zero :
    twoCrackPartition.crackPoint 0 = Real.pi / 3 := by
  rw [twoCrackPartition_def, CrackPartition.crackPoint_def, CrackPartition.equispacedPartition_node]
  norm_num
/-- Second interior crack location `2 π / 3` of `twoCrackPartition`. -/
@[simp] theorem twoCrackPartition_crackPoint_one :
    twoCrackPartition.crackPoint 1 = 2 * Real.pi / 3 := by
  rw [twoCrackPartition_def, CrackPartition.crackPoint_def, CrackPartition.equispacedPartition_node]
  norm_num
/-- Concrete positive rotational spring flexibilities for a rectangular arch with one double-sided
crack (`H = 1`, `μ̂ = 1 / 5`) and one single-sided crack (`H = 1`, `μ̂ = 1 / 4`). -/
@[expose] def twoCrackFlexibilities : Fin 2 → ℝ :=
  ![doubleSidedFlexibility 1 (1 / 5), singleSidedFlexibility 1 (1 / 4)]
/-- Definitional formula for `twoCrackFlexibilities`. -/
theorem twoCrackFlexibilities_def : twoCrackFlexibilities =
    ![doubleSidedFlexibility 1 (1 / 5), singleSidedFlexibility 1 (1 / 4)] := rfl
/-- Strict positivity of both rotational spring flexibilities in `twoCrackFlexibilities`. -/
theorem twoCrackFlexibilities_pos : ∀ j : Fin 2, 0 < twoCrackFlexibilities j := by
  intro j; fin_cases j
  · exact doubleSidedFlexibility_pos zero_lt_one (by norm_num)
  · exact singleSidedFlexibility_pos zero_lt_one (by norm_num) (by norm_num)

/-- **Joint intended-domain non-vacuity theorem for the two-crack shallow arch:** on
`(twoCrackPartition, twoCrackFlexibilities)`, `crackedOperator` is bijective, `operatorDomain` is
not contained in global `H⁴(0, π)`, and there is an infinite monotone divergent sequence of
positive eigenvalues `λ_k⁴ → ∞` whose roots `λ_k > 0` annihilate both `hingedTransitionMatrix`
and `shifrinMatrix`. -/
theorem twoCrackArch_joint_witness :
    let P := twoCrackPartition; let θ := twoCrackFlexibilities; let hθ := twoCrackFlexibilities_pos
    Function.Bijective (crackedOperator P θ) ∧
      (∃ u : operatorDomain P θ, ¬ ∃ w : TauCeti.Wkp volume IntervalOpen0Pi 2 4,
        (TauCeti.Wkp.value 4 w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] u.1.evalVal) ∧
      (∀ k : ℕ, 0 < spectralRoot P hθ k ∧ 0 < spectralEigenvalue P hθ k) ∧
      Monotone (spectralEigenvalue P hθ) ∧ Tendsto (spectralEigenvalue P hθ) atTop atTop ∧
      (∀ k : ℕ, spectralEigenfunction P hθ k ∈ crackedEigenspace P θ (spectralEigenvalue P hθ k) ∧
        ‖(spectralEigenfunction P hθ k).1.valH‖ = 1) ∧
      (∀ k : ℕ, (hingedTransitionMatrix P θ (spectralRoot P hθ k)).det = 0 ∧
        (shifrinMatrix P θ (spectralRoot P hθ k)).det = 0) ∧
      { lam : ℝ | 0 < lam ∧ (shifrinMatrix P θ lam).det = 0 }.Infinite :=
  ⟨(crackedOperatorCLE twoCrackPartition twoCrackFlexibilities_pos).bijective,
    not_global_h4_of_mem_operatorDomain (by decide) twoCrackPartition twoCrackFlexibilities_pos,
    fun k ↦ ⟨spectralRoot_pos _ _ k, spectralEigenvalue_pos _ _ k⟩,
    monotone_spectralEigenvalue _ _, tendsto_spectralEigenvalue_atTop _ _,
    fun k ↦ ⟨spectralEigenfunction_mem_crackedEigenspace _ _ k,
      norm_valH_spectralEigenfunction _ _ k⟩,
    fun k ↦ ⟨hingedTransitionMatrix_det_spectralRoot_eq_zero _ _ k,
      shifrinMatrix_det_spectralRoot_eq_zero _ _ k⟩,
    infinite_shifrinMatrix_det_eq_zero twoCrackPartition twoCrackFlexibilities_pos⟩

end Papers.arxiv_2110_06406
end
