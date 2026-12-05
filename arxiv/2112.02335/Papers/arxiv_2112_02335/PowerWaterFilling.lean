module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandan Kumar Sheemar, Symeon Chatzinotas,
   Dirk Slock, Eva Lagunas, Jorge Querol, "Parallel and Distributed Hybrid Beamforming for
   Multicell Millimeter Wave MIMO Full Duplex", arXiv:2112.02335 (v11),
   https://arxiv.org/abs/2112.02335. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02335.LagrangianDefs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.PosSemidef.Basic
public import TauCeti.Analysis.Matrix.Sqrt
public import PaperLib.Analysis.Matrix.Fischer

/-!
# Stream Power Allocation, Matrix Concavity, and Eigenmode Water-Filling

Formalizes matrix log-determinant concavity, compactness of trace-bounded PSD cones, active-cone
matrix water-filling, diagonal eigenmode water-filling `diagWaterFilling`, total allocated power
monotonicity and continuity, and the unrotated SVD diagonalization drop witness of
`arXiv:2112.02335v11` (Section IV-D `\label{pow_alloc}`).
-/

public section

namespace Papers.arxiv_2112_02335

open Matrix BigOperators Filter Function Finset
open scoped ComplexOrder MatrixOrder

/-! ### 1. Matrix concavity, compactness, and Frobenius/trace estimates -/

section MatrixConvexity

private lemma reTrace_coe_smul {n : Type*} [Fintype n] (c : ℝ) (M : Matrix n n ℂ) :
    reTrace ((c : ℂ) • M) = c * reTrace M := by
  rw [reTrace_def, reTrace_def, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private lemma inv_real_smul_posDef {d : Type*} [Fintype d] [DecidableEq d] {c : ℝ} (hc : 0 < c)
    {G : Matrix d d ℂ} (hG : G.PosDef) : ((c : ℂ) • G)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • G⁻¹ :=
  inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',
      Complex.ofReal_one, one_smul, mul_nonsing_inv G (isUnit_iff_isUnit_det G |>.mp hG.isUnit)])

private lemma logReDet_le_reTrace_sub_card {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.PosDef) : logReDet M ≤ reTrace M - Fintype.card d := by
  have hdet : M.det.re = ∏ i, hM.isHermitian.eigenvalues i := by
    rw [show M.det = ((∏ i, hM.isHermitian.eigenvalues i : ℝ) : ℂ) by
      rw [hM.isHermitian.det_eq_prod_eigenvalues]; norm_cast, Complex.ofReal_re]
  rw [logReDet_def, hdet, show reTrace M = ∑ i, hM.isHermitian.eigenvalues i by
    rw [reTrace_def, hM.isHermitian.trace_eq_sum_eigenvalues]; simp,
    Real.log_prod (fun i _ ↦ (hM.eigenvalues_pos i).ne')]
  simpa [sum_sub_distrib] using sum_le_sum fun i (_ : i ∈ univ) ↦
    Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i)

/-- Matrix `logReDet` tangent upper bound `logReDet X ≤ logReDet Y + reTrace (Y⁻¹ * (X - Y))`
for positive-definite `X, Y`. -/
theorem logReDet_le_add_reTrace_inv_mul_sub' {d : Type*} [Fintype d] [DecidableEq d]
    {X Y : Matrix d d ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    logReDet X ≤ logReDet Y + reTrace (Y⁻¹ * (X - Y)) := by
  classical
  let S := CFC.sqrt Y⁻¹; have hSS := CFC.sqrt_mul_sqrt_self Y⁻¹ hY.inv.posSemidef.nonneg
  have hSh : Sᴴ = S := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Y⁻¹)).1.eq
  have hYu := isUnit_iff_isUnit_det Y |>.mp hY.isUnit
  have hSinj : Injective S.mulVec := fun u v huv ↦ by
    have hm : (Y * (S * S)).mulVec u = (Y * (S * S)).mulVec v := by simp [← mulVec_mulVec, huv]
    simpa [S, hSS, mul_nonsing_inv Y hYu] using hm
  have hM : (S * X * S).PosDef := (by nth_rw 1 [← hSh]; exact hX.conjTranspose_mul_mul_same hSinj)
  have hlog : logReDet (S * X * S) = logReDet X - logReDet Y := by
    rw [← logReDet_inv_mul_of_posDef hY hX, logReDet_def, logReDet_def, det_mul, det_mul,
      mul_right_comm, ← det_mul, show S * S = Y⁻¹ from hSS, ← det_mul]
  have htr : reTrace (S * X * S) - Fintype.card d = reTrace (Y⁻¹ * (X - Y)) := by
    rw [Matrix.mul_sub, reTrace_sub, reTrace_def, hY.inv.posSemidef.trace_sqrt_mul_mul_sqrt X,
      trace_mul_comm, ← reTrace_def, reTrace_def (Y⁻¹ * Y), nonsing_inv_mul Y hYu, trace_one]; simp
  linarith [logReDet_le_reTrace_sub_card hM]

private lemma posDef_real_combo {d : Type*} {X Y : Matrix d d ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • X + b • Y).PosDef := by
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  rw [show a • X + (1 - a) • Y = (1 - a) • Y + a • X by abel]
  exact Matrix.PosDef.one_sub_smul_add_smul hY hX ⟨ha, by linarith⟩

/-- Concavity of `logReDet` on the positive-definite cone `{M | M.PosDef}`. -/
theorem concaveOn_logReDet_posDef {d : Type*} [Fintype d] [DecidableEq d] :
    ConcaveOn ℝ {M : Matrix d d ℂ | M.PosDef} logReDet := by
  refine ⟨fun X hX Y hY a b ha hb hab ↦ posDef_real_combo hX hY ha hb hab, ?_⟩
  intro X hX Y hY a b ha hb hab
  let Z : Matrix d d ℂ := a • X + b • Y
  have hZ : Z.PosDef := posDef_real_combo hX hY ha hb hab
  have hXtan := logReDet_le_add_reTrace_inv_mul_sub' hX hZ
  have hYtan := logReDet_le_add_reTrace_inv_mul_sub' hY hZ
  have hlin : a * reTrace (Z⁻¹ * (X - Z)) + b * reTrace (Z⁻¹ * (Y - Z)) = 0 := by
    rw [← reTrace_coe_smul, ← reTrace_coe_smul, ← reTrace_add]
    have hZ_c : (a : ℂ) • X + (b : ℂ) • Y = Z := rfl
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have hzero : (a : ℂ) • (X - Z) + (b : ℂ) • (Y - Z) = 0 := by
      rw [smul_sub, smul_sub]
      calc (a : ℂ) • X - (a : ℂ) • Z + ((b : ℂ) • Y - (b : ℂ) • Z)
          = ((a : ℂ) • X + (b : ℂ) • Y) - ((a : ℂ) + (b : ℂ)) • Z := by
              rw [add_smul]; abel
        _ = Z - (1 : ℂ) • Z := by rw [hZ_c, hab_c]
        _ = 0 := by simp
    have hsum : (a : ℂ) • (Z⁻¹ * (X - Z)) + (b : ℂ) • (Z⁻¹ * (Y - Z)) =
        Z⁻¹ * ((a : ℂ) • (X - Z) + (b : ℂ) • (Y - Z)) := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    rw [hsum, hzero, Matrix.mul_zero, reTrace_zero]
  change a * logReDet X + b * logReDet Y ≤ logReDet Z
  have hx := mul_le_mul_of_nonneg_left hXtan ha
  have hy := mul_le_mul_of_nonneg_left hYtan hb
  rw [mul_add] at hx hy
  have hsum : a * logReDet X + b * logReDet Y ≤ (a + b) * logReDet Z +
      (a * reTrace (Z⁻¹ * (X - Z)) + b * reTrace (Z⁻¹ * (Y - Z))) := by linarith
  rwa [hab, one_mul, hlin, add_zero] at hsum

/-- Concavity of `P ↦ logReDet (1 + A * P)` on the positive-semidefinite cone for PSD `A`. -/
theorem concaveOn_logReDet_one_add_mul {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    ConcaveOn ℝ {P : Matrix d d ℂ | P.PosSemidef} (fun P ↦ logReDet (1 + A * P)) := by
  classical
  refine ⟨fun P hP Q hQ a b ha hb hab ↦ ?_, ?_⟩
  · change ((a : ℂ) • P + (b : ℂ) • Q).PosSemidef
    exact (hP.smul (Complex.nonneg_iff.mpr ⟨ha, rfl⟩)).add
      (hQ.smul (Complex.nonneg_iff.mpr ⟨hb, rfl⟩))
  intro P hP Q hQ a b ha hb hab
  let S := CFC.sqrt A
  have hSh : Sᴴ = S := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).1.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hM : ∀ X : Matrix d d ℂ, X.PosSemidef → (1 + S * X * S).PosDef := fun X hX ↦
    Matrix.PosDef.one.add_posSemidef (by nth_rw 1 [← hSh]; exact hX.conjTranspose_mul_mul_same S)
  have heq : ∀ X : Matrix d d ℂ, logReDet (1 + A * X) = logReDet (1 + S * X * S) := fun X ↦ by
    rw [logReDet_def, logReDet_def, ← hSS, Matrix.mul_assoc S S X, det_one_add_mul_comm S (S * X)]
  have hcombo : 1 + S * (a • P + b • Q) * S =
      a • (1 + S * P * S) + b • (1 + S * Q * S) := by
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    change 1 + S * ((a : ℂ) • P + (b : ℂ) • Q) * S =
      (a : ℂ) • (1 + S * P * S) + (b : ℂ) • (1 + S * Q * S)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_add, smul_add]
    calc (1 : Matrix d d ℂ) + ((a : ℂ) • (S * P * S) + (b : ℂ) • (S * Q * S))
        = ((a : ℂ) + (b : ℂ)) • (1 : Matrix d d ℂ) +
            ((a : ℂ) • (S * P * S) + (b : ℂ) • (S * Q * S)) := by rw [hab_c, one_smul]
      _ = (a : ℂ) • 1 + (a : ℂ) • (S * P * S) + ((b : ℂ) • 1 + (b : ℂ) • (S * Q * S)) := by
          rw [add_smul]; abel
  change a * logReDet (1 + A * P) + b * logReDet (1 + A * Q) ≤ logReDet (1 + A * (a • P + b • Q))
  rw [heq P, heq Q, heq (a • P + b • Q), hcombo]
  exact concaveOn_logReDet_posDef.2 (hM P hP) (hM Q hQ) ha hb hab

/-- Concave-minus-linear stream power objective `w * logReDet (1 + A * P) - reTrace (B * P)`. -/
noncomputable def powerAllocObj {d : Type*} [Fintype d] [DecidableEq d]
    (w : ℝ) (A B P : Matrix d d ℂ) : ℝ :=
  w * logReDet (1 + A * P) - reTrace (B * P)

theorem powerAllocObj_def {d : Type*} [Fintype d] [DecidableEq d]
    (w : ℝ) (A B P : Matrix d d ℂ) :
    powerAllocObj w A B P = w * logReDet (1 + A * P) - reTrace (B * P) := by rfl

/-- Concavity of `powerAllocObj w A B` on the positive-semidefinite cone for `w ≥ 0`, PSD `A`. -/
theorem concaveOn_powerAllocObj {d : Type*} [Fintype d] [DecidableEq d] {w : ℝ} (hw : 0 ≤ w)
    {A : Matrix d d ℂ} (hA : A.PosSemidef) (B : Matrix d d ℂ) :
    ConcaveOn ℝ {P : Matrix d d ℂ | P.PosSemidef} (powerAllocObj w A B) := by
  refine ⟨(concaveOn_logReDet_one_add_mul hA).1, ?_⟩
  intro P hP Q hQ a b ha hb hab
  have hc := mul_le_mul_of_nonneg_left ((concaveOn_logReDet_one_add_mul hA).2 hP hQ ha hb hab) hw
  have htr : reTrace (B * (a • P + b • Q)) = a * reTrace (B * P) + b * reTrace (B * Q) := by
    change reTrace (B * ((a : ℂ) • P + (b : ℂ) • Q)) = _
    rw [Matrix.mul_add, reTrace_add, Matrix.mul_smul, Matrix.mul_smul,
      reTrace_coe_smul, reTrace_coe_smul]
  change a * powerAllocObj w A B P + b * powerAllocObj w A B Q ≤ powerAllocObj w A B (a • P + b • Q)
  rw [powerAllocObj, powerAllocObj, powerAllocObj, htr]
  change w * (a * logReDet (1 + A * P) + b * logReDet (1 + A * Q)) ≤ _ at hc
  linarith

/-- Continuity of `P ↦ logReDet (1 + A * P)` on positive-semidefinite matrices for PSD `A`. -/
lemma continuousOn_logReDet_one_add_mul {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    ContinuousOn (fun P : Matrix d d ℂ ↦ logReDet (1 + A * P))
      {P : Matrix d d ℂ | P.PosSemidef} := by
  intro P hP
  have hdet_pos : 0 < (1 + A * P).det.re := by
    classical
    have hSS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
    have hSh : (CFC.sqrt A)ᴴ = CFC.sqrt A := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).1.eq
    have hM : (1 + CFC.sqrt A * P * CFC.sqrt A).PosDef :=
      Matrix.PosDef.one.add_posSemidef
        (by nth_rw 1 [← hSh]; exact hP.conjTranspose_mul_mul_same _)
    have hdet_eq : (1 + A * P).det = (1 + CFC.sqrt A * P * CFC.sqrt A).det := by
      conv_rhs =>
        rw [det_one_add_mul_comm (CFC.sqrt A * P) (CFC.sqrt A), ← Matrix.mul_assoc, hSS]
    rw [hdet_eq]
    exact (det_eq_coe_re_and_pos_of_posDef hM).2
  have hcont : Continuous fun M : Matrix d d ℂ ↦ (1 + A * M).det.re :=
    Complex.continuous_re.comp (Continuous.matrix_det (continuous_const.add
      (continuous_const.mul continuous_id)))
  have hca : ContinuousAt (Real.log ∘ fun M : Matrix d d ℂ ↦ (1 + A * M).det.re) P :=
    ContinuousAt.comp (f := fun M : Matrix d d ℂ ↦ (1 + A * M).det.re)
      (Real.continuousAt_log hdet_pos.ne') (hcont.continuousAt (x := P))
  simpa only [Function.comp_def, logReDet_def] using hca.continuousWithinAt

/-- Continuity of `powerAllocObj w A B` on `{P | P.PosSemidef}` when `A.PosSemidef`. -/
lemma continuousOn_powerAllocObj {d : Type*} [Fintype d] [DecidableEq d] (w : ℝ)
    {A : Matrix d d ℂ} (hA : A.PosSemidef) (B : Matrix d d ℂ) :
    ContinuousOn (powerAllocObj w A B) {P : Matrix d d ℂ | P.PosSemidef} := by
  have htr : Continuous fun P : Matrix d d ℂ ↦ reTrace (B * P) := by
    simp only [reTrace_def, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((continuous_apply i).comp (continuous_apply j))
  exact (continuousOn_const.mul (continuousOn_logReDet_one_add_mul hA)).sub htr.continuousOn

private lemma posDef_min_eig_smul_one_le {d : Type*} [Finite d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℂ} (hG : G.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (c : ℂ) • (1 : Matrix d d ℂ) ≤ G := by
  let _ : Fintype d := Fintype.ofFinite d
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ hG.isHermitian.eigenvalues
    Finset.univ_nonempty
  refine ⟨hG.isHermitian.eigenvalues i0, hG.eigenvalues_pos i0, ?_⟩
  rw [Matrix.le_iff]
  have hG_spec := hG.isHermitian.spectral_theorem
  let U : Matrix d d ℂ := hG.isHermitian.eigenvectorUnitary.1
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.2
  have hG_eq : G = U * Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose, U]
      using hG_spec
  have hdiag_const : (hG.isHermitian.eigenvalues i0 : ℂ) • (U * Uᴴ) =
      U * Matrix.diagonal (fun _ ↦ (hG.isHermitian.eigenvalues i0 : ℂ)) * Uᴴ := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hs : (∑ x : d, if x = k then U i x * (hG.isHermitian.eigenvalues i0 : ℂ) else 0) =
        U i k * (hG.isHermitian.eigenvalues i0 : ℂ) := by
      rw [Finset.sum_eq_single k (fun x _ h ↦ by simp [h])
        fun h ↦ False.elim (h (Finset.mem_univ k))]
      simp
    rw [hs]; ring
  have hsub_eq : U * Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ)) * Uᴴ -
      (hG.isHermitian.eigenvalues i0 : ℂ) • (1 : Matrix d d ℂ) =
      U * Matrix.diagonal (fun i ↦ ((hG.isHermitian.eigenvalues i -
        hG.isHermitian.eigenvalues i0 : ℝ) : ℂ)) * Uᴴ := by
    calc U * Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ)) * Uᴴ -
          (hG.isHermitian.eigenvalues i0 : ℂ) • (1 : Matrix d d ℂ)
        = U * Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ)) * Uᴴ -
            (hG.isHermitian.eigenvalues i0 : ℂ) • (U * Uᴴ) := by rw [hUU]
      _ = U * (Matrix.diagonal (fun i ↦ (hG.isHermitian.eigenvalues i : ℂ)) -
            Matrix.diagonal (fun _ ↦ (hG.isHermitian.eigenvalues i0 : ℂ))) * Uᴴ := by
            rw [hdiag_const, Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i ↦ ((hG.isHermitian.eigenvalues i -
            hG.isHermitian.eigenvalues i0 : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hdiag : (Matrix.diagonal fun i ↦ ((hG.isHermitian.eigenvalues i -
      hG.isHermitian.eigenvalues i0 : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr
      ⟨sub_nonneg.mpr (hi0 i (Finset.mem_univ i)), by simp⟩
  have hpsd := hdiag.mul_mul_conjTranspose_same U
  rwa [← hsub_eq, ← hG_eq] at hpsd

/-- Compactness of a closed bounded subset of PSD matrices
`{P | P.PosSemidef ∧ reTrace (G * P) ≤ C}` for positive-definite `G` (via `Matrix.norm_le_iff`
and `isCompact_closedBall`). -/
lemma isCompact_psd_trace_le {d : Type*} [Fintype d]
    {G : Matrix d d ℂ} (hG : G.PosDef) (C : ℝ) :
    IsCompact {P : Matrix d d ℂ | P.PosSemidef ∧ reTrace (G * P) ≤ C} := by
  classical
  by_cases hne : Nonempty d
  · obtain ⟨c, hc_pos, hc_le⟩ := posDef_min_eig_smul_one_le hG
    let R : ℝ := max 0 (C / c)
    have hR : 0 ≤ R := le_max_left _ _
    let _ : NormedAddCommGroup (Matrix d d ℂ) := Matrix.normedAddCommGroup
    let _ : NormedSpace ℝ (Matrix d d ℂ) := Matrix.normedSpace
    have htr_cont : Continuous (fun P : Matrix d d ℂ ↦ reTrace (G * P)) := by
      simp only [reTrace_def, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
        continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((continuous_apply i).comp (continuous_apply j))
    refine (isCompact_closedBall (0 : Matrix d d ℂ) R).of_isClosed_subset ?_ ?_
    · exact isClosed_setOfPred_posSemidef.inter (isClosed_le htr_cont continuous_const)
    · rintro P ⟨hP_psd, hP_tr⟩
      rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hR]
      have htr_le : c * reTrace P ≤ C := by
        have hdiff := Matrix.le_iff.mp hc_le
        have hnn : 0 ≤ reTrace ((G - (c : ℂ) • 1) * P) := by
          have hsh : (CFC.sqrt P)ᴴ = CFC.sqrt P :=
            (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).1.eq
          rw [reTrace_def, ← hP_psd.trace_sqrt_mul_mul_sqrt (G - (c : ℂ) • 1), ← reTrace_def]
          exact reTrace_nonneg_of_posSemidef
            (by nth_rw 1 [← hsh]; exact hdiff.conjTranspose_mul_mul_same _)
        rw [Matrix.sub_mul, reTrace_sub, Matrix.smul_mul, Matrix.one_mul, reTrace_coe_smul] at hnn
        linarith
      have hP_le : reTrace P ≤ R := (le_div_iff₀' hc_pos).mpr htr_le |>.trans (le_max_right _ _)
      have hdiag : ∀ i, ‖P i i‖ ≤ R := fun i ↦ by
        have hnn := Complex.nonneg_iff.mp (hP_psd.diag_nonneg (i := i))
        have hnorm : ‖P i i‖ = (P i i).re := by
          conv_lhs => rw [(Complex.ext rfl hnn.2.symm : P i i = ((P i i).re : ℂ)),
            Complex.norm_real, Real.norm_of_nonneg hnn.1]
        rw [hnorm]
        rw [reTrace_def, Matrix.trace, Complex.re_sum] at hP_le
        exact (Finset.single_le_sum (fun j _ ↦
          (Complex.nonneg_iff.mp (hP_psd.diag_nonneg (i := j))).1) (Finset.mem_univ i)).trans hP_le
      exact fun i j ↦ Matrix.PosSemidef.norm_le_of_norm_apply_self_le hP_psd hdiag i j
  · rw [not_nonempty_iff] at hne
    have hsub : {P : Matrix d d ℂ | P.PosSemidef ∧ reTrace (G * P) ≤ C} ⊆ {(0 : Matrix d d ℂ)} :=
      fun P _ ↦ by ext i; exact hne.elim i
    exact Set.Finite.isCompact ((Set.finite_singleton (0 : Matrix d d ℂ)).subset hsub)

end MatrixConvexity

/-! ### 2. Stream power allocation and matrix/eigenmode water-filling -/

section WaterFilling

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Symmetric square-root determinant identity `(1 + A * P).det = (1 + √A * P * √A).det`. -/
theorem det_one_add_mul_eq_det_one_add_sqrt_mul_sqrt {A : Matrix d d ℂ} (hA : A.PosSemidef)
    (P : Matrix d d ℂ) : (1 + A * P).det = (1 + CFC.sqrt A * P * CFC.sqrt A).det := by
  conv_rhs => rw [det_one_add_mul_comm (CFC.sqrt A * P) (CFC.sqrt A), ← Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Symmetric `CFC.sqrt` representation of `powerAllocObj` for positive-semidefinite `A`. -/
theorem powerAllocObj_eq_sqrt_sandwich (w : ℝ) {A : Matrix d d ℂ} (hA : A.PosSemidef)
    (B P : Matrix d d ℂ) :
    powerAllocObj w A B P = w * logReDet (1 + CFC.sqrt A * P * CFC.sqrt A) - reTrace (B * P) := by
  rw [powerAllocObj, logReDet_def, logReDet_def, det_one_add_mul_eq_det_one_add_sqrt_mul_sqrt hA P]

/-- Pulling `A` and `B` back along `Q_P` matches `powerAllocObj` on `Q_P * D_P * Q_Pᴴ`. -/
theorem powerAllocObj_conj {m : Type*} [Fintype m] [DecidableEq m] (w : ℝ) (A B : Matrix m m ℂ)
    (Q_P : Matrix m d ℂ) (D_P : Matrix d d ℂ) : powerAllocObj w (Q_Pᴴ * A * Q_P) (Q_Pᴴ * B * Q_P)
      D_P = powerAllocObj w A B (Q_P * D_P * Q_Pᴴ) := by
  have hd : (1 + Q_Pᴴ * A * Q_P * D_P).det = (1 + A * (Q_P * D_P * Q_Pᴴ)).det := by
    simp only [Matrix.mul_assoc]; rw [det_one_add_mul_comm]; simp only [Matrix.mul_assoc]
  have ht : reTrace (Q_Pᴴ * B * Q_P * D_P) = reTrace (B * (Q_P * D_P * Q_Pᴴ)) := by
    simp only [Matrix.mul_assoc]; rw [reTrace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [powerAllocObj, powerAllocObj, logReDet_def, logReDet_def, hd, ht]

private lemma logReDet_one_add_mul_eq_add {A Q : Matrix d d ℂ} (hA : A.PosDef)
    (hQ : Q.PosSemidef) : logReDet (1 + A * Q) = logReDet A + logReDet (A⁻¹ + Q) := by
  have hfac : 1 + A * Q = A * (A⁻¹ + Q) :=
    (by rw [Matrix.mul_add, mul_nonsing_inv A (isUnit_iff_isUnit_det A |>.mp hA.isUnit)])
  obtain ⟨hAdet, hApos⟩ := det_eq_coe_re_and_pos_of_posDef hA
  obtain ⟨hAQdet, hAQpos⟩ := det_eq_coe_re_and_pos_of_posDef (hA.inv.add_posSemidef hQ)
  rw [logReDet_def, logReDet_def, logReDet_def, show (1 + A * Q).det.re =
    A.det.re * (A⁻¹ + Q).det.re by conv_lhs => rw [hfac, det_mul, hAdet, hAQdet,
      ← Complex.ofReal_mul, Complex.ofReal_re], Real.log_mul hApos.ne' hAQpos.ne']

/-- Active-cone matrix water-filling formula `w • B⁻¹ - A⁻¹`. -/
noncomputable def activeMatrixWaterFilling (w : ℝ) (A B : Matrix d d ℂ) : Matrix d d ℂ :=
  (w : ℂ) • B⁻¹ - A⁻¹

theorem activeMatrixWaterFilling_def (w : ℝ) (A B : Matrix d d ℂ) :
    activeMatrixWaterFilling w A B = (w : ℂ) • B⁻¹ - A⁻¹ := by rfl

/-- Global optimality of full matrix water-filling in the active cone (without commutativity). -/
theorem powerAllocObj_le_activeMatrixWaterFilling {w : ℝ} (hw : 0 < w) {A B : Matrix d d ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (h_act : (activeMatrixWaterFilling w A B).PosSemidef)
    {P : Matrix d d ℂ} (hP : P.PosSemidef) :
    powerAllocObj w A B P ≤ powerAllocObj w A B (activeMatrixWaterFilling w A B) := by
  set P₀ := activeMatrixWaterFilling w A B
  have htan := logReDet_le_add_reTrace_inv_mul_sub'
    (hA.inv.add_posSemidef hP) (hA.inv.add_posSemidef h_act)
  rw [show (A⁻¹ + P₀)⁻¹ = ((w⁻¹ : ℝ) : ℂ) • B by
    rw [show A⁻¹ + P₀ = (w : ℂ) • B⁻¹ by simp [P₀, activeMatrixWaterFilling],
      inv_real_smul_posDef hw hB.inv,
      nonsing_inv_nonsing_inv B (isUnit_iff_isUnit_det B |>.mp hB.isUnit)],
    show A⁻¹ + P - (A⁻¹ + P₀) = P - P₀ by abel, Matrix.smul_mul, reTrace_coe_smul,
    Matrix.mul_sub, reTrace_sub] at htan
  have hw_tan := mul_le_mul_of_nonneg_left htan hw.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul] at hw_tan
  rw [powerAllocObj, powerAllocObj, logReDet_one_add_mul_eq_add hA hP,
    logReDet_one_add_mul_eq_add hA h_act]; linarith

end WaterFilling

/-- Diagonal eigenmode water-filling matrix guarded on `0 < a r ∧ 0 < b r`. -/
noncomputable def diagWaterFilling {d : Type*} [DecidableEq d] (w : ℝ) (a b : d → ℝ) :
    Matrix d d ℂ :=
  diagonal fun r ↦ ((if 0 < a r ∧ 0 < b r then max 0 (w / b r - (a r)⁻¹) else 0 : ℝ) : ℂ)

theorem diagWaterFilling_def {d : Type*} [DecidableEq d] (w : ℝ) (a b : d → ℝ) :
    diagWaterFilling w a b =
      diagonal fun r ↦ ((if 0 < a r ∧ 0 < b r then max 0 (w / b r - (a r)⁻¹) else 0 : ℝ) : ℂ) := by
  rfl

/-- `diagWaterFilling w a b` is positive semidefinite for all parameters `w, a, b`. -/
theorem posSemidef_diagWaterFilling {d : Type*} [DecidableEq d] (w : ℝ) (a b : d → ℝ) :
    (diagWaterFilling w a b).PosSemidef :=
  PosSemidef.diagonal fun r ↦ Complex.nonneg_iff.mpr
    ⟨by by_cases h : 0 < a r ∧ 0 < b r <;> simp [h], by simp⟩

private lemma scalar_waterFilling_bound {w a b p : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 < b)
    (hp : 0 ≤ p) :
    let p_wf := if 0 < a ∧ 0 < b then max 0 (w / b - a⁻¹) else 0
    w * Real.log (1 + a * p) - b * p ≤ w * Real.log (1 + a * p_wf) - b * p_wf := by
  intro p_wf
  have hp_wf : 0 ≤ p_wf := (by by_cases h : 0 < a ∧ 0 < b <;> simp [p_wf, h])
  have hx : 0 < 1 + a * p := (by positivity); have hy : 0 < 1 + a * p_wf := (by positivity)
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hw
  rw [Real.log_div hx.ne' hy.ne', mul_sub, show w * ((1 + a * p) / (1 + a * p_wf) - 1) =
    (w * a / (1 + a * p_wf)) * (p - p_wf) by field_simp [hy.ne']; ring] at hlog
  suffices (w * a / (1 + a * p_wf)) * (p - p_wf) ≤ b * (p - p_wf) by linarith
  by_cases ha_pos : 0 < a
  · by_cases hact : w / b - a⁻¹ ≤ 0
    · have h1 := mul_le_mul_of_nonneg_right (sub_nonpos.mp hact) hb.le
      rw [div_mul_cancel₀ _ hb.ne'] at h1; have h2 := mul_le_mul_of_nonneg_left h1 ha_pos.le
      rw [mul_comm a w, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul] at h2
      rw [show p_wf = 0 by simp [p_wf, ha_pos, hb, max_eq_left hact]]
      simpa using mul_le_mul_of_nonneg_right h2 hp
    · push Not at hact
      have hw_pos := (div_pos_iff_of_pos_right hb).mp ((inv_pos.mpr ha_pos).trans (sub_pos.mp hact))
      rw [show w * a / (1 + a * p_wf) = b by
        rw [show p_wf = w / b - a⁻¹ by simp [p_wf, ha_pos, hb, max_eq_right hact.le]]
        field_simp [ha_pos.ne', hb.ne', hw_pos.ne']; ring]
  · obtain rfl := (le_antisymm (not_lt.mp ha_pos) ha).symm; simp [p_wf, mul_nonneg hb.le hp]

/-- Global optimality of `diagWaterFilling` over all (including non-diagonal) PSD matrices `P`. -/
theorem powerAllocObj_diagonal_le_diagWaterFilling {d : Type*} [Fintype d] [DecidableEq d] {w : ℝ}
    (hw : 0 ≤ w) {a b : d → ℝ} (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 < b r) {P : Matrix d d ℂ}
    (hP : P.PosSemidef) :
    powerAllocObj w (diagonal fun r ↦ (a r : ℂ)) (diagonal fun r ↦ (b r : ℂ)) P ≤
      powerAllocObj w (diagonal fun r ↦ (a r : ℂ)) (diagonal fun r ↦ (b r : ℂ))
        (diagWaterFilling w a b) := by
  set A : Matrix d d ℂ := diagonal fun r ↦ (a r : ℂ); set B := diagonal fun r ↦ (b r : ℂ)
  let S : Matrix d d ℂ := diagonal fun r ↦ (Real.sqrt (a r) : ℂ)
  have hSS : S * S = A := by
    simp only [S, A, diagonal_mul_diagonal]; congr 1; ext r; norm_cast
    exact Real.mul_self_sqrt (ha r)
  have hSh : Sᴴ = S := (by ext i j; by_cases h : i = j; { subst h; simp [S] }; simp [S, h, Ne.symm])
  have hM : (1 + S * P * S).PosDef :=
    PosDef.one.add_posSemidef (by nth_rw 1 [← hSh]; exact hP.conjTranspose_mul_mul_same S)
  have hp_nn : ∀ r, 0 ≤ (P r r).re := fun r ↦ (Complex.nonneg_iff.mp (hP.diag_nonneg (i := r))).1
  have hdiag_M : ∀ r, (1 + S * P * S) r r = ((1 + a r * (P r r).re : ℝ) : ℂ) := fun r ↦ by
    simp only [S, Matrix.add_apply, Matrix.one_apply_eq, diagonal_mul, mul_diagonal]
    rw [(Complex.ext rfl (Complex.nonneg_iff.mp (hP.diag_nonneg (i := r))).2.symm :
      P r r = ((P r r).re : ℂ))]; norm_cast
    rw [mul_right_comm (Real.sqrt (a r)), Real.mul_self_sqrt (ha r)]
  have hhad := (Complex.le_def.mp hM.posSemidef.det_le_prod_diag_of_fischer).1
  rw [show (∏ r, (1 + S * P * S) r r).re = ∏ r, (1 + a r * (P r r).re) by
    simp_rw [hdiag_M]; norm_cast] at hhad
  have hpos_P := fun r ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (ha r) (hp_nn r))
  have hlog_P : logReDet (1 + A * P) ≤ ∑ r, Real.log (1 + a r * (P r r).re) := by
    rw [logReDet_def, ← hSS, Matrix.mul_assoc S S P, det_one_add_mul_comm S (S * P),
      ← Real.log_prod (fun r _ ↦ (hpos_P r).ne')]
    exact Real.log_le_log (det_eq_coe_re_and_pos_of_posDef hM).2 hhad
  let p_wf r := if 0 < a r ∧ 0 < b r then max 0 (w / b r - (a r)⁻¹) else 0
  have hwf_eq : diagWaterFilling w a b = diagonal fun r ↦ (p_wf r : ℂ) := (by rfl)
  have hpos_wf : ∀ r, 0 < 1 + a r * p_wf r := fun r ↦ add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (ha r) (by by_cases hr : 0 < a r ∧ 0 < b r <;> simp [p_wf, hr]))
  have hlog_wf : logReDet (1 + A * diagWaterFilling w a b) = ∑ r, Real.log (1 + a r * p_wf r) := by
    rw [logReDet_def, show 1 + A * diagWaterFilling w a b = diagonal fun r ↦
      ((1 + a r * p_wf r : ℝ) : ℂ) by rw [hwf_eq]; ext i j; by_cases h : i = j <;> simp [A, h],
      det_diagonal, show (∏ r, ((1 + a r * p_wf r : ℝ) : ℂ)).re = ∏ r, (1 + a r * p_wf r) by
        norm_cast, Real.log_prod (fun r _ ↦ (hpos_wf r).ne')]
  have htr_B : ∀ M : Matrix d d ℂ, reTrace (B * M) = ∑ r, b r * (M r r).re := fun M ↦
    (by rw [reTrace_def, Matrix.trace]; simp [B, Matrix.diag, diagonal_mul])
  have hsum := sum_le_sum fun r (_ : r ∈ univ) ↦
    scalar_waterFilling_bound hw (ha r) (hb r) (hp_nn r)
  have hw_log : w * logReDet (1 + A * P) ≤ ∑ r, w * Real.log (1 + a r * (P r r).re) :=
    (by simpa [mul_sum] using mul_le_mul_of_nonneg_left hlog_P hw)
  rw [powerAllocObj, powerAllocObj, htr_B P, hlog_wf, htr_B, mul_sum]
  simp only [hwf_eq, diagonal_apply_eq, Complex.ofReal_re]
  rw [sum_sub_distrib, sum_sub_distrib] at hsum; linarith

/-- Total stream power allocated by diagonal water-filling, guarded on `0 < a r ∧ 0 < g r + mu`. -/
noncomputable def waterFillingTotalPower {d : Type*} [Fintype d] (w : ℝ) (a g : d → ℝ) (mu : ℝ) :
    ℝ := ∑ r : d, if 0 < a r ∧ 0 < g r + mu then max 0 (w / (g r + mu) - (a r)⁻¹) else 0

theorem waterFillingTotalPower_def {d : Type*} [Fintype d] (w : ℝ) (a g : d → ℝ) (mu : ℝ) :
    waterFillingTotalPower w a g mu =
      ∑ r : d, if 0 < a r ∧ 0 < g r + mu then max 0 (w / (g r + mu) - (a r)⁻¹) else 0 := by rfl

/-- For `g r ≥ 0` and `mu > 0`, `waterFillingTotalPower` equals `reTrace` of `diagWaterFilling`. -/
theorem waterFillingTotalPower_eq_reTrace {d : Type*} [Fintype d] [DecidableEq d] (w : ℝ)
    (a g : d → ℝ) (mu : ℝ) :
    waterFillingTotalPower w a g mu = reTrace (diagWaterFilling w a fun r ↦ g r + mu) := by
  rw [waterFillingTotalPower, diagWaterFilling, reTrace_def, Matrix.trace]
  simp only [Matrix.diag, diagonal_apply_eq]; rw [show (∑ i, ((if 0 < a i ∧ 0 < g i + mu then
    max 0 (w / (g i + mu) - (a i)⁻¹) else 0 : ℝ) : ℂ)).re = ∑ i, (if 0 < a i ∧ 0 < g i + mu then
    max 0 (w / (g i + mu) - (a i)⁻¹) else 0) by norm_cast]

/-- `waterFillingTotalPower` is antitone on `Set.Ioi 0` when `0 ≤ w` and `0 ≤ g r`. -/
theorem antitoneOn_waterFillingTotalPower {d : Type*} [Fintype d] {w : ℝ} (hw : 0 ≤ w) (a : d → ℝ)
    {g : d → ℝ} (hg : ∀ r, 0 ≤ g r) : AntitoneOn (waterFillingTotalPower w a g) (Set.Ioi 0) :=
  fun _ h₁ _ h₂ _ ↦ sum_le_sum fun r _ ↦ by
    have hp₁ := add_pos_of_nonneg_of_pos (hg r) h₁; have hp₂ := add_pos_of_nonneg_of_pos (hg r) h₂
    by_cases ha : 0 < a r
    · simp only [ha, hp₁, hp₂, and_self, ↓reduceIte]
      exact max_le_max_left 0 (sub_le_sub_right (div_le_div_of_nonneg_left hw hp₁ (by linarith)) _)
    · simp [ha]

/-- For `mu ≥ max 1 (∑ r, w * max 0 (a r))`, `waterFillingTotalPower w a g mu = 0`. -/
theorem waterFillingTotalPower_eq_zero_of_ge {d : Type*} [Fintype d] {w : ℝ} (hw : 0 ≤ w)
    (a : d → ℝ) {g : d → ℝ} (hg : ∀ r, 0 ≤ g r) {mu : ℝ}
    (hmu : max 1 (∑ r : d, w * max 0 (a r)) ≤ mu) : waterFillingTotalPower w a g mu = 0 := by
  have hmu_pos : 0 < mu := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hmu)
  refine sum_eq_zero fun r _ ↦ ?_; by_cases ha : 0 < a r
  · have hp := add_pos_of_nonneg_of_pos (hg r) hmu_pos; simp only [ha, hp, and_self, ↓reduceIte]
    have hterm : w * a r ≤ ∑ s, w * max 0 (a s) := by
      rw [show w * a r = w * max 0 (a r) by rw [max_eq_right ha.le]]
      exact single_le_sum (fun s _ ↦ mul_nonneg hw (le_max_left 0 (a s))) (mem_univ r)
    have hmul := mul_le_mul_of_nonneg_right (by
      linarith [le_max_right 1 (∑ s, w * max 0 (a s)), hg r] : w * a r ≤ g r + mu)
      (inv_nonneg.mpr ha.le)
    rw [mul_inv_cancel_right₀ ha.ne', mul_comm] at hmul
    exact max_eq_left (sub_nonpos.mpr ((div_le_iff₀ hp).mpr hmul))
  · simp [ha]

/-- Non-commuting `2 × 2` positive-definite pair `(A, B)` where unrotated eigenvalue diagonalization
of `P* = B⁻¹ - A⁻¹` strictly decreases `powerAllocObj 1 A B`. -/
theorem svd_unrotated_diagonal_strict_drop :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosDef) (hB : B.PosDef)
      (hP : (activeMatrixWaterFilling 1 A B).PosSemidef), let _ := hA; let _ := hB; A * B ≠ B * A ∧
      powerAllocObj 1 A B (diagonal fun i ↦ (hP.isHermitian.eigenvalues i : ℂ)) <
        powerAllocObj 1 A B (activeMatrixWaterFilling 1 A B) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ if i.1 = 0 then 1 else 2
  let u : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1; let P0 := u * uᴴ
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 3 / 4 else -1 / 2) else (if j.1 = 0 then -1 / 2 else 1)
  have hA : A.PosDef := PosDef.diagonal fun i ↦
    by fin_cases i <;> exact Complex.lt_def.mpr ⟨by norm_num, by norm_num⟩
  have hAinv : A⁻¹ = diagonal fun i ↦ if i.1 = 0 then (1 : ℂ) else (1 / 2 : ℂ) := inv_eq_right_inv
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two])
  have hBA : B * (A⁻¹ + P0) = 1 := (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [B, hAinv, P0, u, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hB : B.PosDef :=
    inv_eq_left_inv hBA ▸ (hA.inv.add_posSemidef (posSemidef_self_mul_conjTranspose u)).inv
  have hP_eq : activeMatrixWaterFilling 1 A B = P0 :=
    (by simp [activeMatrixWaterFilling, inv_eq_right_inv hBA])
  have hP : (activeMatrixWaterFilling 1 A B).PosSemidef :=
    hP_eq ▸ posSemidef_self_mul_conjTranspose u
  set ev := hP.isHermitian.eigenvalues
  refine ⟨A, B, hA, hB, hP, fun h ↦ by
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01, ?_⟩
  have hopt : powerAllocObj 1 A B (activeMatrixWaterFilling 1 A B) = Real.log 4 - 3 / 4 := by
    rw [hP_eq, powerAllocObj, logReDet_def, reTrace_def, show (1 + A * P0).det.re = 4 by
      rw [det_fin_two]; simp [A, P0, u, Matrix.mul_apply, Fin.sum_univ_two]; norm_num,
      show (B * P0).trace.re = 3 / 4 by
        simp [Matrix.trace, Matrix.diag, B, P0, u, Matrix.mul_apply, Fin.sum_univ_two]; norm_num]
    ring
  have hev_sum : ev 0 + ev 1 = 2 := by
    have h1 : (activeMatrixWaterFilling 1 A B).trace.re = ev 0 + ev 1 := by
      simpa [Fin.sum_univ_two] using congr_arg Complex.re hP.isHermitian.trace_eq_sum_eigenvalues
    rw [hP_eq] at h1; simp [P0, u, Matrix.trace, Matrix.diag, Matrix.mul_apply] at h1; linarith
  have hev_zero : ev 0 = 0 ∨ ev 1 = 0 := by
    have h1 : (activeMatrixWaterFilling 1 A B).det.re = ev 0 * ev 1 := by
      simpa [Fin.prod_univ_two] using congr_arg Complex.re hP.isHermitian.det_eq_prod_eigenvalues
    rw [hP_eq, det_fin_two] at h1; simpa [P0, u, Matrix.mul_apply, eq_comm] using h1
  let M : Matrix (Fin 2) (Fin 2) ℂ := 1 + A * diagonal fun i ↦ (ev i : ℂ)
  have hdiag : powerAllocObj 1 A B (diagonal fun i ↦ (ev i : ℂ)) =
      Real.log ((1 + ev 0) * (1 + 2 * ev 1)) - (3 / 4 * ev 0 + ev 1) := by
    rw [powerAllocObj, logReDet_def, reTrace_def, show 1 + A * _ = M from rfl, det_fin_two,
      show (M 0 0 * M 1 1 - M 0 1 * M 1 0).re = (1 + ev 0) * (1 + 2 * ev 1) by simp [M, A],
      show (B * diagonal fun i ↦ (ev i : ℂ)).trace.re = 3 / 4 * ev 0 + ev 1 by
        simp [Matrix.trace, Matrix.diag, B, Matrix.mul_apply, Fin.sum_univ_two], one_mul]
  rw [hopt, hdiag]; rcases hev_zero with h0 | h1
  · rw [h0, show ev 1 = 2 by linarith]; norm_num
    have h54 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    rw [Real.log_div (by norm_num) (by norm_num)] at h54; linarith
  · rw [show ev 0 = 2 by linarith, h1]; norm_num
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)]

end Papers.arxiv_2112_02335
