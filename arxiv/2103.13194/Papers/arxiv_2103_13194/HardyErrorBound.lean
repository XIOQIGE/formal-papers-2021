module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Benjamin Unger, "Passivity
   preserving model reduction via spectral factorization", arXiv:2103.13194,
   https://arxiv.org/abs/2103.13194. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13194.Defs
public import Papers.arxiv_2103_13194.MimoKYP

import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Spectral Factorization Identity and `H₂` Error Bound (Theorem 3.1)

Formalizes the Hurwitz pencil bounds, Popov spectral factorization identity `H(-s)ᵀ H(s) = Φ(s)`,
Hardy–`L²` boundary isometry and Paley–Wiener orthogonality `L²(iℝ) = H₂(ℂ_+) ⊕ H₂(ℂ_-)`,
Frobenius–spectral submultiplicativity and `H₂`/`H∞` estimates, and **Theorem 3.1
(`thm:H2errorSpectralFactor`)** of Breiten–Unger (`arXiv:2103.13194`).
-/

open Complex Filter MeasureTheory Set Topology
open scoped FourierTransform InnerProductSpace Matrix Pointwise

public section

noncomputable section

namespace Papers.arxiv_2103_13194

/-! ### 1. Frobenius and Spectral (`ℓ²` Operator) Matrix Norm Bounds -/

section FrobeniusSpectralBounds

variable {p q m : Type*}

private lemma frobNorm_eq_frobenius_norm [Fintype p] [Fintype m] (M : Matrix p m ℂ) :
    frobNorm M = @Norm.norm (Matrix p m ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm M := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := p) (n := m) (α := ℂ)
  rw [frobNorm_def, frobNormSq_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

@[simp]
theorem frobNormSq_conjTranspose [Fintype p] [Fintype m] (M : Matrix p m ℂ) :
    frobNormSq Mᴴ = frobNormSq M := by
  simp only [frobNormSq_def, Matrix.conjTranspose_apply, norm_star]; exact Finset.sum_comm

theorem frobNormSq_smul [Fintype p] [Fintype m] (c : ℂ) (M : Matrix p m ℂ) :
    frobNormSq (c • M) = ‖c‖ ^ 2 * frobNormSq M := by
  simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem frobNorm_add_le [Fintype p] [Fintype m] (A B : Matrix p m ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := p) (n := m) (α := ℂ)
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]
  exact norm_add_le A B

/-- The spectral (`ℓ²` operator) norm of a complex matrix is bounded by its Frobenius norm. -/
theorem l2OpNorm_le_frobNorm [Fintype p] [Fintype m] [DecidableEq m] (M : Matrix p m ℂ) :
    l2OpNorm M ≤ frobNorm M := by
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := p) (n := m)
  rw [l2OpNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg M) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg M) (norm_nonneg x))).mp ?_
  change ‖(EuclideanSpace.equiv p ℂ).symm (M *ᵥ x.ofLp)‖ ^ 2 ≤ (frobNorm M * ‖x‖) ^ 2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, frobNorm_sq, frobNormSq_def,
    EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖∑ j : m, M i j * x.ofLp j‖ ^ 2 ≤ (∑ j : m, ‖M i j‖ ^ 2) * ∑ j : m, ‖x.ofLp j‖ ^ 2
  have htri : ‖∑ j : m, M i j * x.ofLp j‖ ≤ ∑ j : m, ‖M i j‖ * ‖x.ofLp j‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul (M i j) (x.ofLp j))
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖x.ofLp j‖))

/-- Left Frobenius–spectral submultiplicativity: `‖A B‖_F² ≤ ‖A‖₂² ‖B‖_F²`. -/
theorem frobNormSq_mul_le_l2OpNorm_sq_mul_frobNormSq [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype m] (A : Matrix p q ℂ) (B : Matrix q m ℂ) :
    frobNormSq (A * B) ≤ l2OpNorm A ^ 2 * frobNormSq B := by
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := p) (n := q)
  rw [frobNormSq_def, frobNormSq_def]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v : EuclideanSpace ℂ q := (EuclideanSpace.equiv q ℂ).symm (B.col j)
  have hcol : ∑ i : p, ‖(A * B) i j‖ ^ 2 = ‖(EuclideanSpace.equiv p ℂ).symm (A *ᵥ v)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have hv : ‖v‖ ^ 2 = ∑ k : q, ‖B k j‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [hcol, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [l2OpNorm_def] using A.l2_opNorm_mulVec v) 2

/-- Right Frobenius–spectral submultiplicativity: `‖A B‖_F² ≤ ‖A‖_F² ‖B‖₂²`. -/
theorem frobNormSq_mul_le_frobNormSq_mul_l2OpNorm_sq [Fintype p] [Fintype q] [Fintype m]
    [DecidableEq m] (A : Matrix p q ℂ) (B : Matrix q m ℂ) :
    frobNormSq (A * B) ≤ frobNormSq A * l2OpNorm B ^ 2 := by
  classical
  have h2 : l2OpNorm Bᴴ = l2OpNorm B := by
    let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := m) (n := q)
    let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := q) (n := m)
    simpa [l2OpNorm_def] using Matrix.l2_opNorm_conjTranspose B
  rw [← frobNormSq_conjTranspose (A * B), Matrix.conjTranspose_mul, mul_comm]
  exact (frobNormSq_mul_le_l2OpNorm_sq_mul_frobNormSq Bᴴ Aᴴ).trans_eq
    (by rw [h2, frobNormSq_conjTranspose])

end FrobeniusSpectralBounds

/-! ### 2. Hurwitz Pencil, Resolvent Bounds, and Hardy Space Membership -/

section HurwitzTransferBounds

variable {n m p : Type*}

/-- For Hurwitz-stable `A` and `Re s ≥ 0`, the shifted resolvent `s I_n - A` is invertible. -/
theorem isUnit_resolvent_of_isHurwitzStable [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal) :=
  (isHurwitzPencil_of_isHurwitzStable hA).2 s hs

open scoped Matrix.Norms.Frobenius in
private lemma exists_frobNorm_transferFun_zero_le [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 0 ≤ s.re → frobNorm (transferFun A B C 0 s) ≤ K / (1 + ‖s‖) := by
  obtain ⟨K₀, hK₀, hinv⟩ := (isHurwitzPencil_of_isHurwitzStable hA).exists_norm_inv_le
  refine ⟨‖C.map Complex.ofReal‖ * K₀ * ‖B.map Complex.ofReal‖, by positivity, fun s hs ↦ ?_⟩
  rw [frobNorm_eq_frobenius_norm, transferFun_eq, Matrix.map_zero _ Complex.ofReal_zero, add_zero]
  refine (Matrix.frobenius_norm_mul _ _).trans ?_
  calc
    ‖C.map Complex.ofReal * (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹‖ *
        ‖B.map Complex.ofReal‖
        ≤ (‖C.map Complex.ofReal‖ * ‖(s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹‖) *
            ‖B.map Complex.ofReal‖ := by gcongr; exact Matrix.frobenius_norm_mul _ _
    _ ≤ (‖C.map Complex.ofReal‖ * (K₀ / (1 + ‖s‖))) * ‖B.map Complex.ofReal‖ := by
          gcongr; exact hinv s hs
    _ = ‖C.map Complex.ofReal‖ * K₀ * ‖B.map Complex.ofReal‖ / (1 + ‖s‖) := by ring

private lemma exists_frobNorm_transferFun_le [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) :
    ∃ K : ℝ, ∀ s : ℂ, 0 ≤ s.re → frobNorm (transferFun A B C D s) ≤ K := by
  obtain ⟨K, hK, hbd⟩ := exists_frobNorm_transferFun_zero_le hA B C
  refine ⟨K + frobNorm (D.map Complex.ofReal), fun s hs ↦ ?_⟩
  rw [show transferFun A B C D s = transferFun A B C 0 s + D.map Complex.ofReal by
    ext i j; simp [transferFun_eq]]
  exact (frobNorm_add_le _ _).trans <| add_le_add
    ((hbd s hs).trans (div_le_self hK (by linarith [norm_nonneg s]))) le_rfl

open scoped Matrix.Norms.Frobenius in
private lemma differentiableAt_transferFun_zero [Fintype n] [DecidableEq n] [Finite m]
    [Finite p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) {s : ℂ} (hs : 0 ≤ s.re) :
    DifferentiableAt ℂ (transferFun A B C 0) s := by
  have _ : Fintype m := Fintype.ofFinite m; have _ : Fintype p := Fintype.ofFinite p
  rw [show transferFun A B C 0 = Matrix.pencilTransfer (1 : Matrix n n ℂ)
      (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal) by
    ext z i j
    rw [transferFun_eq, Matrix.pencilTransfer_def, Matrix.map_zero _ Complex.ofReal_zero, add_zero]]
  exact (Matrix.hasDerivAt_pencilTransfer (1 : Matrix n n ℂ) (A.map Complex.ofReal)
    (B.map Complex.ofReal) (C.map Complex.ofReal)
    (isUnit_resolvent_of_isHurwitzStable hA hs)).differentiableAt

/-- For Hurwitz-stable `A`, the transfer function `ω ↦ G(iω)` is continuous on `ℝ`. -/
theorem continuous_transferFun_imag [Fintype n] [DecidableEq n] [Finite m] [Finite p]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) :
    Continuous (fun ω : ℝ ↦ transferFun A B C D (I * (ω : ℂ))) := by
  have h0 : Continuous (fun ω : ℝ ↦ transferFun A B C 0 (I * (ω : ℂ))) :=
    continuous_iff_continuousAt.mpr fun ω ↦
      (differentiableAt_transferFun_zero hA B C (s := I * (ω : ℂ)) (by simp)).continuousAt.comp
        (f := fun t : ℝ ↦ I * (t : ℂ)) (continuous_const.mul Complex.continuous_ofReal).continuousAt
  rw [show (fun ω : ℝ ↦ transferFun A B C D (I * (ω : ℂ))) =
      fun ω : ℝ ↦ transferFun A B C 0 (I * (ω : ℂ)) + D.map Complex.ofReal by
    ext ω i j; simp [transferFun_eq]]
  exact h0.add continuous_const

/-- For Hurwitz-stable `A`, the reflected transpose `ω ↦ G(-iω)ᵀ` is continuous on `ℝ`. -/
theorem continuous_transpose_neg_transferFun_imag [Fintype n] [DecidableEq n] [Finite m]
    [Finite p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    Continuous (fun ω : ℝ ↦ (transferFun A B C D (-(I * (ω : ℂ))))ᵀ) := by
  have hneg : Continuous (fun ω : ℝ ↦ transferFun A B C D (-(I * (ω : ℂ)))) := by
    convert (continuous_transferFun_imag hA B C D).comp continuous_neg using 1
    ext ω i j; simp
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).comp ((continuous_apply j).comp hneg)

/-- For Hurwitz-stable `A`, `ω ↦ ‖G(iω)‖₂` is bounded above on `ℝ` (`G ∈ L∞(iℝ)`). -/
theorem bddAbove_l2OpNorm_transferFun_imag [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    BddAbove (Set.range fun ω : ℝ ↦ l2OpNorm (transferFun A B C D (I * (ω : ℂ)))) := by
  obtain ⟨K, hbd⟩ := exists_frobNorm_transferFun_le hA B C D
  exact ⟨K, by rintro _ ⟨ω, rfl⟩; exact (l2OpNorm_le_frobNorm _).trans (hbd _ (by simp))⟩

/-- For Hurwitz-stable `A`, `ω ↦ ‖G(-iω)ᵀ‖₂` is bounded above on `ℝ` (`G(-·)ᵀ ∈ L∞(iℝ)`). -/
theorem bddAbove_l2OpNorm_transpose_neg_transferFun_imag [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    BddAbove (Set.range fun ω : ℝ ↦ l2OpNorm ((transferFun A B C D (-(I * (ω : ℂ))))ᵀ)) := by
  obtain ⟨K, hbd⟩ := exists_frobNorm_transferFun_le hA B C D
  refine ⟨K, ?_⟩; rintro _ ⟨ω, rfl⟩
  refine (l2OpNorm_le_frobNorm _).trans ?_
  rw [frobNorm_def, frobNormSq_transpose, ← frobNorm_def]; exact hbd _ (by simp)

/-- A strictly proper Hurwitz-stable transfer function (`D = 0`) lies in `H₂(ℂ_+)`. -/
theorem isInH2Right_transferFun_zero_feedthrough [Fintype n] [DecidableEq n] [Finite m]
    [Finite p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    IsInH2Right (transferFun A B C 0) := by
  have _ : Fintype m := Fintype.ofFinite m; have _ : Fintype p := Fintype.ofFinite p
  obtain ⟨K, _, hbd⟩ := exists_frobNorm_transferFun_zero_le hA B C
  rw [isInH2Right_iff]; intro i j
  let _ := Matrix.frobeniusNormedAddCommGroup (m := p) (n := m) (α := ℂ)
  let _ := Matrix.frobeniusNormedSpace (R := ℂ) (m := p) (n := m) (α := ℂ)
  let eij : Matrix p m ℂ →L[ℂ] ℂ :=
    ⟨⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      (continuous_apply j).comp (continuous_apply i)⟩
  have hdiff_cl : ∀ s ∈ Complex.closedRightHalfPlane,
      DifferentiableAt ℂ (fun z ↦ transferFun A B C 0 z i j) s := fun s hs ↦
    eij.differentiableAt.comp s
      (differentiableAt_transferFun_zero hA B C (Complex.mem_closedRightHalfPlane_iff.mp hs))
  refine Complex.isInHalfPlaneHardy_of_norm_le_div
    (fun s hs ↦ (hdiff_cl s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hdiff_cl s
      (Complex.openRightHalfPlane_subset_closedRightHalfPlane hs)).differentiableWithinAt)
    ⟨K, fun s hs ↦ le_trans (b := frobNorm (transferFun A B C 0 s))
      (by rw [frobNorm_eq_frobenius_norm]; exact Matrix.norm_apply_le_frobenius_norm _ i j)
      (hbd s (Complex.mem_closedRightHalfPlane_iff.mp hs))⟩

/-- The difference of two Hurwitz-stable transfer functions with equal feedthrough `D = Dtilde`
belongs to `H₂(ℂ_+)`. -/
theorem isInH2Right_sub_of_eq_feedthrough {ntilde : Type*} [Fintype n] [DecidableEq n]
    [Fintype ntilde] [DecidableEq ntilde] [Finite m] [Finite p]
    {A : Matrix n n ℝ} {Atilde : Matrix ntilde ntilde ℝ}
    (hA : A.IsHurwitzStable) (hAtilde : Atilde.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Btilde : Matrix ntilde m ℝ) (Ctilde : Matrix p ntilde ℝ) (Dtilde : Matrix p m ℝ)
    (hD : D = Dtilde) :
    IsInH2Right (fun s ↦ transferFun A B C D s - transferFun Atilde Btilde Ctilde Dtilde s) := by
  subst hD
  have h1 := isInH2Right_iff.mp (isInH2Right_transferFun_zero_feedthrough hA B C)
  have h2 := isInH2Right_iff.mp (isInH2Right_transferFun_zero_feedthrough hAtilde Btilde Ctilde)
  rw [isInH2Right_iff]; intro i j
  convert (h1 i j).sub (h2 i j) using 1; ext s; simp [transferFun_eq]

end HurwitzTransferBounds

/-! ### 3. Spectral Factorization Identity (`H(-s)ᵀ H(s) = Φ(s)`) -/

section SpectralFactorization

private lemma map_ofReal_mul {p q r : Type*} [Fintype q]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- **Spectral factorization identity** (Section 3, eq. (3.1)): if `(X, L, M)` is a spectral factor
of `(A, B, C, D)`, then `H(-s)ᵀ H(s) = Φ(s)` at every `s` where `s I_n - A` and `-s I_n - A` are
invertible. -/
theorem spectralFactor_mul_eq_popovFun {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hSF : IsSpectralFactor A B C D X L M) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal))
    (hns : IsUnit ((-s) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)) :
    (transferFun A B L M (-s))ᵀ * transferFun A B L M s = popovFun A B C D s := by
  have hW := (isSpectralFactor_iff.mp hSF).2
  set Ac := A.map Complex.ofReal; set Bc := B.map Complex.ofReal
  set Cc := C.map Complex.ofReal; set Dc := D.map Complex.ofReal
  set Xc := X.map Complex.ofReal; set Lc := L.map Complex.ofReal; set Mc := M.map Complex.ofReal
  set Rp := (s • (1 : Matrix n n ℂ) - Ac)⁻¹; set Rn := ((-s) • (1 : Matrix n n ℂ) - Ac)⁻¹
  have h11 : -Aᵀ * X - X * A = Lᵀ * L := by
    ext i j; simpa [kypMatrix_inl_inl] using congrFun (congrFun hW (Sum.inl i)) (Sum.inl j)
  have h12 : Cᵀ - X * B = Lᵀ * M := by
    ext i j; simpa [kypMatrix_inl_inr] using congrFun (congrFun hW (Sum.inl i)) (Sum.inr j)
  have h21 : C - Bᵀ * X = Mᵀ * L := by
    ext i j; simpa [kypMatrix_inr_inl] using congrFun (congrFun hW (Sum.inr i)) (Sum.inl j)
  have h22 : D + Dᵀ = Mᵀ * M := by
    ext i j; simpa [kypMatrix_inr_inr] using congrFun (congrFun hW (Sum.inr i)) (Sum.inr j)
  have h11c : Lcᵀ * Lc =
      ((-s) • (1 : Matrix n n ℂ) - Acᵀ) * Xc + Xc * (s • (1 : Matrix n n ℂ) - Ac) := by
    have hm : -Acᵀ * Xc - Xc * Ac = Lcᵀ * Lc := by
      simpa [Ac, Xc, Lc, map_ofReal_mul, Matrix.map_sub, Matrix.map_neg, Matrix.transpose_map]
        using congrArg (Matrix.map · Complex.ofReal) h11
    rw [← hm, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, neg_smul, Matrix.neg_mul]; abel
  have h12c : Lcᵀ * Mc = Ccᵀ - Xc * Bc := by
    simpa [Bc, Cc, Xc, Lc, Mc, map_ofReal_mul, Matrix.map_sub, Matrix.transpose_map]
      using (congrArg (Matrix.map · Complex.ofReal) h12).symm
  have h21c : Mcᵀ * Lc = Cc - Bcᵀ * Xc := by
    simpa [Bc, Cc, Xc, Lc, Mc, map_ofReal_mul, Matrix.map_sub, Matrix.transpose_map]
      using (congrArg (Matrix.map · Complex.ofReal) h21).symm
  have h22c : Mcᵀ * Mc = Dc + Dcᵀ := by
    simpa [Dc, Mc, map_ofReal_mul, Matrix.map_add, Matrix.transpose_map]
      using (congrArg (Matrix.map · Complex.ofReal) h22).symm
  have hRp : (s • (1 : Matrix n n ℂ) - Ac) * Rp = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hs)
  have hRnT : Rnᵀ * ((-s) • (1 : Matrix n n ℂ) - Acᵀ) = 1 := by
    simpa [Rn, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one] using congrArg Matrix.transpose
        (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hns))
  have hmid : Rnᵀ * (Lcᵀ * Lc) * Rp = Xc * Rp + Rnᵀ * Xc := by
    rw [h11c, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rnᵀ, hRnT, Matrix.one_mul, hRp, Matrix.mul_one]
  rw [popovFun_def, transferFun_eq, transferFun_eq, transferFun_eq, transferFun_eq]
  change (Lc * Rn * Bc + Mc)ᵀ * (Lc * Rp * Bc + Mc) = (Cc * Rp * Bc + Dc) + (Cc * Rn * Bc + Dc)ᵀ
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]
  have hterm1 : Bcᵀ * (Rnᵀ * (Lcᵀ * (Lc * (Rp * Bc)))) =
      Bcᵀ * (Xc * (Rp * Bc)) + Bcᵀ * (Rnᵀ * (Xc * Bc)) := by
    have : Rnᵀ * (Lcᵀ * (Lc * (Rp * Bc))) = (Rnᵀ * (Lcᵀ * Lc) * Rp) * Bc := by
      simp only [Matrix.mul_assoc]
    rw [this, hmid]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have hterm2 : Bcᵀ * (Rnᵀ * (Lcᵀ * Mc)) = Bcᵀ * (Rnᵀ * Ccᵀ) - Bcᵀ * (Rnᵀ * (Xc * Bc)) := by
    rw [h12c, Matrix.mul_sub, Matrix.mul_sub]
  have hterm3 : Mcᵀ * (Lc * (Rp * Bc)) = Cc * (Rp * Bc) - Bcᵀ * (Xc * (Rp * Bc)) := by
    rw [← Matrix.mul_assoc Mcᵀ, h21c]; simp only [Matrix.sub_mul, Matrix.mul_assoc]
  rw [hterm1, hterm2, hterm3, h22c]; abel

end SpectralFactorization

/-! ### 4. Hardy–`L²` Isometry, Paley–Wiener Orthogonality, and Norm Estimates -/

section HardyOrthogonalityAndNorms

variable {p q r m : Type*}

/-- Nonnegativity of `h2RightNormSq` for any matrix-valued function. -/
theorem h2RightNormSq_nonneg [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) :
    0 ≤ h2RightNormSq G := by
  rw [h2RightNormSq_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ integral_nonneg fun _ ↦ frobNormSq_nonneg _

@[simp]
theorem h2RightNorm_sq [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) :
    h2RightNorm G ^ 2 = h2RightNormSq G := by
  rw [h2RightNorm_def]; exact Real.sq_sqrt (h2RightNormSq_nonneg G)

/-- Nonnegativity of `lInfImagNorm`. -/
theorem lInfImagNorm_nonneg [Fintype p] [Fintype m] [DecidableEq m] (F : ℂ → Matrix p m ℂ) :
    0 ≤ lInfImagNorm F := by
  rw [lInfImagNorm_def]; exact Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ h ▸ l2OpNorm_nonneg _

/-- Nonnegativity of `hInfRightNorm`. -/
theorem hInfRightNorm_nonneg [Fintype p] [Fintype m] [DecidableEq m] (G : ℂ → Matrix p m ℂ) :
    0 ≤ hInfRightNorm G := by
  rw [hInfRightNorm_def]; exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ l2OpNorm_nonneg _

private lemma integral_frobNormSq_eq_sum [Fintype p] [Fintype m] {M : ℝ → Matrix p m ℂ}
    (hM : ∀ i j, Integrable (fun ω : ℝ ↦ ‖M ω i j‖ ^ 2) volume) :
    Integrable (fun ω : ℝ ↦ frobNormSq (M ω)) volume ∧
      ∫ ω : ℝ, frobNormSq (M ω) = ∑ i : p, ∑ j : m, ∫ ω : ℝ, ‖M ω i j‖ ^ 2 := by
  simp_rw [frobNormSq_def]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hM i j, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hM i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hM i j

/-- Boundary square-integrability of `‖F(iω)‖_F²` for `F ∈ H₂(ℂ_+)`. -/
theorem integrable_frobNormSq_imag_of_isInH2Right [Fintype p] [Fintype m]
    {F : ℂ → Matrix p m ℂ} (hF : IsInH2Right F) :
    Integrable (fun ω : ℝ ↦ frobNormSq (F (I * (ω : ℂ)))) volume :=
  (integral_frobNormSq_eq_sum fun i j ↦ (isInH2Right_iff.mp hF i j).integrable_sq_boundary).1

private lemma l2ImagNormSq_eq_sum_integral_sq [Fintype p] [Fintype m]
    {F : ℂ → Matrix p m ℂ} (hF : IsInH2Right F) :
    l2ImagNormSq F = ∑ i : p, ∑ j : m, ∫ ω : ℝ, ‖F (I * (ω : ℂ)) i j‖ ^ 2 := by
  rw [l2ImagNormSq_def]
  exact (integral_frobNormSq_eq_sum fun i j ↦ (isInH2Right_iff.mp hF i j).integrable_sq_boundary).2

private lemma vertical_frobNormSq_props [Fintype p] [Fintype m]
    {F : ℂ → Matrix p m ℂ} (hF : IsInH2Right F) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun ω : ℝ ↦ frobNormSq (F ((σ : ℂ) + I * (ω : ℂ)))) volume ∧
      ∫ ω : ℝ, frobNormSq (F ((σ : ℂ) + I * (ω : ℂ))) =
        ∑ i : p, ∑ j : m, ∫ ω : ℝ, ‖F ((σ : ℂ) + I * (ω : ℂ)) i j‖ ^ 2 ∧
      ∫ ω : ℝ, frobNormSq (F ((σ : ℂ) + I * (ω : ℂ))) ≤ l2ImagNormSq F := by
  have hF' := isInH2Right_iff.mp hF
  obtain ⟨hint, hsum⟩ := integral_frobNormSq_eq_sum fun i j ↦ (hF' i j).integrable_sq_vertical hσ
  refine ⟨hint, hsum, ?_⟩
  rw [hsum, l2ImagNormSq_eq_sum_integral_sq hF]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    (hF' i j).integral_norm_sq_vertical_le hσ

private lemma tendsto_integral_norm_sq_vertical_of_isInHalfPlaneHardy {f : ℂ → ℂ}
    (hf : Complex.IsInHalfPlaneHardy f) :
    Tendsto (fun σ : ℝ ↦ ∫ ω : ℝ, ‖f ((σ : ℂ) + I * (ω : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω : ℝ, ‖f (I * (ω : ℂ))‖ ^ 2)) := by
  obtain ⟨σ₀, hσ₀, hrep, hnorm, _, _⟩ := Complex.paleyWiener_converse hf
  have ht := (Complex.tendsto_integral_norm_halfPlaneLaplace_sq hσ₀).const_mul (2 * Real.pi)
  rw [show (2 * Real.pi) * ∫ t in Ioi (0 : ℝ), ‖σ₀ t‖ ^ 2 = ∫ ω : ℝ, ‖f (I * (ω : ℂ))‖ ^ 2 by
    rw [← hnorm, Complex.halfPlaneHardyNormSq_eq_integral, ← mul_assoc,
      mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    dsimp only; rw [hrep ((σ : ℂ) + I * (ω : ℂ)) (by simp [hσ])])

/-- **Hardy–`L²` boundary isometry** (Curtain–Zwart Lemma A.6.18): for `F ∈ H₂(ℂ_+)`,
`‖F‖_{H₂(ℂ_+)}² = ‖F‖_{L²(iℝ)}²`. -/
theorem h2RightNormSq_eq_l2ImagNormSq [Fintype p] [Fintype m]
    {F : ℂ → Matrix p m ℂ} (hF : IsInH2Right F) :
    h2RightNormSq F = l2ImagNormSq F := by
  set S : Set ℝ := {r : ℝ | ∃ σ : ℝ, 0 < σ ∧
    r = ∫ ω : ℝ, frobNormSq (F ((σ : ℂ) + I * (ω : ℂ)))}
  have hle_bdry : ∀ r ∈ S, r ≤ l2ImagNormSq F := by
    rintro _ ⟨σ, hσ, rfl⟩; exact (vertical_frobNormSq_props hF hσ).2.2
  rw [h2RightNormSq_def]
  refine le_antisymm (csSup_le ⟨_, 1, one_pos, rfl⟩ hle_bdry) ?_
  have htend : Tendsto (fun σ : ℝ ↦ ∫ ω : ℝ, frobNormSq (F ((σ : ℂ) + I * (ω : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (l2ImagNormSq F)) := by
    rw [l2ImagNormSq_eq_sum_integral_sq hF]
    refine (tendsto_finsetSum (Finset.univ : Finset p) fun i _ ↦
      tendsto_finsetSum (Finset.univ : Finset m) fun j _ ↦
        tendsto_integral_norm_sq_vertical_of_isInHalfPlaneHardy
          (isInH2Right_iff.mp hF i j)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    exact (vertical_frobNormSq_props hF hσ).2.1.symm
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦
    le_csSup ⟨l2ImagNormSq F, hle_bdry⟩ ⟨σ, hσ, rfl⟩)

/-- `‖F‖_{H₂(ℂ_+)} = ‖F‖_{L²(iℝ)}` for `F ∈ H₂(ℂ_+)`. -/
theorem h2RightNorm_eq_l2ImagNorm [Fintype p] [Fintype m]
    {F : ℂ → Matrix p m ℂ} (hF : IsInH2Right F) :
    h2RightNorm F = l2ImagNorm F := by
  rw [h2RightNorm_def, l2ImagNorm_def, h2RightNormSq_eq_l2ImagNormSq hF]

/-- Left/right Hardy norm symmetry: `‖F(-·)ᵀ‖_{H₂(ℂ_-)}² = ‖F‖_{H₂(ℂ_+)}²`. -/
theorem h2LeftNormSq_transpose_neg_eq_h2RightNormSq [Fintype p] [Fintype m]
    (F : ℂ → Matrix p m ℂ) :
    h2LeftNormSq (fun s ↦ (F (-s))ᵀ) = h2RightNormSq F := by
  rw [h2LeftNormSq_def, h2RightNormSq_def]; congr 1; ext r
  refine exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  rw [show (fun ω : ℝ ↦ frobNormSq ((F (-(-(σ : ℂ) - I * (ω : ℂ))))ᵀ)) =
      fun ω : ℝ ↦ frobNormSq (F ((σ : ℂ) + I * (ω : ℂ))) by
    ext ω; rw [frobNormSq_transpose]; congr 2; ring]

/-- Left/right Hardy norm symmetry: `‖F(-·)ᵀ‖_{H₂(ℂ_-)} = ‖F‖_{H₂(ℂ_+)}`. -/
theorem h2LeftNorm_transpose_neg_eq_h2RightNorm [Fintype p] [Fintype m]
    (F : ℂ → Matrix p m ℂ) :
    h2LeftNorm (fun s ↦ (F (-s))ᵀ) = h2RightNorm F := by
  rw [h2LeftNorm_def, h2RightNorm_def, h2LeftNormSq_transpose_neg_eq_h2RightNormSq]

/-- Imaginary-axis `L²` norm invariance under reflection and transpose. -/
theorem l2ImagNormSq_transpose_neg [Fintype p] [Fintype m] (F : ℂ → Matrix p m ℂ) :
    l2ImagNormSq (fun s ↦ (F (-s))ᵀ) = l2ImagNormSq F := by
  rw [l2ImagNormSq_def, l2ImagNormSq_def, show (fun ω : ℝ ↦ frobNormSq ((F (-(I * (ω : ℂ))))ᵀ)) =
      fun ω : ℝ ↦ frobNormSq (F (I * ((-ω : ℝ) : ℂ))) by ext ω; rw [frobNormSq_transpose]; simp]
  exact integral_neg_eq_self (fun ω : ℝ ↦ frobNormSq (F (I * (ω : ℂ)))) volume

theorem l2ImagNorm_transpose_neg [Fintype p] [Fintype m] (F : ℂ → Matrix p m ℂ) :
    l2ImagNorm (fun s ↦ (F (-s))ᵀ) = l2ImagNorm F := by
  rw [l2ImagNorm_def, l2ImagNorm_def, l2ImagNormSq_transpose_neg]

private def dampedPosSlice (σ : ℝ → ℂ) (η : ℝ) : ℝ → ℂ :=
  Set.indicator (Ioi (0 : ℝ)) (fun t ↦ (Real.exp (-η * t) : ℂ) * σ t)

private lemma integrable_dampedPosSlice {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {η : ℝ} (hη : 0 < η) :
    Integrable (dampedPosSlice σ η) volume := by
  rw [dampedPosSlice, integrable_indicator_iff measurableSet_Ioi]
  exact (Complex.integrableOn_mul_exp_neg_of_memLp hσ (z := (η : ℂ)) (by simpa using hη)).congr_fun
    (fun t _ ↦ by simp [Complex.ofReal_exp, mul_comm (σ t)]) measurableSet_Ioi

private lemma memLp_dampedPosSlice {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {η : ℝ} (hη : 0 ≤ η) :
    MemLp (dampedPosSlice σ η) 2 volume := by
  rw [dampedPosSlice, memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet]
  refine hσ.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul hσ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))

private lemma fourier_dampedPosSlice_eq (σ : ℝ → ℂ) (η ω : ℝ) :
    𝓕 (dampedPosSlice σ η) (ω / (2 * Real.pi)) =
      Complex.halfPlaneLaplace σ ((η : ℂ) + I * (ω : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Complex.halfPlaneLaplace_def]
  simp only [smul_eq_mul]; rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht]; simp only [dampedPosSlice, indicator_of_mem ht]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hexp : exp (-2 * (Real.pi : ℂ) * (t : ℂ) * ((ω / (2 * Real.pi) : ℝ) : ℂ) * I) *
        (Real.exp (-η * t) : ℂ) = exp (-((η : ℂ) + I * (ω : ℂ)) * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; field_simp [hpi]; ring
    rw [← hexp]; push_cast; ring
  · simp [dampedPosSlice, ht]

private lemma norm_toLp_complex_sq {u : ℝ → ℂ} (hu : MemLp u 2 volume) :
    ‖hu.toLp u‖ ^ 2 = ∫ ω : ℝ, ‖u ω‖ ^ 2 := by
  have h : ((‖hu.toLp u‖ ^ 2 : ℝ) : ℂ) = ∫ ω : ℝ, ⟪(hu.toLp u) ω, (hu.toLp u) ω⟫_ℂ := by
    simpa [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] using
      L2.inner_def (𝕜 := ℂ) (hu.toLp u) (hu.toLp u)
  rw [← Complex.ofReal_inj, h, ← integral_complex_ofReal]
  exact integral_congr_ae (hu.coeFn_toLp.mono fun ω hω ↦ by dsimp only; rw [hω]; simp)

private lemma norm_toLp_sub_eq_sqrt {u v : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) :
    ‖hu.toLp u - hv.toLp v‖ = Real.sqrt (∫ ω : ℝ, ‖v ω - u ω‖ ^ 2) := by
  have hsub : hu.toLp u - hv.toLp v = (hu.sub hv).toLp (u - v) := by
    ext1
    filter_upwards [Lp.coeFn_sub (hu.toLp u) (hv.toLp v), hu.coeFn_toLp, hv.coeFn_toLp,
      (hu.sub hv).coeFn_toLp] with ω h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
  rw [← Real.sqrt_sq (norm_nonneg _), hsub, norm_toLp_complex_sq]
  congr 1; exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [norm_sub_rev])

private lemma integral_vertical_mul_star_neg_eq_zero {f g : ℂ → ℂ}
    (hf : Complex.IsInHalfPlaneHardy f) (hg : Complex.IsInHalfPlaneHardy g)
    {η : ℝ} (hη : 0 < η) :
    ∫ ω : ℝ, f ((η : ℂ) + I * (ω : ℂ)) * star (g ((η : ℂ) + I * ((-ω : ℝ) : ℂ))) = 0 := by
  obtain ⟨σf, hσf, hrepf, _, _, _⟩ := Complex.paleyWiener_converse hf
  obtain ⟨σg, hσg, hrepg, _, _, _⟩ := Complex.paleyWiener_converse hg
  let ψf := dampedPosSlice σf η; let ψg := dampedPosSlice σg η; let φg := fun t ↦ ψg (-t)
  have hψf_int : Integrable ψf volume := integrable_dampedPosSlice hσf hη
  have hψf_mem : MemLp ψf 2 volume := memLp_dampedPosSlice hσf hη.le
  have hφg_int : Integrable φg volume := (integrable_dampedPosSlice hσg hη).comp_neg
  have hφg_mem : MemLp φg 2 volume :=
    (memLp_dampedPosSlice hσg hη.le).comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hfourier_φg : ∀ ξ : ℝ, 𝓕 φg ξ = 𝓕 ψg (-ξ) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self (fun t : ℝ ↦ exp (↑(-2 * Real.pi * t * ξ) * I) • ψg (-t)) volume]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp only [neg_neg]; congr 2; push_cast; ring)
  have horth_ξ : ∫ ξ : ℝ, 𝓕 ψf ξ * star (𝓕 φg ξ) = 0 := by
    have hinner : ∫ ξ : ℝ, 𝓕 ψf ξ * star (𝓕 φg ξ) =
        ⟪(𝓕 (hφg_mem.toLp φg) : Lp ℂ 2 volume), (𝓕 (hψf_mem.toLp ψf) : Lp ℂ 2 volume)⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hφg_int.coeFn_fourier_toLp hφg_mem,
        hψf_int.coeFn_fourier_toLp hψf_mem] with ξ h1 h2
      rw [h1, h2]; simp [RCLike.inner_apply]
    rw [hinner, Lp.inner_fourier_eq, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hφg_mem.coeFn_toLp, hψf_mem.coeFn_toLp] with t h1 h2
    rw [h1, h2]; simp only [RCLike.inner_apply, Pi.zero_apply]
    by_cases ht : 0 < t
    · simp [φg, ψg, dampedPosSlice, show -t ∉ Ioi (0 : ℝ) by simp; linarith]
    · simp [ψf, dampedPosSlice, ht]
  rw [show (fun ω : ℝ ↦ f ((η : ℂ) + I * (ω : ℂ)) * star (g ((η : ℂ) + I * ((-ω : ℝ) : ℂ)))) =
      fun ω : ℝ ↦ 𝓕 ψf (ω / (2 * Real.pi)) * star (𝓕 φg (ω / (2 * Real.pi))) by
    ext ω; rw [hrepf _ (by simp [hη]), hrepg _ (by simp [hη]), ← fourier_dampedPosSlice_eq σf η ω,
      ← fourier_dampedPosSlice_eq σg η (-ω), hfourier_φg, neg_div],
    Measure.integral_comp_div (fun ξ : ℝ ↦ 𝓕 ψf ξ * star (𝓕 φg ξ)) (2 * Real.pi), horth_ξ,
    smul_zero]

/-- **Paley–Wiener orthogonality (`L²(iℝ) = H₂(ℂ_+) ⊕ H₂(ℂ_-)`)**: for any `f, g ∈ H₂(ℂ_+)`,
`∫ ω, f(iω) * star (g(-iω)) = 0`. -/
theorem integral_conj_mul_neg_eq_zero_of_isInHalfPlaneHardy {f g : ℂ → ℂ}
    (hf : Complex.IsInHalfPlaneHardy f) (hg : Complex.IsInHalfPlaneHardy g) :
    ∫ ω : ℝ, f (I * (ω : ℂ)) * star (g (-(I * (ω : ℂ)))) = 0 := by
  let a₀ : ℝ → ℂ := fun ω ↦ f (I * (ω : ℂ)); let b₀ : ℝ → ℂ := fun ω ↦ g (I * ((-ω : ℝ) : ℂ))
  have ha₀_mem : MemLp a₀ 2 volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable_boundary).mpr
      hf.integrable_sq_boundary
  have hb₀_mem : MemLp b₀ 2 volume :=
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable_boundary).mpr
      hg.integrable_sq_boundary).comp_measurePreserving (Measure.measurePreserving_neg volume)
  let A₀ := ha₀_mem.toLp a₀; let B₀ := hb₀_mem.toLp b₀
  have hgoal : ∫ ω : ℝ, f (I * (ω : ℂ)) * star (g (-(I * (ω : ℂ)))) = ⟪B₀, A₀⟫_ℂ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hb₀_mem.coeFn_toLp, ha₀_mem.coeFn_toLp] with ω h1 h2
    rw [h1, h2]; simp [a₀, b₀, RCLike.inner_apply]
  rw [hgoal]; refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  have hbound : ∀ η : ℝ, 0 < η → ‖⟪B₀, A₀⟫_ℂ‖ ≤
      ‖B₀‖ * Real.sqrt (∫ ω : ℝ, ‖f ((η : ℂ) + I * (ω : ℂ)) - f (I * (ω : ℂ))‖ ^ 2) +
        Real.sqrt (∫ ω : ℝ, ‖g ((η : ℂ) + I * (ω : ℂ)) - g (I * (ω : ℂ))‖ ^ 2) * ‖A₀‖ := by
    intro η hη
    let aη : ℝ → ℂ := fun ω ↦ f ((η : ℂ) + I * (ω : ℂ))
    let bη : ℝ → ℂ := fun ω ↦ g ((η : ℂ) + I * ((-ω : ℝ) : ℂ))
    have haη_mem : MemLp aη 2 volume :=
      (memLp_two_iff_integrable_sq_norm (hf.continuous_vertical hη).aestronglyMeasurable).mpr
        (hf.integrable_sq_vertical hη)
    have hbη_mem : MemLp bη 2 volume :=
      ((memLp_two_iff_integrable_sq_norm (hg.continuous_vertical hη).aestronglyMeasurable).mpr
        (hg.integrable_sq_vertical hη)).comp_measurePreserving
        (Measure.measurePreserving_neg volume)
    let Aη := haη_mem.toLp aη; let Bη := hbη_mem.toLp bη
    have hinner_η : ⟪Bη, Aη⟫_ℂ = 0 := by
      have heq : ⟪Bη, Aη⟫_ℂ = ∫ ω : ℝ, aη ω * star (bη ω) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hbη_mem.coeFn_toLp, haη_mem.coeFn_toLp] with ω h1 h2
        rw [h1, h2]; simp [RCLike.inner_apply]
      rw [heq]; exact integral_vertical_mul_star_neg_eq_zero hf hg hη
    have hAη_le : ‖Aη‖ ≤ ‖A₀‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_toLp_complex_sq haη_mem, norm_toLp_complex_sq ha₀_mem]
      exact hf.integral_norm_sq_vertical_le hη)
    have hdiffB : ‖B₀ - Bη‖ =
        Real.sqrt (∫ ω : ℝ, ‖g ((η : ℂ) + I * (ω : ℂ)) - g (I * (ω : ℂ))‖ ^ 2) := by
      rw [norm_toLp_sub_eq_sqrt hb₀_mem hbη_mem]; congr 1
      exact integral_neg_eq_self
        (fun ω : ℝ ↦ ‖g ((η : ℂ) + I * (ω : ℂ)) - g (I * (ω : ℂ))‖ ^ 2) volume
    have hsplit : ⟪B₀, A₀⟫_ℂ = ⟪B₀, A₀ - Aη⟫_ℂ + ⟪B₀ - Bη, Aη⟫_ℂ := by
      rw [inner_sub_right, inner_sub_left, hinner_η]; ring
    rw [hsplit]
    calc
      ‖⟪B₀, A₀ - Aη⟫_ℂ + ⟪B₀ - Bη, Aη⟫_ℂ‖ ≤ ‖⟪B₀, A₀ - Aη⟫_ℂ‖ + ‖⟪B₀ - Bη, Aη⟫_ℂ‖ :=
        norm_add_le _ _
      _ ≤ ‖B₀‖ * ‖A₀ - Aη‖ + ‖B₀ - Bη‖ * ‖Aη‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖B₀‖ * ‖A₀ - Aη‖ + ‖B₀ - Bη‖ * ‖A₀‖ := by gcongr
      _ = _ := by rw [norm_toLp_sub_eq_sqrt ha₀_mem haη_mem, hdiffB]
  have htend : Tendsto (fun η : ℝ ↦
      ‖B₀‖ * Real.sqrt (∫ ω : ℝ, ‖f ((η : ℂ) + I * (ω : ℂ)) - f (I * (ω : ℂ))‖ ^ 2) +
        Real.sqrt (∫ ω : ℝ, ‖g ((η : ℂ) + I * (ω : ℂ)) - g (I * (ω : ℂ))‖ ^ 2) * ‖A₀‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((hf.tendsto_boundary.sqrt).const_mul ‖B₀‖).add
      ((hg.tendsto_boundary.sqrt).mul_const ‖A₀‖)
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hbound)

/-- Orthogonal `L²(iℝ)` decomposition `‖E + E(-·)ᵀ‖_{L²(iℝ)}² = 2 ‖E‖_{H₂(ℂ_+)}²` for
`E ∈ H₂(ℂ_+)`. -/
theorem l2ImagNormSq_add_transpose_neg_of_isInH2Right [Fintype m]
    {E : ℂ → Matrix m m ℂ} (hE : IsInH2Right E) :
    l2ImagNormSq (fun s ↦ E s + (E (-s))ᵀ) = 2 * h2RightNormSq E := by
  have hE' := isInH2Right_iff.mp hE
  have h_pt : ∀ ω : ℝ, frobNormSq (E (I * (ω : ℂ)) + (E (-(I * (ω : ℂ))))ᵀ) =
      (frobNormSq (E (I * (ω : ℂ))) + frobNormSq ((E (-(I * (ω : ℂ))))ᵀ)) +
        2 * ∑ i : m, ∑ j : m,
          (E (I * (ω : ℂ)) i j * star (E (-(I * (ω : ℂ))) j i)).re := fun ω ↦ by
    simp only [frobNormSq_def, Matrix.add_apply, Matrix.transpose_apply]
    have hnorm : ∀ a b : ℂ, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := fun a b ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add]; simp [Complex.mul_re]
    simp_rw [hnorm, Finset.sum_add_distrib, Finset.mul_sum]
  have hint1 := integrable_frobNormSq_imag_of_isInH2Right hE
  have hint2 : Integrable (fun ω : ℝ ↦ frobNormSq ((E (-(I * (ω : ℂ))))ᵀ)) volume := by
    convert hint1.comp_neg using 1; ext ω; rw [frobNormSq_transpose]; simp
  have hmem : ∀ i j : m, MemLp (fun ω : ℝ ↦ E (I * (ω : ℂ)) i j) 2 volume := fun i j ↦
    (memLp_two_iff_integrable_sq_norm (hE' i j).aestronglyMeasurable_boundary).mpr
      (hE' i j).integrable_sq_boundary
  have hint_prod : ∀ i j : m,
      Integrable (fun ω : ℝ ↦ E (I * (ω : ℂ)) i j * star (E (-(I * (ω : ℂ))) j i)) volume :=
    fun i j ↦ (hmem i j).integrable_mul <| Complex.conjCLE.toContinuousLinearMap.comp_memLp' <|
      ((hmem j i).comp_measurePreserving (Measure.measurePreserving_neg volume)).ae_eq
        (ae_of_all _ fun ω ↦ by simp)
  have hint_re : ∀ i j : m, Integrable (fun ω : ℝ ↦
      (E (I * (ω : ℂ)) i j * star (E (-(I * (ω : ℂ))) j i)).re) volume := fun i j ↦
    (hint_prod i j).re
  have hint3 : Integrable (fun ω : ℝ ↦ 2 * ∑ i : m, ∑ j : m,
      (E (I * (ω : ℂ)) i j * star (E (-(I * (ω : ℂ))) j i)).re) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_re i j).const_mul 2
  have hcross : ∫ ω : ℝ, 2 * ∑ i : m, ∑ j : m,
      (E (I * (ω : ℂ)) i j * star (E (-(I * (ω : ℂ))) j i)).re = 0 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_re i j]
    refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_re i j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hre : ∫ ω : ℝ, (E (I * (ω : ℂ)) i j * star (E (-(I * (ω : ℂ))) j i)).re =
        (∫ ω : ℝ, E (I * (ω : ℂ)) i j * star (E (-(I * (ω : ℂ))) j i)).re :=
      Complex.reCLM.integral_comp_comm (hint_prod i j)
    rw [hre, integral_conj_mul_neg_eq_zero_of_isInHalfPlaneHardy (hE' i j) (hE' j i)]; rfl
  have hint12 : Integrable (fun ω : ℝ ↦
      frobNormSq (E (I * (ω : ℂ))) + frobNormSq ((E (-(I * (ω : ℂ))))ᵀ)) volume := hint1.add hint2
  rw [l2ImagNormSq_def, integral_congr_ae (ae_of_all _ h_pt), integral_add hint12 hint3,
    integral_add hint1 hint2, hcross, add_zero, ← l2ImagNormSq_def,
    ← l2ImagNormSq_def (fun s ↦ (E (-s))ᵀ), l2ImagNormSq_transpose_neg,
    ← h2RightNormSq_eq_l2ImagNormSq hE, two_mul]

/-- Squared Popov difference identity: `‖Φ - Φ̃‖_{L²(iℝ)}² = 2 ‖G - G̃‖_{H₂(ℂ_+)}²`. -/
theorem l2ImagNormSq_popov_sub_eq_two_mul_h2RightNormSq {n ntilde : Type*} [Fintype n]
    [DecidableEq n] [Fintype ntilde] [DecidableEq ntilde] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {Atilde : Matrix ntilde ntilde ℝ} {Btilde : Matrix ntilde m ℝ}
    {Ctilde : Matrix m ntilde ℝ} {Dtilde : Matrix m m ℝ}
    (hG : IsInH2Right (fun s ↦ transferFun A B C D s -
      transferFun Atilde Btilde Ctilde Dtilde s)) :
    l2ImagNormSq (fun s ↦ popovFun A B C D s - popovFun Atilde Btilde Ctilde Dtilde s) =
      2 * h2RightNormSq (fun s ↦ transferFun A B C D s -
        transferFun Atilde Btilde Ctilde Dtilde s) := by
  convert l2ImagNormSq_add_transpose_neg_of_isInH2Right hG using 2
  ext s i j; simp only [popovFun_def, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply]
  ring

/-- Popov difference identity: `‖Φ - Φ̃‖_{L²(iℝ)} = √2 ‖G - G̃‖_{H₂(ℂ_+)}`. -/
theorem l2ImagNorm_popov_sub_eq_sqrt_two_mul_h2RightNorm {n ntilde : Type*} [Fintype n]
    [DecidableEq n] [Fintype ntilde] [DecidableEq ntilde] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {Atilde : Matrix ntilde ntilde ℝ} {Btilde : Matrix ntilde m ℝ}
    {Ctilde : Matrix m ntilde ℝ} {Dtilde : Matrix m m ℝ}
    (hG : IsInH2Right (fun s ↦ transferFun A B C D s -
      transferFun Atilde Btilde Ctilde Dtilde s)) :
    l2ImagNorm (fun s ↦ popovFun A B C D s - popovFun Atilde Btilde Ctilde Dtilde s) =
      Real.sqrt 2 * h2RightNorm (fun s ↦ transferFun A B C D s -
        transferFun Atilde Btilde Ctilde Dtilde s) := by
  rw [l2ImagNorm_def, h2RightNorm_def, l2ImagNormSq_popov_sub_eq_two_mul_h2RightNormSq hG,
    Real.sqrt_mul (by positivity)]

/-- Left `L∞`–`L²` multiplication bound on the imaginary axis:
`‖A · B‖_{L²(iℝ)} ≤ ‖A‖_{L∞(iℝ)} ‖B‖_{L²(iℝ)}`. -/
theorem l2ImagNorm_mul_left_le [Fintype p] [Fintype q] [DecidableEq q] [Fintype m]
    {A : ℂ → Matrix p q ℂ} {B : ℂ → Matrix q m ℂ}
    (hA : BddAbove (Set.range fun ω : ℝ ↦ l2OpNorm (A (I * (ω : ℂ)))))
    (hB : Integrable (fun ω : ℝ ↦ frobNormSq (B (I * (ω : ℂ)))) volume) :
    l2ImagNorm (fun s ↦ A s * B s) ≤ lInfImagNorm A * l2ImagNorm B := by
  have hAn := lInfImagNorm_nonneg A
  by_cases hAB : Integrable (fun ω : ℝ ↦ frobNormSq (A (I * (ω : ℂ)) * B (I * (ω : ℂ)))) volume
  · have hsq : l2ImagNormSq (fun s ↦ A s * B s) ≤ lInfImagNorm A ^ 2 * l2ImagNormSq B := by
      rw [l2ImagNormSq_def, l2ImagNormSq_def, ← integral_const_mul]
      refine integral_mono hAB (hB.const_mul (lInfImagNorm A ^ 2)) fun ω ↦
        (frobNormSq_mul_le_l2OpNorm_sq_mul_frobNormSq _ _).trans <| mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (l2OpNorm_nonneg _)
            (by rw [lInfImagNorm_def]; exact le_csSup hA ⟨ω, rfl⟩) 2) (frobNormSq_nonneg _)
    rw [l2ImagNorm_def, l2ImagNorm_def]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hAn])
  · rw [l2ImagNorm_def, l2ImagNormSq_def, integral_undef hAB, Real.sqrt_zero]
    exact mul_nonneg hAn (l2ImagNorm_nonneg B)

/-- Right `L²`–`L∞` multiplication bound on the imaginary axis:
`‖A · B‖_{L²(iℝ)} ≤ ‖A‖_{L²(iℝ)} ‖B‖_{L∞(iℝ)}`. -/
theorem l2ImagNorm_mul_right_le [Fintype p] [Fintype q] [Fintype m] [DecidableEq m]
    {A : ℂ → Matrix p q ℂ} {B : ℂ → Matrix q m ℂ}
    (hA : Integrable (fun ω : ℝ ↦ frobNormSq (A (I * (ω : ℂ)))) volume)
    (hB : BddAbove (Set.range fun ω : ℝ ↦ l2OpNorm (B (I * (ω : ℂ))))) :
    l2ImagNorm (fun s ↦ A s * B s) ≤ l2ImagNorm A * lInfImagNorm B := by
  have hBn := lInfImagNorm_nonneg B
  by_cases hAB : Integrable (fun ω : ℝ ↦ frobNormSq (A (I * (ω : ℂ)) * B (I * (ω : ℂ)))) volume
  · have hsq : l2ImagNormSq (fun s ↦ A s * B s) ≤ l2ImagNormSq A * lInfImagNorm B ^ 2 := by
      rw [l2ImagNormSq_def, l2ImagNormSq_def, ← integral_mul_const]
      refine integral_mono hAB (hA.mul_const (lInfImagNorm B ^ 2)) fun ω ↦
        (frobNormSq_mul_le_frobNormSq_mul_l2OpNorm_sq _ _).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (l2OpNorm_nonneg _)
            (by rw [lInfImagNorm_def]; exact le_csSup hB ⟨ω, rfl⟩) 2) (frobNormSq_nonneg _)
    rw [l2ImagNorm_def, l2ImagNorm_def]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (l2ImagNormSq_nonneg A), Real.sqrt_sq hBn])
  · rw [l2ImagNorm_def, l2ImagNormSq_def, integral_undef hAB, Real.sqrt_zero]
    exact mul_nonneg (l2ImagNorm_nonneg A) hBn

/-- Triangle inequality for `l2ImagNorm` on square-integrable matrix-valued functions. -/
theorem l2ImagNorm_add_le [Fintype p] [Fintype m] {F G : ℂ → Matrix p m ℂ}
    (hF : Integrable (fun ω : ℝ ↦ frobNormSq (F (I * (ω : ℂ)))) volume)
    (hG : Integrable (fun ω : ℝ ↦ frobNormSq (G (I * (ω : ℂ)))) volume) :
    l2ImagNorm (fun s ↦ F s + G s) ≤ l2ImagNorm F + l2ImagNorm G := by
  by_cases hFG : Integrable (fun ω : ℝ ↦ frobNormSq (F (I * (ω : ℂ)) + G (I * (ω : ℂ)))) volume
  · have mkMem : ∀ {H : ℂ → Matrix p m ℂ},
        Integrable (fun ω : ℝ ↦ frobNormSq (H (I * (ω : ℂ)))) volume →
        MemLp (fun ω : ℝ ↦ frobNorm (H (I * (ω : ℂ)))) 2 volume := fun hH ↦
      (memLp_two_iff_integrable_sq_norm (by
        simp_rw [frobNorm_def]
        exact Real.continuous_sqrt.comp_aestronglyMeasurable hH.aestronglyMeasurable)).mpr
        (by simpa [Real.norm_of_nonneg (frobNorm_nonneg _), frobNorm_sq] using hH)
    have hf_mem := mkMem hF; have hg_mem := mkMem hG
    have hnorm : ∀ {u : ℝ → ℝ} (hu : MemLp u 2 volume), ‖hu.toLp u‖ ^ 2 = ∫ ω : ℝ, u ω ^ 2 :=
      fun hu ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (hu.coeFn_toLp.mono fun ω hω ↦ by simp [hω, sq])
    have hadd : hf_mem.toLp _ + hg_mem.toLp _ = (hf_mem.add hg_mem).toLp _ := by
      ext1
      filter_upwards [Lp.coeFn_add (hf_mem.toLp _) (hg_mem.toLp _), hf_mem.coeFn_toLp,
        hg_mem.coeFn_toLp, (hf_mem.add hg_mem).coeFn_toLp] with ω h1 h2 h3 h4
      rw [h1, h4, Pi.add_apply, Pi.add_apply, h2, h3]
    have hsum_int : Integrable
        (fun ω : ℝ ↦ (frobNorm (F (I * (ω : ℂ))) + frobNorm (G (I * (ω : ℂ)))) ^ 2) volume := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm (hf_mem.add hg_mem).aestronglyMeasurable).mp
          (hf_mem.add hg_mem)
    have hsq : l2ImagNormSq (fun s ↦ F s + G s) ≤ ‖hf_mem.toLp _ + hg_mem.toLp _‖ ^ 2 := by
      rw [hadd, hnorm (hf_mem.add hg_mem), l2ImagNormSq_def]
      refine integral_mono hFG hsum_int fun ω ↦ ?_
      rw [← frobNorm_sq]; exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_add_le _ _) 2
    have hF_eq : l2ImagNorm F = ‖hf_mem.toLp _‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm hf_mem, l2ImagNorm_def, l2ImagNormSq_def]; simp
    have hG_eq : l2ImagNorm G = ‖hg_mem.toLp _‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm hg_mem, l2ImagNorm_def, l2ImagNormSq_def]; simp
    rw [l2ImagNorm_def, hF_eq, hG_eq]
    exact ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))).trans (norm_add_le _ _)
  · rw [l2ImagNorm_def, l2ImagNormSq_def, integral_undef hFG, Real.sqrt_zero]
    exact add_nonneg (l2ImagNorm_nonneg F) (l2ImagNorm_nonneg G)

/-- Scalar homogeneity of `h2RightNorm`: `‖c • F‖_{H₂(ℂ_+)} = ‖c‖ ‖F‖_{H₂(ℂ_+)}`. -/
theorem h2RightNorm_smul [Fintype p] [Fintype m] (c : ℂ) (F : ℂ → Matrix p m ℂ) :
    h2RightNorm (fun s ↦ c • F s) = ‖c‖ * h2RightNorm F := by
  have hsq : h2RightNormSq (fun s ↦ c • F s) = ‖c‖ ^ 2 * h2RightNormSq F := by
    rw [h2RightNormSq_def, h2RightNormSq_def]
    set S : Set ℝ := {r : ℝ | ∃ σ : ℝ, 0 < σ ∧
      r = ∫ ω : ℝ, frobNormSq (F ((σ : ℂ) + I * (ω : ℂ)))}
    have hset : {r : ℝ | ∃ σ : ℝ, 0 < σ ∧
        r = ∫ ω : ℝ, frobNormSq (c • F ((σ : ℂ) + I * (ω : ℂ)))} = (‖c‖ ^ 2) • S := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, S]
      exact ⟨fun ⟨σ, hσ, hx⟩ ↦ ⟨_, ⟨σ, hσ, rfl⟩, by simpa [frobNormSq_smul, integral_const_mul]
        using hx.symm⟩, fun ⟨_, ⟨σ, hσ, rfl⟩, hx⟩ ↦ ⟨σ, hσ, by
        simpa [frobNormSq_smul, integral_const_mul] using hx.symm⟩⟩
    rw [hset, Real.sSup_smul_of_nonneg (sq_nonneg ‖c‖), smul_eq_mul]
  rw [h2RightNorm_def, h2RightNorm_def, hsq, Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq (norm_nonneg c)]

/-- Three-factor `H∞`–`H₂`–`H∞` estimate on `ℂ_+` (used for the Section 3 Möbius `H₂` bound):
`‖L · F · R‖_{H₂(ℂ_+)} ≤ ‖L‖_{H∞(ℂ_+)} ‖F‖_{H₂(ℂ_+)} ‖R‖_{H∞(ℂ_+)}`. -/
theorem h2RightNorm_mul_three_le [Fintype p] [Fintype q] [DecidableEq q] [Fintype r]
    [Fintype m] [DecidableEq m]
    {L : ℂ → Matrix p q ℂ} {F : ℂ → Matrix q r ℂ} {R : ℂ → Matrix r m ℂ}
    (hL : BddAbove {x : ℝ | ∃ z ∈ Complex.openRightHalfPlane, x = l2OpNorm (L z)})
    (hF : IsInH2Right F)
    (hR : BddAbove {x : ℝ | ∃ z ∈ Complex.openRightHalfPlane, x = l2OpNorm (R z)}) :
    h2RightNorm (fun s ↦ L s * F s * R s) ≤
      hInfRightNorm L * h2RightNorm F * hInfRightNorm R := by
  have hLn := hInfRightNorm_nonneg L; have hRn := hInfRightNorm_nonneg R
  have hsq : h2RightNormSq (fun s ↦ L s * F s * R s) ≤
      (hInfRightNorm L * h2RightNorm F * hInfRightNorm R) ^ 2 := by
    rw [h2RightNormSq_def]
    refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    let z : ℝ → ℂ := fun ω ↦ (σ : ℂ) + I * (ω : ℂ)
    rw [show (hInfRightNorm L * h2RightNorm F * hInfRightNorm R) ^ 2 =
        (hInfRightNorm L ^ 2 * hInfRightNorm R ^ 2) * h2RightNormSq F by
      rw [mul_pow, mul_pow, h2RightNorm_sq]; ring]
    by_cases hInt : Integrable (fun ω : ℝ ↦ frobNormSq (L (z ω) * F (z ω) * R (z ω))) volume
    · obtain ⟨hFv_int, _, hFv_le⟩ := vertical_frobNormSq_props hF hσ
      have hpt : ∀ ω : ℝ, frobNormSq (L (z ω) * F (z ω) * R (z ω)) ≤
          (hInfRightNorm L ^ 2 * hInfRightNorm R ^ 2) * frobNormSq (F (z ω)) := fun ω ↦ by
        have hz : z ω ∈ Complex.openRightHalfPlane := by simp [z, hσ]
        have hLsq : l2OpNorm (L (z ω)) ^ 2 ≤ hInfRightNorm L ^ 2 := pow_le_pow_left₀
          (l2OpNorm_nonneg _) (by rw [hInfRightNorm_def]; exact le_csSup hL ⟨_, hz, rfl⟩) 2
        have hRsq : l2OpNorm (R (z ω)) ^ 2 ≤ hInfRightNorm R ^ 2 := pow_le_pow_left₀
          (l2OpNorm_nonneg _) (by rw [hInfRightNorm_def]; exact le_csSup hR ⟨_, hz, rfl⟩) 2
        have h1 := (frobNormSq_mul_le_frobNormSq_mul_l2OpNorm_sq (L (z ω) * F (z ω))
          (R (z ω))).trans (mul_le_mul_of_nonneg_right
            (frobNormSq_mul_le_l2OpNorm_sq_mul_frobNormSq (L (z ω)) (F (z ω))) (sq_nonneg _))
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hLsq (frobNormSq_nonneg (F (z ω)))) hRsq
          (sq_nonneg _) (mul_nonneg (sq_nonneg _) (frobNormSq_nonneg (F (z ω))))
        linarith
      exact ((integral_mono hInt (hFv_int.const_mul _) hpt).trans_eq (integral_const_mul _ _)).trans
        (mul_le_mul_of_nonneg_left ((h2RightNormSq_eq_l2ImagNormSq hF) ▸ hFv_le) (by positivity))
    · rw [integral_undef hInt]; exact mul_nonneg (by positivity) (h2RightNormSq_nonneg F)
  rw [h2RightNorm_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (mul_nonneg hLn (h2RightNorm_nonneg F)) hRn))

end HardyOrthogonalityAndNorms

/-! ### 5. Theorem 3.1: `H₂` Error Bound via Spectral Factors -/

section MainTheorem

private lemma aestronglyMeasurable_frobNormSq_mul {p q m : Type*} [Fintype p] [Fintype q]
    [Fintype m] {A : ℂ → Matrix p q ℂ} {B : ℂ → Matrix q m ℂ}
    (hA : ∀ i l, AEStronglyMeasurable (fun ω : ℝ ↦ A (I * (ω : ℂ)) i l) volume)
    (hB : ∀ l j, AEStronglyMeasurable (fun ω : ℝ ↦ B (I * (ω : ℂ)) l j) volume) :
    AEStronglyMeasurable
      (fun ω : ℝ ↦ frobNormSq (A (I * (ω : ℂ)) * B (I * (ω : ℂ)))) volume := by
  simp_rw [frobNormSq_def]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  have hentry : AEStronglyMeasurable
      (fun ω : ℝ ↦ (A (I * (ω : ℂ)) * B (I * (ω : ℂ))) i j) volume := by
    simp_rw [Matrix.mul_apply]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦ (hA i l).mul (hB l j)
  exact hentry.norm.pow 2

private lemma integrable_frobNormSq_mul_left {p q m : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [Fintype m] (A : ℂ → Matrix p q ℂ) (B : ℂ → Matrix q m ℂ)
    (hA_meas : ∀ i l, AEStronglyMeasurable (fun ω : ℝ ↦ A (I * (ω : ℂ)) i l) volume)
    (hA_bdd : BddAbove (Set.range fun ω : ℝ ↦ l2OpNorm (A (I * (ω : ℂ)))))
    (hB_meas : ∀ l j, AEStronglyMeasurable (fun ω : ℝ ↦ B (I * (ω : ℂ)) l j) volume)
    (hB_int : Integrable (fun ω : ℝ ↦ frobNormSq (B (I * (ω : ℂ)))) volume) :
    Integrable (fun ω : ℝ ↦ frobNormSq (A (I * (ω : ℂ)) * B (I * (ω : ℂ)))) volume := by
  refine (hB_int.const_mul (lInfImagNorm A ^ 2)).mono'
    (aestronglyMeasurable_frobNormSq_mul hA_meas hB_meas) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
  exact (frobNormSq_mul_le_l2OpNorm_sq_mul_frobNormSq _ _).trans <| mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (l2OpNorm_nonneg _) (by rw [lInfImagNorm_def]; exact le_csSup hA_bdd ⟨ω, rfl⟩)
      2) (frobNormSq_nonneg _)

private lemma integrable_frobNormSq_mul_right {p q m : Type*} [Fintype p] [Fintype q]
    [Fintype m] [DecidableEq m] (A : ℂ → Matrix p q ℂ) (B : ℂ → Matrix q m ℂ)
    (hA_meas : ∀ i l, AEStronglyMeasurable (fun ω : ℝ ↦ A (I * (ω : ℂ)) i l) volume)
    (hA_int : Integrable (fun ω : ℝ ↦ frobNormSq (A (I * (ω : ℂ)))) volume)
    (hB_meas : ∀ l j, AEStronglyMeasurable (fun ω : ℝ ↦ B (I * (ω : ℂ)) l j) volume)
    (hB_bdd : BddAbove (Set.range fun ω : ℝ ↦ l2OpNorm (B (I * (ω : ℂ))))) :
    Integrable (fun ω : ℝ ↦ frobNormSq (A (I * (ω : ℂ)) * B (I * (ω : ℂ)))) volume := by
  refine (hA_int.mul_const (lInfImagNorm B ^ 2)).mono'
    (aestronglyMeasurable_frobNormSq_mul hA_meas hB_meas) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
  exact (frobNormSq_mul_le_frobNormSq_mul_l2OpNorm_sq _ _).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (l2OpNorm_nonneg _) (by rw [lInfImagNorm_def]; exact le_csSup hB_bdd ⟨ω, rfl⟩)
      2) (frobNormSq_nonneg _)

private lemma h2RightNorm_bound_of_factorization {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {G Gtilde : ℂ → Matrix m m ℂ} {H Htilde : ℂ → Matrix k m ℂ}
    (hG : IsInH2Right (fun s ↦ G s - Gtilde s)) (hH : IsInH2Right (fun s ↦ H s - Htilde s))
    (hfac : ∀ ω : ℝ, (G (I * (ω : ℂ)) - Gtilde (I * (ω : ℂ))) +
        (G (-(I * (ω : ℂ))) - Gtilde (-(I * (ω : ℂ))))ᵀ =
      (H (-(I * (ω : ℂ))))ᵀ * (H (I * (ω : ℂ)) - Htilde (I * (ω : ℂ))) +
        (H (-(I * (ω : ℂ))) - Htilde (-(I * (ω : ℂ))))ᵀ * Htilde (I * (ω : ℂ)))
    (hH_meas : ∀ i l, AEStronglyMeasurable (fun ω : ℝ ↦ (H (-(I * (ω : ℂ))))ᵀ i l) volume)
    (hH_bdd : BddAbove (Set.range fun ω : ℝ ↦ l2OpNorm ((H (-(I * (ω : ℂ))))ᵀ)))
    (hHtilde_meas : ∀ l j, AEStronglyMeasurable (fun ω : ℝ ↦ Htilde (I * (ω : ℂ)) l j) volume)
    (hHtilde_bdd : BddAbove (Set.range fun ω : ℝ ↦ l2OpNorm (Htilde (I * (ω : ℂ))))) :
    h2RightNorm (fun s ↦ G s - Gtilde s) ≤ (1 / Real.sqrt 2) *
      (lInfImagNorm (fun s ↦ (H (-s))ᵀ) + lInfImagNorm Htilde) *
      h2RightNorm (fun s ↦ H s - Htilde s) := by
  have hH_int := integrable_frobNormSq_imag_of_isInH2Right hH
  have hH_entry : ∀ l j, AEStronglyMeasurable
      (fun ω : ℝ ↦ (H (I * (ω : ℂ)) - Htilde (I * (ω : ℂ))) l j) volume :=
    fun l j ↦ (isInH2Right_iff.mp hH l j).aestronglyMeasurable_boundary
  have hHneg_int : Integrable (fun ω : ℝ ↦
      frobNormSq ((H (-(I * (ω : ℂ))) - Htilde (-(I * (ω : ℂ))))ᵀ)) volume := by
    convert hH_int.comp_neg using 1; ext ω; rw [frobNormSq_transpose]; simp
  have hT₁_int := integrable_frobNormSq_mul_left (fun s ↦ (H (-s))ᵀ) (fun s ↦ H s - Htilde s)
    hH_meas hH_bdd hH_entry hH_int
  have hT₂_int := integrable_frobNormSq_mul_right (fun s ↦ (H (-s) - Htilde (-s))ᵀ) Htilde
    (fun i l ↦ ((hH_entry l i).comp_measurePreserving (Measure.measurePreserving_neg volume)).congr
      (ae_of_all _ fun ω ↦ by simp [Matrix.transpose_apply])) hHneg_int hHtilde_meas hHtilde_bdd
  have hT₁_le : l2ImagNorm (fun s ↦ (H (-s))ᵀ * (H s - Htilde s)) ≤
      lInfImagNorm (fun s ↦ (H (-s))ᵀ) * h2RightNorm (fun s ↦ H s - Htilde s) := by
    rw [h2RightNorm_eq_l2ImagNorm hH]
    exact l2ImagNorm_mul_left_le (A := fun s ↦ (H (-s))ᵀ) (B := fun s ↦ H s - Htilde s)
      hH_bdd hH_int
  have hT₂_le : l2ImagNorm (fun s ↦ (H (-s) - Htilde (-s))ᵀ * Htilde s) ≤
      h2RightNorm (fun s ↦ H s - Htilde s) * lInfImagNorm Htilde :=
    (l2ImagNorm_mul_right_le (A := fun s ↦ (H (-s) - Htilde (-s))ᵀ) (B := Htilde)
      hHneg_int hHtilde_bdd).trans_eq <| by
        rw [l2ImagNorm_transpose_neg (fun s ↦ H s - Htilde s), h2RightNorm_eq_l2ImagNorm hH]
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hmul : Real.sqrt 2 * h2RightNorm (fun s ↦ G s - Gtilde s) ≤
      (lInfImagNorm (fun s ↦ (H (-s))ᵀ) + lInfImagNorm Htilde) *
        h2RightNorm (fun s ↦ H s - Htilde s) := by
    rw [show Real.sqrt 2 * h2RightNorm (fun s ↦ G s - Gtilde s) =
        l2ImagNorm (fun s ↦ (H (-s))ᵀ * (H s - Htilde s) + (H (-s) - Htilde (-s))ᵀ * Htilde s) by
      rw [h2RightNorm_def, ← Real.sqrt_mul (by positivity),
        ← l2ImagNormSq_add_transpose_neg_of_isInH2Right hG, l2ImagNorm_def, l2ImagNormSq_def,
        l2ImagNormSq_def]
      congr 1; exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hfac ω])]
    refine (l2ImagNorm_add_le (F := fun s ↦ (H (-s))ᵀ * (H s - Htilde s))
      (G := fun s ↦ (H (-s) - Htilde (-s))ᵀ * Htilde s) hT₁_int hT₂_int).trans ?_
    nlinarith [hT₁_le, hT₂_le]
  calc h2RightNorm (fun s ↦ G s - Gtilde s)
      ≤ ((lInfImagNorm (fun s ↦ (H (-s))ᵀ) + lInfImagNorm Htilde) *
          h2RightNorm (fun s ↦ H s - Htilde s)) / Real.sqrt 2 :=
        (le_div_iff₀' hsq2).mpr hmul
    _ = (1 / Real.sqrt 2) *
          (lInfImagNorm (fun s ↦ (H (-s))ᵀ) + lInfImagNorm Htilde) *
          h2RightNorm (fun s ↦ H s - Htilde s) := by ring

/-- **Theorem 3.1 (`thm:H2errorSpectralFactor`)**: for two Hurwitz-stable systems with spectral
factors `(A, B, L, M)` and `(Atilde, Btilde, Ltilde, Mtilde)` such that `G - G̃ ∈ H₂(ℂ_+)` and
`H - H̃ ∈ H₂(ℂ_+)`, the `H₂` error between the original transfer functions satisfies
`‖G - G̃‖_{H₂(ℂ_+)} ≤ (1 / √2) (‖H(-·)ᵀ‖_{L∞(iℝ)} + ‖H̃‖_{L∞(iℝ)}) ‖H - H̃‖_{H₂(ℂ_+)}`. -/
theorem thm_H2errorSpectralFactor {n ntilde m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype ntilde] [DecidableEq ntilde]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    {Atilde : Matrix ntilde ntilde ℝ} {Btilde : Matrix ntilde m ℝ}
    {Ctilde : Matrix m ntilde ℝ} {Dtilde : Matrix m m ℝ}
    {Xtilde : Matrix ntilde ntilde ℝ} {Ltilde : Matrix k ntilde ℝ} {Mtilde : Matrix k m ℝ}
    (hA : A.IsHurwitzStable) (hAtilde : Atilde.IsHurwitzStable)
    (hSF : IsSpectralFactor A B C D X L M)
    (hSFtilde : IsSpectralFactor Atilde Btilde Ctilde Dtilde Xtilde Ltilde Mtilde)
    (hG : IsInH2Right (fun s ↦ transferFun A B C D s -
      transferFun Atilde Btilde Ctilde Dtilde s))
    (hH : IsInH2Right (fun s ↦ transferFun A B L M s -
      transferFun Atilde Btilde Ltilde Mtilde s)) :
    h2RightNorm (fun s ↦ transferFun A B C D s - transferFun Atilde Btilde Ctilde Dtilde s) ≤
      (1 / Real.sqrt 2) *
        (lInfImagNorm (fun s ↦ (transferFun A B L M (-s))ᵀ) +
          lInfImagNorm (transferFun Atilde Btilde Ltilde Mtilde)) *
        h2RightNorm (fun s ↦ transferFun A B L M s -
          transferFun Atilde Btilde Ltilde Mtilde s) := by
  have hHcont := continuous_transpose_neg_transferFun_imag hA B L M
  have hHtilde_cont := continuous_transferFun_imag hAtilde Btilde Ltilde Mtilde
  refine h2RightNorm_bound_of_factorization hG hH (fun ω ↦ ?_)
    (fun i l ↦ ((continuous_apply l).comp ((continuous_apply i).comp hHcont)).aestronglyMeasurable)
    (bddAbove_l2OpNorm_transpose_neg_transferFun_imag hA B L M)
    (fun l j ↦ ((continuous_apply j).comp
      ((continuous_apply l).comp hHtilde_cont)).aestronglyMeasurable)
    (bddAbove_l2OpNorm_transferFun_imag hAtilde Btilde Ltilde Mtilde)
  let z : ℂ := I * (ω : ℂ)
  have h1 := spectralFactor_mul_eq_popovFun hSF
    (isUnit_resolvent_of_isHurwitzStable hA (s := z) (by simp [z]))
    (isUnit_resolvent_of_isHurwitzStable hA (s := -z) (by simp [z]))
  have h2 := spectralFactor_mul_eq_popovFun hSFtilde
    (isUnit_resolvent_of_isHurwitzStable hAtilde (s := z) (by simp [z]))
    (isUnit_resolvent_of_isHurwitzStable hAtilde (s := -z) (by simp [z]))
  have hpop : (transferFun A B C D z - transferFun Atilde Btilde Ctilde Dtilde z) +
      (transferFun A B C D (-z) - transferFun Atilde Btilde Ctilde Dtilde (-z))ᵀ =
      popovFun A B C D z - popovFun Atilde Btilde Ctilde Dtilde z := by
    ext i j; simp only [popovFun_def, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply]
    ring
  change (transferFun A B C D z - transferFun Atilde Btilde Ctilde Dtilde z) +
      (transferFun A B C D (-z) - transferFun Atilde Btilde Ctilde Dtilde (-z))ᵀ = _
  rw [hpop, ← h1, ← h2, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel

end MainTheorem

end Papers.arxiv_2103_13194
