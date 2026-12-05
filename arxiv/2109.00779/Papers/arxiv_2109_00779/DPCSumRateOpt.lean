module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Liu, Tianyao Huang, Yimin Liu,
   "Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance
   Constraint", arXiv:2109.00779 (v1), https://arxiv.org/abs/2109.00779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAlgebra
public import PaperLib.Optimization.Conic.Duality
public import Papers.arxiv_2109_00779.DPCSINRBalancing
public import Papers.arxiv_2109_00779.DPCSINRDuality
public import Papers.arxiv_2109_00779.DPCSumRate
public import Papers.arxiv_2109_00779.SignalModel
public import Papers.arxiv_2109_00779.SimplexProjections
public import TauCeti.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Topology.Instances.Matrix

/-!
# Dirty Paper Coding Sum-Rate Maximization, Theorem 1, and Sato Upper Bound

Formalizes Sections V-B–V-C (Theorem 1, Eqs. (51)–(54)), Section VI-C, and Appendix F
(Eqs. (73)–(77)) of Xiang Liu, Tianyao Huang, and Yimin Liu, *Transmit Design for Joint MIMO Radar
and Multiuser Communications with Transmit Covariance Constraint* (`arXiv:2109.00779v1`), under
standard Lean axioms.

## Main declarations

* **Equivalent convex minimization (Eq. (51))**: `satoReducedFeasible`, `satoReducedObj`,
  `satoReducedOpt`, `satoReducedObj_nonneg`, `exists_isMinOn_satoReduced`.
* **Theorem 1 and Appendix F**: `theorem1KKT`, `theorem1Eta`,
  `theorem1DStar`, `theorem1YStar`, `exists_theorem1KKT_of_isMinOn`,
  `theorem1Eta_pos`, `theorem1_appendixF_kkt_and_saddle`, `macRateObj_minimax_eq_satoReducedOpt`.
* **Global DPC sum-rate optimality, Sato upper bound, and DoF bound**:
  `sumRate_le_satoReducedObj`, `exists_isGreatest_dpcSumRate`,
  `dpcSumRatePrimalOpt_eq_satoReducedOpt`, `satoFullFeasible`, `satoFullEqFeasible`,
  `satoFullObj`, `satoFullOpt`, `satoFullEqOpt`, `satoFullOpt_eq_satoReducedOpt`,
  `card_diag_ne_zero_le_rank_of_isLowerTriangular`, `theorem1_witness_fin_two`.

## Source correspondence

Corresponds to `arXiv:2109.00779v1`, Sections V-B–V-C (Theorem 1, Eqs. (51)–(54)), Section VI-C,
and Appendix F (Eqs. (73)–(77)).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2109_00779
section Helpers

private abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
private abbrev rank1 {r : ℕ} (u : Fin r → ℂ) : Mat r := Matrix.vecMulVec u (star u)
private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
private lemma re_star_dotProduct_self {r : ℕ} (x : Fin r → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : Fin r, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self]
private lemma re_star_dotProduct_self_pos {r : ℕ} {x : Fin r → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ x).re := by
  rw [re_star_dotProduct_self]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
private lemma dotProduct_norm_sq_le {r : ℕ} (u v : Fin r → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  rw [re_star_dotProduct_self, re_star_dotProduct_self]
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun i ↦ star u i * v i) 2
  simp_rw [norm_mul, Pi.star_apply, norm_star] at hpow
  exact hpow.trans (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖))
private lemma mulVec_vecMulVec_self {r : ℕ} (u f : Fin r → ℂ) :
    rank1 u *ᵥ f = (star u ⬝ᵥ f) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Pi.star_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma re_dotProduct_vecMulVec_self {r : ℕ} (u x : Fin r → ℂ) :
    (star x ⬝ᵥ (rank1 u *ᵥ x)).re = ‖star u ⬝ᵥ x‖ ^ 2 := by
  rw [mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, mul_comm,
    show star x ⬝ᵥ u = star (star u ⬝ᵥ x) by simp [dotProduct, mul_comm], re_star_mul_self]
private lemma re_dotProduct_sum_smul_vecMulVec {r K : ℕ} (c : Fin K → ℝ)
    (u : Fin K → Fin r → ℂ) (x : Fin r → ℂ) :
    (star x ⬝ᵥ ((∑ k : Fin K, c k • rank1 (u k)) *ᵥ x)).re =
      ∑ k : Fin K, c k * ‖star (u k) ⬝ᵥ x‖ ^ 2 := by
  simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Matrix.smul_mulVec,
    dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, re_dotProduct_vecMulVec_self]
private lemma isHermitian_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) : (rank1 v).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec]
private lemma posSemidef_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) : (rank1 v).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_vecMulVec_self v) fun x ↦ by
    rw [Complex.nonneg_iff, re_dotProduct_vecMulVec_self]
    exact ⟨sq_nonneg _, ((isHermitian_vecMulVec_self v).im_star_dotProduct_mulVec_self x).symm⟩
private lemma trace_vecMulVec_mul {r : ℕ} (u v : Fin r → ℂ) (Z : Mat r) :
    (Matrix.vecMulVec u (star v) * Z).trace = star v ⬝ᵥ (Z *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma trace_mul_vecMulVec {r : ℕ} (Z : Mat r) (u v : Fin r → ℂ) :
    (Z * Matrix.vecMulVec u (star v)).trace = star v ⬝ᵥ (Z *ᵥ u) := by
  rw [Matrix.trace_mul_comm, trace_vecMulVec_mul]
private lemma star_dotProduct_mulVec_eq_ofReal_re {r : ℕ} {M : Mat r}
    (hM : M.IsHermitian) (u : Fin r → ℂ) : star u ⬝ᵥ (M *ᵥ u) = ((star u ⬝ᵥ (M *ᵥ u)).re : ℂ) :=
  Complex.ext rfl (by simpa using hM.im_star_dotProduct_mulVec_self u)
private lemma ofReal_smul_mat {r : ℕ} (c : ℝ) (A : Mat r) : (c : ℂ) • A = c • A := by
  ext i j; simp [Complex.real_smul]
private lemma inv_inv_real_smul_inv {r : ℕ} {A : Mat r} (hA : A.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (((c : ℂ)⁻¹) • A⁻¹)⁻¹ = (c : ℂ) • A := by
  let _ : Invertible A := hA.isUnit.invertible; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc), one_smul, Matrix.inv_mul_of_invertible]
private lemma sum_fin_sub_succ {α : Type*} [AddCommGroup α] (f : ℕ → α) (K : ℕ) :
    ∑ k : Fin K, (f (k : ℕ) - f ((k : ℕ) + 1)) = f 0 - f K := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ f m - f (m + 1)), Finset.sum_range_sub' f K]
private lemma posSemidef_mul_trace_re_nonneg {r : ℕ} {A B : Mat r}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let S := CFC.sqrt A
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [show (A * B).trace = (S * B * Sᴴ).trace by
    rw [hS, ← CFC.sqrt_mul_sqrt_self A hA.nonneg, Matrix.mul_assoc, Matrix.trace_mul_comm S,
      Matrix.mul_assoc]]; simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun _ _ ↦
    (RCLike.nonneg_iff.mp (hB.mul_mul_conjTranspose_same S).diag_nonneg).1
private lemma isClosed_posSemidef_complex (r : ℕ) : IsClosed {Y : Mat r | Y.PosSemidef} := by
  rw [show {Y : Mat r | Y.PosSemidef} = {Y | Yᴴ = Y} ∩ ⋂ v : Fin r → ℂ,
      {Y | 0 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re ∧ 0 = (star v ⬝ᵥ (Y *ᵥ v)).im} by
    ext Y; simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Complex.nonneg_iff]]
  refine IsClosed.inter (isClosed_eq continuous_star continuous_id) (isClosed_iInter fun v ↦ ?_)
  have hc : Continuous fun Y : Mat r ↦ star v ⬝ᵥ (Y *ᵥ v) := continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp
      (continuous_id.matrix_mulVec continuous_const))
  exact (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp hc))
private lemma det_one_add_vecMulVec {r : ℕ} (w u : Fin r → ℂ) :
    (1 + Matrix.vecMulVec w (star u)).det = 1 + star u ⬝ᵥ w := by
  rw [show Matrix.vecMulVec w (star u) =
      Matrix.replicateCol Unit w * Matrix.replicateRow Unit (star u) by
    ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply],
    Matrix.det_one_add_mul_comm, Matrix.det_unique]; simp [Matrix.mul_apply, dotProduct]
private lemma det_add_vecMulVec_re_div {r : ℕ} {B : Mat r} (hB : B.PosDef) (f : Fin r → ℂ) :
    (B + rank1 f).det.re / B.det.re = 1 + (star f ⬝ᵥ (B⁻¹ *ᵥ f)).re := by
  let _ : Invertible B := hB.isUnit.invertible
  have hfac : B + rank1 f = B * (1 + Matrix.vecMulVec (B⁻¹ *ᵥ f) (star f)) := by
    rw [Matrix.mul_add, Matrix.mul_one]; congr 1; ext i j
    have hi : (B *ᵥ (B⁻¹ *ᵥ f)) i = f i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct] at hi ⊢
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hi]
  rw [hfac, Matrix.det_mul, det_one_add_vecMulVec,
    TauCeti.MongeAmpere.det_eq_ofReal_re_of_posDef hB, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.one_re,
    mul_div_cancel_left₀ _ (TauCeti.MongeAmpere.det_re_pos_of_posDef hB).ne']
private lemma det_smul_posDef_re {r : ℕ} {A : Mat r} (hA : A.PosDef) (c : ℝ) :
    ((c : ℂ) • A).det.re = c ^ r * A.det.re := by
  conv_lhs => rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow,
    TauCeti.MongeAmpere.det_eq_ofReal_re_of_posDef hA, ← Complex.ofReal_mul, Complex.ofReal_re]
private lemma det_inv_posDef_re {r : ℕ} {A : Mat r} (hA : A.PosDef) :
    (A⁻¹).det.re = (A.det.re)⁻¹ := by
  have h1 : A.det * A⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.det_one]
  rw [TauCeti.MongeAmpere.det_eq_ofReal_re_of_posDef hA,
    TauCeti.MongeAmpere.det_eq_ofReal_re_of_posDef hA.inv, ← Complex.ofReal_mul] at h1
  exact eq_inv_of_mul_eq_one_right (Complex.ofReal_injective h1)
end Helpers

/-! ### 1. Equivalent Convex Minimization Problem (`\eqref{eq-optz}`) -/
section EquivalentMinimization
/-- Feasibility predicate `Z ≻ 0` and `u_kᴴ Z u_k ≤ 1` for all `k` in `\eqref{eq-optz}`. -/
def satoReducedFeasible {r K : ℕ} (u : Fin K → Fin r → ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  Z.PosDef ∧ ∀ k : Fin K, (star (u k) ⬝ᵥ (Z *ᵥ u k)).re ≤ 1
/-- Definitional expansion of `satoReducedFeasible`. -/
theorem satoReducedFeasible_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) :
    satoReducedFeasible u Z ↔ Z.PosDef ∧ ∀ k : Fin K, (star (u k) ⬝ᵥ (Z *ᵥ u k)).re ≤ 1 := by
  rw [satoReducedFeasible]
/-- Objective function `log |I_r + Z| - log |Z|` of `\eqref{eq-optz}`. -/
def satoReducedObj {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  Real.log (1 + Z).det.re - Real.log Z.det.re
/-- Definitional expansion of `satoReducedObj`. -/
theorem satoReducedObj_def {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    satoReducedObj Z = Real.log (1 + Z).det.re - Real.log Z.det.re := by rw [satoReducedObj]
/-- Optimal value of `\eqref{eq-optz}`. -/
def satoReducedOpt {r K : ℕ} (u : Fin K → Fin r → ℂ) : ℝ :=
  sInf {v : ℝ | ∃ Z, satoReducedFeasible u Z ∧ satoReducedObj Z = v}
/-- Definitional expansion of `satoReducedOpt`. -/
theorem satoReducedOpt_def {r K : ℕ} (u : Fin K → Fin r → ℂ) :
    satoReducedOpt u = sInf {v : ℝ | ∃ Z, satoReducedFeasible u Z ∧ satoReducedObj Z = v} := by
  rw [satoReducedOpt]
/-- Nonnegativity of `satoReducedObj Z` for every positive-definite `Z`. -/
theorem satoReducedObj_nonneg {r : ℕ} {Z : Matrix (Fin r) (Fin r) ℂ} (hZ : Z.PosDef) :
    0 ≤ satoReducedObj Z := by
  rw [satoReducedObj_def, sub_nonneg]
  exact Real.log_le_log (TauCeti.MongeAmpere.det_re_pos_of_posDef hZ)
    (TauCeti.MongeAmpere.det_le_of_sub_posSemidef hZ (Matrix.PosDef.one.add hZ)
      (by simpa using Matrix.PosDef.one.posSemidef))
private lemma posSemidef_minEigenvalue_smul_one_le {r : ℕ} [Nonempty (Fin r)]
    {A : Mat r} (hA : A.IsHermitian) : (A - hA.minEigenvalue • (1 : Mat r)).PosSemidef := by
  have hherm : (A - hA.minEigenvalue • (1 : Mat r)).IsHermitian :=
    hA.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [Complex.nonneg_iff]; refine ⟨?_, (hherm.im_star_dotProduct_mulVec_self x).symm⟩
  have hle := hA.minEigenvalue_mul_norm_sq_le_re_inner (WithLp.toLp 2 x)
  rw [EuclideanSpace.norm_sq_eq, ← re_star_dotProduct_self, show RCLike.re (inner ℂ
      (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin r)) (A.toEuclideanLin (WithLp.toLp 2 x))) =
      (star x ⬝ᵥ (A *ᵥ x)).re by
    rw [PiLp.inner_apply, RCLike.re_to_complex, Complex.re_sum]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.inner_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show (A.toEuclideanLin (WithLp.toLp 2 x)).ofLp i =
      (A *ᵥ x) i from rfl, mul_comm]] at hle
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]; linarith
/-- Attainment of the global minimum of `\eqref{eq-optz}` at a positive-definite `ZStar` whenever
`0 < r` and the user vectors `u k` span `ℂ^r`. -/
theorem exists_isMinOn_satoReduced {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ)
    (hspan : ∀ x : Fin r → ℂ, (∀ k, star (u k) ⬝ᵥ x = 0) → x = 0) :
    ∃ ZStar, satoReducedFeasible u ZStar ∧
      IsLeast {v : ℝ | ∃ Z, satoReducedFeasible u Z ∧ satoReducedObj Z = v}
        (satoReducedObj ZStar) := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let A_u : Mat r := ∑ k : Fin K, rank1 (u k)
  have hA_herm : A_u.IsHermitian := Finset.sum_induction _ Matrix.IsHermitian
    (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero fun k _ ↦ isHermitian_vecMulVec_self (u k)
  have hA_pd : A_u.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hA_herm fun x hx ↦ by
    rw [Complex.pos_iff]; refine ⟨?_, (hA_herm.im_star_dotProduct_mulVec_self x).symm⟩
    rw [show (star x ⬝ᵥ (A_u *ᵥ x)).re = ∑ k : Fin K, ‖star (u k) ⬝ᵥ x‖ ^ 2 by
      simp only [A_u, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum,
        re_dotProduct_vecMulVec_self]]
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin K, star (u k) ⬝ᵥ x ≠ 0 := by
      by_contra hno; push Not at hno; exact hx (hspan x hno)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos (norm_pos_iff.mpr hk₀)⟩
  let μ_min : ℝ := hA_herm.minEigenvalue; have hμ_pos : 0 < μ_min := hA_pd.minEigenvalue_pos
  let B : ℝ := (K : ℝ) / μ_min; have hB_nn : 0 ≤ B := by positivity
  have htrace_bound : ∀ Z : Mat r, Z.PosSemidef →
      (∀ k, (star (u k) ⬝ᵥ (Z *ᵥ u k)).re ≤ 1) → Z.trace.re ≤ B := fun Z hZ huZ ↦ by
    have htr := posSemidef_mul_trace_re_nonneg (posSemidef_minEigenvalue_smul_one_le hA_herm) hZ
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at htr
    have hsum_le : (A_u * Z).trace.re ≤ K := by
      rw [show (A_u * Z).trace.re = ∑ k : Fin K, (star (u k) ⬝ᵥ (Z *ᵥ u k)).re by
        simp only [A_u, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, trace_vecMulVec_mul]]
      exact (Finset.sum_le_sum fun k _ ↦ huZ k).trans (by simp)
    exact (le_div_iff₀' hμ_pos).mpr (by linarith)
  have hu_nn (k : Fin K) : 0 ≤ (star (u k) ⬝ᵥ u k).re := by
    rw [re_star_dotProduct_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let M_u : ℝ := ∑ k : Fin K, (star (u k) ⬝ᵥ u k).re
  have hMu_nn : 0 ≤ M_u := Finset.sum_nonneg fun k _ ↦ hu_nn k
  let c₀ : ℝ := (M_u + 1)⁻¹; have hc₀_pos : 0 < c₀ := by positivity
  let Z₀ : Mat r := c₀ • (1 : Mat r); have hZ₀_pd : Z₀.PosDef := Matrix.PosDef.one.smul hc₀_pos
  have hZ₀_feas : satoReducedFeasible u Z₀ := ⟨hZ₀_pd, fun k ↦ by
    rw [show (star (u k) ⬝ᵥ (Z₀ *ᵥ u k)).re = c₀ * (star (u k) ⬝ᵥ u k).re by
      simp [Z₀, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]]
    have hle_M : (star (u k) ⬝ᵥ u k).re ≤ M_u :=
      Finset.single_le_sum (fun j _ ↦ hu_nn j) (Finset.mem_univ k)
    calc c₀ * (star (u k) ⬝ᵥ u k).re ≤ c₀ * M_u := mul_le_mul_of_nonneg_left hle_M hc₀_pos.le
      _ ≤ 1 := by dsimp [c₀]; rw [inv_mul_le_iff₀ (by linarith)]; linarith⟩
  let v₀ : ℝ := satoReducedObj Z₀
  let S : Set (Mat r) :=
    {Z | Z.PosSemidef ∧ (∀ k, (star (u k) ⬝ᵥ (Z *ᵥ u k)).re ≤ 1) ∧ Real.exp (-v₀) ≤ Z.det.re}
  have hdet_lb : ∀ Z : Mat r, Z.PosDef → satoReducedObj Z ≤ v₀ → Real.exp (-v₀) ≤ Z.det.re :=
    fun Z hZ hle ↦ by
      have hlog1 : 0 ≤ Real.log (1 + Z).det.re := by
        rw [← Real.log_one]; exact Real.log_le_log zero_lt_one (by
          simpa using TauCeti.MongeAmpere.det_le_of_sub_posSemidef Matrix.PosDef.one
            (Matrix.PosDef.one.add hZ) (by simpa using hZ.posSemidef))
      rw [satoReducedObj_def] at hle
      exact (Real.exp_le_exp.mpr (by linarith)).trans_eq
        (Real.exp_log (TauCeti.MongeAmpere.det_re_pos_of_posDef hZ))
  have hZ₀_S : Z₀ ∈ S := ⟨hZ₀_pd.posSemidef, hZ₀_feas.2, hdet_lb Z₀ hZ₀_pd le_rfl⟩
  have hS_pd : ∀ Z ∈ S, Z.PosDef := fun Z hZ ↦ by
    have hdet_pos : 0 < Z.det.re := lt_of_lt_of_le (Real.exp_pos _) hZ.2.2
    rw [hZ.1.isHermitian.posDef_iff_eigenvalues_pos]; intro i; by_contra hle0
    have hdet0 : Z.det = 0 := by
      rw [hZ.1.isHermitian.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [le_antisymm (not_lt.mp hle0) (hZ.1.eigenvalues_nonneg i)])
    rw [hdet0, Complex.zero_re] at hdet_pos; exact lt_irrefl 0 hdet_pos
  have hS_closed : IsClosed S := by
    rw [show S = {Z : Mat r | Z.PosSemidef} ∩
        (⋂ k : Fin K, {Z | (star (u k) ⬝ᵥ (Z *ᵥ u k)).re ≤ 1}) ∩
        {Z | Real.exp (-v₀) ≤ Z.det.re} by ext Z; simp [S, and_assoc]]
    exact ((isClosed_posSemidef_complex r).inter (isClosed_iInter fun k ↦ isClosed_le
      (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const))))
      continuous_const)).inter (isClosed_le continuous_const (Complex.continuous_re.comp
        continuous_id.matrix_det))
  have hS_compact : IsCompact S := ((isCompact_closedBall (0 : ℂ) B).matrix :
      IsCompact ((Metric.closedBall (0 : ℂ) B).matrix : Set (Mat r))).of_isClosed_subset
    hS_closed fun Z hZ i j ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdiag (a : Fin r) : (Z a a).re ≤ B :=
        (by simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
            exact Finset.single_le_sum (fun b _ ↦ (RCLike.nonneg_iff.mp (hZ.1.diag_nonneg (i :=
              b))).1) (Finset.mem_univ a) : (Z a a).re ≤ Z.trace.re).trans
          (htrace_bound Z hZ.1 hZ.2.1)
      let S_sqrt := CFC.sqrt Z
      have hdot (a b : Fin r) : star (S_sqrt.col a) ⬝ᵥ S_sqrt.col b = Z a b := by
        have h1 : (S_sqrtᴴ * S_sqrt) a b = Z a b := by
          rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Z)).isHermitian.eq,
            CFC.sqrt_mul_sqrt_self Z hZ.1.nonneg]
        simpa [dotProduct, Matrix.mul_apply, Matrix.col_apply] using h1
      have hcs := dotProduct_norm_sq_le (S_sqrt.col i) (S_sqrt.col j)
      rw [hdot i j, hdot i i, hdot j j] at hcs
      have hsq : ‖Z i j‖ ^ 2 ≤ B ^ 2 := by
        rw [sq B]; exact hcs.trans
          (mul_le_mul (hdiag i) (hdiag j) (RCLike.nonneg_iff.mp hZ.1.diag_nonneg).1 hB_nn)
      nlinarith [norm_nonneg (Z i j)]
  have hcont_obj : ContinuousOn satoReducedObj S := ContinuousOn.sub
    (Real.continuousOn_log.comp (Complex.continuous_re.comp
      (continuous_const.add continuous_id).matrix_det).continuousOn fun Z hZ ↦
      (TauCeti.MongeAmpere.det_re_pos_of_posDef (Matrix.PosDef.one.add (hS_pd Z hZ))).ne')
    (Real.continuousOn_log.comp
      (Complex.continuous_re.comp continuous_id.matrix_det).continuousOn fun Z hZ ↦
      (TauCeti.MongeAmpere.det_re_pos_of_posDef (hS_pd Z hZ)).ne')
  obtain ⟨ZStar, hZStar_S, hmin⟩ := hS_compact.exists_isMinOn ⟨Z₀, hZ₀_S⟩ hcont_obj
  refine ⟨ZStar, ⟨hS_pd ZStar hZStar_S, hZStar_S.2.1⟩,
    ⟨⟨ZStar, ⟨hS_pd ZStar hZStar_S, hZStar_S.2.1⟩, rfl⟩, fun _ ⟨Z, hZ_feas, hEq⟩ ↦ hEq ▸ ?_⟩⟩
  rcases le_total (satoReducedObj Z) v₀ with hle | hgt
  · exact hmin ⟨hZ_feas.1.posSemidef, hZ_feas.2, hdet_lb Z hZ_feas.1 hle⟩
  · exact (hmin hZ₀_S).trans hgt
end EquivalentMinimization

/-! ### 2. Theorem 1 (`\label{theorem-1}`) and Appendix F (`\label{A-1}`) -/
section Theorem1AndAppendixF
/-- KKT optimality system `\eqref{eq-Zphi}` of Theorem 1 for `\eqref{eq-optz}`. -/
def theorem1KKT {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) (φ : Fin K → ℝ) : Prop :=
  satoReducedFeasible u Z ∧ (∀ k, 0 ≤ φ k) ∧ Z⁻¹ - (1 + Z)⁻¹ = ∑ k : Fin K, φ k • rank1 (u k) ∧
    ∀ k : Fin K, φ k * (star (u k) ⬝ᵥ (Z *ᵥ u k)).re = φ k
/-- Definitional expansion of `theorem1KKT`. -/
theorem theorem1KKT_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) (φ : Fin K → ℝ) :
    theorem1KKT u Z φ ↔ satoReducedFeasible u Z ∧ (∀ k, 0 ≤ φ k) ∧
      Z⁻¹ - (1 + Z)⁻¹ = ∑ k : Fin K, φ k • Matrix.vecMulVec (u k) (star (u k)) ∧
      ∀ k : Fin K, φ k * (star (u k) ⬝ᵥ (Z *ᵥ u k)).re = φ k := by rw [theorem1KKT]
private lemma satoReducedFeasible_first_order {r K : ℕ} {u : Fin K → Fin r → ℂ}
    {ZStar H : Mat r} (hZ : satoReducedFeasible u ZStar) (hH : H.IsHermitian)
    (hmin : IsLeast {v : ℝ | ∃ Z, satoReducedFeasible u Z ∧ satoReducedObj Z = v}
      (satoReducedObj ZStar))
    (hH_act : ∀ k : Fin K, (star (u k) ⬝ᵥ (ZStar *ᵥ u k)).re = 1 →
      (star (u k) ⬝ᵥ (H *ᵥ u k)).re ≤ 0) :
    (((ZStar⁻¹ - (1 + ZStar)⁻¹) * H).trace).re ≤ 0 := by
  let Z_t : ℝ → Mat r := fun t ↦ ZStar + t • H
  have hZ0 : Z_t 0 = ZStar := by simp [Z_t]
  let γ_sa : ℝ → selfAdjoint (Mat r) := fun t ↦
    ⟨Z_t t, hZ.1.isHermitian.add (hH.smul (by simp [IsSelfAdjoint]))⟩
  have hnhds_pd : ∀ᶠ t in nhds (0 : ℝ), (Z_t t).PosDef := by
    have hcont : Continuous γ_sa := Continuous.subtype_mk
      (continuous_const.add (continuous_id.smul continuous_const)) _
    have hmem : γ_sa 0 ∈ {A : selfAdjoint (Mat r) | A.1.PosDef} := by
      change (Z_t 0).PosDef; rw [hZ0]; exact hZ.1
    exact hcont.continuousAt.preimage_mem_nhds
      (Matrix.isOpen_setOfPred_posDef_selfAdjoint.mem_nhds hmem)
  have hnhds_inact : ∀ k : Fin K, ∀ᶠ t in nhds (0 : ℝ),
      0 ≤ t → (star (u k) ⬝ᵥ (Z_t t *ᵥ u k)).re ≤ 1 := fun k ↦ by
    have hq_lin (t : ℝ) : (star (u k) ⬝ᵥ (Z_t t *ᵥ u k)).re =
        (star (u k) ⬝ᵥ (ZStar *ᵥ u k)).re + t * (star (u k) ⬝ᵥ (H *ᵥ u k)).re := by
      simp [Z_t, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        Complex.real_smul]
    rcases eq_or_lt_of_le (hZ.2 k) with heq | hlt1
    · exact Filter.Eventually.of_forall fun t ht0 ↦ by rw [hq_lin, heq]; nlinarith [hH_act k heq]
    · have hcont_k : Continuous fun t : ℝ ↦ (star (u k) ⬝ᵥ (Z_t t *ᵥ u k)).re := by
        rw [funext hq_lin]; exact continuous_const.add (continuous_id.mul continuous_const)
      have hmem0 : (fun t : ℝ ↦ (star (u k) ⬝ᵥ (Z_t t *ᵥ u k)).re) 0 ∈ Set.Iio (1 : ℝ) := by
        change (star (u k) ⬝ᵥ (Z_t 0 *ᵥ u k)).re < 1; rw [hZ0]; exact hlt1
      exact Filter.Eventually.mono
        ((hcont_k.continuousAt (x := 0)).preimage_mem_nhds (Iio_mem_nhds hmem0))
        fun _ ht _ ↦ ht.le
  have hnhds_all : ∀ᶠ t in nhds (0 : ℝ), 0 ≤ t → satoReducedFeasible u (Z_t t) := by
    filter_upwards [hnhds_pd, Filter.eventually_all.mpr hnhds_inact] with t hpd hcons ht0
    exact ⟨hpd, fun k ↦ hcons k ht0⟩
  have hd_entry (i j : Fin r) : HasDerivAt (fun t : ℝ ↦ Z_t t i j) (H i j) 0 := by
    rw [show (fun t : ℝ ↦ Z_t t i j) = fun t : ℝ ↦ ZStar i j + (t : ℂ) * H i j by
      ext t; simp [Z_t, Complex.real_smul]]
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (H i j)).const_add (ZStar i j)
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Z_t t).det.re)
      (((1 + ZStar)⁻¹ * H).trace).re 0 := by
    have hpd1 : (1 + Z_t 0).PosDef := by rw [hZ0]; exact Matrix.PosDef.one.add hZ.1
    have hd := TauCeti.MongeAmpere.hasDerivAt_log_det_re (M := fun t ↦ 1 + Z_t t) hpd1
      (fun i j ↦ by simpa [Matrix.add_apply] using (hd_entry i j).const_add ((1 : Mat r) i j))
    rwa [hZ0] at hd
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (Z_t t).det.re) ((ZStar⁻¹ * H).trace).re 0 := by
    have hpd2 : (Z_t 0).PosDef := by rw [hZ0]; exact hZ.1
    have hd := TauCeti.MongeAmpere.hasDerivAt_log_det_re hpd2 hd_entry
    rwa [hZ0] at hd
  have hderiv_obj : HasDerivAt (fun t : ℝ ↦ satoReducedObj (Z_t t))
      (-(((ZStar⁻¹ - (1 + ZStar)⁻¹) * H).trace).re) 0 := by
    rw [show -(((ZStar⁻¹ - (1 + ZStar)⁻¹) * H).trace).re =
        (((1 + ZStar)⁻¹ * H).trace).re - ((ZStar⁻¹ * H).trace).re by
      simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]; ring]
    exact hd1.sub hd2
  have hslope : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ slope (fun s ↦ satoReducedObj (Z_t s)) 0 t := by
    filter_upwards [hnhds_all.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hgt
    rw [slope_def_field, sub_zero, hZ0]
    exact div_nonneg (sub_nonneg.mpr (hmin.2 ⟨Z_t t, ht hgt.le, rfl⟩)) hgt.le
  linarith [ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hderiv_obj).mono_left
    (nhdsWithin_mono (0 : ℝ) fun (_ : ℝ) (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')) hslope]
/-- Theorem 1 KKT necessity: any global minimizer `ZStar` of `\eqref{eq-optz}` admits nonnegative
Lagrange multipliers `φ : Fin K → ℝ` satisfying `\eqref{eq-Zphi}`. -/
theorem exists_theorem1KKT_of_isMinOn {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {ZStar : Matrix (Fin r) (Fin r) ℂ} (hZ : satoReducedFeasible u ZStar)
    (hmin : IsLeast {v : ℝ | ∃ Z, satoReducedFeasible u Z ∧ satoReducedObj Z = v}
      (satoReducedObj ZStar)) : ∃ φ : Fin K → ℝ, theorem1KKT u ZStar φ := by classical
  let G : Mat r := ZStar⁻¹ - (1 + ZStar)⁻¹
  have hG_herm : G.IsHermitian :=
    hZ.1.inv.isHermitian.sub (Matrix.PosDef.one.add hZ.1).inv.isHermitian
  let I_act : Finset (Fin K) := Finset.univ.filter fun k ↦ (star (u k) ⬝ᵥ (ZStar *ᵥ u k)).re = 1
  let ActIdx := {k : Fin K // k ∈ I_act}
  let toVec : Mat r → EuclideanSpace ℂ (Fin r × Fin r) := fun M ↦ WithLp.toLp 2 fun p ↦ M p.1 p.2
  let ofVec : EuclideanSpace ℂ (Fin r × Fin r) → Mat r :=
    fun v ↦ Matrix.of fun i j ↦ v.ofLp (i, j)
  have hof_to (M : Mat r) : ofVec (toVec M) = M := by ext i j; simp [ofVec, toVec]
  have hinner_mat (A B : Mat r) : inner ℝ (toVec A) (toVec B) = ((Aᴴ * B).trace).re := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [toVec, Complex.re_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.inner, RCLike.star_def]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      congrArg Complex.re (mul_comm _ _)
  let A_op : EuclideanSpace ℝ ActIdx →L[ℝ] EuclideanSpace ℂ (Fin r × Fin r) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ψ ↦ toVec (∑ k : ActIdx, ψ.ofLp k • rank1 (u k.1))
        map_add' := fun _ _ ↦ by ext ⟨i, j⟩; simp [toVec, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          ext ⟨i, j⟩; simp only [toVec, PiLp.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
            Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]; rfl }
  have hadj_apply (v : EuclideanSpace ℂ (Fin r × Fin r)) (k : ActIdx) :
      (A_op.adjoint v).ofLp k = (star (u k.1) ⬝ᵥ ((ofVec v) *ᵥ u k.1)).re := by
    have hinner :=
      ContinuousLinearMap.adjoint_inner_right A_op (EuclideanSpace.single k (1 : ℝ)) v
    have h1 : inner ℝ (EuclideanSpace.single k (1 : ℝ)) (A_op.adjoint v) =
        (A_op.adjoint v).ofLp k := by simp [EuclideanSpace.inner_single_left]
    have h2 : A_op (EuclideanSpace.single k (1 : ℝ)) = toVec (rank1 (u k.1)) := by
      ext ⟨i, j⟩; change (∑ m : ActIdx, (Pi.single (M := fun _ : ActIdx ↦ ℝ) k (1 : ℝ)) m •
        rank1 (u m.1)) i j = _; simp [-Matrix.sum_apply, toVec]
    have hv : toVec (ofVec v) = v := by ext ⟨i, j⟩; simp [ofVec, toVec]
    rwa [h1, h2, ← hv, hinner_mat, Matrix.conjTranspose_vecMulVec, star_star,
      trace_vecMulVec_mul] at hinner
  let K_cone : ProperCone ℝ (EuclideanSpace ℝ ActIdx) := ProperCone.nonnegOrthant ActIdx
  have hslater : ∃ vbar : EuclideanSpace ℂ (Fin r × Fin r), A_op.adjoint vbar ∈
      interior (ProperCone.innerDual (K_cone : Set (EuclideanSpace ℝ ActIdx)) :
        Set (EuclideanSpace ℝ ActIdx)) := ⟨toVec 1, by
    rw [(ProperCone.isSelfDual_nonnegOrthant ActIdx).innerDual_eq,
      ProperCone.mem_interior_nonnegOrthant_iff]
    intro k; rw [hadj_apply, hof_to, Matrix.one_mulVec]
    refine re_star_dotProduct_self_pos fun hu0 ↦ ?_
    have hact := (Finset.mem_filter.mp k.2).2; simp [hu0] at hact⟩
  obtain ⟨ψ, hψ_nn, hψ_eq⟩ :=
    ((ProperCone.conic_farkas_of_adjoint_mem_interior (K := K_cone) hslater (toVec G)).mpr) fun v
      hv ↦ by
    rw [(ProperCone.isSelfDual_nonnegOrthant ActIdx).innerDual_eq,
      ProperCone.mem_nonnegOrthant_iff] at hv
    let Y : Mat r := ofVec v; have hvY : toVec Y = v := by ext ⟨i, j⟩; simp [Y, ofVec, toVec]
    let H : Mat r := (1 / 2 : ℝ) • ((-Y) + (-Y)ᴴ)
    have hH_herm : H.IsHermitian := by
      simp [H, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, add_comm]
    have hH_act : ∀ k ∈ I_act, (star (u k) ⬝ᵥ (H *ᵥ u k)).re ≤ 0 := fun k hk ↦ by
      have hYk : 0 ≤ (star (u k) ⬝ᵥ (Y *ᵥ u k)).re := by
        have hvk := hv ⟨k, hk⟩; rwa [hadj_apply] at hvk
      have hconj : (star (u k) ⬝ᵥ (Yᴴ *ᵥ u k)).re = (star (u k) ⬝ᵥ (Y *ᵥ u k)).re := by
        rw [show star (u k) ⬝ᵥ (Yᴴ *ᵥ u k) = star (star (u k) ⬝ᵥ (Y *ᵥ u k)) by
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
            star_sum, star_mul', star_star, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
          Complex.star_def, Complex.conj_re]
      have hHq : (star (u k) ⬝ᵥ (H *ᵥ u k)).re = -(star (u k) ⬝ᵥ (Y *ᵥ u k)).re := by
        simp only [H, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
          Matrix.conjTranspose_neg, dotProduct_smul, dotProduct_add, dotProduct_neg,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, Complex.add_re, Complex.neg_re, hconj]; ring
      linarith
    have hGH : ((G * H).trace).re ≤ 0 := satoReducedFeasible_first_order hZ hH_herm hmin
      fun k heq ↦ hH_act k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩)
    have hGY_conj : ((G * Yᴴ).trace).re = ((G * Y).trace).re := by
      rw [show (G * Yᴴ).trace = star (G * Y).trace by
        rw [show (G * Yᴴ).trace = star ((G * Yᴴ)ᴴ.trace) by rw [Matrix.trace_conjTranspose,
          star_star], Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG_herm.eq,
          Matrix.trace_mul_comm], Complex.star_def, Complex.conj_re]
    have hGH_eq : ((G * H).trace).re = -((G * Y).trace).re := by
      simp only [H, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, Matrix.conjTranspose_neg,
        Matrix.trace_smul, Matrix.trace_add, Matrix.trace_neg, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, Complex.neg_re, hGY_conj]; ring
    rw [← hvY, hinner_mat, hG_herm.eq]; linarith
  let φ : Fin K → ℝ := fun k ↦ if hk : k ∈ I_act then ψ.ofLp ⟨k, hk⟩ else 0
  refine ⟨φ, hZ, fun k ↦ by
      dsimp [φ]; split_ifs with hk
      · exact (ProperCone.mem_nonnegOrthant_iff.mp hψ_nn) ⟨k, hk⟩
      · exact le_rfl, ?_, fun k ↦ by
      dsimp [φ]; split_ifs with hk
      · rw [(Finset.mem_filter.mp hk).2, mul_one]
      · simp⟩
  change G = ∑ k : Fin K, φ k • rank1 (u k)
  have hmat_eq : ofVec (A_op ψ) = ofVec (toVec G) := congrArg ofVec hψ_eq
  rw [hof_to,
    show ofVec (A_op ψ) = ∑ k : ActIdx, ψ.ofLp k • rank1 (u k.1) from hof_to _] at hmat_eq
  rw [← hmat_eq, show ∑ k : ActIdx, ψ.ofLp k • rank1 (u k.1) = ∑ k ∈ I_act, φ k • rank1 (u k) by
    rw [← Finset.sum_coe_sort I_act (fun k ↦ φ k • rank1 (u k))]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [φ, k.2],
    ← Finset.sum_subset (Finset.subset_univ I_act) fun k _ hk ↦ by simp [φ, hk]]
/-- Multiplier sum `η = ∑_{k=1}^K φ_k` of Theorem 1 (`\eqref{eq-dY}`). -/
def theorem1Eta {K : ℕ} (φ : Fin K → ℝ) : ℝ := ∑ k, φ k
/-- Definitional expansion of `theorem1Eta`. -/
theorem theorem1Eta_def {K : ℕ} (φ : Fin K → ℝ) : theorem1Eta φ = ∑ k, φ k := by rw [theorem1Eta]
/-- Optimal dual uplink power vector `d*_k = φ_k / η` of Theorem 1 (`\eqref{eq-dY}`). -/
def theorem1DStar {K : ℕ} (φ : Fin K → ℝ) (k : Fin K) : ℝ := φ k / theorem1Eta φ
/-- Definitional expansion of `theorem1DStar`. -/
theorem theorem1DStar_def {K : ℕ} (φ : Fin K → ℝ) :
    theorem1DStar φ = fun k ↦ φ k / theorem1Eta φ := funext fun _ ↦ rfl
/-- Pointwise evaluation of `theorem1DStar`. -/
@[simp, grind =] theorem theorem1DStar_apply {K : ℕ} (φ : Fin K → ℝ) (k : Fin K) :
    theorem1DStar φ k = φ k / theorem1Eta φ := by rw [theorem1DStar]
/-- Optimal dual noise covariance `Y* = η⁻¹ (Z* + I_r)⁻¹` of Theorem 1 (`\eqref{eq-dY}`). -/
def theorem1YStar {r K : ℕ} (ZStar : Matrix (Fin r) (Fin r) ℂ) (φ : Fin K → ℝ) :
    Matrix (Fin r) (Fin r) ℂ := ((theorem1Eta φ)⁻¹ : ℂ) • (ZStar + 1)⁻¹
/-- Definitional expansion of `theorem1YStar`. -/
theorem theorem1YStar_def {r K : ℕ} (ZStar : Matrix (Fin r) (Fin r) ℂ) (φ : Fin K → ℝ) :
    theorem1YStar ZStar φ = ((theorem1Eta φ)⁻¹ : ℂ) • (ZStar + 1)⁻¹ := by rw [theorem1YStar]
private lemma inv_sub_one_add_inv_posDef {r : ℕ} {Z : Mat r} (hZ : Z.PosDef) :
    (Z⁻¹ - (1 + Z)⁻¹).PosDef := by
  have h1Z : (1 + Z).PosDef := Matrix.PosDef.one.add hZ
  let _ : Invertible Z := hZ.isUnit.invertible
  let _ : Invertible (1 + Z) := h1Z.isUnit.invertible
  have hmul : (1 + Z) * (Z⁻¹ - (1 + Z)⁻¹) * (1 + Z) = Z⁻¹ + 1 := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_inv_of_invertible,
      Matrix.mul_inv_of_invertible, add_sub_cancel_right]
    simp [Matrix.mul_add, Matrix.inv_mul_of_invertible]
  rw [show Z⁻¹ - (1 + Z)⁻¹ = (1 + Z)⁻¹ᴴ * (Z⁻¹ + 1) * (1 + Z)⁻¹ by
    rw [h1Z.inv.isHermitian.eq, ← hmul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_inv_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.inv_mul_of_invertible, Matrix.one_mul]]
  exact (hZ.inv.add Matrix.PosDef.one).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr h1Z.inv.isUnit)
/-- Strict positivity `0 < theorem1Eta φ` for any KKT pair `(ZStar, φ)` when `0 < r`. -/
theorem theorem1Eta_pos {r K : ℕ} (hr : 0 < r) {u : Fin K → Fin r → ℂ}
    {ZStar : Matrix (Fin r) (Fin r) ℂ} {φ : Fin K → ℝ}
    (hKKT : theorem1KKT u ZStar φ) : 0 < theorem1Eta φ := by
  rcases hKKT with ⟨hZ, hφ_nn, hgrad, -⟩
  let x₀ : Fin r → ℂ := Pi.single ⟨0, hr⟩ 1
  have hpos : 0 < (star x₀ ⬝ᵥ ((ZStar⁻¹ - (1 + ZStar)⁻¹) *ᵥ x₀)).re :=
    (inv_sub_one_add_inv_posDef hZ.1).re_dotProduct_pos fun h0 ↦ by
      simpa [x₀] using congrFun h0 ⟨0, hr⟩
  rw [hgrad, re_dotProduct_sum_smul_vecMulVec] at hpos
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin K, 0 < φ k * ‖star (u k) ⬝ᵥ x₀‖ ^ 2 := by
    by_contra hno; push Not at hno
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun k _ ↦
      le_antisymm (hno k) (mul_nonneg (hφ_nn k) (sq_nonneg ‖star (u k) ⬝ᵥ x₀‖))]
  rw [theorem1Eta_def]
  exact Finset.sum_pos' (fun k _ ↦ hφ_nn k)
    ⟨k₀, Finset.mem_univ k₀, pos_of_mul_pos_left hk₀ (sq_nonneg _)⟩
private lemma macRateObj_le_of_kkt_left {r K : ℕ} {η : ℝ} {u : Fin K → Fin r → ℂ}
    {dStar : Fin K → ℝ} {YStar Y : Mat r} (hd_nn : ∀ k, 0 ≤ dStar k)
    (hYStar_pd : YStar.PosDef) (hY_pd : Y.PosDef) (hH_tr : (Y - YStar).trace = 0)
    (hkkt1 : (YStar + ∑ k : Fin K, dStar k • rank1 (u k))⁻¹ -
      YStar⁻¹ + (η : ℂ) • (1 : Mat r) = 0) :
    macRateObj u YStar dStar ≤ macRateObj u Y dStar := by
  let S : Mat r := ∑ k : Fin K, dStar k • rank1 (u k)
  let H : Mat r := Y - YStar
  have hS_psd : S.PosSemidef := Finset.sum_induction _ Matrix.PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun k _ ↦ (posSemidef_vecMulVec_self (u k)).smul (hd_nn k)
  let Y_t : ℝ → Mat r := fun t ↦ (1 - t) • YStar + t • Y
  have hY_t_eq (t : ℝ) : Y_t t = YStar + t • H := by
    simp only [Y_t, H, sub_smul, one_smul, smul_sub]; abel
  have hd_entry (i j : Fin r) : HasDerivAt (fun t : ℝ ↦ Y_t t i j) (H i j) 0 := by
    rw [show (fun t : ℝ ↦ Y_t t i j) = fun t : ℝ ↦ YStar i j + (t : ℂ) * H i j by
      ext t; simp [hY_t_eq t, Complex.real_smul]]
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (H i j)).const_add (YStar i j)
  have hd_1entry (i j : Fin r) : HasDerivAt (fun t : ℝ ↦ (Y_t t + S) i j) (H i j) 0 := by
    simpa using (hd_entry i j).add_const (S i j)
  let g : ℝ → ℝ := fun t ↦ macRateObj u (Y_t t) dStar
  have hY0 : Y_t 0 = YStar := by simp [Y_t]
  have hY1 : Y_t 1 = Y := by simp [Y_t]
  have hg_deriv : HasDerivAt g 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (Y_t t + S).det.re)
        ((((YStar + S)⁻¹ * H).trace).re) 0 := by
      have hd := TauCeti.MongeAmpere.hasDerivAt_log_det_re
        (by rw [hY0]; exact hYStar_pd.add_posSemidef hS_psd) hd_1entry
      rwa [hY0] at hd
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (Y_t t).det.re) (((YStar⁻¹ * H).trace).re) 0 := by
      have hd := TauCeti.MongeAmpere.hasDerivAt_log_det_re (by rw [hY0]; exact hYStar_pd) hd_entry
      rwa [hY0] at hd
    have h0_eq : (((YStar + S)⁻¹ * H).trace).re - ((YStar⁻¹ * H).trace).re = 0 := by
      rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul,
        eq_neg_of_add_eq_zero_left hkkt1, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_neg, Matrix.trace_smul, hH_tr, smul_zero, neg_zero, Complex.zero_re]
    have hsub : HasDerivAt (fun t : ℝ ↦ Real.log (Y_t t + S).det.re - Real.log (Y_t t).det.re)
        ((((YStar + S)⁻¹ * H).trace).re - ((YStar⁻¹ * H).trace).re) 0 := h1.sub h2
    rw [h0_eq] at hsub
    simpa only [show g = fun t : ℝ ↦ Real.log (Y_t t + S).det.re - Real.log (Y_t t).det.re by
      ext t; exact macRateObj_def u (Y_t t) dStar] using hsub
  have hconv := (convexOn_macRateObj_left u hd_nn).2 hYStar_pd hY_pd
  have hg0 : g 0 = macRateObj u YStar dStar := by simp [g, hY0]
  have hg1 : g 1 = macRateObj u Y dStar := by simp [g, hY1]
  have hslope : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • (g (0 + t) - g 0) ≤ g 1 - g 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hineq := hconv (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hineq
    have hgt : g t ≤ (1 - t) * g 0 + t * g 1 := by
      rw [hg0, hg1]; exact hineq
    simp only [zero_add, smul_eq_mul]
    exact (inv_mul_le_iff₀ ht.1).mpr (by linarith)
  linarith [le_of_tendsto hg_deriv.tendsto_slope_zero_right hslope, hg0, hg1]
/-- The transformed pair `(theorem1YStar ZStar φ, theorem1DStar φ)` satisfies all four KKT
equations of the dual MAC saddle-point problem (`dpcSumRateKKT`) and forms a global saddle point
of `macRateObj` with saddle value `satoReducedObj ZStar`. -/
theorem theorem1_appendixF_kkt_and_saddle {r K : ℕ} (hr : 0 < r) {u : Fin K → Fin r → ℂ}
    {ZStar : Matrix (Fin r) (Fin r) ℂ} {φ : Fin K → ℝ} (hKKT : theorem1KKT u ZStar φ) :
    let η := theorem1Eta φ; let dStar := theorem1DStar φ
    let YStar := theorem1YStar ZStar φ
    let ψ : Fin K → ℝ := fun j ↦ η * (1 - (star (u j) ⬝ᵥ (ZStar *ᵥ u j)).re)
    0 < η ∧ dpcSumRateKKT u YStar dStar η η ψ ∧
      (YStar + ∑ k : Fin K, dStar k • Matrix.vecMulVec (u k) (star (u k)))⁻¹ -
        YStar⁻¹ + (η : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) = 0 ∧ YStar ∈ omega2 r ∧
      YStar.PosDef ∧ (∀ j : Fin K, (star (u j) ⬝ᵥ
          ((YStar + ∑ k : Fin K, dStar k • Matrix.vecMulVec (u k) (star (u k)))⁻¹ *ᵥ u j)).re -
          η + ψ j = 0) ∧ ∑ k : Fin K, dStar k = 1 ∧
      (∀ j : Fin K, 0 ≤ dStar j ∧ 0 ≤ ψ j ∧ ψ j * dStar j = 0) ∧
      macRateObj u YStar dStar = satoReducedObj ZStar ∧
      (∀ Y ∈ omega2 r, Y.PosDef → macRateObj u YStar dStar ≤ macRateObj u Y dStar) ∧
      (∀ d : Fin K → ℝ, (∀ k, 0 ≤ d k) → ∑ k, d k = 1 →
        macRateObj u YStar d ≤ macRateObj u YStar dStar) := by
  intro η dStar YStar ψ
  have hη_pos : 0 < η := theorem1Eta_pos hr hKKT
  have hη_ne : η ≠ 0 := hη_pos.ne'; have hηC_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_ne
  rcases hKKT with ⟨hZ, hφ_nn, hgrad, hcomp⟩
  have hZ1_pd : (ZStar + 1).PosDef := by rw [add_comm]; exact Matrix.PosDef.one.add hZ.1
  let _ : Invertible (ZStar + 1) := hZ1_pd.isUnit.invertible
  have hYStar_eq : YStar = ((η : ℂ)⁻¹) • (ZStar + 1)⁻¹ := theorem1YStar_def ZStar φ
  have hYStar_pd : YStar.PosDef := by
    rw [hYStar_eq, ← Complex.ofReal_inv, ofReal_smul_mat]
    exact hZ1_pd.inv.smul (inv_pos.mpr hη_pos)
  have hsum_d : ∑ k : Fin K, dStar k = 1 := by
    simp only [dStar, theorem1DStar_apply, ← Finset.sum_div]; exact div_self hη_ne
  have hsum_mat : YStar + ∑ k : Fin K, dStar k • rank1 (u k) = ((η : ℂ)⁻¹) • ZStar⁻¹ := by
    rw [show ∑ k : Fin K, dStar k • rank1 (u k) = ((η : ℂ)⁻¹) • ∑ k : Fin K, φ k • rank1 (u k) by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [← Complex.ofReal_inv, ofReal_smul_mat]
          simp [dStar, η, theorem1DStar_apply, div_eq_inv_mul, mul_smul],
      ← hgrad, add_comm 1 ZStar, hYStar_eq, ← smul_add, add_sub_cancel]
  have hsum_pd : (YStar + ∑ k : Fin K, dStar k • rank1 (u k)).PosDef := by
    rw [hsum_mat, ← Complex.ofReal_inv, ofReal_smul_mat]; exact hZ.1.inv.smul (inv_pos.mpr hη_pos)
  have hsum_inv : (YStar + ∑ k : Fin K, dStar k • rank1 (u k))⁻¹ = (η : ℂ) • ZStar :=
    hsum_mat ▸ inv_inv_real_smul_inv hZ.1 hη_ne
  have hkkt1 : (YStar + ∑ k : Fin K, dStar k • rank1 (u k))⁻¹ -
      YStar⁻¹ + (η : ℂ) • (1 : Mat r) = 0 := by
    rw [hsum_inv, hYStar_eq, inv_inv_real_smul_inv hZ1_pd hη_ne, smul_add]; abel
  have hYStar_tr : YStar.trace = 1 := by
    have htr_id : ((ZStar + 1)⁻¹).trace + ((ZStar + 1)⁻¹ * ZStar).trace = (r : ℂ) := by
      rw [← Matrix.trace_add, show (ZStar + 1)⁻¹ + (ZStar + 1)⁻¹ * ZStar = 1 by
        conv_lhs => arg 1; rw [← Matrix.mul_one (ZStar + 1)⁻¹]
        rw [← Matrix.mul_add, add_comm (1 : Mat r) ZStar, Matrix.inv_mul_of_invertible],
        Matrix.trace_one, Fintype.card_fin]
    have htr_grad : ((ZStar⁻¹ - (1 + ZStar)⁻¹) * ZStar).trace = (η : ℂ) := by
      rw [hgrad, Finset.sum_mul, Matrix.trace_sum]
      simp_rw [show ∀ k : Fin K, (φ k • rank1 (u k) * ZStar).trace = (φ k : ℂ) from fun k ↦ by
        rw [Matrix.smul_mul, Matrix.trace_smul, trace_vecMulVec_mul, Complex.real_smul,
          star_dotProduct_mulVec_eq_ofReal_re hZ.1.isHermitian, ← Complex.ofReal_mul, hcomp k]]
      rw [← Complex.ofReal_sum]; rfl
    let _ : Invertible ZStar := hZ.1.isUnit.invertible
    rw [Matrix.sub_mul, Matrix.inv_mul_of_invertible, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, add_comm 1 ZStar] at htr_grad
    rw [hYStar_eq, Matrix.trace_smul,
      show ((ZStar + 1)⁻¹).trace = (η : ℂ) by linear_combination htr_id + htr_grad,
      smul_eq_mul, inv_mul_cancel₀ hηC_ne]
  have hkkt2 : ∀ j : Fin K, (star (u j) ⬝ᵥ
        ((YStar + ∑ k : Fin K, dStar k • rank1 (u k))⁻¹ *ᵥ u j)).re - η + ψ j = 0 := fun j ↦ by
    rw [hsum_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; dsimp [ψ]; ring
  have hkkt4 : ∀ j : Fin K, 0 ≤ dStar j ∧ 0 ≤ ψ j ∧ ψ j * dStar j = 0 := fun j ↦
    ⟨div_nonneg (hφ_nn j) hη_pos.le, mul_nonneg hη_pos.le (sub_nonneg.mpr (hZ.2 j)), by
      dsimp [ψ, dStar]; rw [theorem1DStar_apply]
      calc η * (1 - (star (u j) ⬝ᵥ (ZStar *ᵥ u j)).re) * (φ j / η)
          = φ j - φ j * (star (u j) ⬝ᵥ (ZStar *ᵥ u j)).re := by field_simp [hη_ne]
        _ = 0 := by rw [hcomp j, sub_self]⟩
  have hsaddle_val : macRateObj u YStar dStar = satoReducedObj ZStar := by
    rw [macRateObj_def, hsum_mat, hYStar_eq, ← Complex.ofReal_inv,
      det_smul_posDef_re hZ.1.inv η⁻¹, det_smul_posDef_re hZ1_pd.inv η⁻¹,
      det_inv_posDef_re hZ.1, det_inv_posDef_re hZ1_pd,
      Real.log_mul (pow_ne_zero r (inv_ne_zero hη_ne))
        (inv_ne_zero (TauCeti.MongeAmpere.det_re_pos_of_posDef hZ.1).ne'),
      Real.log_mul (pow_ne_zero r (inv_ne_zero hη_ne))
        (inv_ne_zero (TauCeti.MongeAmpere.det_re_pos_of_posDef hZ1_pd).ne'),
      Real.log_inv, Real.log_inv, satoReducedObj_def, add_comm 1 ZStar]; ring
  have hsaddle_right : ∀ d : Fin K → ℝ, (∀ k, 0 ≤ d k) → ∑ k, d k = 1 →
      macRateObj u YStar d ≤ macRateObj u YStar dStar := fun d hd_nn hd_sum ↦ by
    let A := YStar + ∑ k : Fin K, dStar k • rank1 (u k)
    let B := YStar + ∑ k : Fin K, d k • rank1 (u k)
    have hconc : Real.log B.det.re - Real.log A.det.re ≤ ((A⁻¹ * (B - A)).trace).re :=
      TauCeti.MongeAmpere.log_det_sub_le_trace_inv_mul_sub hsum_pd
        (hYStar_pd.add_posSemidef (Finset.sum_induction _ Matrix.PosSemidef
          (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
          fun k _ ↦ (posSemidef_vecMulVec_self (u k)).smul (hd_nn k)))
    have htr_le : ((A⁻¹ * (B - A)).trace).re ≤ 0 := by
      rw [show A⁻¹ = (η : ℂ) • ZStar from hsum_inv,
        show B - A = ∑ k : Fin K, (d k - dStar k) • rank1 (u k) by
          dsimp [A, B]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ (sub_smul _ _ _).symm,
        Matrix.smul_mul, Finset.mul_sum, Finset.smul_sum, Matrix.trace_sum, Complex.re_sum]
      simp_rw [show ∀ k : Fin K,
          (((η : ℂ) • (ZStar * ((d k - dStar k) • rank1 (u k)))).trace).re =
            η * (d k - dStar k) * (star (u k) ⬝ᵥ (ZStar *ᵥ u k)).re from fun k ↦ by
        rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, trace_mul_vecMulVec,
          smul_eq_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]]
      calc ∑ k : Fin K, η * (d k - dStar k) * (star (u k) ⬝ᵥ (ZStar *ᵥ u k)).re
          ≤ ∑ k : Fin K, η * (d k - dStar k) := Finset.sum_le_sum fun k _ ↦ by
            have hd_le : d k * (star (u k) ⬝ᵥ (ZStar *ᵥ u k)).re ≤ d k :=
              (mul_le_mul_of_nonneg_left (hZ.2 k) (hd_nn k)).trans_eq (mul_one _)
            have hdStar_eq : dStar k * (star (u k) ⬝ᵥ (ZStar *ᵥ u k)).re = dStar k := by
              dsimp [dStar]; rw [theorem1DStar_apply, div_mul_eq_mul_div, hcomp k]
            nlinarith
        _ = 0 := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hd_sum, hsum_d, sub_self, mul_zero]
    rw [macRateObj_def, macRateObj_def]
    change Real.log B.det.re - Real.log YStar.det.re ≤ Real.log A.det.re - Real.log YStar.det.re
    linarith
  have hYStar_mem : YStar ∈ omega2 r := mem_omega2_iff.mpr ⟨hYStar_pd.posSemidef, hYStar_tr⟩
  have hkkt_full : dpcSumRateKKT u YStar dStar η η ψ := (dpcSumRateKKT_def _ _ _ _ _ _).mpr
    ⟨hYStar_mem, hYStar_pd, fun k ↦ (hkkt4 k).1, hsum_d, hkkt1,
      fun j ↦ ⟨(hkkt4 j).2.1, (hkkt4 j).2.2, hkkt2 j⟩⟩
  exact ⟨hη_pos, hkkt_full, hkkt1, hYStar_mem, hYStar_pd, hkkt2,
    hsum_d, hkkt4, hsaddle_val, fun Y hY_mem hY_pd ↦
      macRateObj_le_of_kkt_left (fun k ↦ (hkkt4 k).1) hYStar_pd hY_pd
        (by simp [(mem_omega2_iff.mp hY_mem).2, hYStar_tr]) hkkt1,
    hsaddle_right⟩
/-- Equivalence between the dual MAC minimax / maximin saddle-point problem and the reduced convex
log-determinant minimization: when `0 < r` and the effective user vectors span `ℂ^r`, both the
minimax value over `Y ∈ omega2 r` (`Y.PosDef`) and the maximin value over nonnegative unit-sum `d`
are attained and equal `satoReducedOpt u`. -/
theorem macRateObj_minimax_eq_satoReducedOpt {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ)
    (hspan : ∀ x : Fin r → ℂ, (∀ k, star (u k) ⬝ᵥ x = 0) → x = 0) :
    IsLeast {v : ℝ | ∃ Y ∈ omega2 r, Y.PosDef ∧
        sSup {w : ℝ | ∃ d : Fin K → ℝ, (∀ k, 0 ≤ d k) ∧ ∑ k, d k = 1 ∧
          macRateObj u Y d = w} = v} (satoReducedOpt u) ∧
    IsGreatest {v : ℝ | ∃ d : Fin K → ℝ, (∀ k, 0 ≤ d k) ∧ ∑ k, d k = 1 ∧
        sInf {w : ℝ | ∃ Y ∈ omega2 r, Y.PosDef ∧ macRateObj u Y d = w} = v}
      (satoReducedOpt u) := by
  obtain ⟨ZStar, hZ_feas, hZ_min⟩ := exists_isMinOn_satoReduced hr u hspan
  have hopt_eq : satoReducedOpt u = satoReducedObj ZStar := by
    rw [satoReducedOpt_def, hZ_min.csInf_eq]
  obtain ⟨φ, hKKT⟩ := exists_theorem1KKT_of_isMinOn u hZ_feas hZ_min
  obtain ⟨-, -, -, hYStar_mem, hYStar_pd, -, hdStar_sum, hkkt4, hsaddle_val, hsaddle_left,
      hsaddle_right⟩ := theorem1_appendixF_kkt_and_saddle hr hKKT
  let YStar := theorem1YStar ZStar φ; let dStar := theorem1DStar φ
  have hdStar_nn : ∀ k, 0 ≤ dStar k := fun k ↦ (hkkt4 k).1
  have hsaddle_opt : macRateObj u YStar dStar = satoReducedOpt u := hsaddle_val.trans hopt_eq.symm
  have hbdd_sup (Y : Mat r) (hY_pd : Y.PosDef) :
      BddAbove {w : ℝ | ∃ d : Fin K → ℝ, (∀ k, 0 ≤ d k) ∧ ∑ k, d k = 1 ∧
        macRateObj u Y d = w} := by
    let U_sum : Mat r := ∑ k : Fin K, rank1 (u k)
    have hU_psd : U_sum.PosSemidef := Finset.sum_induction _ Matrix.PosSemidef
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ posSemidef_vecMulVec_self (u k)
    refine ⟨Real.log (Y + U_sum).det.re - Real.log Y.det.re, ?_⟩
    rintro _ ⟨d, hd_nn, hd_sum, rfl⟩
    have hS_psd : (∑ k : Fin K, d k • rank1 (u k)).PosSemidef := Finset.sum_induction _
      Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
      fun k _ ↦ (posSemidef_vecMulVec_self (u k)).smul (hd_nn k)
    have hdiff_psd : ((Y + U_sum) - (Y + ∑ k : Fin K, d k • rank1 (u k))).PosSemidef := by
      rw [show (Y + U_sum) - (Y + ∑ k : Fin K, d k • rank1 (u k)) =
          ∑ k : Fin K, (1 - d k) • rank1 (u k) by
        dsimp [U_sum]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_smul, one_smul]]
      exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
        Matrix.PosSemidef.zero fun k _ ↦ (posSemidef_vecMulVec_self (u k)).smul
          (sub_nonneg.mpr ((Finset.single_le_sum (fun i _ ↦ hd_nn i)
            (Finset.mem_univ k)).trans_eq hd_sum))
    rw [macRateObj_def]; linarith [Real.log_le_log
      (TauCeti.MongeAmpere.det_re_pos_of_posDef (hY_pd.add_posSemidef hS_psd))
      (TauCeti.MongeAmpere.det_le_of_sub_posSemidef (hY_pd.add_posSemidef hS_psd)
        (hY_pd.add_posSemidef hU_psd) hdiff_psd)]
  have hbdd_inf (d : Fin K → ℝ) (hd_nn : ∀ k, 0 ≤ d k) :
      BddBelow {w : ℝ | ∃ Y ∈ omega2 r, Y.PosDef ∧ macRateObj u Y d = w} := ⟨0, by
    rintro _ ⟨Y, -, hY_pd, rfl⟩; rw [macRateObj_def, sub_nonneg]
    have hS_psd : (∑ k : Fin K, d k • rank1 (u k)).PosSemidef := Finset.sum_induction _
      Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
      fun k _ ↦ (posSemidef_vecMulVec_self (u k)).smul (hd_nn k)
    exact Real.log_le_log (TauCeti.MongeAmpere.det_re_pos_of_posDef hY_pd)
      (TauCeti.MongeAmpere.det_le_of_sub_posSemidef hY_pd (hY_pd.add_posSemidef hS_psd)
        (by simpa using hS_psd))⟩
  have hsup_YStar : IsGreatest {w : ℝ | ∃ d : Fin K → ℝ, (∀ k, 0 ≤ d k) ∧ ∑ k, d k = 1 ∧
      macRateObj u YStar d = w} (satoReducedOpt u) :=
    ⟨⟨dStar, hdStar_nn, hdStar_sum, hsaddle_opt⟩, fun _ ⟨d, hd0, hd1, hw⟩ ↦
      hw ▸ hsaddle_opt ▸ hsaddle_right d hd0 hd1⟩
  have hinf_dStar : IsLeast {w : ℝ | ∃ Y ∈ omega2 r, Y.PosDef ∧ macRateObj u Y dStar = w}
      (satoReducedOpt u) :=
    ⟨⟨YStar, hYStar_mem, hYStar_pd, hsaddle_opt⟩, fun _ ⟨Y, hYm, hYp, hw⟩ ↦
      hw ▸ hsaddle_opt ▸ hsaddle_left Y hYm hYp⟩
  refine ⟨⟨⟨YStar, hYStar_mem, hYStar_pd, hsup_YStar.csSup_eq⟩, ?_⟩,
    ⟨⟨dStar, hdStar_nn, hdStar_sum, hinf_dStar.csInf_eq⟩, ?_⟩⟩
  · rintro _ ⟨Y, hYm, hYp, rfl⟩
    exact (hsaddle_opt ▸ hsaddle_left Y hYm hYp).trans
      (le_csSup (hbdd_sup Y hYp) ⟨dStar, hdStar_nn, hdStar_sum, rfl⟩)
  · rintro _ ⟨d, hd0, hd1, rfl⟩
    exact (csInf_le (hbdd_inf d hd0) ⟨YStar, hYStar_mem, hYStar_pd, rfl⟩).trans
      (hsaddle_opt ▸ hsaddle_right d hd0 hd1)
end Theorem1AndAppendixF

/-! ### 3. Global DPC Sum-Rate Optimality, Sato Upper Bound, and DoF Bound -/
section GlobalOptimalityAndSato
private lemma dotProduct_userVec_col_eq {K : ℕ} {R_h : Mat K}
    (D : SpectralDecomposition R_h) (F_u : Matrix (Fin D.r) (Fin K) ℂ) (k i : Fin K) :
    star (D.userVec k) ⬝ᵥ F_u.col i = (D.userMatrix * F_u) k i := by
  simp only [dotProduct, Pi.star_apply, D.userVec_def, star_star, Matrix.mul_apply,
    Matrix.col_apply]
private lemma posDefSqrt_mul_invSqrt_eq_one {r : ℕ} {B : Mat r} (hB : B.PosDef) :
    let S : Mat r := (TauCeti.MongeAmpere.posDefInvSqrt hB)⁻¹
    Sᴴ = S ∧ S * S = B ∧ S * TauCeti.MongeAmpere.posDefInvSqrt hB = 1 := by
  intro S; have hSinv_sq := TauCeti.MongeAmpere.posDefInvSqrt_sq hB
  let _ : Invertible (TauCeti.MongeAmpere.posDefInvSqrt hB) :=
    (isUnit_of_mul_isUnit_left (hSinv_sq.symm ▸ hB.inv.isUnit)).invertible
  let _ : Invertible B := hB.isUnit.invertible
  have hS_Sinv : S * TauCeti.MongeAmpere.posDefInvSqrt hB = 1 := Matrix.inv_mul_of_invertible _
  refine ⟨by rw [show S = (TauCeti.MongeAmpere.posDefInvSqrt hB)⁻¹ from rfl,
      Matrix.conjTranspose_nonsing_inv, (TauCeti.MongeAmpere.isHermitian_posDefInvSqrt hB).eq],
    ?_, hS_Sinv⟩
  have hmul : (S * S) * B⁻¹ = 1 := by
    rw [← hSinv_sq, show (S * S) * (TauCeti.MongeAmpere.posDefInvSqrt hB *
        TauCeti.MongeAmpere.posDefInvSqrt hB) =
      S * (S * TauCeti.MongeAmpere.posDefInvSqrt hB) * TauCeti.MongeAmpere.posDefInvSqrt hB by
      simp only [Matrix.mul_assoc], hS_Sinv, Matrix.mul_one, hS_Sinv]
  calc S * S = (S * S) * (B⁻¹ * B) := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
    _ = ((S * S) * B⁻¹) * B := by simp only [Matrix.mul_assoc]
    _ = B := by rw [hmul, Matrix.one_mul]
/-- Global upper bound `sumRate γ ≤ satoReducedObj Z` for every feasible `(F, γ)` of
`\eqref{eq-max-dpc_sumrate}` and every feasible `Z` of `\eqref{eq-optz}`. -/
theorem sumRate_le_satoReducedObj {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) {Z : Matrix (Fin D.r) (Fin D.r) ℂ}
    (hZ : satoReducedFeasible D.userVec Z) {F : Matrix (Fin K) (Fin K) ℂ}
    (hFF : tbfFFConstraint R_h F) {γ : Fin K → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγ : ∀ k, γ k * ((∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1) ≤ ‖F k k‖ ^ 2) :
    sumRate γ ≤ satoReducedObj Z := by
  obtain ⟨F_u, hFu_psd, rfl⟩ := (D.tbfFFConstraint_iff_exists_reduced F).mp hFF
  let f : Fin K → Fin D.r → ℂ := fun i ↦ F_u.col i
  let A : ℕ → Mat D.r := fun m ↦ Z +
    ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ m ≤ (i : ℕ)), rank1 (f i)
  have hA_pd (m : ℕ) : (A m).PosDef := hZ.1.add_posSemidef (Finset.sum_induction _
    Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun i _ ↦ posSemidef_vecMulVec_self (f i))
  have hA_step (k : Fin K) : A (k : ℕ) = A ((k : ℕ) + 1) + rank1 (f k) := by
    dsimp [A]; rw [add_assoc]; congr 1
    rw [show Finset.univ.filter (fun i : Fin K ↦ (k : ℕ) ≤ (i : ℕ)) =
      insert k (Finset.univ.filter (fun i : Fin K ↦ (k : ℕ) + 1 ≤ (i : ℕ))) by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm]
  have hlog_step (k : Fin K) :
      Real.log (1 + γ k) ≤ Real.log (A (k : ℕ)).det.re - Real.log (A ((k : ℕ) + 1)).det.re := by
    let B := A ((k : ℕ) + 1); have hB_pd : B.PosDef := hA_pd ((k : ℕ) + 1)
    have hdet_eq : (A (k : ℕ)).det.re / B.det.re = 1 + (star (f k) ⬝ᵥ (B⁻¹ *ᵥ f k)).re := by
      rw [hA_step k]; exact det_add_vecMulVec_re_div hB_pd (f k)
    have hγ_le : γ k ≤ (star (f k) ⬝ᵥ (B⁻¹ *ᵥ f k)).re := by
      by_cases huk : D.userVec k = 0
      · have hk := hγ k
        rw [show (D.userMatrix * F_u) k k = 0 by
          rw [← dotProduct_userVec_col_eq, huk, star_zero, zero_dotProduct], norm_zero] at hk
        have hpos :
            0 < (∑ i ∈ Finset.univ.filter (k < ·), ‖(D.userMatrix * F_u) k i‖ ^ 2) + 1 := by
          positivity
        rw [show γ k = 0 by nlinarith [hγ0 k]]
        exact hB_pd.inv.posSemidef.re_dotProduct_nonneg (f k)
      · have hB_quad : (star (D.userVec k) ⬝ᵥ (B *ᵥ D.userVec k)).re ≤
            (∑ i ∈ Finset.univ.filter (k < ·), ‖(D.userMatrix * F_u) k i‖ ^ 2) + 1 := by
          have h1 : (star (D.userVec k) ⬝ᵥ (B *ᵥ D.userVec k)).re =
              (star (D.userVec k) ⬝ᵥ (Z *ᵥ D.userVec k)).re +
                ∑ i ∈ Finset.univ.filter (k < ·), ‖(D.userMatrix * F_u) k i‖ ^ 2 := by
            dsimp [B, A]; simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re,
              Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
            congr 1; rw [show (Finset.univ.filter fun i : Fin K ↦ (k : ℕ) + 1 ≤ (i : ℕ)) =
              Finset.univ.filter (k < ·) by ext i; simp]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [re_dotProduct_vecMulVec_self, show star (f i) ⬝ᵥ D.userVec k =
              star (star (D.userVec k) ⬝ᵥ f i) by simp [dotProduct, mul_comm],
              norm_star, dotProduct_userVec_col_eq]
          linarith [hZ.2 k]
        let Sinv := TauCeti.MongeAmpere.posDefInvSqrt hB_pd; let S := Sinv⁻¹
        obtain ⟨hS_herm, hSS, hS_Sinv⟩ := posDefSqrt_mul_invSqrt_eq_one hB_pd
        have hcs := dotProduct_norm_sq_le (S *ᵥ D.userVec k) (Sinv *ᵥ f k)
        rw [show star (S *ᵥ D.userVec k) ⬝ᵥ (Sinv *ᵥ f k) = star (D.userVec k) ⬝ᵥ f k by
            rw [Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              hS_Sinv, Matrix.one_mulVec],
          show star (S *ᵥ D.userVec k) ⬝ᵥ (S *ᵥ D.userVec k) =
            star (D.userVec k) ⬝ᵥ (B *ᵥ D.userVec k) by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hS_herm,
              hSS],
          show star (Sinv *ᵥ f k) ⬝ᵥ (Sinv *ᵥ f k) = star (f k) ⬝ᵥ (B⁻¹ *ᵥ f k) by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              (TauCeti.MongeAmpere.isHermitian_posDefInvSqrt hB_pd).eq,
              TauCeti.MongeAmpere.posDefInvSqrt_sq hB_pd], dotProduct_userVec_col_eq] at hcs
        exact le_of_mul_le_mul_left ((mul_comm _ _).trans_le
          ((mul_le_mul_of_nonneg_left hB_quad (hγ0 k)).trans ((hγ k).trans hcs)))
          (hB_pd.re_dotProduct_pos huk)
    have hlog := Real.log_le_log (by linarith [hγ0 k])
      (show 1 + γ k ≤ (A (k : ℕ)).det.re / (A ((k : ℕ) + 1)).det.re by
        dsimp [B] at hdet_eq hγ_le; linarith)
    rwa [Real.log_div (TauCeti.MongeAmpere.det_re_pos_of_posDef (hA_pd (k : ℕ))).ne'
      (TauCeti.MongeAmpere.det_re_pos_of_posDef (hA_pd ((k : ℕ) + 1))).ne'] at hlog
  have hAK : A K = Z := by
    dsimp [A]; rw [show Finset.univ.filter (fun i : Fin K ↦ K ≤ (i : ℕ)) = ∅ by ext i; simp,
      Finset.sum_empty, add_zero]
  have hA0 : A 0 = Z + F_u * F_uᴴ := by
    dsimp [A]
    rw [show Finset.univ.filter (fun i : Fin K ↦ 0 ≤ (i : ℕ)) = Finset.univ by ext i; simp]
    congr 1; ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Matrix.col_apply, Pi.star_apply, Complex.star_def, f]
  have htele : sumRate γ ≤ Real.log (A 0).det.re - Real.log (A K).det.re := by
    rw [sumRate_def, ← sum_fin_sub_succ (fun m ↦ Real.log (A m).det.re) K]
    exact Finset.sum_le_sum fun k _ ↦ hlog_step k
  have hdet_ub : Real.log (Z + F_u * F_uᴴ).det.re ≤ Real.log (1 + Z).det.re :=
    Real.log_le_log (TauCeti.MongeAmpere.det_re_pos_of_posDef
        (hZ.1.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose F_u)))
      (TauCeti.MongeAmpere.det_le_of_sub_posSemidef
        (hZ.1.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose F_u))
        (Matrix.PosDef.one.add hZ.1) (by rwa [show (1 + Z) - (Z + F_u * F_uᴴ) = 1 - F_u * F_uᴴ
          by abel]))
  rw [hA0, hAK] at htele; rw [satoReducedObj_def]; linarith
/-- Global attainment of the DPC sum-rate maximum and equality with the reduced convex
log-determinant minimum `satoReducedOpt D.userVec`. -/
theorem exists_isGreatest_dpcSumRate {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (hr : 0 < D.r) (hu : ∀ k, D.userVec k ≠ 0) :
    ∃ FStar ZStar φ, theorem1KKT D.userVec ZStar φ ∧
      IsLeast {v : ℝ | ∃ Z, satoReducedFeasible D.userVec Z ∧ satoReducedObj Z = v}
        (satoReducedObj ZStar) ∧
      dpcReformFeasible R_h FStar (dpcSINR FStar) ∧
      IsGreatest {v : ℝ | ∃ F γ, dpcReformFeasible R_h F γ ∧ sumRate γ = v}
        (sumRate (dpcSINR FStar)) ∧
      dpcSumRatePrimalOpt R_h = satoReducedOpt D.userVec ∧
      dpcSumRatePrimalOpt R_h = satoReducedObj ZStar ∧
      sumRate (dpcSINR FStar) = satoReducedOpt D.userVec := by
  obtain ⟨ZStar, hZ_feas, hZ_min⟩ :=
    exists_isMinOn_satoReduced hr D.userVec D.forall_dotProduct_userVec_eq_zero
  have hopt_eq : satoReducedOpt D.userVec = satoReducedObj ZStar := by
    rw [satoReducedOpt_def, hZ_min.csInf_eq]
  obtain ⟨φ, hKKT⟩ := exists_theorem1KKT_of_isMinOn D.userVec hZ_feas hZ_min
  obtain ⟨-, hkkt_full, -, -, -, -, -, -, hsaddle_val, -, -⟩ :=
    theorem1_appendixF_kkt_and_saddle hr hKKT
  obtain ⟨_, _, hFStar_FF, _, hsum_mac⟩ := recover_from_dpcSumRateKKT D hkkt_full hu
  let FStar : Mat K :=
    D.userMatrix * dpcSumRateRecoverFu D.userVec (theorem1YStar ZStar φ) (theorem1DStar φ)
  have hfeas_star : dpcReformFeasible R_h FStar (dpcSINR FStar) :=
    (dpcReformFeasible_iff_le_dpcSINR R_h FStar (dpcSINR FStar)).mpr
      ⟨hFStar_FF, fun k ↦ ⟨dpcSINR_nonneg FStar k, le_rfl⟩⟩
  have hsum_rate_eq : sumRate (dpcSINR FStar) = satoReducedObj ZStar := hsum_mac.trans hsaddle_val
  have hR_h : R_h.PosSemidef :=
    D.userMatrix_mul_conjTranspose_self ▸ Matrix.posSemidef_self_mul_conjTranspose D.userMatrix
  have hdiag : ∀ k, (R_h k k).re ≠ 0 := fun k ↦ by
    have hgram := congrArg (fun M : Mat K ↦ (M k k).re) D.userMatrix_mul_conjTranspose_self
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at hgram
    have hsum_eq : (R_h k k).re = ∑ j : Fin D.r, ‖D.userVec k j‖ ^ 2 := by
      rw [← hgram]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [D.userVec_def, norm_star, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re]
    rw [hsum_eq, ← re_star_dotProduct_self]
    exact (re_star_dotProduct_self_pos (hu k)).ne'
  have hgreat : IsGreatest {v : ℝ | ∃ F γ, dpcReformFeasible R_h F γ ∧ sumRate γ = v}
      (sumRate (dpcSINR FStar)) := ⟨⟨FStar, dpcSINR FStar, hfeas_star, rfl⟩, fun _ ⟨F, γ, hf, h⟩ ↦
    h ▸ hsum_rate_eq ▸ sumRate_le_satoReducedObj D hZ_feas ((dpcReformFeasible_def _ _ _).mp hf).1
      (fun k ↦ (((dpcReformFeasible_def _ _ _).mp hf).2 k).1)
      (fun k ↦ (((dpcReformFeasible_def _ _ _).mp hf).2 k).2)⟩
  have hprim_eq : dpcSumRatePrimalOpt R_h = satoReducedObj ZStar := by
    rw [dpcSumRatePrimalOpt_eq_sSup_dpcReformFeasible hR_h hdiag, hgreat.csSup_eq, hsum_rate_eq]
  exact ⟨FStar, ZStar, φ, hKKT, hZ_min, hfeas_star, hgreat, hprim_eq.trans hopt_eq.symm,
    hprim_eq, hsum_rate_eq.trans hopt_eq.symm⟩
/-- Optimal DPC sum rate equals `satoReducedOpt D.userVec` whenever `0 < D.r` and every effective
user vector is nonzero. -/
theorem dpcSumRatePrimalOpt_eq_satoReducedOpt {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (hr : 0 < D.r) (hu : ∀ k, D.userVec k ≠ 0) :
    dpcSumRatePrimalOpt R_h = satoReducedOpt D.userVec := by
  obtain ⟨_, _, _, _, _, _, _, h, _, _⟩ := exists_isGreatest_dpcSumRate D hr hu
  exact h
/-- Feasibility predicate `Z' ≻ 0` and `Z'_{k,k} ≤ 1` for the Sato upper bound. -/
def satoFullFeasible {K : ℕ} (Z' : Matrix (Fin K) (Fin K) ℂ) : Prop :=
  Z'.PosDef ∧ ∀ k : Fin K, (Z' k k).re ≤ 1
/-- Definitional expansion of `satoFullFeasible`. -/
theorem satoFullFeasible_def {K : ℕ} (Z' : Matrix (Fin K) (Fin K) ℂ) :
    satoFullFeasible Z' ↔ Z'.PosDef ∧ ∀ k : Fin K, (Z' k k).re ≤ 1 := by rw [satoFullFeasible]
/-- Equality-constrained feasibility `Z' ≻ 0` and `Z'_{k,k} = 1` for the Sato upper bound. -/
def satoFullEqFeasible {K : ℕ} (Z' : Matrix (Fin K) (Fin K) ℂ) : Prop :=
  Z'.PosDef ∧ ∀ k : Fin K, (Z' k k).re = 1
/-- Definitional expansion of `satoFullEqFeasible`. -/
theorem satoFullEqFeasible_def {K : ℕ} (Z' : Matrix (Fin K) (Fin K) ℂ) :
    satoFullEqFeasible Z' ↔ Z'.PosDef ∧ ∀ k : Fin K, (Z' k k).re = 1 := by rw [satoFullEqFeasible]
/-- Sato upper bound objective `log |R_h + Z'| - log |Z'|`. -/
def satoFullObj {K : ℕ} (R_h Z' : Matrix (Fin K) (Fin K) ℂ) : ℝ :=
  Real.log (R_h + Z').det.re - Real.log Z'.det.re
/-- Definitional expansion of `satoFullObj`. -/
theorem satoFullObj_def {K : ℕ} (R_h Z' : Matrix (Fin K) (Fin K) ℂ) :
    satoFullObj R_h Z' = Real.log (R_h + Z').det.re - Real.log Z'.det.re := by rw [satoFullObj]
/-- Optimal value of the inequality-constrained Sato upper bound (`Z'_{k,k} ≤ 1`). -/
def satoFullOpt {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) : ℝ :=
  sInf {v : ℝ | ∃ Z', satoFullFeasible Z' ∧ satoFullObj R_h Z' = v}
/-- Definitional expansion of `satoFullOpt`. -/
theorem satoFullOpt_def {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) :
    satoFullOpt R_h = sInf {v : ℝ | ∃ Z', satoFullFeasible Z' ∧ satoFullObj R_h Z' = v} := by
  rw [satoFullOpt]
/-- Optimal value of the equality-constrained Sato upper bound (`Z'_{k,k} = 1`). -/
def satoFullEqOpt {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) : ℝ :=
  sInf {v : ℝ | ∃ Z', satoFullEqFeasible Z' ∧ satoFullObj R_h Z' = v}
/-- Definitional expansion of `satoFullEqOpt`. -/
theorem satoFullEqOpt_def {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) :
    satoFullEqOpt R_h = sInf {v : ℝ | ∃ Z', satoFullEqFeasible Z' ∧ satoFullObj R_h Z' = v} := by
  rw [satoFullEqOpt]
/-- When `R_h.PosDef`, `Z ↦ D.userMatrix * Z * D.userMatrixᴴ` is a bijection between
`satoReducedFeasible D.userVec` and `satoFullFeasible` preserving the objective, equality
`(Z' k k).re = 1` holds for all `k` at an optimal `Z'Star`, and the maximized DPC sum rate
`dpcSumRatePrimalOpt R_h` equals `satoFullEqOpt R_h = satoFullOpt R_h = satoReducedOpt D.userVec`.
-/
theorem satoFullOpt_eq_satoReducedOpt {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosDef) (D : SpectralDecomposition R_h) : D.r = K ∧
      (∀ Z : Matrix (Fin D.r) (Fin D.r) ℂ, (satoFullFeasible (D.userMatrix * Z * D.userMatrixᴴ) ↔
          satoReducedFeasible D.userVec Z) ∧
        (Z.PosDef → satoFullObj R_h (D.userMatrix * Z * D.userMatrixᴴ) = satoReducedObj Z)) ∧
      satoFullOpt R_h = satoReducedOpt D.userVec ∧
      satoFullEqOpt R_h = satoFullOpt R_h ∧
      dpcSumRatePrimalOpt R_h = satoFullEqOpt R_h ∧
      ∃ Z'Star, satoFullEqFeasible Z'Star ∧
        IsLeast {v : ℝ | ∃ Z', satoFullFeasible Z' ∧ satoFullObj R_h Z' = v}
          (satoFullObj R_h Z'Star) := by
  have hr_eq : D.r = K := by
    rw [← D.rank_eq, Matrix.rank_of_isUnit R_h hR_h.isUnit, Fintype.card_fin]
  let e : Fin K ≃ Fin D.r := finCongr hr_eq.symm
  let U0 : Mat K := D.userMatrix.submatrix id e
  have hU0_mul : U0 * U0ᴴ = R_h := by
    ext i j; simp only [U0, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      id_eq, Equiv.sum_comp e (fun a : Fin D.r ↦ D.userMatrix i a * star (D.userMatrix j a))]
    exact congrFun (congrFun D.userMatrix_mul_conjTranspose_self i) j
  have hdet_ne : U0.det * (U0ᴴ).det ≠ 0 := by
    rw [← Matrix.det_mul, hU0_mul]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hR_h.isUnit).ne_zero
  have hU0_unit : IsUnit U0 :=
    (Matrix.isUnit_iff_isUnit_det U0).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet_ne))
  have hU0H_unit : IsUnit U0ᴴ :=
    (Matrix.isUnit_iff_isUnit_det U0ᴴ).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet_ne))
  let _ : Invertible U0 := hU0_unit.invertible; let _ : Invertible U0ᴴ := hU0H_unit.invertible
  have hcong_eq (M : Mat D.r) :
      D.userMatrix * M * D.userMatrixᴴ = U0 * M.submatrix e e * U0ᴴ := by
    ext i j; simp only [U0, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      id_eq, ← Equiv.sum_comp e (fun a : Fin D.r ↦
        (∑ b : Fin D.r, D.userMatrix i b * M b a) * star (D.userMatrix j a))]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (· * _)
      (Equiv.sum_comp e (fun b : Fin D.r ↦ D.userMatrix i b * M b (e a))).symm
  have hsub_pd (M : Mat D.r) : (M.submatrix e e).PosDef ↔ M.PosDef :=
    ⟨fun h ↦ (show M = (M.submatrix e e).submatrix e.symm e.symm by ext; simp) ▸
      h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩
  have hdiag_eq (Z : Mat D.r) (k : Fin K) :
      ((D.userMatrix * Z * D.userMatrixᴴ) k k).re =
        (star (D.userVec k) ⬝ᵥ (Z *ᵥ D.userVec k)).re := by
    congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      D.userVec_def, Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring
  have hbij : ∀ Z : Mat D.r,
      (satoFullFeasible (D.userMatrix * Z * D.userMatrixᴴ) ↔ satoReducedFeasible D.userVec Z) ∧
      (Z.PosDef → satoFullObj R_h (D.userMatrix * Z * D.userMatrixᴴ) = satoReducedObj Z) :=
    fun Z ↦ ⟨by
      rw [satoFullFeasible_def, satoReducedFeasible_def, hcong_eq Z]
      refine and_congr ?_ (forall_congr' fun k ↦ by rw [← hcong_eq Z, hdiag_eq Z k])
      rw [← hsub_pd Z]; refine ⟨fun h ↦ ?_, fun h ↦ h.mul_mul_conjTranspose_same
        (Matrix.vecMul_injective_iff_isUnit.mpr hU0_unit)⟩
      rw [show Z.submatrix e e = ((U0ᴴ)⁻¹)ᴴ * (U0 * Z.submatrix e e * U0ᴴ) * (U0ᴴ)⁻¹ by
        rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one,
          ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]]
      exact h.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr
        ⟨⟨(U0ᴴ)⁻¹, U0ᴴ, Matrix.inv_mul_of_invertible U0ᴴ,
          Matrix.mul_inv_of_invertible U0ᴴ⟩, rfl⟩),
      fun hZ_pd ↦ by
        rw [satoFullObj_def, satoReducedObj_def]
        have hdet_cong (M : Mat D.r) :
            (D.userMatrix * M * D.userMatrixᴴ).det.re = R_h.det.re * M.det.re := by
          rw [hcong_eq M, Matrix.det_mul, Matrix.det_mul,
            show M.submatrix e e = Matrix.reindex e.symm e.symm M from rfl,
            Matrix.det_reindex_self e.symm M,
            show U0.det * M.det * (U0ᴴ).det = (U0.det * (U0ᴴ).det) * M.det by ring,
            ← Matrix.det_mul, hU0_mul, TauCeti.MongeAmpere.det_eq_ofReal_re_of_posDef hR_h,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have h1Z_cong : R_h + D.userMatrix * Z * D.userMatrixᴴ =
            D.userMatrix * (1 + Z) * D.userMatrixᴴ := by
          conv_lhs => arg 1; rw [← D.userMatrix_mul_conjTranspose_self]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        rw [h1Z_cong, hdet_cong (1 + Z), hdet_cong Z,
          Real.log_mul (TauCeti.MongeAmpere.det_re_pos_of_posDef hR_h).ne'
            (TauCeti.MongeAmpere.det_re_pos_of_posDef (Matrix.PosDef.one.add hZ_pd)).ne',
          Real.log_mul (TauCeti.MongeAmpere.det_re_pos_of_posDef hR_h).ne'
            (TauCeti.MongeAmpere.det_re_pos_of_posDef hZ_pd).ne']; ring⟩
  have hset_eq : {v : ℝ | ∃ Z', satoFullFeasible Z' ∧ satoFullObj R_h Z' = v} =
      {v : ℝ | ∃ Z, satoReducedFeasible D.userVec Z ∧ satoReducedObj Z = v} := by
    ext v; refine ⟨fun ⟨Z', hZ', h⟩ ↦ ?_, fun ⟨Z, hZ, h⟩ ↦
      ⟨D.userMatrix * Z * D.userMatrixᴴ, (hbij Z).1.mpr hZ, by rw [(hbij Z).2 hZ.1, h]⟩⟩
    let Z : Mat D.r := (U0⁻¹ * Z' * (U0ᴴ)⁻¹).submatrix e.symm e.symm
    have hΦ : D.userMatrix * Z * D.userMatrixᴴ = Z' := by
      rw [hcong_eq Z, show Z.submatrix e e = U0⁻¹ * Z' * (U0ᴴ)⁻¹ by ext i j; simp [Z],
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one,
        ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    have hZ_feas : satoReducedFeasible D.userVec Z := (hbij Z).1.mp (hΦ ▸ hZ')
    exact ⟨Z, hZ_feas, by rw [← (hbij Z).2 hZ_feas.1, hΦ, h]⟩
  have hopt_eq : satoFullOpt R_h = satoReducedOpt D.userVec := by
    rw [satoFullOpt_def, satoReducedOpt_def, hset_eq]
  have heq_opt_of_least {Z'Star : Mat K} (hZ'Eq : satoFullEqFeasible Z'Star)
      (hZ'Least : IsLeast {v : ℝ | ∃ Z', satoFullFeasible Z' ∧ satoFullObj R_h Z' = v}
        (satoFullObj R_h Z'Star)) : satoFullEqOpt R_h = satoFullOpt R_h := by
    have hEqLeast : IsLeast {v : ℝ | ∃ Z', satoFullEqFeasible Z' ∧ satoFullObj R_h Z' = v}
        (satoFullObj R_h Z'Star) := ⟨⟨Z'Star, hZ'Eq, rfl⟩, fun _ ⟨Z', hZ', hv⟩ ↦
      hZ'Least.2 ⟨Z', ⟨hZ'.1, fun k ↦ (hZ'.2 k).le⟩, hv⟩⟩
    rw [satoFullEqOpt_def, satoFullOpt_def, hEqLeast.csInf_eq, hZ'Least.csInf_eq]
  rcases eq_or_ne K 0 with rfl | hK_ne
  · have hZ'Eq0 : satoFullEqFeasible (1 : Mat 0) := ⟨Matrix.PosDef.one, fun k ↦ Fin.elim0 k⟩
    have hZ'Least0 : IsLeast {v : ℝ | ∃ Z', satoFullFeasible Z' ∧ satoFullObj R_h Z' = v}
        (satoFullObj R_h 1) := ⟨⟨1, ⟨Matrix.PosDef.one, fun k ↦ Fin.elim0 k⟩, rfl⟩, by
      rintro _ ⟨Z', _, rfl⟩; simp [satoFullObj_def, Matrix.det_isEmpty]⟩
    have heq0 := heq_opt_of_least hZ'Eq0 hZ'Least0
    have hprim0 : IsGreatest {v : ℝ | ∃ F γ, dpcReformPosFeasible R_h F γ ∧ sumRate γ = v} 0 :=
      ⟨⟨0, Fin.elim0, (dpcReformPosFeasible_def R_h 0 Fin.elim0).mpr
          ⟨by rw [tbfFFConstraint_iff, Matrix.zero_mul, sub_zero]; exact hR_h.posSemidef,
            fun k ↦ Fin.elim0 k⟩, by simp [sumRate_def]⟩,
        fun _ ⟨_, γ, _, hv⟩ ↦ hv ▸ by simp [sumRate_def]⟩
    refine ⟨hr_eq, hbij, hopt_eq, heq0, ?_, 1, hZ'Eq0, hZ'Least0⟩
    rw [dpcSumRatePrimalOpt_def, hprim0.csSup_eq, heq0, satoFullOpt_def, hZ'Least0.csInf_eq]
    simp [satoFullObj_def, Matrix.det_isEmpty]
  · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK_ne
    have hr_pos : 0 < D.r := by omega
    obtain ⟨ZStar, hZ_feas, hZ_min⟩ := exists_isMinOn_satoReduced hr_pos D.userVec
      D.forall_dotProduct_userVec_eq_zero
    obtain ⟨φ, hKKT⟩ := exists_theorem1KKT_of_isMinOn D.userVec hZ_feas hZ_min
    have hφ_ne : ∀ k : Fin K, φ k ≠ 0 := fun k₀ hφ0 ↦ by
      let S_sub := Finset.univ.erase k₀
      have hcard : S_sub.card < D.r := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
          hr_eq]; exact Nat.sub_lt hK_pos zero_lt_one
      let L : (Fin D.r → ℂ) →ₗ[ℂ] (S_sub → ℂ) :=
        { toFun := fun x j ↦ star (D.userVec j.1) ⬝ᵥ x
          map_add' := fun _ _ ↦ by ext j; simp [dotProduct_add]
          map_smul' := fun _ _ ↦ by ext j; simp [dotProduct_smul, smul_eq_mul] }
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker L) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker L
        have h2 := Submodule.finrank_le (LinearMap.range L)
        rw [Module.finrank_pi, Fintype.card_coe] at h2
        rw [Module.finrank_pi, Fintype.card_fin] at h1; omega
      have _ : Nontrivial (LinearMap.ker L) := Module.nontrivial_of_finrank_pos hker_pos
      obtain ⟨⟨x₀, hx₀_ker⟩, hx₀_ne'⟩ := exists_ne (0 : LinearMap.ker L)
      have hpos : 0 < (star x₀ ⬝ᵥ ((ZStar⁻¹ - (1 + ZStar)⁻¹) *ᵥ x₀)).re :=
        (inv_sub_one_add_inv_posDef hZ_feas.1).re_dotProduct_pos fun h ↦ hx₀_ne' (Subtype.ext h)
      rw [hKKT.2.2.1, re_dotProduct_sum_smul_vecMulVec, Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk : k = k₀
        · subst hk; simp [hφ0]
        · simp [show star (D.userVec k) ⬝ᵥ x₀ = 0 from congrFun (LinearMap.mem_ker.mp hx₀_ker)
            ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩]] at hpos
      exact lt_irrefl 0 hpos
    have hZ'Eq : satoFullEqFeasible (D.userMatrix * ZStar * D.userMatrixᴴ) :=
      ⟨((hbij ZStar).1.mpr hZ_feas).1, fun k ↦ by
        rw [hdiag_eq ZStar k]; exact mul_left_cancel₀ (hφ_ne k) (by linarith [hKKT.2.2.2 k])⟩
    have hZ'Least : IsLeast {v : ℝ | ∃ Z', satoFullFeasible Z' ∧ satoFullObj R_h Z' = v}
        (satoFullObj R_h (D.userMatrix * ZStar * D.userMatrixᴴ)) := by
      rw [hset_eq, (hbij ZStar).2 hZ_feas.1]; exact hZ_min
    have heq_full := heq_opt_of_least hZ'Eq hZ'Least
    have hu_ne : ∀ k, D.userVec k ≠ 0 := fun k hk ↦ by
      have hk_pos : 0 < (R_h k k).re := (Complex.pos_iff.mp (hR_h.diag_pos (i := k))).1
      have h0 := hdiag_eq 1 k
      rw [Matrix.mul_one, D.userMatrix_mul_conjTranspose_self, hk] at h0
      simp only [Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re] at h0
      linarith
    refine ⟨hr_eq, hbij, hopt_eq, heq_full, ?_, D.userMatrix * ZStar * D.userMatrixᴴ,
      hZ'Eq, hZ'Least⟩
    rw [dpcSumRatePrimalOpt_eq_satoReducedOpt D hr_pos hu_ne, heq_full, hopt_eq]
/-- Rank / degrees-of-freedom bound: if `F : Mat K` is lower triangular and satisfies
`R_h - F * Fᴴ ⪰ 0`, then `F` has at most `R_h.rank` nonzero diagonal entries. -/
theorem card_diag_ne_zero_le_rank_of_isLowerTriangular {K : ℕ}
    {R_h F : Matrix (Fin K) (Fin K) ℂ} (hF_tri : F.IsLowerTriangular)
    (hFF : tbfFFConstraint R_h F) :
    (Finset.univ.filter fun k : Fin K ↦ F k k ≠ 0).card ≤ R_h.rank := by
  let S : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ F k k ≠ 0
  have hli : LinearIndependent ℂ (fun k : S ↦ F.col k.1) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hfwd : ∀ n : ℕ, ∀ k : S, (k.1 : ℕ) < n → c k = 0 := fun n ↦ by
      induction n with
      | zero => intro k hk; omega
      | succ n ih =>
        intro k hk; by_cases hkn : (k.1 : ℕ) < n
        · exact ih k hkn
        · have hrow : (∑ j : S, c j • F.col j.1) k.1 = 0 := congrFun hc k.1
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hrow
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
              rcases lt_or_gt_of_ne (fun h ↦ hjk (Subtype.ext h)) with hlt | hgt
              · rw [ih j (by have : (j.1 : ℕ) < (k.1 : ℕ) := hlt; omega), zero_mul]
              · rw [hF_tri hgt, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ k) h), mul_eq_zero] at hrow
          exact hrow.resolve_right (Finset.mem_filter.mp k.2).2
    exact fun k ↦ hfwd K k k.1.isLt
  have hcard_le_Frank : S.card ≤ F.rank := by
    have h1 := (LinearIndependent.of_comp (LinearMap.range F.mulVecLin).subtype
      (v := fun k : S ↦ (⟨F.col k.1, ⟨Pi.single k.1 1, by ext; simp [Matrix.mulVec_single]⟩⟩ :
        LinearMap.range F.mulVecLin)) hli).fintype_card_le_finrank
    rwa [Fintype.card_coe] at h1
  have hFrank_eq : F.rank = (F * Fᴴ).rank := by
    rw [show F * Fᴴ = Fᴴᴴ * Fᴴ by rw [Matrix.conjTranspose_conjTranspose],
      Matrix.rank_conjTranspose_mul_self, Matrix.rank_conjTranspose]
  have hker_le : LinearMap.ker R_h.mulVecLin ≤ LinearMap.ker (F * Fᴴ).mulVecLin := fun x hx ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have hFF0 : (star x ⬝ᵥ ((F * Fᴴ) *ᵥ x)).re = 0 := by
      have hre0 : (star x ⬝ᵥ (R_h *ᵥ x)).re = 0 := by simp [hx]
      have hsub_nn := ((tbfFFConstraint_def R_h F).mp hFF).re_dotProduct_nonneg x
      have hFF_nn := (Matrix.posSemidef_self_mul_conjTranspose F).re_dotProduct_nonneg x
      simp only [RCLike.re_to_complex] at hsub_nn hFF_nn
      have hsplit : (star x ⬝ᵥ (R_h *ᵥ x)).re =
          (star x ⬝ᵥ ((R_h - F * Fᴴ) *ᵥ x)).re + (star x ⬝ᵥ ((F * Fᴴ) *ᵥ x)).re := by
        simp [Matrix.sub_mulVec, dotProduct_sub]
      linarith
    rw [show star x ⬝ᵥ ((F * Fᴴ) *ᵥ x) = star (Fᴴ *ᵥ x) ⬝ᵥ (Fᴴ *ᵥ x) by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose], re_star_dotProduct_self] at hFF0
    have hFHx : Fᴴ *ᵥ x = 0 := by
      ext i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hFF0 i (Finset.mem_univ i)))
    rw [← Matrix.mulVec_mulVec, hFHx, Matrix.mulVec_zero]
  have hFrank_le_R : (F * Fᴴ).rank ≤ R_h.rank := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (F * Fᴴ).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker R_h.mulVecLin
    have h3 := Submodule.finrank_mono hker_le
    change Module.finrank ℂ (LinearMap.range (F * Fᴴ).mulVecLin) ≤
      Module.finrank ℂ (LinearMap.range R_h.mulVecLin); omega
  exact hcard_le_Frank.trans (hFrank_eq ▸ hFrank_le_R)
/-- Concrete non-degenerate `M = K = 2` sanity witness for the reduced KKT system (`ZStar = 1`,
`φ = ![1 / 2, 1 / 2]`, `YStar = (1 / 2 : ℝ) • 1`, `dStar = ![1 / 2, 1 / 2]`, optimal value
`2 * Real.log 2`) together with the MIMO system `R_h = (3 : ℝ) • 1` (`dpcSumRatePrimalOpt R_h =
satoFullEqOpt R_h = 4 * Real.log 2`). -/
theorem theorem1_witness_fin_two :
    let u : Fin 2 → Fin 2 → ℂ := fun k ↦ Pi.single k 1
    let ZStar : Matrix (Fin 2) (Fin 2) ℂ := 1
    let φ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let R_h : Matrix (Fin 2) (Fin 2) ℂ := (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    theorem1KKT u ZStar φ ∧ theorem1Eta φ = 1 ∧
      theorem1YStar ZStar φ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      theorem1DStar φ = ![1 / 2, 1 / 2] ∧ satoReducedObj ZStar = 2 * Real.log 2 ∧
      R_h.PosDef ∧ dpcSumRatePrimalOpt R_h = 4 * Real.log 2 ∧
      satoFullEqOpt R_h = 4 * Real.log 2 := by
  intro u ZStar φ R_h
  have h1Z_inv : (1 + ZStar)⁻¹ = ((1 / 2 : ℝ) : ℂ) • (1 : Mat 2) := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ZStar] <;> norm_num)
  have hKKT : theorem1KKT u ZStar φ :=
    ⟨⟨Matrix.PosDef.one, fun k ↦ by fin_cases k <;> simp [u, ZStar]⟩,
      fun k ↦ by fin_cases k <;> norm_num [φ], by
        rw [inv_one, h1Z_inv]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [u, φ, Fin.sum_univ_two, Matrix.vecMulVec_apply, Complex.real_smul] <;> norm_num,
      fun k ↦ by fin_cases k <;> simp [u, ZStar, φ]⟩
  have hη : theorem1Eta φ = 1 := by simp [theorem1Eta_def, Fin.sum_univ_two, φ]; norm_num
  have hY : theorem1YStar ZStar φ = (1 / 2 : ℝ) • (1 : Mat 2) := by
    rw [theorem1YStar_def, hη, add_comm, h1Z_inv, ofReal_smul_mat]; norm_num
  have hd : theorem1DStar φ = ![1 / 2, 1 / 2] := by
    ext k; rw [theorem1DStar_apply, hη]; fin_cases k <;> simp [φ]
  have hobj : satoReducedObj ZStar = 2 * Real.log 2 := by
    rw [satoReducedObj_def, show (1 + ZStar).det.re = 4 by
        rw [show 1 + ZStar = (2 : ℂ) • (1 : Mat 2) by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ZStar] <;> norm_num,
          Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]; norm_num,
      Matrix.det_one, Complex.one_re, Real.log_one, sub_zero,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hRh_pd : R_h.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3)
  let D : SpectralDecomposition R_h :=
    { r := 2, U := 1, lam := fun _ ↦ 3, conjTranspose_U_mul_U := by simp,
      lam_pos := fun _ ↦ by norm_num,
      eq_mul := by ext i j; fin_cases i <;> fin_cases j <;> simp [R_h, Complex.real_smul] }
  have hD_vec (k : Fin 2) : D.userVec k = (Real.sqrt 3 : ℂ) • Pi.single k 1 := by
    ext j; rw [SpectralDecomposition.userVec_def, SpectralDecomposition.userMatrix_def]
    change star (((1 : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun _ : Fin 2 ↦ (Real.sqrt 3 : ℂ))) k j) = _
    fin_cases k <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨FStar, _, _, _, _, hFStar_feas, _, hopt_R_sato, _, hsum_R_sato⟩ :=
    exists_isGreatest_dpcSumRate D (by decide) fun k hk ↦ by
      have h0 := congrFun hk k; rw [hD_vec] at h0; fin_cases k <;> simp at h0
  let Z_cand : Mat 2 := ((1 / 3 : ℝ) : ℂ) • (1 : Mat 2)
  have hZ_cand_feas : satoReducedFeasible D.userVec Z_cand :=
    ⟨by change (((1 / 3 : ℝ) : ℂ) • (1 : Mat 2)).PosDef
        rw [ofReal_smul_mat]; exact Matrix.PosDef.one.smul (by norm_num), fun k ↦ by
      change (star (D.userVec k) ⬝ᵥ ((((1 / 3 : ℝ) : ℂ) • (1 : Mat 2)) *ᵥ D.userVec k)).re ≤ 1
      rw [hD_vec k, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, star_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal,
        show star (Pi.single (M := fun _ : Fin 2 ↦ ℂ) k 1) ⬝ᵥ Pi.single k 1 = 1 by
          fin_cases k <;> simp, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.ofReal_re, Real.mul_self_sqrt (by norm_num)]; norm_num⟩
  have hZ_cand_obj : satoReducedObj Z_cand = 4 * Real.log 2 := by
    rw [satoReducedObj_def, show (1 + Z_cand).det.re = 16 / 9 by
        rw [show 1 + Z_cand = ((4 / 3 : ℝ) : ℂ) • (1 : Mat 2) by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Z_cand] <;> norm_num,
          Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]; norm_num,
      show Z_cand.det.re = 1 / 9 by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]; norm_num,
      ← Real.log_div (by norm_num) (by norm_num),
      show (16 / 9 : ℝ) / (1 / 9) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  let F_cand : Mat 2 := (Real.sqrt 3 : ℂ) • (1 : Mat 2)
  have hF_cand_FF : tbfFFConstraint R_h F_cand := by
    rw [tbfFFConstraint_def, show R_h - F_cand * F_candᴴ = 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R_h, F_cand, Complex.real_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt]]; exact Matrix.PosSemidef.zero
  have hF_cand_sinr (k : Fin 2) : dpcSINR F_cand k = 3 := by
    rw [dpcSINR_def, Finset.sum_filter, Fin.sum_univ_two]; fin_cases k <;>
      simp [F_cand, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt]
  have hbdd : BddAbove {v : ℝ | ∃ F γ, dpcReformFeasible R_h F γ ∧ sumRate γ = v} :=
    ⟨4 * Real.log 2, fun _ ⟨F, γ, hfeas, h⟩ ↦ h ▸ hZ_cand_obj ▸ sumRate_le_satoReducedObj D
      hZ_cand_feas ((dpcReformFeasible_def _ _ _).mp hfeas).1
      (fun k ↦ (((dpcReformFeasible_def _ _ _).mp hfeas).2 k).1)
      (fun k ↦ (((dpcReformFeasible_def _ _ _).mp hfeas).2 k).2)⟩
  have hprim_val : dpcSumRatePrimalOpt R_h = 4 * Real.log 2 := le_antisymm
    (by rw [dpcReformFeasible_def] at hFStar_feas; rw [hopt_R_sato, ← hsum_R_sato, ← hZ_cand_obj]
        exact sumRate_le_satoReducedObj D hZ_cand_feas hFStar_feas.1 (fun k ↦ (hFStar_feas.2 k).1)
          (fun k ↦ (hFStar_feas.2 k).2))
    (by rw [dpcSumRatePrimalOpt_eq_sSup_dpcReformFeasible hRh_pd.posSemidef
          (fun k ↦ by fin_cases k <;> simp [R_h])]
        exact (le_csSup hbdd ⟨F_cand, dpcSINR F_cand,
          (dpcReformFeasible_iff_le_dpcSINR R_h F_cand (dpcSINR F_cand)).mpr ⟨hF_cand_FF, fun k ↦
            ⟨dpcSINR_nonneg F_cand k, le_rfl⟩⟩, rfl⟩).trans_eq' (by
          rw [sumRate_def, Fin.sum_univ_two, hF_cand_sinr 0, hF_cand_sinr 1,
            show (1 + (3 : ℝ)) = 2 ^ 2 by norm_num, Real.log_pow]; ring))
  exact ⟨hKKT, hη, hY, hd, hobj, hRh_pd, hprim_val,
    (satoFullOpt_eq_satoReducedOpt hRh_pd D).2.2.2.2.1.symm.trans hprim_val⟩
end GlobalOptimalityAndSato
end Papers.arxiv_2109_00779
end
