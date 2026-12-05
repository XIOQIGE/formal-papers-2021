module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Serkh, Vladimir Rokhlin, "A Provably
   Componentwise Backward Stable $O(n^2)$ QR Algorithm for the Diagonalization of Colleague
   Matrices", arXiv:2102.12186 (v1), https://arxiv.org/abs/2102.12186. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12186.SweepElimination
public import Papers.arxiv_2102_12186.SweepRotBack
import all Papers.arxiv_2102_12186.PlaneRotations
import all Papers.arxiv_2102_12186.SweepElimination
import all Papers.arxiv_2102_12186.SweepRotBack
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius
/-! Forward/multi-sweep error bounds (`thm_sweeperr`, `lem_backstab*`) and counterexamples. -/

public section
namespace Papers.arxiv_2102_12186
open Matrix
open scoped Matrix Matrix.Norms.Frobenius
private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
private abbrev Vec (m : ℕ) := Fin m → ℂ
private abbrev lp2 {m : ℕ} (v : Vec m) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v
private noncomputable abbrev uts {m : ℕ} := @upperTriangularSeminorm m
private abbrev UG (m : ℕ) := Matrix.unitaryGroup (Fin m) ℂ
private abbrev hfg {m : ℕ} := @hermitianFromGenerators m
private noncomputable abbrev sqn (m : ℕ) : ℝ := Real.sqrt m
private abbrev mlr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_right h hc
private abbrev mll {b c a : ℝ} (h : b ≤ c) (ha : 0 ≤ a) := mul_le_mul_of_nonneg_left h ha
private abbrev nnn {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg x
private abbrev ntu {m : ℕ} := @norm_toLp_unitary_mulVec (Fin m) _ _
private lemma u_ct {n : ℕ} {U : Mat n} (hU : U ∈ UG n) : Uᴴ ∈ UG n := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
private lemma u_mul_ct {n : ℕ} {U : Mat n} (hU : U ∈ UG n) : U * Uᴴ = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
private lemma u_conj_n {n : ℕ} {U : Mat n} (hU : U ∈ UG n) (X : Mat n) : ‖U * X * Uᴴ‖ = ‖X‖ := by
  rw [frobenius_norm_mul_unitary _ (u_ct hU), frobenius_norm_unitary_mul hU]
private lemma herm_conj {n : ℕ} {A : Mat n} (hA : A.IsHermitian) (U : Mat n) :
    (U * A * Uᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
    Matrix.mul_assoc]
private lemma hfg_upd {n : ℕ} (d d' : Vec n) (β : Fin (n - 1) → ℂ) (p q : Vec n) :
    hfg d' β p q = hfg d β p q + Matrix.diagonal (fun i ↦ d' i - d i) := by
  ext i j; rcases eq_or_ne i j with rfl | h <;>
    simp [hermitianFromGenerators_def, diagonal_apply_ne, Fin.val_ne_of_ne, *]
private lemma bwd_wit {n : ℕ} {A Ahat U : Mat n} {p p' q q' : Vec n} (hU : U ∈ UG n) :
    let δA := Uᴴ * (Ahat - U * A * Uᴴ) * U; let δp := Uᴴ *ᵥ (p' - U *ᵥ p)
    let δq := Uᴴ *ᵥ (q' - U *ᵥ q); Ahat = U * (A + δA) * Uᴴ ∧ p' = U *ᵥ (p + δp) ∧
    q' = U *ᵥ (q + δq) ∧ ‖δA‖ = ‖Ahat - U * A * Uᴴ‖ ∧ ‖lp2 δp‖ = ‖lp2 (p' - U *ᵥ p)‖ ∧
    ‖lp2 δq‖ = ‖lp2 (q' - U *ᵥ q)‖ := by
  have hUc := u_ct hU; have hUm := u_mul_ct hU
  refine ⟨?_, by rw [mulVec_add, mulVec_mulVec, hUm, one_mulVec]; abel,
    by rw [mulVec_add, mulVec_mulVec, hUm, one_mulVec]; abel,
    by rw [frobenius_norm_mul_unitary _ hU, frobenius_norm_unitary_mul hUc], ntu hUc _, ntu hUc _⟩
  rw [Matrix.mul_add, add_mul, show U * (Uᴴ * (Ahat - U * A * Uᴴ) * U) * Uᴴ = Ahat - U * A * Uᴴ by
    simp only [Matrix.mul_assoc, hUm, Matrix.mul_one]; rw [← Matrix.mul_assoc, hUm, Matrix.one_mul]]
  abel
/-! ### 1. Single full QR sweep (`qrSweep`, `qrSweepAhat`, and exact `u = 0` correctness) -/
/-- Rounding-error schedule for one full structured QR sweep (`algElim` + `algRotBack`). -/
@[ext] structure QRSweepRound (n : ℕ) where
  /-- Elimination sweep rounding parameters. -/ elim : ElimSweepRound n
  /-- Rotation-back sweep rounding parameters. -/ rotBack : RotBackSweepRound n
/-- Componentwise rounding bound `u`. -/ def QRSweepRound.BoundedBy {n : ℕ} (ρ : QRSweepRound n)
    (u : ℝ) : Prop := ρ.elim.BoundedBy u ∧ ρ.rotBack.BoundedBy u
/-- Zero rounding schedule. -/ def QRSweepRound.zero {n : ℕ} : QRSweepRound n := ⟨.zero, .zero⟩
/-- Uniform scalar rounding schedule. -/ def QRSweepRound.uniform {n : ℕ} (δ : ℝ) :
    QRSweepRound n := ⟨.uniform δ, .uniform δ⟩
@[simp] theorem QRSweepRound.boundedBy_zero {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (QRSweepRound.zero (n := n)).BoundedBy u :=
  ⟨ElimSweepRound.boundedBy_zero hu, RotBackSweepRound.boundedBy_zero hu⟩
theorem QRSweepRound.boundedBy_uniform {n : ℕ} {δ u : ℝ} (hδ : |δ| ≤ u) :
    (QRSweepRound.uniform (n := n) δ).BoundedBy u :=
  ⟨ElimSweepRound.boundedBy_uniform hδ, RotBackSweepRound.boundedBy_uniform hδ⟩
/-- Output tuple `(d, β, p, q, Qhat, Q)` of one full structured QR sweep. -/
@[ext] structure QRSweepOutput (n : ℕ) where
  /-- Computed diagonal. -/ d : Fin n → ℂ
  /-- Computed superdiagonal. -/ β : Fin (n - 1) → ℂ
  /-- Computed left rank-one vector. -/ p : Fin n → ℂ
  /-- Computed right rank-one vector. -/ q : Fin n → ℂ
  /-- Computed `2 × 2` rotations. -/ Qhat : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ
  /-- Exact `SU(2)` rotations from `algElim`. -/ Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ
/-- Single structured QR sweep: `algElim` followed by `algRotBack`. -/
@[expose] noncomputable def qrSweep {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (ρ : QRSweepRound n) : QRSweepOutput n :=
  let e := algElim d β p q ρ.elim; let r := algRotBack e.Qhat e.d e.γ e.p q ρ.rotBack
  ⟨r.d, r.β, e.p, r.q, e.Qhat, e.Q⟩
theorem qrSweep_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ)
    (ρ : QRSweepRound n) : qrSweep d β p q ρ = let e := algElim d β p q ρ.elim
      let r := algRotBack e.Qhat e.d e.γ e.p q ρ.rotBack; ⟨r.d, r.β, e.p, r.q, e.Qhat, e.Q⟩ := rfl
/-- Matrix `\hat{\underline{A}}` reconstructed from `qrSweep` outputs (`\label{ahatdef}`). -/
@[expose] def qrSweepAhat {n : ℕ} (out : QRSweepOutput n) : Matrix (Fin n) (Fin n) ℂ :=
  hermitianFromGenerators out.d out.β out.p out.q
theorem qrSweepAhat_def {n : ℕ} (out : QRSweepOutput n) :
    qrSweepAhat out = hermitianFromGenerators out.d out.β out.p out.q := rfl
@[simp] theorem diag_qrSweepAhat {n : ℕ} (out : QRSweepOutput n) :
    Matrix.diag (qrSweepAhat out) = out.d := diag_hermitianFromGenerators _ _ _ _
@[simp] theorem superdiag_qrSweepAhat {n : ℕ} (out : QRSweepOutput n) :
    superdiag (qrSweepAhat out) = out.β := superdiag_hermitianFromGenerators _ _ _ _
theorem isOffDiagHermitian_qrSweepAhat {n : ℕ} (out : QRSweepOutput n) :
    IsOffDiagHermitian (qrSweepAhat out) :=
  isOffDiagHermitian_iff.mpr fun _ _ h ↦ hermitianFromGenerators_apply_eq_star_of_ne _ _ _ _ h
theorem qrSweepAhat_add_rankOne_isLowerHessenberg {n : ℕ} (out : QRSweepOutput n) :
    (qrSweepAhat out + rankOne out.p out.q).IsLowerHessenberg :=
  hermitianFromGenerators_add_rankOne_isLowerHessenberg _ _ _ _
theorem qrSweep_Q_mem_specialUnitaryGroup {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (ρ : QRSweepRound n) (k : Fin (n - 1)) : (qrSweep d β p q ρ).Q k ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := algElim_Q_mem_specialUnitaryGroup d β p q ρ.elim k
theorem planeSweepProd_qrSweep_Q_mem_unitaryGroup {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (ρ : QRSweepRound n) : planeSweepProd (qrSweep d β p q ρ).Q ∈
      Matrix.unitaryGroup (Fin n) ℂ := planeSweepProd_mem_unitaryGroup fun k ↦
  specialUnitaryGroup_le_unitaryGroup (qrSweep_Q_mem_specialUnitaryGroup d β p q ρ k)
/-- Exact-arithmetic (`u = 0`) correctness of `qrSweep` on `(A, p, q) ∈ \mathcal{F}_n`. -/
theorem qrSweep_zero_correct {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg) :
    let out := qrSweep (Matrix.diag A) (superdiag A) p q QRSweepRound.zero
    let U := planeSweepProd out.Q; U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      qrSweepAhat out = U * A * Uᴴ ∧ out.p = U *ᵥ p ∧ out.q = U *ᵥ q ∧
      IsStructuredHessenberg (qrSweepAhat out) out.p out.q := by
  dsimp only; set out := qrSweep A.diag (superdiag A) p q .zero
  set e := algElim A.diag (superdiag A) p q .zero; set U := planeSweepProd e.Q
  obtain ⟨hQh, _, hL, hp, hd, hγ, _⟩ := algElim_zero_correct (IsHermitian.isOffDiagHermitian hA) hH
  have hAhat : qrSweepAhat out = U * A * Uᴴ := by
    change rotBackAhat e.p (algRotBack e.Qhat e.d e.γ e.p q .zero) = _; rw [hQh, hp, hd, hγ]
    exact rotBackAhat_algRotBack_zero_eq_of_isHermitian (by simpa [mul_add, mul_rankOne] using hL)
      e.Q (herm_conj hA U)
  have hq : out.q = U *ᵥ q :=
    by simpa [out, qrSweep, QRSweepRound.zero, hQh] using algRotBack_zero_q e.Q e.d e.γ e.p q
  refine ⟨planeSweepProd_qrSweep_Q_mem_unitaryGroup .., hAhat, hp, hq, ?_⟩
  rw [hAhat, show out.p = U *ᵥ p from hp, hq]; exact isStructuredHessenberg_planeSweepProd e.Q hA hL
/-! ### 2. Hermitian/skew-diagonal splitting, Theorem 4.3 (`thm_sweeperr`), and Lemma 4.4 -/
section Splitting
variable {n : ℕ}
/-- Hermitian part `(1 / 2) • (X + Xᴴ)`. -/ @[expose] noncomputable def hermPart
    (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (X + Xᴴ)
/-- Skew-Hermitian part `(1 / 2) • (X - Xᴴ)`. -/ @[expose] noncomputable def skewDiagPart
    (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (X - Xᴴ)
theorem hermPart_def (X : Matrix (Fin n) (Fin n) ℂ) : hermPart X = (1 / 2 : ℂ) • (X + Xᴴ) := rfl
theorem skewDiagPart_def (X : Matrix (Fin n) (Fin n) ℂ) :
    skewDiagPart X = (1 / 2 : ℂ) • (X - Xᴴ) := rfl
theorem hermPart_add_skewDiagPart (X : Matrix (Fin n) (Fin n) ℂ) :
    hermPart X + skewDiagPart X = X := by ext i j; simp [hermPart, skewDiagPart]; ring
theorem isHermitian_hermPart (X : Matrix (Fin n) (Fin n) ℂ) : (hermPart X).IsHermitian := by
  ext i j; simp [hermPart, conjTranspose_apply]; ring
@[simp] theorem skewDiagPart_eq_zero_of_isHermitian {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) : skewDiagPart X = 0 := by rw [skewDiagPart, hX.eq, sub_self, smul_zero]
@[simp] theorem hermPart_eq_self_of_isHermitian {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) : hermPart X = X := by
  simpa [skewDiagPart_eq_zero_of_isHermitian hX] using hermPart_add_skewDiagPart X
theorem frobenius_norm_skewDiagPart_le (X : Matrix (Fin n) (Fin n) ℂ) : ‖skewDiagPart X‖ ≤ ‖X‖ := by
  rw [skewDiagPart, norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  linarith [(norm_sub_le X Xᴴ).trans_eq (by rw [frobenius_norm_conjTranspose])]
theorem skewDiagPart_eq_diagonal {X : Matrix (Fin n) (Fin n) ℂ} (hX : IsOffDiagHermitian X) :
    skewDiagPart X = Matrix.diagonal (fun i ↦ ((X i i).im : ℂ) * Complex.I) := by
  ext i j; rw [skewDiagPart, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply]
  rcases eq_or_ne i j with rfl | hne; · rw [diagonal_apply_eq]; apply Complex.ext <;> simp; ring
  rw [diagonal_apply_ne _ hne, isOffDiagHermitian_iff.mp hX i j hne, sub_self, smul_zero]
theorem sq_frobenius_norm_skewDiagPart {X : Matrix (Fin n) (Fin n) ℂ} (hX : IsOffDiagHermitian X) :
    ‖skewDiagPart X‖ ^ 2 = ∑ i : Fin n, (X i i).im ^ 2 := by
  rw [skewDiagPart_eq_diagonal hX, frobenius_norm_sq_eq_sum_normSq]; refine Finset.sum_congr rfl ?_
  intro i _; rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [diagonal_apply_ne _ h.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h), diagonal_apply_eq]; simp [Complex.normSq_mul, sq]
private lemma u_row_sq {U : Mat n} (hU : U ∈ UG n) (i : Fin n) : ∑ r : Fin n, ‖U i r‖ ^ 2 = 1 := by
  simpa [Matrix.mul_apply, conjTranspose_apply, Complex.sq_norm, Complex.normSq_apply] using
    congrArg Complex.re (congrFun (congrFun (u_mul_ct hU) i) i)
/-- Doubly-stochastic unitary contraction on imaginary diagonal matrices. -/
theorem sum_im_sq_unitary_conj_diagonal_le {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (y : Fin n → ℝ) :
    let D := Matrix.diagonal (fun r : Fin n ↦ (y r : ℂ) * Complex.I)
    ∑ i : Fin n, ((U * D * Uᴴ) i i).im ^ 2 ≤ ∑ r : Fin n, y r ^ 2 := by
  intro D; have him (i : Fin n) : ((U * D * Uᴴ) i i).im = ∑ r : Fin n, ‖U i r‖ ^ 2 * y r := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Complex.im_sum]; refine Finset.sum_congr rfl fun r _ ↦
      by dsimp only [D]; rw [diagonal_mul, conjTranspose_apply]; simp [Complex.sq_norm,
        Complex.normSq_apply]; ring
  have hcs (i : Fin n) : ((U * D * Uᴴ) i i).im ^ 2 ≤ ∑ r : Fin n, ‖U i r‖ ^ 2 * y r ^ 2 := by
    rw [him i]; simpa [← mul_assoc, ← sq, mul_pow, u_row_sq hU i] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ ‖U i r‖) (fun r ↦ ‖U i r‖ * y r)
  refine (Finset.sum_le_sum fun i _ ↦ hcs i).trans_eq ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.sum_mul, show ∑ i : Fin n, ‖U i r‖ ^ 2
    = 1 by simpa [conjTranspose_apply] using u_row_sq (u_ct hU) r, one_mul]
end Splitting
private noncomputable abbrev sdp {m : ℕ} := @skewDiagPart m
/-- Forward upper-triangular and vector error bounds for `qrSweep` under `IsOffDiagHermitian A`. -/
theorem thm_sweeperr_offDiag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsOffDiagHermitian A)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg) {u : ℝ} (hu0 : 0 ≤ u)
    (hun : 8192 * ((n : ℝ) + 1) ^ 2 * u ≤ 1) {ρ : QRSweepRound n} (hρ : ρ.BoundedBy u) :
    let out := qrSweep (Matrix.diag A) (superdiag A) p q ρ; let U := planeSweepProd out.Q
    (∀ k, out.Q k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧ U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      upperTriangularSeminorm (qrSweepAhat out - U * A * Uᴴ) ≤ 16832 * (n : ℝ) ^ 2 * ‖A‖ * u ∧
      ‖WithLp.toLp 2 (out.p - U *ᵥ p)‖ ≤ 4096 * (n : ℝ) * ‖WithLp.toLp 2 p‖ * u ∧
      ‖WithLp.toLp 2 (out.q - U *ᵥ q)‖ ≤ 378 * (n : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  dsimp only; have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hun_e : 4096 * ((n : ℝ) + 1) ^ 2 * u ≤ 1 :=
    by nlinarith [show 0 ≤ ((n : ℝ) + 1) ^ 2 * u by positivity]
  have hun_r : 480 * (1 + (8 : ℝ)) * ((n : ℝ) + 1) * u ≤ 1 := by
    nlinarith [mlr (show 4320 * ((n : ℝ) + 1) ≤ 8192 * ((n : ℝ) + 1) ^ 2 by nlinarith) hu0]
  obtain ⟨hQ, hQe, hBe, hpe⟩ := lem_elim_offDiag hA hH hu0 hun_e hρ.1
  set e := algElim A.diag (superdiag A) p q ρ.elim; set U := planeSweepProd e.Q
  have hQu := fun k ↦ specialUnitaryGroup_le_unitaryGroup (hQ k)
  have hU : U ∈ UG n := planeSweepProd_mem_unitaryGroup hQu; set B := elimBhat e q
  have hB_norm : upperHessenbergSeminorm B ≤ 2 * ‖A‖ := by
    have htri := upperHessenbergSeminorm_add_le (U * A) (B - U * A); rw [add_sub_cancel] at htri
    have hUA := (upperHessenbergSeminorm_le_frobenius (U * A)).trans_eq
      (frobenius_norm_unitary_mul hU A)
    have hns : 8192 * (n : ℝ) ^ 2 * u ≤ 1 :=
      by nlinarith [mlr (show (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 by nlinarith) hu0]
    have hBe' : upperHessenbergSeminorm (B - U * A) ≤ ‖A‖ :=
      hBe.trans (by nlinarith [mlr hns (nnn A)])
    linarith
  obtain ⟨hrot, hqe⟩ := lem_rotback_approx
    (upperHessenbergFromTriGenerators_add_rankOne_isLowerTriangular e.d e.γ e.p q) hQ (cQ := 8)
    (by norm_num) hu0 hun_r hQe hρ.2
  rw [diag_upperHessenbergFromTriGenerators, subdiag_upperHessenbergFromTriGenerators] at hrot hqe
  change uts (rotBackAhat e.p (algRotBack e.Qhat e.d e.γ e.p q ρ.rotBack) - B * Uᴴ) ≤
    480 * (1 + 8) * (n : ℝ) * upperHessenbergSeminorm B * u at hrot
  set r := algRotBack e.Qhat e.d e.γ e.p q ρ.rotBack
  have hrot' : uts (rotBackAhat e.p r - B * Uᴴ) ≤ 8640 * (n : ℝ) * ‖A‖ * u :=
    hrot.trans (by nlinarith [mlr hB_norm (show 0 ≤ (n : ℝ) * u by positivity)])
  have hBUT := (lem_hesstri_norm_le hQu (B - U * A)).trans hBe
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have htot : uts (rotBackAhat e.p r - U * A * Uᴴ) ≤ 16832 * (n : ℝ) ^ 2 * ‖A‖ * u := by
    rw [show rotBackAhat e.p r - U * A * Uᴴ = (rotBackAhat e.p r - B * Uᴴ) + (B - U * A) * Uᴴ by
      rw [sub_mul]; abel]
    exact (upperTriangularSeminorm_add_le _ _).trans
      (by nlinarith [mlr hnsq (mul_nonneg (nnn A) hu0)])
  exact ⟨hQ, hU, htot, hpe, hqe.trans_eq (by ring)⟩
/-- Theorem 4.3 (`\label{thm:sweeperr}`): forward error bounds for one full structured QR sweep. -/
theorem thm_sweeperr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg) {u : ℝ} (hu0 : 0 ≤ u)
    (hun : 8192 * ((n : ℝ) + 1) ^ 2 * u ≤ 1) {ρ : QRSweepRound n} (hρ : ρ.BoundedBy u) :
    let out := qrSweep (Matrix.diag A) (superdiag A) p q ρ; let U := planeSweepProd out.Q
    (∀ k, out.Q k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧ U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      ‖qrSweepAhat out - U * A * Uᴴ‖ ≤ 32768 * (n : ℝ) ^ 2 * ‖A‖ * u ∧
      ‖WithLp.toLp 2 (out.p - U *ᵥ p)‖ ≤ 4096 * (n : ℝ) * ‖WithLp.toLp 2 p‖ * u ∧
      ‖WithLp.toLp 2 (out.q - U *ᵥ q)‖ ≤ 512 * (n : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  dsimp only; obtain ⟨hQ, hU, hT, hp, hq⟩ :=
    thm_sweeperr_offDiag (IsHermitian.isOffDiagHermitian hA) hH hu0 hun hρ
  set out := qrSweep A.diag (superdiag A) p q ρ; set U := planeSweepProd out.Q
  have hsym : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) →
      (qrSweepAhat out - U * A * Uᴴ) i j = star ((qrSweepAhat out - U * A * Uᴴ) j i) :=
    fun i j hij ↦ by
      have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
      simp [isOffDiagHermitian_iff.mp (isOffDiagHermitian_qrSweepAhat out) i j hne,
        isOffDiagHermitian_iff.mp (IsHermitian.isOffDiagHermitian (herm_conj hA U)) i j hne]
  have hs2 : Real.sqrt 2 * 16832 ≤ 32768 :=
    by nlinarith [Real.sqrt_le_iff.mpr (show 0 ≤ (3 / 2 : ℝ) ∧ 2 ≤ (3 / 2) ^ 2 by norm_num)]
  refine ⟨hQ, hU, ?_, hp, hq.trans (by linarith [show 0 ≤ (n : ℝ) * ‖lp2 q‖ * u by positivity])⟩
  nlinarith [mll hT (Real.sqrt_nonneg 2), frobenius_norm_le_sqrt_two_mul_upperTriangularSeminorm
    hsym, mlr hs2 (show 0 ≤ (n : ℝ) ^ 2 * ‖A‖ * u by positivity)]
/-- Lemma 4.4 (`\label{lem:backstab1}`): backward stability of a single structured QR sweep. -/
theorem lem_backstab1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg) {u : ℝ} (hu0 : 0 ≤ u)
    (hun : 8192 * ((n : ℝ) + 1) ^ 2 * u ≤ 1) {ρ : QRSweepRound n} (hρ : ρ.BoundedBy u) :
    let out := qrSweep (Matrix.diag A) (superdiag A) p q ρ
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (δA : Matrix (Fin n) (Fin n) ℂ) (δp δq : Fin n → ℂ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ qrSweepAhat out = U * (A + δA) * Uᴴ ∧
      out.p = U *ᵥ (p + δp) ∧ out.q = U *ᵥ (q + δq) ∧ ‖δA‖ ≤ 32768 * (n : ℝ) ^ 2 * ‖A‖ * u ∧
      ‖WithLp.toLp 2 δp‖ ≤ 4096 * (n : ℝ) * ‖WithLp.toLp 2 p‖ * u ∧
      ‖WithLp.toLp 2 δq‖ ≤ 512 * (n : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  dsimp only; obtain ⟨_, hU, hAe, hpe, hqe⟩ := thm_sweeperr hA hH hu0 hun hρ
  set out := qrSweep A.diag (superdiag A) p q ρ; obtain ⟨hwA, hwp, hwq, hnA, hnp, hnq⟩ :=
    bwd_wit (A := A) (Ahat := qrSweepAhat out) (p := p) (p' := out.p) (q := q) (q' := out.q) hU
  exact ⟨_, _, _, _, hU, hwA, hwp, hwq, hnA.trans_le hAe, hnp.trans_le hpe, hnq.trans_le hqe⟩
/-! ### 3. Erratum counterexample for swapped strictly lower indices in `\label{ahatdef}` -/
/-- Literal printed reconstruction in `\label{ahatdef}` (`manuscript.tex`, line 2712), with
`-q j * star (p i)` instead of `-q i * star (p j)` on `(j : ℕ) + 1 < (i : ℕ)`. -/
def swappedAhat {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun (i j : Fin n) ↦
  if (i : ℕ) + 1 < (j : ℕ) then -p i * star (q j)
  else if h : (i : ℕ) + 1 = (j : ℕ) then β ⟨i.1, by omega⟩ else if (i : ℕ) = (j : ℕ) then d i
  else if h : (j : ℕ) + 1 = (i : ℕ) then star (β ⟨j.1, by omega⟩) else -q j * star (p i)
private lemma u2_rows {Q : Mat 2} (hQ : Q ∈ UG 2) : Q 0 0 * star (Q 0 0) + Q 0 1 * star (Q 0 1) =
    1 ∧ Q 1 0 * star (Q 1 0) + Q 1 1 * star (Q 1 1) = 1 ∧
    Q 0 0 * star (Q 1 0) + Q 0 1 * star (Q 1 1) = 0 := by
  have hm := fun i j ↦ congrFun (congrFun (u_mul_ct hQ) i) j
  refine ⟨?_, ?_, ?_⟩ <;> [simpa [Matrix.mul_apply, Fin.sum_univ_two] using hm 0 0;
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hm 1 1;
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hm 0 1]
/-- Counterexample on the $3 \times 3$ Chebyshev colleague matrix of $T_3 + T_2 + T_0$: at `u = 0`,
`swappedAhat` differs from `U * A * Uᴴ` at `(2, 0)`. -/
theorem counterexample_ahatdef_swapped_lower :
    ∃ (c : Fin 3 → ℂ), let A := Matrix.colleagueJacobi ℂ 3; let p : Fin 3 → ℂ := Pi.single 2 1
      let q := Matrix.colleagueVec c; let out := qrSweep (Matrix.diag A) (superdiag A) p q .zero
      let U := planeSweepProd out.Q; A.IsHermitian ∧ (A + rankOne p q).IsLowerHessenberg ∧
        swappedAhat out.d out.β out.p out.q ≠ U * A * Uᴴ ∧
        ∀ C : ℝ, ¬(‖swappedAhat out.d out.β out.p out.q - U * A * Uᴴ‖ ≤ C * ‖A‖ * 0) := by
  refine ⟨![1, 0, 1], ?_⟩; dsimp only; set A := Matrix.colleagueJacobi ℂ 3
  set c : Fin 3 → ℂ := ![1, 0, 1]; let p : Fin 3 → ℂ := Pi.single 2 1; set q := colleagueVec c
  obtain ⟨hcolA, hcolH⟩ :=
    isStructuredHessenberg_iff.mp (isStructuredHessenberg_colleague (by decide : 0 < 3) c)
  obtain ⟨_, hAhat_eq, hp_eq, hq_eq, _⟩ := qrSweep_zero_correct hcolA hcolH
  obtain ⟨_, hQsu, hL, _, _, _, _⟩ :=
    algElim_zero_correct (IsHermitian.isOffDiagHermitian hcolA) hcolH
  set out := qrSweep A.diag (superdiag A) p q .zero; set U := planeSweepProd out.Q
  change qrSweepAhat out = U * A * Uᴴ at hAhat_eq; change out.p = U *ᵥ p at hp_eq
  change out.q = U *ᵥ q at hq_eq; set Q0 := out.Q 0; set Q1 := out.Q 1; set M := A + rankOne p q
  change (planeSweepProd out.Q * M).IsLowerTriangular at hL
  have hQ0 : Q0 ∈ UG 2 := specialUnitaryGroup_le_unitaryGroup (hQsu 0)
  have hQ1 : Q1 ∈ UG 2 := specialUnitaryGroup_le_unitaryGroup (hQsu 1)
  set E0 := planeEmbed (n := 3) 0 Q0; set E1 := planeEmbed (n := 3) 1 Q1
  have hU_eq : U = E0 * E1 := by simp [U, E0, E1, Q0, Q1, planeSweepProd_def, List.ofFn_succ]
  have ⟨hA01, hA12, hA21, hA02⟩ : A 0 1 = 1 / (Real.sqrt 2 : ℂ) ∧ A 1 2 = 1 / 2 ∧ A 2 1 = 1 / 2 ∧
      A 0 2 = 0 := by dsimp [A]; simp [colleagueJacobi_def]
  have ⟨hq0, hq1, hq2⟩ : q 0 = -1 / (Real.sqrt 2 : ℂ) ∧ q 1 = 0 ∧ q 2 = -1 / 2 :=
    ⟨by simp [q, c], by simpa [q, c] using colleagueVec_apply_succ c 0,
      by simpa [q, c] using colleagueVec_apply_succ c 1⟩
  have hq_out0 : out.q 0 = 0 := by
    have hM1 : ∀ i : Fin 3, M i 1 = -q i := fun i ↦ by fin_cases i <;>
      simp [M, p, A, rankOne_apply, hA01, hA21, colleagueJacobi_apply_diag, hq0, hq1, hq2] <;> ring
    have h01 := hL (show OrderDual.toDual 1 < OrderDual.toDual 0 by decide)
    rw [Matrix.mul_apply, show ∑ k : Fin 3, U 0 k * M k 1 = -((U *ᵥ q) 0) by
      simp [mulVec, dotProduct, hM1, ← Finset.sum_neg_distrib], ← hq_eq, neg_eq_zero] at h01
    exact h01
  have hQ1_eq : Q1 0 0 = Q1 0 1 := by
    have hE0_ct : E0ᴴ * E0 = 1 := by
      have hE0u : E0 ∈ UG 3 := planeEmbed_mem_unitaryGroup 0 hQ0
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hE0u
    have hE1M : (E1 * M) 1 2 = 0 := by
      rw [show E1 * M = E0ᴴ * (U * M) by rw [hU_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hE0_ct, Matrix.one_mul], Matrix.mul_apply, Fin.sum_univ_three,
        (hL (show OrderDual.toDual 2 < OrderDual.toDual 0 by decide) : (U * M) 0 2 = 0),
        (hL (show OrderDual.toDual 2 < OrderDual.toDual 1 by decide) : (U * M) 1 2 = 0)]
      simp [E0, planeEmbed_def, conjTranspose_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_three] at hE1M; simp [E1, planeEmbed_def, M, p,
      rankOne_apply, hA02, hA12, A, colleagueJacobi_apply_diag, hq2] at hE1M
    linear_combination 2 * hE1M
  obtain ⟨h10, h11, h1o⟩ := u2_rows hQ1
  have hQ1_01 : Q1 0 1 ≠ 0 := fun h0 ↦ by rw [hQ1_eq, h0] at h10; norm_num at h10
  have hQ1_11 : Q1 1 1 ≠ 0 := fun h0 ↦ by
    rw [hQ1_eq, h0, star_zero, mul_zero, add_zero, mul_eq_zero] at h1o
    rw [star_eq_zero.mp (h1o.resolve_left hQ1_01), h0] at h11; norm_num at h11
  have hQ0_01 : Q0 0 1 ≠ 0 := fun h0 ↦ by
    have hq0e : out.q 0 = Q0 0 0 * (-1 / (Real.sqrt 2 : ℂ)) + Q0 0 1 * (Q1 0 1 * (-1 / 2)) := by
      rw [hq_eq, hU_eq, ← mulVec_mulVec]; simp [E0, E1, planeEmbed_def, mulVec, dotProduct,
        Fin.sum_univ_three, hq0, hq1, hq2]
    rw [hq_out0, h0, zero_mul, add_zero] at hq0e; have hr0 := (u2_rows hQ0).1
    rw [(mul_eq_zero.mp hq0e.symm).resolve_right (div_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))), h0] at hr0
    norm_num at hr0
  have hq2' : out.q 2 ≠ 0 := by rw [hq_eq, hU_eq, ← mulVec_mulVec]; simp [E0, E1, planeEmbed_def,
    mulVec, dotProduct, Fin.sum_univ_three, hq1, hq2, hQ1_11]
  have hp0' : out.p 0 ≠ 0 := by rw [hp_eq, hU_eq, ← mulVec_mulVec]; simp [E0, E1, planeEmbed_def,
    p, mulVec, dotProduct, Fin.sum_univ_three, hQ0_01, hQ1_01]
  have hne : swappedAhat out.d out.β out.p out.q ≠ U * A * Uᴴ := fun heq ↦ by
    have h20 := congrFun (congrFun (heq.trans hAhat_eq.symm) 2) 0
    rw [show swappedAhat out.d out.β out.p out.q 2 0 = 0 by simp [swappedAhat, hq_out0],
      qrSweepAhat_def, hermitianFromGenerators_apply_of_succ_lt _ _ _ _ (by decide)] at h20
    exact mul_ne_zero (neg_ne_zero.mpr hq2') (star_ne_zero.mpr hp0') h20.symm
  exact ⟨hcolA, hcolH, hne, fun C hle ↦ by linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne), hle]⟩
/-! ### 4. Shifted and unshifted multi-sweep backward stability (`lem_backstabiter`) -/
/-- Rounding-error schedule for one shifted QR sweep step in Algorithm 4. -/
@[ext] structure ShiftedQRSweepStepRound (n : ℕ) where
  /-- Shift sum rounding. -/ addMu : ComplexAddRound
  /-- Diagonal shift subtraction rounding. -/ subD : Fin n → ComplexSubRound
  /-- Full QR sweep rounding. -/ sweep : QRSweepRound n
/-- Componentwise rounding bound `u`. -/ def ShiftedQRSweepStepRound.BoundedBy {n : ℕ}
    (ρ : ShiftedQRSweepStepRound n) (u : ℝ) : Prop :=
  ρ.addMu.BoundedBy u ∧ (∀ i, (ρ.subD i).BoundedBy u) ∧ ρ.sweep.BoundedBy u
/-- Zero step rounding schedule. -/ def ShiftedQRSweepStepRound.zero {n : ℕ} :
    ShiftedQRSweepStepRound n := ⟨.zero, fun _ ↦ .zero, .zero⟩
/-- Uniform scalar step rounding schedule. -/ def ShiftedQRSweepStepRound.uniform {n : ℕ}
    (δ : ℝ) : ShiftedQRSweepStepRound n := ⟨.uniform δ, fun _ ↦ .uniform δ, .uniform δ⟩
@[simp] theorem ShiftedQRSweepStepRound.boundedBy_zero {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (ShiftedQRSweepStepRound.zero (n := n)).BoundedBy u := ⟨ComplexAddRound.boundedBy_zero hu,
  fun _ ↦ ComplexSubRound.boundedBy_zero hu, QRSweepRound.boundedBy_zero hu⟩
theorem ShiftedQRSweepStepRound.boundedBy_uniform {n : ℕ} {δ u : ℝ} (hδ : |δ| ≤ u) :
    (ShiftedQRSweepStepRound.uniform (n := n) δ).BoundedBy u := ⟨ComplexAddRound.boundedBy_uniform
  hδ, fun _ ↦ ComplexSubRound.boundedBy_uniform hδ, QRSweepRound.boundedBy_uniform hδ⟩
/-- Generator and shift-accumulator state `(d, β, p, q, μSum)`. -/
@[ext] structure QRMultiState (n : ℕ) where
  /-- Shifted diagonal. -/ d : Fin n → ℂ
  /-- Superdiagonal. -/ β : Fin (n - 1) → ℂ
  /-- Left rank-one vector. -/ p : Fin n → ℂ
  /-- Right rank-one vector. -/ q : Fin n → ℂ
  /-- Accumulated shift. -/ μSum : ℂ
/-- Final generator tuple `(d, β, p, q)` after `k` QR sweeps. -/
@[ext] structure QRMultiOutput (n : ℕ) where
  /-- Final diagonal. -/ d : Fin n → ℂ
  /-- Final superdiagonal. -/ β : Fin (n - 1) → ℂ
  /-- Final left rank-one vector. -/ p : Fin n → ℂ
  /-- Final right rank-one vector. -/ q : Fin n → ℂ
/-- One shifted QR iteration: updates `μSum`, shifts `d` by `-μ`, and runs `qrSweep`. -/
@[expose] noncomputable def qrShiftedStep {n : ℕ} (μ : ℂ) (ρ : ShiftedQRSweepStepRound n)
    (st : QRMultiState n) : QRMultiState n × Matrix (Fin n) (Fin n) ℂ :=
  let out := qrSweep (fun i ↦ flCSub (st.d i) μ (ρ.subD i)) st.β st.p st.q ρ.sweep
  (⟨out.d, out.β, out.p, out.q, flCAdd st.μSum μ ρ.addMu⟩, planeSweepProd out.Q)
@[simp] theorem qrShiftedStep_zero {n : ℕ} (μ : ℂ) (st : QRMultiState n) :
    qrShiftedStep μ .zero st = let out := qrSweep (fun i ↦ st.d i - μ) st.β st.p st.q .zero
      (⟨out.d, out.β, out.p, out.q, st.μSum + μ⟩, planeSweepProd out.Q) := by
  simp [qrShiftedStep, ShiftedQRSweepStepRound.zero]
/-- State and cumulative exact unitary `U^{(t)} ⋯ U^{(1)}` after `t ≤ k` shifted QR iterations. -/
@[expose] noncomputable def qrShiftedStateAt {n k : ℕ} (μs : Fin k → ℂ)
    (ρs : Fin k → ShiftedQRSweepStepRound n) (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : ∀ t : ℕ, t ≤ k → QRMultiState n × Matrix (Fin n) (Fin n) ℂ
  | 0, _ => (⟨d, β, p, q, 0⟩, 1)
  | t + 1, ht => let prev := qrShiftedStateAt μs ρs d β p q t (Nat.le_of_succ_le ht)
      let step := qrShiftedStep (μs ⟨t, ht⟩) (ρs ⟨t, ht⟩) prev.1; (step.1, step.2 * prev.2)
@[simp] theorem qrShiftedStateAt_zero {n k : ℕ} (μs : Fin k → ℂ)
    (ρs : Fin k → ShiftedQRSweepStepRound n) (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ)
    (h0 : 0 ≤ k) : qrShiftedStateAt μs ρs d β p q 0 h0 = (⟨d, β, p, q, 0⟩, 1) := rfl
theorem qrShiftedStateAt_succ {n k : ℕ} (μs : Fin k → ℂ) (ρs : Fin k → ShiftedQRSweepStepRound n)
    (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) (t : ℕ) (ht : t + 1 ≤ k) :
    qrShiftedStateAt μs ρs d β p q (t + 1) ht =
      let prev := qrShiftedStateAt μs ρs d β p q t (Nat.le_of_succ_le ht)
      let step := qrShiftedStep (μs ⟨t, ht⟩) (ρs ⟨t, ht⟩) prev.1; (step.1, step.2 * prev.2) := rfl
/-- Full `k`-sweep shifted QR block: executes `k` shifted sweeps and adds `μSum` back to `d`. -/
@[expose] noncomputable def qrShiftedMultiRun {n : ℕ} (k : ℕ) (μs : Fin k → ℂ)
    (ρs : Fin k → ShiftedQRSweepStepRound n) (ρFinal : Fin n → ComplexAddRound)
    (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) : QRMultiOutput n :=
  let st := (qrShiftedStateAt μs ρs d β p q k le_rfl).1
  ⟨fun i ↦ flCAdd (st.d i) st.μSum (ρFinal i), st.β, st.p, st.q⟩
/-- Pure unshifted `k`-sweep QR runner iterating `qrSweep` `k` times (`\label{lem:backstabiter}`).
-/ @[expose] noncomputable def qrMultiSweep {n : ℕ} : ∀ (k : ℕ), (Fin k → QRSweepRound n) →
    (Fin n → ℂ) → (Fin (n - 1) → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) → QRMultiOutput n
  | 0, _, d, β, p, q => ⟨d, β, p, q⟩
  | k + 1, ρs, d, β, p, q => let prev := qrMultiSweep k (fun t ↦ ρs t.castSucc) d β p q
      let out := qrSweep prev.d prev.β prev.p prev.q (ρs (Fin.last k)); ⟨out.d, out.β, out.p, out.q⟩
private lemma qrShiftedStateAt_unshifted {n : ℕ} : ∀ (k : ℕ) (ρs : Fin k → QRSweepRound n)
    (d : Vec n) (β : Fin (n - 1) → ℂ) (p q : Vec n),
    let st := (qrShiftedStateAt (0 : Fin k → ℂ) (fun t ↦ ⟨.zero, fun _ ↦ .zero, ρs t⟩)
      d β p q k le_rfl).1; let m := qrMultiSweep k ρs d β p q; st = ⟨m.d, m.β, m.p, m.q, 0⟩
  | 0, _, _, _, _, _ => rfl
  | k + 1, ρs, d, β, p, q => by
    have hc : ∀ (t : ℕ) (ht : t ≤ k), qrShiftedStateAt (0 : Fin (k + 1) → ℂ)
        (fun j ↦ ⟨.zero, fun _ ↦ .zero, ρs j⟩) d β p q t (Nat.le_succ_of_le ht) =
        qrShiftedStateAt (0 : Fin k → ℂ) (fun j ↦ ⟨.zero, fun _ ↦ .zero, ρs j.castSucc⟩)
          d β p q t ht := fun t ht ↦ by induction t with | zero => rfl | succ t ih =>
      simp only [qrShiftedStateAt_succ, ih (Nat.le_of_succ_le ht)]; rfl
    have ih := qrShiftedStateAt_unshifted k (fun j ↦ ρs j.castSucc) d β p q
    dsimp only at ih ⊢; rw [qrShiftedStateAt_succ, hc k le_rfl]; dsimp only; rw [ih]
    simp [qrShiftedStep, qrMultiSweep, Fin.last]
/-- `qrMultiSweep` is the `μ = 0` specialization of `qrShiftedMultiRun`. -/
theorem qrMultiSweep_eq_qrShiftedMultiRun {n : ℕ} (k : ℕ) (ρs : Fin k → QRSweepRound n)
    (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    qrMultiSweep k ρs d β p q = qrShiftedMultiRun k 0
      (fun t ↦ ⟨ComplexAddRound.zero, fun _ ↦ ComplexSubRound.zero, ρs t⟩)
      (fun _ ↦ ComplexAddRound.zero) d β p q := by
  have h := qrShiftedStateAt_unshifted k ρs d β p q; dsimp only at h; simp [qrShiftedMultiRun, h]
section MultiSweepHelpers
variable {n : ℕ}
private def stateMat (st : QRMultiState n) : Mat n := hfg st.d st.β st.p st.q + st.μSum • 1
private lemma isOffDiagHermitian_stateMat (st : QRMultiState n) :
    IsOffDiagHermitian (stateMat st) := isOffDiagHermitian_iff.mpr fun i j h ↦ by
  simp [stateMat, h, h.symm, hermitianFromGenerators_apply_eq_star_of_ne _ _ _ _ h]
private lemma frob_diag_le_lin (v : Vec n) (X : Mat n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : ∀ i : Fin n, ‖v i‖ ≤ a * ‖X i i‖ + b) : ‖Matrix.diagonal v‖ ≤ a * ‖X‖ + sqn n * b := by
  let xL : EuclideanSpace ℝ (Fin n) := .toLp 2 (fun i ↦ a * ‖X i i‖)
  let bL : EuclideanSpace ℝ (Fin n) := .toLp 2 (fun _ ↦ b)
  have hdsq : ‖Matrix.diagonal v‖ ^ 2 ≤ ‖xL + bL‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_normSq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [diagonal_apply_ne _ h.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h), diagonal_apply_eq, Complex.normSq_eq_norm_sq]
    simpa [xL, bL] using (sq_le_sq₀ (nnn _) (by positivity)).mpr (hv i)
  have hxL : ‖xL‖ ≤ a * ‖X‖ := by
    rw [← sq_le_sq₀ (nnn _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
      frobenius_norm_sq_eq_sum_normSq]; simp only [xL, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Finset.mul_sum]; refine mll (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg a)
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (X i j)) (Finset.mem_univ i)
  have hbL : ‖bL‖ = sqn n * b := by rw [← sq_eq_sq₀ (nnn _) (by positivity),
    EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; simp [bL]
  exact ((sq_le_sq₀ (nnn _) (nnn _)).mp hdsq).trans ((norm_add_le xL bL).trans (by linarith))
private lemma frob_smul_one_le (c : ℂ) : ‖c • (1 : Mat n)‖ ≤ sqn n * ‖c‖ := by
  rw [show c • (1 : Mat n) = Matrix.diagonal (fun _ ↦ c) by ext i j; rcases eq_or_ne i j with
    rfl | h' <;> simp [*]]; simpa using frob_diag_le_lin (fun _ ↦ c) 0 le_rfl (nnn c) (by simp)
private lemma norm_sdp_step_le {W W' V : Mat n} (hW : IsOffDiagHermitian W)
    (hW' : IsOffDiagHermitian W') (hV : V ∈ UG n) :
    ‖sdp W'‖ ≤ ‖sdp W‖ + uts (W' - V * W * Vᴴ) := by
  set E := W' - V * W * Vᴴ; let yW' : EuclideanSpace ℝ (Fin n) := .toLp 2 (fun i ↦ (W' i i).im)
  let yS : EuclideanSpace ℝ (Fin n) := .toLp 2 (fun i ↦ ((V * sdp W * Vᴴ) i i).im)
  let yE : EuclideanSpace ℝ (Fin n) := .toLp 2 (fun i ↦ (E i i).im)
  have hy_eq : yW' = yS + yE := by
    ext i; simp only [yW', yS, yE, WithLp.ofLp_add, Pi.add_apply]
    have hHim := congrArg Complex.im
      (congrFun (congrFun (herm_conj (isHermitian_hermPart W) V) i) i)
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_im] at hHim
    have hcw : V * W * Vᴴ = V * hermPart W * Vᴴ + V * sdp W * Vᴴ := by
      conv_lhs => rw [← hermPart_add_skewDiagPart W]; rw [Matrix.mul_add, Matrix.add_mul]
    rw [show W' i i = (V * hermPart W * Vᴴ) i i + (V * sdp W * Vᴴ) i i + E i i by
      dsimp only [E]; rw [Matrix.sub_apply, hcw, Matrix.add_apply]; ring, Complex.add_im,
      Complex.add_im]; linarith
  have hnW' : ‖sdp W'‖ = ‖yW'‖ := by rw [← sq_eq_sq₀ (nnn _) (nnn _),
    sq_frobenius_norm_skewDiagPart hW', EuclideanSpace.norm_sq_eq]; simp [yW']
  have hnS : ‖yS‖ ≤ ‖sdp W‖ := by
    rw [← sq_le_sq₀ (nnn _) (nnn _), EuclideanSpace.norm_sq_eq, sq_frobenius_norm_skewDiagPart hW]
    simp only [yS, Real.norm_eq_abs, sq_abs, sdp]; rw [skewDiagPart_eq_diagonal hW]
    simpa using sum_im_sq_unitary_conj_diagonal_le hV (fun r ↦ (W r r).im)
  have hnE : ‖yE‖ ≤ uts E := by
    rw [← sq_le_sq₀ (nnn _) (upperTriangularSeminorm_nonneg E), EuclideanSpace.norm_sq_eq,
      sq_upperTriangularSeminorm, Fintype.sum_prod_type]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have him := (sq_le_sq₀ (abs_nonneg _) (nnn (E i i))).mpr (Complex.abs_im_le_norm (E i i))
    have hd := Finset.single_le_sum (f := fun j : Fin n ↦ if (i : ℕ) ≤ (j : ℕ) then ‖E i j‖ ^ 2
      else 0) (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)
    simpa [yE] using him.trans (by simpa using hd)
  rw [hnW', hy_eq]; exact (norm_add_le yS yE).trans (add_le_add hnS hnE)
private lemma frob_step_sub_le {W W' V : Mat n} (hW' : IsOffDiagHermitian W') (hV : V ∈ UG n) :
    ‖W' - V * W * Vᴴ‖ ≤ 2 * uts (W' - V * W * Vᴴ) + 3 * ‖sdp W‖ := by
  set E := W' - V * W * Vᴴ; set S := V * sdp W * Vᴴ; set Y : Mat n := W' - V * hermPart W * Vᴴ
  have hYS : Y = E + S := by
    have hW := (hermPart_add_skewDiagPart W).symm; dsimp only [Y, E, S, sdp]
    nth_rw 2 [hW]; rw [Matrix.mul_add, Matrix.add_mul]; abel
  have hYsym : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) → Y i j = star (Y j i) := fun i j hij ↦ by
    have hne : i ≠ j := Fin.ne_of_val_ne (by omega); simp [Y, isOffDiagHermitian_iff.mp hW' i j hne,
      isOffDiagHermitian_iff.mp (IsHermitian.isOffDiagHermitian (herm_conj (isHermitian_hermPart W)
        V)) i j hne]
  have h1 := (frobenius_norm_le_sqrt_two_mul_upperTriangularSeminorm hYsym).trans (mlr
    (Real.sqrt_le_iff.mpr (show 0 ≤ (2 : ℝ) ∧ 2 ≤ (2 : ℝ) ^ 2 by norm_num))
    (upperTriangularSeminorm_nonneg Y))
  have h2 : uts Y ≤ uts E + ‖sdp W‖ := by
    rw [hYS]; exact (upperTriangularSeminorm_add_le E S).trans
      (add_le_add le_rfl ((upperTriangularSeminorm_le_frobenius S).trans_eq (u_conj_n hV _)))
  have htri := norm_sub_le Y S
  rw [show Y - S = E by rw [hYS, add_sub_cancel_right], u_conj_n hV] at htri; linarith
private lemma shifted_one_step_bounds {st : QRMultiState n} {μ : ℂ} {ρ : ShiftedQRSweepStepRound n}
    {u μM : ℝ} (hu0 : 0 ≤ u) (hun : 8192 * ((n : ℝ) + 1) ^ 2 * u ≤ 1) (hμ0 : 0 ≤ μM)
    (hρ : ρ.BoundedBy u) (hμp : ‖st.μSum‖ ≤ μM) (hμn : ‖(qrShiftedStep μ ρ st).1.μSum‖ ≤ μM) :
    let step := qrShiftedStep μ ρ st; let W := stateMat st; let W' := stateMat step.1
    step.2 ∈ UG n ∧ uts (W' - step.2 * W * step.2ᴴ) ≤ 50500 * (n : ℝ) ^ 2 * (‖W‖ + sqn n * μM) * u ∧
      ‖lp2 (step.1.p - step.2 *ᵥ st.p)‖ ≤ 4096 * (n : ℝ) * ‖lp2 st.p‖ * u ∧
      ‖lp2 (step.1.q - step.2 *ᵥ st.q)‖ ≤ 512 * (n : ℝ) * ‖lp2 st.q‖ * u := by
  intro step W W'; have huh : u ≤ 1 / 2 := by nlinarith [mlr (show (8192 : ℝ) ≤
    8192 * ((n : ℝ) + 1) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hu0]
  set μT : ℂ := st.μSum + μ
  have hae : ‖step.1.μSum - μT‖ ≤ u * ‖μT‖ :=
    by simpa [step, qrShiftedStep, μT] using norm_flCAdd_sub_le hu0 hρ.1 st.μSum μ
  have hμT : ‖μT‖ ≤ 2 * μM := by
    have h1 := norm_add_le step.1.μSum (μT - step.1.μSum)
    rw [add_sub_cancel, show μT - step.1.μSum = -(step.1.μSum - μT) by ring, norm_neg] at h1
    nlinarith [mul_le_mul_of_nonneg_right huh (nnn μT)]
  have hae' : ‖step.1.μSum - μT‖ ≤ 2 * μM * u := hae.trans (by nlinarith)
  set dS : Vec n := fun i ↦ flCSub (st.d i) μ (ρ.subD i); set As := hfg dS st.β st.p st.q
  set Es : Mat n := Matrix.diagonal (fun i ↦ dS i - (st.d i - μ))
  have hAs_eq : As = W - μT • (1 : Mat n) + Es := by
    dsimp only [As]; rw [hfg_upd st.d dS]; ext i j; by_cases h : i = j <;>
      simp [W, stateMat, μT, Es, h]; ring
  have hEs_n : ‖Es‖ ≤ (‖W‖ + 2 * sqn n * μM) * u := by
    refine (frob_diag_le_lin _ W (a := u) (b := 2 * μM * u) hu0 (by positivity) fun i ↦ ?_).trans_eq
      (by ring)
    have h2 : ‖st.d i - μ‖ ≤ ‖W i i‖ + 2 * μM := by
      rw [show st.d i - μ = W i i - μT by simp [W, stateMat, μT]; ring]
      exact (norm_sub_le _ _).trans (by linarith [nnn (W i i)])
    nlinarith [norm_flCSub_sub_le hu0 (hρ.2.1 i) (st.d i) μ, mll h2 hu0]
  have hAs_n : ‖As‖ ≤ 3 * (‖W‖ + sqn n * μM) := by
    have h1 : ‖W - μT • (1 : Mat n)‖ ≤ ‖W‖ + 2 * sqn n * μM := (norm_sub_le _ _).trans
      (by nlinarith [frob_smul_one_le (n := n) μT, Real.sqrt_nonneg (n : ℝ), nnn W])
    have h2 : ‖Es‖ ≤ (1 / 2) * ‖W‖ + sqn n * μM :=
      hEs_n.trans (by linarith [mll huh (show 0 ≤ ‖W‖ + 2 * sqn n * μM by positivity)])
    rw [hAs_eq]; linarith [norm_add_le (W - μT • (1 : Mat n)) Es, nnn W]
  obtain ⟨_, hVu, hTs, hps, hqs⟩ := thm_sweeperr_offDiag (isOffDiagHermitian_iff.mpr fun _ _ hij ↦
    hermitianFromGenerators_apply_eq_star_of_ne dS st.β st.p st.q hij)
    (hermitianFromGenerators_add_rankOne_isLowerHessenberg dS st.β st.p st.q) hu0 hun hρ.2.2
  rw [diag_hermitianFromGenerators, superdiag_hermitianFromGenerators] at hVu hTs hps hqs
  change step.2 ∈ UG n at hVu; set T1 := qrSweepAhat (qrSweep dS st.β st.p st.q ρ.sweep) -
    step.2 * As * step.2ᴴ; set T2 := step.2 * Es * step.2ᴴ
  set T3 := (step.1.μSum - μT) • (1 : Mat n); change uts T1 ≤ _ at hTs; have hVm := u_mul_ct hVu
  have hWd : W' - step.2 * W * step.2ᴴ = T1 + T2 + T3 := by
    have hVA : step.2 * As * step.2ᴴ = step.2 * W * step.2ᴴ - μT • (1 : Mat n) + T2 := by
      rw [hAs_eq, Matrix.mul_add, add_mul, Matrix.mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hVm]
    change (qrSweepAhat (qrSweep dS st.β st.p st.q ρ.sweep) + step.1.μSum • (1 : Mat n)) -
      step.2 * W * step.2ᴴ = _; dsimp only [T1, T3]; rw [hVA, sub_smul]; abel
  have hTtot : uts (W' - step.2 * W * step.2ᴴ) ≤ 50500 * (n : ℝ) ^ 2 * (‖W‖ + sqn n * μM) * u := by
    rcases eq_or_ne n 0 with rfl | hn0
    · change upperTriangularSeminorm _ ≤ _; rw [show W' - step.2 * W * step.2ᴴ = 0 from
        Matrix.ext fun i ↦ Fin.elim0 i, upperTriangularSeminorm_zero]; simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 n (by omega)
      rw [hWd]; have htri := (upperTriangularSeminorm_add_le (T1 + T2) T3).trans
        (add_le_add (upperTriangularSeminorm_add_le T1 T2) le_rfl)
      have hWM : 0 ≤ (‖W‖ + sqn n * μM) * u := by positivity
      have ht1 : uts T1 ≤ 50496 * (n : ℝ) ^ 2 * (‖W‖ + sqn n * μM) * u :=
        hTs.trans (by linarith [mlr hAs_n (show 0 ≤ (n : ℝ) ^ 2 * u by positivity)])
      have ht2 := (upperTriangularSeminorm_le_frobenius T2).trans ((u_conj_n hVu Es).le.trans hEs_n)
      have ht3 := (upperTriangularSeminorm_le_frobenius T3).trans (frob_smul_one_le _)
      nlinarith [mll hae' (Real.sqrt_nonneg (n : ℝ)), mlr hn1 hWM,
        mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (mul_nonneg hμ0 hu0), mul_nonneg (nnn W) hu0]
  exact ⟨hVu, hTtot, hps, hqs.trans (by linarith [show 0 ≤ (n : ℝ) * ‖lp2 st.q‖ * u by positivity])⟩
private lemma multi_step_u_bds {t k n u : ℝ} (ht0 : 0 ≤ t) (_ : 0 ≤ k) (hn0 : 0 ≤ n)
    (hu0 : 0 ≤ u) (htk : t ≤ k) (huk : 262144 * (k + 1) ^ 2 * (n + 1) ^ 2 * u ≤ 1) :
    8192 * (n + 1) ^ 2 * u ≤ 1 ∧ 262144 * t ^ 2 * n ^ 2 * u ≤ 1 ∧ 8192 * t * n * u ≤ 1 ∧
      1024 * t * n * u ≤ 1 := by
  have hk1 : 1 ≤ (k + 1) ^ 2 := by nlinarith
  have hb2 := mul_le_mul (show t ^ 2 ≤ (k + 1) ^ 2 by nlinarith)
    (show n ^ 2 ≤ (n + 1) ^ 2 by nlinarith) (sq_nonneg n) (by positivity)
  have hb3 := mul_le_mul (show t ≤ (k + 1) ^ 2 by nlinarith)
    (show n ≤ (n + 1) ^ 2 by nlinarith) hn0 (by positivity)
  refine ⟨by nlinarith [mlr hk1 (sq_nonneg (n + 1))], (mlr (by linarith) hu0).trans huk, ?_, ?_⟩
    <;> nlinarith [mlr hb3 hu0]
private lemma vec_step_err {U V : Mat n} (hU : U ∈ UG n) (hV : V ∈ UG n) {v vt vt' : Vec n}
    {c cs t u : ℝ} (hnu : 0 ≤ (n : ℝ) * u) (hcs0 : 0 ≤ cs) (hcs : 2 * cs ≤ c)
    (htu : c * t * (n : ℝ) * u ≤ 1) (hprev : ‖lp2 (vt - U *ᵥ v)‖ ≤ c * t * (n : ℝ) * ‖lp2 v‖ * u)
    (hstep : ‖lp2 (vt' - V *ᵥ vt)‖ ≤ cs * (n : ℝ) * ‖lp2 vt‖ * u) :
    ‖lp2 (vt' - (V * U) *ᵥ v)‖ ≤ c * (t + 1) * (n : ℝ) * ‖lp2 v‖ * u := by
  have hvt : ‖lp2 vt‖ ≤ 2 * ‖lp2 v‖ := by
    have htri := norm_add_le (lp2 (U *ᵥ v)) (lp2 (vt - U *ᵥ v))
    rw [← WithLp.toLp_add, add_sub_cancel, ntu hU] at htri; nlinarith [mlr htu (nnn (lp2 v))]
  have htri := norm_add_le (lp2 (vt' - V *ᵥ vt)) (lp2 (V *ᵥ (vt - U *ᵥ v)))
  rw [← show lp2 (vt' - (V * U) *ᵥ v) = lp2 (vt' - V *ᵥ vt) + lp2 (V *ᵥ (vt - U *ᵥ v)) by
    ext i; simp [mulVec_mulVec, mulVec_sub], ntu hV] at htri
  have h12 : cs * ‖lp2 vt‖ ≤ c * ‖lp2 v‖ :=
    (mll hvt hcs0).trans (by nlinarith [mlr hcs (nnn (lp2 v))])
  nlinarith [mlr h12 hnu]
end MultiSweepHelpers
theorem lem_backstabiter_shifted {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsOffDiagHermitian A)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg) (k : ℕ) {u μMax : ℝ}
    (hu0 : 0 ≤ u) (huk : 262144 * ((k : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * u ≤ 1) (hμ0 : 0 ≤ μMax)
    {μs : Fin k → ℂ} {ρs : Fin k → ShiftedQRSweepStepRound n} {ρFinal : Fin n → ComplexAddRound}
    (hρ : ∀ t, (ρs t).BoundedBy u) (hρFinal : ∀ i, (ρFinal i).BoundedBy u)
    (hμ : ∀ (t : ℕ) (ht : t ≤ k),
      ‖(qrShiftedStateAt μs ρs (Matrix.diag A) (superdiag A) p q t ht).1.μSum‖ ≤ μMax) :
    let out := qrShiftedMultiRun k μs ρs ρFinal (Matrix.diag A) (superdiag A) p q
    let Ahat := hermitianFromGenerators out.d out.β out.p out.q
    let M := ‖A‖ + Real.sqrt n * μMax + 3 * (k : ℝ) * ‖skewDiagPart A‖
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (δA : Matrix (Fin n) (Fin n) ℂ) (δp δq : Fin n → ℂ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ Ahat = U * (A + δA) * Uᴴ ∧
      out.p = U *ᵥ (p + δp) ∧ out.q = U *ᵥ (q + δq) ∧
      ‖δA‖ ≤ 262144 * ((k : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 * M * u + 3 * (k : ℝ) * ‖skewDiagPart A‖ ∧
      ‖skewDiagPart Ahat‖ ≤ ‖skewDiagPart A‖ + 131072 * ((k : ℝ) + 1) * (n : ℝ) ^ 2 * M * u ∧
      ‖WithLp.toLp 2 δp‖ ≤ 8192 * (k : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 p‖ * u ∧
      ‖WithLp.toLp 2 δq‖ ≤ 1024 * (k : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  dsimp only; set M : ℝ := ‖A‖ + sqn n * μMax + 3 * (k : ℝ) * ‖sdp A‖
  have hM0 : 0 ≤ M := by positivity
  have hun := (multi_step_u_bds (Nat.cast_nonneg k) (Nat.cast_nonneg k) (Nat.cast_nonneg n) hu0
    le_rfl huk).1
  have hsm : ∀ (U : Mat n) (st : QRMultiState n), U ∈ UG n →
      ‖stateMat st - U * A * Uᴴ‖ ≤ M + 3 * (k : ℝ) * ‖sdp A‖ →
      ‖stateMat st‖ + sqn n * μMax ≤ 2 * M := fun U st hU h ↦ by
    have ht := norm_add_le (U * A * Uᴴ) (stateMat st - U * A * Uᴴ)
    rw [add_sub_cancel, u_conj_n hU A] at ht; dsimp only [M] at h ⊢; linarith
  have hrec : ∀ (t : ℕ) (ht : t ≤ k),
      let cur := qrShiftedStateAt μs ρs A.diag (superdiag A) p q t ht; cur.2 ∈ UG n ∧
      ‖stateMat cur.1 - cur.2 * A * cur.2ᴴ‖ ≤
        262144 * (t : ℝ) ^ 2 * (n : ℝ) ^ 2 * M * u + 3 * (t : ℝ) * ‖sdp A‖ ∧
      ‖sdp (stateMat cur.1)‖ ≤ ‖sdp A‖ + 131072 * (t : ℝ) * (n : ℝ) ^ 2 * M * u ∧
      ‖lp2 (cur.1.p - cur.2 *ᵥ p)‖ ≤ 8192 * (t : ℝ) * (n : ℝ) * ‖lp2 p‖ * u ∧
      ‖lp2 (cur.1.q - cur.2 *ᵥ q)‖ ≤ 1024 * (t : ℝ) * (n : ℝ) * ‖lp2 q‖ * u := fun t ht ↦ by
    induction t with
    | zero => simp [stateMat, hfg, ← eq_hermitianFromGenerators_of_isOffDiagHermitian hA hH]
    | succ t ih =>
      have ht_le : t ≤ k := Nat.le_of_succ_le ht; rw [qrShiftedStateAt_succ]
      set prev := qrShiftedStateAt μs ρs A.diag (superdiag A) p q t ht_le
      obtain ⟨hUt, hWt, hSt, hpt, hqt⟩ := ih ht_le
      obtain ⟨hVt, hΔT, hp_s, hq_s⟩ := shifted_one_step_bounds hu0 hun hμ0 (hρ ⟨t, ht⟩)
        (hμ t ht_le) (by simpa [qrShiftedStateAt_succ, prev] using hμ (t + 1) ht)
      set step := qrShiftedStep (μs ⟨t, ht⟩) (ρs ⟨t, ht⟩) prev.1
      have htk : (t : ℝ) ≤ k := by exact_mod_cast ht_le
      obtain ⟨_, htn_u, htn_p, htn_q⟩ :=
        multi_step_u_bds (Nat.cast_nonneg t) (Nat.cast_nonneg k) (Nat.cast_nonneg n) hu0 htk huk
      have hWtn : ‖stateMat prev.1‖ + sqn n * μMax ≤ 2 * M := hsm prev.2 prev.1 hUt
        (hWt.trans (by linarith [mlr htn_u hM0, mlr htk (nnn (sdp A))]))
      have hn2Mu : 0 ≤ (n : ℝ) ^ 2 * M * u := by positivity
      have hΔTM : uts (stateMat step.1 - step.2 * stateMat prev.1 * step.2ᴴ) ≤
          101000 * (n : ℝ) ^ 2 * M * u :=
        hΔT.trans (by linarith [mlr hWtn (show 0 ≤ (n : ℝ) ^ 2 * u by positivity)])
      have hSn : ‖sdp (stateMat step.1)‖ ≤
          ‖sdp A‖ + 131072 * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * M * u := by
        have h1 := norm_sdp_step_le (isOffDiagHermitian_stateMat prev.1)
          (isOffDiagHermitian_stateMat step.1) hVt; push_cast; linarith
      have hWn : ‖stateMat step.1 - (step.2 * prev.2) * A * (step.2 * prev.2)ᴴ‖ ≤
          262144 * ((t + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2 * M * u +
            3 * ((t + 1 : ℕ) : ℝ) * ‖sdp A‖ := by
        rw [show stateMat step.1 - (step.2 * prev.2) * A * (step.2 * prev.2)ᴴ =
            (stateMat step.1 - step.2 * stateMat prev.1 * step.2ᴴ) +
              step.2 * (stateMat prev.1 - prev.2 * A * prev.2ᴴ) * step.2ᴴ by
          rw [conjTranspose_mul, Matrix.mul_sub, sub_mul]; simp only [Matrix.mul_assoc]; abel]
        have htri := norm_add_le (stateMat step.1 - step.2 * stateMat prev.1 * step.2ᴴ)
          (step.2 * (stateMat prev.1 - prev.2 * A * prev.2ᴴ) * step.2ᴴ); rw [u_conj_n hVt] at htri
        have hsf := frob_step_sub_le (W := stateMat prev.1) (isOffDiagHermitian_stateMat step.1) hVt
        push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg t) hn2Mu]
      refine ⟨Submonoid.mul_mem _ hVt hUt, hWn, hSn, ?_, ?_⟩ <;> push_cast
      · exact vec_step_err hUt hVt (by positivity) (by norm_num) (by norm_num) htn_p hpt hp_s
      · exact vec_step_err hUt hVt (by positivity) (by norm_num) (by norm_num) htn_q hqt hq_s
  set finSt := qrShiftedStateAt μs ρs A.diag (superdiag A) p q k le_rfl; set U := finSt.2
  obtain ⟨hUk, hWke, hSk, hpk, hqk⟩ := hrec k le_rfl
  set out := qrShiftedMultiRun k μs ρs ρFinal A.diag (superdiag A) p q; set Ahat := hfg out.d out.β
    out.p out.q; set Ef : Mat n := Matrix.diagonal (fun i ↦ out.d i - (finSt.1.d i + finSt.1.μSum))
  have hAhat : Ahat = stateMat finSt.1 + Ef := by
    change hfg out.d finSt.1.β finSt.1.p finSt.1.q = _; rw [hfg_upd finSt.1.d out.d]
    ext i j; by_cases h : i = j <;> simp [stateMat, Ef, h]
  have hEfn : ‖Ef‖ ≤ 2 * (n : ℝ) ^ 2 * M * u := by
    have hkn := (multi_step_u_bds (Nat.cast_nonneg k) (Nat.cast_nonneg k) (Nat.cast_nonneg n) hu0
      le_rfl huk).2.1
    have hWkn : ‖stateMat finSt.1‖ ≤ 2 * M := by
      linarith [hsm U finSt.1 hUk (hWke.trans (by linarith [mlr hkn hM0])),
        mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hμ0]
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [show Ef = 0 from Matrix.ext fun i ↦ Fin.elim0 i, norm_zero]; simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 n (by omega)
      have hdiag := frob_diag_le_lin _ (stateMat finSt.1) (a := u) (b := 0) hu0 le_rfl fun i ↦ by
        simpa [stateMat, hermitianFromGenerators_apply_diag] using
          norm_flCAdd_sub_le hu0 (hρFinal i) (finSt.1.d i) finSt.1.μSum
      change ‖Ef‖ ≤ _ at hdiag; rw [mul_zero, add_zero] at hdiag
      linarith [mll hWkn hu0, mlr hn1 (mul_nonneg hM0 hu0)]
  have hmn : 0 ≤ (n : ℝ) ^ 2 * M * u := by positivity
  have hEA : ‖Ahat - U * A * Uᴴ‖ ≤ 262144 * ((k : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 * M * u +
      3 * (k : ℝ) * ‖sdp A‖ := by
    rw [show Ahat - U * A * Uᴴ = (stateMat finSt.1 - U * A * Uᴴ) + Ef by rw [hAhat]; abel]
    have htri := norm_add_le (stateMat finSt.1 - U * A * Uᴴ) Ef
    have hk0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hmn
    nlinarith [show ((k : ℝ) + 1) ^ 2 = (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 by ring]
  have hSkA : ‖sdp Ahat‖ ≤ ‖sdp A‖ + 131072 * ((k : ℝ) + 1) * (n : ℝ) ^ 2 * M * u := by
    have hSa : sdp Ahat = sdp (stateMat finSt.1) + sdp Ef := by
      ext i j; simp [sdp, skewDiagPart, hAhat, conjTranspose_add]; ring
    rw [hSa]; linarith [norm_add_le (sdp (stateMat finSt.1)) (sdp Ef),
      frobenius_norm_skewDiagPart_le Ef]
  obtain ⟨hwA, hwp, hwq, hnA, hnp, hnq⟩ := bwd_wit (A := A) (Ahat := Ahat) (p := p) (p' := out.p)
    (q := q) (q' := out.q) hUk
  exact ⟨U, _, _, _, hUk, hwA, hwp, hwq, hnA.trans_le hEA, hSkA, hnp.trans_le hpk, hnq.trans_le hqk⟩
/-- Lemma 4.5 (`\label{lem:backstabiter}`): backward stability of `k` unshifted QR sweeps. -/
theorem lem_backstabiter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg) (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (huk : 262144 * ((k : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * u ≤ 1)
    {ρs : Fin k → QRSweepRound n} (hρ : ∀ t, (ρs t).BoundedBy u) :
    let out := qrMultiSweep k ρs (Matrix.diag A) (superdiag A) p q
    let Ahat := hermitianFromGenerators out.d out.β out.p out.q
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (δA : Matrix (Fin n) (Fin n) ℂ) (δp δq : Fin n → ℂ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ Ahat = U * (A + δA) * Uᴴ ∧
      out.p = U *ᵥ (p + δp) ∧ out.q = U *ᵥ (q + δq) ∧
      ‖δA‖ ≤ 262144 * ((k : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 * ‖A‖ * u ∧
      ‖WithLp.toLp 2 δp‖ ≤ 8192 * (k : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 p‖ * u ∧
      ‖WithLp.toLp 2 δq‖ ≤ 1024 * (k : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  dsimp only; let ρSh : Fin k → ShiftedQRSweepStepRound n := fun t ↦ ⟨.zero, fun _ ↦ .zero, ρs t⟩
  have hμ0 : ∀ (t : ℕ) (ht : t ≤ k), ‖(qrShiftedStateAt (0 : Fin k → ℂ) ρSh A.diag (superdiag A) p
      q t ht).1.μSum‖ ≤ (0 : ℝ) := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ t ih => simp [qrShiftedStateAt_succ, qrShiftedStep, ρSh, norm_le_zero_iff.mp (ih _)]
  obtain ⟨U, δA, δp, δq, hU, hAhat, hp, hq, hδA, _, hδp, hδq⟩ := lem_backstabiter_shifted
    (IsHermitian.isOffDiagHermitian hA) hH k hu0 huk le_rfl (fun _ ↦ ⟨ComplexAddRound.boundedBy_zero
      hu0, fun _ ↦ ComplexSubRound.boundedBy_zero hu0, hρ _⟩)
    (fun _ ↦ ComplexAddRound.boundedBy_zero hu0) hμ0
  rw [← qrMultiSweep_eq_qrShiftedMultiRun] at hAhat hp hq
  simp only [skewDiagPart_eq_zero_of_isHermitian hA, norm_zero, mul_zero, add_zero] at hδA
  exact ⟨U, δA, δp, δq, hU, hAhat, hp, hq, hδA, hδp, hδq⟩
/-! ### 5. Erratum counterexample for unbounded `k` in Lemma 4.5 -/
private def qScaleSweepRound (u : ℝ) : QRSweepRound 2 := ⟨.zero, fun _ ↦
  { RotBackStepRound.zero with
    mvQ := { MatVec2Round.zero with a0 := .uniform u, a1 := .uniform u } }⟩
private lemma qrSweep_qScale (u : ℝ) (d : Vec 2) (β : Fin 1 → ℂ) (p q' : Vec 2) :
    (qrSweep d β p q' (qScaleSweepRound u)).q =
      ((1 + u : ℝ) : ℂ) • ((qrSweep d β p q' (qScaleSweepRound u)).Q 0 *ᵥ q') := by
  set e := algElim d β p q' .zero; set ρrb := (qScaleSweepRound u).rotBack
  have hfl (z w : ℂ) : flCAdd z w (.uniform u) = ((1 + u : ℝ) : ℂ) * (z + w) := by
    change (⟨FloatingPoint.flAdd z.re w.re u, FloatingPoint.flAdd z.im w.im u⟩ : ℂ) = _
    apply Complex.ext <;> simp [FloatingPoint.flAdd_def] <;> ring
  change (rotBackStateAt e.Qhat e.d e.γ e.p q' ρrb 0).q = ((1 + u : ℝ) : ℂ) • (e.Q 0 *ᵥ q')
  have hst := rotBackStateAt_step e.Qhat e.d e.γ e.p q' ρrb (0 : Fin 1)
  change rotBackStateAt e.Qhat e.d e.γ e.p q' ρrb 0 =
    rotBackStep (e.Qhat 0) (e.γ 0) e.p (ρrb 0) 0
      (rotBackStateAt e.Qhat e.d e.γ e.p q' ρrb 1) at hst
  rw [hst, show rotBackStateAt e.Qhat e.d e.γ e.p q' ρrb 1 = ⟨e.d, 0, q'⟩ from
    rotBackStateAt_of_ge _ _ _ _ _ _ (by decide), algElim_zero_Qhat_eq_Q]; ext j; fin_cases j <;>
    · change flCAdd (flCMul _ _ .zero) (flCMul _ _ .zero) (.uniform u) = _
      rw [flCMul_zero, flCMul_zero, hfl]; simp [e, mulVec, dotProduct, Fin.sum_univ_two]
private lemma qrMultiSweep_qScale_norm {u : ℝ} (hu : 0 ≤ u) (d : Vec 2) (β : Fin 1 → ℂ)
    (p q : Vec 2) : ∀ k : ℕ,
    ‖lp2 (qrMultiSweep k (fun _ ↦ qScaleSweepRound u) d β p q).q‖ = (1 + u) ^ k * ‖lp2 q‖
  | 0 => by simp [qrMultiSweep]
  | k + 1 => by
    set prev := qrMultiSweep k (fun _ ↦ qScaleSweepRound u) d β p q
    change ‖lp2 (qrSweep prev.d prev.β prev.p prev.q (qScaleSweepRound u)).q‖ = _
    rw [qrSweep_qScale]; dsimp only [lp2]; rw [WithLp.toLp_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), ntu (specialUnitaryGroup_le_unitaryGroup
        (qrSweep_Q_mem_specialUnitaryGroup _ _ _ _ _ 0))]
    exact (congrArg ((1 + u) * ·) (qrMultiSweep_qScale_norm hu d β p q k)).trans (by ring)
/-- Counterexample on the $2 \times 2$ Chebyshev colleague matrix of $T_2(x) + T_0(x)$
(`c = ![1, 0]`): no `k`-independent constant `K` satisfies Lemma 4.5 for `u > 0`. -/
theorem counterexample_lem_backstabiter_unbounded_k :
    let A := Matrix.colleagueJacobi ℂ 2; let p : Fin 2 → ℂ := Pi.single 1 1
    let q := Matrix.colleagueVec (![1, 0] : Fin 2 → ℂ)
    A.IsHermitian ∧ (A + rankOne p q).IsLowerHessenberg ∧
      ∀ (K : ℝ) {u : ℝ}, 0 < u → ∃ (k : ℕ) (ρs : Fin k → QRSweepRound 2),
        (∀ t, (ρs t).BoundedBy u) ∧
        let out := qrMultiSweep k ρs (Matrix.diag A) (superdiag A) p q
        let Ahat := hermitianFromGenerators out.d out.β out.p out.q
        ¬∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (δA : Matrix (Fin 2) (Fin 2) ℂ) (δp δq : Fin 2 → ℂ),
          U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ Ahat = U * (A + δA) * Uᴴ ∧
          out.p = U *ᵥ (p + δp) ∧ out.q = U *ᵥ (q + δq) ∧ ‖δA‖ ≤ K * ‖A‖ * u ∧
          ‖WithLp.toLp 2 δp‖ ≤ K * ‖WithLp.toLp 2 p‖ * u ∧
          ‖WithLp.toLp 2 δq‖ ≤ K * ‖WithLp.toLp 2 q‖ * u := by
  dsimp only; set A := Matrix.colleagueJacobi ℂ 2; let p : Fin 2 → ℂ := Pi.single 1 1
  set c : Fin 2 → ℂ := ![1, 0]; set q := colleagueVec c; obtain ⟨hcolA, hcolH⟩ :=
    isStructuredHessenberg_iff.mp (isStructuredHessenberg_colleague (by decide : 0 < 2) c)
  have hq_pos : 0 < ‖lp2 q‖ := norm_pos_iff.mpr fun h0 ↦ by
    simpa [q, c] using congrFun (congrArg WithLp.ofLp h0) 0
  refine ⟨hcolA, hcolH, fun K {u} hu ↦ ?_⟩; obtain ⟨k, hk⟩ := exists_nat_gt (max K 0)
  have hm := ComplexMulRound.boundedBy_zero hu.le; have hv := MatVec2Round.boundedBy_zero hu.le
  have ha := ComplexAddRound.boundedBy_uniform (by rw [abs_of_nonneg hu.le] : |u| ≤ u)
  refine ⟨k, fun _ ↦ qScaleSweepRound u, fun _ ↦ ⟨ElimSweepRound.boundedBy_zero hu.le,
    fun _ ↦ ⟨hm, hv, hv, ⟨hm, hm, hm, hm, ha, ha⟩⟩⟩, fun ⟨U, _, _, δq, hU, _, _, hq, _, _, hδ⟩ ↦ ?_⟩
  have hupper : (1 + u) ^ k * ‖lp2 q‖ ≤ (1 + K * u) * ‖lp2 q‖ := by
    rw [← qrMultiSweep_qScale_norm hu.le A.diag (superdiag A) p q k, hq, ntu hU, WithLp.toLp_add]
    linarith [norm_add_le (lp2 q) (lp2 δq)]
  nlinarith [le_of_mul_le_mul_right hupper hq_pos, one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ u)
    k, mul_lt_mul_of_pos_right ((le_max_left K 0).trans_lt hk) hu]
end Papers.arxiv_2102_12186
