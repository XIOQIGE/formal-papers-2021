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

public import Papers.arxiv_2102_12186.QRAlgorithms
import all Papers.arxiv_2102_12186.QRAlgorithms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius
/-!
# Componentwise Backward Stability of Explicit Structured QR

Unified inductive prefix backward stability (`runQR_prefix_backstab`) and explicit unshifted and
shifted structured QR backward stability (`thm_qrunshift`, `thm_qrshift`) under standard Lean
axioms (`arXiv:2102.12186v1`, `manuscript.tex`, lines 3037–3378).
-/

public section
namespace Papers.arxiv_2102_12186
open Matrix
open scoped Matrix Matrix.Norms.Frobenius

private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
private abbrev Vec (m : ℕ) := Fin m → ℂ
private abbrev lp2 {m : ℕ} (v : Vec m) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v
private abbrev UG (m : ℕ) := Matrix.unitaryGroup (Fin m) ℂ
private abbrev nnn {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg x
private abbrev mlr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_right h hc
private abbrev mll {b c a : ℝ} (h : b ≤ c) (ha : 0 ≤ a) := mul_le_mul_of_nonneg_left h ha

private lemma sq_frob_eq {m : ℕ} (A : Mat m) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _

private lemma u_ct {n : ℕ} {U : Mat n} (hU : U ∈ UG n) : Uᴴ ∈ UG n := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU

private lemma u_mul_ct {n : ℕ} {U : Mat n} (hU : U ∈ UG n) : U * Uᴴ = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU

private lemma u_ct_mul {n : ℕ} {U : Mat n} (hU : U ∈ UG n) : Uᴴ * U = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU

private lemma u_conj_n {n : ℕ} {U : Mat n} (hU : U ∈ UG n) (X : Mat n) : ‖U * X * Uᴴ‖ = ‖X‖ := by
  rw [frobenius_norm_mul_unitary _ (u_ct hU), frobenius_norm_unitary_mul hU]

private lemma u_ct_conj_n {n : ℕ} {U : Mat n} (hU : U ∈ UG n) (X : Mat n) : ‖Uᴴ * X * U‖ = ‖X‖ := by
  rw [frobenius_norm_mul_unitary _ hU, frobenius_norm_unitary_mul (u_ct hU)]

private lemma norm_lp2_single {m : ℕ} (i : Fin m) (z : ℂ) :
    ‖lp2 (Pi.single i z : Vec m)‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (nnn _) (nnn _), EuclideanSpace.norm_sq_eq,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp

private lemma norm_lp2_add_le {m : ℕ} (v w : Vec m) : ‖lp2 (v + w)‖ ≤ ‖lp2 v‖ + ‖lp2 w‖ :=
  norm_add_le (lp2 v) (lp2 w)

private lemma isRoot_of_prod_X_sub_C_dvd {n ℓ : ℕ} (hℓ : ℓ ≤ n) {evals : Fin n → ℂ}
    {P : Polynomial ℂ}
    (hdvd : (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (evals ⟨i.1, by omega⟩))) ∣ P)
    (i : Fin n) (hi : (i : ℕ) < ℓ) : P.IsRoot (evals i) :=
  Polynomial.dvd_iff_isRoot.mp
    ((Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨i.1, hi⟩ : Fin ℓ))).trans hdvd)

/-! ### Private Helpers for Deflation Step and Quadratic Telescoping -/

private lemma row0_rankOne_tail_bound {m : ℕ} (d : Vec (m + 2)) (β : Vec (m + 1))
    (p q : Vec (m + 2)) :
    ‖p 0‖ * ‖lp2 (tailVec q)‖ ≤
      ‖hermitianFromGenerators d β p q‖ + ‖β 0 + p 0 * star (q 1)‖ := by
  let Ahat := hermitianFromGenerators d β p q
  let v₁ : Vec (m + 1) := fun j ↦ -Ahat 0 j.succ
  let v₂ : Vec (m + 1) := Pi.single 0 (β 0 + p 0 * star (q 1))
  have hvec : (fun j : Fin (m + 1) ↦ p 0 * star (q j.succ)) = v₁ + v₂ := by
    ext j; by_cases hj : j = 0
    · subst hj
      have h01 : Ahat 0 1 = β 0 := hermitianFromGenerators_apply_of_eq_succ d β p q (by simp)
      simp [v₁, v₂, h01]
    · have hjne : (j : ℕ) ≠ 0 := by simpa using Fin.val_ne_of_ne hj
      have h0j : Ahat 0 j.succ = -p 0 * star (q j.succ) :=
        hermitianFromGenerators_apply_of_gt_succ d β p q
          (by simp only [Fin.val_zero, Fin.val_succ]; omega)
      simp [v₁, v₂, Pi.single_eq_of_ne hj, h0j]
  have hnorm_lhs : ‖lp2 (fun j : Fin (m + 1) ↦ p 0 * star (q j.succ))‖ =
      ‖p 0‖ * ‖lp2 (tailVec q)‖ := by
    rw [← sq_eq_sq₀ (nnn _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_pow]
  have hv1 : ‖lp2 v₁‖ ≤ ‖Ahat‖ := by
    rw [← sq_le_sq₀ (nnn _) (nnn _), EuclideanSpace.norm_sq_eq, sq_frob_eq]
    have hrow : ∑ j : Fin (m + 1), ‖v₁ j‖ ^ 2 ≤ ∑ j : Fin (m + 2), ‖Ahat 0 j‖ ^ 2 := by
      conv_rhs => rw [Fin.sum_univ_succ]
      have : ∑ j : Fin (m + 1), ‖v₁ j‖ ^ 2 = ∑ j : Fin (m + 1), ‖Ahat 0 j.succ‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [v₁]
      linarith only [this, sq_nonneg ‖Ahat 0 0‖]
    have hfull : ∑ j : Fin (m + 2), ‖Ahat 0 j‖ ^ 2 ≤
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ‖Ahat i j‖ ^ 2 := by
      conv_rhs => rw [Fin.sum_univ_succ]
      have hrest : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 2), ‖Ahat i.succ j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith only [hrest]
    exact hrow.trans hfull
  calc ‖p 0‖ * ‖lp2 (tailVec q)‖ = ‖lp2 (v₁ + v₂)‖ := by rw [← hnorm_lhs, hvec]
    _ ≤ ‖lp2 v₁‖ + ‖lp2 v₂‖ := norm_lp2_add_le v₁ v₂
    _ ≤ ‖Ahat‖ + ‖β 0 + p 0 * star (q 1)‖ := by rw [norm_lp2_single]; linarith only [hv1]

private lemma deflation_row0_charpoly {m : ℕ} (d : Vec (m + 2)) (β : Vec (m + 1))
    (p q : Vec (m + 2)) (ed ep : ℂ) (δA_sub : Mat (m + 1)) (δp_sub δq_sub : Vec (m + 1))
    (eig : EigExtractRound)
    (heig : evalEigExtract (d 0) (p 0) (q 0) eig = (d 0 + ed) + (p 0 + ep) * star (q 0)) :
    let Ahat := hermitianFromGenerators d β p q
    let E_row0 : Mat (m + 2) := rankOne (Pi.single 0 ed) (Pi.single 0 1) +
      rankOne (Pi.single 0 (-(β 0 + p 0 * star (q 1)))) (Pi.single 1 1) +
      rankOne (Pi.single 0 (-ep)) (zeroConsVec (tailVec q))
    let E_cancel : Mat (m + 2) := rankOne (Pi.single 0 (-(p 0 + ep))) (zeroConsVec δq_sub)
    let δp_hat : Vec (m + 2) := Pi.single 0 ep + zeroConsVec δp_sub
    let M := (Ahat + (E_row0 + zeroConsMat δA_sub + E_cancel)) +
      rankOne (p + δp_hat) (q + zeroConsVec δq_sub)
    M.charpoly = (Polynomial.X - Polynomial.C (evalEigExtract (d 0) (p 0) (q 0) eig)) *
      ((tailMat Ahat + δA_sub) +
        rankOne (tailVec p + δp_sub) (tailVec q + δq_sub)).charpoly := by
  intro Ahat E_row0 E_cancel δp_hat M
  have hM00 : M 0 0 = evalEigExtract (d 0) (p 0) (q 0) eig := by
    have h01ne : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
    simp only [M, E_row0, E_cancel, δp_hat, Matrix.add_apply, rankOne_apply, zeroConsMat_zero_row,
      zeroConsVec_zero, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01ne,
      star_zero, star_one, mul_zero, mul_one, add_zero, heig]
    have hA00 : Ahat 0 0 = d 0 := hermitianFromGenerators_apply_diag d β p q 0
    rw [hA00]
  have hMrow0 : ∀ j : Fin (m + 1), M 0 j.succ = 0 := by
    intro j
    have h1 : rankOne (Pi.single (0 : Fin (m + 2)) ed) (Pi.single 0 1) 0 j.succ = 0 := by
      simp [rankOne_apply]
    have h3 : rankOne (Pi.single (0 : Fin (m + 2)) (-ep)) (zeroConsVec (tailVec q)) 0 j.succ =
        -ep * star (q j.succ) := by simp [rankOne_apply]
    have h4 : E_cancel 0 j.succ = -(p 0 + ep) * star (δq_sub j) := by
      simp [E_cancel, rankOne_apply]
    have hp0 : (p + δp_hat) 0 = p 0 + ep := by simp [δp_hat]
    have hqj : (q + zeroConsVec δq_sub) j.succ = q j.succ + δq_sub j := by simp
    by_cases hj : j = 0
    · subst hj
      have h1s : (1 : Fin (m + 2)) = Fin.succ (0 : Fin (m + 1)) := rfl
      have hA01 : Ahat 0 (Fin.succ 0) = β 0 :=
        hermitianFromGenerators_apply_of_eq_succ d β p q (by simp)
      have h1' : rankOne (Pi.single (0 : Fin (m + 2)) ed) (Pi.single 0 1) 0 (Fin.succ 0) = 0 := by
        simp [rankOne_apply]
      have h2' : rankOne (Pi.single (0 : Fin (m + 2)) (-(β 0 + p 0 * star (q 1))))
          (Pi.single 1 1) 0 (Fin.succ 0) = -(β 0 + p 0 * star (q 1)) := by
        rw [rankOne_apply, ← h1s, Pi.single_eq_same, Pi.single_eq_same, star_one, mul_one]
      have h3' : rankOne (Pi.single (0 : Fin (m + 2)) (-ep)) (zeroConsVec (tailVec q))
          0 (Fin.succ 0) = -ep * star (q 1) := by
        rw [rankOne_apply, Pi.single_eq_same, zeroConsVec_succ, tailVec_apply, ← h1s]
      have h4' : E_cancel 0 (Fin.succ 0) = -(p 0 + ep) * star (δq_sub 0) := by
        dsimp only [E_cancel]; rw [rankOne_apply, Pi.single_eq_same, zeroConsVec_succ]
      have hq1' : (q + zeroConsVec δq_sub) (Fin.succ 0) = q 1 + δq_sub 0 := by
        rw [Pi.add_apply, zeroConsVec_succ, ← h1s]
      change Ahat 0 (Fin.succ 0) + (_ + _ + _ + zeroConsMat δA_sub 0 (Fin.succ 0) +
        E_cancel 0 (Fin.succ 0)) + (p + δp_hat) 0 * star ((q + zeroConsVec δq_sub) (Fin.succ 0)) = 0
      rw [hA01, h1', h2', h3', zeroConsMat_zero_row, h4', hp0, hq1', star_add]; ring
    · have hjs1 : j.succ ≠ (1 : Fin (m + 2)) := fun h ↦ hj (Fin.succ_inj.mp h)
      have hjne : (j : ℕ) ≠ 0 := by simpa using Fin.val_ne_of_ne hj
      have hA0j : Ahat 0 j.succ = -p 0 * star (q j.succ) :=
        hermitianFromGenerators_apply_of_gt_succ d β p q
          (by simp only [Fin.val_zero, Fin.val_succ]; omega)
      have h2 : rankOne (Pi.single (0 : Fin (m + 2)) (-(β 0 + p 0 * star (q 1))))
          (Pi.single 1 1) 0 j.succ = 0 := by simp [rankOne_apply, Pi.single_eq_of_ne hjs1]
      change Ahat 0 j.succ + (_ + _ + _ + zeroConsMat δA_sub 0 j.succ + E_cancel 0 j.succ) +
        (p + δp_hat) 0 * star ((q + zeroConsVec δq_sub) j.succ) = 0
      rw [hA0j, h1, h2, h3, zeroConsMat_zero_row, h4, hp0, hqj, star_add]; ring
  have hMtail : tailMat M =
      (tailMat Ahat + δA_sub) + rankOne (tailVec p + δp_sub) (tailVec q + δq_sub) := by
    ext i j; simp [M, E_row0, E_cancel, δp_hat]
  rw [charpoly_eq_X_sub_C_mul_tailMat M hMrow0, hM00, hMtail]

private lemma deflation_row0_norms {m : ℕ} (d : Vec (m + 2)) (β : Vec (m + 1))
    (p q : Vec (m + 2)) (ed ep : ℂ) (δq_sub : Vec (m + 1))
    {K' b' R : ℕ} {u ε : ℝ} (hu0 : 0 ≤ u) (hε0 : 0 ≤ ε) (hK'b : K' ≤ b') (hbR : b' ≤ R)
    (hR1 : 1 ≤ R) (hsmall : 1048576 * (R : ℝ) ^ 2 * (((m + 2 : ℕ) : ℝ) + 1) ^ 2 * u ≤ 1)
    (hE01 : ‖β 0 + p 0 * star (q 1)‖ ≤ 2 * ε + 18 * u * ‖hermitianFromGenerators d β p q‖)
    (hed : ‖ed‖ ≤ u * ‖hermitianFromGenerators d β p q‖)
    (hep : ‖ep‖ ≤ 13 * u * ‖p 0‖)
    (hδq_sub : ‖lp2 δq_sub‖ ≤ 2048 * (K' : ℝ) * ((m + 1 : ℕ) : ℝ) * ‖lp2 (tailVec q)‖ * u) :
    let Ahat := hermitianFromGenerators d β p q
    let E_row0 : Mat (m + 2) := rankOne (Pi.single 0 ed) (Pi.single 0 1) +
      rankOne (Pi.single 0 (-(β 0 + p 0 * star (q 1)))) (Pi.single 1 1) +
      rankOne (Pi.single 0 (-ep)) (zeroConsVec (tailVec q))
    let E_cancel : Mat (m + 2) := rankOne (Pi.single 0 (-(p 0 + ep))) (zeroConsVec δq_sub)
    ‖E_row0‖ ≤ 4 * ε + 50 * u * ‖Ahat‖ ∧
      ‖E_cancel‖ ≤ 4 * ε + 8192 * (b' : ℝ) * (((m + 2 : ℕ) : ℝ) + 1) * u * ‖Ahat‖ := by
  intro Ahat E_row0 E_cancel
  let N : ℝ := ((m + 2 : ℕ) : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 2 ≤ m + 2)
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hRN1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 * (N + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR_ge1
    have h2 : (1 : ℝ) ≤ (N + 1) ^ 2 := one_le_pow₀ (by linarith only [hN2])
    nlinarith only [h1, h2]
  have hu16 : u ≤ 1 / 16 := by nlinarith only [hsmall, hRN1, hu0]
  have h18u : 18 * u ≤ 1 := by nlinarith only [hsmall, hRN1, hu0]
  have hrow0 : ‖p 0‖ * ‖lp2 (tailVec q)‖ ≤ ‖Ahat‖ + ‖β 0 + p 0 * star (q 1)‖ :=
    row0_rankOne_tail_bound d β p q
  have hAE01 : ‖Ahat‖ + ‖β 0 + p 0 * star (q 1)‖ ≤ 2 * ‖Ahat‖ + 2 * ε := by
    have : 18 * u * ‖Ahat‖ ≤ ‖Ahat‖ := by nlinarith only [h18u, nnn Ahat]
    linarith only [hE01, this]
  constructor
  · have hEd : ‖rankOne (Pi.single (0 : Fin (m + 2)) ed) (Pi.single 0 1)‖ ≤ u * ‖Ahat‖ := by
      rw [frobenius_norm_rankOne, norm_lp2_single, norm_lp2_single, norm_one, mul_one]; exact hed
    have hEs : ‖rankOne (Pi.single (0 : Fin (m + 2)) (-(β 0 + p 0 * star (q 1))))
        (Pi.single 1 1)‖ ≤ 2 * ε + 18 * u * ‖Ahat‖ := by
      rw [frobenius_norm_rankOne, norm_lp2_single, norm_lp2_single, norm_neg, norm_one, mul_one]
      exact hE01
    have hEep : ‖rankOne (Pi.single (0 : Fin (m + 2)) (-ep)) (zeroConsVec (tailVec q))‖ ≤
        2 * ε + 26 * u * ‖Ahat‖ := by
      rw [frobenius_norm_rankOne, norm_lp2_single, norm_neg, norm_toLp_zeroConsVec]
      have h1 : ‖ep‖ * ‖lp2 (tailVec q)‖ ≤ 13 * u * (2 * ‖Ahat‖ + 2 * ε) :=
        (mlr hep (nnn _)).trans (by
          rw [mul_assoc]; exact mll (hrow0.trans hAE01) (by positivity))
      have h2 : 26 * u * ε ≤ 2 * ε := by nlinarith only [hu16, hε0]
      linarith only [h1, h2]
    have h12 : ‖rankOne (Pi.single (0 : Fin (m + 2)) ed) (Pi.single 0 1) +
        rankOne (Pi.single (0 : Fin (m + 2)) (-(β 0 + p 0 * star (q 1)))) (Pi.single 1 1)‖ ≤
        ‖rankOne (Pi.single (0 : Fin (m + 2)) ed) (Pi.single 0 1)‖ +
        ‖rankOne (Pi.single (0 : Fin (m + 2)) (-(β 0 + p 0 * star (q 1)))) (Pi.single 1 1)‖ :=
      norm_add_le _ _
    have h123 : ‖E_row0‖ ≤
        ‖rankOne (Pi.single (0 : Fin (m + 2)) ed) (Pi.single 0 1) +
          rankOne (Pi.single (0 : Fin (m + 2)) (-(β 0 + p 0 * star (q 1)))) (Pi.single 1 1)‖ +
        ‖rankOne (Pi.single (0 : Fin (m + 2)) (-ep)) (zeroConsVec (tailVec q))‖ :=
      norm_add_le _ _
    nlinarith only [h12, h123, hEd, hEs, hEep, mul_nonneg hu0 (nnn Ahat)]
  · rw [frobenius_norm_rankOne, norm_lp2_single, norm_neg, norm_toLp_zeroConsVec]
    have hp'0 : ‖p 0 + ep‖ ≤ 2 * ‖p 0‖ := by
      have h2 : ‖ep‖ ≤ ‖p 0‖ := hep.trans (by nlinarith only [hu16, nnn (p 0)])
      linarith only [norm_add_le (p 0) ep, h2]
    have h1 : ‖p 0 + ep‖ * ‖lp2 δq_sub‖ ≤
        4096 * (K' : ℝ) * ((m + 1 : ℕ) : ℝ) * u * (2 * ‖Ahat‖ + 2 * ε) := by
      have hm := mul_le_mul hp'0 hδq_sub (nnn _) (by positivity)
      have hmul : 2 * ‖p 0‖ * (2048 * (K' : ℝ) * ((m + 1 : ℕ) : ℝ) * ‖lp2 (tailVec q)‖ * u) =
          4096 * (K' : ℝ) * ((m + 1 : ℕ) : ℝ) * u * (‖p 0‖ * ‖lp2 (tailVec q)‖) := by ring
      have h2 := mll (hrow0.trans hAE01) (show 0 ≤ 4096 * (K' : ℝ) * ((m + 1 : ℕ) : ℝ) * u by
        positivity)
      linarith only [hm, hmul, h2]
    have hc_le : 4096 * (K' : ℝ) * ((m + 1 : ℕ) : ℝ) * u ≤ 4096 * (b' : ℝ) * (N + 1) * u := by
      have hK'b' : (K' : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hK'b
      have hmN : ((m + 1 : ℕ) : ℝ) ≤ N + 1 := by push_cast [N]; linarith only
      have := mlr (mll (mul_le_mul hK'b' hmN (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (show (0 : ℝ) ≤ 4096 by norm_num)) hu0
      linarith only [this]
    have hc_le1 : 4096 * (b' : ℝ) * (N + 1) * u ≤ 1 := by
      have hbR' : (b' : ℝ) ≤ (R : ℝ) := by exact_mod_cast hbR
      have hbR2 : (b' : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith only [hbR', hR_ge1]
      have hNN : N + 1 ≤ (N + 1) ^ 2 := by nlinarith only [hN2]
      have := mlr (mll (mul_le_mul hbR2 hNN (by positivity) (sq_nonneg _))
        (show (0 : ℝ) ≤ 4096 by norm_num)) hu0
      linarith only [this, hsmall]
    have h2 : 4096 * (K' : ℝ) * ((m + 1 : ℕ) : ℝ) * u * (2 * ‖Ahat‖ + 2 * ε) ≤
        4096 * (b' : ℝ) * (N + 1) * u * (2 * ‖Ahat‖ + 2 * ε) :=
      mlr hc_le (by positivity)
    have h3 : 4096 * (b' : ℝ) * (N + 1) * u * (2 * ε) ≤ 4 * ε := by
      have := mlr hc_le1 (show 0 ≤ 2 * ε by positivity); linarith only [this, hε0]
    linarith only [h1, h2, h3]

private lemma quadratic_deltaA_step {a b' k ℓ' N : ℝ} {u ε S W nAhat nδA₁ nE0 nEcan nδAsub : ℝ}
    (ha1 : 1 ≤ a) (hb0 : 0 ≤ b') (hN2 : 2 ≤ N)
    (hu0 : 0 ≤ u) (hε0 : 0 ≤ ε) (hS0 : 0 ≤ S) (hW0 : 0 ≤ W) (hkb : k + b' ≤ a + b')
    (hAhat54 : nAhat ≤ (5 / 4 : ℝ) * W)
    (hδA₁ : nδA₁ ≤ 262144 * a ^ 2 * N ^ 2 * W * u + 3 * k * S)
    (hE0 : nE0 ≤ 4 * ε + 50 * u * nAhat)
    (hEcan : nEcan ≤ 4 * ε + 8192 * b' * (N + 1) * u * nAhat)
    (hδAsub : nδAsub ≤ 1048576 * b' ^ 2 * N ^ 2 * W * u +
      (262144 * a ^ 2 + 786432 * a * b') * N ^ 2 * W * u + 3 * b' * S + 16 * ℓ' * ε) :
    nδA₁ + nE0 + nδAsub + nEcan ≤
      1048576 * (a + b') ^ 2 * (N + 1) ^ 2 * W * u + 3 * (a + b') * S + 16 * (ℓ' + 1) * ε := by
  have hWu0 : 0 ≤ W * u := mul_nonneg hW0 hu0
  have h50 : 50 * u * nAhat ≤ 63 * a ^ 2 * (N + 1) ^ 2 * W * u := by
    have h1 : 50 * u * nAhat ≤ 63 * W * u := by nlinarith [mll hAhat54 hu0]
    have h2 : (1 : ℝ) ≤ a ^ 2 * (N + 1) ^ 2 := by
      have : (1 : ℝ) ≤ a ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ (N + 1) ^ 2 := by nlinarith
      nlinarith
    nlinarith [mlr h2 hWu0]
  have h8192 : 8192 * b' * (N + 1) * u * nAhat ≤ 10240 * a * b' * (N + 1) ^ 2 * W * u := by
    have h1 : 8192 * b' * (N + 1) * u * nAhat ≤ 10240 * b' * (N + 1) * W * u := by
      have := mll hAhat54 (show 0 ≤ 8192 * b' * (N + 1) * u by positivity); linarith
    have h2 : b' * (N + 1) ≤ a * b' * (N + 1) ^ 2 := by
      have := mll (show (1 : ℝ) ≤ a * (N + 1) by nlinarith)
        (show 0 ≤ b' * (N + 1) by positivity); linarith
    nlinarith [mlr h2 hWu0]
  have hcoeff : (524288 * a ^ 2 + 786432 * a * b' + 1048576 * b' ^ 2) * N ^ 2 * W * u ≤
      (524288 * a ^ 2 + 786432 * a * b' + 1048576 * b' ^ 2) * (N + 1) ^ 2 * W * u :=
    mlr (mlr (mll (show N ^ 2 ≤ (N + 1) ^ 2 by nlinarith) (by positivity)) hW0) hu0
  have ha2_0 : 0 ≤ a ^ 2 * (N + 1) ^ 2 * W * u := by positivity
  have hab_0 : 0 ≤ a * b' * (N + 1) ^ 2 * W * u := by positivity
  have hS_le : 3 * k * S + 3 * b' * S ≤ 3 * (a + b') * S := by nlinarith
  have hexp : 1048576 * (a + b') ^ 2 * (N + 1) ^ 2 * W * u =
      1048576 * a ^ 2 * (N + 1) ^ 2 * W * u + 2097152 * a * b' * (N + 1) ^ 2 * W * u +
      1048576 * b' ^ 2 * (N + 1) ^ 2 * W * u := by ring
  linarith

private lemma linear_deltaP_step {k b' N u np nep nδp₁ nδpsub : ℝ}
    (hk0 : 0 ≤ k) (hb0 : 0 ≤ b') (hN2 : 2 ≤ N) (hu0 : 0 ≤ u) (hnp0 : 0 ≤ np)
    (hsmall : 1048576 * (k + 1 + b') ^ 2 * (N + 1) ^ 2 * u ≤ 1)
    (hδp₁ : nδp₁ ≤ 8192 * k * N * np * u) (hep : nep ≤ 13 * u * (np + nδp₁))
    (hδpsub : nδpsub ≤ 16384 * b' * (N - 1) * (np + nδp₁) * u) :
    nδp₁ + nep + nδpsub ≤ 16384 * (k + 1 + b') * N * np * u := by
  have h8192 : 8192 * k * N * u ≤ 1 := by
    have := mul_le_mul (show k ≤ (k + 1 + b') ^ 2 by nlinarith)
      (show N ≤ (N + 1) ^ 2 by nlinarith) (by positivity) (sq_nonneg _)
    nlinarith
  have h16384 : 16384 * b' * (N - 1) * u ≤ 1 := by
    have := mul_le_mul (show b' ≤ (k + 1 + b') ^ 2 by nlinarith)
      (show N - 1 ≤ (N + 1) ^ 2 by nlinarith) (by linarith) (sq_nonneg _)
    nlinarith
  have hep_le : nep ≤ 26 * N * np * u := by
    have h1 : np + nδp₁ ≤ 2 * np := by linarith [mlr h8192 hnp0]
    have h2 : nep ≤ 26 * np * u := by linarith [mll h1 (show 0 ≤ 13 * u by positivity)]
    have h3 : 26 * np * u ≤ 26 * N * np * u := by nlinarith [mul_nonneg hnp0 hu0]
    exact h2.trans h3
  have hpsub_le : nδpsub ≤ (16384 * b' * N + 8192 * k * N) * np * u := by
    have h1 := mlr (mll (add_le_add_left hδp₁ np)
      (show 0 ≤ 16384 * b' * (N - 1) by nlinarith)) hu0
    have hcross : (16384 * b' * (N - 1) * u) * (8192 * k * N * np * u) ≤
        8192 * k * N * np * u := by
      simpa using mlr h16384 (show 0 ≤ 8192 * k * N * np * u by positivity)
    have hlin : 16384 * b' * (N - 1) * np * u ≤ 16384 * b' * N * np * u :=
      mlr (mlr (mll (show N - 1 ≤ N by linarith) (show 0 ≤ 16384 * b' by positivity)) hnp0) hu0
    linarith
  have hNp0 : 0 ≤ N * np * u := by positivity
  linarith

private lemma linear_deltaQ_step {k K' b' N u nq nδq₁ nδqsub : ℝ}
    (hk0 : 0 ≤ k) (hK'0 : 0 ≤ K') (hK'b : K' ≤ b') (hN2 : 2 ≤ N) (hu0 : 0 ≤ u) (hnq0 : 0 ≤ nq)
    (hsmall : 1048576 * (k + 1 + b') ^ 2 * (N + 1) ^ 2 * u ≤ 1)
    (hδq₁ : nδq₁ ≤ 1024 * k * N * nq * u)
    (hδqsub : nδqsub ≤ 2048 * K' * (N - 1) * (nq + nδq₁) * u) :
    nδq₁ + nδqsub ≤ 2048 * (k + K') * N * nq * u := by
  have h2048 : 2048 * K' * (N - 1) * u ≤ 1 := by
    have := mul_le_mul (show K' ≤ (k + 1 + b') ^ 2 by nlinarith)
      (show N - 1 ≤ (N + 1) ^ 2 by nlinarith) (by linarith) (sq_nonneg _)
    nlinarith
  have h1 := mlr (mll (add_le_add_left hδq₁ nq) (show 0 ≤ 2048 * K' * (N - 1) by nlinarith)) hu0
  have hcross : (2048 * K' * (N - 1) * u) * (1024 * k * N * nq * u) ≤ 1024 * k * N * nq * u := by
    simpa using mlr h2048 (show 0 ≤ 1024 * k * N * nq * u by positivity)
  have hlin : 2048 * K' * (N - 1) * nq * u ≤ 2048 * K' * N * nq * u :=
    mlr (mlr (mll (show N - 1 ≤ N by linarith) (show 0 ≤ 2048 * K' by positivity)) hnq0) hu0
  linarith

/-! ### 1. Unified Inductive Prefix Backward Stability -/

/-- Unified componentwise backward stability for the first `ℓ ≤ n` eigenvalues computed by
Algorithm 3 (`b = false`) or Algorithm 4 (`b = true`) on an off-diagonally Hermitian matrix `A`
with `A + rankOne p q` lower Hessenberg. -/
theorem runQR_prefix_backstab (b : Bool) {n ℓ : ℕ} (hℓ : ℓ ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsOffDiagHermitian A)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg)
    (run : QRRun b n) {u ε μMax : ℝ} (hu0 : 0 ≤ u) (hε0 : 0 ≤ ε) (hμ0 : 0 ≤ μMax)
    (hrun : run.BoundedBy u)
    (hconv : IsConvergedPrefix b ε (Matrix.diag A) (superdiag A) p q run ℓ)
    (hμ : prefixMaxTotalShift b (Matrix.diag A) (superdiag A) p q run ℓ ≤ μMax)
    (hsmall : 1048576 * (((prefixSteps run ℓ + ℓ : ℕ) : ℝ) ^ 2) * (((n : ℝ) + 1) ^ 2) * u ≤ 1) :
    let K := prefixSteps run ℓ
    let R := K + ℓ
    let evals := runQR b (Matrix.diag A) (superdiag A) p q run
    ∃ (δA : Matrix (Fin n) (Fin n) ℂ) (δp δq : Fin n → ℂ),
      let Mpert := (A + δA) + rankOne (p + δp) (q + δq)
      (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (evals ⟨i.1, by omega⟩))) ∣ Mpert.charpoly ∧
      (∀ i : Fin n, (i : ℕ) < ℓ → Mpert.charpoly.IsRoot (evals i)) ∧
      ‖δA‖ ≤ 1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 *
        (‖A‖ + Real.sqrt n * μMax + 3 * (R : ℝ) * ‖skewDiagPart A‖) * u +
        3 * (R : ℝ) * ‖skewDiagPart A‖ + 16 * (ℓ : ℝ) * ε ∧
      ‖WithLp.toLp 2 δp‖ ≤ 16384 * (R : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 p‖ * u ∧
      ‖WithLp.toLp 2 δq‖ ≤ 2048 * (K : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  induction run generalizing ℓ with
  | zero =>
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0; refine ⟨0, 0, 0, by simp, fun i hi ↦ by omega, ?_, ?_, ?_⟩ <;> simp
  | one eig0 =>
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
    · refine ⟨0, 0, 0, by simp, fun i hi ↦ by omega, ?_, ?_, ?_⟩ <;> simp
    · have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      have hu1 : u ≤ 1 := by
        simp only [prefixSteps_one_dim, zero_add, Nat.cast_one, one_pow] at hsmall
        norm_num at hsmall; linarith
      obtain ⟨ed, ep, hed, hep, heval⟩ :=
        exists_evalEigExtract_split hu0 hu1 hrun (d := A 0 0) (p := p 0) (q := q 0)
      let δA : Mat 1 := Matrix.of fun _ _ ↦ ed
      let δp : Vec 1 := fun _ ↦ ep
      have hM : ((A + δA) + rankOne (p + δp) (q + 0)).charpoly =
          Polynomial.X - Polynomial.C (runQR b A.diag (superdiag A) p q (.one eig0) 0) := by
        rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, runQR_one]
        congr 2; simp [δA, δp, heval]
      have hdvd : (∏ i : Fin 1, (Polynomial.X -
          Polynomial.C (runQR b A.diag (superdiag A) p q (.one eig0) ⟨i.1, by omega⟩))) ∣
          ((A + δA) + rankOne (p + δp) (q + 0)).charpoly := by rw [Fin.prod_univ_one, hM]
      have hδA_n : ‖δA‖ = ‖ed‖ := by
        rw [← sq_eq_sq₀ (nnn _) (nnn _), sq_frob_eq, Fin.sum_univ_one, Fin.sum_univ_one]; rfl
      have hδp_n : ‖lp2 δp‖ = ‖ep‖ := by
        rw [← sq_eq_sq₀ (nnn _) (nnn _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      refine ⟨δA, δp, 0, hdvd, isRoot_of_prod_X_sub_C_dvd hℓ hdvd, ?_, ?_, by simp⟩
      · simp only [prefixSteps_one_dim, zero_add, Nat.cast_one, one_pow, mul_one]
        have h1 : ‖δA‖ ≤ u * ‖A‖ :=
          hδA_n.symm ▸ hed.trans (mll (norm_apply_le_frobenius_norm A 0 0) hu0)
        have h2 : 0 ≤ Real.sqrt 1 * μMax + 3 * ‖skewDiagPart A‖ := by positivity
        nlinarith only [h1, h2, hu0, hε0, nnn A, nnn (skewDiagPart A)]
      · simp only [prefixSteps_one_dim, zero_add, Nat.cast_one, mul_one]
        have h1 : ‖lp2 δp‖ ≤ 13 * u * ‖lp2 p‖ :=
          hδp_n.symm ▸ hep.trans (mll (PiLp.norm_apply_le (lp2 p) 0) (by positivity))
        nlinarith only [h1, hu0, nnn (lp2 p)]
  | @succ m k steps addBack checks eig rest ih =>
    rcases ℓ with _ | ℓ'
    · refine ⟨0, 0, 0, by simp, fun i hi ↦ by omega, ?_, ?_, ?_⟩ <;> simp
    · dsimp only
      let N : ℕ := m + 2
      let K' : ℕ := prefixSteps rest ℓ'
      let K : ℕ := k + K'
      let a : ℕ := k + 1
      let b' : ℕ := K' + ℓ'
      let R : ℕ := K + (ℓ' + 1)
      have hK_eq : prefixSteps (.succ k steps addBack checks eig rest) (ℓ' + 1) = K :=
        prefixSteps_succ steps addBack checks eig rest ℓ'
      have hR_ab : (R : ℝ) = (a : ℝ) + (b' : ℝ) := by
        exact_mod_cast (by dsimp [R, K, a, b']; omega : R = a + b')
      have hR_kb : (R : ℝ) = (k : ℝ) + 1 + (b' : ℝ) := by
        exact_mod_cast (by dsimp [R, K, b']; omega : R = k + 1 + b')
      have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
      have hsmall' : 1048576 * (R : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 * u ≤ 1 := by
        rw [hK_eq] at hsmall; exact hsmall
      have hRN_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR_ge1
        have h2 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith only [hN_ge2])
        nlinarith only [h1, h2]
      have hu16 : u ≤ 1 / 16 := by nlinarith only [hsmall', hRN_ge1, hu0]
      have huk : 262144 * ((k : ℝ) + 1) ^ 2 * (((m + 2 : ℕ) : ℝ) + 1) ^ 2 * u ≤ 1 := by
        have hka : ((k : ℝ) + 1) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity)
          (by rw [hR_kb]; linarith only [Nat.cast_nonneg (α := ℝ) b']) 2
        have h1 := mlr (mlr hka (sq_nonneg ((N : ℝ) + 1))) hu0
        linarith only [h1, hsmall']
      have hconv' := (isConvergedPrefix_succ ε A.diag (superdiag A) p q steps addBack checks eig
        rest ℓ').mp hconv
      let out := runQRStage b k steps addBack A.diag (superdiag A) p q
      let Ahat := hermitianFromGenerators out.d out.β out.p out.q
      let A_sub := tailMat Ahat
      let p_sub := tailVec out.p
      let q_sub := tailVec out.q
      obtain ⟨hμrest, U₁, δA₁, δp₁, δq₁, hU₁, hAhat_eq, hp_eq, hq_eq, hδA₁, hskew₁, hδp₁, hδq₁⟩ :=
        runQRStage_backstab hA hH hu0 huk hμ0 steps addBack checks eig rest hrun.1 hrun.2.1 hμ
      have hE01 : ‖out.β (0 : Fin (m + 1)) + out.p 0 * star (out.q 1)‖ ≤
          2 * ε + 18 * u * ‖Ahat‖ := by
        have hraw := norm_add_mul_star_le_of_evalSubDiagCheck_lt hu0 hu16
          (hrun.2.2.1 (Fin.last k)) hconv'.2.1
        have hβ0 : ‖out.β (0 : Fin (m + 1))‖ ≤ ‖Ahat‖ := by
          have h01 : Ahat 0 1 = out.β (0 : Fin (m + 1)) :=
            hermitianFromGenerators_apply_of_eq_succ _ _ _ _ (by simp)
          exact h01 ▸ norm_apply_le_frobenius_norm Ahat 0 1
        linarith only [hraw, mll hβ0 hu0]
      obtain ⟨ed, ep, hed_raw, hep_raw, heig_eq⟩ := exists_evalEigExtract_split hu0
        (by linarith only [hu16]) hrun.2.2.2.1 (d := out.d 0) (p := out.p 0) (q := out.q 0)
      have hed : ‖ed‖ ≤ u * ‖Ahat‖ := hed_raw.trans (mll ((hermitianFromGenerators_apply_diag
        out.d out.β out.p out.q 0) ▸ norm_apply_le_frobenius_norm Ahat 0 0) hu0)
      -- IH on deflated (m + 1) × (m + 1) subproblem
      have hA_sub_herm : IsOffDiagHermitian A_sub :=
        isOffDiagHermitian_tailMat (isOffDiagHermitian_iff.mpr fun _ _ hij ↦
          hermitianFromGenerators_apply_eq_star_of_ne _ _ _ _ hij)
      have hH_sub : (A_sub + rankOne p_sub q_sub).IsLowerHessenberg :=
        tailMat_add_rankOne_isLowerHessenberg (hermitianFromGenerators_add_rankOne_isLowerHessenberg
          out.d out.β out.p out.q)
      have hdiag_sub : Matrix.diag A_sub = tailVec out.d := by
        rw [diag_tailMat, diag_hermitianFromGenerators]
      have hsup_sub : superdiag A_sub = tailSub out.β := by
        rw [superdiag_tailMat, superdiag_hermitianFromGenerators]
      have hm1N : (((m + 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by push_cast [N]; ring
      have hN_sq_le : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg N) (by linarith only) 2
      have hb_sq_le : (b' : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg b') (by exact_mod_cast (by omega : b' ≤ R)) 2
      have hbN_u : 1048576 * (b' : ℝ) ^ 2 * (N : ℝ) ^ 2 * u ≤ 1 := by
        have h1 := mlr (mll (mul_le_mul hb_sq_le hN_sq_le (sq_nonneg _) (sq_nonneg _))
          (show (0 : ℝ) ≤ 1048576 by norm_num)) hu0
        linarith only [h1, hsmall']
      obtain ⟨δA_sub, δp_sub, δq_sub, hdvd_sub, _, hδA_sub, hδp_sub, hδq_sub⟩ :=
        ih (ℓ := ℓ') (by omega) hA_sub_herm hH_sub hrun.2.2.2.2
          (by simpa only [hdiag_sub, hsup_sub] using hconv'.2.2)
          (by simpa only [hdiag_sub, hsup_sub] using hμrest) (by simpa only [hm1N] using hbN_u)
      -- Assemble lifted perturbation and verify charpoly divisibility
      let E_row0 : Mat (m + 2) := rankOne (Pi.single 0 ed) (Pi.single 0 1) +
        rankOne (Pi.single 0 (-(out.β (0 : Fin (m + 1)) + out.p 0 * star (out.q 1))))
          (Pi.single 1 1) +
        rankOne (Pi.single 0 (-ep)) (zeroConsVec q_sub)
      let E_cancel : Mat (m + 2) := rankOne (Pi.single 0 (-(out.p 0 + ep))) (zeroConsVec δq_sub)
      let δA_hat : Mat (m + 2) := E_row0 + zeroConsMat δA_sub + E_cancel
      let δp_hat : Vec (m + 2) := Pi.single 0 ep + zeroConsVec δp_sub
      let δq_hat : Vec (m + 2) := zeroConsVec δq_sub
      let δA : Mat (m + 2) := δA₁ + U₁ᴴ * δA_hat * U₁
      let δp : Vec (m + 2) := δp₁ + U₁ᴴ *ᵥ δp_hat
      let δq : Vec (m + 2) := δq₁ + U₁ᴴ *ᵥ δq_hat
      have hM_conj : U₁ * ((A + δA) + rankOne (p + δp) (q + δq)) * U₁ᴴ =
          (Ahat + δA_hat) + rankOne (out.p + δp_hat) (out.q + δq_hat) := by
        have hUm := u_mul_ct hU₁
        have hA_c : U₁ * (A + δA) * U₁ᴴ = Ahat + δA_hat := by
          dsimp only [δA]
          rw [show A + (δA₁ + U₁ᴴ * δA_hat * U₁) = (A + δA₁) + U₁ᴴ * δA_hat * U₁ by abel,
            Matrix.mul_add, Matrix.add_mul, ← hAhat_eq]
          congr 1; simp only [Matrix.mul_assoc, hUm, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hUm, Matrix.one_mul]
        have hp_c : U₁ *ᵥ (p + δp) = out.p + δp_hat := by
          dsimp only [δp]
          rw [show p + (δp₁ + U₁ᴴ *ᵥ δp_hat) = (p + δp₁) + U₁ᴴ *ᵥ δp_hat by abel,
            mulVec_add, ← hp_eq, mulVec_mulVec, hUm, one_mulVec]
        have hq_c : U₁ *ᵥ (q + δq) = out.q + δq_hat := by
          dsimp only [δq]
          rw [show q + (δq₁ + U₁ᴴ *ᵥ δq_hat) = (q + δq₁) + U₁ᴴ *ᵥ δq_hat by abel,
            mulVec_add, ← hq_eq, mulVec_mulVec, hUm, one_mulVec]
        rw [Matrix.mul_add, Matrix.add_mul, hA_c, mul_rankOne_conjTranspose, hp_c, hq_c]
      have hdvd : (∏ i : Fin (ℓ' + 1), (Polynomial.X - Polynomial.C
          (runQR b A.diag (superdiag A) p q (.succ k steps addBack checks eig rest)
            ⟨i.1, by omega⟩))) ∣ ((A + δA) + rankOne (p + δp) (q + δq)).charpoly := by
        have hchar : ((A + δA) + rankOne (p + δp) (q + δq)).charpoly =
            ((Ahat + δA_hat) + rankOne (out.p + δp_hat) (out.q + δq_hat)).charpoly := by
          rw [← hM_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, u_ct_mul hU₁, Matrix.one_mul]
        have hM_char : ((Ahat + δA_hat) + rankOne (out.p + δp_hat) (out.q + δq_hat)).charpoly =
            (Polynomial.X - Polynomial.C (evalEigExtract (out.d 0) (out.p 0) (out.q 0) eig)) *
              ((A_sub + δA_sub) + rankOne (p_sub + δp_sub) (q_sub + δq_sub)).charpoly :=
          deflation_row0_charpoly out.d out.β out.p out.q ed ep δA_sub δp_sub δq_sub eig heig_eq
        rw [hchar, hM_char, Fin.prod_univ_succ, runQR_succ]
        refine mul_dvd_mul_left _ (dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun x _ ↦ ?_)
          (by simpa only [hdiag_sub, hsup_sub] using hdvd_sub))
        have hidx : (⟨(x.succ : Fin (ℓ' + 1)).1, Nat.lt_of_lt_of_le x.succ.isLt hℓ⟩ : Fin (m + 2)) =
            Fin.succ (⟨x.1, Nat.lt_of_succ_lt_succ
              (Nat.lt_of_lt_of_le (Nat.succ_lt_succ x.isLt) hℓ)⟩ : Fin (m + 1)) :=
          Fin.ext (Fin.val_succ x)
        rw [hidx, Fin.cons_succ]
      -- Close the three norm bounds via telescoping helpers
      obtain ⟨hE_row0_n, hE_can_n⟩ := deflation_row0_norms out.d out.β out.p out.q ed ep δq_sub
        hu0 hε0 (by omega : K' ≤ b') (by omega : b' ≤ R) (by omega : 1 ≤ R) hsmall'
        hE01 hed hep_raw hδq_sub
      let S : ℝ := ‖skewDiagPart A‖
      let W : ℝ := ‖A‖ + Real.sqrt N * μMax + 3 * (R : ℝ) * S
      have hS0 : 0 ≤ S := nnn _
      have hW0 : 0 ≤ W := by positivity
      have hkR : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : k ≤ R)
      have hM1_le_W : ‖A‖ + Real.sqrt (m + 2 : ℕ) * μMax + 3 * (k : ℝ) * S ≤ W := by
        dsimp [W, N]; nlinarith only [hkR, hS0]
      have hka_eq : (k : ℝ) + 1 = (a : ℝ) := by simp [a]
      have hδA₁_W : ‖δA₁‖ ≤ 262144 * (a : ℝ) ^ 2 * (N : ℝ) ^ 2 * W * u + 3 * (k : ℝ) * S := by
        rw [hka_eq] at hδA₁
        have h1 := mlr (mll hM1_le_W (show 0 ≤ 262144 * (a : ℝ) ^ 2 * (N : ℝ) ^ 2 by positivity))
          hu0
        linarith only [hδA₁, h1]
      have hS_sub_le : ‖skewDiagPart A_sub‖ ≤ S + 131072 * (a : ℝ) * (N : ℝ) ^ 2 * W * u := by
        rw [hka_eq] at hskew₁
        have h1 := mlr (mll hM1_le_W (show 0 ≤ 131072 * (a : ℝ) * (N : ℝ) ^ 2 by positivity)) hu0
        have h2 := frobenius_norm_skewDiagPart_tailMat_le Ahat
        linarith only [hskew₁, h1, h2]
      have hAhat_raw : ‖Ahat‖ ≤ ‖A‖ + 3 * (k : ℝ) * S +
          262144 * (a : ℝ) ^ 2 * (N : ℝ) ^ 2 * W * u := by
        have h1 : ‖Ahat‖ ≤ ‖A‖ + ‖δA₁‖ := (hAhat_eq ▸ u_conj_n hU₁ (A + δA₁)) ▸ norm_add_le A δA₁
        linarith only [h1, hδA₁_W]
      have hAhat_54 : ‖Ahat‖ ≤ (5 / 4 : ℝ) * W := by
        have ha_sq : (a : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast (by omega : a ≤ R)) 2
        have h262 : 262144 * (a : ℝ) ^ 2 * (N : ℝ) ^ 2 * u ≤ 1 / 4 := by
          have := mlr (mll (mul_le_mul ha_sq hN_sq_le (sq_nonneg _) (sq_nonneg _))
            (show (0 : ℝ) ≤ 262144 by norm_num)) hu0
          linarith only [this, hsmall']
        have h1 : ‖A‖ + 3 * (k : ℝ) * S ≤ W := by
          dsimp [W]; nlinarith only [hkR, hS0, mul_nonneg (Real.sqrt_nonneg N) hμ0]
        linarith only [hAhat_raw, h1, mlr h262 hW0]
      have hδA_sub_bound : ‖δA_sub‖ ≤ 1048576 * (b' : ℝ) ^ 2 * (N : ℝ) ^ 2 * W * u +
          (262144 * (a : ℝ) ^ 2 + 786432 * (a : ℝ) * (b' : ℝ)) * (N : ℝ) ^ 2 * W * u +
          3 * (b' : ℝ) * S + 16 * (ℓ' : ℝ) * ε := by
        have h3S : 3 * (b' : ℝ) * ‖skewDiagPart A_sub‖ ≤
            3 * (b' : ℝ) * S + 393216 * (a : ℝ) * (b' : ℝ) * (N : ℝ) ^ 2 * W * u := by
          have := mll hS_sub_le (show 0 ≤ 3 * (b' : ℝ) by positivity); linarith only [this]
        have hW_sub : ‖A_sub‖ + Real.sqrt (m + 1 : ℕ) * μMax +
            3 * (b' : ℝ) * ‖skewDiagPart A_sub‖ ≤ W +
            (262144 * (a : ℝ) ^ 2 + 393216 * (a : ℝ) * (b' : ℝ)) * (N : ℝ) ^ 2 * W * u := by
          have hsqrt : Real.sqrt (m + 1 : ℕ) * μMax ≤ Real.sqrt N * μMax :=
            mlr (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m + 1 ≤ N))) hμ0
          have hSsum : 3 * (k : ℝ) * S + 3 * (b' : ℝ) * S ≤ 3 * (R : ℝ) * S := by
            nlinarith only [show (k : ℝ) + (b' : ℝ) ≤ (R : ℝ) by exact_mod_cast (by omega : k + b' ≤
              R),
              hS0]
          dsimp only [W]
          linarith only [frobenius_norm_tailMat_le Ahat, hAhat_raw, hsqrt, h3S, hSsum]
        have h1 : ‖δA_sub‖ ≤ 1048576 * (b' : ℝ) ^ 2 * (N : ℝ) ^ 2 *
            (‖A_sub‖ + Real.sqrt (m + 1 : ℕ) * μMax + 3 * (b' : ℝ) * ‖skewDiagPart A_sub‖) * u +
            3 * (b' : ℝ) * ‖skewDiagPart A_sub‖ + 16 * (ℓ' : ℝ) * ε := by
          simpa only [hm1N] using hδA_sub
        have hm := mlr (mll hW_sub (show 0 ≤ 1048576 * (b' : ℝ) ^ 2 * (N : ℝ) ^ 2 by positivity))
          hu0
        have hcross : (1048576 * (b' : ℝ) ^ 2 * (N : ℝ) ^ 2 * u) *
            ((262144 * (a : ℝ) ^ 2 + 393216 * (a : ℝ) * (b' : ℝ)) * (N : ℝ) ^ 2 * W * u) ≤
            (262144 * (a : ℝ) ^ 2 + 393216 * (a : ℝ) * (b' : ℝ)) * (N : ℝ) ^ 2 * W * u := by
          simpa only [one_mul] using mlr hbN_u
            (show 0 ≤ (262144 * (a : ℝ) ^ 2 + 393216 * (a : ℝ) * (b' : ℝ)) *
              (N : ℝ) ^ 2 * W * u by positivity)
        linarith only [h1, hm, hcross, h3S]
      have hδA_total : ‖δA‖ ≤ 1048576 * (R : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 * W * u +
          3 * (R : ℝ) * S + 16 * ((ℓ' + 1 : ℕ) : ℝ) * ε := by
        have htri : ‖δA‖ ≤ ‖δA₁‖ + ‖E_row0‖ + ‖δA_sub‖ + ‖E_cancel‖ := by
          have h1 : ‖δA‖ ≤ ‖δA₁‖ + ‖δA_hat‖ := by
            rw [← u_ct_conj_n hU₁ δA_hat]; exact norm_add_le _ _
          have h2 : ‖δA_hat‖ ≤ ‖E_row0 + zeroConsMat δA_sub‖ + ‖E_cancel‖ :=
            norm_add_le (E_row0 + zeroConsMat δA_sub) E_cancel
          have h3 : ‖E_row0 + zeroConsMat δA_sub‖ ≤ ‖E_row0‖ + ‖zeroConsMat δA_sub‖ :=
            norm_add_le E_row0 (zeroConsMat δA_sub)
          rw [frobenius_norm_zeroConsMat] at h3; linarith only [h1, h2, h3]
        have hstep := quadratic_deltaA_step (by exact_mod_cast (by omega : 1 ≤ a))
          (Nat.cast_nonneg b') hN_ge2 hu0 hε0 hS0 hW0
          (by rw [← hR_ab]; exact_mod_cast (by omega : k + b' ≤ R))
          hAhat_54 hδA₁_W hE_row0_n hE_can_n hδA_sub_bound
        rw [hR_ab, show ((ℓ' + 1 : ℕ) : ℝ) = (ℓ' : ℝ) + 1 by push_cast; ring]
        exact htri.trans hstep
      have hδp_total : ‖lp2 δp‖ ≤ 16384 * (R : ℝ) * (N : ℝ) * ‖lp2 p‖ * u := by
        have htri : ‖lp2 δp‖ ≤ ‖lp2 δp₁‖ + ‖ep‖ + ‖lp2 δp_sub‖ := by
          have h1 : ‖lp2 δp‖ ≤ ‖lp2 δp₁‖ + ‖lp2 δp_hat‖ := by
            rw [← norm_toLp_unitary_mulVec (u_ct hU₁) δp_hat]; exact norm_lp2_add_le _ _
          have h2 : ‖lp2 δp_hat‖ ≤ ‖ep‖ + ‖lp2 δp_sub‖ := by
            simpa only [norm_lp2_single, norm_toLp_zeroConsVec] using
              norm_lp2_add_le (Pi.single 0 ep : Vec (m + 2)) (zeroConsVec δp_sub)
          linarith only [h1, h2]
        have hp_out : ‖lp2 out.p‖ ≤ ‖lp2 p‖ + ‖lp2 δp₁‖ := by
          rw [hp_eq, norm_toLp_unitary_mulVec hU₁]; exact norm_lp2_add_le p δp₁
        have hep_le : ‖ep‖ ≤ 13 * u * (‖lp2 p‖ + ‖lp2 δp₁‖) :=
          hep_raw.trans (mll ((PiLp.norm_apply_le (lp2 out.p) 0).trans hp_out) (by positivity))
        have hpsub_le : ‖lp2 δp_sub‖ ≤
            16384 * (b' : ℝ) * ((N : ℝ) - 1) * (‖lp2 p‖ + ‖lp2 δp₁‖) * u := by
          rw [show (N : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast [N]; ring]
          exact hδp_sub.trans (mlr (mll ((norm_toLp_tailVec_le out.p).trans hp_out)
            (by positivity)) hu0)
        rw [hR_kb]
        exact htri.trans (linear_deltaP_step (Nat.cast_nonneg k) (Nat.cast_nonneg b') hN_ge2 hu0
          (nnn (lp2 p)) (hR_kb ▸ hsmall') hδp₁ hep_le hpsub_le)
      have hδq_total : ‖lp2 δq‖ ≤ 2048 * (K : ℝ) * (N : ℝ) * ‖lp2 q‖ * u := by
        have htri : ‖lp2 δq‖ ≤ ‖lp2 δq₁‖ + ‖lp2 δq_sub‖ := by
          have h1 := norm_lp2_add_le δq₁ (U₁ᴴ *ᵥ δq_hat)
          rwa [norm_toLp_unitary_mulVec (u_ct hU₁), norm_toLp_zeroConsVec] at h1
        have hq_out : ‖lp2 out.q‖ ≤ ‖lp2 q‖ + ‖lp2 δq₁‖ := by
          rw [hq_eq, norm_toLp_unitary_mulVec hU₁]; exact norm_lp2_add_le q δq₁
        have hqsub_le : ‖lp2 δq_sub‖ ≤
            2048 * (K' : ℝ) * ((N : ℝ) - 1) * (‖lp2 q‖ + ‖lp2 δq₁‖) * u := by
          rw [show (N : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast [N]; ring]
          exact hδq_sub.trans (mlr (mll ((norm_toLp_tailVec_le out.q).trans hq_out)
            (by positivity)) hu0)
        rw [show (K : ℝ) = (k : ℝ) + (K' : ℝ) by simp [K]]
        exact htri.trans (linear_deltaQ_step (Nat.cast_nonneg k) (Nat.cast_nonneg K')
          (by exact_mod_cast (by omega : K' ≤ b')) hN_ge2 hu0 (nnn (lp2 q))
          (hR_kb ▸ hsmall') hδq₁ hqsub_le)
      refine ⟨δA, δp, δq, hdvd, isRoot_of_prod_X_sub_C_dvd hℓ hdvd, ?_, ?_, ?_⟩
      · simpa only [hK_eq] using hδA_total
      · simpa only [hK_eq] using hδp_total
      · simpa only [hK_eq] using hδq_total

/-! ### 2. Theorems 4.6 and 4.7 (`thm_qrunshift`, `thm_qrshift`) -/

private lemma charpoly_eq_prod_of_dvd {n : ℕ} (M : Mat n) (evals : Fin n → ℂ)
    (hdvd : (∏ i : Fin n, (Polynomial.X - Polynomial.C (evals ⟨i.1, i.2⟩))) ∣ M.charpoly) :
    M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (evals i)) := by
  have hP_monic : (∏ i : Fin n, (Polynomial.X - Polynomial.C (evals i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : (∏ i : Fin n, (Polynomial.X - Polynomial.C (evals i))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic M.charpoly_monic
    (by simpa only [Fin.eta] using hdvd)
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hP_deg])

private lemma prefixMaxTotalShift_false {n : ℕ} (d : Vec n) (β : Fin (n - 1) → ℂ)
    (p q : Vec n) (run : QRRun false n) (ℓ : ℕ) :
    prefixMaxTotalShift false d β p q run ℓ = 0 := by
  cases run <;> rfl

private lemma prefixMaxTotalShift_nonneg : ∀ (b : Bool) {n : ℕ} (d : Vec n) (β : Fin (n - 1) → ℂ)
    (p q : Vec n) (run : QRRun b n) (ℓ : ℕ), 0 ≤ prefixMaxTotalShift b d β p q run ℓ
  | false, _, _, _, _, _, run, ℓ => by rw [prefixMaxTotalShift_false]
  | true, 0, _, _, _, _, .zero, _ => le_rfl
  | true, 1, _, _, _, _, .one _, _ => le_rfl
  | true, _ + 2, _, _, _, _, _, 0 => le_rfl
  | true, _ + 2, _, _, _, _, .succ _ _ _ _ _ rest, ℓ + 1 =>
    le_max_of_le_right (prefixMaxTotalShift_nonneg true _ _ _ _ rest ℓ)

/-- **Theorem 4.6 (`\label{thm:qrunshift}`)**: Componentwise backward stability of explicit
unshifted structured QR (Algorithm 3, repaired Line 6). -/
theorem thm_qrunshift {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg)
    (run : QRRun false n) {u ε cε : ℝ} (hu0 : 0 ≤ u) (hε0 : 0 ≤ ε)
    (hε : ε ≤ cε * ‖A‖ * u) (hrun : run.BoundedBy u)
    (hconv : IsConvergedPrefix false ε (Matrix.diag A) (superdiag A) p q run n)
    (hsmall : 1048576 * (((run.totalSteps + n : ℕ) : ℝ) ^ 2) * (((n : ℝ) + 1) ^ 2) * u ≤ 1) :
    let evals := algQRNoShift (Matrix.diag A) (superdiag A) p q run
    ∃ (δA : Matrix (Fin n) (Fin n) ℂ) (δp δq : Fin n → ℂ),
      let Mpert := (A + δA) + rankOne (p + δp) (q + δq)
      Mpert.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (evals i)) ∧
      (∀ i : Fin n, Mpert.charpoly.IsRoot (evals i)) ∧
      ‖δA‖ ≤ (1048576 * ((run.totalSteps + n : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 +
        16 * (n : ℝ) * cε) * ‖A‖ * u ∧
      ‖WithLp.toLp 2 δp‖ ≤
        16384 * ((run.totalSteps + n : ℕ) : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 p‖ * u ∧
      ‖WithLp.toLp 2 δq‖ ≤ 2048 * (run.totalSteps : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  obtain ⟨δA, δp, δq, hdvd, hroots, hδA, hδp, hδq⟩ :=
    runQR_prefix_backstab false le_rfl (IsHermitian.isOffDiagHermitian hA) hH run hu0 hε0 le_rfl
      hrun hconv (prefixMaxTotalShift_false _ _ _ _ _ _).le hsmall
  have hskew : ‖skewDiagPart A‖ = 0 := by rw [skewDiagPart_eq_zero_of_isHermitian hA, norm_zero]
  refine ⟨δA, δp, δq, charpoly_eq_prod_of_dvd _ _ hdvd, fun i ↦ hroots i i.2, ?_, hδp, hδq⟩
  rw [hskew] at hδA
  have h16 := mll hε (show 0 ≤ 16 * (n : ℝ) by positivity)
  change ‖δA‖ ≤ (1048576 * ((prefixSteps run n + n : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 +
    16 * (n : ℝ) * cε) * ‖A‖ * u
  linarith

/-- **Theorem 4.7 (`\label{thm:qrshift}`)**: Componentwise backward stability of the first `ℓ ≤ n`
eigenvalues computed by explicit shifted structured QR (Algorithm 4). -/
theorem thm_qrshift {n ℓ : ℕ} (hℓ : ℓ ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg)
    (run : QRRun true n) {u ε cε : ℝ} (hu0 : 0 ≤ u) (hε0 : 0 ≤ ε)
    (hε : ε ≤ cε * ‖A‖ * u) (hrun : run.BoundedBy u)
    (hconv : IsConvergedPrefix true ε (Matrix.diag A) (superdiag A) p q run ℓ)
    (hsmall : 1048576 * (((prefixSteps run ℓ + ℓ : ℕ) : ℝ) ^ 2) * (((n : ℝ) + 1) ^ 2) * u ≤ 1) :
    let K := prefixSteps run ℓ
    let R := K + ℓ
    let μℓ := prefixMaxTotalShift true (Matrix.diag A) (superdiag A) p q run ℓ
    let evals := algQRShift (Matrix.diag A) (superdiag A) p q run
    ∃ (δA : Matrix (Fin n) (Fin n) ℂ) (δp δq : Fin n → ℂ),
      let Mpert := (A + δA) + rankOne (p + δp) (q + δq)
      (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (evals ⟨i.1, by omega⟩))) ∣ Mpert.charpoly ∧
      (∀ i : Fin n, (i : ℕ) < ℓ → Mpert.charpoly.IsRoot (evals i)) ∧
      ‖δA‖ ≤ 1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (‖A‖ + Real.sqrt n * μℓ) * u +
        16 * (ℓ : ℝ) * cε * ‖A‖ * u ∧
      ‖WithLp.toLp 2 δp‖ ≤ 16384 * (R : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 p‖ * u ∧
      ‖WithLp.toLp 2 δq‖ ≤ 2048 * (K : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  obtain ⟨δA, δp, δq, hdvd, hroots, hδA, hδp, hδq⟩ :=
    runQR_prefix_backstab true hℓ (IsHermitian.isOffDiagHermitian hA) hH run hu0 hε0
      (prefixMaxTotalShift_nonneg true _ _ _ _ run ℓ) hrun hconv le_rfl hsmall
  have hskew : ‖skewDiagPart A‖ = 0 := by rw [skewDiagPart_eq_zero_of_isHermitian hA, norm_zero]
  refine ⟨δA, δp, δq, hdvd, hroots, ?_, hδp, hδq⟩
  rw [hskew] at hδA
  have h16 := mll hε (show 0 ≤ 16 * (ℓ : ℝ) by positivity)
  linarith

end Papers.arxiv_2102_12186

