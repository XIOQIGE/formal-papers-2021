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

public import Papers.arxiv_2102_12186.BackwardStability
public import Papers.arxiv_2102_12186.ColleagueStability
import all Papers.arxiv_2102_12186.QRAlgorithms
import all Papers.arxiv_2102_12186.SweepForwardError
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius
/-!
# End-to-End Colleague Matrix QR Rootfinding and Non-Vacuity Witnesses

Good's colleague matrix recalls, end-to-end backward stability of monic and non-monic Chebyshev
polynomial rootfinding via explicit unshifted and shifted structured QR (`thm_qrunshift`,
`thm_qrshift`, `thm_linbackstab`, `rem_nonmonic`), and concrete non-vacuity witnesses under
standard Lean axioms (`arXiv:2102.12186v1`, `manuscript.tex`,
lines 620–762, 851–867, 3037–3378, and 3423–3460).
-/

public section
namespace Papers.arxiv_2102_12186
open Matrix Polynomial.Chebyshev
open scoped Matrix Matrix.Norms.Frobenius

private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
private abbrev Vec (m : ℕ) := Fin m → ℂ
private abbrev lp2 {m : ℕ} (v : Vec m) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v
private abbrev nnn {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg x
private abbrev mlr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_right h hc
private abbrev mll {b c a : ℝ} (h : b ≤ c) (ha : 0 ≤ a) := mul_le_mul_of_nonneg_left h ha

private lemma sq_frob_eq {m : ℕ} (A : Mat m) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _

/-! ### 1. Good's Colleague Matrix Recalls (`\label{sec:precoll}`) -/

/-- Good's `n × n` complex colleague matrix (`\label{colleague}`, `manuscript.tex:631-644`). -/
public noncomputable abbrev colleagueMatrix {n : ℕ} (c : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.colleagueMatrix c

/-- Good's determinant formula `\det(z I_n - C(c)) = 2^{-(n-1)} Q_c(z)` (`manuscript.tex:627-648`).
-/
theorem det_sub_colleagueMatrix_recall {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℂ) (z : ℂ) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - colleagueMatrix c).det =
      (1 / (2 : ℂ) ^ (n - 1)) * (monicChebyshevCombo c).eval z :=
  Matrix.det_sub_colleagueMatrix hn c z

/-- Good's characteristic-polynomial identity `\chi_{C(c)}(X) = 2^{-(n-1)} Q_c(X)`
(`manuscript.tex:627-648`). -/
theorem charpoly_colleagueMatrix_recall {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℂ) :
    (colleagueMatrix c).charpoly = ((1 : ℂ) / (2 : ℂ) ^ (n - 1)) • monicChebyshevCombo c :=
  Matrix.charpoly_colleagueMatrix hn c

/-- Roots of `monicChebyshevCombo c` coincide with eigenvalues of `colleagueMatrix c`
(`manuscript.tex:627-648`). -/
theorem isRoot_monicChebyshevCombo_iff_isRoot_charpoly_colleagueMatrix_recall {n : ℕ}
    (hn : 2 ≤ n) (c : Fin n → ℂ) (z : ℂ) :
    (monicChebyshevCombo c).IsRoot z ↔ (colleagueMatrix c).charpoly.IsRoot z :=
  Matrix.isRoot_monicChebyshevCombo_iff_isRoot_charpoly_colleagueMatrix hn c z

/-! ### 2. End-to-End Colleague Matrix QR Rootfinding -/

private lemma ku_le_one_of_small {n : ℕ} (hn : 2 ≤ n) {K u : ℝ} (hK0 : 0 ≤ K) (hu0 : 0 ≤ u)
    (hsmall : (K * Real.sqrt n) * u ≤ 1 / (16 * (n : ℝ) ^ 4)) : K * u ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsqn : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have h2 : 1 / (16 * (n : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [one_le_pow₀ hn1 (n := 4)]
  exact (mlr (by nlinarith) hu0).trans (hsmall.trans h2)

/-- End-to-end backward stability of Chebyshev rootfinding via unshifted structured QR
(Algorithm 3) on Good's colleague matrix `colleagueMatrix c` (`2 ≤ n`). -/
theorem thm_colleague_qrunshift_backstab {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℂ)
    (run : QRRun false n) {u ε cε : ℝ} (hu0 : 0 ≤ u) (hε0 : 0 ≤ ε) (hcε : 0 ≤ cε)
    (hε : ε ≤ cε * ‖colleagueJacobi ℂ n‖ * u) (hrun : run.BoundedBy u)
    (hconv : IsConvergedPrefix false ε (Matrix.diag (colleagueJacobi ℂ n))
      (superdiag (colleagueJacobi ℂ n)) (Pi.single ⟨n - 1, by omega⟩ 1) (colleagueVec c) run n)
    (hsmall : let K_eff := 1048576 * ((run.totalSteps + n : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 +
        16 * (n : ℝ) * cε
      (K_eff * Real.sqrt n) * u ≤ 1 / (16 * (n : ℝ) ^ 4)) :
    let eLast : Fin n → ℂ := Pi.single ⟨n - 1, by omega⟩ 1
    let evals := algQRNoShift (Matrix.diag (colleagueJacobi ℂ n))
      (superdiag (colleagueJacobi ℂ n)) eLast (colleagueVec c) run
    let K_eff := 1048576 * ((run.totalSteps + n : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 +
      16 * (n : ℝ) * cε
    ∃! δc : Fin n → ℂ,
      monicChebyshevCombo (c + δc) =
        ((2 : ℂ) ^ (n - 1)) • ∏ i : Fin n, (Polynomial.X - Polynomial.C (evals i)) ∧
      (∀ i : Fin n, (monicChebyshevCombo (c + δc)).IsRoot (evals i)) ∧
      ‖WithLp.toLp 2 δc‖ ≤
        1024 * K_eff * (n : ℝ) ^ 5 * ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ * u := by
  intro eLast evals K_eff
  have hstruct := isStructuredHessenberg_iff.mp (isStructuredHessenberg_colleague (by omega) c)
  have hK_eff0 : 0 ≤ K_eff := by positivity
  have hK_eff_u : K_eff * u ≤ 1 := ku_le_one_of_small hn hK_eff0 hu0 hsmall
  have hbase : 1048576 * ((run.totalSteps + n : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ K_eff := by
    dsimp [K_eff]; linarith [show 0 ≤ 16 * (n : ℝ) * cε by positivity]
  obtain ⟨δA, δp, δq, hchar, hroots, hδA, hδp, hδq⟩ :=
    thm_qrunshift hstruct.1 hstruct.2 run hu0 hε0 hε hrun hconv ((mlr hbase hu0).trans hK_eff_u)
  have hR_ge1 : (1 : ℝ) ≤ ((run.totalSteps + n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ run.totalSteps + n)
  have hn_sq : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_sq : ((run.totalSteps + n : ℕ) : ℝ) ≤ ((run.totalSteps + n : ℕ) : ℝ) ^ 2 := by nlinarith
  have hδp' : ‖lp2 δp‖ ≤ K_eff * ‖lp2 eLast‖ * u := by
    have hprod := mul_le_mul hR_sq hn_sq (Nat.cast_nonneg n) (sq_nonneg _)
    exact hδp.trans (mlr (mlr (by nlinarith) (nnn _)) hu0)
  have hδq' : ‖lp2 δq‖ ≤ K_eff * ‖lp2 (colleagueVec c)‖ * u := by
    have hK_le : (run.totalSteps : ℝ) ≤ ((run.totalSteps + n : ℕ) : ℝ) ^ 2 :=
      (by exact_mod_cast Nat.le_add_right run.totalSteps n :
        (run.totalSteps : ℝ) ≤ ((run.totalSteps + n : ℕ) : ℝ)).trans hR_sq
    have hprod := mul_le_mul hK_le hn_sq (Nat.cast_nonneg n) (sq_nonneg _)
    exact hδq.trans (mlr (mlr (by nlinarith) (nnn _)) hu0)
  obtain ⟨δc, ⟨hchar_c, hroots_c, hnorm_c⟩, _⟩ :=
    thm_linbackstab hn c δA δp δq hK_eff0 hu0 hsmall hK_eff_u hδA hδp' hδq'
  have hs_ne : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpoly : monicChebyshevCombo (c + δc) =
      ((2 : ℂ) ^ (n - 1)) • ∏ i : Fin n, (Polynomial.X - Polynomial.C (evals i)) := by
    rw [← hchar, rankOne_def, hchar_c, smul_smul, mul_one_div_cancel hs_ne, one_smul]
  refine ⟨δc, ⟨hpoly, fun i ↦ (hroots_c (evals i)).mpr (by simpa only [rankOne_def] using hroots i),
    hnorm_c⟩, fun δc' hδc' ↦ ?_⟩
  have hchar' : ((colleagueJacobi ℂ n + δA) +
      vecMulVec (eLast + δp) (star (colleagueVec c + δq))).charpoly =
      ((1 : ℂ) / (2 : ℂ) ^ (n - 1)) • monicChebyshevCombo (c + δc') := by
    rw [hδc'.1, smul_smul, one_div_mul_cancel hs_ne, one_smul, ← rankOne_def, hchar]
  exact (existsUnique_monicChebyshev_perturbation c _).unique hchar' hchar_c

/-- End-to-end backward stability of Chebyshev rootfinding for the first `ℓ ≤ n` eigenvalues
computed by shifted structured QR (Algorithm 4) on `colleagueMatrix c` (`2 ≤ n`) when the maximum
accumulated shift satisfies `μℓ ≤ cμ * ‖colleagueJacobi ℂ n‖`. -/
theorem thm_colleague_qrshift_backstab {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : ℓ ≤ n) (c : Fin n → ℂ)
    (run : QRRun true n) {u ε cε cμ : ℝ} (hu0 : 0 ≤ u) (hε0 : 0 ≤ ε) (hcε : 0 ≤ cε) (hcμ : 0 ≤ cμ)
    (hε : ε ≤ cε * ‖colleagueJacobi ℂ n‖ * u) (hrun : run.BoundedBy u)
    (hconv : IsConvergedPrefix true ε (Matrix.diag (colleagueJacobi ℂ n))
      (superdiag (colleagueJacobi ℂ n)) (Pi.single ⟨n - 1, by omega⟩ 1) (colleagueVec c) run ℓ)
    (hμ : prefixMaxTotalShift true (Matrix.diag (colleagueJacobi ℂ n))
      (superdiag (colleagueJacobi ℂ n)) (Pi.single ⟨n - 1, by omega⟩ 1) (colleagueVec c) run ℓ ≤
        cμ * ‖colleagueJacobi ℂ n‖)
    (hsmall : let R := prefixSteps run ℓ + ℓ
      let K_eff := 1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (1 + Real.sqrt n * cμ) +
        16 * (ℓ : ℝ) * cε
      (K_eff * Real.sqrt n) * u ≤ 1 / (16 * (n : ℝ) ^ 4)) :
    let eLast : Fin n → ℂ := Pi.single ⟨n - 1, by omega⟩ 1
    let evals := algQRShift (Matrix.diag (colleagueJacobi ℂ n))
      (superdiag (colleagueJacobi ℂ n)) eLast (colleagueVec c) run
    let R := prefixSteps run ℓ + ℓ
    let K_eff := 1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (1 + Real.sqrt n * cμ) +
      16 * (ℓ : ℝ) * cε
    ∃ δc : Fin n → ℂ,
      (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (evals ⟨i.1, by omega⟩))) ∣
        monicChebyshevCombo (c + δc) ∧
      (∀ i : Fin n, (i : ℕ) < ℓ → (monicChebyshevCombo (c + δc)).IsRoot (evals i)) ∧
      ‖WithLp.toLp 2 δc‖ ≤
        1024 * K_eff * (n : ℝ) ^ 5 * ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ * u := by
  intro eLast evals R K_eff
  have hstruct := isStructuredHessenberg_iff.mp (isStructuredHessenberg_colleague (by omega) c)
  have hK_eff0 : 0 ≤ K_eff := by positivity
  have hK_eff_u : K_eff * u ≤ 1 := ku_le_one_of_small hn hK_eff0 hu0 hsmall
  have hbase : 1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ K_eff := by
    have h1 := mll (show (1 : ℝ) ≤ 1 + Real.sqrt n * cμ by
      linarith [show 0 ≤ Real.sqrt n * cμ by positivity])
      (show 0 ≤ 1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 by positivity)
    dsimp [K_eff]; linarith [show 0 ≤ 16 * (ℓ : ℝ) * cε by positivity]
  obtain ⟨δA, δp, δq, hdvd, hroots, hδA, hδp, hδq⟩ :=
    thm_qrshift hℓ hstruct.1 hstruct.2 run hu0 hε0 hε hrun hconv ((mlr hbase hu0).trans hK_eff_u)
  have hδA' : ‖δA‖ ≤ K_eff * ‖colleagueJacobi ℂ n‖ * u := by
    have h1 : ‖colleagueJacobi ℂ n‖ + Real.sqrt n *
        prefixMaxTotalShift true (Matrix.diag (colleagueJacobi ℂ n))
          (superdiag (colleagueJacobi ℂ n)) eLast (colleagueVec c) run ℓ ≤
        (1 + Real.sqrt n * cμ) * ‖colleagueJacobi ℂ n‖ := by
      linarith [mll hμ (Real.sqrt_nonneg n)]
    have h2 := mlr (mll h1 (show 0 ≤ 1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 by positivity)) hu0
    dsimp [K_eff]; linarith
  have hR_le_R2 : (R : ℝ) ≤ (R : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos R with h0 | hpos
    · simp [h0]
    · have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hpos
      nlinarith
  have hn_sq : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hδp' : ‖lp2 δp‖ ≤ K_eff * ‖lp2 eLast‖ * u := by
    have hprod := mul_le_mul hR_le_R2 hn_sq (Nat.cast_nonneg n) (sq_nonneg _)
    have h1 : 16384 * (R : ℝ) * (n : ℝ) ≤ 1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
      linarith [mll hprod (show (0 : ℝ) ≤ 16384 by norm_num),
        show 0 ≤ (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 by positivity]
    exact hδp.trans (mlr (mlr (h1.trans hbase) (nnn _)) hu0)
  have hδq' : ‖lp2 δq‖ ≤ K_eff * ‖lp2 (colleagueVec c)‖ * u := by
    have hK_le : (prefixSteps run ℓ : ℝ) ≤ (R : ℝ) ^ 2 :=
      (by exact_mod_cast Nat.le_add_right (prefixSteps run ℓ) ℓ :
        (prefixSteps run ℓ : ℝ) ≤ (R : ℝ)).trans hR_le_R2
    have hprod := mul_le_mul hK_le hn_sq (Nat.cast_nonneg n) (sq_nonneg _)
    have h1 : 2048 * (prefixSteps run ℓ : ℝ) * (n : ℝ) ≤
        1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
      linarith [mll hprod (show (0 : ℝ) ≤ 2048 by norm_num),
        show 0 ≤ (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 by positivity]
    exact hδq.trans (mlr (mlr (h1.trans hbase) (nnn _)) hu0)
  obtain ⟨δc, ⟨hchar_c, hroots_c, hnorm_c⟩, _⟩ :=
    thm_linbackstab hn c δA δp δq hK_eff0 hu0 hsmall hK_eff_u hδA' hδp' hδq'
  have hs_ne : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpoly_eq : monicChebyshevCombo (c + δc) = Polynomial.C ((2 : ℂ) ^ (n - 1)) *
      ((colleagueJacobi ℂ n + δA) + rankOne (eLast + δp) (colleagueVec c + δq)).charpoly := by
    rw [rankOne_def, hchar_c, ← Polynomial.smul_eq_C_mul, smul_smul,
      mul_one_div_cancel hs_ne, one_smul]
  refine ⟨δc, hpoly_eq ▸ dvd_mul_of_dvd_right hdvd _,
    fun i hi ↦ (hroots_c (evals i)).mpr (by simpa only [rankOne_def] using hroots i hi), hnorm_c⟩

/-- End-to-end relative backward stability of rootfinding for non-monic Chebyshev expansions
`chebyshevCombo a` (`a (Fin.last n) ≠ 0`, `2 ≤ n`) via unshifted structured QR (Algorithm 3)
applied to the monically normalized colleague matrix `colleagueMatrix c` with `c j = a j / a_n`
(`\label{rem:nonmonic}`, `manuscript.tex:738-762`). -/
theorem thm_nonmonic_colleague_qrunshift_backstab {n : ℕ} (hn : 2 ≤ n)
    (a : Fin (n + 1) → ℂ) (ha : a (Fin.last n) ≠ 0)
    (run : QRRun false n) {u ε cε : ℝ} (hu0 : 0 ≤ u) (hε0 : 0 ≤ ε) (hcε : 0 ≤ cε)
    (hε : ε ≤ cε * ‖colleagueJacobi ℂ n‖ * u) (hrun : run.BoundedBy u)
    (hconv : let c : Fin n → ℂ := fun j ↦ a j.castSucc / a (Fin.last n)
      IsConvergedPrefix false ε (Matrix.diag (colleagueJacobi ℂ n))
        (superdiag (colleagueJacobi ℂ n)) (Pi.single ⟨n - 1, by omega⟩ 1) (colleagueVec c) run n)
    (hsmall : let K_eff := 1048576 * ((run.totalSteps + n : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 +
        16 * (n : ℝ) * cε
      (K_eff * Real.sqrt n) * u ≤ 1 / (16 * (n : ℝ) ^ 4)) :
    let c : Fin n → ℂ := fun j ↦ a j.castSucc / a (Fin.last n)
    let eLast : Fin n → ℂ := Pi.single ⟨n - 1, by omega⟩ 1
    let evals := algQRNoShift (Matrix.diag (colleagueJacobi ℂ n))
      (superdiag (colleagueJacobi ℂ n)) eLast (colleagueVec c) run
    let K_eff := 1048576 * ((run.totalSteps + n : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 +
      16 * (n : ℝ) * cε
    ∃ δa : Fin (n + 1) → ℂ,
      δa (Fin.last n) = 0 ∧
      chebyshevCombo (a + δa) =
        Polynomial.C (a (Fin.last n) * (2 : ℂ) ^ (n - 1)) *
          ∏ i : Fin n, (Polynomial.X - Polynomial.C (evals i)) ∧
      (∀ i : Fin n, (chebyshevCombo (a + δa)).IsRoot (evals i)) ∧
      ‖WithLp.toLp 2 δa‖ / ‖WithLp.toLp 2 a‖ ≤ 1024 * K_eff * (n : ℝ) ^ 5 * u := by
  intro c eLast evals K_eff
  obtain ⟨δc, ⟨hpoly_c, hroots, hnorm⟩, _⟩ :=
    thm_colleague_qrunshift_backstab hn c run hu0 hε0 hcε hε hrun hconv hsmall
  obtain ⟨hpoly_a, hroot_iff, hratio⟩ := rem_nonmonic a ha δc
  let δa : Fin (n + 1) → ℂ := Fin.snoc (fun j ↦ δc j * a (Fin.last n)) 0
  refine ⟨δa, by simp [δa], ?_, fun i ↦ (hroot_iff (evals i)).mpr (hroots i), ?_⟩
  · rw [hpoly_a, hpoly_c, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
  · rw [hratio]
    have hCnorm : 0 < ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_fullChebyshevCoeff c)
    exact (div_le_iff₀ hCnorm).mpr (hnorm.trans_eq (by ring))

/-- End-to-end relative backward stability of rootfinding for non-monic Chebyshev expansions
`chebyshevCombo a` (`a (Fin.last n) ≠ 0`, `2 ≤ n`) via shifted structured QR (Algorithm 4) applied
to the monically normalized colleague matrix `colleagueMatrix c` with `c j = a j / a_n`
(`\label{rem:nonmonic}`, `manuscript.tex:738-762`, `3439-3459`). -/
theorem thm_nonmonic_colleague_qrshift_backstab {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : ℓ ≤ n)
    (a : Fin (n + 1) → ℂ) (ha : a (Fin.last n) ≠ 0)
    (run : QRRun true n) {u ε cε cμ : ℝ} (hu0 : 0 ≤ u) (hε0 : 0 ≤ ε) (hcε : 0 ≤ cε) (hcμ : 0 ≤ cμ)
    (hε : ε ≤ cε * ‖colleagueJacobi ℂ n‖ * u) (hrun : run.BoundedBy u)
    (hconv : let c : Fin n → ℂ := fun j ↦ a j.castSucc / a (Fin.last n)
      IsConvergedPrefix true ε (Matrix.diag (colleagueJacobi ℂ n))
        (superdiag (colleagueJacobi ℂ n)) (Pi.single ⟨n - 1, by omega⟩ 1) (colleagueVec c) run ℓ)
    (hμ : let c : Fin n → ℂ := fun j ↦ a j.castSucc / a (Fin.last n)
      prefixMaxTotalShift true (Matrix.diag (colleagueJacobi ℂ n))
        (superdiag (colleagueJacobi ℂ n)) (Pi.single ⟨n - 1, by omega⟩ 1) (colleagueVec c) run ℓ ≤
          cμ * ‖colleagueJacobi ℂ n‖)
    (hsmall : let R := prefixSteps run ℓ + ℓ
      let K_eff := 1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (1 + Real.sqrt n * cμ) +
        16 * (ℓ : ℝ) * cε
      (K_eff * Real.sqrt n) * u ≤ 1 / (16 * (n : ℝ) ^ 4)) :
    let c : Fin n → ℂ := fun j ↦ a j.castSucc / a (Fin.last n)
    let eLast : Fin n → ℂ := Pi.single ⟨n - 1, by omega⟩ 1
    let evals := algQRShift (Matrix.diag (colleagueJacobi ℂ n))
      (superdiag (colleagueJacobi ℂ n)) eLast (colleagueVec c) run
    let R := prefixSteps run ℓ + ℓ
    let K_eff := 1048576 * (R : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (1 + Real.sqrt n * cμ) +
      16 * (ℓ : ℝ) * cε
    ∃ δa : Fin (n + 1) → ℂ,
      δa (Fin.last n) = 0 ∧
      (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (evals ⟨i.1, by omega⟩))) ∣
        chebyshevCombo (a + δa) ∧
      (∀ i : Fin n, (i : ℕ) < ℓ → (chebyshevCombo (a + δa)).IsRoot (evals i)) ∧
      ‖WithLp.toLp 2 δa‖ / ‖WithLp.toLp 2 a‖ ≤ 1024 * K_eff * (n : ℝ) ^ 5 * u := by
  intro c eLast evals R K_eff
  obtain ⟨δc, hdvd, hroots, hnorm⟩ :=
    thm_colleague_qrshift_backstab hn hℓ c run hu0 hε0 hcε hcμ hε hrun hconv hμ hsmall
  obtain ⟨hpoly, hroot_iff, hratio⟩ := rem_nonmonic a ha δc
  let δa : Fin (n + 1) → ℂ := Fin.snoc (fun j ↦ δc j * a (Fin.last n)) 0
  refine ⟨δa, by simp [δa], hpoly ▸ dvd_mul_of_dvd_right hdvd _,
    fun i hi ↦ (hroot_iff (evals i)).mpr (hroots i hi), ?_⟩
  rw [hratio]
  have hCnorm : 0 < ‖WithLp.toLp 2 (fullChebyshevCoeff c)‖ :=
    lt_of_lt_of_le zero_lt_one (one_le_norm_fullChebyshevCoeff c)
  exact (div_le_iff₀ hCnorm).mpr (hnorm.trans_eq (by ring))

/-! ### 3. Concrete Non-Vacuity Witnesses -/

private lemma offDiagNegOne2_props :
    let A : Mat 2 := Matrix.of fun i j ↦ if i = j then 0 else -1
    let p : Vec 2 := ![1, 1]
    A.IsHermitian ∧ A ≠ Matrix.diagonal A.diag ∧ (A + rankOne p p).IsLowerHessenberg ∧
      ‖A‖ = Real.sqrt 2 ∧ superdiag A 0 + p 0 * star (p 1) = 0 := by
  intro A p
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  have hAne : A ≠ Matrix.diagonal A.diag := fun h ↦ by
    have := congr_fun (congr_fun h 0) 1; simp [A] at this
  have hApq : A + rankOne p p = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, p]
  have hH : (A + rankOne p p).IsLowerHessenberg := hApq ▸ Matrix.IsLowerTriangular.isLowerHessenberg
    (fun i j hij ↦ by simp [(OrderDual.toDual_lt_toDual.mp hij).ne])
  have hnorm : ‖A‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (nnn _) (Real.sqrt_nonneg 2), sq_frob_eq, Real.sq_sqrt (by norm_num),
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [A]
  exact ⟨hA, hAne, hH, hnorm, by simp [A, p, superdiag_apply]⟩

/-- Non-vacuity witness for `thm_qrunshift` on a non-diagonal `2 × 2` Hermitian matrix `A` with
strictly positive `u > 0` and `ε > 0`. -/
theorem nonvacuous_thm_qrunshift :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else -1
    let p : Fin 2 → ℂ := ![1, 1]; let q : Fin 2 → ℂ := ![1, 1]
    let run : QRRun false 2 := QRRun.succ 0 Fin.elim0 (PUnit.unit : QRAddBackRound false 0)
      (fun _ ↦ .zero) .zero (.one .zero)
    let u : ℝ := 1 / 10 ^ 10; let cε : ℝ := 1; let ε : ℝ := ‖A‖ * u
    A.IsHermitian ∧ A ≠ Matrix.diagonal A.diag ∧ (A + rankOne p q).IsLowerHessenberg ∧
      0 < u ∧ 0 < ε ∧ 0 ≤ cε ∧ ε ≤ cε * ‖A‖ * u ∧ run.BoundedBy u ∧
      IsConvergedPrefix false ε (Matrix.diag A) (superdiag A) p q run 2 ∧
      1048576 * (((run.totalSteps + 2 : ℕ) : ℝ) ^ 2) * (((2 : ℝ) + 1) ^ 2) * u ≤ 1 := by
  dsimp only
  obtain ⟨hA, hAne, hH, hnorm, hsub⟩ := offDiagNegOne2_props
  let u : ℝ := 1 / 10 ^ 10
  have hu_pos : 0 < u := by norm_num [u]
  have hε_pos : 0 < ‖(Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else -1)‖ * u := by
    rw [hnorm]; positivity
  refine ⟨hA, hAne, hH, hu_pos, hε_pos, by norm_num, by linarith,
    ⟨fun t ↦ Fin.elim0 t, trivial, fun _ ↦ SubDiagCheckRound.boundedBy_zero hu_pos.le,
      EigExtractRound.boundedBy_zero hu_pos.le, EigExtractRound.boundedBy_zero hu_pos.le⟩,
    ⟨fun t ↦ Fin.elim0 t, ?_, trivial⟩, ?_⟩
  · let A0 : Mat 2 := Matrix.of fun i j ↦ if i = j then 0 else -1
    have h0 : runQRStage false 0 Fin.elim0 (PUnit.unit : QRAddBackRound false 0)
        A0.diag (superdiag A0) ![1, 1] ![1, 1] =
        ⟨A0.diag, superdiag A0, ![1, 1], ![1, 1]⟩ := rfl
    change ‖evalSubDiagCheck ((runQRStage false 0 Fin.elim0 (PUnit.unit : QRAddBackRound false 0)
      A0.diag (superdiag A0) ![1, 1] ![1, 1]).β 0) _ _ .zero‖ < _
    rw [h0, evalSubDiagCheck_zero, hsub, norm_zero]; exact hε_pos
  · have hsteps : @QRRun.totalSteps false 2 (QRRun.succ (useShift := false) (m := 0) 0 Fin.elim0
        (PUnit.unit : QRAddBackRound false 0) (fun _ ↦ .zero) .zero (.one .zero)) = 0 := rfl
    rw [hsteps]; norm_num [u]

/-- Non-vacuity witness for `thm_qrshift` on a non-diagonal `2 × 2` Hermitian matrix `A` with
strictly positive `u > 0` and `ε > 0`. -/
theorem nonvacuous_thm_qrshift :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else -1
    let p : Fin 2 → ℂ := ![1, 1]; let q : Fin 2 → ℂ := ![1, 1]
    let run : QRRun true 2 := QRRun.succ 0 Fin.elim0 (fun _ ↦ .zero) (fun _ ↦ .zero) .zero
      (.one .zero)
    let u : ℝ := 1 / 10 ^ 10; let cε : ℝ := 1; let ε : ℝ := ‖A‖ * u
    A.IsHermitian ∧ A ≠ Matrix.diagonal A.diag ∧ (A + rankOne p q).IsLowerHessenberg ∧
      0 < u ∧ 0 < ε ∧ 0 ≤ cε ∧ ε ≤ cε * ‖A‖ * u ∧ run.BoundedBy u ∧
      IsConvergedPrefix true ε (Matrix.diag A) (superdiag A) p q run 2 ∧
      1048576 * (((prefixSteps run 2 + 2 : ℕ) : ℝ) ^ 2) * (((2 : ℝ) + 1) ^ 2) * u ≤ 1 := by
  dsimp only
  obtain ⟨hA, hAne, hH, hnorm, hsub⟩ := offDiagNegOne2_props
  let u : ℝ := 1 / 10 ^ 10
  have hu_pos : 0 < u := by norm_num [u]
  have hε_pos : 0 < ‖(Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else -1)‖ * u := by
    rw [hnorm]; positivity
  refine ⟨hA, hAne, hH, hu_pos, hε_pos, by norm_num, by linarith,
    ⟨fun t ↦ Fin.elim0 t, fun _ ↦ ComplexAddRound.boundedBy_zero hu_pos.le,
      fun _ ↦ SubDiagCheckRound.boundedBy_zero hu_pos.le,
      EigExtractRound.boundedBy_zero hu_pos.le, EigExtractRound.boundedBy_zero hu_pos.le⟩,
    ⟨fun t ↦ Fin.elim0 t, ?_, trivial⟩, ?_⟩
  · let A0 : Mat 2 := Matrix.of fun i j ↦ if i = j then 0 else -1
    have hst0 : runQRStage true 0 Fin.elim0 (fun _ : Fin 2 ↦ ComplexAddRound.zero)
        A0.diag (superdiag A0) ![1, 1] ![1, 1] =
        ⟨A0.diag, superdiag A0, ![1, 1], ![1, 1]⟩ := by
      change (⟨fun i ↦ flCAdd (A0.diag i) 0 .zero, superdiag A0, ![1, 1], ![1, 1]⟩ :
        QRMultiOutput 2) = _
      simp only [flCAdd_zero, add_zero]
    change ‖evalSubDiagCheck ((runQRStage true 0 Fin.elim0 (fun _ : Fin 2 ↦ ComplexAddRound.zero)
      A0.diag (superdiag A0) ![1, 1] ![1, 1]).β 0) _ _ .zero‖ < _
    rw [hst0, evalSubDiagCheck_zero, hsub, norm_zero]; exact hε_pos
  · have hsteps : @prefixSteps true 2 (@QRRun.succ true 0 0 Fin.elim0 (fun _ ↦ .zero)
        (fun _ ↦ .zero) .zero (.one .zero)) 2 = 0 := rfl
    rw [hsteps]; norm_num [u]

private lemma colleague_one_zero_sweep_zero_entry :
    let c : Fin 2 → ℂ := ![1, 0]
    let A := colleagueJacobi ℂ 2
    let eLast : Fin 2 → ℂ := Pi.single ⟨1, by omega⟩ 1
    let q := colleagueVec c
    let out := qrSweep A.diag (superdiag A) eLast q .zero
    out.β 0 + out.p 0 * star (out.q 1) = 0 := by
  intro c A eLast q out
  have hstruct := isStructuredHessenberg_iff.mp
    (isStructuredHessenberg_colleague (n := 2) (by omega) c)
  obtain ⟨_, hAhat, hp, hq, _⟩ := qrSweep_zero_correct hstruct.1 hstruct.2
  set U := planeSweepProd out.Q
  have hL : (U * (A + rankOne eLast q)).IsLowerTriangular :=
    (algElim_zero_correct (IsHermitian.isOffDiagHermitian hstruct.1) hstruct.2).2.2.1
  have hM00 : (A + rankOne eLast q) 0 0 = 0 := by simp [A, eLast, colleagueJacobi_apply_diag]
  have hM10 : (A + rankOne eLast q) 1 0 = 0 := by
    have hA10 : colleagueJacobi ℂ 2 1 0 = 1 / (Real.sqrt 2 : ℂ) := by rw [colleagueJacobi_def]; simp
    have hq0 : q 0 = -1 / (Real.sqrt 2 : ℂ) := by simp [q, colleagueVec_apply_zero, c]
    have he1 : eLast 1 = 1 := by simp [eLast]
    change colleagueJacobi ℂ 2 1 0 + eLast 1 * star (q 0) = 0
    rw [hA10, he1, hq0, one_mul, star_div₀]
    simp only [star_neg, star_one, Complex.star_def, Complex.conj_ofReal]; ring
  have hL00 : (U * (A + rankOne eLast q)) 0 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM00, hM10]; simp
  have hL01 : (U * (A + rankOne eLast q)) 0 1 = 0 := hL (show (0 : Fin 2) < 1 by decide)
  have hprod01 : (U * (A + rankOne eLast q) * Uᴴ) 0 1 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hL00, hL01]; simp
  have heq : qrSweepAhat out + rankOne out.p out.q = U * (A + rankOne eLast q) * Uᴴ := by
    rw [hAhat, hp, hq, ← mul_rankOne_conjTranspose, ← Matrix.add_mul, ← Matrix.mul_add]
  have h01 : (qrSweepAhat out + rankOne out.p out.q) 0 1 = out.β 0 + out.p 0 * star (out.q 1) := by
    rw [Matrix.add_apply, rankOne_apply, qrSweepAhat_def,
      hermitianFromGenerators_apply_of_eq_succ _ _ _ _ (by simp)]; rfl
  rw [← h01, heq, hprod01]

private lemma colleague_one_zero_qrshift_core {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ 1 / 10 ^ 12) :
    let c : Fin 2 → ℂ := ![1, 0]
    let eLast : Fin 2 → ℂ := Pi.single ⟨1, by omega⟩ 1
    let run : QRRun true 2 := QRRun.succ 1 (fun _ ↦ QRShiftStepRound.zero) (fun _ ↦ .zero)
      (fun _ ↦ .zero) .zero (.one .zero)
    let ε : ℝ := ‖colleagueJacobi ℂ 2‖ * u
    c ≠ 0 ∧ colleagueVec c ≠ 0 ∧ 0 < ε ∧ run.BoundedBy u ∧
      IsConvergedPrefix true ε (Matrix.diag (colleagueJacobi ℂ 2))
        (superdiag (colleagueJacobi ℂ 2)) eLast (colleagueVec c) run 2 ∧
      prefixMaxTotalShift true (Matrix.diag (colleagueJacobi ℂ 2))
        (superdiag (colleagueJacobi ℂ 2)) eLast (colleagueVec c) run 2 ≤ 0 := by
  dsimp only
  let c : Fin 2 → ℂ := ![1, 0]
  let A := colleagueJacobi ℂ 2
  let eLast : Fin 2 → ℂ := Pi.single ⟨1, by omega⟩ 1
  let q := colleagueVec c
  let run : QRRun true 2 := QRRun.succ 1 (fun _ ↦ QRShiftStepRound.zero) (fun _ ↦ .zero)
    (fun _ ↦ .zero) .zero (.one .zero)
  let ε : ℝ := ‖A‖ * u
  have hc_ne : c ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [c] at this
  have hq0 : q 0 = -1 / (Real.sqrt 2 : ℂ) := by simp [q, colleagueVec_apply_zero, c]
  have hq_ne : q ≠ 0 := fun h ↦ by
    have h0 : (-1 : ℂ) / (Real.sqrt 2 : ℂ) = 0 := hq0 ▸ congr_fun h 0
    exact (div_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))) h0
  have hAnorm : ‖A‖ = 1 := by
    have hsq := frobenius_norm_sq_colleagueJacobi (𝕜 := ℂ) (n := 2) le_rfl
    rw [← sq_eq_sq₀ (nnn _) zero_le_one, one_pow]; linarith
  have hε_eq : ε = u := by dsimp [ε]; rw [hAnorm, one_mul]
  have hε_pos : 0 < ε := hε_eq ▸ hu_pos
  have hA01 : colleagueJacobi ℂ 2 0 1 = 1 / (Real.sqrt 2 : ℂ) := by rw [colleagueJacobi_def]; simp
  have hμ0 : wilkinsonShift2x2 (A.diag 0) (A.diag 1) (superdiag A 0) (eLast 0) (eLast 1)
      (q 0) (q 1) .zero = 0 := by
    have hd0 : A.diag 0 = 0 := colleagueJacobi_apply_diag 0
    have hd1 : A.diag 1 = 0 := colleagueJacobi_apply_diag 1
    have hq1 : q 1 = 0 := by simpa [q, c] using colleagueVec_apply_succ c 0
    have he0 : eLast 0 = 0 := by simp [eLast]
    have he1 : eLast 1 = 1 := by simp [eLast]
    have hs0 : superdiag A 0 = 1 / (Real.sqrt 2 : ℂ) := hA01
    rw [hd0, hd1, hs0, he0, he1, hq0, hq1, wilkinsonShift2x2_zero]
    have hsum : (Real.sqrt 2 : ℂ)⁻¹ + -1 / (Real.sqrt 2 : ℂ) = 0 := by
      rw [neg_div, one_div, add_neg_cancel]
    simp [hsum]
  have hst1 : qrShiftInnerStateAt (fun _ : Fin 1 ↦ QRShiftStepRound.zero) A.diag (superdiag A)
      eLast q 1 le_rfl =
      let sw := qrSweep A.diag (superdiag A) eLast q .zero
      ⟨sw.d, sw.β, sw.p, sw.q, 0⟩ := by
    change (qrShiftedStep (wilkinsonShift2x2 (A.diag 0) (A.diag 1) (superdiag A 0) (eLast 0)
      (eLast 1) (q 0) (q 1) .zero) .zero ⟨A.diag, superdiag A, eLast, q, 0⟩).1 = _
    rw [hμ0, qrShiftedStep_zero]; simp only [sub_zero, zero_add]
  have hout : runQRStage true 1 (fun _ ↦ QRShiftStepRound.zero) (fun _ ↦ .zero) A.diag
      (superdiag A) eLast q =
      let sw := qrSweep A.diag (superdiag A) eLast q .zero
      ⟨sw.d, sw.β, sw.p, sw.q⟩ := by
    change (⟨fun i ↦ flCAdd ((qrShiftInnerStateAt (fun _ : Fin 1 ↦ QRShiftStepRound.zero) A.diag
      (superdiag A) eLast q 1 le_rfl).d i)
      (qrShiftInnerStateAt (fun _ : Fin 1 ↦ QRShiftStepRound.zero) A.diag (superdiag A)
        eLast q 1 le_rfl).μSum .zero, _, _, _⟩ : QRMultiOutput 2) = _
    rw [hst1]; simp only [flCAdd_zero, add_zero]
  have hconv : IsConvergedPrefix true ε A.diag (superdiag A) eLast q run 2 := by
    refine (isConvergedPrefix_succ (b := true) ε A.diag (superdiag A) eLast q
      (fun _ : Fin 1 ↦ QRShiftStepRound.zero) (fun _ ↦ .zero) (fun _ ↦ .zero) .zero
      (.one .zero) 1).mpr ⟨fun t ↦ ?_, ?_, trivial⟩
    · fin_cases t
      change ε ≤ ‖evalSubDiagCheck (superdiag A 0) (eLast 0) (q 1) .zero‖
      rw [evalSubDiagCheck_zero, show superdiag A 0 = 1 / (Real.sqrt 2 : ℂ) from hA01,
        show eLast 0 = 0 by simp [eLast], zero_mul, add_zero, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), hε_eq]
      have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hhalf : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
        rw [one_div]; exact (inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr hsq2
      linarith
    · rw [hout, evalSubDiagCheck_zero, colleague_one_zero_sweep_zero_entry, norm_zero]
      exact hε_pos
  have hμ_le : prefixMaxTotalShift true A.diag (superdiag A) eLast q run 2 ≤ 0 := by
    change max (max 0 ‖(qrShiftInnerStateAt (fun _ : Fin 1 ↦ QRShiftStepRound.zero) A.diag
      (superdiag A) eLast q 1 le_rfl).μSum‖) 0 ≤ 0
    rw [hst1]; simp
  exact ⟨hc_ne, hq_ne, hε_pos,
    ⟨fun _ ↦ QRShiftStepRound.boundedBy_zero hu_pos.le,
      fun _ ↦ ComplexAddRound.boundedBy_zero hu_pos.le,
      fun _ ↦ SubDiagCheckRound.boundedBy_zero hu_pos.le,
      EigExtractRound.boundedBy_zero hu_pos.le, EigExtractRound.boundedBy_zero hu_pos.le⟩,
    hconv, hμ_le⟩

/-- Non-vacuity witness for `thm_colleague_qrshift_backstab` on the `2 × 2` Chebyshev colleague
matrix for `c = ![1, 0]` (`T_2 + T_0`) executing `k = 1` Wilkinson-shifted QR sweep with `u > 0`,
`ε > 0`, and non-zero `c` and `colleagueVec c`. -/
theorem nonvacuous_colleague_qrshift :
    let c : Fin 2 → ℂ := ![1, 0]
    let eLast : Fin 2 → ℂ := Pi.single ⟨1, by omega⟩ 1
    let run : QRRun true 2 := QRRun.succ 1 (fun _ ↦ QRShiftStepRound.zero) (fun _ ↦ .zero)
      (fun _ ↦ .zero) .zero (.one .zero)
    let u : ℝ := 1 / 10 ^ 12; let cε : ℝ := 1; let cμ : ℝ := 0
    let ε : ℝ := ‖colleagueJacobi ℂ 2‖ * u
    c ≠ 0 ∧ colleagueVec c ≠ 0 ∧ 0 < u ∧ 0 < ε ∧ 0 ≤ cε ∧ 0 ≤ cμ ∧
      ε ≤ cε * ‖colleagueJacobi ℂ 2‖ * u ∧ run.BoundedBy u ∧
      IsConvergedPrefix true ε (Matrix.diag (colleagueJacobi ℂ 2))
        (superdiag (colleagueJacobi ℂ 2)) eLast (colleagueVec c) run 2 ∧
      prefixMaxTotalShift true (Matrix.diag (colleagueJacobi ℂ 2))
        (superdiag (colleagueJacobi ℂ 2)) eLast (colleagueVec c) run 2 ≤
          cμ * ‖colleagueJacobi ℂ 2‖ ∧
      let R := prefixSteps run 2 + 2
      let K_eff := 1048576 * (R : ℝ) ^ 2 * ((2 : ℝ) + 1) ^ 2 * (1 + Real.sqrt 2 * cμ) +
        16 * (2 : ℝ) * cε
      (K_eff * Real.sqrt 2) * u ≤ 1 / (16 * (2 : ℝ) ^ 4) := by
  dsimp only
  obtain ⟨hc, hq, hε, hrun, hconv, hμ⟩ :=
    colleague_one_zero_qrshift_core (u := 1 / 10 ^ 12) (by norm_num) le_rfl
  refine ⟨hc, hq, by norm_num, hε, by norm_num, le_rfl, by linarith, hrun, hconv,
    by simpa using hμ, ?_⟩
  have hsteps : prefixSteps (show QRRun true 2 from
      QRRun.succ 1 (fun _ ↦ QRShiftStepRound.zero) (fun _ ↦ .zero)
        (fun _ ↦ .zero) .zero (.one .zero)) 2 = 1 := rfl
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hsteps]; norm_num; nlinarith only [hsq2]

/-- Non-vacuity witness for `thm_nonmonic_colleague_qrshift_backstab` on the non-monic quadratic
Chebyshev expansion `2 T_2 + 2 T_0` (`a = ![2, 0, 2]`, `a_2 = 2 ∉ {0, 1}`) executing `k = 1`
Wilkinson-shifted QR sweep with `u = 1 / 10^14 > 0`, `ε > 0`, and nontrivial relative bound
`1024 * K_eff * 2^5 * u < 1`. -/
theorem nonvacuous_nonmonic_colleague_qrshift :
    let a : Fin 3 → ℂ := ![2, 0, 2]
    let c : Fin 2 → ℂ := fun j ↦ a j.castSucc / a (Fin.last 2)
    let eLast : Fin 2 → ℂ := Pi.single ⟨1, by omega⟩ 1
    let run : QRRun true 2 := QRRun.succ 1 (fun _ ↦ QRShiftStepRound.zero) (fun _ ↦ .zero)
      (fun _ ↦ .zero) .zero (.one .zero)
    let u : ℝ := 1 / 10 ^ 14; let cε : ℝ := 1; let cμ : ℝ := 0
    let ε : ℝ := ‖colleagueJacobi ℂ 2‖ * u
    a (Fin.last 2) ≠ 0 ∧ a (Fin.last 2) ≠ 1 ∧ c ≠ 0 ∧ colleagueVec c ≠ 0 ∧
      0 < u ∧ 0 < ε ∧ 0 ≤ cε ∧ 0 ≤ cμ ∧ ε ≤ cε * ‖colleagueJacobi ℂ 2‖ * u ∧
      run.BoundedBy u ∧
      IsConvergedPrefix true ε (Matrix.diag (colleagueJacobi ℂ 2))
        (superdiag (colleagueJacobi ℂ 2)) eLast (colleagueVec c) run 2 ∧
      prefixMaxTotalShift true (Matrix.diag (colleagueJacobi ℂ 2))
        (superdiag (colleagueJacobi ℂ 2)) eLast (colleagueVec c) run 2 ≤
          cμ * ‖colleagueJacobi ℂ 2‖ ∧
      let R := prefixSteps run 2 + 2
      let K_eff := 1048576 * (R : ℝ) ^ 2 * ((2 : ℝ) + 1) ^ 2 * (1 + Real.sqrt 2 * cμ) +
        16 * (2 : ℝ) * cε
      (K_eff * Real.sqrt 2) * u ≤ 1 / (16 * (2 : ℝ) ^ 4) ∧
      1024 * K_eff * ((2 : ℝ) ^ 5) * u < 1 := by
  dsimp only
  let a : Fin 3 → ℂ := ![2, 0, 2]
  have hc_eq : (fun j : Fin 2 ↦ a j.castSucc / a (Fin.last 2)) = ![1, 0] := by
    ext j; fin_cases j <;> norm_num [a]
  have ha0 : a (Fin.last 2) ≠ 0 := by norm_num [a]
  have ha1 : a (Fin.last 2) ≠ 1 := by norm_num [a]
  obtain ⟨hc, hq, hε, hrun, hconv, hμ⟩ :=
    colleague_one_zero_qrshift_core (u := 1 / 10 ^ 14) (by norm_num) (by norm_num)
  have hsteps : prefixSteps (show QRRun true 2 from
      QRRun.succ 1 (fun _ ↦ QRShiftStepRound.zero) (fun _ ↦ .zero)
        (fun _ ↦ .zero) .zero (.one .zero)) 2 = 1 := rfl
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨ha0, ha1, ?_⟩
  rw [hc_eq]
  refine ⟨hc, hq, by norm_num, hε, by norm_num, le_rfl, by linarith, hrun, hconv,
    by simpa using hμ, ?_, ?_⟩
  · rw [hsteps]; norm_num; nlinarith only [hsq2]
  · rw [hsteps]; norm_num

/-- Non-vacuity witness for `thm_colleague_qrunshift_backstab` on the `2 × 2` Chebyshev colleague
matrix for `c = ![1, 0]` (`T_2 + T_0`) executing `k = 1` unshifted QR sweep with
`u = 1 / 10^14 > 0`, `ε > 0`, and nontrivial relative bound `1024 * K_eff * 2^5 * u < 1`. -/
theorem nonvacuous_colleague_qrunshift :
    let c : Fin 2 → ℂ := ![1, 0]
    let eLast : Fin 2 → ℂ := Pi.single ⟨1, by omega⟩ 1
    let run : QRRun false 2 := QRRun.succ 1 (fun _ ↦ QRSweepRound.zero)
      (PUnit.unit : QRAddBackRound false 0) (fun _ ↦ .zero) .zero (.one .zero)
    let u : ℝ := 1 / 10 ^ 14; let cε : ℝ := 1
    let ε : ℝ := ‖colleagueJacobi ℂ 2‖ * u
    c ≠ 0 ∧ colleagueVec c ≠ 0 ∧ 0 < u ∧ 0 < ε ∧ 0 ≤ cε ∧
      ε ≤ cε * ‖colleagueJacobi ℂ 2‖ * u ∧ run.BoundedBy u ∧
      IsConvergedPrefix false ε (Matrix.diag (colleagueJacobi ℂ 2))
        (superdiag (colleagueJacobi ℂ 2)) eLast (colleagueVec c) run 2 ∧
      let K_eff := 1048576 * ((run.totalSteps + 2 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) + 1) ^ 2 +
        16 * (2 : ℝ) * cε
      (K_eff * Real.sqrt 2) * u ≤ 1 / (16 * (2 : ℝ) ^ 4) ∧
      1024 * K_eff * ((2 : ℝ) ^ 5) * u < 1 := by
  dsimp only
  let c : Fin 2 → ℂ := ![1, 0]
  let A := colleagueJacobi ℂ 2
  let eLast : Fin 2 → ℂ := Pi.single ⟨1, by omega⟩ 1
  let q := colleagueVec c
  let run : QRRun false 2 := QRRun.succ 1 (fun _ ↦ QRSweepRound.zero)
    (PUnit.unit : QRAddBackRound false 0) (fun _ ↦ .zero) .zero (.one .zero)
  let u : ℝ := 1 / 10 ^ 14; let cε : ℝ := 1
  let ε : ℝ := ‖A‖ * u
  have hc_ne : c ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [c] at this
  have hq0 : q 0 = -1 / (Real.sqrt 2 : ℂ) := by simp [q, colleagueVec_apply_zero, c]
  have hq_ne : q ≠ 0 := fun h ↦ by
    have h0 : (-1 : ℂ) / (Real.sqrt 2 : ℂ) = 0 := hq0 ▸ congr_fun h 0
    exact (div_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))) h0
  have hAnorm : ‖A‖ = 1 := by
    have hsq := frobenius_norm_sq_colleagueJacobi (𝕜 := ℂ) (n := 2) le_rfl
    rw [← sq_eq_sq₀ (nnn _) zero_le_one, one_pow]; linarith
  have hu_pos : 0 < u := by norm_num [u]
  have hε_eq : ε = u := by dsimp [ε]; rw [hAnorm, one_mul]
  have hε_pos : 0 < ε := hε_eq ▸ hu_pos
  have hA01 : colleagueJacobi ℂ 2 0 1 = 1 / (Real.sqrt 2 : ℂ) := by rw [colleagueJacobi_def]; simp
  have hout : runQRStage false 1 (fun _ ↦ QRSweepRound.zero) (PUnit.unit : QRAddBackRound false 0)
      A.diag (superdiag A) eLast q =
      let sw := qrSweep A.diag (superdiag A) eLast q .zero
      ⟨sw.d, sw.β, sw.p, sw.q⟩ := rfl
  have hconv : IsConvergedPrefix false ε A.diag (superdiag A) eLast q run 2 := by
    refine (isConvergedPrefix_succ (b := false) ε A.diag (superdiag A) eLast q
      (fun _ ↦ QRSweepRound.zero) (PUnit.unit : QRAddBackRound false 0) (fun _ ↦ .zero) .zero
      (.one .zero) 1).mpr ⟨fun t ↦ ?_, ?_, trivial⟩
    · fin_cases t
      change ε ≤ ‖evalSubDiagCheck (superdiag A 0) (eLast 0) (q 1) .zero‖
      rw [evalSubDiagCheck_zero, show superdiag A 0 = 1 / (Real.sqrt 2 : ℂ) from hA01,
        show eLast 0 = 0 by simp [eLast], zero_mul, add_zero, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), hε_eq]
      have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hhalf : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
        rw [one_div]; exact (inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr hsq2
      norm_num [u]; linarith only [hhalf]
    · rw [hout, evalSubDiagCheck_zero, colleague_one_zero_sweep_zero_entry, norm_zero]
      exact hε_pos
  have hsteps : @QRRun.totalSteps false 2 run = 1 := rfl
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨hc_ne, hq_ne, hu_pos, hε_pos, by norm_num [cε], by linarith,
    ⟨fun _ ↦ QRSweepRound.boundedBy_zero hu_pos.le, trivial,
      fun _ ↦ SubDiagCheckRound.boundedBy_zero hu_pos.le,
      EigExtractRound.boundedBy_zero hu_pos.le, EigExtractRound.boundedBy_zero hu_pos.le⟩,
    hconv, ?_, ?_⟩
  · rw [hsteps]; norm_num [cε, u]; nlinarith only [hsq2]
  · rw [hsteps]; norm_num [cε, u]

/-- Non-vacuity witness for `thm_nonmonic_colleague_qrunshift_backstab` on the non-monic quadratic
Chebyshev expansion `2 T_2 + 2 T_0` (`a = ![2, 0, 2]`, `a_2 = 2 ∉ {0, 1}`) executing `k = 1`
unshifted QR sweep with `u = 1 / 10^14 > 0`, `ε > 0`, and nontrivial relative bound
`1024 * K_eff * 2^5 * u < 1`. -/
theorem nonvacuous_nonmonic_colleague_qrunshift :
    let a : Fin 3 → ℂ := ![2, 0, 2]
    let c : Fin 2 → ℂ := fun j ↦ a j.castSucc / a (Fin.last 2)
    let eLast : Fin 2 → ℂ := Pi.single ⟨1, by omega⟩ 1
    let run : QRRun false 2 := QRRun.succ 1 (fun _ ↦ QRSweepRound.zero)
      (PUnit.unit : QRAddBackRound false 0) (fun _ ↦ .zero) .zero (.one .zero)
    let u : ℝ := 1 / 10 ^ 14; let cε : ℝ := 1
    let ε : ℝ := ‖colleagueJacobi ℂ 2‖ * u
    a (Fin.last 2) ≠ 0 ∧ a (Fin.last 2) ≠ 1 ∧ c ≠ 0 ∧ colleagueVec c ≠ 0 ∧
      0 < u ∧ 0 < ε ∧ 0 ≤ cε ∧ ε ≤ cε * ‖colleagueJacobi ℂ 2‖ * u ∧
      run.BoundedBy u ∧
      IsConvergedPrefix false ε (Matrix.diag (colleagueJacobi ℂ 2))
        (superdiag (colleagueJacobi ℂ 2)) eLast (colleagueVec c) run 2 ∧
      let K_eff := 1048576 * ((run.totalSteps + 2 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) + 1) ^ 2 +
        16 * (2 : ℝ) * cε
      (K_eff * Real.sqrt 2) * u ≤ 1 / (16 * (2 : ℝ) ^ 4) ∧
      1024 * K_eff * ((2 : ℝ) ^ 5) * u < 1 := by
  dsimp only
  let a : Fin 3 → ℂ := ![2, 0, 2]
  have hc_eq : (fun j : Fin 2 ↦ a j.castSucc / a (Fin.last 2)) = ![1, 0] := by
    ext j; fin_cases j <;> norm_num [a]
  have ha0 : a (Fin.last 2) ≠ 0 := by norm_num [a]
  have ha1 : a (Fin.last 2) ≠ 1 := by norm_num [a]
  obtain ⟨hc, hq, hu, hε, hcε, hεle, hrun, hconv, hsmall, hlt⟩ := nonvacuous_colleague_qrunshift
  refine ⟨ha0, ha1, ?_⟩
  rw [hc_eq]
  exact ⟨hc, hq, hu, hε, hcε, hεle, hrun, hconv, hsmall, hlt⟩

end Papers.arxiv_2102_12186
