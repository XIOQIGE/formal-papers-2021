module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2107_00853.AdaptivePrecoding

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Spectral Condition Numbers of ARZF and RZF Precoding Matrices

Formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of the
spectral (`ℓ²` operator) condition number analysis for ARZF and scaled RZF covariance matrices
in Bobrov, Chinyaev, Kuznetsov, Lu, Minenkov, Troshin, Yudakov, and Zaev (`arXiv:2107.00853v6`,
Section 2.3.1, Theorem 2.10 `\label{prop:arzf_cond}`, `\eqref{eq:chis}`, and Remark 8 at lines
706–738), including the sharp geometric-mean threshold `λ < sMin * sMax` resolving
`sMin² < λ < sMax²` and concrete 2-user witness verification.

## Source correspondence

Corresponds to `interacttfssample_cond.tex` (`arXiv:2107.00853v6`),
Section 2.3.1, Theorem 2.10 (`\label{prop:arzf_cond}`, `\eqref{eq:chis}`, lines 708–728) and
Remark 8 (lines 730–732).

## Formalization notes

See `Papers/arxiv_2107_00853/README.md` (`## Formalization Notes`, Item 4) for both the `V Vᴴ`
and `Vᴴ V` product conventions and the sharp algebraic threshold `λ = sMin * sMax` resolving the
intermediate regime in Remark 8.
-/

public section

namespace TauCeti

/-- Spectral/ring condition number `‖x‖ * ‖Ring.inverse x‖` in a normed ring. -/
@[expose] noncomputable def conditionNumber {R : Type*} [NormedRing R] (x : R) : ℝ :=
  ‖x‖ * ‖Ring.inverse x‖

/-- Definitional equality for `conditionNumber`. -/
theorem conditionNumber_def {R : Type*} [NormedRing R] (x : R) :
    conditionNumber x = ‖x‖ * ‖Ring.inverse x‖ := rfl

end TauCeti

namespace Papers.arxiv_2107_00853

open Asymptotics Filter
open scoped ComplexConjugate Matrix NNReal Topology

section ConditionNumber

open scoped Matrix.Norms.L2Operator

/-! ### Diagonal spectral condition number and continuity -/

section DiagonalAndContinuity

/-- The `ℓ²` operator norm of a positive real diagonal matrix equals its maximum entry. -/
theorem l2OpNorm_diagonal_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    ‖(Matrix.diagonal fun i ↦ (d i : ℂ))‖ = Finset.univ.sup' Finset.univ_nonempty d := by
  rw [Matrix.l2_opNorm_diagonal]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hm_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty d :=
    (hd i₀).le.trans (Finset.le_sup' d (Finset.mem_univ i₀))
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg hm_nn).mpr fun i ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hd i).le]
    exact Finset.le_sup' d (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    calc d i = ‖(d i : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (hd i).le]
      _ ≤ ‖fun j ↦ (d j : ℂ)‖ := norm_le_pi_norm (fun j ↦ (d j : ℂ)) i

/-- The `ℓ²` operator norm of the inverse of a positive real diagonal matrix equals the reciprocal
of its minimum entry. -/
theorem l2OpNorm_inv_diagonal_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    ‖(Matrix.diagonal fun i ↦ (d i : ℂ))⁻¹‖ =
      (Finset.univ.inf' Finset.univ_nonempty d)⁻¹ := by
  rw [inv_diagonal_of_ne_zero _ fun i ↦ Complex.ofReal_ne_zero.mpr (hd i).ne']
  have hEq : (Matrix.diagonal fun i ↦ (d i : ℂ)⁻¹) =
      Matrix.diagonal fun i ↦ (((d i)⁻¹ : ℝ) : ℂ) := by congr 1; ext i; simp
  rw [hEq, l2OpNorm_diagonal_pos fun i ↦ inv_pos.mpr (hd i)]
  have hInf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty d :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hSup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (d i)⁻¹) :=
    lt_of_lt_of_le (inv_pos.mpr (hd i₀)) (Finset.le_sup' (fun i ↦ (d i)⁻¹) (Finset.mem_univ i₀))
  refine le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ inv_anti₀ hInf_pos (Finset.inf'_le d (Finset.mem_univ i))) ?_
  have hInv_le : (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (d i)⁻¹))⁻¹ ≤
      Finset.univ.inf' Finset.univ_nonempty d := Finset.le_inf' _ _ fun i _ ↦ by
    simpa only [inv_inv] using
      inv_anti₀ (inv_pos.mpr (hd i)) (Finset.le_sup' (fun j ↦ (d j)⁻¹) (Finset.mem_univ i))
  exact (inv_anti₀ (inv_pos.mpr hSup_pos) hInv_le).trans_eq (inv_inv _)

/-- The spectral condition number of a positive real diagonal matrix equals `max d / min d`. -/
theorem conditionNumber_pos_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    TauCeti.conditionNumber (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      Finset.univ.sup' Finset.univ_nonempty d / Finset.univ.inf' Finset.univ_nonempty d := by
  rw [TauCeti.conditionNumber_def, ← Matrix.nonsing_inv_eq_ringInverse,
    l2OpNorm_diagonal_pos hd, l2OpNorm_inv_diagonal_pos hd, div_eq_mul_inv]

/-- In any complete normed ring, `TauCeti.conditionNumber` is continuous at every unit. -/
theorem continuousAt_conditionNumber {R : Type*} [NormedRing R] [CompleteSpace R]
    {a : R} (ha : IsUnit a) : ContinuousAt TauCeti.conditionNumber a := by
  obtain ⟨u, rfl⟩ := ha
  have hFun : TauCeti.conditionNumber = fun x : R ↦ ‖x‖ * ‖Ring.inverse x‖ :=
    funext TauCeti.conditionNumber_def
  rw [hFun]
  exact continuous_norm.continuousAt.mul
    (continuous_norm.continuousAt.comp (NormedRing.inverse_continuousAt u))

private lemma one_add_arzfRegMatrix_eq_diagonal {ιL : Type*} [DecidableEq ιL]
    (s : ιL → ℝ) (lam : ℝ) :
    (1 : Matrix ιL ιL ℂ) + arzfRegMatrix s lam =
      Matrix.diagonal fun l ↦ ((lam * (s l)⁻¹ ^ 2 + 1 : ℝ) : ℂ) := by
  rw [arzfRegMatrix_def]; ext i j; by_cases hij : i = j
  · subst hij; simp [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, inv_pow]; ring
  · simp [hij]

private lemma diagSq_add_smul_eq_diagonal {ιL : Type*} [DecidableEq ιL]
    (s : ιL → ℝ) (lam : ℝ) :
    Matrix.diagonal (fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) + (lam : ℂ) • (1 : Matrix ιL ιL ℂ) =
      Matrix.diagonal fun l ↦ ((lam + s l ^ 2 : ℝ) : ℂ) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [Complex.ofReal_add, Complex.ofReal_pow]; ring
  · simp [hij]

/-- Limiting ARZF condition number (`\eqref{eq:chis}`):
`χ(I + λ S⁻²) = (λ sMin⁻² + 1) / (λ sMax⁻² + 1)`. -/
theorem conditionNumber_arzfLimit {ιL : Type*} [Fintype ιL] [DecidableEq ιL] [Nonempty ιL]
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam) :
    let sMin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    let sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    TauCeti.conditionNumber ((1 : Matrix ιL ιL ℂ) + arzfRegMatrix s lam) =
      (lam * sMin⁻¹ ^ 2 + 1) / (lam * sMax⁻¹ ^ 2 + 1) := by
  intro sMin sMax
  let d : ιL → ℝ := fun l ↦ lam * (s l)⁻¹ ^ 2 + 1
  have hd : ∀ l, 0 < d l := fun l ↦ by have hsl := hs l; positivity
  have hAnti : ∀ {x y : ℝ}, 0 < x → x ≤ y → lam * y⁻¹ ^ 2 + 1 ≤ lam * x⁻¹ ^ 2 + 1 :=
    fun {x y} hx hxy ↦ by
      have hsq : y⁻¹ ^ 2 ≤ x⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (hx.trans_le hxy).le) (inv_anti₀ hx hxy) 2
      linarith [mul_le_mul_of_nonneg_left hsq hlam]
  have hsMin_pos : 0 < sMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun l _ ↦ hs l
  obtain ⟨lMin, _, hlMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
  obtain ⟨lMax, _, hlMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
  have hSup : Finset.univ.sup' Finset.univ_nonempty d = lam * sMin⁻¹ ^ 2 + 1 := le_antisymm
    (Finset.sup'_le _ _ fun l _ ↦ hAnti hsMin_pos (Finset.inf'_le s (Finset.mem_univ l)))
    (by simpa only [d, sMin, hlMin] using Finset.le_sup' d (Finset.mem_univ lMin))
  have hInf : Finset.univ.inf' Finset.univ_nonempty d = lam * sMax⁻¹ ^ 2 + 1 := le_antisymm
    (by simpa only [d, sMax, hlMax] using Finset.inf'_le d (Finset.mem_univ lMax))
    (Finset.le_inf' _ _ fun l _ ↦ hAnti (hs l) (Finset.le_sup' s (Finset.mem_univ l)))
  rw [one_add_arzfRegMatrix_eq_diagonal, conditionNumber_pos_diagonal hd, hSup, hInf]

/-- Limiting scaled RZF condition number (`\eqref{eq:chis}`):
`χ(S² + λ I) = (λ + sMax²) / (λ + sMin²)`. -/
theorem conditionNumber_rzfScaledLimit {ιL : Type*} [Fintype ιL] [DecidableEq ιL] [Nonempty ιL]
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam) :
    let sMin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    let sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    TauCeti.conditionNumber
        (Matrix.diagonal (fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) + (lam : ℂ) • (1 : Matrix ιL ιL ℂ)) =
      (lam + sMax ^ 2) / (lam + sMin ^ 2) := by
  intro sMin sMax
  let d : ιL → ℝ := fun l ↦ lam + s l ^ 2
  have hd : ∀ l, 0 < d l := fun l ↦ by have hsl := hs l; positivity
  have hMono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → lam + x ^ 2 ≤ lam + y ^ 2 :=
    fun hx hxy ↦ by linarith [pow_le_pow_left₀ hx hxy 2]
  obtain ⟨lMin, _, hlMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
  obtain ⟨lMax, _, hlMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
  have hSup : Finset.univ.sup' Finset.univ_nonempty d = lam + sMax ^ 2 := le_antisymm
    (Finset.sup'_le _ _ fun l _ ↦ hMono (hs l).le (Finset.le_sup' s (Finset.mem_univ l)))
    (by simpa only [d, sMax, hlMax] using Finset.le_sup' d (Finset.mem_univ lMax))
  have hsMin_nn : 0 ≤ sMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun l _ ↦ hs l) |>.le
  have hInf : Finset.univ.inf' Finset.univ_nonempty d = lam + sMin ^ 2 := le_antisymm
    (by simpa only [d, sMin, hlMin] using Finset.inf'_le d (Finset.mem_univ lMin))
    (Finset.le_inf' _ _ fun l _ ↦ hMono hsMin_nn (Finset.inf'_le s (Finset.mem_univ l)))
  rw [diagSq_add_smul_eq_diagonal, conditionNumber_pos_diagonal hd, hSup, hInf]

end DiagonalAndContinuity

/-! ### Asymptotic convergence of condition numbers (`\label{prop:arzf_cond}`, `\eqref{eq:chis}`) -/

section ConditionLimits

private lemma isUnit_one_add_arzfRegMatrix {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsUnit ((1 : Matrix ιL ιL ℂ) + arzfRegMatrix s lam) := by
  rw [one_add_arzfRegMatrix_eq_diagonal]
  exact isUnit_real_diagonal fun l ↦ by have hsl := hs l; positivity

private lemma isUnit_diagSq_add_smul {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsUnit (Matrix.diagonal (fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) +
      (lam : ℂ) • (1 : Matrix ιL ιL ℂ)) := by
  rw [diagSq_add_smul_eq_diagonal]
  exact isUnit_real_diagonal fun l ↦ by have hsl := hs l; positivity

/-- Convergence of `χ(G(ε) + λ S⁻²)` for any family `G(ε) → I` as `ε → 0`. -/
theorem tendsto_conditionNumber_gram_arzf {ιL : Type*} [Fintype ιL] [DecidableEq ιL] [Nonempty ιL]
    {G : ℝ → Matrix ιL ιL ℂ} (hG : Tendsto G (nhds 0) (nhds 1))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam) :
    let sMin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    let sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    Tendsto (fun ε ↦ TauCeti.conditionNumber (G ε + arzfRegMatrix s lam)) (nhds 0)
      (nhds ((lam * sMin⁻¹ ^ 2 + 1) / (lam * sMax⁻¹ ^ 2 + 1))) := by
  have : FiniteDimensional ℂ (Matrix ιL ιL ℂ) := inferInstance
  have : ProperSpace (Matrix ιL ιL ℂ) := FiniteDimensional.proper ℂ (Matrix ιL ιL ℂ)
  have hCont := continuousAt_conditionNumber (isUnit_one_add_arzfRegMatrix hs hlam)
  simpa only [Function.comp_def, conditionNumber_arzfLimit hs hlam] using
    hCont.tendsto.comp (hG.add tendsto_const_nhds)

/-- Convergence of `χ(S G(ε) S + λ I)` for any family `G(ε) → I` as `ε → 0`. -/
theorem tendsto_conditionNumber_gram_rzf {ιL : Type*} [Fintype ιL] [DecidableEq ιL] [Nonempty ιL]
    {G : ℝ → Matrix ιL ιL ℂ} (hG : Tendsto G (nhds 0) (nhds 1))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam) :
    let sMin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    let sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    Tendsto (fun ε ↦ TauCeti.conditionNumber (S * G ε * S + (lam : ℂ) • 1))
      (nhds 0) (nhds ((lam + sMax ^ 2) / (lam + sMin ^ 2))) := by
  intro sMin sMax S
  have : FiniteDimensional ℂ (Matrix ιL ιL ℂ) := inferInstance
  have : ProperSpace (Matrix ιL ιL ℂ) := FiniteDimensional.proper ℂ (Matrix ιL ιL ℂ)
  have hS2 : S * (1 : Matrix ιL ιL ℂ) * S = Matrix.diagonal fun l ↦ ((s l ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal]; congr 1; ext l; push_cast; ring
  have hTend : Tendsto (fun ε ↦ S * G ε * S + (lam : ℂ) • (1 : Matrix ιL ιL ℂ)) (nhds 0)
      (nhds (Matrix.diagonal (fun l ↦ ((s l ^ 2 : ℝ) : ℂ)) + (lam : ℂ) • 1)) := by
    rw [← hS2]; exact ((tendsto_const_nhds.mul hG).mul tendsto_const_nhds).add tendsto_const_nhds
  have hCont := continuousAt_conditionNumber (isUnit_diagSq_add_smul hs hlam)
  simpa only [Function.comp_def, conditionNumber_rzfScaledLimit hs hlam] using
    hCont.tendsto.comp hTend

/-- Any matrix family `G` with `G(ε) - I = O(ε)` as `ε → 0` converges to `I` as `ε → 0`. -/
theorem tendsto_one_of_sub_one_isBigO {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {G : ℝ → Matrix ιL ιL ℂ} (hO : (fun ε ↦ G ε - 1) =O[nhds 0] (fun ε : ℝ ↦ ε)) :
    Tendsto G (nhds 0) (nhds 1) := by
  have hSub : Tendsto (fun ε ↦ G ε - 1) (nhds 0) (nhds 0) := hO.trans_tendsto tendsto_id
  have hOne : Tendsto (fun _ : ℝ ↦ (1 : Matrix ιL ιL ℂ)) (nhds 0) (nhds 1) := tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hSub.add hOne

/-- Theorem 2.10 (`\label{prop:arzf_cond}`, `\eqref{eq:chis}`) for `V(ε) V(ε)ᴴ = I + O(ε)`: ARZF. -/
theorem tendsto_conditionNumber_arzf_of_isBigO {ιL m : Type*} [Fintype ιL] [DecidableEq ιL]
    [Nonempty ιL] [Fintype m] {V : ℝ → Matrix ιL m ℂ}
    (hV : (fun ε ↦ V ε * (V ε)ᴴ - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam) :
    let sMin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    let sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    Tendsto (fun ε ↦ TauCeti.conditionNumber (V ε * (V ε)ᴴ + arzfRegMatrix s lam)) (nhds 0)
      (nhds ((lam * sMin⁻¹ ^ 2 + 1) / (lam * sMax⁻¹ ^ 2 + 1))) :=
  tendsto_conditionNumber_gram_arzf (tendsto_one_of_sub_one_isBigO hV) hs hlam

/-- Theorem 2.10 (`\label{prop:arzf_cond}`, `\eqref{eq:chis}`) for `V(ε) V(ε)ᴴ = I + O(ε)`: RZF. -/
theorem tendsto_conditionNumber_rzf_of_isBigO {ιL m : Type*} [Fintype ιL] [DecidableEq ιL]
    [Nonempty ιL] [Fintype m] {V : ℝ → Matrix ιL m ℂ}
    (hV : (fun ε ↦ V ε * (V ε)ᴴ - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam) :
    let sMin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    let sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    Tendsto (fun ε ↦ TauCeti.conditionNumber (S * (V ε * (V ε)ᴴ) * S + (lam : ℂ) • 1))
      (nhds 0) (nhds ((lam + sMax ^ 2) / (lam + sMin ^ 2))) :=
  tendsto_conditionNumber_gram_rzf (tendsto_one_of_sub_one_isBigO hV) hs hlam

/-- Square `V(ε)ᴴ V(ε) = I + O(ε)` form of Theorem 2.10: ARZF. -/
theorem tendsto_conditionNumber_conjTranspose_arzf_of_isBigO {ιL m : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] [Fintype m] {V : ℝ → Matrix m ιL ℂ}
    (hV : (fun ε ↦ (V ε)ᴴ * V ε - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam) :
    let sMin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    let sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    Tendsto (fun ε ↦ TauCeti.conditionNumber ((V ε)ᴴ * V ε + arzfRegMatrix s lam)) (nhds 0)
      (nhds ((lam * sMin⁻¹ ^ 2 + 1) / (lam * sMax⁻¹ ^ 2 + 1))) :=
  tendsto_conditionNumber_gram_arzf (tendsto_one_of_sub_one_isBigO hV) hs hlam

/-- Square `V(ε)ᴴ V(ε) = I + O(ε)` form of Theorem 2.10: RZF. -/
theorem tendsto_conditionNumber_conjTranspose_rzf_of_isBigO {ιL m : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] [Fintype m] {V : ℝ → Matrix m ιL ℂ}
    (hV : (fun ε ↦ (V ε)ᴴ * V ε - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam) :
    let sMin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    let sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    Tendsto (fun ε ↦ TauCeti.conditionNumber (S * ((V ε)ᴴ * V ε) * S + (lam : ℂ) • 1))
      (nhds 0) (nhds ((lam + sMax ^ 2) / (lam + sMin ^ 2))) :=
  tendsto_conditionNumber_gram_rzf (tendsto_one_of_sub_one_isBigO hV) hs hlam

end ConditionLimits

/-! ### Comparison and sharp geometric-mean threshold -/

section Comparison

/-- Limiting ARZF condition number formula `(λ sMin⁻² + 1) / (λ sMax⁻² + 1)`. -/
@[expose] noncomputable def arzfCond (sMin sMax lam : ℝ) : ℝ :=
  (lam * sMin⁻¹ ^ 2 + 1) / (lam * sMax⁻¹ ^ 2 + 1)

/-- Definitional equality for `arzfCond`. -/
theorem arzfCond_def (sMin sMax lam : ℝ) :
    arzfCond sMin sMax lam = (lam * sMin⁻¹ ^ 2 + 1) / (lam * sMax⁻¹ ^ 2 + 1) := rfl

/-- Evaluation of `arzfCond`. -/
@[simp, grind =]
theorem arzfCond_apply (sMin sMax lam : ℝ) :
    arzfCond sMin sMax lam = (lam * sMin⁻¹ ^ 2 + 1) / (lam * sMax⁻¹ ^ 2 + 1) := rfl

/-- Limiting scaled RZF condition number formula `(λ + sMax²) / (λ + sMin²)`. -/
@[expose] noncomputable def rzfCond (sMin sMax lam : ℝ) : ℝ :=
  (lam + sMax ^ 2) / (lam + sMin ^ 2)

/-- Definitional equality for `rzfCond`. -/
theorem rzfCond_def (sMin sMax lam : ℝ) :
    rzfCond sMin sMax lam = (lam + sMax ^ 2) / (lam + sMin ^ 2) := rfl

/-- Evaluation of `rzfCond`. -/
@[simp, grind =]
theorem rzfCond_apply (sMin sMax lam : ℝ) :
    rzfCond sMin sMax lam = (lam + sMax ^ 2) / (lam + sMin ^ 2) := rfl

private lemma rzfCond_sub_arzfCond_eq {sMin sMax lam : ℝ}
    (hsMin : 0 < sMin) (hsMax : 0 < sMax) (hlam : 0 ≤ lam) :
    rzfCond sMin sMax lam - arzfCond sMin sMax lam =
      (sMax ^ 2 - sMin ^ 2) * (sMin * sMax - lam) * (sMin * sMax + lam) /
        (sMin ^ 2 * (lam + sMin ^ 2) * (lam + sMax ^ 2)) := by
  rw [rzfCond_def, arzfCond_def]
  have h1 : lam + sMin ^ 2 ≠ 0 := by positivity
  have h2 : lam + sMax ^ 2 ≠ 0 := by positivity
  have h3 : lam * sMax⁻¹ ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hsMin.ne', hsMax.ne', h1, h2, h3]; ring

/-- Sharp threshold (Remark 8): `χ(A₀) < χ(B₀) ↔ λ < sMin * sMax`. -/
theorem arzfCond_lt_rzfCond_iff {sMin sMax lam : ℝ}
    (hsMin : 0 < sMin) (hs : sMin < sMax) (hlam : 0 ≤ lam) :
    arzfCond sMin sMax lam < rzfCond sMin sMax lam ↔ lam < sMin * sMax := by
  have hsMax : 0 < sMax := hsMin.trans hs
  have hDen_pos : 0 < sMin ^ 2 * (lam + sMin ^ 2) * (lam + sMax ^ 2) := by positivity
  have hSq_pos : 0 < sMax ^ 2 - sMin ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hs)
  have hSum_pos : 0 < sMin * sMax + lam := by positivity
  rw [← sub_pos, rzfCond_sub_arzfCond_eq hsMin hsMax hlam, div_pos_iff_of_pos_right hDen_pos,
    mul_pos_iff_of_pos_right hSum_pos, mul_pos_iff_of_pos_left hSq_pos, sub_pos]

/-- Sharp reverse threshold: `χ(B₀) < χ(A₀) ↔ sMin * sMax < λ`. -/
theorem rzfCond_lt_arzfCond_iff {sMin sMax lam : ℝ}
    (hsMin : 0 < sMin) (hs : sMin < sMax) (hlam : 0 ≤ lam) :
    rzfCond sMin sMax lam < arzfCond sMin sMax lam ↔ sMin * sMax < lam := by
  have hsMax : 0 < sMax := hsMin.trans hs
  have hDen_pos : 0 < sMin ^ 2 * (lam + sMin ^ 2) * (lam + sMax ^ 2) := by positivity
  have hSq_pos : 0 < sMax ^ 2 - sMin ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hs)
  have hSum_pos : 0 < sMin * sMax + lam := by positivity
  rw [← sub_neg, rzfCond_sub_arzfCond_eq hsMin hsMax hlam, div_neg_iff]
  refine ⟨?_, fun hlt ↦ Or.inr
    ⟨mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hSq_pos (sub_neg.mpr hlt)) hSum_pos, hDen_pos⟩⟩
  rintro (⟨_, hDen⟩ | ⟨hNum, _⟩)
  · linarith
  · have hMul : (sMax ^ 2 - sMin ^ 2) * (sMin * sMax - lam) < 0 := by nlinarith
    have hSub : sMin * sMax - lam < 0 := by nlinarith
    linarith

/-- Exact equality criterion at the geometric-mean threshold `λ = sMin * sMax`. -/
theorem arzfCond_eq_rzfCond_iff {sMin sMax lam : ℝ}
    (hsMin : 0 < sMin) (hs : sMin < sMax) (hlam : 0 ≤ lam) :
    arzfCond sMin sMax lam = rzfCond sMin sMax lam ↔ lam = sMin * sMax := by
  have hsMax : 0 < sMax := hsMin.trans hs
  have hDen_ne : sMin ^ 2 * (lam + sMin ^ 2) * (lam + sMax ^ 2) ≠ 0 := by positivity
  have hSq_ne : sMax ^ 2 - sMin ^ 2 ≠ 0 := (sub_pos.mpr (sq_lt_sq' (by linarith) hs)).ne'
  have hSum_ne : sMin * sMax + lam ≠ 0 := by positivity
  rw [eq_comm, ← sub_eq_zero, rzfCond_sub_arzfCond_eq hsMin hsMax hlam, div_eq_zero_iff]
  simp [hDen_ne, hSq_ne, hSum_ne, sub_eq_zero, eq_comm]

/-- Equality of limiting condition numbers at `λ = sMin * sMax` for any positive `sMin, sMax`. -/
theorem arzfCond_eq_rzfCond_of_mul {sMin sMax lam : ℝ}
    (hsMin : 0 < sMin) (hsMax : 0 < sMax) (hlam : lam = sMin * sMax) :
    arzfCond sMin sMax lam = rzfCond sMin sMax lam := by
  have hDiff := rzfCond_sub_arzfCond_eq hsMin hsMax (hlam ▸ mul_nonneg hsMin.le hsMax.le)
  have hZero : rzfCond sMin sMax lam - arzfCond sMin sMax lam = 0 := by
    rw [hDiff, hlam, sub_self, mul_zero, zero_mul, zero_div]
  exact (sub_eq_zero.mp hZero).symm

private lemma eventually_lt_of_tendsto_lt {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto f (nhds 0) (nhds a)) (hg : Tendsto g (nhds 0) (nhds b)) (hab : a < b) :
    ∀ᶠ ε in nhds 0, f ε < g ε :=
  ((hg.sub hf).eventually (Ioi_mem_nhds (sub_pos.mpr hab))).mono fun _ h ↦ sub_pos.mp h

/-- Sharp eventual comparison `χ(A(ε)) < χ(B(ε))` for `G(ε) → I` when `λ < sMin * sMax`. -/
theorem eventually_conditionNumber_gram_arzf_lt_rzf_of_lt_mul {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] {G : ℝ → Matrix ιL ιL ℂ}
    (hG : Tendsto G (nhds 0) (nhds 1)) {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hs_lt : Finset.univ.inf' Finset.univ_nonempty s < Finset.univ.sup' Finset.univ_nonempty s)
    (hlam_lt : lam <
      Finset.univ.inf' Finset.univ_nonempty s * Finset.univ.sup' Finset.univ_nonempty s) :
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber (G ε + arzfRegMatrix s lam) <
        TauCeti.conditionNumber (S * G ε * S + (lam : ℂ) • 1) :=
  eventually_lt_of_tendsto_lt (tendsto_conditionNumber_gram_arzf hG hs hlam)
    (tendsto_conditionNumber_gram_rzf hG hs hlam)
    ((arzfCond_lt_rzfCond_iff ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun l _ ↦ hs l)
      hs_lt hlam).mpr hlam_lt)

/-- Sharp eventual comparison `χ(B(ε)) < χ(A(ε))` for `G(ε) → I` when `sMin * sMax < λ`. -/
theorem eventually_conditionNumber_gram_rzf_lt_arzf_of_mul_lt {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] {G : ℝ → Matrix ιL ιL ℂ}
    (hG : Tendsto G (nhds 0) (nhds 1)) {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hs_lt : Finset.univ.inf' Finset.univ_nonempty s < Finset.univ.sup' Finset.univ_nonempty s)
    (hlam_gt : Finset.univ.inf' Finset.univ_nonempty s *
      Finset.univ.sup' Finset.univ_nonempty s < lam) :
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber (S * G ε * S + (lam : ℂ) • 1) <
        TauCeti.conditionNumber (G ε + arzfRegMatrix s lam) :=
  eventually_lt_of_tendsto_lt (tendsto_conditionNumber_gram_rzf hG hs hlam)
    (tendsto_conditionNumber_gram_arzf hG hs hlam)
    ((rzfCond_lt_arzfCond_iff ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun l _ ↦ hs l)
      hs_lt hlam).mpr hlam_gt)

private lemma eventually_conditionNumber_gram_arzf_lt_rzf {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] {G : ℝ → Matrix ιL ιL ℂ}
    (hG : Tendsto G (nhds 0) (nhds 1)) {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ}
    (hlam : 0 ≤ lam) (h1 : lam < (Finset.univ.inf' Finset.univ_nonempty s) ^ 2)
    (h2 : (Finset.univ.inf' Finset.univ_nonempty s) ^ 2 <
      (Finset.univ.sup' Finset.univ_nonempty s) ^ 2) :
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber (G ε + arzfRegMatrix s lam) <
        TauCeti.conditionNumber (S * G ε * S + (lam : ℂ) • 1) := by
  have hsMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty s :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun l _ ↦ hs l
  obtain ⟨l₀⟩ := ‹Nonempty ιL›
  have hsMax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty s :=
    lt_of_lt_of_le (hs l₀) (Finset.le_sup' s (Finset.mem_univ l₀))
  have hs_lt : Finset.univ.inf' Finset.univ_nonempty s <
      Finset.univ.sup' Finset.univ_nonempty s := by nlinarith
  exact eventually_conditionNumber_gram_arzf_lt_rzf_of_lt_mul hG hs hlam hs_lt (by nlinarith)

private lemma eventually_conditionNumber_gram_rzf_lt_arzf {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] {G : ℝ → Matrix ιL ιL ℂ}
    (hG : Tendsto G (nhds 0) (nhds 1)) {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ}
    (h1 : (Finset.univ.inf' Finset.univ_nonempty s) ^ 2 <
      (Finset.univ.sup' Finset.univ_nonempty s) ^ 2)
    (h2 : (Finset.univ.sup' Finset.univ_nonempty s) ^ 2 < lam) :
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber (S * G ε * S + (lam : ℂ) • 1) <
        TauCeti.conditionNumber (G ε + arzfRegMatrix s lam) := by
  have hsMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty s :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun l _ ↦ hs l
  obtain ⟨l₀⟩ := ‹Nonempty ιL›
  have hsMax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty s :=
    lt_of_lt_of_le (hs l₀) (Finset.le_sup' s (Finset.mem_univ l₀))
  have hs_lt : Finset.univ.inf' Finset.univ_nonempty s <
      Finset.univ.sup' Finset.univ_nonempty s := by nlinarith
  exact eventually_conditionNumber_gram_rzf_lt_arzf_of_mul_lt hG hs
    ((sq_nonneg _).trans (h1.trans h2).le) hs_lt (by nlinarith)

/-- Theorem 2.10 part 1: for `V(ε) V(ε)ᴴ = I + O(ε)` and
`λ < sMin² < sMax²`, eventually `χ(V(ε) V(ε)ᴴ + λ S⁻²) < χ(S V(ε) V(ε)ᴴ S + λ I)` as `ε → 0`. -/
theorem eventually_conditionNumber_arzf_lt_rzf {ιL m : Type*} [Fintype ιL] [DecidableEq ιL]
    [Nonempty ιL] [Fintype m] {V : ℝ → Matrix ιL m ℂ}
    (hV : (fun ε ↦ V ε * (V ε)ᴴ - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam)
    (h1 : lam < (Finset.univ.inf' Finset.univ_nonempty s) ^ 2)
    (h2 : (Finset.univ.inf' Finset.univ_nonempty s) ^ 2 <
      (Finset.univ.sup' Finset.univ_nonempty s) ^ 2) :
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber (V ε * (V ε)ᴴ + arzfRegMatrix s lam) <
        TauCeti.conditionNumber (S * (V ε * (V ε)ᴴ) * S + (lam : ℂ) • 1) :=
  eventually_conditionNumber_gram_arzf_lt_rzf (tendsto_one_of_sub_one_isBigO hV) hs hlam h1 h2

/-- Theorem 2.10 part 2: for `V(ε) V(ε)ᴴ = I + O(ε)` and
`sMin² < sMax² < λ`, eventually `χ(S V(ε) V(ε)ᴴ S + λ I) < χ(V(ε) V(ε)ᴴ + λ S⁻²)` as `ε → 0`. -/
theorem eventually_conditionNumber_rzf_lt_arzf {ιL m : Type*} [Fintype ιL] [DecidableEq ιL]
    [Nonempty ιL] [Fintype m] {V : ℝ → Matrix ιL m ℂ}
    (hV : (fun ε ↦ V ε * (V ε)ᴴ - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ}
    (h1 : (Finset.univ.inf' Finset.univ_nonempty s) ^ 2 <
      (Finset.univ.sup' Finset.univ_nonempty s) ^ 2)
    (h2 : (Finset.univ.sup' Finset.univ_nonempty s) ^ 2 < lam) :
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber (S * (V ε * (V ε)ᴴ) * S + (lam : ℂ) • 1) <
        TauCeti.conditionNumber (V ε * (V ε)ᴴ + arzfRegMatrix s lam) :=
  eventually_conditionNumber_gram_rzf_lt_arzf (tendsto_one_of_sub_one_isBigO hV) hs h1 h2

/-- Theorem 2.10 part 1 in the square `V(ε)ᴴ V(ε) = I + O(ε)` form. -/
theorem eventually_conditionNumber_conjTranspose_arzf_lt_rzf {ιL m : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] [Fintype m] {V : ℝ → Matrix m ιL ℂ}
    (hV : (fun ε ↦ (V ε)ᴴ * V ε - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ} (hlam : 0 ≤ lam)
    (h1 : lam < (Finset.univ.inf' Finset.univ_nonempty s) ^ 2)
    (h2 : (Finset.univ.inf' Finset.univ_nonempty s) ^ 2 <
      (Finset.univ.sup' Finset.univ_nonempty s) ^ 2) :
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber ((V ε)ᴴ * V ε + arzfRegMatrix s lam) <
        TauCeti.conditionNumber (S * ((V ε)ᴴ * V ε) * S + (lam : ℂ) • 1) :=
  eventually_conditionNumber_gram_arzf_lt_rzf (tendsto_one_of_sub_one_isBigO hV) hs hlam h1 h2

/-- Theorem 2.10 part 2 in the square `V(ε)ᴴ V(ε) = I + O(ε)` form. -/
theorem eventually_conditionNumber_conjTranspose_rzf_lt_arzf {ιL m : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] [Fintype m] {V : ℝ → Matrix m ιL ℂ}
    (hV : (fun ε ↦ (V ε)ᴴ * V ε - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {lam : ℝ}
    (h1 : (Finset.univ.inf' Finset.univ_nonempty s) ^ 2 <
      (Finset.univ.sup' Finset.univ_nonempty s) ^ 2)
    (h2 : (Finset.univ.sup' Finset.univ_nonempty s) ^ 2 < lam) :
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber (S * ((V ε)ᴴ * V ε) * S + (lam : ℂ) • 1) <
        TauCeti.conditionNumber ((V ε)ᴴ * V ε + arzfRegMatrix s lam) :=
  eventually_conditionNumber_gram_rzf_lt_arzf (tendsto_one_of_sub_one_isBigO hV) hs h1 h2

/-- Baseline regularization `λ = L σ² / P` variant of Theorem 2.10
part 1. -/
theorem eventually_conditionNumber_arzf_lt_rzf_baseline {ιL m : Type*} [Fintype ιL] [DecidableEq ιL]
    [Nonempty ιL] [Fintype m] {V : ℝ → Matrix ιL m ℂ}
    (hV : (fun ε ↦ V ε * (V ε)ᴴ - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {σ P : ℝ} (hP : 0 < P)
    (h1 : arzfBaselineRegParam (Fintype.card ιL) σ P <
      (Finset.univ.inf' Finset.univ_nonempty s) ^ 2)
    (h2 : (Finset.univ.inf' Finset.univ_nonempty s) ^ 2 <
      (Finset.univ.sup' Finset.univ_nonempty s) ^ 2) :
    let lam : ℝ := arzfBaselineRegParam (Fintype.card ιL) σ P
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber (V ε * (V ε)ᴴ + arzfRegMatrix s lam) <
        TauCeti.conditionNumber (S * (V ε * (V ε)ᴴ) * S + (lam : ℂ) • 1) :=
  eventually_conditionNumber_arzf_lt_rzf hV hs
    (by rw [arzfBaselineRegParam_def]; positivity) h1 h2

/-- Baseline regularization `λ = L σ² / P` variant of Theorem 2.10
part 2. -/
theorem eventually_conditionNumber_rzf_lt_arzf_baseline {ιL m : Type*} [Fintype ιL] [DecidableEq ιL]
    [Nonempty ιL] [Fintype m] {V : ℝ → Matrix ιL m ℂ}
    (hV : (fun ε ↦ V ε * (V ε)ᴴ - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) (σ P : ℝ)
    (h1 : (Finset.univ.inf' Finset.univ_nonempty s) ^ 2 <
      (Finset.univ.sup' Finset.univ_nonempty s) ^ 2)
    (h2 : (Finset.univ.sup' Finset.univ_nonempty s) ^ 2 <
      arzfBaselineRegParam (Fintype.card ιL) σ P) :
    let lam : ℝ := arzfBaselineRegParam (Fintype.card ιL) σ P
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber (S * (V ε * (V ε)ᴴ) * S + (lam : ℂ) • 1) <
        TauCeti.conditionNumber (V ε * (V ε)ᴴ + arzfRegMatrix s lam) :=
  eventually_conditionNumber_rzf_lt_arzf hV hs h1 h2

/-- Square `V(ε)ᴴ V(ε)` baseline regularization `λ = L σ² / P` variant, part 1. -/
theorem eventually_conditionNumber_conjTranspose_arzf_lt_rzf_baseline {ιL m : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] [Fintype m] {V : ℝ → Matrix m ιL ℂ}
    (hV : (fun ε ↦ (V ε)ᴴ * V ε - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) {σ P : ℝ} (hP : 0 < P)
    (h1 : arzfBaselineRegParam (Fintype.card ιL) σ P <
      (Finset.univ.inf' Finset.univ_nonempty s) ^ 2)
    (h2 : (Finset.univ.inf' Finset.univ_nonempty s) ^ 2 <
      (Finset.univ.sup' Finset.univ_nonempty s) ^ 2) :
    let lam : ℝ := arzfBaselineRegParam (Fintype.card ιL) σ P
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber ((V ε)ᴴ * V ε + arzfRegMatrix s lam) <
        TauCeti.conditionNumber (S * ((V ε)ᴴ * V ε) * S + (lam : ℂ) • 1) :=
  eventually_conditionNumber_conjTranspose_arzf_lt_rzf hV hs
    (by rw [arzfBaselineRegParam_def]; positivity) h1 h2

/-- Square `V(ε)ᴴ V(ε)` baseline regularization `λ = L σ² / P` variant, part 2. -/
theorem eventually_conditionNumber_conjTranspose_rzf_lt_arzf_baseline {ιL m : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] [Fintype m] {V : ℝ → Matrix m ιL ℂ}
    (hV : (fun ε ↦ (V ε)ᴴ * V ε - 1) =O[nhds 0] (fun ε : ℝ ↦ ε))
    {s : ιL → ℝ} (hs : ∀ l, 0 < s l) (σ P : ℝ)
    (h1 : (Finset.univ.inf' Finset.univ_nonempty s) ^ 2 <
      (Finset.univ.sup' Finset.univ_nonempty s) ^ 2)
    (h2 : (Finset.univ.sup' Finset.univ_nonempty s) ^ 2 <
      arzfBaselineRegParam (Fintype.card ιL) σ P) :
    let lam : ℝ := arzfBaselineRegParam (Fintype.card ιL) σ P
    let S : Matrix ιL ιL ℂ := Matrix.diagonal fun l ↦ (s l : ℂ)
    ∀ᶠ ε in nhds 0,
      TauCeti.conditionNumber (S * ((V ε)ᴴ * V ε) * S + (lam : ℂ) • 1) <
        TauCeti.conditionNumber ((V ε)ᴴ * V ε + arzfRegMatrix s lam) :=
  eventually_conditionNumber_conjTranspose_rzf_lt_arzf hV hs h1 h2

end Comparison

/-! ### Concrete 2-user witness verification -/

section Witness

/-- Concrete 2-user, 4-transmit-antenna perturbation family `V(ε)` with `V(ε) V(ε)ᴴ = I + O(ε)`
(inter-user correlation `ε` between stream `⟨0, 0⟩` and stream `⟨1, 0⟩`). -/
@[expose] def witnessCondV (ε : ℝ) : Matrix (Σ k : Fin 2, Fin (witnessL k)) (Fin 4) ℂ :=
  Matrix.of fun ⟨k, _⟩ t ↦ if k = 0 then ![1, 0, 0, 0] t else ![(ε : ℂ), 1, 0, 0] t

/-- Definitional equality for `witnessCondV`. -/
theorem witnessCondV_def (ε : ℝ) :
    witnessCondV ε =
      Matrix.of fun ⟨k, _⟩ t ↦ if k = 0 then ![1, 0, 0, 0] t else ![(ε : ℂ), 1, 0, 0] t := rfl

/-- Entrywise evaluation of `witnessCondV`. -/
@[simp, grind =]
theorem witnessCondV_apply (ε : ℝ) (kl : Σ k : Fin 2, Fin (witnessL k)) (t : Fin 4) :
    witnessCondV ε kl t = if kl.1 = 0 then ![1, 0, 0, 0] t else ![(ε : ℂ), 1, 0, 0] t := rfl

/-- `witnessCondV ε * (witnessCondV ε)ᴴ - 1 = O(ε)` as `ε → 0` in the `ℓ²` operator norm. -/
theorem witnessCondV_mul_conjTranspose_sub_one_isBigO :
    (fun ε : ℝ ↦ witnessCondV ε * (witnessCondV ε)ᴴ - 1) =O[nhds 0] id := by
  let J : Matrix (Σ k : Fin 2, Fin (witnessL k)) (Σ k : Fin 2, Fin (witnessL k)) ℂ :=
    Matrix.of fun a b ↦ if a = b then 0 else 1
  let E : Matrix (Σ k : Fin 2, Fin (witnessL k)) (Σ k : Fin 2, Fin (witnessL k)) ℂ :=
    Matrix.of fun a b ↦ if a = ⟨1, 0⟩ ∧ b = ⟨1, 0⟩ then 1 else 0
  have hEq : ∀ ε : ℝ,
      witnessCondV ε * (witnessCondV ε)ᴴ - 1 = (ε : ℂ) • J + ((ε : ℂ) ^ 2) • E := by
    intro ε; ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    fin_cases k₁ <;> fin_cases l₁ <;> fin_cases k₂ <;> fin_cases l₂ <;>
      simp [J, E, Matrix.mul_apply, Fin.sum_univ_four, sq]
  have h1 : (fun ε : ℝ ↦ (ε : ℂ) • J) =O[nhds 0] id :=
    isBigO_iff.mpr ⟨‖J‖, Eventually.of_forall fun ε ↦ by
      rw [norm_smul, Complex.norm_real, mul_comm]; rfl⟩
  have h2 : (fun ε : ℝ ↦ ((ε : ℂ) ^ 2) • E) =O[nhds 0] id := by
    refine isBigO_iff.mpr ⟨‖E‖, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    have hε2 : |ε| ^ 2 ≤ |ε| := by nlinarith [abs_nonneg ε]
    calc ‖((ε : ℂ) ^ 2) • E‖ = |ε| ^ 2 * ‖E‖ := by
          rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |ε| * ‖E‖ := mul_le_mul_of_nonneg_right hε2 (norm_nonneg E)
      _ = ‖E‖ * ‖(id ε : ℝ)‖ := by rw [Real.norm_eq_abs, id_eq, mul_comm]
  simpa only [hEq] using h1.add h2

private lemma witness_truncSingVals_pos :
    ∀ kl : Σ k : Fin 2, Fin (witnessL k),
      0 < truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 := by
  rintro ⟨k, l⟩; fin_cases k <;> fin_cases l <;> simp

private lemma witness_truncSingVals_inf' :
    Finset.univ.inf' Finset.univ_nonempty
        (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
          truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) = 1 :=
  le_antisymm
    ((Finset.inf'_le (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
      truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
      (Finset.mem_univ (⟨1, 0⟩ : Σ k : Fin 2, Fin (witnessL k)))).trans_eq (by simp))
    (Finset.le_inf' _ _ fun ⟨k, l⟩ _ ↦ by fin_cases k <;> fin_cases l <;> simp)

private lemma witness_truncSingVals_sup' :
    Finset.univ.sup' Finset.univ_nonempty
        (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
          truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) = 2 :=
  le_antisymm
    (Finset.sup'_le _ _ fun ⟨k, l⟩ _ ↦ by fin_cases k <;> fin_cases l <;> simp)
    ((Finset.le_sup' (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
      truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
      (Finset.mem_univ (⟨0, 0⟩ : Σ k : Fin 2, Fin (witnessL k)))).trans_eq (by simp))

private lemma witness_arzfLimit_eval {lam : ℝ} (hlam : 0 ≤ lam) :
    let sTrunc : (Σ k : Fin 2, Fin (witnessL k)) → ℝ :=
      fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2
    TauCeti.conditionNumber (1 + arzfRegMatrix sTrunc lam) =
      (lam * 1⁻¹ ^ 2 + 1) / (lam * 2⁻¹ ^ 2 + 1) := by
  intro sTrunc
  rw [conditionNumber_arzfLimit witness_truncSingVals_pos hlam,
    witness_truncSingVals_inf', witness_truncSingVals_sup']

private lemma witness_rzfScaledLimit_eval {lam : ℝ} (hlam : 0 ≤ lam) :
    let sTrunc : (Σ k : Fin 2, Fin (witnessL k)) → ℝ :=
      fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2
    TauCeti.conditionNumber
        (Matrix.diagonal (fun kl ↦ ((sTrunc kl ^ 2 : ℝ) : ℂ)) + (lam : ℂ) • 1) =
      (lam + 2 ^ 2) / (lam + 1 ^ 2) := by
  intro sTrunc
  rw [conditionNumber_rzfScaledLimit witness_truncSingVals_pos hlam,
    witness_truncSingVals_inf', witness_truncSingVals_sup']

/-- Concrete Case 1 (`λ = 1 / 2 < sMin² = 1 < sMax² = 4`): `χ(A₀) = 4 / 3 < 3 = χ(B₀)` and
`χ(A(ε)) < χ(B(ε))` eventually as `ε → 0`. -/
theorem witness_eventually_conditionNumber_case1 :
    let sTrunc : (Σ k : Fin 2, Fin (witnessL k)) → ℝ :=
      fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2
    let S : Matrix (Σ k : Fin 2, Fin (witnessL k)) (Σ k : Fin 2, Fin (witnessL k)) ℂ :=
      Matrix.diagonal fun kl ↦ (sTrunc kl : ℂ)
    TauCeti.conditionNumber (1 + arzfRegMatrix sTrunc (1 / 2)) = 4 / 3 ∧
      TauCeti.conditionNumber
        (Matrix.diagonal (fun kl ↦ ((sTrunc kl ^ 2 : ℝ) : ℂ)) + ((1 / 2 : ℝ) : ℂ) • 1) = 3 ∧
      ((4 / 3 : ℝ) < 3) ∧
      ∀ᶠ ε in nhds 0,
        TauCeti.conditionNumber
            (witnessCondV ε * (witnessCondV ε)ᴴ + arzfRegMatrix sTrunc (1 / 2)) <
          TauCeti.conditionNumber
            (S * (witnessCondV ε * (witnessCondV ε)ᴴ) * S + ((1 / 2 : ℝ) : ℂ) • 1) :=
  ⟨by rw [witness_arzfLimit_eval (by norm_num)]; norm_num,
   by rw [witness_rzfScaledLimit_eval (by norm_num)]; norm_num,
   by norm_num,
   eventually_conditionNumber_arzf_lt_rzf witnessCondV_mul_conjTranspose_sub_one_isBigO
     witness_truncSingVals_pos (by norm_num)
     (by rw [witness_truncSingVals_inf']; norm_num)
     (by rw [witness_truncSingVals_inf', witness_truncSingVals_sup']; norm_num)⟩

/-- Concrete Case 2 (`sMin² = 1 < sMax² = 4 < λ = 8`): `χ(A₀) = 3 > 4 / 3 = χ(B₀)` and
`χ(B(ε)) < χ(A(ε))` eventually as `ε → 0`. -/
theorem witness_eventually_conditionNumber_case2 :
    let sTrunc : (Σ k : Fin 2, Fin (witnessL k)) → ℝ :=
      fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2
    let S : Matrix (Σ k : Fin 2, Fin (witnessL k)) (Σ k : Fin 2, Fin (witnessL k)) ℂ :=
      Matrix.diagonal fun kl ↦ (sTrunc kl : ℂ)
    TauCeti.conditionNumber (1 + arzfRegMatrix sTrunc 8) = 3 ∧
      TauCeti.conditionNumber
        (Matrix.diagonal (fun kl ↦ ((sTrunc kl ^ 2 : ℝ) : ℂ)) + ((8 : ℝ) : ℂ) • 1) = 4 / 3 ∧
      ((4 / 3 : ℝ) < 3) ∧
      ∀ᶠ ε in nhds 0,
        TauCeti.conditionNumber
            (S * (witnessCondV ε * (witnessCondV ε)ᴴ) * S + ((8 : ℝ) : ℂ) • 1) <
          TauCeti.conditionNumber
            (witnessCondV ε * (witnessCondV ε)ᴴ + arzfRegMatrix sTrunc 8) :=
  ⟨by rw [witness_arzfLimit_eval (by norm_num)]; norm_num,
   by rw [witness_rzfScaledLimit_eval (by norm_num)]; norm_num,
   by norm_num,
   eventually_conditionNumber_rzf_lt_arzf witnessCondV_mul_conjTranspose_sub_one_isBigO
     witness_truncSingVals_pos
     (by rw [witness_truncSingVals_inf', witness_truncSingVals_sup']; norm_num)
     (by rw [witness_truncSingVals_sup']; norm_num)⟩

/-- Intermediate regime (`1 < λ = 3 / 2 < 2 = sMin * sMax < 4`): `χ(A₀) = 20 / 11 < 11 / 5 = χ(B₀)`
and `χ(A(ε)) < χ(B(ε))` eventually as `ε → 0`. -/
theorem witness_conditionNumber_intermediate_lt :
    let sTrunc : (Σ k : Fin 2, Fin (witnessL k)) → ℝ :=
      fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2
    let S : Matrix (Σ k : Fin 2, Fin (witnessL k)) (Σ k : Fin 2, Fin (witnessL k)) ℂ :=
      Matrix.diagonal fun kl ↦ (sTrunc kl : ℂ)
    TauCeti.conditionNumber (1 + arzfRegMatrix sTrunc (3 / 2)) = 20 / 11 ∧
      TauCeti.conditionNumber
        (Matrix.diagonal (fun kl ↦ ((sTrunc kl ^ 2 : ℝ) : ℂ)) +
          ((3 / 2 : ℝ) : ℂ) • 1) = 11 / 5 ∧
      ((20 / 11 : ℝ) < 11 / 5) ∧
      ∀ᶠ ε in nhds 0,
        TauCeti.conditionNumber
            (witnessCondV ε * (witnessCondV ε)ᴴ + arzfRegMatrix sTrunc (3 / 2)) <
          TauCeti.conditionNumber
            (S * (witnessCondV ε * (witnessCondV ε)ᴴ) * S + ((3 / 2 : ℝ) : ℂ) • 1) :=
  ⟨by rw [witness_arzfLimit_eval (by norm_num)]; norm_num,
   by rw [witness_rzfScaledLimit_eval (by norm_num)]; norm_num,
   by norm_num,
   eventually_conditionNumber_gram_arzf_lt_rzf_of_lt_mul (lam := 3 / 2)
     (tendsto_one_of_sub_one_isBigO witnessCondV_mul_conjTranspose_sub_one_isBigO)
     witness_truncSingVals_pos (by norm_num)
     (by rw [witness_truncSingVals_inf', witness_truncSingVals_sup']; norm_num)
     (by rw [witness_truncSingVals_inf', witness_truncSingVals_sup']; norm_num)⟩

/-- Intermediate regime (`1 < sMin * sMax = 2 < λ = 3 < 4`): `χ(B₀) = 7 / 4 < 16 / 7 = χ(A₀)` and
`χ(B(ε)) < χ(A(ε))` eventually as `ε → 0`. -/
theorem witness_conditionNumber_intermediate_gt :
    let sTrunc : (Σ k : Fin 2, Fin (witnessL k)) → ℝ :=
      fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2
    let S : Matrix (Σ k : Fin 2, Fin (witnessL k)) (Σ k : Fin 2, Fin (witnessL k)) ℂ :=
      Matrix.diagonal fun kl ↦ (sTrunc kl : ℂ)
    TauCeti.conditionNumber (1 + arzfRegMatrix sTrunc 3) = 16 / 7 ∧
      TauCeti.conditionNumber
        (Matrix.diagonal (fun kl ↦ ((sTrunc kl ^ 2 : ℝ) : ℂ)) + ((3 : ℝ) : ℂ) • 1) = 7 / 4 ∧
      ((7 / 4 : ℝ) < 16 / 7) ∧
      ∀ᶠ ε in nhds 0,
        TauCeti.conditionNumber
            (S * (witnessCondV ε * (witnessCondV ε)ᴴ) * S + ((3 : ℝ) : ℂ) • 1) <
          TauCeti.conditionNumber
            (witnessCondV ε * (witnessCondV ε)ᴴ + arzfRegMatrix sTrunc 3) :=
  ⟨by rw [witness_arzfLimit_eval (by norm_num)]; norm_num,
   by rw [witness_rzfScaledLimit_eval (by norm_num)]; norm_num,
   by norm_num,
   eventually_conditionNumber_gram_rzf_lt_arzf_of_mul_lt (lam := 3)
     (tendsto_one_of_sub_one_isBigO witnessCondV_mul_conjTranspose_sub_one_isBigO)
     witness_truncSingVals_pos (by norm_num)
     (by rw [witness_truncSingVals_inf', witness_truncSingVals_sup']; norm_num)
     (by rw [witness_truncSingVals_inf', witness_truncSingVals_sup']; norm_num)⟩

/-- Exact geometric-mean threshold on the 2-user witness (`λ = sMin * sMax = 2`):
`χ(A₀) = χ(B₀) = 2`. -/
theorem witness_conditionNumber_threshold_eq :
    let sTrunc : (Σ k : Fin 2, Fin (witnessL k)) → ℝ :=
      fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2
    TauCeti.conditionNumber (1 + arzfRegMatrix sTrunc 2) = 2 ∧
      TauCeti.conditionNumber
        (Matrix.diagonal (fun kl ↦ ((sTrunc kl ^ 2 : ℝ) : ℂ)) + ((2 : ℝ) : ℂ) • 1) = 2 :=
  ⟨by rw [witness_arzfLimit_eval (by norm_num)]; norm_num,
   by rw [witness_rzfScaledLimit_eval (by norm_num)]; norm_num⟩

end Witness

end ConditionNumber

end Papers.arxiv_2107_00853
