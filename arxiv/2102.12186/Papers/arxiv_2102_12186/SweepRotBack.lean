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

public import Papers.arxiv_2102_12186.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius
/-!
# Hessenberg Rotation-Back Sweep and Forward Error Analysis

Descending $\mathrm{SU}(2)$ adjacent-plane rotation-back sweep reconstructing the diagonal,
superdiagonal, and right rank-one generator of $B U^*$ when $B + p q^*$ is lower triangular, exact
zero-rounding correctness, and linear-in-$n$ floating-point forward error bounds in the
upper-triangular Frobenius seminorm `‖·‖_T` and Euclidean norm under standard Lean axioms
(`arXiv:2102.12186v1`, `manuscript.tex`, lines 1478–1550 and
2401–2678).

## Main declarations
- `RotBackStepRound`, `RotBackSweepRound`: per-step and full-sweep IEEE rounding records.
- `RotBackState`, `RotBackOutput`, `rotBackStep`, `rotBackStateAt`, `algRotBack`, `rotBackAhat`.
- `algRotBack_zero_q`, `rotBackAhat_algRotBack_zero_apply`, `algRotBack_zero_d`,
  `algRotBack_zero_β`, `algRotBack_zero_correct`, `rotBackAhat_algRotBack_zero_eq_of_isHermitian`.
- `lem_rotback_approx`, `lem_rotback`.

## Source correspondence
- `\label{alg:rotback}` (lines 1478–1550): `RotBackStepRound`, `RotBackSweepRound`, `rotBackStep`,
  `rotBackStateAt`, `algRotBack`, `algRotBack_zero_correct`.
- `\label{lem:rotback}` (lines 2401–2678) and `\label{ahatdef}` (lines 2705–2715): `rotBackAhat`,
  `lem_rotback_approx`, `lem_rotback`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2102_12186
open Matrix
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Rounding-error records for the descending rotation-back sweep -/
/-- Rounding-error parameters for one descending step of Hessenberg rotation-back. -/
@[ext] structure RotBackStepRound where
  /-- Rounding errors of `p k₀ * star (q k₁)`. -/ mulPQ : ComplexMulRound
  /-- Rounding errors of rotating `[d k₀, -p k₀ * star (q k₁)]`. -/ mvDiagSup : MatVec2Round
  /-- Rounding errors of rotating `[γ k, d k₁]`. -/ mvSubDiag : MatVec2Round
  /-- Rounding errors of rotating `[q k₀, q k₁]`. -/ mvQ : MatVec2Round
/-- Error bound. -/ def RotBackStepRound.BoundedBy (ρ : RotBackStepRound) (u : ℝ) : Prop :=
  ρ.mulPQ.BoundedBy u ∧ ρ.mvDiagSup.BoundedBy u ∧ ρ.mvSubDiag.BoundedBy u ∧ ρ.mvQ.BoundedBy u
/-- Zero record. -/ def RotBackStepRound.zero : RotBackStepRound :=
  ⟨ComplexMulRound.zero, MatVec2Round.zero, MatVec2Round.zero, MatVec2Round.zero⟩
/-- Uniform record. -/ def RotBackStepRound.uniform (δ : ℝ) : RotBackStepRound :=
  ⟨ComplexMulRound.uniform δ, MatVec2Round.uniform δ, MatVec2Round.uniform δ,
    MatVec2Round.uniform δ⟩
@[simp] theorem RotBackStepRound.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) :
    RotBackStepRound.zero.BoundedBy u := by simp [BoundedBy, zero, hu]
/-- A uniform scalar error `|δ| ≤ u` satisfies `RotBackStepRound.BoundedBy u`. -/
theorem RotBackStepRound.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (RotBackStepRound.uniform δ).BoundedBy u :=
  ⟨ComplexMulRound.boundedBy_uniform hδ, MatVec2Round.boundedBy_uniform hδ,
    MatVec2Round.boundedBy_uniform hδ, MatVec2Round.boundedBy_uniform hδ⟩

/-- Full-sweep family of rounding-error parameters across all `n - 1` adjacent planes. -/
abbrev RotBackSweepRound (n : ℕ) : Type := Fin (n - 1) → RotBackStepRound
/-- Sweep error bound. -/
def RotBackSweepRound.BoundedBy {n : ℕ} (ρ : RotBackSweepRound n) (u : ℝ) : Prop :=
  ∀ k : Fin (n - 1), (ρ k).BoundedBy u
/-- Zero sweep record. -/
def RotBackSweepRound.zero {n : ℕ} : RotBackSweepRound n := fun _ ↦ RotBackStepRound.zero
/-- Uniform sweep record. -/
def RotBackSweepRound.uniform {n : ℕ} (δ : ℝ) : RotBackSweepRound n :=
  fun _ ↦ RotBackStepRound.uniform δ
@[simp] theorem RotBackSweepRound.boundedBy_zero {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (RotBackSweepRound.zero (n := n)).BoundedBy u := fun _ ↦ RotBackStepRound.boundedBy_zero hu
/-- Every uniform sweep rounding record with `|δ| ≤ u` satisfies `RotBackSweepRound.BoundedBy u`. -/
theorem RotBackSweepRound.boundedBy_uniform {n : ℕ} {δ u : ℝ} (hδ : |δ| ≤ u) :
    (RotBackSweepRound.uniform (n := n) δ).BoundedBy u :=
  fun _ ↦ RotBackStepRound.boundedBy_uniform hδ

/-! ### 2. Descending Hessenberg rotation-back sweep and generator reconstruction -/
/-- Intermediate generator state `(d, β, q)` during the descending rotation-back sweep. -/
@[ext] structure RotBackState (n : ℕ) where
  /-- Current diagonal vector. -/ d : Fin n → ℂ
  /-- Current superdiagonal vector. -/ β : Fin (n - 1) → ℂ
  /-- Current right rank-one generator vector. -/ q : Fin n → ℂ
/-- Final generator triple `(d, β, q)` returned by the Hessenberg rotation-back sweep. -/
@[ext] structure RotBackOutput (n : ℕ) where
  /-- Reconstructed diagonal vector of `B * Uᴴ`. -/ d : Fin n → ℂ
  /-- Reconstructed superdiagonal vector of `B * Uᴴ`. -/ β : Fin (n - 1) → ℂ
  /-- Rotated right rank-one generator `U *ᵥ q`. -/ q : Fin n → ℂ

section SweepDefs
variable {n : ℕ} (Qhat : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (d : Fin n → ℂ)
  (γ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) (ρ : RotBackSweepRound n)
/-- Single descending step at 0-indexed plane `k : Fin (n - 1)` in the `(k, k + 1)`-plane. -/
def rotBackStep (Qh : Matrix (Fin 2) (Fin 2) ℂ) (γk : ℂ) (p : Fin n → ℂ)
    (ρk : RotBackStepRound) (k : Fin (n - 1)) (st : RotBackState n) : RotBackState n :=
  let k₀ : Fin n := ⟨k.1, by omega⟩; let k₁ : Fin n := ⟨k.1 + 1, by omega⟩
  let ds := flMatVec2 (Qh.map star) ![st.d k₀, -flCMul (p k₀) (star (st.q k₁)) ρk.mulPQ]
    ρk.mvDiagSup
  let d1New := flMatVec2 (Qh.map star) ![γk, st.d k₁] ρk.mvSubDiag 1
  let qPair := flMatVec2 Qh ![st.q k₀, st.q k₁] ρk.mvQ
  { d := fun i ↦ if i = k₀ then ds 0 else if i = k₁ then d1New else st.d i
    β := fun j ↦ if j = k then ds 1 else st.β j
    q := fun i ↦ if i = k₀ then qPair 0 else if i = k₁ then qPair 1 else st.q i }
/-- State of the descending Hessenberg rotation-back sweep after applying planes `n - 2, ..., s`. -/
def rotBackStateAt (s : ℕ) : RotBackState n :=
  ((List.finRange (n - 1)).drop s).foldr
    (fun k st ↦ rotBackStep (Qhat k) (γ k) p (ρ k) k st) ⟨d, 0, q⟩
/-- Initial state before any rotation-back steps have been applied (`n - 1 ≤ s`). -/
theorem rotBackStateAt_of_ge {s : ℕ} (hs : n - 1 ≤ s) :
    rotBackStateAt Qhat d γ p q ρ s = ⟨d, 0, q⟩ := by
  unfold rotBackStateAt; rw [List.drop_of_length_le (by simpa using hs), List.foldr_nil]
/-- Descending one-step unfolding of `rotBackStateAt` at plane `k : Fin (n - 1)`. -/
theorem rotBackStateAt_step (k : Fin (n - 1)) :
    rotBackStateAt Qhat d γ p q ρ k.1 =
      rotBackStep (Qhat k) (γ k) p (ρ k) k (rotBackStateAt Qhat d γ p q ρ (k.1 + 1)) := by
  unfold rotBackStateAt; have hk : k.1 < (List.finRange (n - 1)).length := by simp
  rw [List.drop_eq_getElem_cons hk, List.foldr_cons]; simp
/-- Descending $O(n)$ Hessenberg rotation-back sweep returning `(d, β, q)`. -/
def algRotBack : RotBackOutput n :=
  let st := rotBackStateAt Qhat d γ p q ρ 0; ⟨st.d, st.β, st.q⟩
theorem algRotBack_def : algRotBack Qhat d γ p q ρ =
    let st := rotBackStateAt Qhat d γ p q ρ 0; ⟨st.d, st.β, st.q⟩ := by rfl
end SweepDefs

section RotBackAhat
variable {n : ℕ} (p : Fin n → ℂ) (out : RotBackOutput n)
/-- Hermitian-structured matrix reconstructed from `p` and rotation-back output `out`. -/
def rotBackAhat : Matrix (Fin n) (Fin n) ℂ := hermitianFromGenerators out.d out.β p out.q
theorem rotBackAhat_def : rotBackAhat p out = hermitianFromGenerators out.d out.β p out.q := by rfl
theorem rotBackAhat_apply_of_gt_succ {i j : Fin n} (hij : (i : ℕ) + 1 < (j : ℕ)) :
    rotBackAhat p out i j = -p i * star (out.q j) :=
  hermitianFromGenerators_apply_of_gt_succ out.d out.β p out.q hij
theorem rotBackAhat_apply_of_eq_succ {i j : Fin n} (hij : (i : ℕ) + 1 = (j : ℕ)) :
    rotBackAhat p out i j = out.β ⟨i.1, by omega⟩ :=
  hermitianFromGenerators_apply_of_eq_succ out.d out.β p out.q hij
@[simp, grind =] theorem rotBackAhat_apply_diag (i : Fin n) : rotBackAhat p out i i = out.d i :=
  hermitianFromGenerators_apply_diag out.d out.β p out.q i
theorem rotBackAhat_apply_of_succ_eq {i j : Fin n} (hij : (j : ℕ) + 1 = (i : ℕ)) :
    rotBackAhat p out i j = star (out.β ⟨j.1, by omega⟩) :=
  hermitianFromGenerators_apply_of_succ_eq out.d out.β p out.q hij
theorem rotBackAhat_apply_of_succ_lt {i j : Fin n} (hij : (j : ℕ) + 1 < (i : ℕ)) :
    rotBackAhat p out i j = -out.q i * star (p j) :=
  hermitianFromGenerators_apply_of_succ_lt out.d out.β p out.q hij
@[simp] theorem diag_rotBackAhat : Matrix.diag (rotBackAhat p out) = out.d :=
  diag_hermitianFromGenerators out.d out.β p out.q
@[simp] theorem superdiag_rotBackAhat : superdiag (rotBackAhat p out) = out.β :=
  superdiag_hermitianFromGenerators out.d out.β p out.q
/-- Adding `rankOne p out.q` to `rotBackAhat p out` produces a lower-Hessenberg matrix. -/
theorem rotBackAhat_add_rankOne_isLowerHessenberg :
    (rotBackAhat p out + rankOne p out.q).IsLowerHessenberg :=
  hermitianFromGenerators_add_rankOne_isLowerHessenberg out.d out.β p out.q
end RotBackAhat

/-! ### 3. Intermediate sweep matrix `rotBackMatAt` and structural step identities -/
section StepAPI
variable {n : ℕ}
private abbrev idx0 (k : Fin (n - 1)) : Fin n := ⟨k.1, by omega⟩
private abbrev idx1 (k : Fin (n - 1)) : Fin n := ⟨k.1 + 1, by omega⟩
private lemma idx1_ne_idx0 (k : Fin (n - 1)) : idx1 k ≠ idx0 k :=
  Fin.ne_of_val_ne (by dsimp [idx0, idx1]; omega)
private def qStepDiff (Qh Q : Matrix (Fin 2) (Fin 2) ℂ) (ρk : RotBackStepRound)
    (k : Fin (n - 1)) (st : RotBackState n) : Fin 2 → ℂ :=
  flMatVec2 Qh ![st.q (idx0 k), st.q (idx1 k)] ρk.mvQ - Q *ᵥ ![st.q (idx0 k), st.q (idx1 k)]
private def dsStepDiff (Qh Q : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin n → ℂ)
    (ρk : RotBackStepRound) (k : Fin (n - 1)) (st : RotBackState n) : Fin 2 → ℂ :=
  flMatVec2 (Qh.map star)
    ![st.d (idx0 k), -flCMul (p (idx0 k)) (star (st.q (idx1 k))) ρk.mulPQ] ρk.mvDiagSup -
    Q.map star *ᵥ ![st.d (idx0 k), -p (idx0 k) * star (st.q (idx1 k))]
@[simp] private lemma qStepDiff_zero (Q : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin (n - 1))
    (st : RotBackState n) : qStepDiff Q Q RotBackStepRound.zero k st = 0 := by
  simp [qStepDiff, RotBackStepRound.zero]
@[simp] private lemma dsStepDiff_zero (Q : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin n → ℂ)
    (k : Fin (n - 1)) (st : RotBackState n) : dsStepDiff Q Q p RotBackStepRound.zero k st = 0 := by
  simp [dsStepDiff, RotBackStepRound.zero]
private lemma rotBackStep_q_idx0 (Qh : Matrix (Fin 2) (Fin 2) ℂ) (γk : ℂ) (p : Fin n → ℂ)
    (ρk : RotBackStepRound) (k : Fin (n - 1)) (st : RotBackState n) :
    (rotBackStep Qh γk p ρk k st).q (idx0 k) =
      flMatVec2 Qh ![st.q (idx0 k), st.q (idx1 k)] ρk.mvQ 0 := by simp [rotBackStep, idx0]
private lemma rotBackStep_q_idx1 (Qh : Matrix (Fin 2) (Fin 2) ℂ) (γk : ℂ) (p : Fin n → ℂ)
    (ρk : RotBackStepRound) (k : Fin (n - 1)) (st : RotBackState n) :
    (rotBackStep Qh γk p ρk k st).q (idx1 k) =
      flMatVec2 Qh ![st.q (idx0 k), st.q (idx1 k)] ρk.mvQ 1 := by
  simp [rotBackStep, idx1_ne_idx0 k]
private lemma rotBackStep_q_of_ne (Qh : Matrix (Fin 2) (Fin 2) ℂ) (γk : ℂ) (p : Fin n → ℂ)
    (ρk : RotBackStepRound) (k : Fin (n - 1)) (st : RotBackState n) {i : Fin n}
    (hi0 : i ≠ idx0 k) (hi1 : i ≠ idx1 k) : (rotBackStep Qh γk p ρk k st).q i = st.q i := by
  simp [rotBackStep, hi0, hi1]

section MatAt
variable (B : Matrix (Fin n) (Fin n) ℂ) (Q Qhat : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
  (p : Fin n → ℂ) (ρk : RotBackStepRound) (k : Fin (n - 1)) (st : RotBackState n)
private noncomputable def rotBackMatAt (s : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) < (j : ℕ) then
      if h : (i : ℕ) + 1 = (j : ℕ) ∧ s ≤ (i : ℕ) then st.β ⟨i.1, by omega⟩
      else -p i * star (st.q j)
    else if (i : ℕ) = (j : ℕ) then st.d i else (B * (planeSweepSuffix Q s)ᴴ) i j
private lemma rotBackMatAt_apply_sup_ge (s : ℕ) {i j : Fin n} (hsup : (i : ℕ) + 1 = (j : ℕ))
    (hge : s ≤ (i : ℕ)) : rotBackMatAt B Q p st s i j = st.β ⟨i.1, by omega⟩ := by
  rw [rotBackMatAt, of_apply, ite_eq_left (by omega), dite_eq_left ⟨hsup, hge⟩]
private lemma rotBackMatAt_apply_lt_not_sup (s : ℕ) {i j : Fin n} (hlt : (i : ℕ) < (j : ℕ))
    (hnot : ¬((i : ℕ) + 1 = (j : ℕ) ∧ s ≤ (i : ℕ))) :
    rotBackMatAt B Q p st s i j = -p i * star (st.q j) := by
  rw [rotBackMatAt, of_apply, ite_eq_left hlt, dite_eq_right hnot]
private lemma rotBackMatAt_apply_diag (s : ℕ) (i : Fin n) :
    rotBackMatAt B Q p st s i i = st.d i := by
  rw [rotBackMatAt, of_apply, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
private lemma rotBackMatAt_apply_gt (s : ℕ) {i j : Fin n} (hgt : (j : ℕ) < (i : ℕ)) :
    rotBackMatAt B Q p st s i j = (B * (planeSweepSuffix Q s)ᴴ) i j := by
  rw [rotBackMatAt, of_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
private lemma mul_planeSweepSuffix_conjTranspose_apply_of_lt (s : ℕ) (i : Fin n) {j : Fin n}
    (hj : (j : ℕ) < s) : (B * (planeSweepSuffix Q s)ᴴ) i j = B i j := by
  generalize ht : (n - 1) - s = t; induction t generalizing s with
  | zero => rw [planeSweepSuffix_of_ge Q (by omega), conjTranspose_one, Matrix.mul_one]
  | succ m ih =>
    let r : Fin (n - 1) := ⟨s, by omega⟩
    rw [show B * (planeSweepSuffix Q s)ᴴ = (B * (planeSweepSuffix Q (s + 1))ᴴ) *
      (planeEmbed r (Q r))ᴴ by change B * (planeSweepSuffix Q r.1)ᴴ = _
                               rw [planeSweepSuffix_step Q r, conjTranspose_mul, Matrix.mul_assoc],
      mul_planeEmbed_conjTranspose_apply_of_ne r (Q r) _ i
        (Fin.ne_of_val_ne (by dsimp [r]; omega)) (Fin.ne_of_val_ne (by dsimp [r]; omega))]
    exact ih (s + 1) (by omega) (by omega)
private lemma rotBackAhat_eq_rotBackMatAt_zero {i j : Fin n} (hij : (i : ℕ) ≤ (j : ℕ)) :
    rotBackAhat p ⟨st.d, st.β, st.q⟩ i j = rotBackMatAt B Q p st 0 i j := by
  by_cases hgt : (i : ℕ) + 1 < (j : ℕ)
  · rw [rotBackAhat_apply_of_gt_succ _ _ hgt,
      rotBackMatAt_apply_lt_not_sup B Q p st 0 (by omega) (by omega)]
  · by_cases heq1 : (i : ℕ) + 1 = (j : ℕ)
    · rw [rotBackAhat_apply_of_eq_succ _ _ heq1,
        rotBackMatAt_apply_sup_ge B Q p st 0 heq1 (Nat.zero_le _)]
    · obtain rfl : i = j := Fin.ext (by omega)
      rw [rotBackAhat_apply_diag, rotBackMatAt_apply_diag]
private lemma rotBackMatAt_sub_strictLower (s : ℕ) {i j : Fin n} (hij : (j : ℕ) < (i : ℕ)) :
    (rotBackMatAt B Q p st s - B * (planeSweepSuffix Q s)ᴴ) i j = 0 := by
  rw [Matrix.sub_apply, rotBackMatAt_apply_gt B Q p st s hij, sub_self]
private noncomputable def rotBackStepDiff : Matrix (Fin n) (Fin n) ℂ :=
  rotBackMatAt B Q p (rotBackStep (Qhat k) (subdiag B k) p ρk k st) k.1 -
    rotBackMatAt B Q p st (k.1 + 1) * (planeEmbed k (Q k))ᴴ
private lemma rotBackStepDiff_of_ne {i j : Fin n} (hij : (i : ℕ) ≤ (j : ℕ)) (hj0 : j ≠ idx0 k)
    (hj1 : j ≠ idx1 k) : rotBackStepDiff B Q Qhat p ρk k st i j = 0 := by
  have hj0v : (j : ℕ) ≠ k.1 := Fin.val_ne_of_ne hj0
  have hj1v : (j : ℕ) ≠ k.1 + 1 := Fin.val_ne_of_ne hj1
  rw [rotBackStepDiff, Matrix.sub_apply,
    mul_planeEmbed_conjTranspose_apply_of_ne k (Q k) _ i hj0 hj1]
  by_cases hlt : (i : ℕ) < (j : ℕ)
  · by_cases hge : (i : ℕ) + 1 = (j : ℕ) ∧ k.1 ≤ (i : ℕ)
    · have hik : (⟨i.1, by omega⟩ : Fin (n - 1)) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
      rw [rotBackMatAt_apply_sup_ge B Q p _ k.1 hge.1 hge.2,
        rotBackMatAt_apply_sup_ge B Q p st (k.1 + 1) hge.1 (by omega)]; simp [rotBackStep, hik]
    · rw [rotBackMatAt_apply_lt_not_sup B Q p _ k.1 hlt hge,
        rotBackMatAt_apply_lt_not_sup B Q p st (k.1 + 1) hlt (by omega),
        rotBackStep_q_of_ne _ _ _ _ k st hj0 hj1, sub_self]
  · obtain rfl : i = j := Fin.ext (by omega)
    rw [rotBackMatAt_apply_diag, rotBackMatAt_apply_diag]; simp [rotBackStep, hj0, hj1]
private lemma rotBackStepDiff_lt {i : Fin n} (hi : (i : ℕ) < k.1) :
    rotBackStepDiff B Q Qhat p ρk k st i (idx0 k) =
      -p i * star (qStepDiff (Qhat k) (Q k) ρk k st 0) ∧
    rotBackStepDiff B Q Qhat p ρk k st i (idx1 k) =
      -p i * star (qStepDiff (Qhat k) (Q k) ρk k st 1) ∧
    rotBackMatAt B Q p st (k.1 + 1) i (idx0 k) = -p i * star (st.q (idx0 k)) ∧
    rotBackMatAt B Q p st (k.1 + 1) i (idx1 k) = -p i * star (st.q (idx1 k)) := by
  have hiM0 := rotBackMatAt_apply_lt_not_sup B Q p st (k.1 + 1) (i := i) (j := idx0 k)
    (by dsimp [idx0]; omega) (by dsimp [idx0]; omega)
  have hiM1 := rotBackMatAt_apply_lt_not_sup B Q p st (k.1 + 1) (i := i) (j := idx1 k)
    (by dsimp [idx1]; omega) (by dsimp [idx1]; omega)
  refine ⟨?_, ?_, hiM0, hiM1⟩
  · rw [rotBackStepDiff, Matrix.sub_apply, rotBackMatAt_apply_lt_not_sup B Q p _ k.1 (i := i)
      (j := idx0 k) (by dsimp [idx0]; omega) (by dsimp [idx0]; omega), rotBackStep_q_idx0,
      mul_planeEmbed_conjTranspose_apply_k0, hiM0, hiM1]
    simp only [qStepDiff, Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_sub, star_add, star_mul]
    ring
  · rw [rotBackStepDiff, Matrix.sub_apply, rotBackMatAt_apply_lt_not_sup B Q p _ k.1 (i := i)
      (j := idx1 k) (by dsimp [idx1]; omega) (by dsimp [idx1]; omega), rotBackStep_q_idx1,
      mul_planeEmbed_conjTranspose_apply_k1, hiM0, hiM1]
    simp only [qStepDiff, Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_sub, star_add, star_mul]
    ring
private lemma rotBackStepDiff_idx0 :
    rotBackStepDiff B Q Qhat p ρk k st (idx0 k) (idx0 k) = dsStepDiff (Qhat k) (Q k) p ρk k st 0 ∧
    rotBackStepDiff B Q Qhat p ρk k st (idx0 k) (idx1 k) = dsStepDiff (Qhat k) (Q k) p ρk k st 1 ∧
    rotBackMatAt B Q p st (k.1 + 1) (idx0 k) (idx0 k) = st.d (idx0 k) ∧
    rotBackMatAt B Q p st (k.1 + 1) (idx0 k) (idx1 k) = -p (idx0 k) * star (st.q (idx1 k)) := by
  have hm00 := rotBackMatAt_apply_diag B Q p st (k.1 + 1) (idx0 k)
  have hm01 := rotBackMatAt_apply_lt_not_sup B Q p st (k.1 + 1) (i := idx0 k) (j := idx1 k)
    (by dsimp [idx0, idx1]; omega) (by dsimp [idx0, idx1]; omega)
  exact ⟨by rw [rotBackStepDiff, Matrix.sub_apply, rotBackMatAt_apply_diag,
      mul_planeEmbed_conjTranspose_apply_k0, hm00, hm01]
            dsimp only [rotBackStep, idx0, idx1, dsStepDiff]; rw [ite_eq_left rfl]; rfl,
    by rw [rotBackStepDiff, Matrix.sub_apply, rotBackMatAt_apply_sup_ge B Q p _ k.1 rfl le_rfl,
      mul_planeEmbed_conjTranspose_apply_k1, hm00, hm01]
       dsimp only [rotBackStep, idx0, idx1, dsStepDiff]; rw [ite_eq_left rfl]; rfl, hm00, hm01⟩
private lemma rotBackStepDiff_idx1 :
    rotBackStepDiff B Q Qhat p ρk k st (idx1 k) (idx1 k) =
      flMatVec2 ((Qhat k).map star) ![subdiag B k, st.d (idx1 k)] ρk.mvSubDiag 1 -
        ((Q k).map star *ᵥ ![subdiag B k, st.d (idx1 k)]) 1 ∧
    rotBackMatAt B Q p st (k.1 + 1) (idx1 k) (idx1 k) = st.d (idx1 k) := by
  have hm10 : rotBackMatAt B Q p st (k.1 + 1) (idx1 k) (idx0 k) = subdiag B k := by
    rw [rotBackMatAt_apply_gt B Q p st (k.1 + 1) (by dsimp [idx0, idx1]; omega),
      mul_planeSweepSuffix_conjTranspose_apply_of_lt B Q (k.1 + 1) (idx1 k)
        (by dsimp [idx0]; omega), ← subdiag_apply B k]
  have hm11 := rotBackMatAt_apply_diag B Q p st (k.1 + 1) (idx1 k)
  exact ⟨by rw [rotBackStepDiff, Matrix.sub_apply, rotBackMatAt_apply_diag,
      mul_planeEmbed_conjTranspose_apply_k1, hm10, hm11]
            dsimp only [rotBackStep, idx0, idx1]
            rw [ite_eq_right (idx1_ne_idx0 k), ite_eq_left rfl], hm11⟩
end MatAt

private lemma rotBackMatAt_of_ge {B : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hL : (B + rankOne p q).IsLowerTriangular) (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    {s : ℕ} (hs : n - 1 ≤ s) : rotBackMatAt B Q p ⟨Matrix.diag B, 0, q⟩ s = B := by
  ext i j; by_cases hlt : (i : ℕ) < (j : ℕ)
  · rw [rotBackMatAt_apply_lt_not_sup B Q p _ s hlt (by omega)]
    exact ((lem_tpr1 hL i j).1 hlt).symm
  · by_cases heq : (i : ℕ) = (j : ℕ)
    · obtain rfl : i = j := Fin.ext heq; exact rotBackMatAt_apply_diag B Q p _ s i
    · rw [rotBackMatAt_apply_gt B Q p _ s (by omega), planeSweepSuffix_of_ge Q hs,
        conjTranspose_one, Matrix.mul_one]
private lemma upperTriangularSeminorm_eq_frobenius_of_strictLower_zero
    {E : Matrix (Fin n) (Fin n) ℂ} (hE : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) → E i j = 0) :
    upperTriangularSeminorm E = ‖E‖ := by
  rw [← sq_eq_sq₀ (upperTriangularSeminorm_nonneg E) (norm_nonneg E), sq_upperTriangularSeminorm,
    frobenius_norm_sq_eq_sum_normSq, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq]; by_cases hij : (ij.1 : ℕ) ≤ (ij.2 : ℕ)
  · rw [ite_eq_left hij]
  · rw [ite_eq_right hij, hE ij.1 ij.2 (by omega), norm_zero, sq, mul_zero]
private lemma rotBackStep_q_sub_planeEmbed_apply (Q Qhat : Matrix (Fin 2) (Fin 2) ℂ)
    (γk : ℂ) (p : Fin n → ℂ) (ρk : RotBackStepRound) (k : Fin (n - 1)) (st : RotBackState n) :
    ((rotBackStep Qhat γk p ρk k st).q - planeEmbed k Q *ᵥ st.q) (idx0 k) =
      qStepDiff Qhat Q ρk k st 0 ∧
    ((rotBackStep Qhat γk p ρk k st).q - planeEmbed k Q *ᵥ st.q) (idx1 k) =
      qStepDiff Qhat Q ρk k st 1 ∧
    ∀ i : Fin n, i ≠ idx0 k → i ≠ idx1 k →
      ((rotBackStep Qhat γk p ρk k st).q - planeEmbed k Q *ᵥ st.q) i = 0 :=
  ⟨by rw [Pi.sub_apply, rotBackStep_q_idx0, planeEmbed_mulVec_k0]; rfl,
   by rw [Pi.sub_apply, rotBackStep_q_idx1, planeEmbed_mulVec_k1]; rfl,
   fun i hi0 hi1 ↦ by rw [Pi.sub_apply, rotBackStep_q_of_ne Qhat γk p ρk k st hi0 hi1,
     planeEmbed_mulVec_of_ne k Q st.q hi0 hi1, sub_self]⟩
end StepAPI

/-! ### 4. Exact-arithmetic correctness (`ρ = RotBackSweepRound.zero`, `Qhat = Q`) -/
private lemma rotBackStateAt_zero_q {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (d : Fin n → ℂ) (γ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) (s : ℕ) :
    (rotBackStateAt Q d γ p q RotBackSweepRound.zero s).q = planeSweepSuffix Q s *ᵥ q := by
  generalize ht : (n - 1) - s = t; induction t generalizing s with
  | zero => rw [rotBackStateAt_of_ge Q d γ p q _ (by omega), planeSweepSuffix_of_ge Q (by omega),
      one_mulVec]
  | succ m ih =>
    let k : Fin (n - 1) := ⟨s, by omega⟩
    have hstep := rotBackStep_q_sub_planeEmbed_apply (Q k) (Q k) (γ k) p
      RotBackStepRound.zero k (rotBackStateAt Q d γ p q RotBackSweepRound.zero (k.1 + 1))
    change (rotBackStateAt Q d γ p q RotBackSweepRound.zero k.1).q = planeSweepSuffix Q k.1 *ᵥ q
    rw [rotBackStateAt_step Q d γ p q _ k, planeSweepSuffix_step Q k, ← mulVec_mulVec,
      ← ih (s + 1) (by omega), show RotBackSweepRound.zero k = RotBackStepRound.zero from rfl]
    ext i; rw [← sub_eq_zero, ← Pi.sub_apply]
    by_cases hi0 : i = idx0 k; · rw [hi0, hstep.1]; simp
    by_cases hi1 : i = idx1 k; · rw [hi1, hstep.2.1]; simp
    exact hstep.2.2 i hi0 hi1

private lemma rotBackStepDiff_zero_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin n → ℂ) (k : Fin (n - 1))
    (st : RotBackState n) {i j : Fin n} (hij : (i : ℕ) ≤ (j : ℕ)) :
    rotBackStepDiff B Q Q p RotBackStepRound.zero k st i j = 0 := by
  by_cases hj0 : j = idx0 k
  · rw [hj0] at hij ⊢; rcases Nat.eq_or_lt_of_le hij with heq | hi_lt
    · obtain rfl : i = idx0 k := Fin.ext heq; simp [(rotBackStepDiff_idx0 B Q Q p _ k st).1]
    · simp [(rotBackStepDiff_lt B Q Q p _ k st hi_lt).1]
  · by_cases hj1 : j = idx1 k
    · rw [hj1] at hij ⊢; by_cases hi1 : i = idx1 k
      · rw [hi1, (rotBackStepDiff_idx1 B Q Q p _ k st).1]; simp [RotBackStepRound.zero]
      · by_cases hi0 : i = idx0 k; · rw [hi0]; simp [(rotBackStepDiff_idx0 B Q Q p _ k st).2.1]
        have hi_lt : (i : ℕ) < k.1 := by
          have := Fin.val_ne_of_ne hi0; have := Fin.val_ne_of_ne hi1; dsimp [idx0, idx1] at *; omega
        simp [(rotBackStepDiff_lt B Q Q p _ k st hi_lt).2.1]
    · exact rotBackStepDiff_of_ne B Q Q p _ k st hij hj0 hj1

private lemma rotBackMatAt_zero_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hL : (B + rankOne p q).IsLowerTriangular) (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (s : ℕ) : rotBackMatAt B Q p (rotBackStateAt Q (Matrix.diag B) (subdiag B) p q
      RotBackSweepRound.zero s) s = B * (planeSweepSuffix Q s)ᴴ := by
  generalize ht : (n - 1) - s = t; induction t generalizing s with
  | zero => rw [rotBackStateAt_of_ge _ _ _ _ _ _ (by omega), rotBackMatAt_of_ge hL Q (by omega),
      planeSweepSuffix_of_ge Q (by omega), conjTranspose_one, Matrix.mul_one]
  | succ m ih =>
    let k : Fin (n - 1) := ⟨s, by omega⟩
    have hmul : B * (planeSweepSuffix Q k.1)ᴴ = rotBackMatAt B Q p (rotBackStateAt Q (Matrix.diag B)
        (subdiag B) p q RotBackSweepRound.zero (k.1 + 1)) (k.1 + 1) * (planeEmbed k (Q k))ᴴ := by
      rw [ih (s + 1) (by omega), planeSweepSuffix_step Q k, conjTranspose_mul, Matrix.mul_assoc]
    change rotBackMatAt B Q p (rotBackStateAt Q (Matrix.diag B) (subdiag B) p q
      RotBackSweepRound.zero k.1) k.1 = B * (planeSweepSuffix Q k.1)ᴴ
    rw [rotBackStateAt_step Q _ _ _ _ _ k,
      show RotBackSweepRound.zero k = RotBackStepRound.zero from rfl]
    ext i j; rw [← sub_eq_zero, ← Matrix.sub_apply]
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · rw [hmul]; exact rotBackStepDiff_zero_apply B Q p k _ hij
    · exact rotBackMatAt_sub_strictLower B Q p _ k.1 (by omega)

/-- In exact arithmetic (`ρ = RotBackSweepRound.zero`), `algRotBack` computes
`planeSweepProd Q *ᵥ q`. -/
theorem algRotBack_zero_q {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (d : Fin n → ℂ) (γ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    (algRotBack Q d γ p q RotBackSweepRound.zero).q = planeSweepProd Q *ᵥ q := by
  simpa [algRotBack] using rotBackStateAt_zero_q Q d γ p q 0
/-- In exact arithmetic (`ρ = RotBackSweepRound.zero`), `rotBackAhat` agrees with
`B * (planeSweepProd Q)ᴴ` on `(i : ℕ) ≤ (j : ℕ)` when `B + rankOne p q` is lower triangular. -/
theorem rotBackAhat_algRotBack_zero_apply {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {p q : Fin n → ℂ} (hL : (B + rankOne p q).IsLowerTriangular)
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n} (hij : (i : ℕ) ≤ (j : ℕ)) :
    rotBackAhat p (algRotBack Q (Matrix.diag B) (subdiag B) p q RotBackSweepRound.zero) i j =
      (B * (planeSweepProd Q)ᴴ) i j := by
  rw [algRotBack_def, rotBackAhat_eq_rotBackMatAt_zero B Q p _ hij,
    rotBackMatAt_zero_eq hL Q 0, planeSweepSuffix_zero]
/-- In exact arithmetic, `algRotBack` recovers the exact diagonal of `B * (planeSweepProd Q)ᴴ`. -/
theorem algRotBack_zero_d {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hL : (B + rankOne p q).IsLowerTriangular) (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    (algRotBack Q (Matrix.diag B) (subdiag B) p q RotBackSweepRound.zero).d =
      Matrix.diag (B * (planeSweepProd Q)ᴴ) := by
  ext i; simpa using rotBackAhat_algRotBack_zero_apply hL Q (le_rfl : (i : ℕ) ≤ (i : ℕ))
/-- In exact arithmetic, `algRotBack` recovers `superdiag (B * (planeSweepProd Q)ᴴ)`. -/
theorem algRotBack_zero_β {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hL : (B + rankOne p q).IsLowerTriangular) (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    (algRotBack Q (Matrix.diag B) (subdiag B) p q RotBackSweepRound.zero).β =
      superdiag (B * (planeSweepProd Q)ᴴ) := by
  ext i
  have heq := rotBackAhat_algRotBack_zero_apply hL Q
    (i := ⟨i.1, by omega⟩) (j := ⟨i.1 + 1, by omega⟩) (by dsimp; omega)
  rw [rotBackAhat_apply_of_eq_succ _ _ rfl] at heq; simpa [superdiag_apply] using heq
/-- Combined exact-arithmetic specification of `algRotBack` and `rotBackAhat`. -/
theorem algRotBack_zero_correct {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hL : (B + rankOne p q).IsLowerTriangular) (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    let out := algRotBack Q (Matrix.diag B) (subdiag B) p q RotBackSweepRound.zero
    let U := planeSweepProd Q
    out.q = U *ᵥ q ∧
      (∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) → rotBackAhat p out i j = (B * Uᴴ) i j) ∧
      out.d = Matrix.diag (B * Uᴴ) ∧ out.β = superdiag (B * Uᴴ) :=
  ⟨algRotBack_zero_q Q _ _ p q, fun _ _ hij ↦ rotBackAhat_algRotBack_zero_apply hL Q hij,
    algRotBack_zero_d hL Q, algRotBack_zero_β hL Q⟩
/-- When `B + rankOne p q` is lower triangular and `B * (planeSweepProd Q)ᴴ` is Hermitian,
`rotBackAhat` in exact arithmetic equals `B * (planeSweepProd Q)ᴴ` on all entries. -/
theorem rotBackAhat_algRotBack_zero_eq_of_isHermitian {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {p q : Fin n → ℂ} (hL : (B + rankOne p q).IsLowerTriangular)
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (hHerm : (B * (planeSweepProd Q)ᴴ).IsHermitian) :
    rotBackAhat p (algRotBack Q (Matrix.diag B) (subdiag B) p q RotBackSweepRound.zero) =
      B * (planeSweepProd Q)ᴴ := by
  have hH : (B * (planeSweepProd Q)ᴴ + rankOne p (planeSweepProd Q *ᵥ q)).IsLowerHessenberg := by
    rw [← rankOne_mul_conjTranspose, ← add_mul]
    exact isLowerHessenberg_mul_planeSweepProd_conjTranspose hL Q
  rw [rotBackAhat_def, algRotBack_zero_d hL Q, algRotBack_zero_β hL Q,
    algRotBack_zero_q Q _ _ p q, ← eq_hermitianFromGenerators hHerm hH]

/-! ### 5. Floating-point forward error analysis (`lem_rotback_approx` and `lem_rotback`) -/
section ForwardError
variable {n : ℕ}
private lemma sum_eq_pair_of_eq_zero (k : Fin (n - 1)) (f : Fin n → ℝ)
    (hf : ∀ j : Fin n, j ≠ idx0 k → j ≠ idx1 k → f j = 0) :
    ∑ j : Fin n, f j = f (idx0 k) + f (idx1 k) := by
  rw [show ∑ j : Fin n, f j = ∑ j ∈ ({idx0 k, idx1 k} : Finset (Fin n)), f j from
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hf j hj.1 hj.2).symm, Finset.sum_pair (idx1_ne_idx0 k).symm]
private lemma add_pair_le_sum (k : Fin (n - 1)) (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) :
    f (idx0 k) + f (idx1 k) ≤ ∑ j : Fin n, f j := by
  rw [← Finset.sum_pair (idx1_ne_idx0 k).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hf j
private lemma norm_pair_le_toLp (k : Fin (n - 1)) (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 ![v (idx0 k), v (idx1 k)]‖ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simpa [Fin.sum_univ_two] using add_pair_le_sum k (fun j ↦ ‖v j‖ ^ 2) fun _ ↦ sq_nonneg _
private lemma pair_sq_le_of_toLp_le {v w : Fin 2 → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ‖WithLp.toLp 2 v‖ ≤ K * ‖WithLp.toLp 2 w‖) :
    ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ≤ K ^ 2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hsq
  simpa [Fin.sum_univ_two] using hsq
private lemma planeSweepSuffix_if_ge_eq (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (s m : ℕ) :
    planeSweepSuffix (fun k ↦ if s ≤ k.1 then Q k else 1) m = planeSweepSuffix Q (max s m) := by
  generalize ht : (n - 1) - m = t; induction t generalizing m with
  | zero => rw [planeSweepSuffix_of_ge _ (by omega), planeSweepSuffix_of_ge Q (by omega)]
  | succ r ih =>
    let k : Fin (n - 1) := ⟨m, by omega⟩
    change planeSweepSuffix (fun j ↦ if s ≤ j.1 then Q j else 1) k.1 = _
    rw [planeSweepSuffix_step _ k, show (planeEmbed k ((fun j : Fin (n - 1) ↦
      if s ≤ j.1 then Q j else 1) k) * _) = _ from congrArg _ (ih (m + 1) (by omega))]
    dsimp only [k]; by_cases hlt : m < s
    · rw [ite_eq_right (by omega), Nat.max_eq_left (by omega), Nat.max_eq_left (by omega),
        planeEmbed_one, Matrix.one_mul]
    · rw [ite_eq_left (by omega), Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
      exact (planeSweepSuffix_step Q k).symm
private lemma upperTriangularSeminorm_mul_planeSweepSuffix_le
    {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ k, Q k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (s : ℕ) :
    upperTriangularSeminorm (B * (planeSweepSuffix Q s)ᴴ) ≤ upperHessenbergSeminorm B := by
  rw [show planeSweepSuffix Q s = planeSweepProd (fun k ↦ if s ≤ k.1 then Q k else 1) by
    simpa [planeSweepSuffix_zero] using (planeSweepSuffix_if_ge_eq Q s 0).symm]
  refine lem_hesstri_norm_le (fun k ↦ ?_) B; split_ifs; · exact hQ k
  · exact OneMemClass.one_mem _

section StepBounds
variable {Q Qhat : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
  (hQ : ∀ k, Q k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) {cQ u : ℝ} (hcQ : 0 ≤ cQ)
  (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hQerr : ∀ k, ‖Qhat k - Q k‖ ≤ cQ * u)
include hQ hcQ hu0 hu1 hQerr
private lemma rotBackStep_q_err_le (γk : ℂ) (p : Fin n → ℂ) {ρk : RotBackStepRound}
    (hρk : ρk.BoundedBy u) (k : Fin (n - 1)) (st : RotBackState n) :
    ‖WithLp.toLp 2 ((rotBackStep (Qhat k) γk p ρk k st).q - planeEmbed k (Q k) *ᵥ st.q)‖ ≤
      21 * (1 + cQ) * ‖WithLp.toLp 2 st.q‖ * u := by
  obtain ⟨h0, h1, hoff⟩ := rotBackStep_q_sub_planeEmbed_apply (Q k) (Qhat k) γk p ρk k st
  have hnorm : ‖WithLp.toLp 2 ((rotBackStep (Qhat k) γk p ρk k st).q -
      planeEmbed k (Q k) *ᵥ st.q)‖ = ‖WithLp.toLp 2 (qStepDiff (Qhat k) (Q k) ρk k st)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, sum_eq_pair_of_eq_zero k _ fun j hj0 hj1 ↦ by
        rw [WithLp.ofLp_toLp, hoff j hj0 hj1, norm_zero, sq, mul_zero]]
    simp only [Fin.sum_univ_two, Fin.isValue, h0, h1]
  rw [hnorm]
  exact (lem_rot (hQ k) hcQ hu0 hu1 (hQerr k) _ hρk.2.2.2).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith) (norm_pair_le_toLp k st.q) (norm_nonneg _) (by positivity)) hu0)

private lemma rotBackStep_diagSup_err_sq_le (p : Fin n → ℂ) {ρk : RotBackStepRound}
    (hρk : ρk.BoundedBy u) (k : Fin (n - 1)) (st : RotBackState n) :
    ‖dsStepDiff (Qhat k) (Q k) p ρk k st 0‖ ^ 2 + ‖dsStepDiff (Qhat k) (Q k) p ρk k st 1‖ ^ 2 ≤
      (160 * (1 + cQ) * u) ^ 2 *
        (‖st.d (idx0 k)‖ ^ 2 + ‖-p (idx0 k) * star (st.q (idx1 k))‖ ^ 2) := by
  set vExact : Fin 2 → ℂ := ![st.d (idx0 k), -p (idx0 k) * star (st.q (idx1 k))]
  set vHat : Fin 2 → ℂ := ![st.d (idx0 k), -flCMul (p (idx0 k)) (star (st.q (idx1 k))) ρk.mulPQ]
  have hle : ‖p (idx0 k)‖ * ‖star (st.q (idx1 k))‖ ≤ ‖WithLp.toLp 2 vExact‖ := by
    have h1 : ‖-p (idx0 k) * star (st.q (idx1 k))‖ ≤ ‖WithLp.toLp 2 vExact‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [vExact, Fin.sum_univ_two]
    simpa using h1
  have hve : ‖vHat 1 - vExact 1‖ ≤ 6 * u * ‖WithLp.toLp 2 vExact‖ := by
    rw [show vHat 1 - vExact 1 = -(flCMul (p (idx0 k)) (star (st.q (idx1 k))) ρk.mulPQ -
      p (idx0 k) * star (st.q (idx1 k))) by simp [vHat, vExact]; ring, norm_neg]
    exact (norm_flCMul_sub_le hu0 hu1 hρk.1 _ _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (by positivity))
  have hvdiff : ‖WithLp.toLp 2 (vHat - vExact)‖ ≤ 6 * ‖WithLp.toLp 2 vExact‖ * u := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply]
    rw [show vHat 0 - vExact 0 = 0 by simp [vHat, vExact], norm_zero]
    nlinarith [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hve]
  have hvhat : ‖WithLp.toLp 2 vHat‖ ≤ 7 * ‖WithLp.toLp 2 vExact‖ := by
    have htri := norm_add_le (WithLp.toLp 2 vExact) (WithLp.toLp 2 (vHat - vExact))
    simp only [← WithLp.toLp_add, add_sub_cancel] at htri
    nlinarith [norm_nonneg (WithLp.toLp 2 vExact)]
  have hQunit := map_star_mem_unitaryGroup (specialUnitaryGroup_le_unitaryGroup (hQ k))
  have hsplit : WithLp.toLp 2 (dsStepDiff (Qhat k) (Q k) p ρk k st) =
      WithLp.toLp 2 (flMatVec2 ((Qhat k).map star) vHat ρk.mvDiagSup - (Q k).map star *ᵥ vHat) +
        WithLp.toLp 2 ((Q k).map star *ᵥ (vHat - vExact)) := by
    rw [mulVec_sub]; ext r; simp [dsStepDiff, vExact, vHat]
  have htot : ‖WithLp.toLp 2 (dsStepDiff (Qhat k) (Q k) p ρk k st)‖ ≤
      (160 * (1 + cQ) * u) * ‖WithLp.toLp 2 vExact‖ := by
    have htri := (le_of_eq (congrArg norm hsplit)).trans (norm_add_le _ _)
    rw [norm_toLp_unitary_mulVec hQunit] at htri
    have h21 : (cQ + 20 * (1 + cQ)) * ‖WithLp.toLp 2 vHat‖ ≤
        147 * (1 + cQ) * ‖WithLp.toLp 2 vExact‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 vHat), norm_nonneg (WithLp.toLp 2 vExact)]
    have hrot := (lem_rot_map_star (hQ k) hcQ hu0 hu1 (hQerr k) vHat hρk.2.1).trans
      (mul_le_mul_of_nonneg_right h21 hu0)
    nlinarith [mul_nonneg (norm_nonneg (WithLp.toLp 2 vExact)) hu0]
  simpa [vExact] using pair_sq_le_of_toLp_le (by positivity) htot

private lemma rotBackStepDiff_norm_le (B : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℂ)
    {ρk : RotBackStepRound} (hρk : ρk.BoundedBy u) (k : Fin (n - 1)) (st : RotBackState n) :
    upperTriangularSeminorm (rotBackStepDiff B Q Qhat p ρk k st) ≤
      160 * (1 + cQ) *
        (upperTriangularSeminorm (rotBackMatAt B Q p st (k.1 + 1)) +
          upperHessenbergSeminorm B) * u := by
  set M := rotBackMatAt B Q p st (k.1 + 1); set K : ℝ := 160 * (1 + cQ) * u
  have hK0 : 0 ≤ K := by positivity
  have h21K : (cQ + 20 * (1 + cQ)) * u ≤ K := by dsimp [K]; nlinarith
  have hrow (i : Fin n) :
      (∑ j : Fin n, if (i : ℕ) ≤ (j : ℕ) then
          ‖rotBackStepDiff B Q Qhat p ρk k st i j‖ ^ 2 else 0) ≤
        K ^ 2 * (∑ j : Fin n, if (i : ℕ) ≤ (j : ℕ) then ‖M i j‖ ^ 2 else 0) +
          if i = idx1 k then K ^ 2 * ‖subdiag B k‖ ^ 2 else 0 := by
    rw [sum_eq_pair_of_eq_zero k _ fun j hj0 hj1 ↦ by
      by_cases hij : (i : ℕ) ≤ (j : ℕ)
      · rw [ite_eq_left hij, rotBackStepDiff_of_ne B Q Qhat p ρk k st hij hj0 hj1,
          norm_zero, sq, mul_zero]
      · rw [ite_eq_right hij]]
    have hMpair : ‖(if (i : ℕ) ≤ (idx0 k : ℕ) then M i (idx0 k) else 0)‖ ^ 2 +
        ‖(if (i : ℕ) ≤ (idx1 k : ℕ) then M i (idx1 k) else 0)‖ ^ 2 ≤
        ∑ j : Fin n, if (i : ℕ) ≤ (j : ℕ) then ‖M i j‖ ^ 2 else 0 :=
      (le_of_eq (by congr 1 <;> split_ifs <;> simp)).trans
        (add_pair_le_sum k _ fun _ ↦ by split_ifs <;> positivity)
    by_cases hi_lt : (i : ℕ) < k.1
    · obtain ⟨hd0, hd1, hm0, hm1⟩ := rotBackStepDiff_lt B Q Qhat p ρk k st hi_lt
      rw [ite_eq_left (by dsimp [idx0]; omega), ite_eq_left (by dsimp [idx1]; omega),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp [idx1]; omega)), add_zero, hd0, hd1]
      have hqsq := pair_sq_le_of_toLp_le hK0 (((lem_rot (hQ k) hcQ hu0 hu1 (hQerr k)
        ![st.q (idx0 k), st.q (idx1 k)] hρk.2.2.2).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right h21K (norm_nonneg _)))
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hqsq
      rw [ite_eq_left (by dsimp [idx0]; omega), ite_eq_left (by dsimp [idx1]; omega)] at hMpair
      have hpi : ‖-p i * star (qStepDiff (Qhat k) (Q k) ρk k st 0)‖ ^ 2 +
          ‖-p i * star (qStepDiff (Qhat k) (Q k) ρk k st 1)‖ ^ 2 ≤
          K ^ 2 * (‖M i (idx0 k)‖ ^ 2 + ‖M i (idx1 k)‖ ^ 2) := by
        dsimp only [M, qStepDiff]; rw [hm0, hm1]
        simp only [norm_mul, norm_neg, norm_star, mul_pow, ← mul_add]
        exact (mul_le_mul_of_nonneg_left hqsq (sq_nonneg ‖p i‖)).trans_eq (by ring)
      exact hpi.trans (mul_le_mul_of_nonneg_left hMpair (sq_nonneg K))
    · by_cases hi0 : i = idx0 k
      · rw [hi0] at hMpair ⊢
        obtain ⟨hd00, hd01, hm00, hm01⟩ := rotBackStepDiff_idx0 B Q Qhat p ρk k st
        rw [ite_eq_left le_rfl, ite_eq_left (by dsimp [idx0, idx1]; omega),
          ite_eq_right (idx1_ne_idx0 k).symm, add_zero, hd00, hd01]
        rw [ite_eq_left le_rfl, ite_eq_left (by dsimp [idx0, idx1]; omega)] at hMpair
        dsimp only [M] at hMpair; rw [hm00, hm01] at hMpair
        exact (rotBackStep_diagSup_err_sq_le hQ hcQ hu0 hu1 hQerr p hρk k st).trans
          (mul_le_mul_of_nonneg_left hMpair (sq_nonneg K))
      · by_cases hi1 : i = idx1 k
        · rw [hi1] at hMpair ⊢
          obtain ⟨hd11, hm11⟩ := rotBackStepDiff_idx1 B Q Qhat p ρk k st
          rw [ite_eq_right (by dsimp [idx0, idx1]; omega), ite_eq_left le_rfl, ite_eq_left rfl,
            zero_add, hd11]
          have hsubK := ((lem_rot_map_star_apply (hQ k) hcQ hu0 hu1 (hQerr k)
            ![subdiag B k, st.d (idx1 k)] hρk.2.2.1 1).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right h21K (norm_nonneg _))
          have hsubsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsubK
          rw [mul_pow, EuclideanSpace.norm_sq_eq] at hsubsq
          simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one] at hsubsq
          rw [ite_eq_right (by dsimp [idx0, idx1]; omega), ite_eq_left le_rfl, norm_zero] at hMpair
          dsimp only [M] at hMpair; rw [hm11] at hMpair
          linarith [mul_le_mul_of_nonneg_left hMpair (sq_nonneg K)]
        · have hi_gt : k.1 + 1 < (i : ℕ) := by
            have := Fin.val_ne_of_ne hi0; have := Fin.val_ne_of_ne hi1
            dsimp [idx0, idx1] at *; omega
          rw [ite_eq_right (by dsimp [idx0]; omega), ite_eq_right (by dsimp [idx1]; omega),
            ite_eq_right hi1, add_zero, add_zero]
          exact mul_nonneg (sq_nonneg K) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (idx1 k)] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  set D := rotBackStepDiff B Q Qhat p ρk k st
  have hsqD : upperTriangularSeminorm D ^ 2 ≤
      K ^ 2 * (upperTriangularSeminorm M ^ 2 + ‖subdiag B k‖ ^ 2) := by
    rw [sq_upperTriangularSeminorm, sq_upperTriangularSeminorm, Fintype.sum_prod_type,
      Fintype.sum_prod_type]; linarith
  have hsubB_sq := (sq_le_sq₀ (norm_nonneg (subdiag B k)) (upperHessenbergSeminorm_nonneg B)).mpr
    (by rw [subdiag_apply]; exact norm_apply_le_upperHessenbergSeminorm B (by dsimp; omega))
  have hrhs : K ^ 2 * (upperTriangularSeminorm M ^ 2 + ‖subdiag B k‖ ^ 2) ≤
      (K * (upperTriangularSeminorm M + upperHessenbergSeminorm B)) ^ 2 := by
    have h2 : upperTriangularSeminorm M ^ 2 + ‖subdiag B k‖ ^ 2 ≤
        (upperTriangularSeminorm M + upperHessenbergSeminorm B) ^ 2 := by
      nlinarith [upperTriangularSeminorm_nonneg M, upperHessenbergSeminorm_nonneg B]
    linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg K),
      show K ^ 2 * (upperTriangularSeminorm M + upperHessenbergSeminorm B) ^ 2 =
        (K * (upperTriangularSeminorm M + upperHessenbergSeminorm B)) ^ 2 by ring]
  exact ((sq_le_sq₀ (upperTriangularSeminorm_nonneg D) (mul_nonneg hK0 (add_nonneg
    (upperTriangularSeminorm_nonneg M) (upperHessenbergSeminorm_nonneg B)))).mp
      (hsqD.trans hrhs)).trans_eq (by dsimp [K]; ring)
end StepBounds

private lemma rotBack_suffix_err_bounds {B : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hL : (B + rankOne p q).IsLowerTriangular) {Q Qhat : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ k, Q k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) {cQ u : ℝ} (hcQ : 0 ≤ cQ) (hu0 : 0 ≤ u)
    (hun : 480 * (1 + cQ) * ((n : ℝ) + 1) * u ≤ 1) (hQerr : ∀ k, ‖Qhat k - Q k‖ ≤ cQ * u)
    {ρ : RotBackSweepRound n} (hρ : RotBackSweepRound.BoundedBy ρ u) (s : ℕ) :
    ‖rotBackMatAt B Q p (rotBackStateAt Qhat (Matrix.diag B) (subdiag B) p q ρ s) s -
        B * (planeSweepSuffix Q s)ᴴ‖ ≤
      480 * (1 + cQ) * (((n - 1) - s : ℕ) : ℝ) * upperHessenbergSeminorm B * u ∧
    ‖WithLp.toLp 2 ((rotBackStateAt Qhat (Matrix.diag B) (subdiag B) p q ρ s).q -
        planeSweepSuffix Q s *ᵥ q)‖ ≤
      42 * (1 + cQ) * (((n - 1) - s : ℕ) : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  have hcu : 0 ≤ (1 + cQ) * u := by positivity
  have hu1 : u ≤ 1 := by
    have : (1 : ℝ) ≤ (1 + cQ) * ((n : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hQu := fun k ↦ specialUnitaryGroup_le_unitaryGroup (hQ k)
  generalize ht : (n - 1) - s = t; induction t generalizing s with
  | zero =>
    rw [rotBackStateAt_of_ge _ _ _ _ _ _ (by omega), rotBackMatAt_of_ge hL Q (by omega),
      planeSweepSuffix_of_ge Q (by omega)]; simp
  | succ m ih =>
    let k : Fin (n - 1) := ⟨s, by omega⟩
    obtain ⟨ihA, ihQ⟩ := ih (s + 1) (by omega)
    set st := rotBackStateAt Qhat (Matrix.diag B) (subdiag B) p q ρ (s + 1)
    set V1 := planeSweepSuffix Q (s + 1); set Uk := planeEmbed k (Q k)
    have hUk : Uk ∈ Matrix.unitaryGroup (Fin n) ℂ := planeEmbed_mem_unitaryGroup k (hQu k)
    have hUk_ct : Ukᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hUk
    have hm_u : 480 * (1 + cQ) * (m : ℝ) * u ≤ 1 := by
      have hmn : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ n + 1)
      nlinarith [mul_le_mul_of_nonneg_right hmn hcu]
    rw [rotBackStateAt_step Qhat _ _ _ _ _ k]
    set st' := rotBackStep (Qhat k) (subdiag B k) p (ρ k) k st
    have hstep_V : planeSweepSuffix Q s = Uk * V1 := planeSweepSuffix_step Q k
    refine ⟨?_, ?_⟩
    · set M := rotBackMatAt B Q p st (s + 1); set E1 := M - B * V1ᴴ
      have hE0_le : ‖rotBackMatAt B Q p st' s - B * (planeSweepSuffix Q s)ᴴ‖ ≤
          upperTriangularSeminorm (rotBackStepDiff B Q Qhat p (ρ k) k st) + ‖E1‖ := by
        rw [← upperTriangularSeminorm_eq_frobenius_of_strictLower_zero fun i j hij ↦
          rotBackMatAt_sub_strictLower B Q p st' s hij, show rotBackMatAt B Q p st' s -
            B * (planeSweepSuffix Q s)ᴴ = rotBackStepDiff B Q Qhat p (ρ k) k st + E1 * Ukᴴ by
              rw [hstep_V]; change rotBackMatAt B Q p st' s - B * (Uk * V1)ᴴ =
                (rotBackMatAt B Q p st' s - M * Ukᴴ) + (M - B * V1ᴴ) * Ukᴴ
              rw [conjTranspose_mul, ← Matrix.mul_assoc, sub_mul]; abel]
        exact (upperTriangularSeminorm_add_le _ _).trans (add_le_add le_rfl
          ((upperTriangularSeminorm_le_frobenius _).trans_eq
            (frobenius_norm_mul_unitary E1 hUk_ct)))
      have hMT : upperTriangularSeminorm M ≤ upperHessenbergSeminorm B + ‖E1‖ := by
        rw [show M = B * V1ᴴ + E1 by dsimp only [E1]; abel]
        exact (upperTriangularSeminorm_add_le _ _).trans (add_le_add
          (upperTriangularSeminorm_mul_planeSweepSuffix_le hQu B (s + 1))
          (upperTriangularSeminorm_le_frobenius E1))
      have hE1_le_B : ‖E1‖ ≤ upperHessenbergSeminorm B := by
        nlinarith [upperHessenbergSeminorm_nonneg B]
      have hD' : upperTriangularSeminorm (rotBackStepDiff B Q Qhat p (ρ k) k st) ≤
          480 * (1 + cQ) * upperHessenbergSeminorm B * u :=
        (rotBackStepDiff_norm_le hQ hcQ hu0 hu1 hQerr B p (hρ k) k st).trans (by nlinarith [hcu])
      exact (hE0_le.trans (add_le_add hD' ihA)).trans_eq (by push_cast; ring)
    · rw [hstep_V]
      have hq_tri : ‖WithLp.toLp 2 (st'.q - (Uk * V1) *ᵥ q)‖ ≤
          ‖WithLp.toLp 2 (st'.q - Uk *ᵥ st.q)‖ + ‖WithLp.toLp 2 (st.q - V1 *ᵥ q)‖ := by
        rw [show WithLp.toLp 2 (st'.q - (Uk * V1) *ᵥ q) =
          WithLp.toLp 2 (st'.q - Uk *ᵥ st.q) + WithLp.toLp 2 (Uk *ᵥ (st.q - V1 *ᵥ q)) by
          ext i; simp [mulVec_mulVec, mulVec_sub]]
        exact (norm_add_le _ _).trans_eq (by rw [norm_toLp_unitary_mulVec hUk])
      have h42 : 42 * (1 + cQ) * (m : ℝ) * u ≤ 1 := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hcu]
      have hq_err_le_q : ‖WithLp.toLp 2 (st.q - V1 *ᵥ q)‖ ≤ ‖WithLp.toLp 2 q‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 q)]
      have hst_q_norm : ‖WithLp.toLp 2 st.q‖ ≤ 2 * ‖WithLp.toLp 2 q‖ := by
        have htri := norm_add_le (WithLp.toLp 2 (V1 *ᵥ q)) (WithLp.toLp 2 (st.q - V1 *ᵥ q))
        simp only [← WithLp.toLp_add, add_sub_cancel] at htri
        rw [norm_toLp_unitary_mulVec (planeSweepSuffix_mem_unitaryGroup hQu _)] at htri; linarith
      have hstep_q' : ‖WithLp.toLp 2 (st'.q - Uk *ᵥ st.q)‖ ≤
          42 * (1 + cQ) * ‖WithLp.toLp 2 q‖ * u :=
        (rotBackStep_q_err_le hQ hcQ hu0 hu1 hQerr (subdiag B k) p (hρ k) k st).trans
          (by nlinarith [hcu])
      exact (hq_tri.trans (add_le_add hstep_q' ihQ)).trans_eq (by push_cast; ring)
end ForwardError

/-- Forward error bound for `algRotBack` with approximate $\mathrm{SU}(2)$ rotations `Qhat`
satisfying `‖Qhat k - Q k‖ ≤ cQ * u`: the upper-triangular seminorm error of `rotBackAhat` against
`B * (planeSweepProd Q)ᴴ` and the Euclidean error of `out.q` against `planeSweepProd Q *ᵥ q` grow
at most linearly in `n`. -/
theorem lem_rotback_approx {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hL : (B + rankOne p q).IsLowerTriangular) {Q Qhat : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ k, Q k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) {cQ u : ℝ} (hcQ : 0 ≤ cQ) (hu0 : 0 ≤ u)
    (hun : 480 * (1 + cQ) * ((n : ℝ) + 1) * u ≤ 1) (hQerr : ∀ k, ‖Qhat k - Q k‖ ≤ cQ * u)
    {ρ : RotBackSweepRound n} (hρ : RotBackSweepRound.BoundedBy ρ u) :
    let out := algRotBack Qhat (Matrix.diag B) (subdiag B) p q ρ; let U := planeSweepProd Q
    upperTriangularSeminorm (rotBackAhat p out - B * Uᴴ) ≤
      480 * (1 + cQ) * (n : ℝ) * upperHessenbergSeminorm B * u ∧
    ‖WithLp.toLp 2 (out.q - U *ᵥ q)‖ ≤ 42 * (1 + cQ) * (n : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  dsimp only; have hcu : 0 ≤ (1 + cQ) * u := by positivity
  obtain ⟨hA, hq⟩ := rotBack_suffix_err_bounds hL hQ hcQ hu0 hun hQerr hρ 0
  set st := rotBackStateAt Qhat (Matrix.diag B) (subdiag B) p q ρ 0
  have hn_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hcongr : upperTriangularSeminorm (rotBackAhat p ⟨st.d, st.β, st.q⟩ -
      B * (planeSweepProd Q)ᴴ) =
      upperTriangularSeminorm (rotBackMatAt B Q p st 0 - B * (planeSweepProd Q)ᴴ) :=
    upperTriangularSeminorm_congr fun i j hij ↦ by
      rw [Matrix.sub_apply, Matrix.sub_apply, rotBackAhat_eq_rotBackMatAt_zero B Q p st hij]
  rw [Nat.sub_zero, planeSweepSuffix_zero] at hA hq; rw [algRotBack_def]
  refine ⟨?_, ?_⟩
  · rw [hcongr]; have hle := upperTriangularSeminorm_le_frobenius
      (rotBackMatAt B Q p st 0 - B * (planeSweepProd Q)ᴴ)
    nlinarith [mul_le_mul_of_nonneg_right hn_le (mul_nonneg hcu (upperHessenbergSeminorm_nonneg B))]
  · dsimp only
    nlinarith [mul_le_mul_of_nonneg_right hn_le (mul_nonneg hcu (norm_nonneg (WithLp.toLp 2 q)))]

/-- Floating-point forward error bound for `algRotBack` when exact $\mathrm{SU}(2)$ plane rotations
`Q` are supplied directly. -/
theorem lem_rotback {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hL : (B + rankOne p q).IsLowerTriangular) {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ k, Q k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) {u : ℝ} (hu0 : 0 ≤ u)
    (hun : 480 * ((n : ℝ) + 1) * u ≤ 1) {ρ : RotBackSweepRound n}
    (hρ : RotBackSweepRound.BoundedBy ρ u) :
    let out := algRotBack Q (Matrix.diag B) (subdiag B) p q ρ; let U := planeSweepProd Q
    upperTriangularSeminorm (rotBackAhat p out - B * Uᴴ) ≤
      480 * (n : ℝ) * upperHessenbergSeminorm B * u ∧
    ‖WithLp.toLp 2 (out.q - U *ᵥ q)‖ ≤ 42 * (n : ℝ) * ‖WithLp.toLp 2 q‖ * u := by
  simpa using lem_rotback_approx hL hQ (cQ := 0) le_rfl hu0 (by simpa using hun)
    (fun k ↦ by simp) hρ

end Papers.arxiv_2102_12186
