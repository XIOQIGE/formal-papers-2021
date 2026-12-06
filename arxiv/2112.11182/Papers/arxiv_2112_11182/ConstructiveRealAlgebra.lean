module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Kellison, "A Machine-Checked Direct
   Proof of the Steiner-Lehmus Theorem", arXiv:2112.11182, https://arxiv.org/abs/2112.11182.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11182.ConstructiveReals

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Real Polynomial Reflection, Order, and Square-Root Algebra

This module provides multivariate polynomial reflection (`CRPoly`), congruence lemmas for
`crEquiv`, ordered-field laws, `crSqrt` properties, `crAbs` / `crMin` / `crMax` bounds, and
cancellation via `crInvAt` on `ConstructiveReal`, all proved constructively without classical
real numbers `ℝ`, `Real.sqrt`, or `Classical.byContradiction`.
-/

public section

namespace Papers.arxiv_2112_11182

theorem crEquiv.symm {x y : ConstructiveReal} (h : crEquiv x y) : crEquiv y x :=
  crEquiv_symm h

theorem crEquiv.trans {x y z : ConstructiveReal} (h1 : crEquiv x y) (h2 : crEquiv y z) :
    crEquiv x z :=
  crEquiv_trans h1 h2

/-! ### Polynomial Reflection (`CRPoly`) -/

/-- Multivariate polynomial AST over `ConstructiveReal` for automatic `crEquiv` identities. -/
inductive CRPoly (n : ℕ) where
  | var : Fin n → CRPoly n
  | const : ℚ → CRPoly n
  | neg : CRPoly n → CRPoly n
  | add : CRPoly n → CRPoly n → CRPoly n
  | sub : CRPoly n → CRPoly n → CRPoly n
  | mul : CRPoly n → CRPoly n → CRPoly n

/-- Evaluate a `CRPoly` on `ConstructiveReal` inputs. -/
@[expose] def CRPoly.eval {n : ℕ} (env : Fin n → ConstructiveReal) : CRPoly n → ConstructiveReal
  | .var i => env i
  | .const q => crOfRat q
  | .neg p => crNeg (p.eval env)
  | .add p q => crAdd (p.eval env) (q.eval env)
  | .sub p q => crSub (p.eval env) (q.eval env)
  | .mul p q => crMul (p.eval env) (q.eval env)

/-- Evaluate a `CRPoly` on `ℚ` inputs. -/
@[expose] def CRPoly.evalRat {n : ℕ} (env : Fin n → ℚ) : CRPoly n → ℚ
  | .var i => env i
  | .const q => q
  | .neg p => -(p.evalRat env)
  | .add p q => p.evalRat env + q.evalRat env
  | .sub p q => p.evalRat env - q.evalRat env
  | .mul p q => p.evalRat env * q.evalRat env

@[simp] theorem CRPoly.evalRat_var {n : ℕ} (v : Fin n → ℚ) (i : Fin n) :
    (CRPoly.var i).evalRat v = v i := rfl

@[simp] theorem CRPoly.evalRat_const {n : ℕ} (v : Fin n → ℚ) (q : ℚ) :
    (CRPoly.const q).evalRat v = q := rfl

@[simp] theorem CRPoly.evalRat_neg {n : ℕ} (v : Fin n → ℚ) (p : CRPoly n) :
    p.neg.evalRat v = -(p.evalRat v) := rfl

@[simp] theorem CRPoly.evalRat_add {n : ℕ} (v : Fin n → ℚ) (p q : CRPoly n) :
    (p.add q).evalRat v = p.evalRat v + q.evalRat v := rfl

@[simp] theorem CRPoly.evalRat_sub {n : ℕ} (v : Fin n → ℚ) (p q : CRPoly n) :
    (p.sub q).evalRat v = p.evalRat v - q.evalRat v := rfl

@[simp] theorem CRPoly.evalRat_mul {n : ℕ} (v : Fin n → ℚ) (p q : CRPoly n) :
    (p.mul q).evalRat v = p.evalRat v * q.evalRat v := rfl

private def CRPoly.bound {n : ℕ} (B : Fin n → ℚ) : CRPoly n → ℚ
  | .var i => B i
  | .const q => |q|
  | .neg p => p.bound B
  | .add p q => p.bound B + q.bound B
  | .sub p q => p.bound B + q.bound B
  | .mul p q => p.bound B * q.bound B

private theorem CRPoly.bound_nonneg {n : ℕ} {B : Fin n → ℚ} (hB : ∀ i, 0 ≤ B i)
    (p : CRPoly n) : 0 ≤ p.bound B := by
  induction p with
  | var i => exact hB i
  | const q => exact abs_nonneg q
  | neg p ih => exact ih
  | add p q ihp ihq => exact add_nonneg ihp ihq
  | sub p q ihp ihq => exact add_nonneg ihp ihq
  | mul p q ihp ihq => exact mul_nonneg ihp ihq

private theorem CRPoly.abs_evalRat_le {n : ℕ} {B v : Fin n → ℚ} (hv : ∀ i, |v i| ≤ B i)
    (p : CRPoly n) : |p.evalRat v| ≤ p.bound B := by
  induction p with
  | var i => exact hv i
  | const q => exact le_rfl
  | neg p ih => simpa [CRPoly.evalRat, CRPoly.bound] using ih
  | add p q ihp ihq => exact (abs_add_le _ _).trans (add_le_add ihp ihq)
  | sub p q ihp ihq => exact (abs_sub _ _).trans (add_le_add ihp ihq)
  | mul p q ihp ihq =>
    dsimp [CRPoly.evalRat, CRPoly.bound]
    rw [abs_mul]
    have hp0 : 0 ≤ p.bound B := p.bound_nonneg fun i ↦ (abs_nonneg (v i)).trans (hv i)
    exact mul_le_mul ihp ihq (abs_nonneg _) hp0

private theorem crApprox_add_close (x y : ConstructiveReal) (k : ℕ) :
    |crApprox (crAdd x y) k - (crApprox x k + crApprox y k)| ≤ 4 / (10 : ℚ) ^ k := by
  rw [crApprox_crAdd]
  have hid : crApprox x (k + 1) + crApprox y (k + 1) - (crApprox x k + crApprox y k) =
      (crApprox x (k + 1) - crApprox x k) + (crApprox y (k + 1) - crApprox y k) := by ring
  rw [hid]
  have h1 := crApprox_regular x (k + 1) k
  have h2 := crApprox_regular y (k + 1) k
  have hk1 : 1 / (10 : ℚ) ^ (k + 1) ≤ 1 / (10 : ℚ) ^ k := inv_ten_pow_anti (Nat.le_succ k)
  have hle : 1 / (10 : ℚ) ^ (k + 1) + 1 / (10 : ℚ) ^ k +
      (1 / (10 : ℚ) ^ (k + 1) + 1 / (10 : ℚ) ^ k) ≤ 4 / (10 : ℚ) ^ k := by
    have h4 : 1 / (10 : ℚ) ^ k + 1 / (10 : ℚ) ^ k +
        (1 / (10 : ℚ) ^ k + 1 / (10 : ℚ) ^ k) = 4 / (10 : ℚ) ^ k := by ring
    exact (add_le_add (add_le_add_left hk1 _) (add_le_add_left hk1 _)).trans_eq h4
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans hle)

theorem CRPoly.approx_close {n : ℕ} (p : CRPoly n) (env : Fin n → ConstructiveReal) :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      |crApprox (p.eval env) k - p.evalRat (fun i ↦ crApprox (env i) k)| ≤ ε := by
  induction p with
  | var i =>
    intro ε hε
    exact ⟨0, fun k _ ↦ by simp [CRPoly.eval, CRPoly.evalRat, hε.le]⟩
  | const q =>
    intro ε hε
    exact ⟨0, fun k _ ↦ by simp [CRPoly.eval, CRPoly.evalRat, hε.le]⟩
  | neg p ih =>
    intro ε hε
    obtain ⟨N, hN⟩ := ih ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    dsimp [CRPoly.eval, CRPoly.evalRat]
    rw [crApprox_crNeg, neg_sub_neg, abs_sub_comm]
    exact hN k hk
  | add p q ihp ihq =>
    intro ε hε
    have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
    obtain ⟨Np, hNp⟩ := ihp (ε / 3) hε3
    obtain ⟨Nq, hNq⟩ := ihq (ε / 3) hε3
    obtain ⟨N0, hN0⟩ := exists_inv_ten_pow_lt (div_pos hε (by norm_num : (0 : ℚ) < 12))
    refine ⟨max N0 (max Np Nq), fun k hk ↦ ?_⟩
    dsimp [CRPoly.eval, CRPoly.evalRat]
    have hadd := crApprox_add_close (p.eval env) (q.eval env) k
    have hp := hNp k (le_trans (le_max_left Np Nq) (le_trans (le_max_right _ _) hk))
    have hq := hNq k (le_trans (le_max_right Np Nq) (le_trans (le_max_right _ _) hk))
    have h4k : 4 / (10 : ℚ) ^ k ≤ ε / 3 := by
      have hle := inv_ten_pow_anti (le_trans (le_max_left _ _) hk)
      have hmul := mul_le_mul_of_nonneg_left (hle.trans hN0.le) (by norm_num : (0 : ℚ) ≤ 4)
      have hL : 4 * (1 / (10 : ℚ) ^ k) = 4 / (10 : ℚ) ^ k := by ring
      have hR : 4 * (ε / 12) = ε / 3 := by ring
      rw [hL, hR] at hmul
      exact hmul
    have hid : crApprox (crAdd (p.eval env) (q.eval env)) k -
        (p.evalRat (fun i ↦ crApprox (env i) k) + q.evalRat (fun i ↦ crApprox (env i) k)) =
        (crApprox (crAdd (p.eval env) (q.eval env)) k -
          (crApprox (p.eval env) k + crApprox (q.eval env) k)) +
        ((crApprox (p.eval env) k - p.evalRat (fun i ↦ crApprox (env i) k)) +
          (crApprox (q.eval env) k - q.evalRat (fun i ↦ crApprox (env i) k))) := by ring
    rw [hid]
    have htri := (abs_add_le _ _).trans
      (add_le_add hadd ((abs_add_le _ _).trans (add_le_add hp hq)))
    have hsum : ε / 3 + (ε / 3 + ε / 3) = ε := by ring
    exact htri.trans ((add_le_add h4k (add_le_add le_rfl le_rfl)).trans_eq hsum)
  | sub p q ihp ihq =>
    intro ε hε
    have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
    obtain ⟨Np, hNp⟩ := ihp (ε / 3) hε3
    obtain ⟨Nq, hNq⟩ := ihq (ε / 3) hε3
    obtain ⟨N0, hN0⟩ := exists_inv_ten_pow_lt (div_pos hε (by norm_num : (0 : ℚ) < 12))
    refine ⟨max N0 (max Np Nq), fun k hk ↦ ?_⟩
    dsimp [CRPoly.eval, CRPoly.evalRat]
    have hadd := crApprox_add_close (p.eval env) (crNeg (q.eval env)) k
    rw [crApprox_crNeg] at hadd
    have hp := hNp k (le_trans (le_max_left Np Nq) (le_trans (le_max_right _ _) hk))
    have hq := hNq k (le_trans (le_max_right Np Nq) (le_trans (le_max_right _ _) hk))
    have h4k : 4 / (10 : ℚ) ^ k ≤ ε / 3 := by
      have hle := inv_ten_pow_anti (le_trans (le_max_left _ _) hk)
      have hmul := mul_le_mul_of_nonneg_left (hle.trans hN0.le) (by norm_num : (0 : ℚ) ≤ 4)
      have hL : 4 * (1 / (10 : ℚ) ^ k) = 4 / (10 : ℚ) ^ k := by ring
      have hR : 4 * (ε / 12) = ε / 3 := by ring
      rw [hL, hR] at hmul
      exact hmul
    have hid : crApprox (crSub (p.eval env) (q.eval env)) k -
        (p.evalRat (fun i ↦ crApprox (env i) k) - q.evalRat (fun i ↦ crApprox (env i) k)) =
        (crApprox (crAdd (p.eval env) (crNeg (q.eval env))) k -
          (crApprox (p.eval env) k + -crApprox (q.eval env) k)) +
        ((crApprox (p.eval env) k - p.evalRat (fun i ↦ crApprox (env i) k)) -
          (crApprox (q.eval env) k - q.evalRat (fun i ↦ crApprox (env i) k))) := by
      dsimp [crSub]; ring
    rw [hid]
    have htri := (abs_add_le _ _).trans (add_le_add hadd ((abs_sub _ _).trans (add_le_add hp hq)))
    have hsum : ε / 3 + (ε / 3 + ε / 3) = ε := by ring
    exact htri.trans ((add_le_add h4k (add_le_add le_rfl le_rfl)).trans_eq hsum)
  | mul p q ihp ihq =>
    intro ε hε
    set B : Fin n → ℚ := fun i ↦ crBound (env i)
    set Mq : ℚ := q.bound B + 1
    set Bp : ℚ := crBound (p.eval env)
    set Bq : ℚ := crBound (q.eval env)
    have hBnn : ∀ i, 0 ≤ B i := fun i ↦ (crBound_pos (env i)).le
    have hMq : 0 < Mq := add_pos_of_nonneg_of_pos (q.bound_nonneg hBnn) (by norm_num)
    have hBp : 0 < Bp := crBound_pos (p.eval env)
    have hBq : 0 < Bq := crBound_pos (q.eval env)
    set s : ℕ := crMulShift (p.eval env) (q.eval env)
    obtain ⟨Np, hNp⟩ := ihp (ε / (4 * Mq)) (div_pos hε (mul_pos (by norm_num) hMq))
    obtain ⟨Nq, hNq⟩ := ihq (ε / (4 * Bp)) (div_pos hε (mul_pos (by norm_num) hBp))
    obtain ⟨N0, hN0⟩ :=
      exists_inv_ten_pow_lt (div_pos hε (mul_pos (by norm_num : (0 : ℚ) < 4) (add_pos hBp hBq)))
    refine ⟨max N0 (max Np Nq), fun k hk ↦ ?_⟩
    dsimp [CRPoly.eval, CRPoly.evalRat]
    rw [crApprox_crMul]
    set ks := k + s
    have hks_ge_k : k ≤ ks := Nat.le_add_right k s
    have hstep1 : |crApprox (p.eval env) ks * crApprox (q.eval env) ks -
        crApprox (p.eval env) k * crApprox (q.eval env) k| ≤ ε / 2 := by
      have hid : crApprox (p.eval env) ks * crApprox (q.eval env) ks -
          crApprox (p.eval env) k * crApprox (q.eval env) k =
          crApprox (p.eval env) ks *
            (crApprox (q.eval env) ks - crApprox (q.eval env) k) +
          (crApprox (p.eval env) ks - crApprox (p.eval env) k) *
            crApprox (q.eval env) k := by ring
      rw [hid]
      have htri := abs_add_le
        (crApprox (p.eval env) ks * (crApprox (q.eval env) ks - crApprox (q.eval env) k))
        ((crApprox (p.eval env) ks - crApprox (p.eval env) k) * crApprox (q.eval env) k)
      rw [abs_mul, abs_mul] at htri
      have hks_le : 1 / (10 : ℚ) ^ ks ≤ 1 / (10 : ℚ) ^ k := inv_ten_pow_anti hks_ge_k
      have hreg_p : |crApprox (p.eval env) ks - crApprox (p.eval env) k| ≤ 2 / (10 : ℚ) ^ k := by
        have h := crApprox_regular (p.eval env) ks k
        have hadd := add_le_add_left hks_le (1 / (10 : ℚ) ^ k)
        have h2 : 1 / (10 : ℚ) ^ k + 1 / (10 : ℚ) ^ k = 2 / (10 : ℚ) ^ k := by ring
        exact h.trans (hadd.trans_eq h2)
      have hreg_q : |crApprox (q.eval env) ks - crApprox (q.eval env) k| ≤ 2 / (10 : ℚ) ^ k := by
        have h := crApprox_regular (q.eval env) ks k
        have hadd := add_le_add_left hks_le (1 / (10 : ℚ) ^ k)
        have h2 : 1 / (10 : ℚ) ^ k + 1 / (10 : ℚ) ^ k = 2 / (10 : ℚ) ^ k := by ring
        exact h.trans (hadd.trans_eq h2)
      have ht1 := mul_le_mul (abs_crApprox_le_crBound (p.eval env) ks) hreg_q
        (abs_nonneg _) hBp.le
      have ht2 := mul_le_mul hreg_p (abs_crApprox_le_crBound (q.eval env) k)
        (abs_nonneg _) (by positivity)
      have hk_le : 1 / (10 : ℚ) ^ k ≤ 1 / (10 : ℚ) ^ N0 :=
        inv_ten_pow_anti (le_trans (le_max_left _ _) hk)
      have hbd : Bp * (2 / (10 : ℚ) ^ k) + (2 / (10 : ℚ) ^ k) * Bq ≤ ε / 2 := by
        have hsum : Bp * (2 / (10 : ℚ) ^ k) + (2 / (10 : ℚ) ^ k) * Bq =
            2 * (Bp + Bq) * (1 / (10 : ℚ) ^ k) := by ring
        rw [hsum]
        have hmul := mul_le_mul_of_nonneg_left (hk_le.trans hN0.le)
          (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) (add_pos hBp hBq).le)
        have hR : 2 * (Bp + Bq) * (ε / (4 * (Bp + Bq))) = ε / 2 := by
          have hpos : Bp + Bq ≠ 0 := (add_pos hBp hBq).ne'
          field_simp [hpos]
          ring
        exact hmul.trans_eq hR
      exact htri.trans ((add_le_add ht1 ht2).trans hbd)
    have hstep2 : |crApprox (p.eval env) k * crApprox (q.eval env) k -
        p.evalRat (fun i ↦ crApprox (env i) k) * q.evalRat (fun i ↦ crApprox (env i) k)| ≤
        ε / 2 := by
      have hp_k := hNp k (le_trans (le_max_left Np Nq) (le_trans (le_max_right _ _) hk))
      have hq_k := hNq k (le_trans (le_max_right Np Nq) (le_trans (le_max_right _ _) hk))
      have hq_rat_bd : |q.evalRat (fun i ↦ crApprox (env i) k)| ≤ Mq :=
        (q.abs_evalRat_le (fun i ↦ abs_crApprox_le_crBound (env i) k)).trans
          (le_add_of_nonneg_right (by norm_num))
      have hp_val_bd : |crApprox (p.eval env) k| ≤ Bp := abs_crApprox_le_crBound (p.eval env) k
      have hid : crApprox (p.eval env) k * crApprox (q.eval env) k -
          p.evalRat (fun i ↦ crApprox (env i) k) * q.evalRat (fun i ↦ crApprox (env i) k) =
          crApprox (p.eval env) k *
            (crApprox (q.eval env) k - q.evalRat (fun i ↦ crApprox (env i) k)) +
          (crApprox (p.eval env) k - p.evalRat (fun i ↦ crApprox (env i) k)) *
            q.evalRat (fun i ↦ crApprox (env i) k) := by ring
      rw [hid]
      have htri := abs_add_le
        (crApprox (p.eval env) k *
          (crApprox (q.eval env) k - q.evalRat (fun i ↦ crApprox (env i) k)))
        ((crApprox (p.eval env) k - p.evalRat (fun i ↦ crApprox (env i) k)) *
          q.evalRat (fun i ↦ crApprox (env i) k))
      rw [abs_mul, abs_mul] at htri
      have ht1 : |crApprox (p.eval env) k| *
          |crApprox (q.eval env) k - q.evalRat (fun i ↦ crApprox (env i) k)| ≤ ε / 4 := by
        have h := mul_le_mul hp_val_bd hq_k (abs_nonneg _) hBp.le
        have hR : Bp * (ε / (4 * Bp)) = ε / 4 := by field_simp [hBp.ne']
        exact h.trans_eq hR
      have ht2 : |crApprox (p.eval env) k - p.evalRat (fun i ↦ crApprox (env i) k)| *
          |q.evalRat (fun i ↦ crApprox (env i) k)| ≤ ε / 4 := by
        have h := mul_le_mul hp_k hq_rat_bd (abs_nonneg _) (by positivity)
        have hR : ε / (4 * Mq) * Mq = ε / 4 := by field_simp [hMq.ne']
        exact h.trans_eq hR
      have hsum : ε / 4 + ε / 4 = ε / 2 := by ring
      exact htri.trans ((add_le_add ht1 ht2).trans_eq hsum)
    have hcomb : crApprox (p.eval env) ks * crApprox (q.eval env) ks -
        p.evalRat (fun i ↦ crApprox (env i) k) * q.evalRat (fun i ↦ crApprox (env i) k) =
        (crApprox (p.eval env) ks * crApprox (q.eval env) ks -
          crApprox (p.eval env) k * crApprox (q.eval env) k) +
        (crApprox (p.eval env) k * crApprox (q.eval env) k -
          p.evalRat (fun i ↦ crApprox (env i) k) * q.evalRat (fun i ↦ crApprox (env i) k)) := by
      ring
    rw [hcomb]
    have hhalf : ε / 2 + ε / 2 = ε := by ring
    exact (abs_add_le _ _).trans ((add_le_add hstep1 hstep2).trans_eq hhalf)

/-- Any polynomial identity over `ℚ` yields `crEquiv` on `ConstructiveReal` evaluations. -/
theorem CRPoly.crEquiv_of_evalRat_eq {n : ℕ} (p₁ p₂ : CRPoly n)
    (env : Fin n → ConstructiveReal)
    (heq : ∀ v : Fin n → ℚ, p₁.evalRat v = p₂.evalRat v) :
    crEquiv (p₁.eval env) (p₂.eval env) := by
  refine crEquiv_of_approx_close fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := p₁.approx_close env (ε / 2) (div_pos hε (by norm_num))
  obtain ⟨N₂, hN₂⟩ := p₂.approx_close env (ε / 2) (div_pos hε (by norm_num))
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have h1 := hN₁ k (le_trans (le_max_left N₁ N₂) hk)
  have h2 := hN₂ k (le_trans (le_max_right N₁ N₂) hk)
  have hev := heq (fun i ↦ crApprox (env i) k)
  have hid : crApprox (p₁.eval env) k - crApprox (p₂.eval env) k =
      (crApprox (p₁.eval env) k - p₁.evalRat (fun i ↦ crApprox (env i) k)) -
      (crApprox (p₂.eval env) k - p₂.evalRat (fun i ↦ crApprox (env i) k)) := by
    rw [hev]; ring
  rw [hid]
  have hhalf : ε / 2 + ε / 2 = ε := by ring
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq hhalf)

/-! ### Congruences and Ordered-Field Laws Modulo `crEquiv` -/

theorem crEquiv.crNeg {x x' : ConstructiveReal} (hx : crEquiv x x') :
    crEquiv (crNeg x) (crNeg x') := by
  refine crEquiv_of_approx_close fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (crEquiv_iff_approx x x').1 hx ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [crApprox_crNeg, crApprox_crNeg, neg_sub_neg, abs_sub_comm]
  exact hN k hk

theorem crEquiv.crAdd {x x' y y' : ConstructiveReal}
    (hx : crEquiv x x') (hy : crEquiv y y') :
    crEquiv (crAdd x y) (crAdd x' y') := by
  refine crEquiv_of_approx_close fun ε hε ↦ ?_
  obtain ⟨Nx, hNx⟩ := (crEquiv_iff_approx x x').1 hx (ε / 2) (div_pos hε (by norm_num))
  obtain ⟨Ny, hNy⟩ := (crEquiv_iff_approx y y').1 hy (ε / 2) (div_pos hε (by norm_num))
  refine ⟨max Nx Ny, fun k hk ↦ ?_⟩
  rw [crApprox_crAdd, crApprox_crAdd]
  have h1 := hNx (k + 1) (le_trans (le_max_left Nx Ny) (hk.trans (Nat.le_succ k)))
  have h2 := hNy (k + 1) (le_trans (le_max_right Nx Ny) (hk.trans (Nat.le_succ k)))
  have hid : crApprox x (k + 1) + crApprox y (k + 1) -
      (crApprox x' (k + 1) + crApprox y' (k + 1)) =
      (crApprox x (k + 1) - crApprox x' (k + 1)) +
      (crApprox y (k + 1) - crApprox y' (k + 1)) := by ring
  rw [hid]
  have hhalf : ε / 2 + ε / 2 = ε := by ring
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq hhalf)

theorem crEquiv.crSub {x x' y y' : ConstructiveReal}
    (hx : crEquiv x x') (hy : crEquiv y y') :
    crEquiv (crSub x y) (crSub x' y') :=
  hx.crAdd hy.crNeg

theorem crEquiv.crMul {x x' y y' : ConstructiveReal}
    (hx : crEquiv x x') (hy : crEquiv y y') :
    crEquiv (crMul x y) (crMul x' y') := by
  refine crEquiv_of_approx_close fun ε hε ↦ ?_
  have hBx := crBound_pos x
  have hBy := crBound_pos y'
  obtain ⟨Nxy, hxy⟩ := (CRPoly.mul (.var 0) (.var 1)).approx_close
    ![x, y] (ε / 4) (div_pos hε (by norm_num))
  obtain ⟨Nxy', hxy'⟩ := (CRPoly.mul (.var 0) (.var 1)).approx_close
    ![x', y'] (ε / 4) (div_pos hε (by norm_num))
  obtain ⟨Nx, hNx⟩ := (crEquiv_iff_approx x x').1 hx (ε / (4 * crBound y'))
    (div_pos hε (mul_pos (by norm_num) hBy))
  obtain ⟨Ny, hNy⟩ := (crEquiv_iff_approx y y').1 hy (ε / (4 * crBound x))
    (div_pos hε (mul_pos (by norm_num) hBx))
  refine ⟨max (max Nxy Nxy') (max Nx Ny), fun k hk ↦ ?_⟩
  have h1 := hxy k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk))
  have h2 := hxy' k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have h3 := hNx k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
  have h4 := hNy k (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  dsimp [CRPoly.eval, CRPoly.evalRat] at h1 h2
  have hmid : |crApprox x k * crApprox y k - crApprox x' k * crApprox y' k| ≤ ε / 2 := by
    have hid : crApprox x k * crApprox y k - crApprox x' k * crApprox y' k =
        crApprox x k * (crApprox y k - crApprox y' k) +
        (crApprox x k - crApprox x' k) * crApprox y' k := by ring
    rw [hid]
    have htri := abs_add_le
      (crApprox x k * (crApprox y k - crApprox y' k))
      ((crApprox x k - crApprox x' k) * crApprox y' k)
    rw [abs_mul, abs_mul] at htri
    have ht1 : |crApprox x k| * |crApprox y k - crApprox y' k| ≤ ε / 4 := by
      have h := mul_le_mul (abs_crApprox_le_crBound x k) h4 (abs_nonneg _) hBx.le
      have hR : crBound x * (ε / (4 * crBound x)) = ε / 4 := by field_simp [hBx.ne']
      exact h.trans_eq hR
    have ht2 : |crApprox x k - crApprox x' k| * |crApprox y' k| ≤ ε / 4 := by
      have h := mul_le_mul h3 (abs_crApprox_le_crBound y' k) (abs_nonneg _) (by positivity)
      have hR : ε / (4 * crBound y') * crBound y' = ε / 4 := by field_simp [hBy.ne']
      exact h.trans_eq hR
    have hhalf : ε / 4 + ε / 4 = ε / 2 := by ring
    exact htri.trans ((add_le_add ht1 ht2).trans_eq hhalf)
  have hid : crApprox (Papers.arxiv_2112_11182.crMul x y) k -
      crApprox (Papers.arxiv_2112_11182.crMul x' y') k =
      (crApprox (Papers.arxiv_2112_11182.crMul x y) k - crApprox x k * crApprox y k) +
      (crApprox x k * crApprox y k - crApprox x' k * crApprox y' k) -
      (crApprox (Papers.arxiv_2112_11182.crMul x' y') k - crApprox x' k * crApprox y' k) := by ring
  rw [hid]
  have htri1 := abs_sub
    (crApprox (Papers.arxiv_2112_11182.crMul x y) k - crApprox x k * crApprox y k +
      (crApprox x k * crApprox y k - crApprox x' k * crApprox y' k))
    (crApprox (Papers.arxiv_2112_11182.crMul x' y') k - crApprox x' k * crApprox y' k)
  have htri2 := abs_add_le
    (crApprox (Papers.arxiv_2112_11182.crMul x y) k - crApprox x k * crApprox y k)
    (crApprox x k * crApprox y k - crApprox x' k * crApprox y' k)
  have hsum : ε / 4 + ε / 2 + ε / 4 = ε := by ring
  exact htri1.trans ((add_le_add (htri2.trans (add_le_add h1 hmid)) h2).trans_eq hsum)

theorem crEquiv.crSq {x x' : ConstructiveReal} (hx : crEquiv x x') :
    crEquiv (crSq x) (crSq x') :=
  hx.crMul hx

theorem crEquiv.crAbs {x x' : ConstructiveReal} (hx : crEquiv x x') :
    crEquiv (crAbs x) (crAbs x') := by
  refine crEquiv_of_approx_close fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (crEquiv_iff_approx x x').1 hx ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [crApprox_crAbs, crApprox_crAbs]
  exact (abs_abs_sub_abs_le _ _).trans (hN k hk)

theorem crEquiv.crMin {x x' y y' : ConstructiveReal}
    (hx : crEquiv x x') (hy : crEquiv y y') :
    crEquiv (crMin x y) (crMin x' y') := by
  refine crEquiv_of_approx_close fun ε hε ↦ ?_
  obtain ⟨Nx, hNx⟩ := (crEquiv_iff_approx x x').1 hx ε hε
  obtain ⟨Ny, hNy⟩ := (crEquiv_iff_approx y y').1 hy ε hε
  refine ⟨max Nx Ny, fun k hk ↦ ?_⟩
  rw [crApprox_crMin, crApprox_crMin]
  exact (abs_min_sub_min_le _ _ _ _).trans
    (max_le (hNx k (le_trans (le_max_left Nx Ny) hk))
      (hNy k (le_trans (le_max_right Nx Ny) hk)))

theorem crEquiv.crMax {x x' y y' : ConstructiveReal}
    (hx : crEquiv x x') (hy : crEquiv y y') :
    crEquiv (crMax x y) (crMax x' y') :=
  (hx.crNeg.crMin hy.crNeg).crNeg

theorem crZero_equiv_ofRat : crEquiv crZero (crOfRat 0) :=
  crEquiv_of_approx_close fun ε hε ↦ ⟨0, fun k _ ↦ by simp [hε.le]⟩

theorem crOfRat_add (p q : ℚ) : crEquiv (crAdd (crOfRat p) (crOfRat q)) (crOfRat (p + q)) :=
  CRPoly.crEquiv_of_evalRat_eq (.add (.const p) (.const q)) (.const (p + q)) Fin.elim0
    fun _ ↦ rfl

theorem crOfRat_mul (p q : ℚ) : crEquiv (crMul (crOfRat p) (crOfRat q)) (crOfRat (p * q)) :=
  CRPoly.crEquiv_of_evalRat_eq (.mul (.const p) (.const q)) (.const (p * q)) Fin.elim0
    fun _ ↦ rfl

theorem crGt_ofRat_pos {q : ℚ} (hq : 0 < q) : crGt (crOfRat q) crZero :=
  crGt_of_approx_sep hq (N := 0) fun k _ ↦ by simp

theorem crGe_ofRat_nonneg {q : ℚ} (hq : 0 ≤ q) : crGe (crOfRat q) crZero :=
  crGe_of_approx_le fun ε hε ↦ ⟨0, fun k _ ↦ by
    rw [crApprox_crZero, crApprox_crOfRat, zero_sub]
    exact (neg_nonpos.2 hq).trans hε.le⟩

theorem crAdd_comm (x y : ConstructiveReal) : crEquiv (crAdd x y) (crAdd y x) :=
  CRPoly.crEquiv_of_evalRat_eq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0)) ![x, y]
    fun v ↦ by simp [CRPoly.evalRat]; ring

theorem crAdd_assoc (x y z : ConstructiveReal) :
    crEquiv (crAdd (crAdd x y) z) (crAdd x (crAdd y z)) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2))) ![x, y, z]
    fun v ↦ by simp [CRPoly.evalRat]; ring

theorem crAdd_zero (x : ConstructiveReal) : crEquiv (crAdd x crZero) x :=
  (crEquiv_refl x).crAdd crZero_equiv_ofRat |>.trans
    (CRPoly.crEquiv_of_evalRat_eq (.add (.var 0) (.const 0)) (.var 0) ![x]
      fun v ↦ by simp [CRPoly.evalRat])

theorem crZero_add (x : ConstructiveReal) : crEquiv (crAdd crZero x) x :=
  (crAdd_comm crZero x).trans (crAdd_zero x)

theorem crAdd_neg (x : ConstructiveReal) : crEquiv (crAdd x (crNeg x)) crZero :=
  (CRPoly.crEquiv_of_evalRat_eq (.add (.var 0) (.neg (.var 0))) (.const 0) ![x]
    fun v ↦ by simp [CRPoly.evalRat]).trans crZero_equiv_ofRat.symm

theorem crSub_self (x : ConstructiveReal) : crEquiv (crSub x x) crZero :=
  crAdd_neg x

theorem crNeg_neg (x : ConstructiveReal) : crEquiv (crNeg (crNeg x)) x :=
  CRPoly.crEquiv_of_evalRat_eq (.neg (.neg (.var 0))) (.var 0) ![x]
    fun v ↦ by simp [CRPoly.evalRat]

theorem crMul_comm (x y : ConstructiveReal) : crEquiv (crMul x y) (crMul y x) :=
  CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)) ![x, y]
    fun v ↦ by simp [CRPoly.evalRat]; ring

theorem crMul_assoc (x y z : ConstructiveReal) :
    crEquiv (crMul (crMul x y) z) (crMul x (crMul y z)) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))) ![x, y, z]
    fun v ↦ by simp [CRPoly.evalRat]; ring

theorem crMul_one (x : ConstructiveReal) : crEquiv (crMul x crOne) x :=
  CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.const 1)) (.var 0) ![x]
    fun v ↦ by simp [CRPoly.evalRat]

theorem crOne_mul (x : ConstructiveReal) : crEquiv (crMul crOne x) x :=
  (crMul_comm crOne x).trans (crMul_one x)

theorem crMul_zero (x : ConstructiveReal) : crEquiv (crMul x crZero) crZero :=
  ((crEquiv_refl x).crMul crZero_equiv_ofRat).trans
    ((CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.const 0)) (.const 0) ![x]
      fun v ↦ by simp [CRPoly.evalRat]).trans crZero_equiv_ofRat.symm)

theorem crZero_mul (x : ConstructiveReal) : crEquiv (crMul crZero x) crZero :=
  (crMul_comm crZero x).trans (crMul_zero x)

theorem crLeft_distrib (x y z : ConstructiveReal) :
    crEquiv (crMul x (crAdd y z)) (crAdd (crMul x y) (crMul x z)) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.mul (.var 0) (.add (.var 1) (.var 2)))
    (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) ![x, y, z]
    fun v ↦ by simp [CRPoly.evalRat]; ring

theorem crRight_distrib (x y z : ConstructiveReal) :
    crEquiv (crMul (crAdd x y) z) (crAdd (crMul x z) (crMul y z)) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.mul (.add (.var 0) (.var 1)) (.var 2))
    (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) ![x, y, z]
    fun v ↦ by simp [CRPoly.evalRat]; ring

/-! ### Order & Addition / Negation / Multiplication Compatibility -/

theorem crGt_add_right {x y : ConstructiveReal} (h : crGt x y) (z : ConstructiveReal) :
    crGt (crAdd x z) (crAdd y z) := by
  obtain ⟨δ, hδ, N, hN⟩ := (crGt_iff_sep x y).1 h
  refine crGt_of_approx_sep hδ (N := N) fun n hn ↦ ?_
  rw [crApprox_crAdd, crApprox_crAdd]
  have heq : crApprox x (n + 1) + crApprox z (n + 1) - (crApprox y (n + 1) + crApprox z (n + 1)) =
      crApprox x (n + 1) - crApprox y (n + 1) := by ring
  rw [heq]
  exact hN (n + 1) (hn.trans (Nat.le_succ n))

theorem crGt_add_left (z : ConstructiveReal) {x y : ConstructiveReal} (h : crGt x y) :
    crGt (crAdd z x) (crAdd z y) :=
  (crAdd_comm x z).crGt_left ((crAdd_comm y z).crGt_right (crGt_add_right h z))

theorem crGt_add_iff_right {x y : ConstructiveReal} (z : ConstructiveReal) :
    crGt (crAdd x z) (crAdd y z) ↔ crGt x y := by
  constructor
  · intro h
    have h1 := crGt_add_right h (crNeg z)
    have hx : crEquiv (crAdd (crAdd x z) (crNeg z)) x :=
      ((crAdd_assoc x z (crNeg z)).trans ((crEquiv_refl x).crAdd (crAdd_neg z))).trans
        (crAdd_zero x)
    have hy : crEquiv (crAdd (crAdd y z) (crNeg z)) y :=
      ((crAdd_assoc y z (crNeg z)).trans ((crEquiv_refl y).crAdd (crAdd_neg z))).trans
        (crAdd_zero y)
    exact hy.crGt_right (hx.crGt_left h1)
  · intro h
    exact crGt_add_right h z

theorem crGe_add_right {x y : ConstructiveReal} (h : crGe x y) (z : ConstructiveReal) :
    crGe (crAdd x z) (crAdd y z) :=
  fun hbad ↦ h ((crGt_add_iff_right z).1 hbad)

theorem crGe_add_left (z : ConstructiveReal) {x y : ConstructiveReal} (h : crGe x y) :
    crGe (crAdd z x) (crAdd z y) :=
  (crAdd_comm x z).crGe_left ((crAdd_comm y z).crGe_right (crGe_add_right h z))

theorem crGt_neg_iff (x y : ConstructiveReal) : crGt (crNeg x) (crNeg y) ↔ crGt y x := by
  constructor
  · intro h
    obtain ⟨δ, hδ, N, hN⟩ := (crGt_iff_sep _ _).1 h
    refine crGt_of_approx_sep hδ (N := N) fun n hn ↦ ?_
    have := hN n hn
    rw [crApprox_crNeg, crApprox_crNeg] at this
    simpa [sub_eq_add_neg, add_comm] using this
  · intro h
    obtain ⟨δ, hδ, N, hN⟩ := (crGt_iff_sep _ _).1 h
    refine crGt_of_approx_sep hδ (N := N) fun n hn ↦ ?_
    rw [crApprox_crNeg, crApprox_crNeg]
    have := hN n hn
    have heq : -crApprox x n - -crApprox y n = crApprox y n - crApprox x n := by ring
    rw [heq]
    exact this

theorem crGe_neg_iff (x y : ConstructiveReal) : crGe (crNeg x) (crNeg y) ↔ crGe y x :=
  not_congr (crGt_neg_iff y x)

theorem crGt_sub_iff (x y : ConstructiveReal) : crGt x y ↔ crGt (crSub x y) crZero := by
  constructor
  · intro h
    have h1 := crGt_add_right h (crNeg y)
    exact (crAdd_neg y).crGt_right h1
  · intro h
    have h1 := crGt_add_right h y
    have hL : crEquiv (crAdd (crSub x y) y) x :=
      (crAdd_assoc x (crNeg y) y).trans
        (((crEquiv_refl x).crAdd ((crAdd_comm (crNeg y) y).trans (crAdd_neg y))).trans
          (crAdd_zero x))
    have hR : crEquiv (crAdd crZero y) y := crZero_add y
    exact hR.crGt_right (hL.crGt_left h1)

theorem crGe_sub_iff (x y : ConstructiveReal) : crGe x y ↔ crGe (crSub x y) crZero := by
  have h1 : crGt y x ↔ crGt crZero (crSub x y) := by
    rw [crGt_sub_iff y x]
    have hneg : crEquiv (crSub y x) (crNeg (crSub x y)) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.sub (.var 1) (.var 0)) (.neg (.sub (.var 0) (.var 1))) ![x, y]
        fun v ↦ by simp [CRPoly.evalRat]
    have hz : crEquiv crZero (crNeg crZero) :=
      (crZero_equiv_ofRat.trans (CRPoly.crEquiv_of_evalRat_eq (.const 0) (.neg (.const 0)) Fin.elim0
        fun _ ↦ by simp [CRPoly.evalRat])).trans crZero_equiv_ofRat.symm.crNeg
    constructor
    · intro h
      have h2 := hz.crGt_right (hneg.crGt_left h)
      exact (crGt_neg_iff _ _).1 h2
    · intro h
      have h2 := (crGt_neg_iff _ _).2 h
      exact hneg.symm.crGt_left (hz.symm.crGt_right h2)
  exact not_congr h1

theorem crGt_add_nonneg {a b c d : ConstructiveReal} (ha : crGt a b) (hc : crGe c d) :
    crGt (crAdd a c) (crAdd b d) :=
  crGt_of_crGt_crGe (crGt_add_right ha c) (crGe_add_left b hc)

theorem crGe_add_ge {a b c d : ConstructiveReal} (ha : crGe a b) (hc : crGe c d) :
    crGe (crAdd a c) (crAdd b d) :=
  crGe_trans (crGe_add_right ha c) (crGe_add_left b hc)

theorem crGt_mul_pos {x y : ConstructiveReal} (hx : crGt x crZero) (hy : crGt y crZero) :
    crGt (crMul x y) crZero := by
  obtain ⟨δx, hδx, Nx, hNx⟩ := (crGt_iff_sep x crZero).1 hx
  obtain ⟨δy, hδy, Ny, hNy⟩ := (crGt_iff_sep y crZero).1 hy
  refine crGt_of_approx_sep (mul_pos hδx hδy) (N := max Nx Ny) fun n hn ↦ ?_
  rw [crApprox_crMul, crApprox_crZero, sub_zero]
  have h1 := hNx (n + crMulShift x y)
    (le_trans (le_max_left Nx Ny) (hn.trans (Nat.le_add_right _ _)))
  have h2 := hNy (n + crMulShift x y)
    (le_trans (le_max_right Nx Ny) (hn.trans (Nat.le_add_right _ _)))
  rw [crApprox_crZero, sub_zero] at h1 h2
  exact mul_le_mul h1 h2 hδy.le (hδx.le.trans h1)

theorem crGe_mul_nonneg {x y : ConstructiveReal} (hx : crGe x crZero) (hy : crGe y crZero) :
    crGe (crMul x y) crZero := by
  intro hneg
  obtain ⟨δ, hδ, N, hN⟩ := (crGt_iff_sep crZero (crMul x y)).1 hneg
  set Bx := crBound x
  set By := crBound y
  have hBx := crBound_pos x
  have hBy := crBound_pos y
  set ε : ℚ := min 1 (δ / (2 * (Bx + By + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
  obtain ⟨Nx, hNx⟩ := (crGe_iff_approx_le x crZero).1 hx ε hε
  obtain ⟨Ny, hNy⟩ := (crGe_iff_approx_le y crZero).1 hy ε hε
  set k : ℕ := max N (max Nx Ny) + crMulShift x y
  have hprod : crApprox x k * crApprox y k ≤ -δ := by
    have h := hN (max N (max Nx Ny)) (le_max_left _ _)
    rw [crApprox_crZero, zero_sub, crApprox_crMul] at h
    exact le_neg.1 h
  have hx_lb : -ε ≤ crApprox x k := by
    have h := hNx k
      (le_trans (le_max_left Nx Ny) (le_trans (le_max_right _ _) (Nat.le_add_right _ _)))
    rw [crApprox_crZero, zero_sub] at h
    exact neg_le.1 h
  have hy_lb : -ε ≤ crApprox y k := by
    have h := hNy k
      (le_trans (le_max_right Nx Ny) (le_trans (le_max_right _ _) (Nat.le_add_right _ _)))
    rw [crApprox_crZero, zero_sub] at h
    exact neg_le.1 h
  have hx_ub : crApprox x k ≤ Bx := (abs_le.1 (abs_crApprox_le_crBound x k)).2
  have hy_ub : crApprox y k ≤ By := (abs_le.1 (abs_crApprox_le_crBound y k)).2
  have hmul_nn : 0 ≤ (crApprox x k + ε) * (crApprox y k + ε) :=
    mul_nonneg (neg_le_iff_add_nonneg.1 hx_lb) (neg_le_iff_add_nonneg.1 hy_lb)
  have hsum_le : crApprox x k + crApprox y k + ε ≤ Bx + By + 1 :=
    add_le_add (add_le_add hx_ub hy_ub) (min_le_left _ _)
  have hε_bd : ε * (Bx + By + 1) ≤ δ / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (δ / (2 * (Bx + By + 1))))
      (show 0 ≤ Bx + By + 1 by positivity)
    have hR : δ / (2 * (Bx + By + 1)) * (Bx + By + 1) = δ / 2 := by
      have hne : Bx + By + 1 ≠ 0 := by positivity
      field_simp [hne]
    exact h.trans_eq hR
  have hlow : -(δ / 2) ≤ crApprox x k * crApprox y k := by
    have h1 : -(ε * (Bx + By + 1)) ≤ -(ε * (crApprox x k + crApprox y k + ε)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hsum_le hε.le)
    have h2 : -(ε * (crApprox x k + crApprox y k + ε)) ≤ crApprox x k * crApprox y k := by
      have hid : crApprox x k * crApprox y k - -(ε * (crApprox x k + crApprox y k + ε)) =
          (crApprox x k + ε) * (crApprox y k + ε) := by ring
      exact sub_nonneg.1 (hid ▸ hmul_nn)
    exact (neg_le_neg hε_bd).trans (h1.trans h2)
  have hbad : -(δ / 2) ≤ -δ := hlow.trans hprod
  have hbad2 : δ ≤ δ / 2 := neg_le_neg_iff.1 hbad
  exact not_lt_of_ge hbad2 (div_lt_self hδ (by norm_num))

theorem crGt_of_mul_gt_zero {x y : ConstructiveReal}
    (hx : crGe x crZero) (hy : crGe y crZero) (hxy : crGt (crMul x y) crZero) :
    crGt x crZero ∧ crGt y crZero := by
  obtain ⟨δ, hδ, N, hN⟩ := (crGt_iff_sep (crMul x y) crZero).1 hxy
  set Bx := crBound x
  set By := crBound y
  have hBx := crBound_pos x
  have hBy := crBound_pos y
  set ε : ℚ := min (1 / 2) (δ / 2)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ (by norm_num))
  have hε_sq : ε * ε < δ := by
    have h1 : ε ≤ 1 / 2 := min_le_left _ _
    have h2 : ε ≤ δ / 2 := min_le_right _ _
    have hmul : ε * ε ≤ (1 / 2) * (δ / 2) := mul_le_mul h1 h2 hε.le (by norm_num)
    have hlt : (1 / 2 : ℚ) * (δ / 2) < δ := by
      have : (1 / 2 : ℚ) * (δ / 2) = δ / 4 := by ring
      rw [this]
      exact div_lt_self hδ (by norm_num)
    exact hmul.trans_lt hlt
  obtain ⟨Nx, hNx⟩ := (crGe_iff_approx_le x crZero).1 hx ε hε
  obtain ⟨Ny, hNy⟩ := (crGe_iff_approx_le y crZero).1 hy ε hε
  set M : ℕ := max N (max Nx Ny)
  have hpos_both : ∀ n ≥ M, 0 < crApprox x (n + crMulShift x y) ∧
      0 < crApprox y (n + crMulShift x y) := by
    intro n hn
    set k := n + crMulShift x y
    have hk_ge_n : n ≤ k := Nat.le_add_right _ _
    have hprod : δ ≤ crApprox x k * crApprox y k := by
      have h := hN n (le_trans (le_max_left N _) hn)
      rw [crApprox_crZero, sub_zero, crApprox_crMul] at h
      exact h
    have hx_lb : -ε ≤ crApprox x k := by
      have h := hNx k
        (le_trans (le_max_left Nx Ny) (le_trans (le_max_right _ _) (hn.trans hk_ge_n)))
      rw [crApprox_crZero, zero_sub] at h
      exact neg_le.1 h
    have hy_lb : -ε ≤ crApprox y k := by
      have h := hNy k
        (le_trans (le_max_right Nx Ny) (le_trans (le_max_right _ _) (hn.trans hk_ge_n)))
      rw [crApprox_crZero, zero_sub] at h
      exact neg_le.1 h
    have hx_pos : 0 < crApprox x k := by
      if hx0 : crApprox x k ≤ 0 then
        exfalso
        if hy0 : crApprox y k ≤ 0 then
          have h1 : -crApprox x k ≤ ε := neg_le.2 hx_lb
          have h2 : -crApprox y k ≤ ε := neg_le.2 hy_lb
          have hmul : crApprox x k * crApprox y k ≤ ε * ε := by
            have := mul_le_mul h1 h2 (neg_nonneg.2 hy0) hε.le
            simpa [neg_mul_neg] using this
          exact not_lt_of_ge (hprod.trans hmul) hε_sq
        else
          have hy_pos : 0 < crApprox y k := lt_of_not_ge hy0
          have hmul : crApprox x k * crApprox y k ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hx0 hy_pos.le
          exact not_lt_of_ge (hprod.trans hmul) hδ
      else
        exact lt_of_not_ge hx0
    have hy_pos : 0 < crApprox y k := by
      if hy0 : crApprox y k ≤ 0 then
        exfalso
        have hmul : crApprox x k * crApprox y k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx_pos.le hy0
        exact not_lt_of_ge (hprod.trans hmul) hδ
      else
        exact lt_of_not_ge hy0
    exact ⟨hx_pos, hy_pos⟩
  constructor
  · refine crGt_of_approx_sep (div_pos hδ hBy) (N := M + crMulShift x y) fun k hk ↦ ?_
    set n := k - crMulShift x y
    have hn : k = n + crMulShift x y :=
      (Nat.sub_add_cancel (le_trans (Nat.le_add_left _ _) hk)).symm
    have hM_le_n : M ≤ n := by omega
    have hprod : δ ≤ crApprox x k * crApprox y k := by
      have h := hN n (le_trans (le_max_left N _) hM_le_n)
      rw [crApprox_crZero, sub_zero, crApprox_crMul, ← hn] at h
      exact h
    obtain ⟨hx_pos, hy_pos⟩ := hpos_both n hM_le_n
    rw [← hn] at hx_pos hy_pos
    have hy_ub : crApprox y k ≤ By := (abs_le.1 (abs_crApprox_le_crBound y k)).2
    have hdiv : δ / By ≤ crApprox x k := by
      rw [div_le_iff₀ hBy]
      exact hprod.trans (mul_le_mul_of_nonneg_left hy_ub hx_pos.le)
    rw [crApprox_crZero, sub_zero]
    exact hdiv
  · refine crGt_of_approx_sep (div_pos hδ hBx) (N := M + crMulShift x y) fun k hk ↦ ?_
    set n := k - crMulShift x y
    have hn : k = n + crMulShift x y :=
      (Nat.sub_add_cancel (le_trans (Nat.le_add_left _ _) hk)).symm
    have hM_le_n : M ≤ n := by omega
    have hprod : δ ≤ crApprox x k * crApprox y k := by
      have h := hN n (le_trans (le_max_left N _) hM_le_n)
      rw [crApprox_crZero, sub_zero, crApprox_crMul, ← hn] at h
      exact h
    obtain ⟨hx_pos, hy_pos⟩ := hpos_both n hM_le_n
    rw [← hn] at hx_pos hy_pos
    have hx_ub : crApprox x k ≤ Bx := (abs_le.1 (abs_crApprox_le_crBound x k)).2
    have hdiv : δ / Bx ≤ crApprox y k := by
      rw [div_le_iff₀ hBx]
      exact hprod.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hx_ub hy_pos.le))
    rw [crApprox_crZero, sub_zero]
    exact hdiv

theorem crGe_sq_nonneg (x : ConstructiveReal) : crGe (crSq x) crZero := by
  refine crGe_of_approx_le fun ε hε ↦ ⟨0, fun k _ ↦ ?_⟩
  rw [crApprox_crZero, zero_sub]
  dsimp [crSq]
  rw [crApprox_crMul, ← sq]
  exact (neg_nonpos.2 (sq_nonneg _)).trans hε.le

theorem crSq_gt_iff {x y : ConstructiveReal} (hx : crGe x crZero) (hy : crGe y crZero) :
    crGt x y ↔ crGt (crSq x) (crSq y) := by
  have hid : crEquiv (crSub (crSq x) (crSq y)) (crMul (crSub x y) (crAdd x y)) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.mul (.sub (.var 0) (.var 1)) (.add (.var 0) (.var 1))) ![x, y]
      fun v ↦ by simp [CRPoly.evalRat]; ring
  have hsum_nn : crGe (crAdd x y) crZero :=
    (crAdd_zero crZero).crGe_right (crGe_add_ge hx hy)
  constructor
  · intro hgt
    have hsub_pos : crGt (crSub x y) crZero := (crGt_sub_iff x y).1 hgt
    have hsum_pos : crGt (crAdd x y) crZero :=
      (crZero_add crZero).crGt_right (crGt_add_nonneg (crGt_of_crGt_crGe hgt hy) hy)
    exact (crGt_sub_iff (crSq x) (crSq y)).2 (hid.symm.crGt_left (crGt_mul_pos hsub_pos hsum_pos))
  · intro hgt
    have hdiff_pos : crGt (crMul (crSub x y) (crAdd x y)) crZero :=
      hid.crGt_left ((crGt_sub_iff (crSq x) (crSq y)).1 hgt)
    refine (crGt_sub_iff x y).2 ?_
    have hsub_nn : crGe (crSub x y) crZero := by
      intro hbad
      have hneg_pos : crGt (crSub y x) crZero := by
        have h1 : crEquiv (crNeg (crSub x y)) (crSub y x) :=
          CRPoly.crEquiv_of_evalRat_eq
            (.neg (.sub (.var 0) (.var 1))) (.sub (.var 1) (.var 0)) ![x, y]
            fun v ↦ by simp [CRPoly.evalRat]
        have hz : crEquiv (crNeg (crOfRat 0)) crZero :=
          (CRPoly.crEquiv_of_evalRat_eq (.neg (.const 0)) (.const 0) Fin.elim0
            fun _ ↦ by simp [CRPoly.evalRat]).trans crZero_equiv_ofRat.symm
        have hneg0 : crEquiv (crNeg crZero) crZero :=
          crZero_equiv_ofRat.crNeg.trans hz
        exact h1.crGt_left (hneg0.crGt_right ((crGt_neg_iff (crSub x y) crZero).2 hbad))
      have hprod_nn : crGe (crMul (crSub y x) (crAdd x y)) crZero :=
        crGe_mul_nonneg (crGe_of_crGt hneg_pos) hsum_nn
      have hneg_prod : crEquiv (crNeg (crMul (crSub x y) (crAdd x y)))
          (crMul (crSub y x) (crAdd x y)) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.neg (.mul (.sub (.var 0) (.var 1)) (.add (.var 0) (.var 1))))
          (.mul (.sub (.var 1) (.var 0)) (.add (.var 0) (.var 1))) ![x, y]
          fun v ↦ by simp [CRPoly.evalRat]; ring
      have hz0 : crEquiv crZero (crNeg crZero) :=
        (crZero_equiv_ofRat.trans
          (CRPoly.crEquiv_of_evalRat_eq (.const 0) (.neg (.const 0)) Fin.elim0
            fun _ ↦ by simp [CRPoly.evalRat])).trans crZero_equiv_ofRat.symm.crNeg
      have hneg_lt : crGt crZero (crMul (crSub y x) (crAdd x y)) :=
        hz0.crGt_left (hneg_prod.crGt_right ((crGt_neg_iff _ _).2 hdiff_pos))
      exact hprod_nn hneg_lt
    exact (crGt_of_mul_gt_zero hsub_nn hsum_nn hdiff_pos).1

theorem crSq_ge_iff {x y : ConstructiveReal} (hx : crGe x crZero) (hy : crGe y crZero) :
    crGe x y ↔ crGe (crSq x) (crSq y) :=
  not_congr (crSq_gt_iff hy hx)

theorem crSq_cong_iff {x y : ConstructiveReal} (hx : crGe x crZero) (hy : crGe y crZero) :
    crEquiv x y ↔ crEquiv (crSq x) (crSq y) :=
  and_congr (not_congr (crSq_gt_iff hx hy)) (not_congr (crSq_gt_iff hy hx))

/-! ### Square Root, Absolute Value, and Min/Max Laws -/

theorem crSqrt_sq_max (x : ConstructiveReal) :
    crEquiv (crSq (crSqrt x)) (crMax crZero x) := by
  refine crEquiv_of_approx_close fun ε hε ↦ ?_
  set Bx := crBound (crSqrt x)
  have hBx := crBound_pos (crSqrt x)
  obtain ⟨N0, hN0⟩ := (CRPoly.mul (.var 0) (.var 0)).approx_close
    ![crSqrt x] (ε / 3) (div_pos hε (by norm_num))
  obtain ⟨N1, hN1⟩ := exists_inv_ten_pow_lt (div_pos hε (mul_pos (by norm_num : (0 : ℚ) < 12) hBx))
  obtain ⟨N2, hN2⟩ := exists_inv_ten_pow_lt (div_pos hε (by norm_num : (0 : ℚ) < 12))
  refine ⟨max N0 (max N1 N2), fun k hk ↦ ?_⟩
  have h0 := hN0 k (le_trans (le_max_left _ _) hk)
  dsimp [CRPoly.eval, CRPoly.evalRat] at h0
  change |crApprox (crSq (crSqrt x)) k - crApprox (crSqrt x) k * crApprox (crSqrt x) k| ≤
    ε / 3 at h0
  rw [crApprox_crSqrt, ← sq] at h0
  have hrad_diff : |crApprox (crMax crZero x) k - crSqrtRad x k| ≤
      1 / (10 : ℚ) ^ k + 1 / (10 : ℚ) ^ (2 * k + 2) := by
    rw [crApprox_crMax, crApprox_crZero, crSqrtRad_eq]
    have hmax : |max (0 : ℚ) (crApprox x k) - max 0 (crApprox x (2 * k + 2))| ≤
        |crApprox x k - crApprox x (2 * k + 2)| := by
      have hL : max (0 : ℚ) (crApprox x k) = -min 0 (-crApprox x k) := by
        rw [← rat_neg_min_neg, neg_zero]
      have hR : max (0 : ℚ) (crApprox x (2 * k + 2)) = -min 0 (-crApprox x (2 * k + 2)) := by
        rw [← rat_neg_min_neg, neg_zero]
      rw [hL, hR, neg_sub_neg]
      have hmin := abs_min_sub_min_le (0 : ℚ) (-crApprox x (2 * k + 2)) 0 (-crApprox x k)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hmin
      exact hmin.trans_eq (by rw [neg_sub_neg, abs_sub_comm])
    exact hmax.trans (crApprox_regular x k (2 * k + 2))
  have hsqrt_gap : |crSqrtApprox x k ^ 2 - crSqrtRad x k| ≤
      2 * Bx / (10 : ℚ) ^ (k + 1) + 2 / (10 : ℚ) ^ (2 * k + 2) := by
    have hlow := crSqrtApprox_sq_le x k
    have hhigh := crSqrtRad_lt_succ_sq x k
    have hdiff_nn : 0 ≤ crSqrtRad x k - crSqrtApprox x k ^ 2 := sub_nonneg.2 hlow
    have hdiff_ub : crSqrtRad x k - crSqrtApprox x k ^ 2 ≤
        2 * crSqrtApprox x k / (10 : ℚ) ^ (k + 1) + 2 / (10 : ℚ) ^ (2 * k + 2) := by
      have hexp : (crSqrtApprox x k + 1 / (10 : ℚ) ^ (k + 1)) ^ 2 + 1 / (10 : ℚ) ^ (2 * k + 2) -
          crSqrtApprox x k ^ 2 =
          2 * crSqrtApprox x k / (10 : ℚ) ^ (k + 1) + 2 / (10 : ℚ) ^ (2 * k + 2) := by
        have hp : (1 / (10 : ℚ) ^ (k + 1)) ^ 2 = 1 / (10 : ℚ) ^ (2 * k + 2) := by
          rw [div_pow, one_pow, ← pow_mul, add_mul, one_mul, mul_comm k 2]
        have heq1 : (crSqrtApprox x k + 1 / (10 : ℚ) ^ (k + 1)) ^ 2 +
            1 / (10 : ℚ) ^ (2 * k + 2) - crSqrtApprox x k ^ 2 =
            2 * crSqrtApprox x k * (1 / (10 : ℚ) ^ (k + 1)) +
              ((1 / (10 : ℚ) ^ (k + 1)) ^ 2 + 1 / (10 : ℚ) ^ (2 * k + 2)) := by ring
        rw [heq1, hp]
        ring
      exact (sub_le_sub_right hhigh.le _).trans_eq hexp
    have hBx_k : crSqrtApprox x k ≤ Bx := by
      have := abs_crApprox_le_crBound (crSqrt x) k
      rw [crApprox_crSqrt] at this
      exact (abs_le.1 this).2
    have hterm1 : 2 * crSqrtApprox x k / (10 : ℚ) ^ (k + 1) ≤ 2 * Bx / (10 : ℚ) ^ (k + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBx_k (by norm_num)) (by positivity)
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_ub.trans (add_le_add_left hterm1 _)
  have hk1 : 1 / (10 : ℚ) ^ k ≤ 1 / (10 : ℚ) ^ N1 :=
    inv_ten_pow_anti (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
  have hk2 : 1 / (10 : ℚ) ^ k ≤ 1 / (10 : ℚ) ^ N2 :=
    inv_ten_pow_anti (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hk_succ : 1 / (10 : ℚ) ^ (k + 1) ≤ 1 / (10 : ℚ) ^ k := inv_ten_pow_anti (Nat.le_succ k)
  have hk2_le : 1 / (10 : ℚ) ^ (2 * k + 2) ≤ 1 / (10 : ℚ) ^ k := inv_ten_pow_anti (by omega)
  have hb1 : 2 * Bx / (10 : ℚ) ^ (k + 1) ≤ ε / 6 := by
    have hmul := mul_le_mul_of_nonneg_left (hk_succ.trans (hk1.trans hN1.le))
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) hBx.le)
    have hL : 2 * Bx * (1 / (10 : ℚ) ^ (k + 1)) = 2 * Bx / (10 : ℚ) ^ (k + 1) := by ring
    have hBx_ne : Bx ≠ 0 := hBx.ne'
    have hR : 2 * Bx * (ε / (12 * Bx)) = ε / 6 := by field_simp [hBx_ne]; ring
    exact hL ▸ hR ▸ hmul
  have hb2 : 2 / (10 : ℚ) ^ (2 * k + 2) ≤ ε / 6 := by
    have hmul := mul_le_mul_of_nonneg_left (hk2_le.trans (hk2.trans hN2.le))
      (by norm_num : (0 : ℚ) ≤ 2)
    have hL : 2 * (1 / (10 : ℚ) ^ (2 * k + 2)) = 2 / (10 : ℚ) ^ (2 * k + 2) := by ring
    have hR : 2 * (ε / 12) = ε / 6 := by ring
    exact hL ▸ hR ▸ hmul
  have hb3 : 1 / (10 : ℚ) ^ k + 1 / (10 : ℚ) ^ (2 * k + 2) ≤ ε / 3 := by
    have hsum : 1 / (10 : ℚ) ^ k + 1 / (10 : ℚ) ^ (2 * k + 2) ≤ 2 * (1 / (10 : ℚ) ^ k) := by
      have htwo : 1 / (10 : ℚ) ^ k + 1 / (10 : ℚ) ^ k = 2 * (1 / (10 : ℚ) ^ k) := by ring
      exact (add_le_add_right hk2_le (1 / (10 : ℚ) ^ k)).trans_eq htwo
    have hmul := mul_le_mul_of_nonneg_left (hk2.trans hN2.le) (by norm_num : (0 : ℚ) ≤ 2)
    have hR : 2 * (ε / 12) = ε / 6 := by ring
    have hdiv : ε / 6 ≤ ε / 3 :=
      div_le_div_of_nonneg_left hε.le (by norm_num : (0 : ℚ) < 3) (by norm_num : (3 : ℚ) ≤ 6)
    exact hsum.trans ((hmul.trans_eq hR).trans hdiv)
  have hid : crApprox (crSq (crSqrt x)) k - crApprox (crMax crZero x) k =
      (crApprox (crSq (crSqrt x)) k - crSqrtApprox x k ^ 2) +
      ((crSqrtApprox x k ^ 2 - crSqrtRad x k) -
        (crApprox (crMax crZero x) k - crSqrtRad x k)) := by ring
  rw [hid]
  have htri := (abs_add_le _ _).trans
    (add_le_add h0 ((abs_sub _ _).trans (add_le_add hsqrt_gap hrad_diff)))
  have hsum : ε / 3 + (ε / 6 + ε / 6 + ε / 3) = ε := by ring
  exact htri.trans ((add_le_add le_rfl (add_le_add (add_le_add hb1 hb2) hb3)).trans_eq hsum)

theorem crMax_eq_right {x : ConstructiveReal} (hx : crGe x crZero) :
    crEquiv (crMax crZero x) x := by
  refine crEquiv_of_approx_close fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (crGe_iff_approx_le x crZero).1 hx ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [crApprox_crMax, crApprox_crZero]
  have h := hN k hk
  rw [crApprox_crZero, zero_sub] at h
  have hk_lb : -ε ≤ crApprox x k := neg_le.1 h
  if hx0 : 0 ≤ crApprox x k then
    rw [max_eq_right hx0, sub_self, abs_zero]
    exact hε.le
  else
    have hx_neg : crApprox x k < 0 := lt_of_not_ge hx0
    rw [max_eq_left hx_neg.le, zero_sub, abs_neg, abs_of_neg hx_neg]
    exact neg_le.2 hk_lb

theorem crSqrt_sq {x : ConstructiveReal} (hx : crGe x crZero) :
    crEquiv (crSq (crSqrt x)) x :=
  (crSqrt_sq_max x).trans (crMax_eq_right hx)

theorem crEquiv.crSqrt {x y : ConstructiveReal} (h : crEquiv x y) :
    crEquiv (crSqrt x) (crSqrt y) :=
  (crSq_cong_iff (crSqrt_nonneg x) (crSqrt_nonneg y)).2
    ((crSqrt_sq_max x).trans (((crEquiv_refl crZero).crMax h).trans (crSqrt_sq_max y).symm))

theorem crSqrt_gt_zero_iff {x : ConstructiveReal} (hx : crGe x crZero) :
    crGt (crSqrt x) crZero ↔ crGt x crZero := by
  have hsq := crSq_gt_iff (crSqrt_nonneg x) (crGe_refl crZero)
  have h0 : crEquiv (crSq crZero) crZero := crMul_zero crZero
  rw [hsq]
  constructor
  · intro h
    exact (crSqrt_sq hx).crGt_left (h0.crGt_right h)
  · intro h
    exact (crSqrt_sq hx).symm.crGt_left (h0.symm.crGt_right h)

theorem crSqrt_gt_iff {x y : ConstructiveReal} (hx : crGe x crZero) (hy : crGe y crZero) :
    crGt (crSqrt x) (crSqrt y) ↔ crGt x y := by
  rw [crSq_gt_iff (crSqrt_nonneg x) (crSqrt_nonneg y)]
  constructor
  · intro h
    exact (crSqrt_sq hy).crGt_right ((crSqrt_sq hx).crGt_left h)
  · intro h
    exact (crSqrt_sq hy).symm.crGt_right ((crSqrt_sq hx).symm.crGt_left h)

theorem crSqrt_ge_iff {x y : ConstructiveReal} (hx : crGe x crZero) (hy : crGe y crZero) :
    crGe (crSqrt x) (crSqrt y) ↔ crGe x y :=
  not_congr (crSqrt_gt_iff hy hx)

/-! ### Absolute Value, Min/Max, and Inverse Cancellation -/

theorem crAbs_nonneg (x : ConstructiveReal) : crGe (crAbs x) crZero := by
  refine crGe_of_approx_le fun ε hε ↦ ⟨0, fun k _ ↦ ?_⟩
  rw [crApprox_crZero, zero_sub, crApprox_crAbs]
  exact (neg_nonpos.2 (abs_nonneg _)).trans hε.le

theorem crAbs_sq (x : ConstructiveReal) : crEquiv (crSq (crAbs x)) (crSq x) := by
  refine crEquiv_of_approx_close fun ε hε ↦ ?_
  obtain ⟨N1, hN1⟩ := (CRPoly.mul (.var 0) (.var 0)).approx_close
    ![crAbs x] (ε / 2) (div_pos hε (by norm_num))
  obtain ⟨N2, hN2⟩ := (CRPoly.mul (.var 0) (.var 0)).approx_close
    ![x] (ε / 2) (div_pos hε (by norm_num))
  refine ⟨max N1 N2, fun k hk ↦ ?_⟩
  have h1 := hN1 k (le_trans (le_max_left N1 N2) hk)
  have h2 := hN2 k (le_trans (le_max_right N1 N2) hk)
  dsimp [CRPoly.eval, CRPoly.evalRat] at h1 h2
  rw [crApprox_crAbs] at h1
  have hsq : |crApprox x k| * |crApprox x k| = crApprox x k * crApprox x k := by
    rw [← sq, ← sq, sq_abs]
  change |crApprox (crSq (crAbs x)) k - (|crApprox x k| * |crApprox x k|)| ≤ ε / 2 at h1
  change |crApprox (crSq x) k - crApprox x k * crApprox x k| ≤ ε / 2 at h2
  rw [hsq] at h1
  have hid : crApprox (crSq (crAbs x)) k - crApprox (crSq x) k =
      (crApprox (crSq (crAbs x)) k - crApprox x k * crApprox x k) -
      (crApprox (crSq x) k - crApprox x k * crApprox x k) := by ring
  rw [hid]
  have hhalf : ε / 2 + ε / 2 = ε := by ring
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq hhalf)

theorem crSqrt_sq_eq_abs (x : ConstructiveReal) :
    crEquiv (crSqrt (crSq x)) (crAbs x) :=
  (crSq_cong_iff (crSqrt_nonneg _) (crAbs_nonneg x)).2
    ((crSqrt_sq (crGe_sq_nonneg x)).trans (crAbs_sq x).symm)

theorem crAbs_gt_zero_iff (x : ConstructiveReal) :
    crGt (crAbs x) crZero ↔ crGt x crZero ∨ crGt (crNeg x) crZero := by
  constructor
  · rintro ⟨n, hn⟩
    dsimp [crAbs] at hn
    if hx : 0 ≤ x.seq n then
      left
      refine ⟨n, ?_⟩
      rw [abs_of_nonneg hx] at hn
      exact hn
    else
      right
      refine ⟨n, ?_⟩
      have hx_neg : x.seq n < 0 := lt_of_not_ge hx
      rw [abs_of_neg hx_neg] at hn
      exact hn
  · rintro (h | h)
    · obtain ⟨n, hn⟩ := h
      refine ⟨n, ?_⟩
      dsimp [crAbs] at hn ⊢
      exact hn.trans_le (le_abs_self (x.seq n))
    · obtain ⟨n, hn⟩ := h
      refine ⟨n, ?_⟩
      dsimp [crAbs, crNeg] at hn ⊢
      exact hn.trans_le (neg_le_abs (x.seq n))

theorem crAbs_ge_self (x : ConstructiveReal) : crGe (crAbs x) x := by
  refine crGe_of_approx_le fun ε hε ↦ ⟨0, fun k _ ↦ ?_⟩
  rw [crApprox_crAbs]
  exact (sub_nonpos.2 (le_abs_self _)).trans hε.le

theorem crAbs_ge_neg (x : ConstructiveReal) : crGe (crAbs x) (crNeg x) := by
  refine crGe_of_approx_le fun ε hε ↦ ⟨0, fun k _ ↦ ?_⟩
  rw [crApprox_crAbs, crApprox_crNeg]
  exact (sub_nonpos.2 (neg_le_abs _)).trans hε.le

theorem crAbs_add_le (x y : ConstructiveReal) :
    crGe (crAdd (crAbs x) (crAbs y)) (crAbs (crAdd x y)) := by
  refine crGe_of_approx_le fun ε hε ↦ ⟨0, fun k _ ↦ ?_⟩
  rw [crApprox_crAbs, crApprox_crAdd, crApprox_crAdd, crApprox_crAbs, crApprox_crAbs]
  exact (sub_nonpos.2 (abs_add_le _ _)).trans hε.le

theorem crAbs_mul (x y : ConstructiveReal) :
    crEquiv (crAbs (crMul x y)) (crMul (crAbs x) (crAbs y)) :=
  (crSq_cong_iff (crAbs_nonneg _) (crGe_mul_nonneg (crAbs_nonneg x) (crAbs_nonneg y))).2 <| by
    have h1 := crAbs_sq (crMul x y)
    have h2 : crEquiv (crSq (crMul (crAbs x) (crAbs y)))
        (crMul (crSq (crAbs x)) (crSq (crAbs y))) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) ![crAbs x, crAbs y]
        fun v ↦ by simp [CRPoly.evalRat]; ring
    have h3 : crEquiv (crMul (crSq (crAbs x)) (crSq (crAbs y))) (crMul (crSq x) (crSq y)) :=
      (crAbs_sq x).crMul (crAbs_sq y)
    have h4 : crEquiv (crMul (crSq x) (crSq y)) (crSq (crMul x y)) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) ![x, y]
        fun v ↦ by simp [CRPoly.evalRat]; ring
    exact h1.trans (h4.symm.trans (h3.symm.trans h2.symm))

theorem crMin_le_left (x y : ConstructiveReal) : crGe x (crMin x y) := by
  refine crGe_of_approx_le fun ε hε ↦ ⟨0, fun k _ ↦ ?_⟩
  rw [crApprox_crMin]
  exact (sub_nonpos.2 (min_le_left _ _)).trans hε.le

theorem crMin_le_right (x y : ConstructiveReal) : crGe y (crMin x y) := by
  refine crGe_of_approx_le fun ε hε ↦ ⟨0, fun k _ ↦ ?_⟩
  rw [crApprox_crMin]
  exact (sub_nonpos.2 (min_le_right _ _)).trans hε.le

theorem crGt_min {x y z : ConstructiveReal} (hx : crGt x z) (hy : crGt y z) :
    crGt (crMin x y) z := by
  obtain ⟨δx, hδx, Nx, hNx⟩ := (crGt_iff_sep x z).1 hx
  obtain ⟨δy, hδy, Ny, hNy⟩ := (crGt_iff_sep y z).1 hy
  refine crGt_of_approx_sep (lt_min hδx hδy) (N := max Nx Ny) fun k hk ↦ ?_
  rw [crApprox_crMin]
  have h1 : min δx δy ≤ crApprox x k - crApprox z k :=
    (min_le_left δx δy).trans (hNx k (le_trans (le_max_left Nx Ny) hk))
  have h2 : min δx δy ≤ crApprox y k - crApprox z k :=
    (min_le_right δx δy).trans (hNy k (le_trans (le_max_right Nx Ny) hk))
  if hxy : crApprox x k ≤ crApprox y k then
    rw [min_eq_left hxy]; exact h1
  else
    rw [min_eq_right (le_of_not_ge hxy)]; exact h2

theorem crMul_invAt {y : ConstructiveReal} {N : ℕ} (hN : y.seq N > 4) :
    crEquiv (crMul y (crInvAt y N hN)) crOne := by
  refine crEquiv_of_approx_close fun ε hε ↦ ?_
  set By := crBound y
  set Bi := crBound (crInvAt y N hN)
  have hBy := crBound_pos y
  have hBi := crBound_pos (crInvAt y N hN)
  obtain ⟨N0, hN0⟩ :=
    exists_inv_ten_pow_lt (div_pos hε (mul_pos (by norm_num : (0 : ℚ) < 4) (add_pos hBy hBi)))
  obtain ⟨N1, hN1⟩ :=
    exists_inv_ten_pow_lt (div_pos hε (mul_pos (by norm_num : (0 : ℚ) < 4) hBi))
  refine ⟨max N (max N0 N1), fun k hk ↦ ?_⟩
  set s := crMulShift y (crInvAt y N hN)
  set ks := k + s
  rw [crApprox_crMul, crApprox_crOne, crApprox_crInvAt]
  have hy_lb : 2 / (10 : ℚ) ^ N ≤ crApprox y (ks + 3 * N) :=
    crApprox_pos_of_witness hN (by omega)
  have hy_pos : 0 < crApprox y (ks + 3 * N) := lt_of_lt_of_le (by positivity) hy_lb
  have hid : crApprox y ks * (1 / crApprox y (ks + 3 * N)) - 1 =
      (crApprox y ks - crApprox y (ks + 3 * N)) * (1 / crApprox y (ks + 3 * N)) := by
    field_simp [hy_pos.ne']
  rw [hid, abs_mul]
  have hreg := crApprox_regular y ks (ks + 3 * N)
  have hle1 : 1 / (10 : ℚ) ^ ks + 1 / (10 : ℚ) ^ (ks + 3 * N) ≤ 2 / (10 : ℚ) ^ k := by
    have ha : 1 / (10 : ℚ) ^ ks ≤ 1 / (10 : ℚ) ^ k := inv_ten_pow_anti (Nat.le_add_right _ _)
    have hb : 1 / (10 : ℚ) ^ (ks + 3 * N) ≤ 1 / (10 : ℚ) ^ k := inv_ten_pow_anti (by omega)
    have h2 : 1 / (10 : ℚ) ^ k + 1 / (10 : ℚ) ^ k = 2 / (10 : ℚ) ^ k := by ring
    exact (add_le_add ha hb).trans_eq h2
  have hinv_bd : |1 / crApprox y (ks + 3 * N)| ≤ Bi := by
    have := abs_crApprox_le_crBound (crInvAt y N hN) ks
    rw [crApprox_crInvAt] at this
    exact this
  have hmul := mul_le_mul (hreg.trans hle1) hinv_bd (abs_nonneg _) (by positivity)
  have hk1 : 1 / (10 : ℚ) ^ k ≤ 1 / (10 : ℚ) ^ N1 :=
    inv_ten_pow_anti (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hbd : 2 / (10 : ℚ) ^ k * Bi ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left (hk1.trans hN1.le)
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) hBi.le)
    have hL : 2 * Bi * (1 / (10 : ℚ) ^ k) = 2 / (10 : ℚ) ^ k * Bi := by ring
    have hBi_ne : Bi ≠ 0 := hBi.ne'
    have hR : 2 * Bi * (ε / (4 * Bi)) = ε / 2 := by field_simp [hBi_ne]; ring
    rw [hL, hR] at h1
    exact h1.trans (div_le_self hε.le (by norm_num))
  exact hmul.trans hbd

theorem crInvAt_pos {y : ConstructiveReal} {N : ℕ} (hN : y.seq N > 4) :
    crGt (crInvAt y N hN) crZero := by
  have hy_gt : crGt y crZero := ⟨N, by simpa [crZero_seq] using hN⟩
  have hmul := crMul_invAt hN
  have h1 : crGt crOne crZero := crGt_ofRat_pos (by norm_num)
  have hprod : crGt (crMul y (crInvAt y N hN)) crZero := hmul.symm.crGt_left h1
  have hinv_nn : crGe (crInvAt y N hN) crZero := by
    refine crGe_of_approx_le fun ε hε ↦ ⟨0, fun k _ ↦ ?_⟩
    rw [crApprox_crZero, zero_sub, crApprox_crInvAt]
    have hy_pos : 0 < crApprox y (k + 3 * N) :=
      lt_of_lt_of_le (by positivity) (crApprox_pos_of_witness hN (by omega))
    exact (neg_nonpos.2 (by positivity)).trans hε.le
  exact (crGt_of_mul_gt_zero (crGe_of_crGt hy_gt) hinv_nn hprod).2

theorem crEquiv_zero_of_mul_eq_zero {x y : ConstructiveReal}
    (hx : crGt x crZero) (hxy : crEquiv (crMul x y) crZero) : crEquiv y crZero := by
  obtain ⟨N, hN⟩ := hx
  have hN' : x.seq N > 4 := by simpa [crZero_seq] using hN
  have h1 : crEquiv y (crMul (crInvAt x N hN') (crMul x y)) := by
    have ha := (crMul_one y).symm
    have hb : crEquiv (crMul y crOne) (crMul y (crMul x (crInvAt x N hN'))) :=
      (crEquiv_refl y).crMul (crMul_invAt hN').symm
    have hc : crEquiv (crMul y (crMul x (crInvAt x N hN')))
        (crMul (crInvAt x N hN') (crMul x y)) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (.mul (.var 2) (.mul (.var 1) (.var 0))) ![y, x, crInvAt x N hN']
        fun v ↦ by simp [CRPoly.evalRat]; ring
    exact ha.trans (hb.trans hc)
  have h2 : crEquiv (crMul (crInvAt x N hN') (crMul x y)) crZero :=
    ((crEquiv_refl _).crMul hxy).trans (crMul_zero _)
  exact h1.trans h2

theorem crEquiv_of_crSub_zero {x y : ConstructiveReal} (h : crEquiv (crSub x y) crZero) :
    crEquiv x y := by
  refine ⟨fun hgt ↦ h.1 ((crGt_sub_iff x y).1 hgt), fun hgt ↦ h.2 ?_⟩
  have hsub := (crGt_sub_iff y x).1 hgt
  have hneg : crEquiv (crSub y x) (crNeg (crSub x y)) :=
    CRPoly.crEquiv_of_evalRat_eq (.sub (.var 1) (.var 0)) (.neg (.sub (.var 0) (.var 1)))
      ![x, y] fun v ↦ by simp [CRPoly.evalRat]
  have hz : crEquiv (crNeg crZero) crZero :=
    (crZero_equiv_ofRat.crNeg.trans (CRPoly.crEquiv_of_evalRat_eq (.neg (.const 0)) (.const 0)
      Fin.elim0 fun _ ↦ by simp [CRPoly.evalRat])).trans crZero_equiv_ofRat.symm
  exact hz.crGt_left ((crGt_neg_iff _ _).1 (hneg.crGt_left hsub))

theorem crGe_add_iff_right {x y : ConstructiveReal} (z : ConstructiveReal) :
    crGe (crAdd x z) (crAdd y z) ↔ crGe x y :=
  not_congr (crGt_add_iff_right z)

theorem crGt_mul_of_pos_left {z x y : ConstructiveReal} (hz : crGt z crZero) (h : crGt x y) :
    crGt (crMul z x) (crMul z y) := by
  have hsub : crGt (crSub x y) crZero := (crGt_sub_iff x y).1 h
  have hprod : crGt (crMul z (crSub x y)) crZero := crGt_mul_pos hz hsub
  have hid : crEquiv (crMul z (crSub x y)) (crSub (crMul z x) (crMul z y)) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.mul (.var 0) (.sub (.var 1) (.var 2)))
      (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) ![z, x, y]
      fun v ↦ by simp [CRPoly.evalRat]; ring
  exact (crGt_sub_iff _ _).2 (hid.crGt_left hprod)

theorem crGe_mul_of_nonneg_left {z x y : ConstructiveReal} (hz : crGe z crZero) (h : crGe x y) :
    crGe (crMul z x) (crMul z y) := by
  have hsub : crGe (crSub x y) crZero := (crGe_sub_iff x y).1 h
  have hprod : crGe (crMul z (crSub x y)) crZero := crGe_mul_nonneg hz hsub
  have hid : crEquiv (crMul z (crSub x y)) (crSub (crMul z x) (crMul z y)) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.mul (.var 0) (.sub (.var 1) (.var 2)))
      (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) ![z, x, y]
      fun v ↦ by simp [CRPoly.evalRat]; ring
  exact (crGe_sub_iff _ _).2 (hid.crGe_left hprod)

theorem crGt_mul_cancel_left {z x y : ConstructiveReal} (hz : crGt z crZero)
    (h : crGt (crMul z x) (crMul z y)) : crGt x y := by
  obtain ⟨N, hN⟩ := hz
  have hN' : z.seq N > 4 := by simpa [crZero_seq] using hN
  have hmul := crGt_mul_of_pos_left (crInvAt_pos hN') h
  have hL : crEquiv (crMul (crInvAt z N hN') (crMul z x)) x :=
    ((crMul_assoc (crInvAt z N hN') z x).symm.trans
      (((crMul_comm (crInvAt z N hN') z).trans (crMul_invAt hN')).crMul (crEquiv_refl x))).trans
      (crOne_mul x)
  have hR : crEquiv (crMul (crInvAt z N hN') (crMul z y)) y :=
    ((crMul_assoc (crInvAt z N hN') z y).symm.trans
      (((crMul_comm (crInvAt z N hN') z).trans (crMul_invAt hN')).crMul (crEquiv_refl y))).trans
      (crOne_mul y)
  exact hR.crGt_right (hL.crGt_left hmul)

theorem crGe_mul_cancel_left {z x y : ConstructiveReal} (hz : crGt z crZero)
    (h : crGe (crMul z x) (crMul z y)) : crGe x y :=
  fun hbad ↦ h (crGt_mul_of_pos_left hz hbad)

end Papers.arxiv_2112_11182

end

