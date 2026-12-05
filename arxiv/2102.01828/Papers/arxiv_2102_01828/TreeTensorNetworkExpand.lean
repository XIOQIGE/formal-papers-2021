module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2102_01828.TreeTensorNetworkDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Recursive Tree Expansion of TTN Diagonal Operators

Proves the exact recursive intertwining (`ttnSubExpectOp_expand` and `ttnSubDerivOp_expand`)
between the diagonal Pauli pullback operators `ttnSubExpectOp` / `ttnSubDerivOp` of `ttnSubPQC`
and the `{v₁₃, v₂, v₁₃⁻}` tree recursion coefficients `ttnTreeExpectCoeffs` /
`ttnTreeDerivCoeffs`.

## Main results

* `ttnSubExpectOp_expand`: exact basis expansion of `ttnSubExpectOp`.
* `ttnSubDerivOp_expand`: exact basis expansion of `ttnSubDerivOp`.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

private theorem ttnSubExpectOp_comm_diagAvgRot {n : ℕ} :
    ∀ (h base : ℕ) (hb : base + 2 ^ h ≤ n) (q : Fin n),
      ¬(base ≤ q.1 ∧ q.1 < base + 2 ^ h) → ∀ (w : (Fin n → Fin 4) → ℝ),
      ttnSubExpectOp n h base hb (diagAvgRot .Y q w) =
        diagAvgRot .Y q (ttnSubExpectOp n h base hb w) := by
  have havg_comm : ∀ (a b : Fin n) (hab : a ≠ b) (w : (Fin n → Fin 4) → ℝ),
      diagAvgRot .Y a (diagAvgRot .Y b w) = diagAvgRot .Y b (diagAvgRot .Y a w) := by
    intro a b hab w; funext p
    simp only [diagAvgRot_apply, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_comm hab]
    split_ifs <;> ring
  have hcn_comm : ∀ (a b q : Fin n) (haq : a ≠ q) (hbq : b ≠ q) (w : (Fin n → Fin 4) → ℝ),
      diagCnotPullback a b (diagAvgRot .Y q w) = diagAvgRot .Y q (diagCnotPullback a b w) := by
    intro a b q haq hbq w; funext p
    simp only [diagCnotPullback_apply, diagAvgRot_apply, Function.update_of_ne haq,
      Function.update_of_ne hbq, Function.update_of_ne haq.symm, Function.update_of_ne hbq.symm]
    have hcomm : Function.update (Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
        (cnotPerm (p a, p b)).2) q (RotAxis.Y.partner (p q)) =
      Function.update (Function.update (Function.update p q (RotAxis.Y.partner (p q))) a
        (cnotPerm (p a, p b)).1) b (cnotPerm (p a, p b)).2 := by
      funext i
      by_cases hiq : i = q
      · subst hiq; simp [haq.symm, hbq.symm]
      · by_cases hib : i = b
        · subst hib; simp [hiq]
        · by_cases hia : i = a
          · subst hia; simp [hiq, hib]
          · simp [hiq, hib, hia]
    rw [hcomm]
  intro h
  induction h with
  | zero =>
    intro base hb q hq w
    have hne : (⟨base, by simp at hb; omega⟩ : Fin n) ≠ q := fun heq => by
      apply hq; rw [← heq]; simp
    rw [ttnSubExpectOp_zero, ttnSubExpectOp_zero]
    exact havg_comm _ q hne w
  | succ h ih =>
    intro base hb q hq w
    have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
    let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
    let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
    have haq : a ≠ q := fun heq => by apply hq; rw [← heq]; dsimp [a]; omega
    have hbq : b ≠ q := fun heq => by apply hq; rw [← heq]; dsimp [b]; omega
    rw [ttnSubExpectOp_succ, ttnSubExpectOp_succ]
    dsimp only
    rw [havg_comm b q hbq, hcn_comm a b q haq hbq,
      ih (base + 2 ^ h) (by omega) q (by omega),
      ih base (by omega) q (by omega)]

private theorem ttnSubDerivOp_comm_diagAvgRot {n m : ℕ} :
    ∀ (h base pbase : ℕ) (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m)
      (j : Fin m) (q : Fin n), ¬(base ≤ q.1 ∧ q.1 < base + 2 ^ h) →
      ∀ (w : (Fin n → Fin 4) → ℝ),
      ttnSubDerivOp n m h base pbase hb hp j (diagAvgRot .Y q w) =
        diagAvgRot .Y q (ttnSubDerivOp n m h base pbase hb hp j w) := by
  have havg_comm : ∀ (a b : Fin n) (hab : a ≠ b) (w : (Fin n → Fin 4) → ℝ),
      diagAvgRot .Y a (diagAvgRot .Y b w) = diagAvgRot .Y b (diagAvgRot .Y a w) := by
    intro a b hab w; funext p
    simp only [diagAvgRot_apply, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_comm hab]
    split_ifs <;> ring
  have hder_comm : ∀ (a b : Fin n) (hab : a ≠ b) (w : (Fin n → Fin 4) → ℝ),
      diagDerivRot .Y a (diagAvgRot .Y b w) = diagAvgRot .Y b (diagDerivRot .Y a w) := by
    intro a b hab w; funext p
    simp only [diagDerivRot_apply, diagAvgRot_apply, Function.update_of_ne hab,
      Function.update_of_ne hab.symm, Function.update_comm hab]
    split_ifs <;> ring
  have hcn_comm : ∀ (a b q : Fin n) (haq : a ≠ q) (hbq : b ≠ q) (w : (Fin n → Fin 4) → ℝ),
      diagCnotPullback a b (diagAvgRot .Y q w) = diagAvgRot .Y q (diagCnotPullback a b w) := by
    intro a b q haq hbq w; funext p
    simp only [diagCnotPullback_apply, diagAvgRot_apply, Function.update_of_ne haq,
      Function.update_of_ne hbq, Function.update_of_ne haq.symm, Function.update_of_ne hbq.symm]
    have hcomm : Function.update (Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
        (cnotPerm (p a, p b)).2) q (RotAxis.Y.partner (p q)) =
      Function.update (Function.update (Function.update p q (RotAxis.Y.partner (p q))) a
        (cnotPerm (p a, p b)).1) b (cnotPerm (p a, p b)).2 := by
      funext i
      by_cases hiq : i = q
      · subst hiq; simp [haq.symm, hbq.symm]
      · by_cases hib : i = b
        · subst hib; simp [hiq]
        · by_cases hia : i = a
          · subst hia; simp [hiq, hib]
          · simp [hiq, hib, hia]
    rw [hcomm]
  intro h
  induction h with
  | zero =>
    intro base pbase hb hp j q hq w
    have hne : (⟨base, by simp at hb; omega⟩ : Fin n) ≠ q := fun heq => by
      apply hq; rw [← heq]; simp
    rw [ttnSubDerivOp_zero, ttnSubDerivOp_zero]
    exact hder_comm _ q hne w
  | succ h ih =>
    intro base pbase hb hp j q hq w
    have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
      have := two_pow_sub_one_pos h
      have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
      omega
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
    let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
    let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
    have haq : a ≠ q := fun heq => by apply hq; rw [← heq]; dsimp [a]; omega
    have hbq : b ≠ q := fun heq => by apply hq; rw [← heq]; dsimp [b]; omega
    rw [ttnSubDerivOp_succ, ttnSubDerivOp_succ]
    dsimp only
    split_ifs
    · rw [havg_comm b q hbq, hcn_comm a b q haq hbq,
        ttnSubExpectOp_comm_diagAvgRot h (base + 2 ^ h) (by omega) q (by omega),
        ih base pbase (by omega) (by omega) j q (by omega)]
    · rw [havg_comm b q hbq, hcn_comm a b q haq hbq,
        ih (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega) j q (by omega),
        ttnSubExpectOp_comm_diagAvgRot h base (by omega) q (by omega)]
    · rw [hder_comm b q hbq, hcn_comm a b q haq hbq,
        ttnSubExpectOp_comm_diagAvgRot h (base + 2 ^ h) (by omega) q (by omega),
        ttnSubExpectOp_comm_diagAvgRot h base (by omega) q (by omega)]

private def ttnVecZ : Fin 3 → Fin 4 → ℤ
  | 0, 0 => 2
  | 1, 1 => 1
  | 1, 3 => 1
  | 2, 2 => 2
  | _, _ => 0

private def ttnStepAYZ (g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) : ℤ :=
  if u = 0 ∨ u = 2 then 2 * g u v else g u v + g (RotAxis.Y.partner u) v

private def ttnStepBYZ (g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) : ℤ :=
  if v = 0 ∨ v = 2 then 2 * g u v else g u v + g u (RotAxis.Y.partner v)

private def ttnStepCnotZ (g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) : ℤ :=
  g (cnotPerm (u, v)).1 (cnotPerm (u, v)).2

private def ttnBlockZ (x : Fin 3) : Fin 4 → Fin 4 → ℤ :=
  ttnStepAYZ (ttnStepBYZ (ttnStepCnotZ (ttnStepBYZ (fun u v => ttnVecZ 0 u * ttnVecZ x v))))

private def ttnTargetZ (x : Fin 3) (u v : Fin 4) : ℤ :=
  match x with
  | 0 => 8 * (ttnVecZ 0 u * ttnVecZ 0 v)
  | 1 => 4 * ((ttnVecZ 0 u + ttnVecZ 1 u) * ttnVecZ 1 v)
  | 2 => 8 * (ttnVecZ 1 u * ttnVecZ 2 v)

private theorem ttnBlockZ_eq : ∀ (x : Fin 3) (u v : Fin 4), ttnBlockZ x u v = ttnTargetZ x u v := by
  decide

private theorem ttnVecWeight_eq_div2 (a : Fin 3) (c : Fin 4) :
    ttnVecWeight a c = (ttnVecZ a c : ℝ) / 2 := by
  fin_cases a <;> fin_cases c <;> simp [ttnVecZ]

/-- Exact 2-qubit TTN block transition on `{v₁₃, v₂, v₁₃⁻}`:
`diagAvgRot .Y a ∘ diagAvgRot .Y b ∘ diagCnotPullback a b ∘ diagAvgRot .Y b` reproduces
`eq:TTN-analysis-1` identically on `ttnVecWeight`s! -/
private theorem ttnBlock_avg_eq {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin 3)
    (p : Fin n → Fin 4) :
    diagAvgRot .Y a (diagAvgRot .Y b (diagCnotPullback a b (diagAvgRot .Y b
      (fun q => ttnVecWeight 0 (q a) * ttnVecWeight x (q b))))) p =
      match x with
      | 0 => ttnVecWeight 0 (p a) * ttnVecWeight 0 (p b)
      | 1 => (1 / 2 : ℝ) * (ttnVecWeight 0 (p a) + ttnVecWeight 1 (p a)) * ttnVecWeight 1 (p b)
      | 2 => ttnVecWeight 1 (p a) * ttnVecWeight 2 (p b) := by
  have hliftA : ∀ (g : Fin 4 → Fin 4 → ℤ) (d : ℝ),
      diagAvgRot .Y a (fun q => (g (q a) (q b) : ℝ) / d) =
        fun q => ((ttnStepAYZ g (q a) (q b) : ℝ) / (2 * d)) := by
    intro g d; funext q
    simp only [diagAvgRot_apply, ttnStepAYZ, RotAxis.idx_Y, Function.update_of_ne hab.symm,
      Function.update_self]
    split_ifs <;> push_cast <;> ring
  have hliftB : ∀ (g : Fin 4 → Fin 4 → ℤ) (d : ℝ),
      diagAvgRot .Y b (fun q => (g (q a) (q b) : ℝ) / d) =
        fun q => ((ttnStepBYZ g (q a) (q b) : ℝ) / (2 * d)) := by
    intro g d; funext q
    simp only [diagAvgRot_apply, ttnStepBYZ, RotAxis.idx_Y, Function.update_of_ne hab,
      Function.update_self]
    split_ifs <;> push_cast <;> ring
  have hliftCn : ∀ (g : Fin 4 → Fin 4 → ℤ) (d : ℝ),
      diagCnotPullback a b (fun q => (g (q a) (q b) : ℝ) / d) =
        fun q => ((ttnStepCnotZ g (q a) (q b) : ℝ) / d) := by
    intro g d; funext q
    simp only [diagCnotPullback_apply, ttnStepCnotZ, Function.update_of_ne hab,
      Function.update_self]
  let f0Z : Fin 4 → Fin 4 → ℤ := fun u v => ttnVecZ 0 u * ttnVecZ x v
  have hinit : (fun q : Fin n → Fin 4 => ttnVecWeight 0 (q a) * ttnVecWeight x (q b)) =
      fun q => ((f0Z (q a) (q b) : ℝ) / 4) := by
    funext q; dsimp [f0Z]; rw [ttnVecWeight_eq_div2, ttnVecWeight_eq_div2]; push_cast; ring
  rw [hinit, hliftB, hliftCn, hliftB, hliftA]
  change (ttnBlockZ x (p a) (p b) : ℝ) / (2 * (2 * (2 * 4))) = _
  rw [ttnBlockZ_eq x (p a) (p b)]
  fin_cases x <;>
    (simp only [ttnTargetZ, ttnVecWeight_eq_div2];
     push_cast; ring)

private theorem ttnBlock_deriv_eq {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin 3)
    (p : Fin n → Fin 4) :
    diagAvgRot .Y a (diagAvgRot .Y b (diagCnotPullback a b (diagDerivRot .Y b
      (fun q => ttnVecWeight 0 (q a) * ttnVecWeight x (q b))))) p =
      if x = 1 then
        (1 / 2 : ℝ) * (ttnVecWeight 0 (p a) + ttnVecWeight 1 (p a)) * ttnVecWeight 1 (p b)
      else 0 := by
  have hd : diagDerivRot .Y b (fun q => ttnVecWeight 0 (q a) * ttnVecWeight x (q b)) =
      if x = 1 then diagAvgRot .Y b (fun q => ttnVecWeight 0 (q a) * ttnVecWeight 1 (q b))
      else fun _ => 0 := by
    by_cases hx : x = 1
    · subst hx; simp only [↓reduceIte]; funext q
      simp only [diagDerivRot_apply, diagAvgRot_apply, RotAxis.idx_Y, Function.update_of_ne hab,
        Function.update_self]
      generalize q a = pa, q b = pb
      fin_cases pa <;> fin_cases pb <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          RotAxis.partner_Y_one, RotAxis.partner_Y_three,
          ttnVecWeight_zero, ttnVecWeight_one, Fin.reduceEq, or_self, or_true, or_false,
          ↓reduceIte] <;> norm_num
    · simp only [iff_false_intro hx, ↓reduceIte]; funext q
      simp only [diagDerivRot_apply, RotAxis.idx_Y, Function.update_of_ne hab, Function.update_self]
      generalize q a = pa, q b = pb
      fin_cases x
      · fin_cases pa <;> fin_cases pb <;> simp
      · exact absurd rfl hx
      · fin_cases pa <;> fin_cases pb <;> simp
  rw [hd]
  split_ifs with hx
  · exact ttnBlock_avg_eq a b hab 1 p
  · have h0 : diagCnotPullback a b (fun _ : Fin n → Fin 4 => (0 : ℝ)) = fun _ => 0 := by
      funext q; simp [diagCnotPullback_apply]
    have ha0 : ∀ q : Fin n, diagAvgRot .Y q (fun _ : Fin n → Fin 4 => (0 : ℝ)) = fun _ => 0 := by
      intro q; funext r; simp only [diagAvgRot_apply]; split_ifs <;> ring
    rw [h0, ha0 b, ha0 a]

private theorem ttnSubTupleWeight_split {n : ℕ} (h base : ℕ) (hb : base + 2 ^ (h + 1) ≤ n)
    (u : Fin (2 ^ (h + 1)) → Fin 3) (p : Fin n → Fin 4) :
    ttnSubTupleWeight (h + 1) base hb u p =
      ttnSubTupleWeight h base
          (Nat.le_trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ h))
            base) hb)
          (splitHalfEquiv h u).1 p *
      ttnSubTupleWeight h (base + 2 ^ h)
          (by rw [Nat.add_assoc, show 2 ^ h + 2 ^ h = 2 ^ (h + 1) by ring]; exact hb)
          (splitHalfEquiv h u).2 p := by
  have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
  rw [ttnSubTupleWeight_apply]
  let e : Fin (2 ^ (h + 1)) ≃ Fin (2 ^ h) ⊕ Fin (2 ^ h) :=
    { toFun := fun i =>
        if hi : i.1 < 2 ^ h then Sum.inl ⟨i.1, hi⟩
        else Sum.inr ⟨i.1 - 2 ^ h, by omega⟩
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr i => ⟨i.1 + 2 ^ h, by omega⟩
      left_inv := fun i => by
        by_cases hi : i.1 < 2 ^ h
        · simp [hi]
        · simp only [iff_false_intro hi, ↓reduceDIte]
          apply Fin.ext; dsimp; omega
      right_inv := fun s => by
        cases s with
        | inl i => simp [i.2]
        | inr i =>
          have hnot : ¬(i.1 + 2 ^ h < 2 ^ h) := by omega
          simp only [iff_false_intro hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega }
  rw [← Fintype.prod_equiv e.symm _ _ fun _ => rfl, Fintype.prod_sum_type,
    ttnSubTupleWeight_apply, ttnSubTupleWeight_apply]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [e]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hidx : (⟨base + (i.1 + 2 ^ h), by omega⟩ : Fin n) =
        ⟨base + 2 ^ h + i.1, by omega⟩ := Fin.ext (by dsimp; omega)
    simp only [e, splitHalfEquiv_snd, Equiv.coe_fn_symm_mk, hidx]

/-- Exact recursive `{v₁₃, v₂, v₁₃⁻}` expansion of `ttnSubExpectOp`. -/
theorem ttnSubExpectOp_expand {n : ℕ} :
    ∀ (h base : ℕ) (hb : base + 2 ^ h ≤ n) (x : Fin 3) (p : Fin n → Fin 4),
      ttnSubExpectOp n h base hb (ttnSubRootWeight h base hb x) p =
        ∑ u : Fin (2 ^ h) → Fin 3,
          ttnTreeExpectCoeffs h x u * ttnSubTupleWeight h base hb u p := by
  intro h
  induction h with
  | zero =>
    intro base hb x p
    let q : Fin n := ⟨base, by simp at hb; omega⟩
    have h0fin : ∀ i : Fin (2 ^ 0), i = ⟨0, by norm_num⟩ := fun i => Fin.ext (by omega)
    have hroot : ttnSubRootWeight 0 base hb x = fun r => ttnVecWeight x (r q) := by
      funext r; rw [ttnSubRootWeight_apply, Finset.prod_eq_single (⟨0, by norm_num⟩ : Fin (2 ^ 0))]
      · dsimp [q]
      · intro i _ hi; exact absurd (h0fin i) hi
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hroot, ttnSubExpectOp_zero]
    have havg : diagAvgRot .Y q (fun r => ttnVecWeight x (r q)) p = ttnVecWeight x (p q) := by
      simp only [diagAvgRot_apply, RotAxis.idx_Y, Function.update_self]
      generalize p q = c; fin_cases x <;> fin_cases c <;> simp <;> norm_num
    rw [havg]
    rw [Finset.sum_eq_single (fun _ : Fin (2 ^ 0) => x)]
    · simp only [ttnTreeExpectCoeffs_zero, ↓reduceIte, one_mul, ttnSubTupleWeight_apply]
      rw [Finset.prod_eq_single (⟨0, by norm_num⟩ : Fin (2 ^ 0))]
      · dsimp [q]
      · intro i _ hi; exact absurd (h0fin i) hi
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hux
      have hne : u 0 ≠ x := fun h => hux (funext fun i => by
        have hi : i = 0 := by rw [h0fin i]; rfl
        subst hi; exact h)
      simp [ttnTreeExpectCoeffs_zero, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ h ih =>
    intro base hb x p
    have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
    let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
    let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
    have hab : a ≠ b := fun heq => by
      have := congrArg Fin.val heq; dsimp [a, b] at this; omega
    have hbaseR : base + 2 ^ h + 2 ^ h - 1 = base + 2 ^ (h + 1) - 1 := by omega
    have ha_out_R : ¬(base + 2 ^ h ≤ a.1 ∧ a.1 < base + 2 ^ h + 2 ^ h) := by dsimp [a]; omega
    -- Factor `ttnSubRootWeight (h + 1)` into non-`{a, b}` wires × `(a, b)` wires!
    let restL : (Fin n → Fin 4) → ℝ := fun q =>
      ∏ i : Fin (2 ^ h), if i.1 = 2 ^ h - 1 then 1 else ttnVecWeight 0 (q ⟨base + i.1, by omega⟩)
    let restR : (Fin n → Fin 4) → ℝ := fun q =>
      ∏ i : Fin (2 ^ h),
        if i.1 = 2 ^ h - 1 then 1 else ttnVecWeight 0 (q ⟨base + 2 ^ h + i.1, by omega⟩)
    have hroot_fac : ttnSubRootWeight (h + 1) base hb x =
        fun q => (restL q * restR q) * (ttnVecWeight 0 (q a) * ttnVecWeight x (q b)) := by
      funext q
      have hsp := ttnSubTupleWeight_split h base hb
        (fun i : Fin (2 ^ (h + 1)) => if i.1 = 2 ^ (h + 1) - 1 then x else 0) q
      have hL_fac : ∀ (y : Fin 3),
          ttnSubRootWeight h base (by omega) y q = restL q * ttnVecWeight y (q a) := by
        intro y; simp only [ttnSubRootWeight_apply, restL]
        let last : Fin (2 ^ h) := ⟨2 ^ h - 1, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
        have hl : (⟨base + last.1, by omega⟩ : Fin n) = a := Fin.ext (by dsimp [last, a]; omega)
        simp only [last, ↓reduceIte, one_mul, hl]
        rw [mul_comm]; congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i.1 ≠ 2 ^ h - 1 := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
        simp [hne]
      have hR_fac : ∀ (y : Fin 3),
          ttnSubRootWeight h (base + 2 ^ h) (by omega) y q = restR q * ttnVecWeight y (q b) := by
        intro y; simp only [ttnSubRootWeight_apply, restR]
        let last : Fin (2 ^ h) := ⟨2 ^ h - 1, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
        have hl : (⟨base + 2 ^ h + last.1, by omega⟩ : Fin n) = b :=
          Fin.ext (by dsimp [last, b]; omega)
        simp only [last, ↓reduceIte, one_mul, hl]
        rw [mul_comm]; congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i.1 ≠ 2 ^ h - 1 := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
        simp [hne]
      have heq_sp : ttnSubRootWeight (h + 1) base hb x q =
          ttnSubRootWeight h base (by omega) 0 q *
            ttnSubRootWeight h (base + 2 ^ h) (by omega) x q := by
        have hrt : ttnSubRootWeight (h + 1) base hb x q =
            ttnSubTupleWeight (h + 1) base hb
              (fun i : Fin (2 ^ (h + 1)) => if i.1 = 2 ^ (h + 1) - 1 then x else 0) q := by
          rw [ttnSubRootWeight_apply, ttnSubTupleWeight_apply]
        rw [hrt, hsp]
        congr 1
        · simp only [ttnSubTupleWeight_apply, ttnSubRootWeight_apply]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hne : i.1 ≠ 2 ^ (h + 1) - 1 := by omega
          simp [hne]
        · simp only [ttnSubTupleWeight_apply, ttnSubRootWeight_apply]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hiff : i.1 + 2 ^ h = 2 ^ (h + 1) - 1 ↔ i.1 = 2 ^ h - 1 := by omega
          simp [hiff]
      rw [heq_sp, hL_fac 0, hR_fac x]; ring
    have hrest_indep : ∀ (r₁ r₂ : Fin n → Fin 4),
        (∀ i : Fin n, i ≠ a → i ≠ b → r₁ i = r₂ i) → restL r₁ * restR r₁ = restL r₂ * restR r₂ := by
      intro r₁ r₂ h12; congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs with hi
        · rfl
        · congr 1; apply h12
          · intro h; have := congrArg Fin.val h; dsimp [a] at this; omega
          · intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
      · refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs with hi
        · rfl
        · congr 1; apply h12
          · intro h; have := congrArg Fin.val h; dsimp [a] at this; omega
          · intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
    have havg_ab_comm : ∀ f : (Fin n → Fin 4) → ℝ,
        diagAvgRot .Y b (diagAvgRot .Y a f) = diagAvgRot .Y a (diagAvgRot .Y b f) := by
      intro f; funext r
      simp only [diagAvgRot_apply, Function.update_of_ne hab, Function.update_of_ne hab.symm,
        Function.update_comm hab.symm]
      split_ifs <;> ring
    -- Insert `diagAvgRot .Y a` and `diagAvgRot .Y b` via root absorption!
    have hstep_abs : ttnSubExpectOp n (h + 1) base hb (ttnSubRootWeight (h + 1) base hb x) =
        ttnSubExpectOp n h base (by omega)
          (ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (diagAvgRot .Y a (diagAvgRot .Y b (diagCnotPullback a b (diagAvgRot .Y b
              (ttnSubRootWeight (h + 1) base hb x)))))) := by
      rw [ttnSubExpectOp_succ]
      dsimp only
      have hb_eq : (⟨base + 2 ^ h + 2 ^ h - 1, by omega⟩ : Fin n) = b :=
        Fin.ext (by dsimp [b]; omega)
      rw [← ttnSubExpectOp_absorb_root h base (by omega),
        ← ttnSubExpectOp_comm_diagAvgRot h (base + 2 ^ h) (by omega) a ha_out_R,
        ← ttnSubExpectOp_absorb_root h (base + 2 ^ h) (by omega), hb_eq, havg_ab_comm]
    rw [hstep_abs, hroot_fac]
    -- Pull `restL * restR` past the `(a, b)` block!
    have hpull_ab :
        diagAvgRot .Y a (diagAvgRot .Y b (diagCnotPullback a b (diagAvgRot .Y b
          (fun q => (restL q * restR q) * (ttnVecWeight 0 (q a) * ttnVecWeight x (q b)))))) =
        fun q => (restL q * restR q) *
          diagAvgRot .Y a (diagAvgRot .Y b (diagCnotPullback a b (diagAvgRot .Y b
            (fun r => ttnVecWeight 0 (r a) * ttnVecWeight x (r b))))) q := by
      have havg_mul : ∀ (q : Fin n) (hq : q = a ∨ q = b) (f : (Fin n → Fin 4) → ℝ),
          diagAvgRot .Y q (fun r => (restL r * restR r) * f r) =
            fun r => (restL r * restR r) * diagAvgRot .Y q f r := by
        intro q hq f; funext r; simp only [diagAvgRot_apply]
        have hrr : restL (Function.update r q (RotAxis.Y.partner (r q))) *
            restR (Function.update r q (RotAxis.Y.partner (r q))) = restL r * restR r := by
          apply hrest_indep; intro i hia hib
          have hiq : i ≠ q := by rcases hq with rfl | rfl <;> assumption
          simp [Function.update_of_ne hiq]
        split_ifs
        · rfl
        · rw [hrr]; ring
      have hcn_mul : ∀ (f : (Fin n → Fin 4) → ℝ),
          diagCnotPullback a b (fun r => (restL r * restR r) * f r) =
            fun r => (restL r * restR r) * diagCnotPullback a b f r := by
        intro f; funext r; simp only [diagCnotPullback_apply]
        have hrr : restL (Function.update (Function.update r a (cnotPerm (r a, r b)).1) b
            (cnotPerm (r a, r b)).2) *
            restR (Function.update (Function.update r a (cnotPerm (r a, r b)).1) b
            (cnotPerm (r a, r b)).2) = restL r * restR r := by
          apply hrest_indep; intro i hia hib
          simp [Function.update_of_ne hib, Function.update_of_ne hia]
        rw [hrr]
      rw [havg_mul b (Or.inr rfl), hcn_mul, havg_mul b (Or.inr rfl), havg_mul a (Or.inl rfl)]
    rw [hpull_ab]
    -- Helper: evaluate `ttnSubExpectOp_L (ttnSubExpectOp_R (rootL yL * rootR yR))` via `ih`!
    have heval_pair : ∀ (yL yR : Fin 3),
        ttnSubExpectOp n h base (by omega)
          (ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (fun q => (restL q * restR q) * (ttnVecWeight yL (q a) * ttnVecWeight yR (q b)))) p =
        (∑ uL : Fin (2 ^ h) → Fin 3,
            ttnTreeExpectCoeffs h yL uL * ttnSubTupleWeight h base (by omega) uL p) *
        (∑ uR : Fin (2 ^ h) → Fin 3,
            ttnTreeExpectCoeffs h yR uR * ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR p) := by
      intro yL yR
      have hfac_LR : (fun q => (restL q * restR q) *
            (ttnVecWeight yL (q a) * ttnVecWeight yR (q b))) =
          fun q => ttnSubRootWeight h base (by omega) yL q *
            ttnSubRootWeight h (base + 2 ^ h) (by omega) yR q := by
        funext q
        have hL_fac : ttnSubRootWeight h base (by omega) yL q =
          restL q * ttnVecWeight yL (q a) := by
          simp only [ttnSubRootWeight_apply, restL]
          let last : Fin (2 ^ h) := ⟨2 ^ h - 1, by omega⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
          have hl : (⟨base + last.1, by omega⟩ : Fin n) = a := Fin.ext (by dsimp [last, a]; omega)
          simp only [last, ↓reduceIte, one_mul, hl]; rw [mul_comm]; congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i.1 ≠ 2 ^ h - 1 := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
          simp [hne]
        have hR_fac : ttnSubRootWeight h (base + 2 ^ h) (by omega) yR q =
            restR q * ttnVecWeight yR (q b) := by
          simp only [ttnSubRootWeight_apply, restR]
          let last : Fin (2 ^ h) := ⟨2 ^ h - 1, by omega⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
          have hl : (⟨base + 2 ^ h + last.1, by omega⟩ : Fin n) = b :=
            Fin.ext (by dsimp [last, b]; omega)
          simp only [last, ↓reduceIte, one_mul, hl]; rw [mul_comm]; congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i.1 ≠ 2 ^ h - 1 := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
          simp [hne]
        rw [hL_fac, hR_fac]; ring
      rw [hfac_LR]
      have houtL_of_R : ∀ q₁ q₂ : Fin n → Fin 4,
          (∀ i : Fin n, ¬(base + 2 ^ h ≤ i.1 ∧ i.1 < base + 2 ^ h + 2 ^ h) → q₁ i = q₂ i) →
          ttnSubRootWeight h base (by omega) yL q₁ = ttnSubRootWeight h base (by omega) yL q₂ := by
        intro q₁ q₂ h12; rw [ttnSubRootWeight_apply, ttnSubRootWeight_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; exact h12 ⟨base + i.1, by omega⟩ (by dsimp; omega)
      have hR_eval : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (fun q => ttnSubRootWeight h base (by omega) yL q *
              ttnSubRootWeight h (base + 2 ^ h) (by omega) yR q) =
          fun q => (∑ uR : Fin (2 ^ h) → Fin 3,
              ttnTreeExpectCoeffs h yR uR * ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR q) *
            ttnSubRootWeight h base (by omega) yL q := by
        funext q
        rw [ttnSubExpectOp_factor_outside h (base + 2 ^ h) (by omega) _ _ houtL_of_R q,
          ih (base + 2 ^ h) (by omega) yR q, mul_comm]
      have houtR_of_L : ∀ q₁ q₂ : Fin n → Fin 4,
          (∀ i : Fin n, ¬(base ≤ i.1 ∧ i.1 < base + 2 ^ h) → q₁ i = q₂ i) →
          (∑ uR : Fin (2 ^ h) → Fin 3,
              ttnTreeExpectCoeffs h yR uR * ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR q₁) =
          ∑ uR : Fin (2 ^ h) → Fin 3,
              ttnTreeExpectCoeffs h yR uR * ttnSubTupleWeight h (base +
                2 ^ h) (by omega) uR q₂ := by
        intro q₁ q₂ h12; refine Finset.sum_congr rfl fun uR _ => ?_
        congr 1; rw [ttnSubTupleWeight_apply, ttnSubTupleWeight_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; exact h12 ⟨base + 2 ^ h + i.1, by omega⟩ (by dsimp; omega)
      rw [hR_eval, ttnSubExpectOp_factor_outside h base (by omega) _ _ houtR_of_L p,
        ih base (by omega) yL p, mul_comm]
    -- Split the RHS sum via `splitHalfEquiv h` and match all 3 cases `x = 0, 1, 2`!
    rw [← Fintype.sum_equiv (splitHalfEquiv h).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    have hrhs_sp : ∀ (uL uR : Fin (2 ^ h) → Fin 3),
        ttnSubTupleWeight (h + 1) base hb ((splitHalfEquiv h).symm (uL, uR)) p =
          ttnSubTupleWeight h base (by omega) uL p *
            ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR p := by
      intro uL uR; rw [ttnSubTupleWeight_split]; simp
    have hsplit_symm : ∀ (uL uR : Fin (2 ^ h) → Fin 3),
        splitHalfEquiv h ((splitHalfEquiv h).symm (uL, uR)) = (uL, uR) :=
      fun uL uR => (splitHalfEquiv h).apply_symm_apply (uL, uR)
    have hblk := fun q => ttnBlock_avg_eq a b hab x q
    simp_rw [hblk]
    fin_cases x
    · rw [heval_pair 0 0, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun uL _ => Finset.sum_congr rfl fun uR _ => ?_
      rw [hrhs_sp, ttnTreeExpectCoeffs_succ, hsplit_symm]; dsimp only; ring
    · have hlin : (fun q => (restL q * restR q) *
            ((1 / 2 : ℝ) * (ttnVecWeight 0 (q a) + ttnVecWeight 1 (q a)) * ttnVecWeight 1 (q b))) =
          fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
            ((restL q * restR q) *
              (ttnVecWeight (if k = 0 then 0 else 1) (q a) * ttnVecWeight 1 (q b))) := by
        funext q; simp only [Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]; ring
      rw [hlin]
      have hR_lin : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
              ((restL q * restR q) *
                (ttnVecWeight (if k = 0 then 0 else 1) (q a) * ttnVecWeight 1 (q b)))) =
          fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
            ttnSubExpectOp n h (base + 2 ^ h) (by omega)
              (fun r => (restL r * restR r) *
                (ttnVecWeight (if k = 0 then 0 else 1) (r a) * ttnVecWeight 1 (r b))) q :=
        funext fun q => ttnSubExpectOp_linear h (base + 2 ^ h) (by omega) Finset.univ _ _ q
      rw [hR_lin, ttnSubExpectOp_linear h base (by omega) Finset.univ _ _ p, Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.reduceEq, heval_pair 0 1, heval_pair 1 1]
      have hcomb :
          (1 / 2 : ℝ) *
              ((∑ uL, ttnTreeExpectCoeffs h 0 uL * ttnSubTupleWeight h base (by omega) uL p) *
               (∑ uR, ttnTreeExpectCoeffs h 1 uR *
                 ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR p)) +
          (1 / 2 : ℝ) *
              ((∑ uL, ttnTreeExpectCoeffs h 1 uL * ttnSubTupleWeight h base (by omega) uL p) *
               (∑ uR, ttnTreeExpectCoeffs h 1 uR *
                 ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR p)) =
          ∑ uL, ∑ uR,
            (1 / 2 : ℝ) * (ttnTreeExpectCoeffs h 0 uL + ttnTreeExpectCoeffs h 1 uL) *
              ttnTreeExpectCoeffs h 1 uR *
              (ttnSubTupleWeight h base (by omega) uL p *
                ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR p) := by
        rw [← mul_add, ← add_mul, ← Finset.sum_add_distrib, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun uL _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun uR _ => by ring
      rw [hcomb]
      refine Finset.sum_congr rfl fun uL _ => Finset.sum_congr rfl fun uR _ => ?_
      rw [hrhs_sp, ttnTreeExpectCoeffs_succ, hsplit_symm]
    · rw [heval_pair 1 2, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun uL _ => Finset.sum_congr rfl fun uR _ => ?_
      rw [hrhs_sp, ttnTreeExpectCoeffs_succ, hsplit_symm]; dsimp only; ring

/-- Exact recursive `{v₁₃, v₂, v₁₃⁻}` expansion of `ttnSubDerivOp`. -/
theorem ttnSubDerivOp_expand {n m : ℕ} :
    ∀ (h base pbase : ℕ) (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m)
      (j : Fin m) (hj : pbase ≤ j.1 ∧ j.1 < pbase + (2 ^ (h + 1) - 1))
      (x : Fin 3) (p : Fin n → Fin 4),
      ttnSubDerivOp n m h base pbase hb hp j (ttnSubRootWeight h base hb x) p =
        ∑ u : Fin (2 ^ h) → Fin 3,
          ttnTreeDerivCoeffs h ⟨j.1 - pbase, by omega⟩ x u *
            ttnSubTupleWeight h base hb u p := by
  intro h
  induction h with
  | zero =>
    intro base pbase hb hp j hj x p
    let q : Fin n := ⟨base, by simp at hb; omega⟩
    have h0fin : ∀ i : Fin (2 ^ 0), i = ⟨0, by norm_num⟩ := fun i => Fin.ext (by omega)
    have hroot : ttnSubRootWeight 0 base hb x = fun r => ttnVecWeight x (r q) := by
      funext r; rw [ttnSubRootWeight_apply, Finset.prod_eq_single (⟨0, by norm_num⟩ : Fin (2 ^ 0))]
      · dsimp [q]
      · intro i _ hi; exact absurd (h0fin i) hi
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hroot, ttnSubDerivOp_zero]
    have hder : diagDerivRot .Y q (fun r => ttnVecWeight x (r q)) p =
        if x = 1 then ttnVecWeight 1 (p q) else 0 := by
      simp only [diagDerivRot_apply, RotAxis.idx_Y, Function.update_self]
      generalize p q = c; fin_cases x <;> fin_cases c <;> simp <;> norm_num
    rw [hder]
    by_cases hx : x = 1
    · subst hx
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (fun _ : Fin (2 ^ 0) => (1 : Fin 3))]
      · simp only [ttnTreeDerivCoeffs_zero, and_self, ↓reduceIte, one_mul, ttnSubTupleWeight_apply]
        rw [Finset.prod_eq_single (⟨0, by norm_num⟩ : Fin (2 ^ 0))]
        · dsimp [q]
        · intro i _ hi; exact absurd (h0fin i) hi
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu1
        have hne : u 0 ≠ 1 := fun h => hu1 (funext fun i => by
          have hi : i = 0 := by rw [h0fin i]; rfl
          subst hi; exact h)
        simp [ttnTreeDerivCoeffs_zero, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [iff_false_intro hx, ↓reduceIte]
      symm; exact Finset.sum_eq_zero fun u _ => by simp [ttnTreeDerivCoeffs_zero, hx]
  | succ h ih =>
    intro base pbase hb hp j hj x p
    have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
      have := two_pow_sub_one_pos h
      have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
      omega
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
    let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
    let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
    have hab : a ≠ b := fun heq => by
      have := congrArg Fin.val heq; dsimp [a, b] at this; omega
    have ha_out_R : ¬(base + 2 ^ h ≤ a.1 ∧ a.1 < base + 2 ^ h + 2 ^ h) := by dsimp [a]; omega
    let restL : (Fin n → Fin 4) → ℝ := fun q =>
      ∏ i : Fin (2 ^ h), if i.1 = 2 ^ h - 1 then 1 else ttnVecWeight 0 (q ⟨base + i.1, by omega⟩)
    let restR : (Fin n → Fin 4) → ℝ := fun q =>
      ∏ i : Fin (2 ^ h),
        if i.1 = 2 ^ h - 1 then 1 else ttnVecWeight 0 (q ⟨base + 2 ^ h + i.1, by omega⟩)
    have hL_fac_fn : ∀ (y : Fin 3) (q : Fin n → Fin 4),
        ttnSubRootWeight h base (by omega) y q = restL q * ttnVecWeight y (q a) := by
      intro y q; simp only [ttnSubRootWeight_apply, restL]
      let last : Fin (2 ^ h) := ⟨2 ^ h - 1, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
      have hl : (⟨base + last.1, by omega⟩ : Fin n) = a := Fin.ext (by dsimp [last, a]; omega)
      simp only [last, ↓reduceIte, one_mul, hl]; rw [mul_comm]; congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i.1 ≠ 2 ^ h - 1 := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
      simp [hne]
    have hR_fac_fn : ∀ (y : Fin 3) (q : Fin n → Fin 4),
        ttnSubRootWeight h (base + 2 ^ h) (by omega) y q = restR q * ttnVecWeight y (q b) := by
      intro y q; simp only [ttnSubRootWeight_apply, restR]
      let last : Fin (2 ^ h) := ⟨2 ^ h - 1, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
      have hl : (⟨base + 2 ^ h + last.1, by omega⟩ : Fin n) = b :=
        Fin.ext (by dsimp [last, b]; omega)
      simp only [last, ↓reduceIte, one_mul, hl]; rw [mul_comm]; congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i.1 ≠ 2 ^ h - 1 := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
      simp [hne]
    have hroot_fac : ttnSubRootWeight (h + 1) base hb x =
        fun q => (restL q * restR q) * (ttnVecWeight 0 (q a) * ttnVecWeight x (q b)) := by
      funext q
      have hsp := ttnSubTupleWeight_split h base hb
        (fun i : Fin (2 ^ (h + 1)) => if i.1 = 2 ^ (h + 1) - 1 then x else 0) q
      have heq_sp : ttnSubRootWeight (h + 1) base hb x q =
          ttnSubRootWeight h base (by omega) 0 q *
            ttnSubRootWeight h (base + 2 ^ h) (by omega) x q := by
        have hrt : ttnSubRootWeight (h + 1) base hb x q =
            ttnSubTupleWeight (h + 1) base hb
              (fun i : Fin (2 ^ (h + 1)) => if i.1 = 2 ^ (h + 1) - 1 then x else 0) q := by
          rw [ttnSubRootWeight_apply, ttnSubTupleWeight_apply]
        rw [hrt, hsp]; congr 1
        · simp only [ttnSubTupleWeight_apply, ttnSubRootWeight_apply]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hne : i.1 ≠ 2 ^ (h + 1) - 1 := by omega
          simp [hne]
        · simp only [ttnSubTupleWeight_apply, ttnSubRootWeight_apply]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hiff : i.1 + 2 ^ h = 2 ^ (h + 1) - 1 ↔ i.1 = 2 ^ h - 1 := by omega
          simp [hiff]
      rw [heq_sp, hL_fac_fn 0, hR_fac_fn x]; ring
    have hrest_indep : ∀ (r₁ r₂ : Fin n → Fin 4),
        (∀ i : Fin n, i ≠ a → i ≠ b → r₁ i = r₂ i) → restL r₁ * restR r₁ = restL r₂ * restR r₂ := by
      intro r₁ r₂ h12; congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs with hi
        · rfl
        · congr 1; apply h12
          · intro h; have := congrArg Fin.val h; dsimp [a] at this; omega
          · intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
      · refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs with hi
        · rfl
        · congr 1; apply h12
          · intro h; have := congrArg Fin.val h; dsimp [a] at this; omega
          · intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
    have hpull_mul : ∀ (op : ((Fin n → Fin 4) → ℝ) → (Fin n → Fin 4) → ℝ),
        (op = diagAvgRot .Y a ∨ op = diagAvgRot .Y b ∨ op = diagDerivRot .Y b ∨
          op = diagCnotPullback a b) →
        ∀ f : (Fin n → Fin 4) → ℝ,
          op (fun r => (restL r * restR r) * f r) = fun r => (restL r * restR r) * op f r := by
      intro op hop f; funext r
      rcases hop with rfl | rfl | rfl | rfl
      · simp only [diagAvgRot_apply]
        have hrr : restL (Function.update r a (RotAxis.Y.partner (r a))) *
            restR (Function.update r a (RotAxis.Y.partner (r a))) = restL r * restR r :=
          hrest_indep _ _ fun i hia _ => by simp [Function.update_of_ne hia]
        split_ifs
        · rfl
        · rw [hrr]; ring
      · simp only [diagAvgRot_apply]
        have hrr : restL (Function.update r b (RotAxis.Y.partner (r b))) *
            restR (Function.update r b (RotAxis.Y.partner (r b))) = restL r * restR r :=
          hrest_indep _ _ fun i _ hib => by simp [Function.update_of_ne hib]
        split_ifs
        · rfl
        · rw [hrr]; ring
      · simp only [diagDerivRot_apply]
        have hrr : restL (Function.update r b (RotAxis.Y.partner (r b))) *
            restR (Function.update r b (RotAxis.Y.partner (r b))) = restL r * restR r :=
          hrest_indep _ _ fun i _ hib => by simp [Function.update_of_ne hib]
        split_ifs
        · ring
        · rw [hrr]; ring
      · simp only [diagCnotPullback_apply]
        have hrr : restL (Function.update (Function.update r a (cnotPerm (r a, r b)).1) b
            (cnotPerm (r a, r b)).2) *
            restR (Function.update (Function.update r a (cnotPerm (r a, r b)).1) b
            (cnotPerm (r a, r b)).2) = restL r * restR r :=
          hrest_indep _ _ fun i hia hib => by
            simp [Function.update_of_ne hib, Function.update_of_ne hia]
        rw [hrr]
    have hderiv0 : ∀ (pos' : Fin (2 ^ (h + 1) - 1)) (u' : Fin (2 ^ h) → Fin 3),
        ttnTreeDerivCoeffs h pos' 0 u' = 0 := by
      intro pos' u'; cases h with
      | zero => simp [ttnTreeDerivCoeffs_zero]
      | succ h' => rw [ttnTreeDerivCoeffs_succ]; split_ifs <;> rfl
    have houtL_of_R : ∀ (yL : Fin 3) (q₁ q₂ : Fin n → Fin 4),
        (∀ i : Fin n, ¬(base + 2 ^ h ≤ i.1 ∧ i.1 < base + 2 ^ h + 2 ^ h) → q₁ i = q₂ i) →
        ttnSubRootWeight h base (by omega) yL q₁ = ttnSubRootWeight h base (by omega) yL q₂ := by
      intro yL q₁ q₂ h12; rw [ttnSubRootWeight_apply, ttnSubRootWeight_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1; exact h12 ⟨base + i.1, by omega⟩ (by dsimp; omega)
    have houtR_of_L : ∀ (cR : (Fin (2 ^ h) → Fin 3) → ℝ) (q₁ q₂ : Fin n → Fin 4),
        (∀ i : Fin n, ¬(base ≤ i.1 ∧ i.1 < base + 2 ^ h) → q₁ i = q₂ i) →
        (∑ uR : Fin (2 ^ h) → Fin 3, cR uR * ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR q₁) =
        ∑ uR : Fin (2 ^ h) →
          Fin 3, cR uR * ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR q₂ := by
      intro cR q₁ q₂ h12; refine Finset.sum_congr rfl fun uR _ => ?_
      congr 1; rw [ttnSubTupleWeight_apply, ttnSubTupleWeight_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1; exact h12 ⟨base + 2 ^ h + i.1, by omega⟩ (by dsimp; omega)
    have havg_ab_comm : ∀ f : (Fin n → Fin 4) → ℝ,
        diagAvgRot .Y b (diagAvgRot .Y a f) = diagAvgRot .Y a (diagAvgRot .Y b f) := by
      intro f; funext r
      simp only [diagAvgRot_apply, Function.update_of_ne hab, Function.update_of_ne hab.symm,
        Function.update_comm hab.symm]
      split_ifs <;> ring
    have hrhs_sp : ∀ (uL uR : Fin (2 ^ h) → Fin 3),
        ttnSubTupleWeight (h + 1) base hb ((splitHalfEquiv h).symm (uL, uR)) p =
          ttnSubTupleWeight h base (by omega) uL p *
            ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR p := by
      intro uL uR; rw [ttnSubTupleWeight_split]; simp
    have hsplit_symm : ∀ (uL uR : Fin (2 ^ h) → Fin 3),
        splitHalfEquiv h ((splitHalfEquiv h).symm (uL, uR)) = (uL, uR) :=
      fun uL uR => (splitHalfEquiv h).apply_symm_apply (uL, uR)
    have hb_eq : (⟨base + 2 ^ h + 2 ^ h - 1, by omega⟩ : Fin n) = b :=
      Fin.ext (by dsimp [b]; omega)
    rw [← Fintype.sum_equiv (splitHalfEquiv h).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    rw [ttnSubDerivOp_succ]; dsimp only
    by_cases hL : j.1 < pbase + (2 ^ (h + 1) - 1)
    · have hL' : j.1 - pbase < 2 ^ (h + 1) - 1 := by omega
      simp only [iff_true_intro hL, ↓reduceIte]
      rw [← ttnSubDerivOp_absorb_root h base pbase (by omega) (by omega) j,
        ← ttnSubExpectOp_comm_diagAvgRot h (base + 2 ^ h) (by omega) a ha_out_R,
        ← ttnSubExpectOp_absorb_root h (base + 2 ^ h) (by omega), hb_eq, havg_ab_comm, hroot_fac]
      rw [hpull_mul _ (Or.inr (Or.inl rfl)), hpull_mul _ (Or.inr (Or.inr (Or.inr rfl))),
        hpull_mul _ (Or.inr (Or.inl rfl)), hpull_mul _ (Or.inl rfl)]
      have hblk := fun q => ttnBlock_avg_eq a b hab x q
      simp_rw [hblk]
      have heval_dL : ∀ (yL yR : Fin 3),
          ttnSubDerivOp n m h base pbase (by omega) (by omega) j
            (ttnSubExpectOp n h (base + 2 ^ h) (by omega)
              (fun q => (restL q * restR q) * (ttnVecWeight yL (q a) * ttnVecWeight yR (q b)))) p =
          (∑ uL, ttnTreeDerivCoeffs h ⟨j.1 - pbase, by omega⟩ yL uL *
              ttnSubTupleWeight h base (by omega) uL p) *
          (∑ uR, ttnTreeExpectCoeffs h yR uR *
              ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR p) := by
        intro yL yR
        have hfac : (fun q => (restL q * restR q) *
              (ttnVecWeight yL (q a) * ttnVecWeight yR (q b))) =
            fun q => ttnSubRootWeight h base (by omega) yL q *
              ttnSubRootWeight h (base + 2 ^ h) (by omega) yR q := by
          funext q; rw [hL_fac_fn yL, hR_fac_fn yR]; ring
        rw [hfac]
        have hR_ev : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
              (fun q => ttnSubRootWeight h base (by omega) yL q *
                ttnSubRootWeight h (base + 2 ^ h) (by omega) yR q) =
            fun q => (∑ uR, ttnTreeExpectCoeffs h yR uR *
                ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR q) *
              ttnSubRootWeight h base (by omega) yL q := by
          funext q
          rw [ttnSubExpectOp_factor_outside h (base + 2 ^ h) (by omega) _ _ (houtL_of_R yL) q,
            ttnSubExpectOp_expand h (base + 2 ^ h) (by omega) yR q, mul_comm]
        rw [hR_ev,
          ttnSubDerivOp_factor_outside h base pbase (by omega) (by omega) j _ _
            (houtR_of_L _) p,
          ih base pbase (by omega) (by omega) j ⟨hj.1, hL⟩ yL p, mul_comm]
      fin_cases x
      · rw [heval_dL 0 0]
        have h0sum : (∑ uL, ttnTreeDerivCoeffs h ⟨j.1 - pbase, by omega⟩ 0 uL *
            ttnSubTupleWeight h base (by omega) uL p) = 0 :=
          Finset.sum_eq_zero fun uL _ => by rw [hderiv0, zero_mul]
        rw [h0sum, zero_mul]
        symm; refine Finset.sum_eq_zero fun uL _ => Finset.sum_eq_zero fun uR _ => ?_
        rw [ttnTreeDerivCoeffs_succ]; simp only [iff_true_intro hL', ↓reduceDIte, zero_mul]
      · have hlin : (fun q => (restL q * restR q) *
              ((1 / 2 : ℝ) * (ttnVecWeight 0 (q a) + ttnVecWeight 1 (q a)) *
                ttnVecWeight 1 (q b))) =
            fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
              ((restL q * restR q) *
                (ttnVecWeight (if k = 0 then 0 else 1) (q a) * ttnVecWeight 1 (q b))) := by
          funext q; simp only [Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]; ring
        rw [hlin]
        have hR_lin : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
              (fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
                ((restL q * restR q) *
                  (ttnVecWeight (if k = 0 then 0 else 1) (q a) * ttnVecWeight 1 (q b)))) =
            fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
              ttnSubExpectOp n h (base + 2 ^ h) (by omega)
                (fun r => (restL r * restR r) *
                  (ttnVecWeight (if k = 0 then 0 else 1) (r a) * ttnVecWeight 1 (r b))) q :=
          funext fun q => ttnSubExpectOp_linear h (base + 2 ^ h) (by omega) Finset.univ _ _ q
        rw [hR_lin, ttnSubDerivOp_linear h base pbase (by omega) (by omega) j Finset.univ _ _ p,
          Fin.sum_univ_two]
        simp only [↓reduceIte, Fin.reduceEq, heval_dL 0 1, heval_dL 1 1]
        have h0sum : (∑ uL, ttnTreeDerivCoeffs h ⟨j.1 - pbase, by omega⟩ 0 uL *
            ttnSubTupleWeight h base (by omega) uL p) = 0 :=
          Finset.sum_eq_zero fun uL _ => by rw [hderiv0, zero_mul]
        rw [h0sum, zero_mul, mul_zero, zero_add, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun uL _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun uR _ => ?_
        rw [hrhs_sp, ttnTreeDerivCoeffs_succ]
        simp only [iff_true_intro hL', ↓reduceDIte, hsplit_symm]; ring
      · rw [heval_dL 1 2, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun uL _ => Finset.sum_congr rfl fun uR _ => ?_
        rw [hrhs_sp, ttnTreeDerivCoeffs_succ]
        simp only [iff_true_intro hL', ↓reduceDIte, hsplit_symm]; ring
    · by_cases hR : j.1 < pbase + (2 ^ (h + 2) - 2)
      · have hL' : ¬(j.1 - pbase < 2 ^ (h + 1) - 1) := by omega
        have hR' : j.1 - pbase < 2 ^ (h + 2) - 2 := by omega
        simp only [iff_false_intro hL, iff_true_intro hR, ↓reduceIte]
        rw [← ttnSubExpectOp_absorb_root h base (by omega),
          ← ttnSubDerivOp_comm_diagAvgRot h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
            (by omega) (by omega) j a ha_out_R,
          ← ttnSubDerivOp_absorb_root h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
            (by omega) (by omega) j, hb_eq, havg_ab_comm, hroot_fac]
        rw [hpull_mul _ (Or.inr (Or.inl rfl)), hpull_mul _ (Or.inr (Or.inr (Or.inr rfl))),
          hpull_mul _ (Or.inr (Or.inl rfl)), hpull_mul _ (Or.inl rfl)]
        have hblk := fun q => ttnBlock_avg_eq a b hab x q
        simp_rw [hblk]
        have h2p2 : 2 ^ (h + 2) - 2 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) := by
          have := two_pow_sub_one_pos (h + 1); omega
        have hposR_eq : (⟨j.1 - (pbase + (2 ^ (h + 1) - 1)), by omega⟩ : Fin (2 ^ (h + 1) - 1)) =
            ⟨j.1 - pbase - (2 ^ (h + 1) - 1), by omega⟩ :=
          Fin.ext (Nat.sub_add_eq j.1 pbase (2 ^ (h + 1) - 1))
        have heval_dR : ∀ (yL yR : Fin 3),
            ttnSubExpectOp n h base (by omega)
              (ttnSubDerivOp n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
                (by omega) (by omega) j
                (fun q => (restL q * restR q) *
                  (ttnVecWeight yL (q a) * ttnVecWeight yR (q b)))) p =
            (∑ uL, ttnTreeExpectCoeffs h yL uL * ttnSubTupleWeight h base (by omega) uL p) *
            (∑ uR, ttnTreeDerivCoeffs h ⟨j.1 - pbase - (2 ^ (h + 1) - 1), by omega⟩ yR uR *
                ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR p) := by
          intro yL yR
          have hfac : (fun q => (restL q * restR q) *
                (ttnVecWeight yL (q a) * ttnVecWeight yR (q b))) =
              fun q => ttnSubRootWeight h base (by omega) yL q *
                ttnSubRootWeight h (base + 2 ^ h) (by omega) yR q := by
            funext q; rw [hL_fac_fn yL, hR_fac_fn yR]; ring
          rw [hfac]
          have hR_ev : ttnSubDerivOp n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
                (by omega) (by omega) j
                (fun q => ttnSubRootWeight h base (by omega) yL q *
                  ttnSubRootWeight h (base + 2 ^ h) (by omega) yR q) =
              fun q => (∑ uR, ttnTreeDerivCoeffs h ⟨j.1 - pbase - (2 ^ (h + 1) - 1), by omega⟩
                  yR uR * ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR q) *
                ttnSubRootWeight h base (by omega) yL q := by
            funext q
            rw [ttnSubDerivOp_factor_outside h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
                (by omega) (by omega) j _ _ (houtL_of_R yL) q,
              ih (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega) j
                ⟨by omega, by omega⟩ yR q, hposR_eq, mul_comm]
          rw [hR_ev, ttnSubExpectOp_factor_outside h base (by omega) _ _ (houtR_of_L _) p,
            ttnSubExpectOp_expand h base (by omega) yL p, mul_comm]
        fin_cases x
        · rw [heval_dR 0 0]
          have h0sum : (∑ uR, ttnTreeDerivCoeffs h ⟨j.1 - pbase - (2 ^ (h + 1) - 1), by omega⟩
              0 uR * ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR p) = 0 :=
            Finset.sum_eq_zero fun uR _ => by rw [hderiv0, zero_mul]
          rw [h0sum, mul_zero]
          symm; refine Finset.sum_eq_zero fun uL _ => Finset.sum_eq_zero fun uR _ => ?_
          rw [ttnTreeDerivCoeffs_succ]; simp only [iff_false_intro hL', iff_true_intro hR',
            ↓reduceDIte,
            zero_mul]
        · have hlin : (fun q => (restL q * restR q) *
                ((1 / 2 : ℝ) * (ttnVecWeight 0 (q a) + ttnVecWeight 1 (q a)) *
                  ttnVecWeight 1 (q b))) =
              fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
                ((restL q * restR q) *
                  (ttnVecWeight (if k = 0 then 0 else 1) (q a) * ttnVecWeight 1 (q b))) := by
            funext q; simp only [Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]; ring
          rw [hlin]
          have hR_lin : ttnSubDerivOp n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
                (by omega) (by omega) j
                (fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
                  ((restL q * restR q) *
                    (ttnVecWeight (if k = 0 then 0 else 1) (q a) * ttnVecWeight 1 (q b)))) =
              fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
                ttnSubDerivOp n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
                  (by omega) (by omega) j
                  (fun r => (restL r * restR r) *
                    (ttnVecWeight (if k = 0 then 0 else 1) (r a) * ttnVecWeight 1 (r b))) q :=
            funext fun q => ttnSubDerivOp_linear h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
              (by omega) (by omega) j Finset.univ _ _ q
          rw [hR_lin, ttnSubExpectOp_linear h base (by omega) Finset.univ _ _ p, Fin.sum_univ_two]
          simp only [↓reduceIte, Fin.reduceEq, heval_dR 0 1, heval_dR 1 1]
          rw [← mul_add, ← add_mul, ← Finset.sum_add_distrib, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun uL _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun uR _ => ?_
          rw [hrhs_sp, ttnTreeDerivCoeffs_succ]
          simp only [iff_false_intro hL', iff_true_intro hR', ↓reduceDIte, hsplit_symm]; ring
        · rw [heval_dR 1 2, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun uL _ => Finset.sum_congr rfl fun uR _ => ?_
          rw [hrhs_sp, ttnTreeDerivCoeffs_succ]
          simp only [iff_false_intro hL', iff_true_intro hR', ↓reduceDIte, hsplit_symm]; ring
      · have hL' : ¬(j.1 - pbase < 2 ^ (h + 1) - 1) := by omega
        have hR' : ¬(j.1 - pbase < 2 ^ (h + 2) - 2) := by omega
        simp only [iff_false_intro hL, iff_false_intro hR, ↓reduceIte]
        rw [← ttnSubExpectOp_absorb_root h base (by omega),
          ← ttnSubExpectOp_comm_diagAvgRot h (base + 2 ^ h) (by omega) a ha_out_R,
          ← ttnSubExpectOp_absorb_root h (base + 2 ^ h) (by omega), hb_eq, havg_ab_comm, hroot_fac]
        rw [hpull_mul _ (Or.inr (Or.inr (Or.inl rfl))), hpull_mul _ (Or.inr (Or.inr (Or.inr rfl))),
          hpull_mul _ (Or.inr (Or.inl rfl)), hpull_mul _ (Or.inl rfl)]
        have hblk := fun q => ttnBlock_deriv_eq a b hab x q
        simp_rw [hblk]
        have heval_EE : ∀ (yL yR : Fin 3),
            ttnSubExpectOp n h base (by omega)
              (ttnSubExpectOp n h (base + 2 ^ h) (by omega)
                (fun q => (restL q * restR q) *
                  (ttnVecWeight yL (q a) * ttnVecWeight yR (q b)))) p =
            (∑ uL, ttnTreeExpectCoeffs h yL uL * ttnSubTupleWeight h base (by omega) uL p) *
            (∑ uR, ttnTreeExpectCoeffs h yR uR *
                ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR p) := by
          intro yL yR
          have hfac : (fun q => (restL q * restR q) *
                (ttnVecWeight yL (q a) * ttnVecWeight yR (q b))) =
              fun q => ttnSubRootWeight h base (by omega) yL q *
                ttnSubRootWeight h (base + 2 ^ h) (by omega) yR q := by
            funext q; rw [hL_fac_fn yL, hR_fac_fn yR]; ring
          rw [hfac]
          have hR_ev : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
                (fun q => ttnSubRootWeight h base (by omega) yL q *
                  ttnSubRootWeight h (base + 2 ^ h) (by omega) yR q) =
              fun q => (∑ uR, ttnTreeExpectCoeffs h yR uR *
                  ttnSubTupleWeight h (base + 2 ^ h) (by omega) uR q) *
                ttnSubRootWeight h base (by omega) yL q := by
            funext q
            rw [ttnSubExpectOp_factor_outside h (base + 2 ^ h) (by omega) _ _ (houtL_of_R yL) q,
              ttnSubExpectOp_expand h (base + 2 ^ h) (by omega) yR q, mul_comm]
          rw [hR_ev, ttnSubExpectOp_factor_outside h base (by omega) _ _ (houtR_of_L _) p,
            ttnSubExpectOp_expand h base (by omega) yL p, mul_comm]
        have hzero_op : ttnSubExpectOp n h base (by omega)
            (ttnSubExpectOp n h (base + 2 ^ h) (by omega) (fun _ => (0 : ℝ))) p = 0 := by
          have hz1 : (fun _ : Fin n → Fin 4 => (0 : ℝ)) = fun _ => (0 : ℝ) * (1 : ℝ) := by
            funext _; ring
          have hz_mid : ttnSubExpectOp n h (base + 2 ^ h) (by omega) (fun _ => (0 : ℝ)) =
              fun _ => (0 : ℝ) := by
            funext q
            rw [hz1, ttnSubExpectOp_factor_outside h (base + 2 ^ h) (by omega) (fun _ => 0) _
              (fun _ _ _ => rfl) q, zero_mul]
          rw [hz_mid, hz1, ttnSubExpectOp_factor_outside h base (by omega) (fun _ => 0) _
            (fun _ _ _ => rfl) p, zero_mul]
        fin_cases x
        · simp only [Fin.zero_eta, Fin.reduceEq, ↓reduceIte, mul_zero, hzero_op]
          symm; refine Finset.sum_eq_zero fun uL _ => Finset.sum_eq_zero fun uR _ => ?_
          rw [ttnTreeDerivCoeffs_succ]; simp only [iff_false_intro hL', iff_false_intro hR',
            ↓reduceDIte,
            zero_mul]
        · simp only [Fin.mk_one, ↓reduceIte]
          have hlin : (fun q => (restL q * restR q) *
                ((1 / 2 : ℝ) * (ttnVecWeight 0 (q a) + ttnVecWeight 1 (q a)) *
                  ttnVecWeight 1 (q b))) =
              fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
                ((restL q * restR q) *
                  (ttnVecWeight (if k = 0 then 0 else 1) (q a) * ttnVecWeight 1 (q b))) := by
            funext q; simp only [Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte]; ring
          rw [hlin]
          have hR_lin : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
                (fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
                  ((restL q * restR q) *
                    (ttnVecWeight (if k = 0 then 0 else 1) (q a) * ttnVecWeight 1 (q b)))) =
              fun q => ∑ k : Fin 2, (1 / 2 : ℝ) *
                ttnSubExpectOp n h (base + 2 ^ h) (by omega)
                  (fun r => (restL r * restR r) *
                    (ttnVecWeight (if k = 0 then 0 else 1) (r a) * ttnVecWeight 1 (r b))) q :=
            funext fun q => ttnSubExpectOp_linear h (base + 2 ^ h) (by omega) Finset.univ _ _ q
          rw [hR_lin, ttnSubExpectOp_linear h base (by omega) Finset.univ _ _ p, Fin.sum_univ_two]
          simp only [↓reduceIte, Fin.reduceEq, heval_EE 0 1, heval_EE 1 1]
          rw [← mul_add, ← add_mul, ← Finset.sum_add_distrib, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun uL _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun uR _ => ?_
          rw [hrhs_sp, ttnTreeDerivCoeffs_succ]
          simp only [iff_false_intro hL', iff_false_intro hR', ↓reduceDIte, hsplit_symm]; ring
        · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_zero, hzero_op]
          symm; refine Finset.sum_eq_zero fun uL _ => Finset.sum_eq_zero fun uR _ => ?_
          rw [ttnTreeDerivCoeffs_succ]; simp only [iff_false_intro hL', iff_false_intro hR',
            ↓reduceDIte,
            zero_mul]


end Papers.arxiv_2102_01828

end
