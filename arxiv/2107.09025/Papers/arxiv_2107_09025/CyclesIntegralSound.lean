module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.DegreeBounds
public import Papers.arxiv_2107_09025.CyclesIntegralEngine

import TauCeti.Data.Nat.BitIndices
import Mathlib.Tactic.Linarith

/-!
# Soundness Proof for the Bidirectional Integral $C_{12}$ Search Engine

Formal proof that any `0`-isolated integral sum labeling `L` of `SimpleGraph.cycleGraph 12` with
`L.min' = -z` and `L.max' = r - z` (`1 ≤ z < r`) satisfies `cycle12CheckR r z = true`
(`cycle12CheckR_true_of_labeling`).
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

open Finset

private lemma nadd_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nsub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nmul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

private lemma cycle12Nle_def (a b : ℕ) : cycle12Nle a b = Nat.ble a b := rfl
private lemma cycle12Nlt_def (a b : ℕ) : cycle12Nlt a b = Nat.ble (Nat.add a 1) b := rfl
private lemma cycle12HasBit_def (m u : ℕ) :
    cycle12HasBit m u = Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 u)) 2) 1 := rfl

private lemma cycle12Nle_eq (a b : ℕ) : cycle12Nle a b = decide (a ≤ b) :=
  Bool.eq_iff_iff.mpr (by rw [cycle12Nle_def, Nat.ble_eq, decide_eq_true_eq])

private lemma cycle12Nlt_eq (a b : ℕ) : cycle12Nlt a b = decide (a < b) :=
  Bool.eq_iff_iff.mpr (by
    rw [cycle12Nlt_def, Nat.ble_eq, decide_eq_true_eq, nadd_eq]; omega)

private lemma nbeq_eq (a b : ℕ) : Nat.beq a b = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq, decide_eq_true_eq])

private lemma cycle12HasBit_eq_testBit (m u : ℕ) : cycle12HasBit m u = m.testBit u := by
  rw [cycle12HasBit_def, Nat.testBit_eq_decide_div_mod_eq]
  change Nat.beq (m / 2 ^ u % 2) 1 = decide (m / 2 ^ u % 2 = 1)
  rw [nbeq_eq]

private lemma cycle12HasBit_sum_two_pow (s : Finset ℕ) (u : ℕ) :
    cycle12HasBit (∑ j ∈ s, 2 ^ j) u = true ↔ u ∈ s := by
  rw [cycle12HasBit_eq_testBit, Nat.testBit_sum_two_pow, decide_eq_true_eq]

private lemma cycle12AnyNat_nil (f : ℕ → Bool) : cycle12AnyNat f [] = false := rfl
private lemma cycle12AnyNat_cons (f : ℕ → Bool) (w : ℕ) (ws : List ℕ) :
    cycle12AnyNat f (w :: ws) = match f w with | true => true | false => cycle12AnyNat f ws :=
  rfl

private lemma cycle12AnyNat_eq_true (f : ℕ → Bool) :
    ∀ xs : List ℕ, cycle12AnyNat f xs = true ↔ ∃ w ∈ xs, f w = true
  | [] => by simp [cycle12AnyNat_nil]
  | w :: ws => by
    rw [cycle12AnyNat_cons]
    cases hw : f w
    · simp [cycle12AnyNat_eq_true f ws, hw]
    · exact ⟨fun _ ↦ ⟨w, List.mem_cons_self, hw⟩, fun _ ↦ rfl⟩

private lemma cycle12AddVertGo_nil (z x m degX : ℕ) :
    cycle12AddVertGo z x m [] [] degX =
      match cycle12Nle degX 2 with | true => some ([], degX) | false => none := rfl

private lemma cycle12AddVertGo_cons (z x m y : ℕ) (ys : List ℕ) (d : ℕ) (ds : List ℕ)
    (degX : ℕ) :
    cycle12AddVertGo z x m (y :: ys) (d :: ds) degX =
      let xy := Nat.add x y
      let e1 := match cycle12Nle z xy with
        | true => cycle12HasBit m (Nat.sub xy z)
        | false => false
      let degX2 := match e1 with | true => Nat.add degX 1 | false => degX
      match cycle12Nlt 2 degX2 with
      | true => none
      | false =>
        let d1 := match e1 with | true => Nat.add d 1 | false => d
        match cycle12Nlt 2 d1 with
        | true => none
        | false =>
          let xz := Nat.add x z
          let e2 := match cycle12Nle y xz with
            | true => match Nat.beq (Nat.add y y) xz with
              | true => false
              | false => cycle12HasBit m (Nat.sub xz y)
            | false => false
          let dy := match e2 with | true => Nat.add d1 1 | false => d1
          match cycle12Nlt 2 dy with
          | true => none
          | false =>
            match cycle12AddVertGo z x m ys ds degX2 with
            | none => none
            | some (ds2, finDegX) => some (dy :: ds2, finDegX) := rfl

private lemma cycle12AddVert_def (z x m : ℕ) (xs degs : List ℕ) (len : ℕ) :
    cycle12AddVert z x m xs degs len =
      match cycle12HasBit m x with
      | true => some (m, xs, degs, len)
      | false => match cycle12Nle 12 len with
        | true => none
        | false => match cycle12AddVertGo z x m xs degs 0 with
          | none => none
          | some (ndegs, degX) =>
            some (Nat.add m (Nat.pow 2 x), x :: xs, degX :: ndegs, Nat.add len 1) := rfl

private lemma cycle12AddList_cons (z x : ℕ) (zs : List ℕ) (m : ℕ) (xs degs : List ℕ)
    (len : ℕ) :
    cycle12AddList z (x :: zs) m xs degs len =
      match cycle12AddVert z x m xs degs len with
      | none => none
      | some (m1, xs1, degs1, len1) => cycle12AddList z zs m1 xs1 degs1 len1 := rfl

private lemma cycle12Walk_zero (r z rz z2 prev last vis m : ℕ) (xs degs : List ℕ) (len : ℕ) :
    cycle12Walk r z rz z2 0 prev last vis m xs degs len =
      let sm := Nat.add prev last
      match cycle12Nle z sm, cycle12Nle sm rz, Nat.beq sm z2 with
      | true, true, false => (cycle12AddVert z (Nat.sub sm z) m xs degs len).isSome
      | _, _, _ => false := rfl

private lemma cycle12Walk_succ (r z rz z2 rem prev last vis m : ℕ) (xs degs : List ℕ)
    (len : ℕ) :
    cycle12Walk r z rz z2 (rem + 1) prev last vis m xs degs len =
      match Nat.beq len 12, Nat.beq (cycle12GetDeg xs degs prev) 2 with
      | true, _ =>
        cycle12AnyNat (fun w ↦
          let pw := Nat.add prev w
          match cycle12HasBit vis w, cycle12Nle z pw, cycle12Nle pw rz with
          | false, true, true =>
            match cycle12HasBit m (Nat.sub pw z) with
            | true =>
              cycle12Walk r z rz z2 rem w last (Nat.add vis (Nat.pow 2 w)) m xs degs len
            | false => false
          | _, _, _ => false) xs
      | false, true =>
        cycle12AnyNat (fun w ↦
          let pw := Nat.add prev w
          match cycle12HasBit vis w, cycle12Nle z pw, cycle12Nle pw rz with
          | false, true, true =>
            match cycle12HasBit m (Nat.sub pw z) with
            | true =>
              cycle12Walk r z rz z2 rem w last (Nat.add vis (Nat.pow 2 w)) m xs degs len
            | false => false
          | _, _, _ => false) xs
      | false, false =>
        match Nat.beq (cycle12GetDeg xs degs last) 2 with
        | true =>
          cycle12AnyNat (fun w ↦
            let lw := Nat.add last w
            match cycle12HasBit vis w, cycle12Nle z lw, cycle12Nle lw rz with
            | false, true, true =>
              match cycle12HasBit m (Nat.sub lw z) with
              | true =>
                cycle12Walk r z rz z2 rem prev w (Nat.add vis (Nat.pow 2 w)) m xs degs len
              | false => false
            | _, _, _ => false) xs
        | false =>
          let lo1 := match cycle12Nlt z (Nat.add prev 1) with
            | true => 1
            | false => Nat.sub z prev
          let hi1 := match cycle12Nle r (Nat.sub rz prev) with
            | true => r
            | false => Nat.sub rz prev
          let lo2 := match cycle12Nlt z (Nat.add last 1) with
            | true => 1
            | false => Nat.sub z last
          let hi2 := match cycle12Nle r (Nat.sub rz last) with
            | true => r
            | false => Nat.sub rz last
          let pick2 := cycle12Nlt (Nat.sub hi2 lo2) (Nat.sub hi1 lo1)
          let a := match pick2 with | true => last | false => prev
          let b := match pick2 with | true => prev | false => last
          let lo := match pick2 with | true => lo2 | false => lo1
          let hi := match pick2 with | true => hi2 | false => hi1
          match cycle12Nlt hi lo with
          | true => false
          | false => anyInRange lo (fun w ↦
            match Nat.beq w z, Nat.beq (Nat.add a w) z2, cycle12HasBit vis w with
            | false, false, false =>
              let e := Nat.sub (Nat.add a w) z
              let hw := cycle12HasBit m w
              let he := cycle12HasBit m e
              match hw, he with
              | true, true =>
                cycle12Walk r z rz z2 rem w b (Nat.add vis (Nat.pow 2 w)) m xs degs len
              | false, false =>
                match cycle12Nle 11 len with
                | true => false
                | false =>
                  match cycle12AddVert z w m xs degs len with
                  | none => false
                  | some (m1, xs1, degs1, len1) =>
                    match cycle12AddVert z e m1 xs1 degs1 len1 with
                    | none => false
                    | some (m2, xs2, degs2, len2) =>
                      cycle12Walk r z rz z2 rem w b (Nat.add vis (Nat.pow 2 w)) m2 xs2 degs2 len2
              | _, _ =>
                match cycle12Nle 12 len with
                | true => false
                | false =>
                  match cycle12AddVert z w m xs degs len with
                  | none => false
                  | some (m1, xs1, degs1, len1) =>
                    match cycle12AddVert z e m1 xs1 degs1 len1 with
                    | none => false
                    | some (m2, xs2, degs2, len2) =>
                      cycle12Walk r z rz z2 rem w b (Nat.add vis (Nat.pow 2 w)) m2 xs2 degs2 len2
            | _, _, _ => false) (Nat.sub (Nat.add hi 1) lo) := rfl

private lemma cycle12CheckV1_def (r z v1 : ℕ) :
    cycle12CheckV1 r z v1 =
      let rz := Nat.add r z
      let z2 := Nat.mul 2 z
      anyInRange (Nat.add v1 1) (fun v11 ↦
        match cycle12AddList z [Nat.sub v11 z, Nat.sub v1 z, r, v11, v1, 0] 0 [] [] 0 with
        | none => false
        | some (m0, xs0, degs0, len0) =>
          cycle12Walk r z rz z2 9 v1 v11
            (Nat.add 1 (Nat.add (Nat.pow 2 v1) (Nat.pow 2 v11))) m0 xs0 degs0 len0)
        (Nat.sub r v1) := rfl

private lemma cycle12CheckR_def (r z : ℕ) :
    cycle12CheckR r z = anyInRange (Nat.add z 1) (cycle12CheckV1 r z) (Nat.sub r z) := rfl

private def degInInt12 (z : ℕ) (xs : List ℕ) (u : ℕ) : ℕ :=
  (xs.filter (fun w ↦ w != u && decide (z ≤ u + w) && decide (u + w - z ∈ xs))).length

private lemma length_filter_disjoint_or12 {α : Type*} (l : List α) (p q : α → Bool)
    (hdisj : ∀ a ∈ l, ¬ (p a = true ∧ q a = true)) :
    (l.filter (fun a ↦ p a || q a)).length =
      (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hdisj' : ∀ b ∈ l, ¬ (p b = true ∧ q b = true) := fun b hb ↦ hdisj b (by simp [hb])
    have ih' := ih hdisj'
    have ha := hdisj a (by simp)
    cases hp : p a <;> cases hq : q a
    · simp [hp, hq, ih']
    · simp [hp, hq, ih']; omega
    · simp [hp, hq, ih']; omega
    · exact absurd ⟨hp, hq⟩ ha

private lemma degInInt12_le_two {z : ℕ} {M : Finset ℕ} {xs : List ℕ} {u : ℕ}
    (hnd : xs.Nodup) (hsub : ∀ v ∈ xs, v ∈ M) (hu : u ∈ M)
    (hdeg : ∀ v ∈ M, (M.filter (fun w ↦ w ≠ v ∧ z ≤ v + w ∧ v + w - z ∈ M)).card ≤ 2) :
    degInInt12 z xs u ≤ 2 := by
  dsimp [degInInt12]
  let f := xs.filter (fun w ↦ w != u && decide (z ≤ u + w) && decide (u + w - z ∈ xs))
  have hf_nd : f.Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hf_nd]
  refine (card_le_card fun w hw ↦ ?_).trans (hdeg u hu)
  rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq, decide_eq_true_eq] at hw
  exact mem_filter.mpr ⟨hsub w hw.1, hw.2.1.1, hw.2.1.2, hsub _ hw.2.2⟩

private lemma cycle12GetDeg_cons (x : ℕ) (xs : List ℕ) (d : ℕ) (ds : List ℕ) (u : ℕ) :
    cycle12GetDeg (x :: xs) (d :: ds) u =
      match Nat.beq x u with | true => d | false => cycle12GetDeg xs ds u := rfl

private lemma cycle12GetDeg_eq {z : ℕ} {xs : List ℕ} :
    ∀ {ys degs : List ℕ} {u : ℕ}, degs = ys.map (degInInt12 z xs) → u ∈ ys →
      cycle12GetDeg ys degs u = degInInt12 z xs u
  | [], _, _, _, hu => by simp at hu
  | _ :: _, [], _, hdegs, _ => by simp at hdegs
  | x :: ys, d :: ds, u, hdegs, hu => by
    simp only [List.map_cons, List.cons.injEq] at hdegs
    rw [cycle12GetDeg_cons, nbeq_eq]
    by_cases hxu : x = u
    · subst hxu; simp [hdegs.1]
    · simp only [decide_eq_false hxu]
      exact cycle12GetDeg_eq hdegs.2 ((List.mem_cons.mp hu).resolve_left (Ne.symm hxu))

private lemma degInInt12_cons_self {z x : ℕ} {M : Finset ℕ} {xs : List ℕ}
    (hzM : z ∉ M) (hx : x ∉ xs) (hsub : ∀ v ∈ xs, v ∈ M) :
    degInInt12 z (x :: xs) x =
      (xs.filter (fun y ↦ decide (z ≤ x + y) && decide (x + y - z ∈ xs))).length := by
  dsimp [degInInt12]; rw [List.filter_cons]; simp only [bne_self_eq_false, Bool.false_and]
  congr 1; refine List.filter_congr fun y hy ↦ ?_
  have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
  have hyz : y ≠ z := fun h ↦ hzM (h ▸ hsub y hy)
  by_cases hzle : z ≤ x + y
  · have hsum : x + y - z ≠ x := by omega
    simp [hyx, hzle, List.mem_cons, hsum]
  · simp [hzle]

private lemma degInInt12_cons_ne {z x y : ℕ} {M : Finset ℕ} {xs : List ℕ}
    (hzM : z ∉ M) (hnd : xs.Nodup) (hx : x ∉ xs) (hy : y ∈ xs) (hsub : ∀ v ∈ xs, v ∈ M) :
    degInInt12 z (x :: xs) y = degInInt12 z xs y +
      (if decide (z ≤ x + y) && decide (x + y - z ∈ xs) then 1 else 0) +
      (if decide (y ≤ x + z) && decide (y + y ≠ x + z) &&
        decide (x + z - y ∈ xs) then 1 else 0) := by
  have hyx : x ≠ y := fun h ↦ hx (h ▸ hy)
  have hyz : y ≠ z := fun h ↦ hzM (h ▸ hsub y hy)
  dsimp [degInInt12]; rw [List.filter_cons]
  have hhead : (x != y && decide (z ≤ y + x) && decide (y + x - z ∈ x :: xs)) =
      (decide (z ≤ x + y) && decide (x + y - z ∈ xs)) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      List.mem_cons, hyx, ne_eq, not_false_eq_true, true_and]
    refine ⟨fun ⟨hzle, hmem⟩ ↦ ?_, fun ⟨hzle, hmem⟩ ↦ ⟨by omega, Or.inr (by rwa [add_comm])⟩⟩
    have hzx : y + x - z ≠ x := by omega
    rw [add_comm] at hmem
    exact ⟨by omega, hmem.resolve_left (by omega)⟩
  have htail_eq :
      xs.filter (fun w ↦ w != y && decide (z ≤ y + w) && decide (y + w - z ∈ x :: xs)) =
      xs.filter (fun w ↦
        (w != y && decide (z ≤ y + w) && decide (y + w - z ∈ xs)) ||
        (w != y && decide (z ≤ y + w) && decide (y + w - z = x))) := by
    refine List.filter_congr fun w _ ↦ ?_
    simp only [List.mem_cons]
    cases (w != y && decide (z ≤ y + w))
    · simp
    · simp [Bool.or_comm]
  have hdisj : ∀ w ∈ xs,
      ¬ ((w != y && decide (z ≤ y + w) && decide (y + w - z ∈ xs)) = true ∧
         (w != y && decide (z ≤ y + w) && decide (y + w - z = x)) = true) := by
    intro w _ ⟨h1, h2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    exact hx (h2.2 ▸ h1.2)
  have hsplit := length_filter_disjoint_or12 xs
    (fun w ↦ w != y && decide (z ≤ y + w) && decide (y + w - z ∈ xs))
    (fun w ↦ w != y && decide (z ≤ y + w) && decide (y + w - z = x)) hdisj
  have hlen2 : (xs.filter (fun w ↦ w != y && decide (z ≤ y + w) && decide (y + w - z = x))).length =
      if decide (y ≤ x + z) && decide (y + y ≠ x + z) && decide (x + z - y ∈ xs) then 1 else 0 := by
    cases hcb : (decide (y ≤ x + z) && decide (y + y ≠ x + z) && decide (x + z - y ∈ xs))
    · rw [show (if false = true then 1 else 0) = 0 from rfl,
        List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro w hw hfw
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hcb
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hfw
      rcases hcb with (h1 | h2) | h3
      · omega
      · exact h2 (by omega)
      · exact h3 (by convert hw using 1; omega)
    · rw [show (if true = true then 1 else 0) = 1 from rfl]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb
      let f := xs.filter (fun w ↦ w != y && decide (z ≤ y + w) && decide (y + w - z = x))
      have hf_eq : f.toFinset = {x + z - y} := by
        ext w; simp only [f, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
          decide_eq_true_eq, mem_singleton]
        refine ⟨fun ⟨_, h⟩ ↦ by omega, fun hw ↦ ?_⟩
        subst hw; exact ⟨hcb.2, ⟨by omega, by omega⟩, by omega⟩
      rw [← List.toFinset_card_of_nodup (hnd.filter _), hf_eq, card_singleton]
  cases hhd : (x != y && decide (z ≤ y + x) && decide (y + x - z ∈ x :: xs))
  · simp only [Bool.false_eq_true, ↓reduceIte, htail_eq, hsplit, hlen2,
      show (decide (z ≤ x + y) && decide (x + y - z ∈ xs)) = false from hhead ▸ hhd,
      ↓reduceIte, add_zero, ne_eq]
  · simp only [↓reduceIte, List.length_cons, htail_eq, hsplit, hlen2,
      show (decide (z ≤ x + y) && decide (x + y - z ∈ xs)) = true from hhead ▸ hhd,
      ↓reduceIte, ne_eq]
    omega

private lemma cycle12AddVertGo_cons_eq {z x m y d degX : ℕ} {ys ds : List ℕ}
    {b1 b2 : Bool} {ys' : List ℕ} {degX' : ℕ}
    (hb1 : (cycle12Nle z (x + y) && cycle12HasBit m (x + y - z)) = b1)
    (hb2 : (cycle12Nle y (x + z) && !Nat.beq (y + y) (x + z) &&
      cycle12HasBit m (x + z - y)) = b2)
    (hdegX : cond b1 (degX + 1) degX ≤ 2)
    (hd1 : cond b1 (d + 1) d ≤ 2)
    (hdy : cond b2 (cond b1 (d + 1) d + 1) (cond b1 (d + 1) d) ≤ 2)
    (ih : cycle12AddVertGo z x m ys ds (cond b1 (degX + 1) degX) = some (ys', degX')) :
    cycle12AddVertGo z x m (y :: ys) (d :: ds) degX =
      some (cond b2 (cond b1 (d + 1) d + 1) (cond b1 (d + 1) d) :: ys', degX') := by
  have hlt : ∀ k, k ≤ 2 → cycle12Nlt 2 k = false := fun k hk ↦ by
    rw [cycle12Nlt_eq]; exact decide_eq_false (by omega)
  rw [cycle12AddVertGo_cons]
  cases b1 <;> cases b2
  all_goals
    dsimp only [cond] at hdegX hd1 hdy ih ⊢
    cases hle1 : cycle12Nle z (x + y) <;> cases hbit1 : cycle12HasBit m (x + y - z) <;>
      cases hle2 : cycle12Nle y (x + z) <;> cases heq2 : Nat.beq (y + y) (x + z) <;>
      cases hbit2 : cycle12HasBit m (x + z - y) <;>
      (rw [hle1, hbit1] at hb1; rw [hle2, heq2, hbit2] at hb2
       first
       | exact absurd hb1 (by decide)
       | exact absurd hb2 (by decide)
       | (repeat (rw [hlt _ (by omega)]; dsimp)
          rw [ih]))

private lemma cycle12AddVertGo_some {z x m : ℕ} {M : Finset ℕ} {xs : List ℕ}
    (hzM : z ∉ M) (hx : x ∉ xs) (hxM : x ∈ M) (hnd : xs.Nodup) (hsub : ∀ v ∈ xs, v ∈ M)
    (hm : m = ∑ j ∈ xs.toFinset, 2 ^ j)
    (hdeg : ∀ u ∈ M, (M.filter (fun w ↦ w ≠ u ∧ z ≤ u + w ∧ u + w - z ∈ M)).card ≤ 2) :
    ∀ ys ds degX, ys.Nodup → (∀ y ∈ ys, y ∈ xs) → ds = ys.map (degInInt12 z xs) →
      degX + (ys.filter (fun y ↦ decide (z ≤ x + y) && decide (x + y - z ∈ xs))).length =
        degInInt12 z (x :: xs) x →
      cycle12AddVertGo z x m ys ds degX =
        some (ys.map (degInInt12 z (x :: xs)), degInInt12 z (x :: xs) x)
  | [], [], degX, _, _, _, hsum => by
    have hdegX : degInInt12 z (x :: xs) x ≤ 2 :=
      degInInt12_le_two (List.nodup_cons.mpr ⟨hx, hnd⟩)
        (fun v hv ↦ by rcases List.mem_cons.mp hv with rfl | hv; exacts [hxM, hsub v hv])
        hxM hdeg
    simp only [List.filter_nil, List.length_nil, add_zero] at hsum
    rw [cycle12AddVertGo_nil, cycle12Nle_eq, decide_eq_true (hsum ▸ hdegX), hsum]; rfl
  | y :: ys, d :: ds, degX, hynd, hysub, hds, hsum => by
    have hyxs : y ∈ xs := hysub y (by simp)
    have hys_sub : ∀ v ∈ ys, v ∈ xs := fun v hv ↦ hysub v (by simp [hv])
    have hynd' : ys.Nodup := (List.nodup_cons.mp hynd).2
    have hds_cons : d = degInInt12 z xs y ∧ ds = ys.map (degInInt12 z xs) := by
      simpa [List.map_cons] using hds
    have hbit : ∀ u, cycle12HasBit m u = true ↔ u ∈ xs := fun u ↦ by
      rw [hm, cycle12HasBit_sum_two_pow, List.mem_toFinset]
    let b1 := decide (z ≤ x + y) && decide (x + y - z ∈ xs)
    let b2 := decide (y ≤ x + z) && decide (y + y ≠ x + z) && decide (x + z - y ∈ xs)
    have hb1 : (cycle12Nle z (x + y) && cycle12HasBit m (x + y - z)) = b1 := by
      rw [cycle12Nle_eq, Bool.eq_iff_iff]; simp only [b1, Bool.and_eq_true, decide_eq_true_eq, hbit]
    have hb2 : (cycle12Nle y (x + z) && !Nat.beq (y + y) (x + z) &&
        cycle12HasBit m (x + z - y)) = b2 := by
      rw [cycle12Nle_eq, nbeq_eq, Bool.eq_iff_iff]
      simp only [b2, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, ne_eq, hbit]
    have hdy_eq := (degInInt12_cons_ne hzM hnd hx hyxs hsub).symm
    have hdy_le : degInInt12 z (x :: xs) y ≤ 2 :=
      degInInt12_le_two (List.nodup_cons.mpr ⟨hx, hnd⟩)
        (fun v hv ↦ by rcases List.mem_cons.mp hv with rfl | hv; exacts [hxM, hsub v hv])
        (hsub y hyxs) hdeg
    have hdegX_tot : degInInt12 z (x :: xs) x ≤ 2 :=
      degInInt12_le_two (List.nodup_cons.mpr ⟨hx, hnd⟩)
        (fun v hv ↦ by rcases List.mem_cons.mp hv with rfl | hv; exacts [hxM, hsub v hv])
        hxM hdeg
    have hcond_ite : ∀ (b : Bool) (u : ℕ), cond b (u + 1) u = u + (if b then 1 else 0) :=
      fun b _ ↦ by cases b <;> rfl
    rw [List.filter_cons] at hsum
    have hsum' : cond b1 (degX + 1) degX +
        (ys.filter (fun y ↦ decide (z ≤ x + y) && decide (x + y - z ∈ xs))).length =
        degInInt12 z (x :: xs) x := by
      rw [hcond_ite]
      by_cases hb : (decide (z ≤ x + y) && decide (x + y - z ∈ xs)) = true
      · simp only [b1, hb, ↓reduceIte, List.length_cons] at hsum ⊢; omega
      · have hbf : (decide (z ≤ x + y) && decide (x + y - z ∈ xs)) = false :=
          Bool.eq_false_iff.mpr hb
        simp only [b1, hbf, Bool.false_eq_true, ↓reduceIte] at hsum ⊢; omega
    have ih := cycle12AddVertGo_some hzM hx hxM hnd hsub hm hdeg ys ds
      (cond b1 (degX + 1) degX) hynd' hys_sub hds_cons.2 hsum'
    have hdegX_le : cond b1 (degX + 1) degX ≤ 2 := by omega
    have hdy_val : cond b2 (cond b1 (d + 1) d + 1) (cond b1 (d + 1) d) =
        degInInt12 z (x :: xs) y := by
      rw [hcond_ite, hcond_ite, ← hdy_eq, hds_cons.1]
    have hcond_le : ∀ (b : Bool) (u : ℕ), u ≤ cond b (u + 1) u := fun b u ↦ by cases b <;> simp
    have hd1_le : cond b1 (d + 1) d ≤ 2 :=
      (hcond_le b2 _).trans (hdy_val.symm ▸ hdy_le)
    have hdy_le' : cond b2 (cond b1 (d + 1) d + 1) (cond b1 (d + 1) d) ≤ 2 := hdy_val ▸ hdy_le
    rw [cycle12AddVertGo_cons_eq hb1 hb2 hdegX_le hd1_le hdy_le' ih, List.map_cons, hdy_val]

private lemma cycle12AddVert_some {z x m : ℕ} {M : Finset ℕ} {xs degs : List ℕ} {len : ℕ}
    (hzM : z ∉ M) (hM_card : M.card = 12) (hxM : x ∈ M)
    (hnd : xs.Nodup) (hsub : ∀ v ∈ xs, v ∈ M)
    (hm : m = ∑ j ∈ xs.toFinset, 2 ^ j) (hlen : len = xs.length)
    (hdegs : degs = xs.map (degInInt12 z xs))
    (hdeg : ∀ u ∈ M, (M.filter (fun w ↦ w ≠ u ∧ z ≤ u + w ∧ u + w - z ∈ M)).card ≤ 2) :
    ∃ m' xs' degs' len', cycle12AddVert z x m xs degs len = some (m', xs', degs', len') ∧
      xs'.Nodup ∧ (∀ v ∈ xs', v ∈ M) ∧ (∀ v ∈ xs, v ∈ xs') ∧ x ∈ xs' ∧
      m' = ∑ j ∈ xs'.toFinset, 2 ^ j ∧ len' = xs'.length ∧
      degs' = xs'.map (degInInt12 z xs') := by
  rw [cycle12AddVert_def]
  by_cases hmem : x ∈ xs
  · have hb : cycle12HasBit m x = true := by
      rw [hm, cycle12HasBit_sum_two_pow, List.mem_toFinset]; exact hmem
    rw [hb]; exact ⟨m, xs, degs, len, rfl, hnd, hsub, fun _ h ↦ h, hmem, hm, hlen, hdegs⟩
  · have hb : cycle12HasBit m x = false := by
      cases h : cycle12HasBit m x
      · rfl
      · rw [hm, cycle12HasBit_sum_two_pow, List.mem_toFinset] at h; exact absurd h hmem
    have hxs_lt : xs.toFinset.card < M.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun v hv ↦ hsub v (List.mem_toFinset.mp hv),
         fun heq ↦ hmem (List.mem_toFinset.mp (heq ▸ hxM))⟩)
    have hlen_lt : len < 12 := by
      rw [hlen, ← List.toFinset_card_of_nodup hnd, ← hM_card]; exact hxs_lt
    have hcap : cycle12Nle 12 len = false := by
      rw [cycle12Nle_eq]; exact decide_eq_false (by omega)
    have hgo := cycle12AddVertGo_some hzM hmem hxM hnd hsub hm hdeg xs degs 0 hnd
      (fun _ h ↦ h) hdegs (by rw [zero_add, ← degInInt12_cons_self hzM hmem hsub])
    rw [hb, hcap, hgo]
    refine ⟨Nat.add m (Nat.pow 2 x), x :: xs,
      degInInt12 z (x :: xs) x :: xs.map (degInInt12 z (x :: xs)), Nat.add len 1, rfl,
      List.nodup_cons.mpr ⟨hmem, hnd⟩,
      fun v hv ↦ (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hxM) (hsub v),
      fun _ hv ↦ List.mem_cons_of_mem x hv, List.mem_cons_self, ?_, ?_, rfl⟩
    · rw [List.toFinset_cons, Finset.sum_insert (fun h ↦ hmem (List.mem_toFinset.mp h)), hm]
      exact Nat.add_comm _ _
    · rw [nadd_eq, hlen, List.length_cons]

private lemma cycle12AddList_some {z : ℕ} {M : Finset ℕ} :
    ∀ (zs : List ℕ) (m : ℕ) (xs degs : List ℕ) (len : ℕ),
      z ∉ M → M.card = 12 → (∀ w ∈ zs, w ∈ M) →
      xs.Nodup → (∀ w ∈ xs, w ∈ M) → m = ∑ j ∈ xs.toFinset, 2 ^ j →
      len = xs.length → degs = xs.map (degInInt12 z xs) →
      (∀ u ∈ M, (M.filter (fun w ↦ w ≠ u ∧ z ≤ u + w ∧ u + w - z ∈ M)).card ≤ 2) →
      ∃ m' xs' degs' len', cycle12AddList z zs m xs degs len = some (m', xs', degs', len') ∧
        xs'.Nodup ∧ (∀ w ∈ xs', w ∈ M) ∧ (∀ w ∈ xs, w ∈ xs') ∧ (∀ w ∈ zs, w ∈ xs') ∧
        m' = ∑ j ∈ xs'.toFinset, 2 ^ j ∧ len' = xs'.length ∧
        degs' = xs'.map (degInInt12 z xs')
  | [], m, xs, degs, len, _, _, _, hnd, hsub, hm, hlen, hdegs, _ =>
    ⟨m, xs, degs, len, rfl, hnd, hsub, fun _ h ↦ h, fun _ h ↦ by simp at h, hm, hlen, hdegs⟩
  | w :: zs, m, xs, degs, len, hzM, hM_card, hzs, hnd, hsub, hm, hlen, hdegs, hdeg => by
    obtain ⟨m1, xs1, degs1, len1, hadd1, hnd1, hsub1, hkeep1, hw1, hm1, hlen1, hdegs1⟩ :=
      cycle12AddVert_some hzM hM_card (hzs w (by simp)) hnd hsub hm hlen hdegs hdeg
    obtain ⟨m2, xs2, degs2, len2, hadd2, hnd2, hsub2, hkeep2, hzs2, hm2, hlen2, hdegs2⟩ :=
      cycle12AddList_some zs m1 xs1 degs1 len1 hzM hM_card
        (fun u hu ↦ hzs u (by simp [hu])) hnd1 hsub1 hm1 hlen1 hdegs1 hdeg
    refine ⟨m2, xs2, degs2, len2, ?_, hnd2, hsub2, fun u hu ↦ hkeep2 u (hkeep1 u hu),
      fun u hu ↦ (List.mem_cons.mp hu).elim (fun he ↦ he ▸ hkeep2 w hw1) (hzs2 u),
      hm2, hlen2, hdegs2⟩
    rw [cycle12AddList_cons, hadd1]; dsimp; rw [hadd2]

private lemma deg_two_mem_of_int12 {z : ℕ} {M : Finset ℕ}
    (hdeg : ∀ u ∈ M, (M.filter (fun w ↦ w ≠ u ∧ z ≤ u + w ∧ u + w - z ∈ M)).card ≤ 2)
    {xs : List ℕ} {cur w : ℕ} (hnd : xs.Nodup) (hsub : ∀ u ∈ xs, u ∈ M)
    (hcur : cur ∈ xs) (hwM : w ∈ M) (hne : w ≠ cur) (hzle : z ≤ cur + w)
    (hsumM : cur + w - z ∈ M) (hdeg2 : degInInt12 z xs cur = 2) :
    w ∈ xs ∧ cur + w - z ∈ xs := by
  let f := xs.filter (fun u ↦ u != cur && decide (z ≤ cur + u) && decide (cur + u - z ∈ xs))
  have hf_sub : f.toFinset ⊆ M.filter (fun u ↦ u ≠ cur ∧ z ≤ cur + u ∧ cur + u - z ∈ M) :=
    fun u hu ↦ by
      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne,
        decide_eq_true_eq, decide_eq_true_eq] at hu
      exact mem_filter.mpr ⟨hsub u hu.1, hu.2.1.1, hu.2.1.2, hsub _ hu.2.2⟩
  have hf_card : f.toFinset.card = 2 := by
    rw [List.toFinset_card_of_nodup (hnd.filter _)]; exact hdeg2
  have hf_eq : f.toFinset = M.filter (fun u ↦ u ≠ cur ∧ z ≤ cur + u ∧ cur + u - z ∈ M) :=
    eq_of_subset_of_card_le hf_sub ((hdeg cur (hsub cur hcur)).trans (by omega))
  have hmem_f : w ∈ f.toFinset := hf_eq ▸ mem_filter.mpr ⟨hwM, hne, hzle, hsumM⟩
  rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq, decide_eq_true_eq] at hmem_f
  exact ⟨hmem_f.1, hmem_f.2.2⟩

private lemma cycle12Walk_true_of_labeling {M : Finset ℕ} {r z : ℕ} {s : Fin 12 → ℕ}
    (hzM : z ∉ M) (hM_card : M.card = 12) (hs_inj : Function.Injective s)
    (hs_ne0 : ∀ i : Fin 12, i ≠ 0 → 1 ≤ s i) (hs_M : ∀ i : Fin 12, s i ∈ M)
    (hs_ub : ∀ i : Fin 12, s i ≤ r)
    (hedge_M : ∀ i : Fin 12, z ≤ s i + s (i + 1) ∧ s i + s (i + 1) ≤ r + z ∧
      s i + s (i + 1) ≠ 2 * z ∧ s i + s (i + 1) - z ∈ M)
    (hdeg : ∀ u ∈ M, (M.filter (fun w ↦ w ≠ u ∧ z ≤ u + w ∧ u + w - z ∈ M)).card ≤ 2) :
    ∀ rem t l (ht1 : 1 ≤ t) (htl : t < l) (hl11 : l ≤ 11) (hrem : t + rem + 1 = l)
      (prev last vis m : ℕ) (xs degs : List ℕ) (len : ℕ),
      ((prev = s ⟨t, by omega⟩ ∧ last = s ⟨l, by omega⟩) ∨
       (prev = s ⟨l, by omega⟩ ∧ last = s ⟨t, by omega⟩)) →
      xs.Nodup → (∀ u ∈ xs, u ∈ M) → m = ∑ j ∈ xs.toFinset, 2 ^ j →
      len = xs.length → degs = xs.map (degInInt12 z xs) →
      prev ∈ xs → last ∈ xs →
      (∃ V : Finset ℕ, vis = ∑ j ∈ V, 2 ^ j ∧
        (∀ j : Fin 12, (j.1 ≤ t ∨ l ≤ j.1) → s j ∈ V) ∧
        (∀ w ∈ V, ∃ j : Fin 12, (j.1 ≤ t ∨ l ≤ j.1) ∧ w = s j)) →
      cycle12Walk r z (Nat.add r z) (Nat.mul 2 z) rem prev last vis m xs degs len = true := by
  intro rem
  induction rem with
  | zero =>
    intro t l ht1 htl hl11 hrem prev last vis m xs degs len hpl hnd hsub hm hlen hdegs _ _ _
    have ht11 : t < 11 := by omega
    have hl_eq : (⟨t, by omega⟩ : Fin 12) + 1 = ⟨l, by omega⟩ := by
      ext; dsimp
      have : (⟨t, by omega⟩ : Fin 12) < Fin.last 11 := Fin.mk_lt_mk.mpr ht11
      rw [Fin.val_add_one_of_lt this]; dsimp; omega
    obtain ⟨h1, h2, hnz, hsmM⟩ := hedge_M ⟨t, by omega⟩
    rw [hl_eq] at h1 h2 hnz hsmM
    have hsm_eq : prev + last = s ⟨t, by omega⟩ + s ⟨l, by omega⟩ := by
      rcases hpl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact add_comm _ _
    obtain ⟨_, _, _, _, hadd, _⟩ :=
      cycle12AddVert_some hzM hM_card hsmM hnd hsub hm hlen hdegs hdeg
    rw [cycle12Walk_zero]
    simp only [cycle12Nle_eq, nbeq_eq, nadd_eq, nsub_eq, nmul_eq]
    have hb1 : decide (z ≤ prev + last) = true := decide_eq_true (by omega)
    have hb2 : decide (prev + last ≤ r + z) = true := decide_eq_true (by omega)
    have hb3 : decide (prev + last = 2 * z) = false := decide_eq_false (by omega)
    rw [hb1, hb2, hb3]
    simp [hsm_eq, hadd]
  | succ rem ih =>
    intro t l ht1 htl hl11 hrem prev last vis m xs degs len hpl hnd hsub hm hlen hdegs
      hprev_xs hlast_xs ⟨V, hvis_eq, hV_lo, hV_hi⟩
    have hfull_branch : ∀ cur other (nxt : ℕ),
        z ≤ cur + nxt → cur + nxt ≤ r + z →
        nxt ∉ V → nxt ∈ xs → cur + nxt - z ∈ xs →
        cycle12Walk r z (Nat.add r z) (Nat.mul 2 z) rem nxt other
          (Nat.add vis (Nat.pow 2 nxt)) m xs degs len = true →
        cycle12AnyNat (fun w ↦
          let pw := Nat.add cur w
          match cycle12HasBit vis w, cycle12Nle z pw, cycle12Nle pw (Nat.add r z) with
          | false, true, true =>
            match cycle12HasBit m (Nat.sub pw z) with
            | true =>
              cycle12Walk r z (Nat.add r z) (Nat.mul 2 z) rem w other
                (Nat.add vis (Nat.pow 2 w)) m xs degs len
            | false => false
          | _, _, _ => false) xs = true := by
      intro cur other nxt hz1 hz2 hnxtV hnxt_xs hsum_xs ih'
      rw [cycle12AnyNat_eq_true]
      refine ⟨nxt, hnxt_xs, ?_⟩
      have hv_f : cycle12HasBit vis nxt = false := by
        cases h : cycle12HasBit vis nxt
        · rfl
        · rw [hvis_eq, cycle12HasBit_sum_two_pow] at h; exact absurd h hnxtV
      have bz1 : cycle12Nle z (Nat.add cur nxt) = true := by
        rw [cycle12Nle_eq, nadd_eq]; exact decide_eq_true hz1
      have bz2 : cycle12Nle (Nat.add cur nxt) (Nat.add r z) = true := by
        rw [cycle12Nle_eq, nadd_eq, nadd_eq]; exact decide_eq_true hz2
      have hm_t : cycle12HasBit m (Nat.sub (Nat.add cur nxt) z) = true := by
        rw [hm, cycle12HasBit_sum_two_pow, List.mem_toFinset, nadd_eq, nsub_eq]; exact hsum_xs
      simp only [hv_f, bz1, bz2, hm_t]
      exact ih'
    have hstep_prev :
        ∃ t' l' nxt, ∃ (ht1' : 1 ≤ t') (htl' : t' < l') (hl11' : l' ≤ 11)
          (hrem' : t' + rem + 1 = l'),
          ((nxt = s ⟨t', by omega⟩ ∧ last = s ⟨l', by omega⟩) ∨
           (nxt = s ⟨l', by omega⟩ ∧ last = s ⟨t', by omega⟩)) ∧
          nxt ∈ M ∧ nxt ≠ prev ∧ 1 ≤ nxt ∧ z ≤ prev + nxt ∧ prev + nxt ≤ r + z ∧
          prev + nxt ≠ 2 * z ∧ prev + nxt - z ∈ M ∧ nxt ∉ V ∧
          (∀ j : Fin 12, (j.1 ≤ t' ∨ l' ≤ j.1) → s j ∈ insert nxt V) ∧
          (∀ w ∈ insert nxt V, ∃ j : Fin 12, (j.1 ≤ t' ∨ l' ≤ j.1) ∧ w = s j) := by
      rcases hpl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · let nxtIdx : Fin 12 := ⟨t + 1, by omega⟩
        have ht11 : t < 11 := by omega
        have hnxt_eq : (⟨t, by omega⟩ : Fin 12) + 1 = nxtIdx := by
          ext; dsimp [nxtIdx]
          have : (⟨t, by omega⟩ : Fin 12) < Fin.last 11 := Fin.mk_lt_mk.mpr ht11
          rw [Fin.val_add_one_of_lt this]
        obtain ⟨h1, h2, hnz, hsmM⟩ := hedge_M ⟨t, by omega⟩
        rw [hnxt_eq] at h1 h2 hnz hsmM
        have hne0 : nxtIdx ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp [nxtIdx] at this; omega
        have hne_prev : nxtIdx ≠ ⟨t, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [nxtIdx] at this; omega
        refine ⟨t + 1, l, s nxtIdx, by omega, by omega, hl11, by omega,
          Or.inl ⟨rfl, rfl⟩, hs_M nxtIdx, hs_inj.ne hne_prev, hs_ne0 nxtIdx hne0,
          h1, h2, hnz, hsmM, ?_, ?_, ?_⟩
        · intro hV; obtain ⟨j, hj, hjeq⟩ := hV_hi (s nxtIdx) hV
          have := congrArg Fin.val (hs_inj hjeq); dsimp [nxtIdx] at this; omega
        · intro j hj; rcases (by omega : j.1 ≤ t ∨ l ≤ j.1 ∨ j.1 = t + 1) with h0 | h0 | h0
          · exact mem_insert_of_mem (hV_lo j (Or.inl h0))
          · exact mem_insert_of_mem (hV_lo j (Or.inr h0))
          · rw [show j = nxtIdx from Fin.ext h0]; exact mem_insert_self _ _
        · intro w hw; rcases mem_insert.mp hw with rfl | hw
          · exact ⟨nxtIdx, Or.inl le_rfl, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := hV_hi w hw; exact ⟨j, by omega, rfl⟩
      · let nxtIdx : Fin 12 := ⟨l - 1, by omega⟩
        have hl1_lt : l - 1 < 11 := by omega
        have hnxt_eq : nxtIdx + 1 = ⟨l, by omega⟩ := by
          ext; dsimp [nxtIdx]
          have : nxtIdx < Fin.last 11 := Fin.mk_lt_mk.mpr hl1_lt
          rw [Fin.val_add_one_of_lt this]; dsimp [nxtIdx]; omega
        obtain ⟨h1, h2, hnz, hsmM⟩ := hedge_M nxtIdx
        rw [hnxt_eq] at h1 h2 hnz hsmM
        have hne0 : nxtIdx ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp [nxtIdx] at this; omega
        have hne_prev : nxtIdx ≠ ⟨l, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [nxtIdx] at this; omega
        refine ⟨t, l - 1, s nxtIdx, ht1, by omega, by omega, by omega,
          Or.inr ⟨rfl, rfl⟩, hs_M nxtIdx, hs_inj.ne hne_prev, hs_ne0 nxtIdx hne0,
          by omega, by omega, by omega, by convert hsmM using 2; omega, ?_, ?_, ?_⟩
        · intro hV; obtain ⟨j, hj, hjeq⟩ := hV_hi (s nxtIdx) hV
          have := congrArg Fin.val (hs_inj hjeq); dsimp [nxtIdx] at this; omega
        · intro j hj; rcases (by omega : j.1 ≤ t ∨ l ≤ j.1 ∨ j.1 = l - 1) with h0 | h0 | h0
          · exact mem_insert_of_mem (hV_lo j (Or.inl h0))
          · exact mem_insert_of_mem (hV_lo j (Or.inr h0))
          · rw [show j = nxtIdx from Fin.ext h0]; exact mem_insert_self _ _
        · intro w hw; rcases mem_insert.mp hw with rfl | hw
          · exact ⟨nxtIdx, Or.inr le_rfl, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := hV_hi w hw; exact ⟨j, by omega, rfl⟩
    have hstep_last :
        ∃ t' l' nxt, ∃ (ht1' : 1 ≤ t') (htl' : t' < l') (hl11' : l' ≤ 11)
          (hrem' : t' + rem + 1 = l'),
          ((prev = s ⟨t', by omega⟩ ∧ nxt = s ⟨l', by omega⟩) ∨
           (prev = s ⟨l', by omega⟩ ∧ nxt = s ⟨t', by omega⟩)) ∧
          nxt ∈ M ∧ nxt ≠ last ∧ 1 ≤ nxt ∧ z ≤ last + nxt ∧ last + nxt ≤ r + z ∧
          last + nxt ≠ 2 * z ∧ last + nxt - z ∈ M ∧ nxt ∉ V ∧
          (∀ j : Fin 12, (j.1 ≤ t' ∨ l' ≤ j.1) → s j ∈ insert nxt V) ∧
          (∀ w ∈ insert nxt V, ∃ j : Fin 12, (j.1 ≤ t' ∨ l' ≤ j.1) ∧ w = s j) := by
      rcases hpl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · let nxtIdx : Fin 12 := ⟨l - 1, by omega⟩
        have hl1_lt : l - 1 < 11 := by omega
        have hnxt_eq : nxtIdx + 1 = ⟨l, by omega⟩ := by
          ext; dsimp [nxtIdx]
          have : nxtIdx < Fin.last 11 := Fin.mk_lt_mk.mpr hl1_lt
          rw [Fin.val_add_one_of_lt this]; dsimp [nxtIdx]; omega
        obtain ⟨h1, h2, hnz, hsmM⟩ := hedge_M nxtIdx
        rw [hnxt_eq] at h1 h2 hnz hsmM
        have hne0 : nxtIdx ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp [nxtIdx] at this; omega
        have hne_last : nxtIdx ≠ ⟨l, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [nxtIdx] at this; omega
        refine ⟨t, l - 1, s nxtIdx, ht1, by omega, by omega, by omega,
          Or.inl ⟨rfl, rfl⟩, hs_M nxtIdx, hs_inj.ne hne_last, hs_ne0 nxtIdx hne0,
          by omega, by omega, by omega, by convert hsmM using 2; omega, ?_, ?_, ?_⟩
        · intro hV; obtain ⟨j, hj, hjeq⟩ := hV_hi (s nxtIdx) hV
          have := congrArg Fin.val (hs_inj hjeq); dsimp [nxtIdx] at this; omega
        · intro j hj; rcases (by omega : j.1 ≤ t ∨ l ≤ j.1 ∨ j.1 = l - 1) with h0 | h0 | h0
          · exact mem_insert_of_mem (hV_lo j (Or.inl h0))
          · exact mem_insert_of_mem (hV_lo j (Or.inr h0))
          · rw [show j = nxtIdx from Fin.ext h0]; exact mem_insert_self _ _
        · intro w hw; rcases mem_insert.mp hw with rfl | hw
          · exact ⟨nxtIdx, Or.inr le_rfl, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := hV_hi w hw; exact ⟨j, by omega, rfl⟩
      · let nxtIdx : Fin 12 := ⟨t + 1, by omega⟩
        have ht11 : t < 11 := by omega
        have hnxt_eq : (⟨t, by omega⟩ : Fin 12) + 1 = nxtIdx := by
          ext; dsimp [nxtIdx]
          have : (⟨t, by omega⟩ : Fin 12) < Fin.last 11 := Fin.mk_lt_mk.mpr ht11
          rw [Fin.val_add_one_of_lt this]
        obtain ⟨h1, h2, hnz, hsmM⟩ := hedge_M ⟨t, by omega⟩
        rw [hnxt_eq] at h1 h2 hnz hsmM
        have hne0 : nxtIdx ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp [nxtIdx] at this; omega
        have hne_last : nxtIdx ≠ ⟨t, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [nxtIdx] at this; omega
        refine ⟨t + 1, l, s nxtIdx, by omega, by omega, hl11, by omega,
          Or.inr ⟨rfl, rfl⟩, hs_M nxtIdx, hs_inj.ne hne_last, hs_ne0 nxtIdx hne0,
          h1, h2, hnz, hsmM, ?_, ?_, ?_⟩
        · intro hV; obtain ⟨j, hj, hjeq⟩ := hV_hi (s nxtIdx) hV
          have := congrArg Fin.val (hs_inj hjeq); dsimp [nxtIdx] at this; omega
        · intro j hj; rcases (by omega : j.1 ≤ t ∨ l ≤ j.1 ∨ j.1 = t + 1) with h0 | h0 | h0
          · exact mem_insert_of_mem (hV_lo j (Or.inl h0))
          · exact mem_insert_of_mem (hV_lo j (Or.inr h0))
          · rw [show j = nxtIdx from Fin.ext h0]; exact mem_insert_self _ _
        · intro w hw; rcases mem_insert.mp hw with rfl | hw
          · exact ⟨nxtIdx, Or.inl le_rfl, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := hV_hi w hw; exact ⟨j, by omega, rfl⟩
    rw [cycle12Walk_succ]
    by_cases hlen12 : len = 12
    · rw [nbeq_eq, decide_eq_true hlen12]
      have hlen_eq : xs.length = 12 := hlen ▸ hlen12
      have hxs_eq : xs.toFinset = M := eq_of_subset_of_card_le
        (fun u hu ↦ hsub u (List.mem_toFinset.mp hu))
        (by rw [List.toFinset_card_of_nodup hnd]; omega)
      obtain ⟨t', l', nxt, ht1', htl', hl11', hrem', hpl', hnxtM, _, _, hz1, hz2, _, hsumM,
        hnxtV, hVi1, hVi2⟩ := hstep_prev
      have hnxt_xs : nxt ∈ xs := List.mem_toFinset.mp (hxs_eq ▸ hnxtM)
      have hsum_xs : prev + nxt - z ∈ xs := List.mem_toFinset.mp (hxs_eq ▸ hsumM)
      have ih' := ih t' l' ht1' htl' hl11' hrem' nxt last (Nat.add vis (Nat.pow 2 nxt)) m xs degs
        len hpl' hnd hsub hm hlen hdegs hnxt_xs hlast_xs ⟨insert nxt V, by
          rw [Finset.sum_insert hnxtV, hvis_eq, add_comm]; rfl, hVi1, hVi2⟩
      cases hdp : Nat.beq (cycle12GetDeg xs degs prev) 2 <;>
        exact hfull_branch prev last nxt hz1 hz2 hnxtV hnxt_xs hsum_xs ih'
    · rw [nbeq_eq, decide_eq_false hlen12]
      by_cases hdp : cycle12GetDeg xs degs prev = 2
      · rw [nbeq_eq, decide_eq_true hdp]
        have hdeg2 : degInInt12 z xs prev = 2 := by
          rw [← cycle12GetDeg_eq hdegs hprev_xs]; exact hdp
        obtain ⟨t', l', nxt, ht1', htl', hl11', hrem', hpl', hnxtM, hne, _, hz1, hz2, _,
          hsumM, hnxtV, hVi1, hVi2⟩ := hstep_prev
        obtain ⟨hnxt_xs, hsum_xs⟩ :=
          deg_two_mem_of_int12 hdeg hnd hsub hprev_xs hnxtM hne hz1 hsumM hdeg2
        have ih' := ih t' l' ht1' htl' hl11' hrem' nxt last (Nat.add vis (Nat.pow 2 nxt)) m xs
          degs len hpl' hnd hsub hm hlen hdegs hnxt_xs hlast_xs ⟨insert nxt V, by
            rw [Finset.sum_insert hnxtV, hvis_eq, add_comm]; rfl, hVi1, hVi2⟩
        exact hfull_branch prev last nxt hz1 hz2 hnxtV hnxt_xs hsum_xs ih'
      · rw [nbeq_eq, decide_eq_false hdp]
        by_cases hdl : cycle12GetDeg xs degs last = 2
        · rw [nbeq_eq, decide_eq_true hdl]
          have hdeg2 : degInInt12 z xs last = 2 := by
            rw [← cycle12GetDeg_eq hdegs hlast_xs]; exact hdl
          obtain ⟨t', l', nxt, ht1', htl', hl11', hrem', hpl', hnxtM, hne, _, hz1, hz2, _,
            hsumM, hnxtV, hVi1, hVi2⟩ := hstep_last
          obtain ⟨hnxt_xs, hsum_xs⟩ :=
            deg_two_mem_of_int12 hdeg hnd hsub hlast_xs hnxtM hne hz1 hsumM hdeg2
          have ih' := ih t' l' ht1' htl' hl11' hrem' prev nxt (Nat.add vis (Nat.pow 2 nxt)) m xs
            degs len hpl' hnd hsub hm hlen hdegs hprev_xs hnxt_xs ⟨insert nxt V, by
              rw [Finset.sum_insert hnxtV, hvis_eq, add_comm]; rfl, hVi1, hVi2⟩
          rw [cycle12AnyNat_eq_true]
          refine ⟨nxt, hnxt_xs, ?_⟩
          have hv_f : cycle12HasBit vis nxt = false := by
            cases h : cycle12HasBit vis nxt
            · rfl
            · rw [hvis_eq, cycle12HasBit_sum_two_pow] at h; exact absurd h hnxtV
          have bz1 : cycle12Nle z (Nat.add last nxt) = true := by
            rw [cycle12Nle_eq, nadd_eq]; exact decide_eq_true hz1
          have bz2 : cycle12Nle (Nat.add last nxt) (Nat.add r z) = true := by
            rw [cycle12Nle_eq, nadd_eq, nadd_eq]; exact decide_eq_true hz2
          have hm_t : cycle12HasBit m (Nat.sub (Nat.add last nxt) z) = true := by
            rw [hm, cycle12HasBit_sum_two_pow, List.mem_toFinset, nadd_eq, nsub_eq]
            exact hsum_xs
          simp only [hv_f, bz1, bz2, hm_t]
          exact ih'
        · rw [nbeq_eq, decide_eq_false hdl]
          let rz := Nat.add r z
          let z2 := Nat.mul 2 z
          let lo1 := match cycle12Nlt z (Nat.add prev 1) with | true => 1 | false => Nat.sub z prev
          let hi1 := match cycle12Nle r (Nat.sub rz prev) with
            | true => r | false => Nat.sub rz prev
          let lo2 := match cycle12Nlt z (Nat.add last 1) with | true => 1 | false => Nat.sub z last
          let hi2 := match cycle12Nle r (Nat.sub rz last) with
            | true => r | false => Nat.sub rz last
          let pick2 := cycle12Nlt (Nat.sub hi2 lo2) (Nat.sub hi1 lo1)
          let a := match pick2 with | true => last | false => prev
          let b := match pick2 with | true => prev | false => last
          let lo := match pick2 with | true => lo2 | false => lo1
          let hi := match pick2 with | true => hi2 | false => hi1
          have hab : (a = prev ∧ b = last ∧ lo = lo1 ∧ hi = hi1) ∨
              (a = last ∧ b = prev ∧ lo = lo2 ∧ hi = hi2) := by
            dsimp [a, b, lo, hi, pick2]; cases cycle12Nlt (Nat.sub hi2 lo2) (Nat.sub hi1 lo1)
            · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
          have hrun : ∀ t' l' nxt (ht1' : 1 ≤ t') (htl' : t' < l') (hl11' : l' ≤ 11)
              (hrem' : t' + rem + 1 = l'),
              ((nxt = s ⟨t', by omega⟩ ∧ b = s ⟨l', by omega⟩) ∨
               (nxt = s ⟨l', by omega⟩ ∧ b = s ⟨t', by omega⟩)) →
              nxt ∈ M → z ≤ a + nxt → a + nxt ≤ r + z →
              a + nxt ≠ 2 * z → a + nxt - z ∈ M → nxt ∉ V →
              (∀ j : Fin 12, (j.1 ≤ t' ∨ l' ≤ j.1) → s j ∈ insert nxt V) →
              (∀ w ∈ insert nxt V, ∃ j : Fin 12, (j.1 ≤ t' ∨ l' ≤ j.1) ∧ w = s j) →
              b ∈ xs → lo ≤ nxt → nxt ≤ hi →
              (match cycle12Nlt hi lo with
              | true => false
              | false => anyInRange lo (fun w ↦
                match Nat.beq w z, Nat.beq (Nat.add a w) z2, cycle12HasBit vis w with
                | false, false, false =>
                  let e := Nat.sub (Nat.add a w) z
                  let hw := cycle12HasBit m w
                  let he := cycle12HasBit m e
                  match hw, he with
                  | true, true =>
                    cycle12Walk r z rz z2 rem w b (Nat.add vis (Nat.pow 2 w)) m xs degs len
                  | false, false =>
                    match cycle12Nle 11 len with
                    | true => false
                    | false =>
                      match cycle12AddVert z w m xs degs len with
                      | none => false
                      | some (m1, xs1, degs1, len1) =>
                        match cycle12AddVert z e m1 xs1 degs1 len1 with
                        | none => false
                        | some (m2, xs2, degs2, len2) =>
                          cycle12Walk r z rz z2 rem w b (Nat.add vis (Nat.pow 2 w))
                            m2 xs2 degs2 len2
                  | _, _ =>
                    match cycle12Nle 12 len with
                    | true => false
                    | false =>
                      match cycle12AddVert z w m xs degs len with
                      | none => false
                      | some (m1, xs1, degs1, len1) =>
                        match cycle12AddVert z e m1 xs1 degs1 len1 with
                        | none => false
                        | some (m2, xs2, degs2, len2) =>
                          cycle12Walk r z rz z2 rem w b (Nat.add vis (Nat.pow 2 w))
                            m2 xs2 degs2 len2
                | _, _, _ => false) (Nat.sub (Nat.add hi 1) lo)) = true := by
            intro t' l' nxt ht1' htl' hl11' hrem' hpl' hnxtM hz1 hz2 hnz hsumM
              hnxtV hVi1 hVi2 hb_xs hlo hhi
            have hlt_f : cycle12Nlt hi lo = false := by
              rw [cycle12Nlt_eq]; exact decide_eq_false (by omega)
            rw [hlt_f]
            refine anyInRange_true_of_exists _ (Nat.sub (Nat.add hi 1) lo) lo nxt hlo
              (by rw [nsub_eq, nadd_eq]; omega) ?_
            have bz_f : Nat.beq nxt z = false := by
              rw [nbeq_eq]; exact decide_eq_false (fun h ↦ hzM (h ▸ hnxtM))
            have bz2_f : Nat.beq (Nat.add a nxt) z2 = false := by
              rw [nbeq_eq, nadd_eq]; dsimp [z2]; exact decide_eq_false (by omega)
            have hvis_f : cycle12HasBit vis nxt = false := by
              cases h : cycle12HasBit vis nxt
              · rfl
              · rw [hvis_eq, cycle12HasBit_sum_two_pow] at h; exact absurd h hnxtV
            simp only [bz_f, bz2_f, hvis_f]
            have haM : a ∈ M := by
              rcases hab with ⟨ha', _⟩ | ⟨ha', _⟩
              · exact ha'.symm ▸ hsub _ hprev_xs
              · exact ha'.symm ▸ hsub _ hlast_xs
            have hne_ae : nxt ≠ Nat.sub (Nat.add a nxt) z := fun h ↦ by
              rw [nsub_eq, nadd_eq] at h
              have : a = z := by omega
              exact hzM (this ▸ haM)
            have hne_ae' : nxt ≠ a + nxt - z := hne_ae
            have hlen_lt : len < 12 := by
              have hle := card_le_card fun u hu ↦ hsub u (List.mem_toFinset.mp hu)
              rw [List.toFinset_card_of_nodup hnd, ← hlen, hM_card] at hle
              omega
            have hbit_iff : ∀ u, cycle12HasBit m u = true ↔ u ∈ xs := fun u ↦ by
              rw [hm, cycle12HasBit_sum_two_pow, List.mem_toFinset]
            cases hw : cycle12HasBit m nxt <;>
              cases he : cycle12HasBit m (Nat.sub (Nat.add a nxt) z)
            · have hnot_nxt : nxt ∉ xs := fun hm' ↦ by rw [(hbit_iff nxt).mpr hm'] at hw; cases hw
              have hnot_e : Nat.sub (Nat.add a nxt) z ∉ xs := fun hm' ↦ by
                rw [(hbit_iff _).mpr hm'] at he; cases he
              have hsub2 : insert nxt (insert (Nat.sub (Nat.add a nxt) z) xs.toFinset) ⊆ M := by
                intro u hu; rcases mem_insert.mp hu with rfl | hu
                · exact hnxtM
                · rcases mem_insert.mp hu with rfl | hu
                  · rw [nsub_eq, nadd_eq]; exact hsumM
                  · exact hsub u (List.mem_toFinset.mp hu)
              have hcard_le := card_le_card hsub2
              rw [card_insert_of_notMem (by simp [hne_ae', hnot_nxt]),
                card_insert_of_notMem (fun h ↦ hnot_e (List.mem_toFinset.mp h)),
                List.toFinset_card_of_nodup hnd] at hcard_le
              have hn11 : cycle12Nle 11 len = false := by
                rw [cycle12Nle_eq]; exact decide_eq_false (by omega)
              obtain ⟨m1, xs1, degs1, len1, hadd1, hnd1, hsub1, hkeep1, hnxt1, hm1, hlen1,
                hdegs1⟩ := cycle12AddVert_some hzM hM_card hnxtM hnd hsub hm hlen hdegs hdeg
              have hsumM' : Nat.sub (Nat.add a nxt) z ∈ M := by rw [nsub_eq, nadd_eq]; exact hsumM
              obtain ⟨m2, xs2, degs2, len2, hadd2, hnd2, hsub2', hkeep2, _, hm2, hlen2,
                hdegs2⟩ := cycle12AddVert_some hzM hM_card hsumM' hnd1 hsub1 hm1 hlen1 hdegs1 hdeg
              simp only [hn11, hadd1, hadd2]
              exact ih t' l' ht1' htl' hl11' hrem' nxt b (Nat.add vis (Nat.pow 2 nxt))
                m2 xs2 degs2 len2 hpl' hnd2 hsub2' hm2 hlen2 hdegs2 (hkeep2 nxt hnxt1)
                (hkeep2 b (hkeep1 b hb_xs)) ⟨insert nxt V, by
                  rw [Finset.sum_insert hnxtV, hvis_eq, add_comm]; rfl, hVi1, hVi2⟩
            · have hn12 : cycle12Nle 12 len = false := by
                rw [cycle12Nle_eq]; exact decide_eq_false (by omega)
              obtain ⟨m1, xs1, degs1, len1, hadd1, hnd1, hsub1, hkeep1, hnxt1, hm1, hlen1,
                hdegs1⟩ := cycle12AddVert_some hzM hM_card hnxtM hnd hsub hm hlen hdegs hdeg
              have hsumM' : Nat.sub (Nat.add a nxt) z ∈ M := by rw [nsub_eq, nadd_eq]; exact hsumM
              obtain ⟨m2, xs2, degs2, len2, hadd2, hnd2, hsub2', hkeep2, _, hm2, hlen2,
                hdegs2⟩ := cycle12AddVert_some hzM hM_card hsumM' hnd1 hsub1 hm1 hlen1 hdegs1 hdeg
              simp only [hn12, hadd1, hadd2]
              exact ih t' l' ht1' htl' hl11' hrem' nxt b (Nat.add vis (Nat.pow 2 nxt))
                m2 xs2 degs2 len2 hpl' hnd2 hsub2' hm2 hlen2 hdegs2 (hkeep2 nxt hnxt1)
                (hkeep2 b (hkeep1 b hb_xs)) ⟨insert nxt V, by
                  rw [Finset.sum_insert hnxtV, hvis_eq, add_comm]; rfl, hVi1, hVi2⟩
            · have hn12 : cycle12Nle 12 len = false := by
                rw [cycle12Nle_eq]; exact decide_eq_false (by omega)
              obtain ⟨m1, xs1, degs1, len1, hadd1, hnd1, hsub1, hkeep1, hnxt1, hm1, hlen1,
                hdegs1⟩ := cycle12AddVert_some hzM hM_card hnxtM hnd hsub hm hlen hdegs hdeg
              have hsumM' : Nat.sub (Nat.add a nxt) z ∈ M := by rw [nsub_eq, nadd_eq]; exact hsumM
              obtain ⟨m2, xs2, degs2, len2, hadd2, hnd2, hsub2', hkeep2, _, hm2, hlen2,
                hdegs2⟩ := cycle12AddVert_some hzM hM_card hsumM' hnd1 hsub1 hm1 hlen1 hdegs1 hdeg
              simp only [hn12, hadd1, hadd2]
              exact ih t' l' ht1' htl' hl11' hrem' nxt b (Nat.add vis (Nat.pow 2 nxt))
                m2 xs2 degs2 len2 hpl' hnd2 hsub2' hm2 hlen2 hdegs2 (hkeep2 nxt hnxt1)
                (hkeep2 b (hkeep1 b hb_xs)) ⟨insert nxt V, by
                  rw [Finset.sum_insert hnxtV, hvis_eq, add_comm]; rfl, hVi1, hVi2⟩
            · exact ih t' l' ht1' htl' hl11' hrem' nxt b (Nat.add vis (Nat.pow 2 nxt))
                m xs degs len hpl' hnd hsub hm hlen hdegs ((hbit_iff nxt).mp hw) hb_xs
                ⟨insert nxt V, by rw [Finset.sum_insert hnxtV, hvis_eq, add_comm]; rfl, hVi1, hVi2⟩
          rcases hab with ⟨ha, hb, hlo_eq, hhi_eq⟩ | ⟨ha, hb, hlo_eq, hhi_eq⟩
          · obtain ⟨t', l', nxt, ht1', htl', hl11', hrem', hpl', hnxtM, _, h1_nxt, hz1, hz2,
              hnz, hsumM, hnxtV, hVi1, hVi2⟩ := hstep_prev
            obtain ⟨i, hi_eq⟩ : ∃ i, nxt = s i := by
              rcases hpl' with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
            have hnxt_r : nxt ≤ r := hi_eq ▸ hs_ub i
            have hlo_le : lo ≤ nxt := by
              rw [hlo_eq]; dsimp [lo1]; rw [cycle12Nlt_eq]
              cases decide (z < prev + 1) <;> simp <;> omega
            have hhi_ge : nxt ≤ hi := by
              rw [hhi_eq]; dsimp [hi1]; rw [cycle12Nle_eq]
              have hz2' : prev + nxt ≤ r + z := ha ▸ hz2
              cases h : decide (r ≤ rz - prev) with
              | true => simp [hnxt_r]
              | false => simp; dsimp [rz] at h ⊢; omega
            have h1 := hrun t' l' nxt ht1' htl' hl11' hrem' (by rw [hb]; exact hpl') hnxtM
              (by rw [ha]; exact hz1) (by rw [ha]; exact hz2) (by rw [ha]; exact hnz)
              (by rw [ha]; exact hsumM) hnxtV hVi1 hVi2 (by rw [hb]; exact hlast_xs)
              hlo_le hhi_ge
            dsimp only [rz, z2, pick2, a, b, lo, hi, lo1, hi1, lo2, hi2] at h1
            dsimp at h1 ⊢
            exact h1
          · obtain ⟨t', l', nxt, ht1', htl', hl11', hrem', hpl', hnxtM, _, h1_nxt, hz1, hz2,
              hnz, hsumM, hnxtV, hVi1, hVi2⟩ := hstep_last
            obtain ⟨i, hi_eq⟩ : ∃ i, nxt = s i := by
              rcases hpl' with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
            have hnxt_r : nxt ≤ r := hi_eq ▸ hs_ub i
            have hlo_le : lo ≤ nxt := by
              rw [hlo_eq]; dsimp [lo2]; rw [cycle12Nlt_eq]
              cases decide (z < last + 1) <;> simp <;> omega
            have hhi_ge : nxt ≤ hi := by
              rw [hhi_eq]; dsimp [hi2]; rw [cycle12Nle_eq]
              have hz2' : last + nxt ≤ r + z := ha ▸ hz2
              cases h : decide (r ≤ rz - last) with
              | true => simp [hnxt_r]
              | false => simp; dsimp [rz] at h ⊢; omega
            have h1 := hrun t' l' nxt ht1' htl' hl11' hrem'
              (by rw [hb]; rcases hpl' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                  exacts [Or.inr ⟨h2', h1'⟩, Or.inl ⟨h2', h1'⟩])
              hnxtM (by rw [ha]; exact hz1) (by rw [ha]; exact hz2) (by rw [ha]; exact hnz)
              (by rw [ha]; exact hsumM) hnxtV hVi1 hVi2 (by rw [hb]; exact hprev_xs)
              hlo_le hhi_ge
            dsimp only [rz, z2, pick2, a, b, lo, hi, lo1, hi1, lo2, hi2] at h1
            dsimp at h1 ⊢
            exact h1

/-- Soundness theorem for `cycle12CheckR`: any `0`-isolated integral sum labeling `L` of
`SimpleGraph.cycleGraph 12` with `L.min' = -z`, `L.max' = r - z` (`1 ≤ z < r`) must make
`cycle12CheckR r z = true`. -/
theorem cycle12CheckR_true_of_labeling {L : Finset ℤ}
    (e : addIsolated (SimpleGraph.cycleGraph 12) 0 ≃g inducedSumGraph L)
    (hL : L.Nonempty) (r z : ℕ)
    (hmin : L.min' hL = -(z : ℤ)) (hmax : L.max' hL = (r : ℤ) - z)
    (hz_pos : 1 ≤ z) (hz_lt : z < r) :
    cycle12CheckR r z = true := by
  classical
  have hcardL : L.card = 12 := by
    have := card_eq_add_isolated e; rwa [card_cycleGraph_verts] at this
  have hz0 : (0 : ℤ) ∉ L := not_zero_mem_of_maxDegree_le_two (by decide)
    (fun v ↦ (cycleGraph_degree (by decide) v).le) e
  let M : Finset ℕ := (range (r + 1)).filter (fun j ↦ -(z : ℤ) + j ∈ L)
  have hM_mem : ∀ j : ℕ, j ∈ M ↔ j ≤ r ∧ -(z : ℤ) + j ∈ L := fun j ↦ by
    simp [M, mem_filter, mem_range]
  have hM_card : M.card = 12 := by
    have hbij : M.card = L.card :=
      Finset.card_bij (fun j _ ↦ -(z : ℤ) + (j : ℤ))
        (fun j hj ↦ ((hM_mem j).mp hj).2) (fun _ _ _ _ h ↦ by omega)
        (fun x hx ↦ by
          have := hmin ▸ L.min'_le x hx; have := hmax ▸ L.le_max' x hx
          refine ⟨(x + z).toNat, (hM_mem _).mpr ⟨by omega, by convert hx using 1; omega⟩, by omega⟩)
    omega
  have hzM : z ∉ M := fun hz ↦ by
    have h0 := ((hM_mem z).mp hz).2
    exact hz0 (by convert h0 using 1; omega)
  have hdeg : ∀ u ∈ M, (M.filter (fun w ↦ w ≠ u ∧ z ≤ u + w ∧ u + w - z ∈ M)).card ≤ 2 := by
    intro u huM; obtain ⟨_, huL⟩ := (hM_mem u).mp huM
    have hle : (M.filter (fun w ↦ w ≠ u ∧ z ≤ u + w ∧ u + w - z ∈ M)).card ≤
        (inducedSumGraph L).degree ⟨-(z : ℤ) + u, huL⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have himg : (M.filter (fun w ↦ w ≠ u ∧ z ≤ u + w ∧ u + w - z ∈ M)).attach.image
          (fun y ↦ (⟨-(z : ℤ) + y.1, ((hM_mem y.1).mp (mem_filter.mp y.2).1).2⟩ : L)) ⊆
          (inducedSumGraph L).neighborFinset ⟨-(z : ℤ) + u, huL⟩ := by
        intro w hw; obtain ⟨⟨y, hy⟩, _, rfl⟩ := mem_image.mp hw
        obtain ⟨_, hne, hzle, hsumM⟩ := mem_filter.mp hy
        have hsumL := ((hM_mem _).mp hsumM).2
        refine (SimpleGraph.mem_neighborFinset _ _ _).mpr (inducedSumGraph_adj.mpr ⟨?_, ?_⟩)
        · dsimp; omega
        · dsimp; convert hsumL using 1; omega
      calc (M.filter _).card
          = (M.filter _).attach.card := card_attach.symm
        _ = _ := (card_image_of_injective _ fun y₁ y₂ h ↦ Subtype.ext (by
            have := congrArg Subtype.val h; dsimp at this; omega)).symm
        _ ≤ _ := card_le_card himg
    obtain ⟨v, hv⟩ := e.surjective ⟨-(z : ℤ) + u, huL⟩
    rcases v with i | j
    · exact hle.trans
        (by rw [← hv, degree_in_inducedSumGraph_eq e i, cycleGraph_degree (by decide) i])
    · exact j.elim0
  obtain ⟨u₀, hu₀⟩ := e.surjective ⟨-(z : ℤ), hmin ▸ L.min'_mem hL⟩
  rcases u₀ with i₀ | j₀
  swap; · exact j₀.elim0
  let rev := decide ((e (Sum.inl (i₀ - 1))).1 < (e (Sum.inl (i₀ + 1))).1)
  obtain ⟨g, hg0, hg_adj, hg_f, hg_t⟩ := exists_cycleGraph_reparam (by decide : 3 ≤ 12) i₀ rev
  let f : Fin 12 → ℤ := fun i ↦ (e (Sum.inl (g i))).1
  have hf_inj : Function.Injective f := fun i j h ↦
    g.injective (Sum.inl.inj (e.injective (Subtype.ext h)))
  let s : Fin 12 → ℕ := fun i ↦ (f i + z).toNat
  have hf_ge : ∀ i, -(z : ℤ) ≤ f i := fun i ↦ hmin ▸ L.min'_le _ (e (Sum.inl (g i))).2
  have hf_le : ∀ i, f i ≤ (r : ℤ) - z := fun i ↦ hmax ▸ L.le_max' _ (e (Sum.inl (g i))).2
  have hs_eq : ∀ i, -(z : ℤ) + s i = f i := fun i ↦ by have := hf_ge i; dsimp [s]; omega
  have hs_inj : Function.Injective s := fun i j h ↦ hf_inj (by rw [← hs_eq i, ← hs_eq j, h])
  have hs0 : s 0 = 0 := by
    have hg0' : g 0 = i₀ := hg0
    have : f 0 = -(z : ℤ) := by dsimp [f]; rw [hg0']; exact congrArg Subtype.val hu₀
    have := hs_eq 0; omega
  have hs_ne0 : ∀ i : Fin 12, i ≠ 0 → 1 ≤ s i := fun i hi ↦ by
    have := hs_inj.ne hi; rw [hs0] at this; omega
  have hs_nez : ∀ i : Fin 12, s i ≠ z := fun i h ↦ by
    have hfi : f i = 0 := by have := hs_eq i; omega
    exact hz0 (hfi ▸ (e (Sum.inl (g i))).2)
  have hs_M : ∀ i : Fin 12, s i ∈ M := fun i ↦ by
    have := hf_le i; have := hs_eq i
    exact (hM_mem _).mpr ⟨by omega, by rw [hs_eq i]; exact (e (Sum.inl (g i))).2⟩
  have hs_ub : ∀ i : Fin 12, s i ≤ r := fun i ↦ ((hM_mem _).mp (hs_M i)).1
  have hedge_M : ∀ i : Fin 12, z ≤ s i + s (i + 1) ∧ s i + s (i + 1) ≤ r + z ∧
      s i + s (i + 1) ≠ 2 * z ∧ s i + s (i + 1) - z ∈ M := fun i ↦ by
    have hadj := e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr (hg_adj i))
    have hsumL : f i + f (i + 1) ∈ L := (inducedSumGraph_adj.mp hadj).2
    have h1 := hmin ▸ L.min'_le _ hsumL; have h2 := hmax ▸ L.le_max' _ hsumL
    have hnz : f i + f (i + 1) ≠ 0 := fun h ↦ hz0 (h ▸ hsumL)
    have heq : -(z : ℤ) + ↑(s i + s (i + 1) - z) = f i + f (i + 1) := by
      have := hs_eq i; have := hs_eq (i + 1); omega
    refine ⟨by have := hs_eq i; have := hs_eq (i + 1); omega,
      by have := hs_eq i; have := hs_eq (i + 1); omega,
      by have := hs_eq i; have := hs_eq (i + 1); omega,
      (hM_mem _).mpr ⟨by omega, heq.symm ▸ hsumL⟩⟩
  have h1N_gtz : z < s 1 ∧ z < s 11 := by
    have he1 := hedge_M 0
    rw [hs0, zero_add, show (0 : Fin 12) + 1 = 1 by decide] at he1
    have he11 := hedge_M 11
    rw [show (11 : Fin 12) + 1 = 0 by decide, hs0, add_zero] at he11
    have hnz1 := hs_nez 1; have hnz11 := hs_nez 11; omega
  have h1N_lt : s 1 < s 11 := by
    have hne : s 1 ≠ s 11 := hs_inj.ne (by decide)
    cases hrev : rev with
    | false =>
      obtain ⟨h1, h2⟩ := hg_f hrev
      have h1' : g 1 = i₀ + 1 := h1
      have h2' : g 11 = i₀ - 1 := h2
      have hf_le' : f 1 ≤ f 11 := by
        have := decide_eq_false_iff_not.mp hrev
        dsimp [f] at *; rw [h1', h2']; omega
      have := hs_eq 1; have := hs_eq 11; omega
    | true =>
      obtain ⟨h1, h2⟩ := hg_t hrev
      have h1' : g 1 = i₀ - 1 := h1
      have h2' : g 11 = i₀ + 1 := h2
      have hf_lt' : f 1 < f 11 := by
        have := decide_eq_true_iff.mp hrev
        dsimp [f] at *; rw [h1', h2']; omega
      have := hs_eq 1; have := hs_eq 11; omega
  rw [cycle12CheckR_def]
  refine anyInRange_true_of_exists _ (Nat.sub r z) (Nat.add z 1) (s 1)
    (by rw [nadd_eq]; omega) (by rw [nsub_eq, nadd_eq]; have := hs_ub 1; omega) ?_
  rw [cycle12CheckV1_def]
  refine anyInRange_true_of_exists _ (Nat.sub r (s 1)) (Nat.add (s 1) 1) (s 11)
    (by rw [nadd_eq]; omega) (by rw [nsub_eq, nadd_eq]; have := hs_ub 11; omega) ?_
  have h01 := hedge_M 0
  rw [hs0, zero_add, show (0 : Fin 12) + 1 = 1 by decide] at h01
  have h110 := hedge_M 11
  rw [show (11 : Fin 12) + 1 = 0 by decide, hs0, add_zero] at h110
  obtain ⟨m0, xs0, degs0, len0, hadd0, hnd0, hsub0, _, hzs0, hm0, hlen0, hdegs0⟩ :=
    cycle12AddList_some [Nat.sub (s 11) z, Nat.sub (s 1) z, r, s 11, s 1, 0]
      0 [] [] 0 hzM hM_card (fun w hw ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h | h | h | h | h | h
        · rw [h, nsub_eq]; exact h110.2.2.2
        · rw [h, nsub_eq]; exact h01.2.2.2
        · rw [h]; exact (hM_mem r).mpr ⟨le_rfl, by convert L.max'_mem hL using 1; rw [hmax]; omega⟩
        · rw [h]; exact hs_M 11
        · rw [h]; exact hs_M 1
        · rw [h, ← hs0]; exact hs_M 0)
      List.nodup_nil (fun _ h ↦ by simp at h) (by simp) rfl rfl hdeg
  rw [show cycle12AddList z [Nat.sub (s 11) z, Nat.sub (s 1) z, r, s 11, s 1, 0] 0 [] [] 0 =
    some (m0, xs0, degs0, len0) from hadd0]
  dsimp
  refine cycle12Walk_true_of_labeling hzM hM_card hs_inj hs_ne0 hs_M hs_ub hedge_M hdeg
    9 1 11 le_rfl (by decide) le_rfl rfl (s 1) (s 11)
    (Nat.add 1 (Nat.add (Nat.pow 2 (s 1)) (Nat.pow 2 (s 11))))
    m0 xs0 degs0 len0 (Or.inl ⟨rfl, rfl⟩) hnd0 hsub0 hm0 hlen0 hdegs0
    (hzs0 _ (by simp)) (hzs0 _ (by simp)) ⟨{0, s 1, s 11}, ?_, ?_, ?_⟩
  · have h0_1 : 0 ∉ ({s 1, s 11} : Finset ℕ) := by simp; omega
    have h1_11 : s 1 ∉ ({s 11} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h0_1, Finset.sum_insert h1_11, Finset.sum_singleton, pow_zero]
    rfl
  · intro j hj; rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 11) with h | h | h
    · rw [show j = 0 from Fin.ext h, hs0]; simp
    · rw [show j = 1 from Fin.ext h]; simp
    · rw [show j = 11 from Fin.ext h]; simp
  · intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, Or.inl (by decide), hs0.symm⟩
    · exact ⟨1, Or.inl le_rfl, rfl⟩
    · exact ⟨11, Or.inr le_rfl, rfl⟩

end Papers.arxiv_2107_09025
