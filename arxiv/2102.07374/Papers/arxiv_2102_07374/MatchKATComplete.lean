module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Long, "MatchKAT: An Algebraic
   Foundation For Match-Action", arXiv:2102.07374, https://arxiv.org/abs/2102.07374. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07374.MatchKAT
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.Ring

/-!
# MatchKAT Completeness, Quotient Algebra, and Section 3 Examples

This module proves completeness of `MatchKATEquiv` with respect to `evalMatchKAT` via the
canonical complete-test/complete-assignment normal form, constructs the MatchKAT quotient
algebra with its test subalgebra embedding, and formalizes Examples 3–6 and the priority-table
encoding from Sections 3.1, 3.3, and 3.4 of `arXiv:2102.07374`.

## Main definitions

* `Papers.«arxiv-2102.07374».MatchKATW`, `Papers.«arxiv-2102.07374».MatchKATQuot`: well-formed
  MatchKAT terms of width `n` and their quotient modulo `MatchKATEquiv`.
* `Papers.«arxiv-2102.07374».incRange`: fixed-width binary increment `[i..j]^{++}` (Example 6,
  `main.tex:470-485`).
* `Papers.«arxiv-2102.07374».priorityTable`: negated-guard priority match-action table encoding
  (Section 3.4, `main.tex:502-504`).

## Main results

* `Papers.«arxiv-2102.07374».MatchKATEquiv.complete`: completeness of `MatchKATEquiv`.
* `Papers.«arxiv-2102.07374».example_netkat_derived_axioms`: Example 3 (`exa:NetKAT-axiom-thm`,
  `main.tex:389-398`).
* `Papers.«arxiv-2102.07374».example_direct_assign`,
  `Papers.«arxiv-2102.07374».example_indirect_copy`,
  `Papers.«arxiv-2102.07374».example_incRange_spec`: Examples 4–6 (`main.tex:443-485`).
* `Papers.«arxiv-2102.07374».priorityTable_eval`: semantic correctness of priority-ordered
  match-action tables (`main.tex:502-507`).
-/

public section

namespace Papers.arxiv_2102_07374

namespace MatchKATEquiv

/-! ### Typed Well-Formedness Helpers and Derived Kleene Algebra Laws -/

private theorem wf_assign {n i : ℕ} (hi : i < n) (b : Bool) : (MatchKAT.assign i b).WellFormed n :=
  hi

private theorem wf_add {n : ℕ} {p q : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n) :
    (MatchKAT.add p q).WellFormed n := ⟨hp, hq⟩

private theorem wf_mul {n : ℕ} {p q : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n) :
    (MatchKAT.mul p q).WellFormed n := ⟨hp, hq⟩

private theorem wf_star {n : ℕ} {p : MatchKAT} (hp : p.WellFormed n) :
    (MatchKAT.star p).WellFormed n := hp

private theorem bot_add {n : ℕ} {p : MatchKAT} (hp : p.WellFormed n) :
    MatchKATEquiv n (.add (.bot n) p) p :=
  (add_comm (MatchKAT.wellFormed_bot n) hp).trans (add_bot hp)

private theorem le_antisymm {n : ℕ} {p q : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
    (h₁ : MatchKATEquiv n (.add p q) q) (h₂ : MatchKATEquiv n (.add q p) p) :
    MatchKATEquiv n p q :=
  h₂.symm.trans ((add_comm hq hp).trans h₁)

private theorem le_trans {n : ℕ} {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
    (hr : r.WellFormed n) (h₁ : MatchKATEquiv n (.add p q) q)
    (h₂ : MatchKATEquiv n (.add q r) r) :
    MatchKATEquiv n (.add p r) r := by
  have s1 := add_congr (refl hp) h₂.symm
  have s2 := (add_assoc hp hq hr).symm
  have s3 := add_congr h₁ (refl hr)
  exact s1.trans (s2.trans (s3.trans h₂))

private theorem add_le {n : ℕ} {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
    (hr : r.WellFormed n) (h₁ : MatchKATEquiv n (.add p r) r)
    (h₂ : MatchKATEquiv n (.add q r) r) :
    MatchKATEquiv n (.add (.add p q) r) r :=
  (add_assoc hp hq hr).trans ((add_congr (refl hp) h₂).trans h₁)

private theorem le_add_left {n : ℕ} {p q : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n) :
    MatchKATEquiv n (.add p (.add p q)) (.add p q) :=
  (add_assoc hp hp hq).symm.trans (add_congr (add_idem hp) (refl hq))

private theorem le_add_right {n : ℕ} {p q : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n) :
    MatchKATEquiv n (.add q (.add p q)) (.add p q) :=
  (add_congr (refl hq) (add_comm hp hq)).trans
    ((le_add_left hq hp).trans (add_comm hq hp))

private theorem mul_le_left {n : ℕ} {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
    (hr : r.WellFormed n) (h : MatchKATEquiv n (.add q r) r) :
    MatchKATEquiv n (.add (.mul p q) (.mul p r)) (.mul p r) :=
  (mul_add_distrib hp hq hr).symm.trans (mul_congr (refl hp) h)

private theorem top_le_star {n : ℕ} {p : MatchKAT} (hp : p.WellFormed n) :
    MatchKATEquiv n (.add (.top n) (.star p)) (.star p) := by
  have hps := wf_mul hp (wf_star hp)
  exact le_trans (MatchKAT.wellFormed_top n) (wf_add (MatchKAT.wellFormed_top n) hps)
    (wf_star hp) (le_add_left (MatchKAT.wellFormed_top n) hps) (star_unfold_left hp)

private theorem mul_star_le_star {n : ℕ} {p : MatchKAT} (hp : p.WellFormed n) :
    MatchKATEquiv n (.add (.mul p (.star p)) (.star p)) (.star p) := by
  have hps := wf_mul hp (wf_star hp)
  exact le_trans hps (wf_add (MatchKAT.wellFormed_top n) hps)
    (wf_star hp) (le_add_right (MatchKAT.wellFormed_top n) hps) (star_unfold_left hp)

private theorem pow_le_star {n : ℕ} {p : MatchKAT} (hp : p.WellFormed n) (k : ℕ) :
    MatchKATEquiv n (.add (MatchKAT.pow n p k) (.star p)) (.star p) := by
  induction k with
  | zero => exact top_le_star hp
  | succ k ih =>
    have hwf := MatchKAT.wellFormed_pow hp k
    exact le_trans (wf_mul hp hwf) (wf_mul hp (wf_star hp)) (wf_star hp)
      (mul_le_left hp hwf (wf_star hp) ih) (mul_star_le_star hp)

/-! ### Finite Sum and Product Algebra -/

private theorem sumList_append {n : ℕ} (xs ys : List MatchKAT)
    (hx : ∀ p ∈ xs, p.WellFormed n) (hy : ∀ p ∈ ys, p.WellFormed n) :
    MatchKATEquiv n (.add (.sumList n xs) (.sumList n ys)) (.sumList n (xs ++ ys)) := by
  induction xs with
  | nil => exact bot_add (MatchKAT.wellFormed_sumList n ys hy)
  | cons x xs ih =>
    have hx0 := hx x (by simp)
    have hxs : ∀ p ∈ xs, p.WellFormed n := fun p hp => hx p (by simp [hp])
    exact (add_assoc hx0 (MatchKAT.wellFormed_sumList n xs hxs)
      (MatchKAT.wellFormed_sumList n ys hy)).trans (add_congr (refl hx0) (ih hxs))

private theorem add_mem_sumList {n : ℕ} {p : MatchKAT} {ps : List MatchKAT}
    (hp : p.WellFormed n) (hps : ∀ x ∈ ps, x.WellFormed n) (hmem : p ∈ ps) :
    MatchKATEquiv n (.add p (.sumList n ps)) (.sumList n ps) := by
  induction ps with
  | nil => simp at hmem
  | cons x xs ih =>
    have hx := hps x (by simp)
    have hxs : ∀ z ∈ xs, z.WellFormed n := fun z hz => hps z (by simp [hz])
    have hsum := MatchKAT.wellFormed_sumList n xs hxs
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact (add_assoc hp hp hsum).symm.trans (add_congr (add_idem hp) (refl hsum))
    · exact (add_assoc hp hx hsum).symm.trans
        ((add_congr (add_comm hp hx) (refl hsum)).trans
          ((add_assoc hx hp hsum).trans (add_congr (refl hx) (ih hxs hmem'))))

private theorem sumList_le_of_subset {n : ℕ} (xs ys : List MatchKAT)
    (hx : ∀ p ∈ xs, p.WellFormed n) (hy : ∀ p ∈ ys, p.WellFormed n)
    (hsub : ∀ p ∈ xs, p ∈ ys) :
    MatchKATEquiv n (.add (.sumList n xs) (.sumList n ys)) (.sumList n ys) := by
  induction xs with
  | nil => exact bot_add (MatchKAT.wellFormed_sumList n ys hy)
  | cons x xs ih =>
    have hx0 := hx x (by simp)
    have hxs : ∀ p ∈ xs, p.WellFormed n := fun p hp => hx p (by simp [hp])
    exact (add_assoc hx0 (MatchKAT.wellFormed_sumList n xs hxs)
      (MatchKAT.wellFormed_sumList n ys hy)).trans
      ((add_congr (refl hx0) (ih hxs (fun p hp => hsub p (by simp [hp])))).trans
        (add_mem_sumList hx0 hy (hsub x (by simp))))

private theorem sumList_equiv_of_mem_iff {n : ℕ} (xs ys : List MatchKAT)
    (hx : ∀ p ∈ xs, p.WellFormed n) (hy : ∀ p ∈ ys, p.WellFormed n)
    (hiff : ∀ p, p ∈ xs ↔ p ∈ ys) :
    MatchKATEquiv n (.sumList n xs) (.sumList n ys) :=
  le_antisymm (MatchKAT.wellFormed_sumList n xs hx) (MatchKAT.wellFormed_sumList n ys hy)
    (sumList_le_of_subset xs ys hx hy (fun p hp => (hiff p).mp hp))
    (sumList_le_of_subset ys xs hy hx (fun p hp => (hiff p).mpr hp))

private theorem sumList_congr {n : ℕ} (xs ys : List MatchKAT) (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), MatchKATEquiv n xs[i] (ys[i]'(hlen ▸ hi))) :
    MatchKATEquiv n (.sumList n xs) (.sumList n ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact refl (MatchKAT.wellFormed_bot n)
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      exact add_congr (h 0 (by simp))
        (ih ys (Nat.succ.inj hlen) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)))

private theorem mul_sumList_left {n : ℕ} {p : MatchKAT} (hp : p.WellFormed n) (qs : List MatchKAT)
    (hqs : ∀ q ∈ qs, q.WellFormed n) :
    MatchKATEquiv n (.mul p (.sumList n qs)) (.sumList n (qs.map (.mul p))) := by
  induction qs with
  | nil => exact mul_bot hp
  | cons q qs ih =>
    have hq := hqs q (by simp)
    have hqs' : ∀ x ∈ qs, x.WellFormed n := fun x hx => hqs x (by simp [hx])
    exact (mul_add_distrib hp hq (MatchKAT.wellFormed_sumList n qs hqs')).trans
      (add_congr (refl (wf_mul hp hq)) (ih hqs'))

private theorem mul_sumList_right {n : ℕ} (ps : List MatchKAT) {q : MatchKAT} (hq : q.WellFormed n)
    (hps : ∀ p ∈ ps, p.WellFormed n) :
    MatchKATEquiv n (.mul (.sumList n ps) q) (.sumList n (ps.map (fun p => .mul p q))) := by
  induction ps with
  | nil => exact bot_mul hq
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hps' : ∀ x ∈ ps, x.WellFormed n := fun x hx => hps x (by simp [hx])
    exact (add_mul_distrib hp (MatchKAT.wellFormed_sumList n ps hps') hq).trans
      (add_congr (refl (wf_mul hp hq)) (ih hps'))

private theorem sumList_filter_bot {n : ℕ} (ps : List MatchKAT) (hps : ∀ p ∈ ps, p.WellFormed n) :
    MatchKATEquiv n (.sumList n ps) (.sumList n (ps.filter (fun p => decide (p ≠ .bot n)))) := by
  induction ps with
  | nil => exact refl (MatchKAT.wellFormed_bot n)
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hps' : ∀ x ∈ ps, x.WellFormed n := fun x hx => hps x (by simp [hx])
    by_cases hpb : p = .bot n
    · subst hpb
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      exact (bot_add (MatchKAT.wellFormed_sumList n ps hps')).trans (ih hps')
    · simp only [List.filter_cons, ne_eq, hpb, not_false_eq_true, decide_true, ↓reduceIte]
      exact add_congr (refl hp) (ih hps')

private theorem sumList_flatMap {n : ℕ} (ls : List (List MatchKAT))
    (hls : ∀ l ∈ ls, ∀ p ∈ l, p.WellFormed n) :
    MatchKATEquiv n (.sumList n (ls.map (MatchKAT.sumList n))) (.sumList n ls.flatten) := by
  induction ls with
  | nil => exact refl (MatchKAT.wellFormed_bot n)
  | cons l ls ih =>
    have hl := hls l (by simp)
    have hls' : ∀ m ∈ ls, ∀ p ∈ m, p.WellFormed n := fun m hm => hls m (by simp [hm])
    have hflat : ∀ p ∈ ls.flatten, p.WellFormed n := by
      intro p hp; rcases List.mem_flatten.mp hp with ⟨m, hm, hpm⟩; exact hls' m hm p hpm
    exact (add_congr (refl (MatchKAT.wellFormed_sumList n l hl)) (ih hls')).trans
      (sumList_append l ls.flatten hl hflat)

private theorem sumList_le_of_forall {n : ℕ} (ps : List MatchKAT) {r : MatchKAT}
    (hps : ∀ p ∈ ps, p.WellFormed n) (hr : r.WellFormed n)
    (h : ∀ p ∈ ps, MatchKATEquiv n (.add p r) r) :
    MatchKATEquiv n (.add (.sumList n ps) r) r := by
  induction ps with
  | nil => exact bot_add hr
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hps' : ∀ x ∈ ps, x.WellFormed n := fun x hx => hps x (by simp [hx])
    exact add_le hp (MatchKAT.wellFormed_sumList n ps hps') hr
      (h p (by simp)) (ih hps' (fun x hx => h x (by simp [hx])))

private theorem test_sumList {n : ℕ} (es : List MatchExpr)
    (hwf : ∀ e ∈ es, e.WellFormed) (hw : ∀ e ∈ es, e.width = n) :
    MatchKATEquiv n (.test (.sumList n es)) (.sumList n (es.map MatchKAT.test)) := by
  induction es with
  | nil => exact refl (MatchKAT.wellFormed_bot n)
  | cons e es ih =>
    have he := hwf e (by simp)
    have hwe := hw e (by simp)
    have hes_wf : ∀ x ∈ es, x.WellFormed := fun x hx => hwf x (by simp [hx])
    have hes_w : ∀ x ∈ es, x.width = n := fun x hx => hw x (by simp [hx])
    have hsum_wf := MatchExpr.wellFormed_sumList n es hes_wf hes_w
    have hsum_w := MatchExpr.width_sumList n es hes_w
    have hte : (MatchKAT.test e).WellFormed n := ⟨he, hwe⟩
    exact (test_add he hsum_wf hwe hsum_w).trans (add_congr (refl hte) (ih hes_wf hes_w))

private theorem test_interList {n : ℕ} (es : List MatchExpr)
    (hwf : ∀ e ∈ es, e.WellFormed) (hw : ∀ e ∈ es, e.width = n) :
    MatchKATEquiv n (.test (.interList n es)) (.prodList n (es.map MatchKAT.test)) := by
  induction es with
  | nil => exact refl (MatchKAT.wellFormed_top n)
  | cons e es ih =>
    have he := hwf e (by simp)
    have hwe := hw e (by simp)
    have hes_wf : ∀ x ∈ es, x.WellFormed := fun x hx => hwf x (by simp [hx])
    have hes_w : ∀ x ∈ es, x.width = n := fun x hx => hw x (by simp [hx])
    have hinter_wf := MatchExpr.wellFormed_interList n es hes_wf hes_w
    have hinter_w := MatchExpr.width_interList n es hes_w
    have hte : (MatchKAT.test e).WellFormed n := ⟨he, hwe⟩
    exact (test_inter he hinter_wf hwe hinter_w).trans
      (mul_congr (refl hte) (ih hes_wf hes_w))

/-! ### Complete-Test and Complete-Assignment Algebra -/

private def partialTest (n : ℕ) (π : Packet n) (l : List (Fin n)) : MatchKAT :=
  MatchKAT.prodList n (l.map fun i => .bitTest n i.val (π i))

private def partialAssign (n : ℕ) (π : Packet n) (l : List (Fin n)) : MatchKAT :=
  MatchKAT.prodList n (l.map fun i => .assign i.val (π i))

private theorem wellFormed_partialTest (n : ℕ) (π : Packet n) (l : List (Fin n)) :
    (partialTest n π l).WellFormed n := by
  refine MatchKAT.wellFormed_prodList n _ (fun p hp => ?_)
  rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
  exact MatchKAT.wellFormed_bitTest i.isLt _

private theorem wellFormed_partialAssign (n : ℕ) (π : Packet n) (l : List (Fin n)) :
    (partialAssign n π l).WellFormed n := by
  refine MatchKAT.wellFormed_prodList n _ (fun p hp => ?_)
  rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
  exact wf_assign i.isLt _

private theorem completeTest_equiv_partialTest (n : ℕ) (π : Packet n) :
    MatchKATEquiv n (.completeTest n π) (partialTest n π (List.finRange n)) := by
  let es := (List.finRange n).map fun i => MatchExpr.bitTest n i.val (π i)
  have hwf : ∀ e ∈ es, e.WellFormed := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    exact MatchExpr.wellFormed_bitTest n i.val _
  have hw : ∀ e ∈ es, e.width = n := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    exact MatchExpr.width_bitTest i.isLt _
  have heval : (MatchExpr.literal (List.ofFn π)).eval = (MatchExpr.interList n es).eval := by
    ext w
    simp only [MatchExpr.eval_literal, Set.mem_singleton_iff, MatchExpr.mem_eval_interList, es,
      List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · rintro rfl
      refine ⟨by simp, fun i => (MatchExpr.mem_eval_bitTest i.isLt (π i) _).mpr ⟨by simp, by simp⟩⟩
    · rintro ⟨hlen, hall⟩
      apply List.ext_getElem (by simp [hlen])
      intro k hk₁ hk₂
      have hbit := (MatchExpr.mem_eval_bitTest (by omega : k < n) (π ⟨k, by omega⟩) w).mp
        (hall ⟨k, by omega⟩)
      simpa using hbit.2
  have hme := MatchExprEquiv.complete (MatchExpr.wellFormed_literal _)
    (MatchExpr.wellFormed_interList n es hwf hw)
    (by rw [MatchExpr.width_literal, List.length_ofFn, MatchExpr.width_interList n es hw]) heval
  have h1 : MatchKATEquiv n (.test (.literal (List.ofFn π))) (.test (.interList n es)) :=
    test_equiv hme (by simp)
  have h2 := test_interList es hwf hw
  have hmap : es.map MatchKAT.test =
      (List.finRange n).map fun i => MatchKAT.bitTest n i.val (π i) := by
    simp [es, List.map_map, Function.comp_def, MatchKAT.bitTest_eq_test]
  simpa [MatchKAT.completeTest_eq_test, partialTest, hmap] using h1.trans h2

private theorem assign_mul_partialTest_of_notMem {n : ℕ} {i : Fin n} (b : Bool)
    (π : Packet n) {l : List (Fin n)} (hi : i ∉ l) :
    MatchKATEquiv n (.mul (.assign i.val b) (partialTest n π l))
      (.mul (partialTest n π l) (.assign i.val b)) := by
  have ha := wf_assign i.isLt b
  induction l with
  | nil => exact (mul_top ha).trans (top_mul ha).symm
  | cons j l ih =>
    have hne : i.val ≠ j.val := fun h => hi (by rw [Fin.ext h]; exact List.mem_cons_self)
    have hil : i ∉ l := fun h => hi (List.mem_cons_of_mem j h)
    have hjb := MatchKAT.wellFormed_bitTest j.isLt (π j)
    have hpt := wellFormed_partialTest n π l
    exact (mul_assoc ha hjb hpt).symm.trans
      ((mul_congr (pa_mod_filter_comm i.isLt j.isLt hne b (π j)) (refl hpt)).trans
        ((mul_assoc hjb ha hpt).trans
          ((mul_congr (refl hjb) (ih hil)).trans (mul_assoc hjb hpt ha).symm)))

private theorem assign_mul_partialAssign_of_notMem {n : ℕ} {i : Fin n} (b : Bool)
    (π : Packet n) {l : List (Fin n)} (hi : i ∉ l) :
    MatchKATEquiv n (.mul (.assign i.val b) (partialAssign n π l))
      (.mul (partialAssign n π l) (.assign i.val b)) := by
  have ha := wf_assign i.isLt b
  induction l with
  | nil => exact (mul_top ha).trans (top_mul ha).symm
  | cons j l ih =>
    have hne : i.val ≠ j.val := fun h => hi (by rw [Fin.ext h]; exact List.mem_cons_self)
    have hil : i ∉ l := fun h => hi (List.mem_cons_of_mem j h)
    have hja := wf_assign j.isLt (π j)
    have hpa := wellFormed_partialAssign n π l
    exact (mul_assoc ha hja hpa).symm.trans
      ((mul_congr (pa_mod_mod_comm i.isLt j.isLt hne b (π j)) (refl hpa)).trans
        ((mul_assoc hja ha hpa).trans
          ((mul_congr (refl hja) (ih hil)).trans (mul_assoc hja hpa ha).symm)))

private theorem partialAssign_mul_bitTest_of_notMem {n : ℕ} (π : Packet n) {i : Fin n} (b : Bool)
    {l : List (Fin n)} (hi : i ∉ l) :
    MatchKATEquiv n (.mul (partialAssign n π l) (.bitTest n i.val b))
      (.mul (.bitTest n i.val b) (partialAssign n π l)) := by
  have hib := MatchKAT.wellFormed_bitTest i.isLt b
  induction l with
  | nil => exact (top_mul hib).trans (mul_top hib).symm
  | cons j l ih =>
    have hjne : j.val ≠ i.val := fun h => hi (by rw [Fin.ext h.symm]; exact List.mem_cons_self)
    have hil : i ∉ l := fun h => hi (List.mem_cons_of_mem j h)
    have hja := wf_assign j.isLt (π j)
    have hpa := wellFormed_partialAssign n π l
    exact (mul_assoc hja hpa hib).trans
      ((mul_congr (refl hja) (ih hil)).trans
        ((mul_assoc hja hib hpa).symm.trans
          ((mul_congr (pa_mod_filter_comm j.isLt i.isLt hjne (π j) b) (refl hpa)).trans
            (mul_assoc hib hja hpa))))

private theorem partialTest_mul_partialAssign {n : ℕ} (π : Packet n) {l : List (Fin n)}
    (hl : l.Nodup) :
    MatchKATEquiv n (.mul (partialTest n π l) (partialAssign n π l)) (partialTest n π l) := by
  induction l with
  | nil => exact top_mul (MatchKAT.wellFormed_top n)
  | cons i l ih =>
    rcases List.nodup_cons.mp hl with ⟨hil, hln⟩
    have hib := MatchKAT.wellFormed_bitTest i.isLt (π i)
    have hia := wf_assign i.isLt (π i)
    have hpt := wellFormed_partialTest n π l
    have hpa := wellFormed_partialAssign n π l
    have s1 := mul_assoc hib hpt (wf_mul hia hpa)
    have s2 := (mul_assoc hpt hia hpa).symm
    have s3 := mul_congr (assign_mul_partialTest_of_notMem (π i) π hil).symm (refl hpa)
    have s4 := mul_assoc hia hpt hpa
    have s5 := (mul_assoc hib hia (wf_mul hpt hpa)).symm
    have s6 := mul_congr (pa_filter_mod i.isLt (π i)) (ih hln)
    exact s1.trans ((mul_congr (refl hib) (s2.trans (s3.trans s4))).trans (s5.trans s6))

private theorem partialAssign_mul_partialAssign {n : ℕ} (π π' : Packet n) {l : List (Fin n)}
    (hl : l.Nodup) :
    MatchKATEquiv n (.mul (partialAssign n π l) (partialAssign n π' l)) (partialAssign n π' l) := by
  induction l with
  | nil => exact top_mul (MatchKAT.wellFormed_top n)
  | cons i l ih =>
    rcases List.nodup_cons.mp hl with ⟨hil, hln⟩
    have hia := wf_assign i.isLt (π i)
    have hia' := wf_assign i.isLt (π' i)
    have hpa := wellFormed_partialAssign n π l
    have hpa' := wellFormed_partialAssign n π' l
    have s1 := mul_assoc hia hpa (wf_mul hia' hpa')
    have s2 := (mul_assoc hpa hia' hpa').symm
    have s3 := mul_congr (assign_mul_partialAssign_of_notMem (π' i) π hil).symm (refl hpa')
    have s4 := mul_assoc hia' hpa hpa'
    have s5 := (mul_assoc hia hia' (wf_mul hpa hpa')).symm
    have s6 := mul_congr (pa_mod_mod i.isLt (π i) (π' i)) (ih hln)
    exact s1.trans ((mul_congr (refl hia) (s2.trans (s3.trans s4))).trans (s5.trans s6))

private theorem bitTest_mul_bitTest_ne {n i : ℕ} (hi : i < n) {k k' : Bool} (hne : k ≠ k') :
    MatchKATEquiv n (.mul (.bitTest n i k) (.bitTest n i k')) (.bot n) := by
  have h1 := (test_inter (MatchExpr.wellFormed_bitTest n i k)
    (MatchExpr.wellFormed_bitTest n i k') (MatchExpr.width_bitTest hi k)
    (MatchExpr.width_bitTest hi k')).symm
  have heval : (MatchExpr.inter (.bitTest n i k) (.bitTest n i k')).eval =
      (MatchExpr.bot n).eval := by
    ext w
    simp only [MatchExpr.eval_inter, MatchExpr.eval_bot, Set.mem_inter_iff,
      MatchExpr.mem_eval_bitTest hi, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, h1'⟩ ⟨_, h2'⟩
    exact hne (h1'.symm.trans h2')
  have hwf_int : (MatchExpr.inter (.bitTest n i k) (.bitTest n i k')).WellFormed :=
    ⟨MatchExpr.wellFormed_bitTest n i k, MatchExpr.wellFormed_bitTest n i k',
      (MatchExpr.width_bitTest hi k).trans (MatchExpr.width_bitTest hi k').symm⟩
  have hme := MatchExprEquiv.complete hwf_int (MatchExpr.wellFormed_bot n)
    (MatchExpr.width_bitTest hi k) heval
  exact h1.trans (test_equiv hme (MatchExpr.width_bitTest hi k))

private theorem partialAssign_mul_partialTest {n : ℕ} (π π' : Packet n) {l : List (Fin n)}
    (hl : l.Nodup) :
    MatchKATEquiv n (.mul (partialAssign n π l) (partialTest n π' l))
      (if ∀ i ∈ l, π i = π' i then partialAssign n π l else .bot n) := by
  induction l with
  | nil =>
    split_ifs with h
    · exact top_mul (MatchKAT.wellFormed_top n)
    · exact absurd (fun _ hm => nomatch hm) h
  | cons i l ih =>
    rcases List.nodup_cons.mp hl with ⟨hil, hln⟩
    have hia := wf_assign i.isLt (π i)
    have hib := MatchKAT.wellFormed_bitTest i.isLt (π' i)
    have hpa := wellFormed_partialAssign n π l
    have hpt := wellFormed_partialTest n π' l
    have s1 := mul_assoc hia hpa (wf_mul hib hpt)
    have s2 := (mul_assoc hpa hib hpt).symm
    have s3 := mul_congr (partialAssign_mul_bitTest_of_notMem π (π' i) hil) (refl hpt)
    have s4 := mul_assoc hib hpa hpt
    have s5 := (mul_assoc hia hib (wf_mul hpa hpt)).symm
    have hmid := s1.trans ((mul_congr (refl hia) (s2.trans (s3.trans s4))).trans s5)
    by_cases heq : π i = π' i
    · have hrec := ih hln
      split_ifs at hrec ⊢ with h1 h2 h2
      · have habs : MatchKATEquiv n (.mul (.assign i.val (π i)) (.bitTest n i.val (π' i)))
            (.assign i.val (π i)) := by rw [← heq]; exact pa_mod_filter i.isLt (π i)
        exact hmid.trans (mul_congr habs hrec)
      · exact absurd (fun j hj => h1 j (List.mem_cons_of_mem i hj)) h2
      · exact absurd (fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hjl
          · exact heq
          · exact h2 j hjl) h1
      · exact hmid.trans ((mul_congr (refl (wf_mul hia hib)) hrec).trans
          (mul_bot (wf_mul hia hib)))
    · split_ifs with h2
      · exact absurd (h2 i List.mem_cons_self) heq
      · have hkill : MatchKATEquiv n (.mul (.assign i.val (π i)) (.bitTest n i.val (π' i)))
            (.bot n) :=
          (mul_congr (pa_mod_filter i.isLt (π i)).symm (refl hib)).trans
            ((mul_assoc hia (MatchKAT.wellFormed_bitTest i.isLt (π i)) hib).trans
              ((mul_congr (refl hia) (bitTest_mul_bitTest_ne i.isLt heq)).trans (mul_bot hia)))
        exact hmid.trans ((mul_congr hkill (refl (wf_mul hpa hpt))).trans
          (bot_mul (wf_mul hpa hpt)))

private theorem partialAssign_congr {n : ℕ} {π π' : Packet n} {l : List (Fin n)}
    (h : ∀ j ∈ l, π j = π' j) : partialAssign n π l = partialAssign n π' l := by
  simp only [partialAssign]
  congr 1
  exact List.map_congr_left (fun j hj => by rw [h j hj])

private theorem partialTest_mul_assign_mem {n : ℕ} (π : Packet n) {i : Fin n} (b : Bool)
    {l : List (Fin n)} (hl : l.Nodup) (hi : i ∈ l) :
    MatchKATEquiv n (.mul (partialTest n π l) (.assign i.val b))
      (.mul (partialTest n π l) (partialAssign n (Function.update π i b) l)) := by
  have hia := wf_assign i.isLt b
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.nodup_cons.mp hl with ⟨hjl, hln⟩
    have hjb := MatchKAT.wellFormed_bitTest j.isLt (π j)
    have hpt := wellFormed_partialTest n π l
    rcases List.mem_cons.mp hi with rfl | hil
    · have hpa_eq : partialAssign n (Function.update π i b) l = partialAssign n π l :=
        partialAssign_congr fun k hk =>
          Function.update_of_ne (fun h => hjl (by rw [← h]; exact hk)) b π
      have hpa := wellFormed_partialAssign n π l
      have s1 := mul_assoc hjb hpt hia
      have s2 := mul_congr (refl hjb) (assign_mul_partialTest_of_notMem b π hjl).symm
      have s3 := mul_congr (refl hjb)
        (mul_congr (refl hia) (partialTest_mul_partialAssign π hln).symm)
      have s4 := (mul_assoc hia hpt hpa).symm
      have s5 := mul_congr (assign_mul_partialTest_of_notMem b π hjl) (refl hpa)
      have s6 := mul_assoc hpt hia hpa
      have s7 := (mul_assoc hjb hpt (wf_mul hia hpa)).symm
      have hres := s1.trans (s2.trans (s3.trans ((mul_congr (refl hjb)
        (s4.trans (s5.trans s6))).trans s7)))
      change MatchKATEquiv n
        (.mul (.mul (.bitTest n i.val (π i)) (partialTest n π l)) (.assign i.val b))
        (.mul (.mul (.bitTest n i.val (π i)) (partialTest n π l))
          (.mul (.assign i.val (Function.update π i b i))
            (partialAssign n (Function.update π i b) l)))
      rw [Function.update_self, hpa_eq]
      exact hres
    · have hne : j ≠ i := fun h => hjl (h ▸ hil)
      have hupd_j : Function.update π i b j = π j := Function.update_of_ne hne b π
      have hja := wf_assign j.isLt (π j)
      have hpa_l := wellFormed_partialAssign n (Function.update π i b) l
      have s1 := mul_assoc hjb hpt hia
      have s2 := mul_congr (refl hjb) (ih hln hil)
      have s3 := mul_congr (pa_filter_mod j.isLt (π j)).symm (refl (wf_mul hpt hpa_l))
      have s4 := mul_assoc hjb hja (wf_mul hpt hpa_l)
      have s5 := (mul_assoc hja hpt hpa_l).symm
      have s6 := mul_congr (assign_mul_partialTest_of_notMem (π j) π hjl) (refl hpa_l)
      have s7 := mul_assoc hpt hja hpa_l
      have s8 := (mul_assoc hjb hpt (wf_mul hja hpa_l)).symm
      have hres := s1.trans (s2.trans (s3.trans (s4.trans
        ((mul_congr (refl hjb) (s5.trans (s6.trans s7))).trans s8))))
      simpa [partialTest, partialAssign, hupd_j] using hres

private theorem completeTest_mul_completeAssign_self (n : ℕ) (π : Packet n) :
    MatchKATEquiv n (.mul (.completeTest n π) (.completeAssign n π)) (.completeTest n π) := by
  have hct := completeTest_equiv_partialTest n π
  exact (mul_congr hct (refl (MatchKAT.wellFormed_completeAssign n π))).trans
    ((partialTest_mul_partialAssign π (List.nodup_finRange n)).trans hct.symm)

private theorem completeAssign_mul_completeAssign (n : ℕ) (π π' : Packet n) :
    MatchKATEquiv n (.mul (.completeAssign n π) (.completeAssign n π')) (.completeAssign n π') :=
  partialAssign_mul_partialAssign π π' (List.nodup_finRange n)

private theorem completeAssign_mul_completeTest (n : ℕ) (π π' : Packet n) :
    MatchKATEquiv n (.mul (.completeAssign n π) (.completeTest n π'))
      (if π = π' then .completeAssign n π else .bot n) := by
  have hct := completeTest_equiv_partialTest n π'
  have h := partialAssign_mul_partialTest π π' (List.nodup_finRange n)
  have hiff : (∀ i ∈ List.finRange n, π i = π' i) ↔ π = π' := by
    simp [funext_iff]
  have hrhs : (if ∀ i ∈ List.finRange n, π i = π' i then partialAssign n π (List.finRange n)
      else MatchKAT.bot n) = (if π = π' then .completeAssign n π else .bot n) := by
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  rw [hrhs] at h
  exact (mul_congr (refl (MatchKAT.wellFormed_completeAssign n π)) hct).trans h

private theorem completeTest_mul_assign (n : ℕ) (π : Packet n) (i : Fin n) (b : Bool) :
    MatchKATEquiv n (.mul (.completeTest n π) (.assign i.val b))
      (.mul (.completeTest n π) (.completeAssign n (Function.update π i b))) := by
  have hct := completeTest_equiv_partialTest n π
  exact (mul_congr hct (refl (wf_assign i.isLt b))).trans
    ((partialTest_mul_assign_mem π b (List.nodup_finRange n) (List.mem_finRange i)).trans
      (mul_congr hct.symm (refl (MatchKAT.wellFormed_completeAssign n _))))

/-! ### Normal Form and Completeness Proof -/

/-- Enumeration of all `2^n` packets of width `n`. -/
@[expose] def allPackets (n : ℕ) : List (Packet n) :=
  (MatchExpr.allWords n).map (fun w i => w.getD i.val false)

theorem mem_allPackets (n : ℕ) (π : Packet n) : π ∈ allPackets n := by
  refine List.mem_map.mpr ⟨List.ofFn π, MatchExpr.mem_allWords_iff.mpr (List.length_ofFn), ?_⟩
  funext i
  simp [List.getD_eq_getElem?_getD]

private def allPairs (n : ℕ) : List (Packet n × Packet n) :=
  (allPackets n).flatMap fun π => (allPackets n).map (π, ·)

private def relNFList (n : ℕ) (f : Packet n → Packet n → Bool) : List MatchKAT :=
  ((allPairs n).filter fun p => f p.1 p.2).map fun p =>
    .mul (.completeTest n p.1) (.completeAssign n p.2)

private def relNF (n : ℕ) (f : Packet n → Packet n → Bool) : MatchKAT :=
  MatchKAT.sumList n (relNFList n f)

private theorem mem_relNFList_iff {n : ℕ} {f : Packet n → Packet n → Bool} {x : MatchKAT} :
    x ∈ relNFList n f ↔
      ∃ π π', f π π' = true ∧ x = .mul (.completeTest n π) (.completeAssign n π') := by
  simp only [relNFList, allPairs, List.mem_map, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨⟨π, π'⟩, ⟨_, hf⟩, rfl⟩; exact ⟨π, π', hf, rfl⟩
  · rintro ⟨π, π', hf, rfl⟩
    exact ⟨(π, π'), ⟨⟨π, mem_allPackets n π, π', mem_allPackets n π', rfl⟩, hf⟩, rfl⟩

private theorem wellFormed_relNFList (n : ℕ) (f : Packet n → Packet n → Bool) :
    ∀ x ∈ relNFList n f, x.WellFormed n := by
  intro x hx
  rcases mem_relNFList_iff.mp hx with ⟨_, _, _, rfl⟩
  exact wf_mul (MatchKAT.wellFormed_completeTest n _) (MatchKAT.wellFormed_completeAssign n _)

private theorem wellFormed_relNF (n : ℕ) (f : Packet n → Packet n → Bool) :
    (relNF n f).WellFormed n :=
  MatchKAT.wellFormed_sumList n _ (wellFormed_relNFList n f)

private theorem relNF_le_of_imp {n : ℕ} {f g : Packet n → Packet n → Bool}
    (himp : ∀ π π', f π π' = true → g π π' = true) :
    MatchKATEquiv n (.add (relNF n f) (relNF n g)) (relNF n g) :=
  sumList_le_of_subset _ _ (wellFormed_relNFList n f) (wellFormed_relNFList n g) fun x hx => by
    rcases mem_relNFList_iff.mp hx with ⟨π, π', hf, rfl⟩
    exact mem_relNFList_iff.mpr ⟨π, π', himp π π' hf, rfl⟩

private theorem relNF_congr {n : ℕ} {f g : Packet n → Packet n → Bool}
    (hiff : ∀ π π', f π π' = true ↔ g π π' = true) :
    MatchKATEquiv n (relNF n f) (relNF n g) :=
  le_antisymm (wellFormed_relNF n f) (wellFormed_relNF n g)
    (relNF_le_of_imp fun π π' h => (hiff π π').mp h)
    (relNF_le_of_imp fun π π' h => (hiff π π').mpr h)

private theorem relNF_add {n : ℕ} (f g : Packet n → Packet n → Bool) :
    MatchKATEquiv n (.add (relNF n f) (relNF n g)) (relNF n fun π π' => f π π' || g π π') := by
  refine (sumList_append _ _ (wellFormed_relNFList n f) (wellFormed_relNFList n g)).trans
    (sumList_equiv_of_mem_iff _ _
      (fun x hx => (List.mem_append.mp hx).elim
        (wellFormed_relNFList n f x) (wellFormed_relNFList n g x))
      (wellFormed_relNFList n _) fun x => ?_)
  simp only [List.mem_append, mem_relNFList_iff, Bool.or_eq_true]
  constructor
  · rintro (⟨π, π', h, rfl⟩ | ⟨π, π', h, rfl⟩)
    · exact ⟨π, π', Or.inl h, rfl⟩
    · exact ⟨π, π', Or.inr h, rfl⟩
  · rintro ⟨π, π', h | h, rfl⟩
    · exact Or.inl ⟨π, π', h, rfl⟩
    · exact Or.inr ⟨π, π', h, rfl⟩

private theorem atom_mul_atom (n : ℕ) (π₁ π₂ π₃ π₄ : Packet n) :
    MatchKATEquiv n
      (.mul (.mul (.completeTest n π₁) (.completeAssign n π₂))
            (.mul (.completeTest n π₃) (.completeAssign n π₄)))
      (if π₂ = π₃ then .mul (.completeTest n π₁) (.completeAssign n π₄) else .bot n) := by
  have ht₁ := MatchKAT.wellFormed_completeTest n π₁
  have ha₂ := MatchKAT.wellFormed_completeAssign n π₂
  have ht₃ := MatchKAT.wellFormed_completeTest n π₃
  have ha₄ := MatchKAT.wellFormed_completeAssign n π₄
  have s1 := mul_assoc ht₁ ha₂ (wf_mul ht₃ ha₄)
  have s2 := (mul_assoc ha₂ ht₃ ha₄).symm
  have s3 := mul_congr (completeAssign_mul_completeTest n π₂ π₃) (refl ha₄)
  by_cases h : π₂ = π₃
  · subst h
    simp only [↓reduceIte] at s3 ⊢
    exact s1.trans (mul_congr (refl ht₁) (s2.trans (s3.trans
      (completeAssign_mul_completeAssign n π₂ π₄))))
  · simp only [h, ↓reduceIte] at s3 ⊢
    exact s1.trans ((mul_congr (refl ht₁) (s2.trans (s3.trans (bot_mul ha₄)))).trans (mul_bot ht₁))

private theorem relNF_mul {n : ℕ} (f g : Packet n → Packet n → Bool) :
    MatchKATEquiv n (.mul (relNF n f) (relNF n g))
      (relNF n fun π π' => (allPackets n).any fun σ => f π σ && g σ π') := by
  let L₁ := (allPairs n).filter fun p => f p.1 p.2
  let L₂ := (allPairs n).filter fun p => g p.1 p.2
  let mkA : Packet n × Packet n → MatchKAT :=
    fun p => .mul (.completeTest n p.1) (.completeAssign n p.2)
  have s1 := mul_sumList_right (relNFList n f) (wellFormed_relNF n g) (wellFormed_relNFList n f)
  let row : Packet n × Packet n → List MatchKAT := fun p =>
    L₂.map fun q => if p.2 = q.1 then mkA (p.1, q.2) else .bot n
  have hrow : ∀ p ∈ L₁, MatchKATEquiv n (.mul (mkA p) (relNF n g)) (.sumList n (row p)) := by
    intro p _
    have hp := wf_mul (MatchKAT.wellFormed_completeTest n p.1)
      (MatchKAT.wellFormed_completeAssign n p.2)
    have t1 := mul_sumList_left hp (relNFList n g) (wellFormed_relNFList n g)
    refine t1.trans (sumList_congr _ _ (by simp [relNFList, row, L₂]) fun i hi => ?_)
    have hi' : i < L₂.length := by simpa [relNFList, L₂] using hi
    simp only [relNFList, row, List.getElem_map]
    exact atom_mul_atom n p.1 p.2 L₂[i].1 L₂[i].2
  have s2 : MatchKATEquiv n
      (.sumList n ((relNFList n f).map (fun x => .mul x (relNF n g))))
      (.sumList n ((L₁.map row).map (MatchKAT.sumList n))) := by
    refine sumList_congr _ _ (by simp [relNFList, L₁]) fun i hi => ?_
    have hi' : i < L₁.length := by simpa [relNFList, L₁] using hi
    simp only [relNFList, List.getElem_map]
    exact hrow L₁[i] (List.getElem_mem hi')
  have hwf_rows : ∀ l ∈ L₁.map row, ∀ x ∈ l, x.WellFormed n := by
    intro l hl x hx
    rcases List.mem_map.mp hl with ⟨p, _, rfl⟩
    rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
    split
    · exact wf_mul (MatchKAT.wellFormed_completeTest n p.1)
        (MatchKAT.wellFormed_completeAssign n q.2)
    · exact MatchKAT.wellFormed_bot n
  have s3 := sumList_flatMap (L₁.map row) hwf_rows
  have hwf_flat : ∀ x ∈ (L₁.map row).flatten, x.WellFormed n := by
    intro x hx; rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩; exact hwf_rows l hl x hxl
  have s4 := sumList_filter_bot (L₁.map row).flatten hwf_flat
  have hiff : ∀ x, x ∈ (L₁.map row).flatten.filter (fun p => decide (p ≠ .bot n)) ↔
      x ∈ relNFList n (fun π π' => (allPackets n).any fun σ => f π σ && g σ π') := by
    intro x
    rw [mem_relNFList_iff]
    simp only [List.mem_filter, List.mem_flatten, List.mem_map, decide_eq_true_eq,
      List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨l, ⟨p, hp, rfl⟩, hxl⟩, hnb⟩
      rcases List.mem_map.mp hxl with ⟨q, hq, rfl⟩
      by_cases hpq : p.2 = q.1
      · simp only [hpq, ↓reduceIte]
        have hf : f p.1 q.1 = true := by rw [← hpq]; exact (List.mem_filter.mp hp).2
        have hg : g q.1 q.2 = true := (List.mem_filter.mp hq).2
        exact ⟨p.1, q.2, ⟨q.1, mem_allPackets n q.1, hf, hg⟩, rfl⟩
      · simp [hpq] at hnb
    · rintro ⟨π, π', ⟨σ, _, hf, hg⟩, rfl⟩
      have hp : (π, σ) ∈ L₁ := List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr
            ⟨π, mem_allPackets n π, List.mem_map.mpr ⟨σ, mem_allPackets n σ, rfl⟩⟩, hf⟩
      have hq : (σ, π') ∈ L₂ := List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr
            ⟨σ, mem_allPackets n σ, List.mem_map.mpr ⟨π', mem_allPackets n π', rfl⟩⟩, hg⟩
      refine ⟨⟨row (π, σ), ⟨(π, σ), hp, rfl⟩,
        List.mem_map.mpr ⟨(σ, π'), hq, by simp [mkA]⟩⟩, ?_⟩
      simp [MatchKAT.bot_eq_test]
  have s5 := sumList_equiv_of_mem_iff _ _
    (fun x hx => hwf_flat x (List.mem_of_mem_filter hx)) (wellFormed_relNFList n _) hiff
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

private theorem top_equiv_sum_completeTest (n : ℕ) :
    MatchKATEquiv n (.top n) (.sumList n ((allPackets n).map (MatchKAT.completeTest n))) := by
  have heval : (MatchExpr.top n).eval =
      (MatchExpr.sumList n ((allPackets n).map fun π => .literal (List.ofFn π))).eval := by
    ext w
    simp only [MatchExpr.eval_top, Set.mem_ofPred_eq, MatchExpr.mem_eval_sumList, List.mem_map]
    constructor
    · intro hlen
      let π : Packet n := fun i => w[i.val]'(by omega)
      have hof : List.ofFn π = w := by
        apply List.ext_getElem (by simp [hlen]); intro k _ _; simp [π]
      exact ⟨.literal (List.ofFn π), ⟨π, mem_allPackets n π, rfl⟩, by simp [hof]⟩
    · rintro ⟨_, ⟨π, _, rfl⟩, hw⟩
      rw [MatchExpr.eval_literal, Set.mem_singleton_iff] at hw
      simp [hw]
  have hwf_lits : ∀ e ∈ (allPackets n).map (fun π => MatchExpr.literal (List.ofFn π)),
      e.WellFormed := by
    intro e he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
  have hw_lits : ∀ e ∈ (allPackets n).map (fun π => MatchExpr.literal (List.ofFn π)),
      e.width = n := by
    intro e he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩; simp
  have h1 := test_equiv (MatchExprEquiv.complete (MatchExpr.wellFormed_top n)
    (MatchExpr.wellFormed_sumList n _ hwf_lits hw_lits)
    ((MatchExpr.width_top n).trans (MatchExpr.width_sumList n _ hw_lits).symm) heval)
    (MatchExpr.width_top n)
  have h2 := test_sumList _ hwf_lits hw_lits
  have hmap : ((allPackets n).map fun π => MatchExpr.literal (List.ofFn π)).map MatchKAT.test =
      (allPackets n).map (MatchKAT.completeTest n) := by
    simp [List.map_map, Function.comp_def, MatchKAT.completeTest_eq_test]
  rw [hmap] at h2
  exact h1.trans h2

private theorem top_equiv_relNF_eq (n : ℕ) :
    MatchKATEquiv n (.top n) (relNF n fun π π' => decide (π' = π)) := by
  have h12 := top_equiv_sum_completeTest n
  have h3 : MatchKATEquiv n (.sumList n ((allPackets n).map (MatchKAT.completeTest n)))
      (.sumList n ((allPackets n).map fun π =>
        .mul (.completeTest n π) (.completeAssign n π))) := by
    refine sumList_congr _ _ (by simp) fun i hi => ?_
    have hi' : i < (allPackets n).length := by simpa using hi
    simp only [List.getElem_map]
    exact (completeTest_mul_completeAssign_self n (allPackets n)[i]).symm
  have hwf_a : ∀ x ∈ (allPackets n).map (fun π =>
      MatchKAT.mul (.completeTest n π) (.completeAssign n π)), x.WellFormed n := by
    intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    exact wf_mul (MatchKAT.wellFormed_completeTest n _) (MatchKAT.wellFormed_completeAssign n _)
  have h4 := sumList_equiv_of_mem_iff _ (relNFList n fun π π' => decide (π' = π))
    hwf_a (wellFormed_relNFList n _) fun x => by
    rw [mem_relNFList_iff]
    simp only [List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨π, _, rfl⟩; exact ⟨π, π, rfl, rfl⟩
    · rintro ⟨π, π', h, rfl⟩; subst π'; exact ⟨π, mem_allPackets n π, rfl⟩
  exact h12.trans (h3.trans h4)

private noncomputable def relBool (n : ℕ) (e : MatchKAT) (π π' : Packet n) : Bool :=
  @decide (MatchKAT.rel n e π π') (Classical.propDecidable _)

private theorem relBool_eq_true_iff (n : ℕ) (e : MatchKAT) (π π' : Packet n) :
    relBool n e π π' = true ↔ MatchKAT.rel n e π π' := by
  simp [relBool]

private theorem equiv_relNF {n : ℕ} {e : MatchKAT} (he : e.WellFormed n) :
    MatchKATEquiv n e (relNF n (relBool n e)) := by
  classical
  induction e with
  | test a =>
    let ws := (allPackets n).filter (fun π => decide (π ∈ a.evalFin n))
    have hwf_l : ∀ x ∈ ws.map (fun π => MatchExpr.literal (List.ofFn π)), x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hw_l : ∀ x ∈ ws.map (fun π => MatchExpr.literal (List.ofFn π)), x.width = n := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; simp
    have heval : a.eval = (MatchExpr.sumList n (ws.map fun π => .literal (List.ofFn π))).eval := by
      ext w
      simp only [MatchExpr.mem_eval_sumList, List.mem_map, ws, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hwa
        have hlen : w.length = n := (MatchExpr.length_eq_of_mem_eval he.1 hwa).trans he.2
        let π : Packet n := fun i => w[i.val]'(by omega)
        have hof : List.ofFn π = w := by
          apply List.ext_getElem (by simp [hlen]); intro k _ _; simp [π]
        exact ⟨.literal (List.ofFn π),
          ⟨π, ⟨mem_allPackets n π, by simpa [MatchExpr.mem_evalFin, hof] using hwa⟩, rfl⟩,
          by simp [hof]⟩
      · rintro ⟨_, ⟨π, ⟨_, hπ⟩, rfl⟩, hw⟩
        rw [MatchExpr.eval_literal, Set.mem_singleton_iff] at hw
        exact hw ▸ hπ
    have h1 := test_equiv (MatchExprEquiv.complete he.1
      (MatchExpr.wellFormed_sumList n _ hwf_l hw_l)
      (he.2.trans (MatchExpr.width_sumList n _ hw_l).symm) heval) he.2
    have h2 := test_sumList _ hwf_l hw_l
    have hmap : (ws.map fun π => MatchExpr.literal (List.ofFn π)).map MatchKAT.test =
        ws.map (MatchKAT.completeTest n) := by
      simp [List.map_map, Function.comp_def, MatchKAT.completeTest_eq_test]
    rw [hmap] at h2
    have h3 : MatchKATEquiv n (.sumList n (ws.map (MatchKAT.completeTest n)))
        (.sumList n (ws.map fun π => .mul (.completeTest n π) (.completeAssign n π))) := by
      refine sumList_congr _ _ (by simp) fun i hi => ?_
      have hi' : i < ws.length := by simpa using hi
      simp only [List.getElem_map]
      exact (completeTest_mul_completeAssign_self n ws[i]).symm
    have hwf_a : ∀ x ∈ ws.map (fun π =>
        MatchKAT.mul (.completeTest n π) (.completeAssign n π)), x.WellFormed n := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      exact wf_mul (MatchKAT.wellFormed_completeTest n _) (MatchKAT.wellFormed_completeAssign n _)
    have h4 := sumList_equiv_of_mem_iff _ (relNFList n (relBool n (.test a)))
      hwf_a (wellFormed_relNFList n _) fun x => by
      rw [mem_relNFList_iff]
      simp only [List.mem_map, ws, List.mem_filter, decide_eq_true_eq, relBool_eq_true_iff,
        MatchKAT.rel_test]
      constructor
      · rintro ⟨π, ⟨_, hπ⟩, rfl⟩; exact ⟨π, π, ⟨rfl, hπ⟩, rfl⟩
      · rintro ⟨π, π', ⟨h, hπ⟩, rfl⟩; subst π'; exact ⟨π, ⟨mem_allPackets n π, hπ⟩, rfl⟩
    exact h1.trans (h2.trans (h3.trans h4))
  | assign i b =>
    have hi : i < n := he
    let ifin : Fin n := ⟨i, hi⟩
    have hwf_ct : ∀ x ∈ (allPackets n).map (MatchKAT.completeTest n), x.WellFormed n := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      exact MatchKAT.wellFormed_completeTest n _
    have s1 := (top_mul (wf_assign hi b)).symm.trans
      (mul_congr (top_equiv_sum_completeTest n) (refl (wf_assign hi b)))
    have s2 := mul_sumList_right ((allPackets n).map (MatchKAT.completeTest n))
      (wf_assign hi b) hwf_ct
    have s3 : MatchKATEquiv n
        (.sumList n (((allPackets n).map (MatchKAT.completeTest n)).map
          (fun p => .mul p (.assign i b))))
        (.sumList n ((allPackets n).map fun π =>
          .mul (.completeTest n π) (.completeAssign n (Function.update π ifin b)))) := by
      refine sumList_congr _ _ (by simp) fun k hk => ?_
      have hk' : k < (allPackets n).length := by simpa using hk
      simp only [List.getElem_map]
      exact completeTest_mul_assign n (allPackets n)[k] ifin b
    have hwf_a : ∀ x ∈ (allPackets n).map (fun π =>
        MatchKAT.mul (.completeTest n π) (.completeAssign n (Function.update π ifin b))),
        x.WellFormed n := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      exact wf_mul (MatchKAT.wellFormed_completeTest n _) (MatchKAT.wellFormed_completeAssign n _)
    have s4 := sumList_equiv_of_mem_iff _ (relNFList n (relBool n (.assign i b)))
      hwf_a (wellFormed_relNFList n _) fun x => by
      rw [mem_relNFList_iff]
      simp only [List.mem_map, relBool_eq_true_iff, MatchKAT.rel_assign hi]
      constructor
      · rintro ⟨π, _, rfl⟩; exact ⟨π, Function.update π ifin b, rfl, rfl⟩
      · rintro ⟨π, _, rfl, rfl⟩; exact ⟨π, mem_allPackets n π, rfl⟩
    exact s1.trans (s2.trans (s3.trans s4))
  | add p q ihp ihq =>
    exact (add_congr (ihp he.1) (ihq he.2)).trans
      ((relNF_add (relBool n p) (relBool n q)).trans
        (relNF_congr fun π π' => by
          simp [Bool.or_eq_true, relBool_eq_true_iff, MatchKAT.rel_add]))
  | mul p q ihp ihq =>
    exact (mul_congr (ihp he.1) (ihq he.2)).trans
      ((relNF_mul (relBool n p) (relBool n q)).trans
        (relNF_congr fun π π' => by
          simp only [List.any_eq_true, Bool.and_eq_true, relBool_eq_true_iff, MatchKAT.rel_mul]
          exact ⟨fun ⟨σ, _, h1, h2⟩ => ⟨σ, h1, h2⟩,
            fun ⟨σ, h1, h2⟩ => ⟨σ, mem_allPackets n σ, h1, h2⟩⟩))
  | star p ihp =>
    have hp_wf : p.WellFormed n := he
    have hp := ihp hp_wf
    have hRstar := wellFormed_relNF n (relBool n (.star p))
    have hle1 : MatchKATEquiv n (.add (.star p) (relNF n (relBool n (.star p))))
        (relNF n (relBool n (.star p))) := by
      have htop_le : MatchKATEquiv n (.add (.top n) (relNF n (relBool n (.star p))))
          (relNF n (relBool n (.star p))) :=
        (add_congr (top_equiv_relNF_eq n) (refl hRstar)).trans
          (relNF_le_of_imp fun π π' h => by
            simp only [decide_eq_true_eq] at h; subst π'
            exact (relBool_eq_true_iff n (.star p) π π).mpr ((MatchKAT.rel_star n p π π).mpr .refl))
      have hstep_le : MatchKATEquiv n
          (.add (.mul p (relNF n (relBool n (.star p)))) (relNF n (relBool n (.star p))))
          (relNF n (relBool n (.star p))) := by
        have hm := (mul_congr hp (refl hRstar)).trans
          (relNF_mul (relBool n p) (relBool n (.star p)))
        refine (add_congr hm (refl hRstar)).trans (relNF_le_of_imp fun π π' h => ?_)
        simp only [List.any_eq_true, Bool.and_eq_true, relBool_eq_true_iff] at h ⊢
        rcases h with ⟨σ, _, h1, h2⟩
        rw [MatchKAT.rel_star] at h2 ⊢
        exact .head h1 h2
      have hind := star_ind_left hp_wf (MatchKAT.wellFormed_top n) hRstar
        (add_le (MatchKAT.wellFormed_top n) (wf_mul hp_wf hRstar) hRstar htop_le hstep_le)
      exact (add_congr (mul_top (wf_star hp_wf)).symm (refl hRstar)).trans hind
    have hle2 : MatchKATEquiv n (.add (relNF n (relBool n (.star p))) (.star p)) (.star p) := by
      refine sumList_le_of_forall _ (wellFormed_relNFList n _) (wf_star hp_wf) fun x hx => ?_
      rcases mem_relNFList_iff.mp hx with ⟨π, π', hrel, rfl⟩
      rw [relBool_eq_true_iff, MatchKAT.rel_star] at hrel
      have hex : ∃ k : ℕ, MatchKAT.rel n (MatchKAT.pow n p k) π π' := by
        clear hx
        induction hrel with
        | refl => exact ⟨0, by simp [MatchKAT.rel_iff_mem]⟩
        | @tail σ τ _ hstep ih =>
          rcases ih with ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          simp only [MatchKAT.rel_iff_mem, evalMatchKAT_pow] at hk ⊢
          rw [Function.iterate_succ_apply', evalMatchKAT_eq_biUnion n p]
          exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hk, hstep⟩⟩
      rcases hex with ⟨k, hk⟩
      have hpow_nf : MatchKATEquiv n (MatchKAT.pow n p k)
          (relNF n (relBool n (MatchKAT.pow n p k))) := by
        clear hk
        induction k with
        | zero =>
          exact (top_equiv_relNF_eq n).trans
            (relNF_congr fun a b => by simp [relBool_eq_true_iff, MatchKAT.rel_iff_mem])
        | succ m ihm =>
          rw [MatchKAT.pow_succ]
          exact (mul_congr hp ihm).trans
            ((relNF_mul (relBool n p) (relBool n (MatchKAT.pow n p m))).trans
              (relNF_congr fun a b => by
                simp only [List.any_eq_true, Bool.and_eq_true, relBool_eq_true_iff,
                  MatchKAT.rel_mul]
                exact ⟨fun ⟨σ, _, h1, h2⟩ => ⟨σ, h1, h2⟩,
                  fun ⟨σ, h1, h2⟩ => ⟨σ, mem_allPackets n σ, h1, h2⟩⟩))
      have ha_wf := wf_mul (MatchKAT.wellFormed_completeTest n π)
        (MatchKAT.wellFormed_completeAssign n π')
      have hmem_le : MatchKATEquiv n
          (.add (.mul (.completeTest n π) (.completeAssign n π'))
                (relNF n (relBool n (MatchKAT.pow n p k))))
          (relNF n (relBool n (MatchKAT.pow n p k))) :=
        add_mem_sumList ha_wf (wellFormed_relNFList n _)
          (mem_relNFList_iff.mpr ⟨π, π', (relBool_eq_true_iff n _ π π').mpr hk, rfl⟩)
      have hpow_le : MatchKATEquiv n
          (.add (.mul (.completeTest n π) (.completeAssign n π')) (MatchKAT.pow n p k))
          (MatchKAT.pow n p k) :=
        (add_congr (refl ha_wf) hpow_nf).trans (hmem_le.trans hpow_nf.symm)
      exact le_trans ha_wf (MatchKAT.wellFormed_pow hp_wf k) (wf_star hp_wf)
        hpow_le (pow_le_star hp_wf k)
    exact le_antisymm (wf_star hp_wf) hRstar hle1 hle2

/-- Completeness of `MatchKATEquiv` with respect to `evalMatchKAT`. -/
theorem complete {n : ℕ} {p q : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
    (heval : evalMatchKAT n p = evalMatchKAT n q) : MatchKATEquiv n p q := by
  have hrel := (evalMatchKAT_eq_iff_rel_eq n p q).mp heval
  exact (equiv_relNF hp).trans
    ((relNF_congr fun π π' => by
        rw [relBool_eq_true_iff, relBool_eq_true_iff]
        exact (congrFun (congrFun hrel π) π').to_iff).trans
      (equiv_relNF hq).symm)

end MatchKATEquiv

/-! ### MatchKAT Quotient and Test Subalgebra Embedding -/

/-- Well-formed MatchKAT terms of fixed packet width `n`. -/
@[ext] structure MatchKATW (n : ℕ) where
  /-- Underlying MatchKAT term. -/
  term : MatchKAT
  /-- Well-formedness certificate. -/
  wf : term.WellFormed n

/-- Setoid of provable MatchKAT equivalence on well-formed terms of width `n`. -/
@[expose] def matchKATSetoid (n : ℕ) : Setoid (MatchKATW n) where
  r p q := MatchKATEquiv n p.term q.term
  iseqv := ⟨fun p => MatchKATEquiv.refl p.wf, MatchKATEquiv.symm, MatchKATEquiv.trans⟩

/-- Quotient of width-`n` MatchKAT terms modulo `MatchKATEquiv`. -/
abbrev MatchKATQuot (n : ℕ) : Type := Quotient (matchKATSetoid n)

/-- Semantic evaluation on `MatchKATQuot n`. -/
def MatchKATQuot.eval {n : ℕ} : MatchKATQuot n → Set (Packet n) → Set (Packet n) :=
  Quotient.lift (fun p => evalMatchKAT n p.term) (fun _ _ h => MatchKATEquiv.sound h)

/-- Evaluation on `MatchKATQuot n` is injective (by completeness). -/
theorem MatchKATQuot.eval_injective (n : ℕ) :
    Function.Injective (MatchKATQuot.eval (n := n)) := by
  intro x y h
  induction x using Quotient.inductionOn with | h p =>
  induction y using Quotient.inductionOn with | h q =>
  exact Quotient.sound (MatchKATEquiv.complete p.wf q.wf h)

/-- Canonical subalgebra embedding of tests `MatchExprQuot n` into `MatchKATQuot n`
(Sections 2.1 and 3.1). -/
def MatchKATQuot.ofTest {n : ℕ} : MatchExprQuot n → MatchKATQuot n :=
  Quotient.lift (fun a => ⟦⟨.test a.expr, ⟨a.wf, a.width_eq⟩⟩⟧)
    (fun a _ h => Quotient.sound (MatchKATEquiv.test_equiv h a.width_eq))

/-- `MatchKATQuot.ofTest` is injective. -/
theorem MatchKATQuot.ofTest_injective (n : ℕ) :
    Function.Injective (MatchKATQuot.ofTest (n := n)) := by
  intro x y h
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
  have hev : evalMatchKAT n (.test a.expr) Set.univ = evalMatchKAT n (.test b.expr) Set.univ :=
    congrFun (congrArg MatchKATQuot.eval h) Set.univ
  have hfin : MatchExprQuot.evalFin (⟦a⟧ : MatchExprQuot n) = MatchExprQuot.evalFin ⟦b⟧ := by
    simpa [MatchKATQuot.eval] using hev
  exact MatchExprQuot.evalFin_injective n hfin

/-! ### Section 3 Examples (`main.tex:389-535`) -/

/-- Example 3 (`exa:NetKAT-axiom-thm`, `main.tex:389-398`): the NetKAT test axioms
`i ≃ k · i ≃ k ≡ i ≃ k`, `k ≠ k' → i ≃ k · i ≃ k' ≡ ⊥`, and `i ≃ 0 + i ≃ 1 ≡ ⊤`
are derivable theorems in MatchKAT. -/
theorem example_netkat_derived_axioms {n i : ℕ} (hi : i < n) (k k' : Bool) :
    MatchKATEquiv n (.mul (.bitTest n i k) (.bitTest n i k)) (.bitTest n i k) ∧
    (k ≠ k' → MatchKATEquiv n (.mul (.bitTest n i k) (.bitTest n i k')) (.bot n)) ∧
    MatchKATEquiv n (.add (.bitTest n i false) (.bitTest n i true)) (.top n) := by
  refine ⟨?_, fun hne => ?_, ?_⟩
  · have h1 := (MatchKATEquiv.test_inter (MatchExpr.wellFormed_bitTest n i k)
      (MatchExpr.wellFormed_bitTest n i k) (MatchExpr.width_bitTest hi k)
      (MatchExpr.width_bitTest hi k)).symm
    exact h1.trans (MatchKATEquiv.test_equiv
      (MatchExprEquiv.inter_idem (MatchExpr.wellFormed_bitTest n i k))
      (MatchExpr.width_bitTest hi k))
  · exact MatchKATEquiv.complete
      ⟨MatchKAT.wellFormed_bitTest hi k, MatchKAT.wellFormed_bitTest hi k'⟩
      (MatchKAT.wellFormed_bot n) (by
        funext P; ext π
        rw [evalMatchKAT_bot]
        simp only [evalMatchKAT_mul, evalMatchKAT_bitTest, Set.mem_inter_iff,
          MatchExpr.mem_evalFin_bitTest hi, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h1⟩, h2⟩
        exact hne (h1.symm.trans h2))
  · exact MatchKATEquiv.complete
      ⟨MatchKAT.wellFormed_bitTest hi false, MatchKAT.wellFormed_bitTest hi true⟩
      (MatchKAT.wellFormed_top n) (by
        funext P; ext π
        simp only [evalMatchKAT_add, evalMatchKAT_bitTest, evalMatchKAT_top, Set.mem_union,
          Set.mem_inter_iff, MatchExpr.mem_evalFin_bitTest hi]
        cases π ⟨i, hi⟩ <;> simp)

/-- Example 4 (`main.tex:443-446`): assigning constant 6 (binary `110`) to 1-based bits 2–4
(0-based bits `1, 2, 3`) of a width-`n` packet (`4 ≤ n`). -/
@[expose] def exampleDirectAssign6 : MatchKAT :=
  .mul (.mul (.assign 1 true) (.assign 2 true)) (.assign 3 false)

theorem example_direct_assign {n : ℕ} (hn : 4 ≤ n) (π : Packet n) :
    ∃ π' ∈ evalMatchKAT n exampleDirectAssign6 {π},
      π' ⟨1, by omega⟩ = true ∧ π' ⟨2, by omega⟩ = true ∧ π' ⟨3, by omega⟩ = false := by
  refine ⟨Function.update (Function.update (Function.update π ⟨1, by omega⟩ true)
      ⟨2, by omega⟩ true) ⟨3, by omega⟩ false, ?_, ?_, ?_, ?_⟩
  · simp [exampleDirectAssign6, show 1 < n by omega, show 2 < n by omega,
      show 3 < n by omega]
  · simp [Function.update_of_ne]
  · simp [Function.update_of_ne]
  · simp

/-- Example 5 (`main.tex:449-462`): copying 1-based bits 1–3 (0-based `0, 1, 2`) to 1-based
bits 4–6 (0-based `3, 4, 5`) in a packet of width `n ≥ 6`. -/
@[expose] def exampleCopyBits (n : ℕ) : MatchKAT :=
  let step (src dst : ℕ) : MatchKAT :=
    .add (.mul (.bitTest n src false) (.assign dst false))
         (.mul (.bitTest n src true) (.assign dst true))
  .mul (.mul (step 0 3) (step 1 4)) (step 2 5)

theorem example_indirect_copy {n : ℕ} (hn : 6 ≤ n) (π : Packet n) :
    ∃ π' ∈ evalMatchKAT n (exampleCopyBits n) {π},
      π' ⟨3, by omega⟩ = π ⟨0, by omega⟩ ∧
      π' ⟨4, by omega⟩ = π ⟨1, by omega⟩ ∧
      π' ⟨5, by omega⟩ = π ⟨2, by omega⟩ := by
  let π₁ := Function.update π ⟨3, by omega⟩ (π ⟨0, by omega⟩)
  let π₂ := Function.update π₁ ⟨4, by omega⟩ (π ⟨1, by omega⟩)
  let π₃ := Function.update π₂ ⟨5, by omega⟩ (π ⟨2, by omega⟩)
  have hstep : ∀ (src dst : ℕ) (hs : src < n) (hd : dst < n) (σ : Packet n),
      Function.update σ ⟨dst, hd⟩ (σ ⟨src, hs⟩) ∈
        evalMatchKAT n (.add (.mul (.bitTest n src false) (.assign dst false))
          (.mul (.bitTest n src true) (.assign dst true))) {σ} := by
    intro src dst hs hd σ
    cases h : σ ⟨src, hs⟩
    · left
      simp [hd, MatchExpr.mem_evalFin_bitTest hs, h]
    · right
      simp [hd, MatchExpr.mem_evalFin_bitTest hs, h]
  refine ⟨π₃, ?_, ?_, ?_, ?_⟩
  · have h1 := hstep 0 3 (by omega) (by omega) π
    have h2 : π₂ ∈ evalMatchKAT n (.add (.mul (.bitTest n 1 false) (.assign 4 false))
        (.mul (.bitTest n 1 true) (.assign 4 true))) {π₁} := by
      have : π₁ ⟨1, by omega⟩ = π ⟨1, by omega⟩ := by simp [π₁, Function.update_of_ne]
      simpa [π₂, this] using hstep 1 4 (by omega) (by omega) π₁
    have h3 : π₃ ∈ evalMatchKAT n (.add (.mul (.bitTest n 2 false) (.assign 5 false))
        (.mul (.bitTest n 2 true) (.assign 5 true))) {π₂} := by
      have : π₂ ⟨2, by omega⟩ = π ⟨2, by omega⟩ := by simp [π₂, π₁, Function.update_of_ne]
      simpa [π₃, this] using hstep 2 5 (by omega) (by omega) π₂
    change MatchKAT.rel n (exampleCopyBits n) π π₃
    rw [exampleCopyBits, MatchKAT.rel_mul]
    refine ⟨π₂, ?_, h3⟩
    rw [MatchKAT.rel_mul]
    exact ⟨π₁, h1, h2⟩
  · simp [π₃, π₂, π₁, Function.update_of_ne]
  · simp [π₃, π₂, Function.update_of_ne]
  · simp [π₃]

/-- Example 6 (`main.tex:470-485`): inductive MatchKAT term `[i..i+k-1]^{++}` incrementing
the `k`-bit big-endian unsigned integer stored in bits `i, i+1, ..., i+k-1` modulo `2^k`. -/
@[expose] def incRange (n i : ℕ) : ℕ → MatchKAT
  | 0 => .top n
  | k + 1 =>
    let j := i + k
    .add (.mul (.bitTest n j false) (.assign j true))
         (.mul (.mul (.bitTest n j true) (.assign j false)) (incRange n i k))

/-- Big-endian unsigned integer value of bits `i, ..., i + k - 1` of packet `π`. -/
@[expose] def bitsVal {n : ℕ} (π : Packet n) (i : ℕ) : (k : ℕ) → i + k ≤ n → ℕ
  | 0, _ => 0
  | k + 1, hk => 2 * bitsVal π i k (by omega) + if π ⟨i + k, by omega⟩ then 1 else 0

private theorem bitsVal_update_ge {n i m : ℕ} (π : Packet n) (hm : i + m ≤ n)
    {j : Fin n} (hj : i + m ≤ j.val) (b : Bool) :
    bitsVal (Function.update π j b) i m hm = bitsVal π i m hm := by
  induction m with
  | zero => rfl
  | succ r ihr =>
    simp only [bitsVal, ihr (by omega) (by omega)]
    have hne : (⟨i + r, by omega⟩ : Fin n) ≠ j := fun h => by
      have hval : i + r = j.val := congrArg Fin.val h
      omega
    rw [Function.update_of_ne hne]

private theorem bitsVal_lt_two_pow {n i m : ℕ} (π : Packet n) (hm : i + m ≤ n) :
    bitsVal π i m hm < 2 ^ m := by
  induction m with
  | zero => simp [bitsVal]
  | succ r ihr =>
    have := ihr (by omega)
    simp only [bitsVal, pow_succ]
    split <;> omega

/-- Semantic specification of Example 6 (`main.tex:470-485`): `incRange n i k` increments
the big-endian `k`-bit field `[i..i+k-1]` modulo `2^k` and leaves all other bits unchanged. -/
theorem example_incRange_spec {n i k : ℕ} (hk : i + k ≤ n) (π π' : Packet n) :
    MatchKAT.rel n (incRange n i k) π π' →
      bitsVal π' i k hk = (bitsVal π i k hk + 1) % 2 ^ k ∧
      ∀ idx : Fin n, (idx.val < i ∨ i + k ≤ idx.val) → π' idx = π idx := by
  induction k generalizing π π' with
  | zero =>
    intro h
    simp only [incRange, MatchKAT.rel_iff_mem, evalMatchKAT_top, Set.mem_singleton_iff] at h
    subst h
    exact ⟨by simp [bitsVal], fun _ _ => rfl⟩
  | succ k ih =>
    intro h
    simp only [incRange, MatchKAT.rel_add] at h
    have hj : i + k < n := by omega
    rcases h with h0 | h1
    · rw [MatchKAT.rel_mul] at h0
      rcases h0 with ⟨σ, htest, hass⟩
      rw [MatchKAT.rel_bitTest hj] at htest
      rw [MatchKAT.rel_assign hj] at hass
      rcases htest with ⟨hσ, hbit⟩
      subst σ
      subst hass
      have hpre := bitsVal_update_ge π (m := k) (by omega) (j := ⟨i + k, hj⟩) le_rfl true
      have hbv := bitsVal_lt_two_pow π (m := k) (i := i) (by omega)
      refine ⟨?_, fun idx hidx => Function.update_of_ne (fun h => by
        have := congrArg Fin.val h; dsimp at this; omega) ..⟩
      simp only [bitsVal, hpre, Function.update_self, ↓reduceIte, hbit, Bool.false_eq_true,
        add_zero, pow_succ]
      rw [Nat.mod_eq_of_lt (by omega)]
    · rw [MatchKAT.rel_mul] at h1
      rcases h1 with ⟨σ, hba, hrec⟩
      rw [MatchKAT.rel_mul] at hba
      rcases hba with ⟨τ, htest, hass⟩
      rw [MatchKAT.rel_bitTest hj] at htest
      rw [MatchKAT.rel_assign hj] at hass
      rcases htest with ⟨hτ, hbit⟩
      subst τ
      subst hass
      obtain ⟨hval, hframe⟩ := ih (by omega) _ _ hrec
      rw [bitsVal_update_ge π (m := k) (by omega) (j := ⟨i + k, hj⟩) le_rfl false] at hval
      have hj_eq : π' ⟨i + k, hj⟩ = false := by
        rw [hframe ⟨i + k, hj⟩ (Or.inr le_rfl)]
        simp
      refine ⟨?_, fun idx hidx => ?_⟩
      · simp only [bitsVal, hval, hj_eq, Bool.false_eq_true, ↓reduceIte, add_zero, hbit, pow_succ]
        have hmul : 2 * ((bitsVal π i k (by omega) + 1) % 2 ^ k) =
            (2 * (bitsVal π i k (by omega) + 1)) % (2 ^ k * 2) := by
          rw [mul_comm (2 ^ k) 2, Nat.mul_mod_mul_left]
        rw [hmul, show 2 * (bitsVal π i k (by omega) + 1) =
          2 * bitsVal π i k (by omega) + 1 + 1 by omega]
      · rw [hframe idx (by rcases hidx with h | h <;> omega)]
        exact Function.update_of_ne (fun h => by
          have := congrArg Fin.val h; dsimp at this; omega) ..

/-- Section 3.4 (`main.tex:502-504`): priority-ordered match-action table encoding
`b₁ p₁ + b₁̄ b₂ p₂ + ... + b₁̄ ... b_{k-1}̄ b_k p_k`. -/
@[expose] def priorityTable (n : ℕ) : List (MatchExpr × MatchKAT) → MatchKAT
  | [] => .bot n
  | (b, p) :: rest =>
    .add (.mul (.test b) p) (.mul (.test (.compl b)) (priorityTable n rest))

/-- Semantic correctness of `priorityTable`: a packet `π` executes the action of the
highest-priority matching rule and is dropped if no rule matches. -/
theorem priorityTable_eval {n : ℕ} (rules : List (MatchExpr × MatchKAT))
    (hw : ∀ r ∈ rules, r.1.width = n) (π π' : Packet n) :
    MatchKAT.rel n (priorityTable n rules) π π' ↔
      ∃ i : Fin rules.length,
        π ∈ rules[i].1.evalFin n ∧
        (∀ j : Fin rules.length, j < i → π ∉ rules[j].1.evalFin n) ∧
        MatchKAT.rel n rules[i].2 π π' := by
  induction rules with
  | nil =>
    simp [priorityTable, MatchKAT.rel_iff_mem]
  | cons r rest ih =>
    have hwr := hw r (by simp)
    have hwrest : ∀ x ∈ rest, x.1.width = n := fun x hx => hw x (by simp [hx])
    rw [priorityTable, MatchKAT.rel_add, MatchKAT.rel_mul, MatchKAT.rel_mul]
    constructor
    · rintro (⟨σ, htest, hp⟩ | ⟨σ, htest, hrest⟩)
      · rw [MatchKAT.rel_test] at htest
        rcases htest with ⟨hσ, hm⟩
        subst σ
        exact ⟨⟨0, by simp⟩, hm, fun j hj => absurd hj (Nat.not_lt_zero _), hp⟩
      · rw [MatchKAT.rel_test] at htest
        rcases htest with ⟨hσ, hnc⟩
        subst σ
        have hnot : π ∉ r.1.evalFin n := by
          simpa [MatchExpr.mem_evalFin, hwr] using hnc
        obtain ⟨i, hm, hprev, hp⟩ := (ih hwrest).mp hrest
        refine ⟨i.succ, hm, fun j hj => ?_, hp⟩
        cases j using Fin.cases with
        | zero => exact hnot
        | succ j' => exact hprev j' (Fin.succ_lt_succ_iff.mp hj)
    · rintro ⟨i, hm, hprev, hp⟩
      cases i using Fin.cases with
      | zero =>
        exact Or.inl ⟨π, (MatchKAT.rel_test n r.1 π π).mpr ⟨rfl, hm⟩, hp⟩
      | succ i' =>
        right
        have hnot : π ∉ r.1.evalFin n := hprev 0 (Fin.succ_pos i')
        have hnc : π ∈ r.1.compl.evalFin n := by
          refine ⟨by simp [hwr], ?_⟩
          exact hnot
        exact ⟨π, (MatchKAT.rel_test n r.1.compl π π).mpr ⟨rfl, hnc⟩,
          (ih hwrest).mpr ⟨i', hm,
            fun j hj => hprev j.succ (Fin.succ_lt_succ_iff.mpr hj), hp⟩⟩

end Papers.arxiv_2102_07374
