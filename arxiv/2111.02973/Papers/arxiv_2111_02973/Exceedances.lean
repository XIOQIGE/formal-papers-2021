module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Martin Rubey, "An
   equidistribution involving invisible inversions", arXiv:2111.02973 (v1),
   https://arxiv.org/abs/2111.02973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02973.DescentViews
public import Papers.arxiv_2111_02973.PartialCycles

/-!
# Exceedance Partial Bijection $\chi_e(\pi)$ and Its Uniqueness

This module formalizes the first part of Section 3 of Coopman and Rubey (`arXiv:2111.02973v1`)
under standard Lean axioms:

1. **Iterative construction of $\chi_e(\pi)$**: `chiEListAux`, `chiEList`, and `chiE`, proving
   that $\chi_e(\pi) : [n] \setminus RT(\pi) \to [n] \setminus RB(\pi)$ is a partial bijection
   with `i < v` whenever `(chiE π).toFun i = some v` and inversion-bottom multiplicities equal to
   `dvCount π v` outside `runBottomSet π`.
2. **Uniqueness (`chiE_unique`)**: $\chi_e(\pi)$ is the unique partial bijection
   $[n] \setminus RT(\pi) \to [n] \setminus RB(\pi)$ with multiset of inversion bottoms equal to
   `(descentViewBottoms π).filter (· ∉ runBottomSet π)`.

## Main declarations

- `chiEListAux`, `chiEList`, `chiE`, `chiE_def`, `toFun_chiE_eq_some_iff`, `chiE_dom`, `chiE_img`,
  `lt_of_toFun_chiE_eq_some`, `count_inversionBottoms_chiE`, `inversionBottoms_chiE`,
  `chiE_unique`.

## Source correspondence

* `invisible-inversions.tex` (`arXiv:2111.02973v1`), Section 3:
  * ``: `chiE`, `chiE_dom`, `chiE_img`, `lt_of_toFun_chiE_eq_some`,
    `inversionBottoms_chiE`, `chiE_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02973

open Equiv Equiv.Perm

section Helpers

private lemma eq_of_mem_of_nodup_map {α β : Type*} {L : List α} {f : α → β}
    (hnd : (L.map f).Nodup) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hf : f a = f b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < (L.map f).length := by simpa using hi
  have hj' : j < (L.map f).length := by simpa using hj
  have hij : i = j := (hnd.getElem_inj_iff (hi := hi') (hj := hj')).mp (by simpa using hf)
  subst hij; rfl

private lemma lt_of_pairwise_lt_filter_lt {α : Type*} [LinearOrder α] {S : List α}
    (hS : S.Pairwise (· < ·)) {v : α} {d : ℕ} (hd : d < (S.filter (· < v)).length) :
    ∃ hlen : d < S.length, S[d] < v := by
  have hlen : d < S.length := lt_of_lt_of_le hd (List.length_filter_le _ _)
  refine ⟨hlen, ?_⟩
  by_contra hnot; rw [not_lt] at hnot
  have hsub : List.Sublist (S.filter (· < v)) (S.take d) := by
    have hdrop : (S.drop d).filter (· < v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [decide_eq_true_eq, not_lt]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hdj : d + j < S.length := by rw [List.length_drop] at hj; omega
      rw [List.getElem_drop]
      rcases eq_or_lt_of_le (Nat.le_add_right d j) with heq | hlt
      · obtain rfl : j = 0 := by omega
        exact hnot
      · exact hnot.trans (hS.rel_getElem_of_lt hlen hdj hlt).le
    have hfilt : S.filter (· < v) = (S.take d).filter (· < v) := by
      conv_lhs => rw [← List.take_append_drop d S, List.filter_append, hdrop, List.append_nil]
    rw [hfilt]
    exact List.filter_sublist
  have hle_take : (S.filter (· < v)).length ≤ (S.take d).length := hsub.length_le
  have hle_d : (S.take d).length ≤ d := List.length_take_le d S
  omega

private lemma eraseIdx_eq_take_append_drop {α : Type*} {S : List α} {d : ℕ} (hd : d < S.length) :
    S.eraseIdx d = S.take d ++ S.drop (d + 1) := by
  have htd : (S.take d).length = d := List.length_take_of_le hd.le
  conv_lhs => rw [← List.take_append_drop d S, List.drop_eq_getElem_cons hd]
  rw [List.eraseIdx_append_of_length_le htd.le, htd, Nat.sub_self, List.eraseIdx_zero,
    List.tail_cons]

private lemma filter_lt_eraseIdx_length {α : Type*} [LinearOrder α] {S : List α}
    (_hS : S.Pairwise (· < ·)) {d : ℕ} (hd : d < S.length) {w : α} (huw : S[d] < w) :
    ((S.eraseIdx d).filter (· < w)).length + 1 = (S.filter (· < w)).length := by
  have hsplit : S = S.take d ++ S[d] :: S.drop (d + 1) := by
    conv_lhs => rw [← List.take_append_drop d S, List.drop_eq_getElem_cons hd]
  conv_rhs => rw [hsplit, List.filter_append, List.filter_cons_of_pos (by simp [huw])]
  rw [eraseIdx_eq_take_append_drop hd, List.filter_append, List.length_append, List.length_append,
    List.length_cons, Nat.add_assoc]

private lemma count_lt_eraseIdx_of_pairwise {α : Type*} [LinearOrder α] {S : List α}
    (hS : S.Pairwise (· < ·)) {d : ℕ} (hd : d < S.length) :
    ((S.eraseIdx d).filter (· < S[d])).length = d := by
  have htake : (S.take d).filter (· < S[d]) = S.take d := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take_of_le hd.le] at hj
    rw [List.getElem_take, decide_eq_true_eq]
    exact hS.rel_getElem_of_lt (hj.trans hd) hd hj
  have hdrop : (S.drop (d + 1)).filter (· < S[d]) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop] at hj
    rw [List.getElem_drop, decide_eq_true_eq, not_lt]
    exact (hS.rel_getElem_of_lt hd (by omega) (by omega)).le
  rw [eraseIdx_eq_take_append_drop hd, List.filter_append, htake, hdrop, List.append_nil,
    List.length_take_of_le hd.le]

private lemma eq_of_card_filter_lt_eq {α : Type*} [LinearOrder α]
    {U : Finset α} {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (h : (U.filter (· < x)).card = (U.filter (· < y)).card) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hss : U.filter (· < x) ⊂ U.filter (· < y) :=
      (Finset.ssubset_iff_of_subset fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hlt⟩).mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩, by simp⟩
    exact absurd (Finset.card_lt_card hss) (by omega)
  · rfl
  · have hss : U.filter (· < y) ⊂ U.filter (· < x) :=
      (Finset.ssubset_iff_of_subset fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hgt⟩).mpr
        ⟨y, Finset.mem_filter.mpr ⟨hy, hgt⟩, by simp⟩
    exact absurd (Finset.card_lt_card hss) (by omega)

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

end Helpers

/-! ### 1. Iterative construction and uniqueness of $\chi_e(\pi)$ -/

section ChiEConstruction

/-- Auxiliary recursive constructor pairing sorted target values `vs` with available source
positions `S` by selecting the `(dv v)`-th smallest remaining element of `S` at each step. -/
def chiEListAux {n : ℕ} (dv : Fin n → ℕ) :
    List (Fin n) → List (Fin n) → List (Fin n × Fin n)
  | [], _ => []
  | v :: vs, S =>
    let u := S[dv v]?.getD v
    (u, v) :: chiEListAux dv vs (S.eraseIdx (dv v))

private lemma chiEListAux_spec {n : ℕ} (dv : Fin n → ℕ) (vs S : List (Fin n))
    (hS : S.Pairwise (· < ·)) (hvs : vs.Pairwise (· < ·)) (hlen : vs.length = S.length)
    (hdv : ∀ w ∈ vs, dv w + (vs.filter (· < w)).length < (S.filter (· < w)).length) :
    ((chiEListAux dv vs S).map Prod.fst).Perm S ∧
      (chiEListAux dv vs S).map Prod.snd = vs ∧
      (∀ p ∈ chiEListAux dv vs S, p.1 < p.2) ∧
      (∀ v ∈ vs,
        ((chiEListAux dv vs S).filter fun p ↦
          p.1 < (((chiEListAux dv vs S).find?
            (fun q ↦ decide (q.2 = v))).getD (v, v)).1 ∧ v < p.2).length = dv v) := by
  induction vs generalizing S with
  | nil =>
    rw [List.length_nil] at hlen
    have hSnil : S = [] := List.length_eq_zero_iff.mp hlen.symm
    subst hSnil
    simp [chiEListAux]
  | cons v vs ih =>
    have hdv_v : dv v < (S.filter (· < v)).length := by
      have h0 := hdv v List.mem_cons_self
      have hnil : vs.filter (· < v) = [] := List.filter_eq_nil_iff.mpr fun w hw ↦ by
        simp [not_lt_of_gt (List.rel_of_pairwise_cons hvs hw)]
      have hcons : ((v :: vs).filter (· < v)).length = 0 := by
        rw [List.filter_cons_of_neg (by simp), hnil, List.length_nil]
      omega
    obtain ⟨hd_len, huv⟩ := lt_of_pairwise_lt_filter_lt hS hdv_v
    let u := S[dv v]'hd_len
    have hu_eq : S[dv v]?.getD v = u := by simp [List.getElem?_eq_getElem hd_len, u]
    have hS' : (S.eraseIdx (dv v)).Pairwise (· < ·) := hS.sublist (List.eraseIdx_sublist _ _)
    have hvs' : vs.Pairwise (· < ·) := hvs.tail
    have hlen' : vs.length = (S.eraseIdx (dv v)).length := by
      rw [List.length_eraseIdx_of_lt hd_len]; simp only [List.length_cons] at hlen; omega
    have hdv' : ∀ w ∈ vs,
        dv w + (vs.filter (· < w)).length < ((S.eraseIdx (dv v)).filter (· < w)).length := by
      intro w hw
      have hvw : v < w := List.rel_of_pairwise_cons hvs hw
      have h0 := hdv w (List.mem_cons_of_mem _ hw)
      have hfilt_vs : ((v :: vs).filter (· < w)).length = (vs.filter (· < w)).length + 1 := by
        rw [List.filter_cons_of_pos (by simp [hvw]), List.length_cons]
      have hfilt_S := filter_lt_eraseIdx_length hS hd_len (huv.trans hvw)
      omega
    obtain ⟨ih_perm, ih_snd, ih_lt, ih_cnt⟩ := ih (S.eraseIdx (dv v)) hS' hvs' hlen' hdv'
    have hstep : chiEListAux dv (v :: vs) S = (u, v) :: chiEListAux dv vs (S.eraseIdx (dv v)) := by
      simp [chiEListAux, hu_eq]
    rw [hstep]
    refine ⟨?_, by simp [ih_snd], ?_, ?_⟩
    · rw [List.map_cons]
      have hperm_erase : (u :: S.eraseIdx (dv v)).Perm S := by
        rw [eraseIdx_eq_take_append_drop hd_len]
        have hsplit : S = S.take (dv v) ++ u :: S.drop (dv v + 1) := by
          conv_lhs => rw [← List.take_append_drop (dv v) S, List.drop_eq_getElem_cons hd_len]
        conv_rhs => rw [hsplit]
        exact List.perm_middle.symm
      exact (ih_perm.cons u).trans hperm_erase
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact huv
      · exact ih_lt p hp'
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · have hfind : ((u, w) :: chiEListAux dv vs (S.eraseIdx (dv w))).find?
            (fun q ↦ decide (q.2 = w)) = some (u, w) := by simp
        rw [hfind, Option.getD_some, List.filter_cons_of_neg (by simp)]
        have hall : (chiEListAux dv vs (S.eraseIdx (dv w))).filter (fun p ↦ p.1 < u ∧ w < p.2) =
            (chiEListAux dv vs (S.eraseIdx (dv w))).filter (fun p ↦ p.1 < u) := by
          refine List.filter_congr fun p hp ↦ ?_
          have hp2 : p.2 ∈ vs := ih_snd ▸ List.mem_map_of_mem (f := Prod.snd) hp
          simp [List.rel_of_pairwise_cons hvs hp2]
        rw [hall]
        have hlen_map : ((chiEListAux dv vs (S.eraseIdx (dv w))).filter (fun p ↦ p.1 < u)).length =
            (((chiEListAux dv vs (S.eraseIdx (dv w))).map Prod.fst).filter (· < u)).length := by
          rw [List.filter_map, List.length_map]; rfl
        rw [hlen_map, (ih_perm.filter (· < u)).length_eq]
        exact count_lt_eraseIdx_of_pairwise hS hd_len
      · have hvw : v < w := List.rel_of_pairwise_cons hvs hw'
        have hfind : ((u, v) :: chiEListAux dv vs (S.eraseIdx (dv v))).find?
            (fun q ↦ decide (q.2 = w)) =
            (chiEListAux dv vs (S.eraseIdx (dv v))).find? (fun q ↦ decide (q.2 = w)) := by
          rw [List.find?_cons_of_neg (by simp [hvw.ne])]
        rw [hfind, List.filter_cons_of_neg (by simp [hvw.asymm])]
        exact ih_cnt w hw'

variable {n : ℕ}

/-- The list of ordered pairs `(u, v)` defining the exceedance partial bijection `χ_e(π)`. -/
def chiEList (π : Perm (Fin n)) : List (Fin n × Fin n) :=
  chiEListAux (dvCount π) ((List.finRange n).filter fun v ↦ decide (v ∉ (runBottomSet π)))
    ((List.finRange n).filter fun u ↦ decide (u ∉ (runTopSet π)))

private lemma chiEList_spec (π : Perm (Fin n)) :
    (((chiEList π).map Prod.fst).Perm
        ((List.finRange n).filter fun u ↦ decide (u ∉ (runTopSet π)))) ∧
      (chiEList π).map Prod.snd =
        ((List.finRange n).filter fun v ↦ decide (v ∉ (runBottomSet π))) ∧
      (∀ p ∈ (chiEList π), p.1 < p.2) ∧
      (∀ v ∉ (runBottomSet π),
        ((chiEList π).filter fun p ↦
          p.1 < ((((chiEList π).find?
            (fun q ↦ decide (q.2 = v))).getD (v, v)).1) ∧ v < p.2).length = (dvCount π) v) := by
  let vs := (List.finRange n).filter fun v ↦ decide (v ∉ (runBottomSet π))
  let S := (List.finRange n).filter fun u ↦ decide (u ∉ (runTopSet π))
  have hS : S.Pairwise (· < ·) := (pairwise_lt_finRange n).filter _
  have hvs : vs.Pairwise (· < ·) := (pairwise_lt_finRange n).filter _
  have hcard_filter : ∀ (A : Finset (Fin n)),
      ((List.finRange n).filter fun x ↦ decide (x ∉ A)).length = Aᶜ.card := fun A ↦ by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext x; simp
  have hlen : vs.length = S.length := by
    dsimp only [vs, S]
    rw [hcard_filter (runBottomSet π), hcard_filter (runTopSet π), Finset.card_compl,
      Finset.card_compl, (card_runBottomSet_eq_card_runTopSet π)]
  have hdv : ∀ w ∈ vs, (dvCount π) w + (vs.filter (· < w)).length < (S.filter (· < w)).length := by
    intro w hw
    dsimp only [vs, S] at hw ⊢
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hw
    have hrank := (dvCount_add_card_filter_lt_runTopSet_lt π) hw
    have hfilt_eq : ∀ (A : Finset (Fin n)),
        (((List.finRange n).filter fun u ↦ decide (u ∉ A)).filter (· < w)).length =
          (Finset.univ.filter fun u : Fin n ↦ u < w ∧ u ∉ A).card := fun A ↦ by
      rw [← List.toFinset_card_of_nodup (((List.nodup_finRange n).filter _).filter _)]
      congr 1; ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]; exact and_comm
    rw [hfilt_eq (runBottomSet π), hfilt_eq (runTopSet π)]
    have hpart : ∀ (A : Finset (Fin n)),
        (Finset.univ.filter fun u : Fin n ↦ u < w ∧ u ∈ A).card +
          (Finset.univ.filter fun u : Fin n ↦ u < w ∧ u ∉ A).card =
          (Finset.univ.filter fun u : Fin n ↦ u < w).card := fun A ↦ by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2)]
      congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have h1 := hpart (runTopSet π)
    have h2 := hpart (runBottomSet π)
    omega
  obtain ⟨hperm, hsnd, hlt, hcnt⟩ := chiEListAux_spec (dvCount π) vs S hS hvs hlen hdv
  exact ⟨hperm, hsnd, hlt, fun v hv ↦ hcnt v (by simp [vs, hv])⟩

private lemma chiEList_nodup_fst (π : Perm (Fin n)) :
    ((chiEList π).map Prod.fst).Nodup :=
  ((chiEList_spec π).1.nodup_iff).mpr ((List.nodup_finRange n).filter _)

private lemma chiEList_nodup_snd (π : Perm (Fin n)) :
    ((chiEList π).map Prod.snd).Nodup := by
  rw [(chiEList_spec π).2.1]; exact (List.nodup_finRange n).filter _

/-- The partial bijection `χ_e(π) : [n] \ RT(π) → [n] \ RB(π)` giving the exceedance values
of `χ(π)`. -/
def chiE (π : Perm (Fin n)) : PartialPerm n where
  toFun i := ((chiEList π).find? fun (p : Fin n × Fin n) ↦ decide (p.1 = i)).map Prod.snd
  injOn_isSome := by
    intro x y z hx hy
    rw [Option.map_eq_some_iff] at hx hy
    rcases hx with ⟨⟨x', z'⟩, hfx, hzx⟩
    rcases hy with ⟨⟨y', z''⟩, hfy, hzy⟩
    dsimp only at hzx hzy; subst hzx; subst hzy
    have hx' : x' = x :=
      of_decide_eq_true (List.find?_some (p := fun (p : Fin n × Fin n) ↦ decide (p.1 = x)) hfx)
    have hy' : y' = y :=
      of_decide_eq_true (List.find?_some (p := fun (p : Fin n × Fin n) ↦ decide (p.1 = y)) hfy)
    subst hx'; subst hy'
    have heq := eq_of_mem_of_nodup_map (chiEList_nodup_snd π)
      (List.mem_of_find?_eq_some hfx) (List.mem_of_find?_eq_some hfy) rfl
    exact (Prod.mk.inj heq).1

/-- Definitional unfolding of `(chiE π).toFun`. -/
lemma chiE_def (π : Perm (Fin n)) (i : Fin n) :
    (chiE π).toFun i =
      ((chiEList π).find? fun (p : Fin n × Fin n) ↦ decide (p.1 = i)).map Prod.snd :=
  rfl

/-- Characterization of `(chiE π).toFun i = some v` in terms of `chiEList π`. -/
@[simp, grind =]
lemma toFun_chiE_eq_some_iff (π : Perm (Fin n)) {i v : Fin n} :
    (chiE π).toFun i = some v ↔ (i, v) ∈ (chiEList π) := by
  rw [chiE_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hfind, rfl⟩
    have ha : a = i :=
      of_decide_eq_true (List.find?_some (p := fun (p : Fin n × Fin n) ↦ decide (p.1 = i)) hfind)
    subst ha; exact List.mem_of_find?_eq_some hfind
  · intro hmem
    have his : ((chiEList π).find? fun (p : Fin n × Fin n) ↦ decide (p.1 = i)).isSome :=
      List.find?_isSome.mpr ⟨(i, v), hmem, by simp⟩
    obtain ⟨⟨a, b⟩, hfind⟩ := Option.isSome_iff_exists.mp his
    have ha : a = i :=
      of_decide_eq_true (List.find?_some (p := fun (p : Fin n × Fin n) ↦ decide (p.1 = i)) hfind)
    subst a
    have heq := eq_of_mem_of_nodup_map (chiEList_nodup_fst π) (List.mem_of_find?_eq_some hfind)
      hmem rfl
    exact ⟨(i, b), hfind, congrArg Prod.snd heq⟩

/-- The domain of `chiE π` is the complement of `runTopSet π`. -/
@[simp, grind =]
theorem chiE_dom (π : Perm (Fin n)) : (chiE π).dom = (runTopSet π)ᶜ := by
  ext i
  rw [PartialPerm.mem_dom_iff_exists, Finset.mem_compl]
  constructor
  · rintro ⟨v, hv⟩
    have hmem : i ∈ (chiEList π).map Prod.fst :=
      List.mem_map.mpr ⟨(i, v), (toFun_chiE_eq_some_iff π).mp hv, rfl⟩
    simpa using (chiEList_spec π).1.mem_iff.mp hmem
  · intro hi
    have hmem : i ∈ (chiEList π).map Prod.fst :=
      (chiEList_spec π).1.mem_iff.mpr (by simpa using hi)
    obtain ⟨⟨a, v⟩, hm, rfl⟩ := List.mem_map.mp hmem
    exact ⟨v, (toFun_chiE_eq_some_iff π).mpr hm⟩

/-- The image of `chiE π` is the complement of `runBottomSet π`. -/
@[simp, grind =]
theorem chiE_img (π : Perm (Fin n)) : (chiE π).img = (runBottomSet π)ᶜ := by
  ext v
  rw [PartialPerm.mem_img_iff, Finset.mem_compl]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : v ∈ (chiEList π).map Prod.snd :=
      List.mem_map.mpr ⟨(i, v), (toFun_chiE_eq_some_iff π).mp hi, rfl⟩
    rw [(chiEList_spec π).2.1] at hmem; simpa using hmem
  · intro hv
    have hmem : v ∈ (chiEList π).map Prod.snd := by
      rw [(chiEList_spec π).2.1]; simpa using hv
    obtain ⟨⟨i, b⟩, hm, rfl⟩ := List.mem_map.mp hmem
    exact ⟨i, (toFun_chiE_eq_some_iff π).mpr hm⟩

/-- Every assignment `(chiE π).toFun i = some v` satisfies `i < v` (it is a strict exceedance). -/
theorem lt_of_toFun_chiE_eq_some {π : Perm (Fin n)} {i v : Fin n}
    (h : (chiE π).toFun i = some v) : i < v :=
  (chiEList_spec π).2.2.1 (i, v) ((toFun_chiE_eq_some_iff π).mp h)

/-- For every `v ∉ (runBottomSet π)`, the multiplicity of `v` in `(chiE π).inversionBottoms` equals
`(dvCount π) v`. -/
theorem count_inversionBottoms_chiE (π : Perm (Fin n)) {v : Fin n} (hv : v ∉ (runBottomSet π)) :
    (chiE π).inversionBottoms.count v = (dvCount π) v := by
  have hv_img : v ∈ (chiE π).img := by simp [hv]
  obtain ⟨j, hj⟩ := PartialPerm.mem_img_iff.mp hv_img
  rw [PartialPerm.count_inversionBottoms_of_toFun_eq_some hj]
  have hmem_j : (j, v) ∈ (chiEList π) := (toFun_chiE_eq_some_iff π).mp hj
  have hfind : ((chiEList π).find? fun (q : Fin n × Fin n) ↦ decide (q.2 = v)) = some (j, v) := by
    have his : ((chiEList π).find? fun (q : Fin n × Fin n) ↦ decide (q.2 = v)).isSome :=
      List.find?_isSome.mpr ⟨(j, v), hmem_j, by simp⟩
    obtain ⟨⟨a, b⟩, hf⟩ := Option.isSome_iff_exists.mp his
    have hb : b = v :=
      of_decide_eq_true (List.find?_some (p := fun (q : Fin n × Fin n) ↦ decide (q.2 = v)) hf)
    subst hb
    have heq := eq_of_mem_of_nodup_map (chiEList_nodup_snd π)
      (List.mem_of_find?_eq_some hf) hmem_j rfl
    rwa [heq] at hf
  have hcnt := (chiEList_spec π).2.2.2 v hv
  rw [hfind, Option.getD_some] at hcnt
  rw [← hcnt]
  have hnd_list : (chiEList π).Nodup := List.Nodup.of_map Prod.fst (chiEList_nodup_fst π)
  rw [← List.toFinset_card_of_nodup (hnd_list.filter _)]
  refine Finset.card_bij (fun i _ ↦
      (i, ((Finset.univ.filter fun y ↦ (chiE π).toFun i = some y).toList.head?).getD v))
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨hij, a, hia, hva⟩
    have huniq : (Finset.univ.filter fun y ↦ (chiE π).toFun i = some y) = {a} := by
      ext y; simp [hia, eq_comm]
    simp only [huniq, Finset.toList_singleton, List.head?_cons, Option.getD_some,
      List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨(toFun_chiE_eq_some_iff π).mp hia, hij, hva⟩
  · intro i₁ _ i₂ _ heq; exact (Prod.mk.inj heq).1
  · intro ⟨i, a⟩ hp
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨hp_mem, hij, hva⟩
    have hia : (chiE π).toFun i = some a := (toFun_chiE_eq_some_iff π).mpr hp_mem
    have huniq : (Finset.univ.filter fun y ↦ (chiE π).toFun i = some y) = {a} := by
      ext y; simp [hia, eq_comm]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, a, hia, hva⟩, ?_⟩
    simp only [huniq, Finset.toList_singleton, List.head?_cons, Option.getD_some]

/-- The multiset of inversion bottoms of `chiE π` equals the multiset of descent views of `π`
which are not run bottoms. -/
theorem inversionBottoms_chiE (π : Perm (Fin n)) :
    (chiE π).inversionBottoms = (descentViewBottoms π).filter (· ∉ (runBottomSet π)) := by
  refine Multiset.ext.mpr fun v ↦ ?_
  by_cases hv : v ∈ (runBottomSet π)
  · rw [Multiset.count_filter_of_neg (by simp [hv]), PartialPerm.count_inversionBottoms,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    simp only [PartialPerm.mem_inversions_iff] at hp
    intro hfp
    have himg : v ∈ (chiE π).img := PartialPerm.mem_img_iff.mpr ⟨p.2, hfp⟩
    rw [chiE_img] at himg
    exact Finset.mem_compl.mp himg hv
  · rw [Multiset.count_filter_of_pos (p := (· ∉ (runBottomSet π))) hv, ← dvCount_def,
      count_inversionBottoms_chiE π hv]

/-- Any partial permutation `f : PartialPerm n` with domain `(runTopSet π)ᶜ`, image
`(runBottomSet π)ᶜ`, and `f.inversionBottoms = (descentViewBottoms π).filter (· ∉ (runBottomSet π))`
equals `chiE π`. -/
theorem chiE_unique (π : Perm (Fin n)) {f : PartialPerm n}
    (hdom : f.dom = (runTopSet π)ᶜ) (himg : f.img = (runBottomSet π)ᶜ)
    (hinv : f.inversionBottoms = (descentViewBottoms π).filter (· ∉ (runBottomSet π))) :
    f = (chiE π) := by
  have hpre : ∀ k : ℕ, ∀ v : Fin n, v.val < k → v ∉ (runBottomSet π) →
      f.preimage? v = (chiE π).preimage? v := by
    intro k
    induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hvk hv_not
      have hv_f : v ∈ f.img := himg ▸ Finset.mem_compl.mpr hv_not
      have hv_g : v ∈ (chiE π).img := (chiE_img π) ▸ Finset.mem_compl.mpr hv_not
      obtain ⟨i₁, hi₁⟩ := PartialPerm.mem_img_iff.mp hv_f
      obtain ⟨i₂, hi₂⟩ := PartialPerm.mem_img_iff.mp hv_g
      let S : Finset (Fin n) := Finset.univ.filter fun i ↦
        i ∈ f.dom ∧ ∀ w : Fin n, f.toFun i = some w → v ≤ w
      have hS_eq : S = Finset.univ.filter fun i ↦
          i ∈ (chiE π).dom ∧ ∀ w : Fin n, (chiE π).toFun i = some w → v ≤ w := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hdom, chiE_dom]
        refine and_congr_right fun _ ↦ ⟨fun hf w hw ↦ ?_, fun hg w hw ↦ ?_⟩
        · by_contra hlt; rw [not_le] at hlt
          have hw_not : w ∉ (runBottomSet π) := by
            have himg_w : w ∈ (chiE π).img := PartialPerm.mem_img_iff.mpr ⟨i, hw⟩
            rw [chiE_img] at himg_w; exact Finset.mem_compl.mp himg_w
          have hpre_w := ih w (by omega) hw_not
          have hfw : f.toFun i = some w := by
            rw [← PartialPerm.preimage?_eq_some_iff, hpre_w, PartialPerm.preimage?_eq_some_iff]
            exact hw
          exact absurd (hf w hfw) (not_le_of_gt hlt)
        · by_contra hlt; rw [not_le] at hlt
          have hw_not : w ∉ (runBottomSet π) := by
            have himg_w : w ∈ f.img := PartialPerm.mem_img_iff.mpr ⟨i, hw⟩
            rw [himg] at himg_w; exact Finset.mem_compl.mp himg_w
          have hpre_w := ih w (by omega) hw_not
          have hgw : (chiE π).toFun i = some w := by
            rw [← PartialPerm.preimage?_eq_some_iff, ← hpre_w, PartialPerm.preimage?_eq_some_iff]
            exact hw
          exact absurd (hg w hgw) (not_le_of_gt hlt)
      have hi₁_S : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        PartialPerm.mem_dom_iff_exists.mpr ⟨v, hi₁⟩, fun w hw ↦ by
          rw [Option.some.inj (hi₁.symm.trans hw)]⟩
      have hi₂_S : i₂ ∈ S := hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        PartialPerm.mem_dom_iff_exists.mpr ⟨v, hi₂⟩, fun w hw ↦ by
          rw [Option.some.inj (hi₂.symm.trans hw)]⟩
      have hcnt₁ : f.inversionBottoms.count v = (S.filter (· < i₁)).card := by
        rw [PartialPerm.count_inversionBottoms_of_toFun_eq_some hi₁]
        congr 1; ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hii₁, a, hia, hva⟩
          exact ⟨⟨PartialPerm.mem_dom_iff_exists.mpr ⟨a, hia⟩,
            fun w hw ↦ Option.some.inj (hia.symm.trans hw) ▸ hva.le⟩, hii₁⟩
        · rintro ⟨⟨hdom_i, hle⟩, hii₁⟩
          obtain ⟨a, hia⟩ := PartialPerm.mem_dom_iff_exists.mp hdom_i
          have hne : a ≠ v := fun heq ↦ hii₁.ne (f.injOn_isSome hia (heq ▸ hi₁))
          exact ⟨hii₁, a, hia, lt_of_le_of_ne (hle a hia) hne.symm⟩
      have hcnt₂ : (chiE π).inversionBottoms.count v = (S.filter (· < i₂)).card := by
        rw [PartialPerm.count_inversionBottoms_of_toFun_eq_some hi₂, hS_eq]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hii₂, a, hia, hva⟩
          exact ⟨⟨PartialPerm.mem_dom_iff_exists.mpr ⟨a, hia⟩,
            fun w hw ↦ Option.some.inj (hia.symm.trans hw) ▸ hva.le⟩, hii₂⟩
        · rintro ⟨⟨hdom_i, hle⟩, hii₂⟩
          obtain ⟨a, hia⟩ := PartialPerm.mem_dom_iff_exists.mp hdom_i
          have hne : a ≠ v := fun heq ↦ hii₂.ne ((chiE π).injOn_isSome hia (heq ▸ hi₂))
          exact ⟨hii₂, a, hia, lt_of_le_of_ne (hle a hia) hne.symm⟩
      have hcnt_eq : (S.filter (· < i₁)).card = (S.filter (· < i₂)).card := by
        rw [← hcnt₁, ← hcnt₂, hinv, inversionBottoms_chiE]
      have hi_eq := eq_of_card_filter_lt_eq hi₁_S hi₂_S hcnt_eq
      subst hi_eq
      rw [PartialPerm.preimage?_eq_some_iff.mpr hi₁, PartialPerm.preimage?_eq_some_iff.mpr hi₂]
  refine PartialPerm.ext (funext fun x ↦ ?_)
  cases hx : f.toFun x with
  | none =>
    have hx_not : x ∉ f.dom := PartialPerm.notMem_dom_iff.mpr hx
    rw [hdom, ← chiE_dom] at hx_not
    exact (PartialPerm.notMem_dom_iff.mp hx_not).symm
  | some v =>
    have hv_not : v ∉ (runBottomSet π) := by
      have hv_img : v ∈ f.img := PartialPerm.mem_img_iff.mpr ⟨x, hx⟩
      rw [himg] at hv_img; exact Finset.mem_compl.mp hv_img
    have hpre_eq := hpre n v v.isLt hv_not
    have hfx : f.preimage? v = some x := PartialPerm.preimage?_eq_some_iff.mpr hx
    rw [hfx] at hpre_eq
    exact (PartialPerm.preimage?_eq_some_iff.mp hpre_eq.symm).symm

end ChiEConstruction


end Papers.arxiv_2111_02973
