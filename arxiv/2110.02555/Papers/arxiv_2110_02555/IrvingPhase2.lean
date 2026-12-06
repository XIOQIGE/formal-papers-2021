module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02555.Irving
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists

/-!
# Irving's Algorithm for SRI: Phase 2, Soundness, and Completeness

All-or-nothing rotation elimination (Phase 2 of Irving's algorithm, [Irving1985];
[GusfieldIrving1989], Section 4.2) and complete soundness/completeness proofs for `irving`.

## Main definitions

* `rotNext`, `findRotation`, `elimRotation`: exposed rotation discovery and elimination.
* `phase2Step`, `irvingPhase2`, `irving`: Phase 2 loop and complete SRI solver.

## Main results

* `irving_sound`: whenever `I` is well-formed and `irving I = some M`, `M` is a stable matching
  of `I`.
* `irving_complete`: whenever `I` is well-formed and admits a stable matching, `irving I` returns
  some stable matching of `I`.
* `irving_isSome_iff`: `(irving I).isSome ↔ I.AdmitsStableMatching` for well-formed `I`.
-/

public section

namespace Papers.arxiv_2110_02555

open SRIInstance

/-! ### Phase 2 definitions -/

/-- Second-choice pointer `x ↦ last(T(second(T(x))))` used to expose a rotation in Phase 2. -/
@[expose] def rotNext (T : SRIInstance) (x : ℕ) : ℕ :=
  (T.prefList ((T.prefList x).getD 1 0)).getLastD 0

/-- Find an exposed rotation `[a_0, ..., a_{k-1}]` starting from an agent `i₀` with list
length at least `2`. -/
@[expose] def findRotation (T : SRIInstance) (i₀ : ℕ) : List ℕ :=
  let n := T.numAgents
  let seq := (List.range (n + 1)).map fun r => (rotNext T)^[r] i₀
  let r := ((List.range (n + 1)).find? fun idx =>
    (List.range idx).any fun j => decide (seq.getD j 0 = seq.getD idx 0)).getD n
  let s := ((List.range r).find? fun j => decide (seq.getD j 0 = seq.getD r 0)).getD 0
  (List.range (r - s)).map fun t => seq.getD (s + t) 0

/-- Eliminate the rotation `aRot = [a_0, ..., a_{k-1}]` from table `T` symmetrically. -/
@[expose] def elimRotation (T : SRIInstance) (aRot : List ℕ) : SRIInstance :=
  let bPairs := aRot.map fun a => (a, (T.prefList a).getD 1 0)
  ⟨(List.range T.numAgents).map fun u =>
    (T.prefList u).filter fun v =>
      !(bPairs.any fun ab =>
        (decide (u = ab.2) && T.prefersBool ab.2 ab.1 v) ||
        (decide (v = ab.2) && T.prefersBool ab.2 ab.1 u))⟩

/-- One step of Irving Phase 2 on `Option SRIInstance`. Returns `none` if an odd rotation empties
an active agent's preference list (certifying no stable matching exists). -/
@[expose] def phase2Step (st : Option SRIInstance) : Option SRIInstance :=
  match st with
  | none => none
  | some T =>
    match (List.range T.numAgents).find? fun i => decide (2 ≤ (T.prefList i).length) with
    | none => some T
    | some i₀ =>
      let aRot := findRotation T i₀
      let T' := elimRotation T aRot
      if (List.range T.numAgents).any fun x =>
          !(T.prefList x).isEmpty && (T'.prefList x).isEmpty then
        none
      else
        some T'

/-- Phase 2 of Irving's algorithm: iterate `phase2Step` for `n^2` steps. -/
@[expose] def irvingPhase2 (T : SRIInstance) : Option SRIInstance :=
  phase2Step^[T.numAgents * T.numAgents] (some T)

/-- **Irving's algorithm** ([Irving1985]; [GusfieldIrving1989], Section 4.2): returns `some M`
with a stable matching `M` if `I` is a well-formed SRI instance admitting a stable matching,
and `none` otherwise. -/
@[expose] def irving (I : SRIInstance) : Option SRIMatching :=
  if isWellFormedBool I then
    match irvingPhase2 (irvingPhase1 I) with
    | none => none
    | some T => some ⟨T.prefs.map List.head?⟩
  else
    none

/-! ### Phase 2 correctness: rotation properties, all-or-nothing, and soundness/completeness -/

theorem elimRotation_numAgents (T : SRIInstance) (aRot : List ℕ) :
    (elimRotation T aRot).numAgents = T.numAgents := by
  simp [elimRotation, numAgents]

theorem elimRotation_prefList {T : SRIInstance} {aRot : List ℕ} {u : ℕ}
    (hu : u < T.numAgents) :
    (elimRotation T aRot).prefList u =
      (T.prefList u).filter fun v =>
        !((aRot.map fun a => (a, (T.prefList a).getD 1 0)).any fun ab =>
          (decide (u = ab.2) && T.prefersBool ab.2 ab.1 v) ||
          (decide (v = ab.2) && T.prefersBool ab.2 ab.1 u)) := by
  rw [prefList_eq_getElem (by rw [elimRotation_numAgents]; exact hu)]
  simp [elimRotation]

theorem elimRotation_sublist {T : SRIInstance} {aRot : List ℕ} {u : ℕ}
    (hu : u < T.numAgents) :
    ((elimRotation T aRot).prefList u).Sublist (T.prefList u) := by
  rw [elimRotation_prefList hu]
  exact List.filter_sublist

private theorem mem_elimRotation_iff {T : SRIInstance} {aRot : List ℕ} {u v : ℕ}
    (hu : u < T.numAgents) :
    v ∈ (elimRotation T aRot).prefList u ↔
      v ∈ T.prefList u ∧
        ∀ a ∈ aRot,
          ¬ (u = (T.prefList a).getD 1 0 ∧ T.Prefers u a v) ∧
          ¬ (v = (T.prefList a).getD 1 0 ∧ T.Prefers v a u) := by
  rw [elimRotation_prefList hu, List.mem_filter]
  have hnot : ∀ b : Bool, (!b) = true ↔ b = false := by intro b; cases b <;> simp
  rw [hnot, List.any_eq_false]
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun a ha => ?_⟩
    have hfa := hall (a, (T.prefList a).getD 1 0) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    dsimp only at hfa
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, not_or] at hfa
    refine ⟨?_, ?_⟩
    · rintro ⟨hu_eq, hpref⟩
      exact hfa.1 ⟨decide_eq_true hu_eq, prefersBool_eq_true_iff.mpr (hu_eq ▸ hpref)⟩
    · rintro ⟨hv_eq, hpref⟩
      exact hfa.2 ⟨decide_eq_true hv_eq, prefersBool_eq_true_iff.mpr (hv_eq ▸ hpref)⟩
  · rintro ⟨hm, hall⟩
    refine ⟨hm, ?_⟩
    rintro ⟨a, b⟩ hab
    obtain ⟨a', ha', hpair⟩ := List.mem_map.mp hab
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    dsimp only
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      have hu_eq := of_decide_eq_true h1
      exact (hall a' ha').1 ⟨hu_eq, hu_eq.symm ▸ prefersBool_eq_true_iff.mp h2⟩
    · rintro ⟨h1, h2⟩
      have hv_eq := of_decide_eq_true h1
      exact (hall a' ha').2 ⟨hv_eq, hv_eq.symm ▸ prefersBool_eq_true_iff.mp h2⟩

private theorem IsStableTable.rotNext_spec {I T : SRIInstance}
    (hwf : I.IsWellFormed) (hst : IsStableTable I T) {x : ℕ}
    (hx_lt : x < I.numAgents) (hx_len : 2 ≤ (T.prefList x).length) :
    let y := (T.prefList x).getD 1 0
    let z := rotNext T x
    y < I.numAgents ∧ z < I.numAgents ∧
    2 ≤ (T.prefList y).length ∧ 2 ≤ (T.prefList z).length ∧
    y ∈ T.prefList x ∧ x ∈ T.prefList y ∧
    (T.prefList y).getLast? = some z ∧ (T.prefList z).head? = some y ∧
    z ≠ x ∧ T.Prefers y x z := by
  have hTwf := hst.1.isWellFormed hwf
  have hy_eq : (T.prefList x).getD 1 0 = (T.prefList x)[1]'(by omega) :=
    List.getD_eq_getElem _ _ (by omega)
  set y := (T.prefList x).getD 1 0
  have hy_mem : y ∈ T.prefList x := by rw [hy_eq]; exact List.getElem_mem _
  have hy_lt : y < I.numAgents := hst.1.1 ▸ (hTwf.2.1 x (hst.1.1 ▸ hx_lt) y hy_mem).1
  have hx_mem_y : x ∈ T.prefList y := (hst.1.2.2 x hx_lt y hy_lt).mp hy_mem
  have hy_ne : T.prefList y ≠ [] := fun hnil => by rw [hnil] at hx_mem_y; simp at hx_mem_y
  set z := rotNext T x
  have hz_last : (T.prefList y).getLast? = some z := getLast?_eq_getLastD hy_ne
  have hz_mem_y : z ∈ T.prefList y := List.mem_of_getLast? hz_last
  have hz_lt : z < I.numAgents := hst.1.1 ▸ (hTwf.2.1 y (hst.1.1 ▸ hy_lt) z hz_mem_y).1
  have hz_head : (T.prefList z).head? = some y := hst.head_of_last hwf hy_lt hz_last
  have hzx : z ≠ x := by
    intro hEq
    rw [hEq] at hz_head
    have hidx0 : (T.prefList x).idxOf y = 0 := (head?_eq_some_idxOf_zero hz_head).2
    have hidx1 : (T.prefList x).idxOf y = 1 := by
      have hnodup := hTwf.1 x (hst.1.1 ▸ hx_lt)
      rw [hy_eq, List.Nodup.idxOf_getElem hnodup]
    omega
  have hy_len : 2 ≤ (T.prefList y).length := by
    cases hl : T.prefList y with
    | nil => exact absurd hl hy_ne
    | cons a as =>
      cases as with
      | nil =>
        rw [hl] at hx_mem_y hz_mem_y
        simp only [List.mem_singleton] at hx_mem_y hz_mem_y
        exact absurd (hz_mem_y.trans hx_mem_y.symm) hzx
      | cons _ _ => simp
  have hz_len : 2 ≤ (T.prefList z).length := by
    cases hl : T.prefList z with
    | nil => rw [hl] at hz_head; simp at hz_head
    | cons a as =>
      cases as with
      | nil =>
        have hya : a = y := by rw [hl] at hz_head; simpa using hz_head
        subst hya
        have hlast_z : (T.prefList z).getLast? = some y := by rw [hl]; simp
        have hhead_y : (T.prefList y).head? = some z := hst.head_of_last hwf hz_lt hlast_z
        have hlt := getLast?_eq_some_idxOf_lt (hTwf.1 y (hst.1.1 ▸ hy_lt))
          hz_last hx_mem_y hzx.symm
        rw [(head?_eq_some_idxOf_zero hhead_y).2] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
      | cons _ _ => simp
  have hpref_yxz : T.Prefers y x z :=
    ⟨hx_mem_y, hz_mem_y, getLast?_eq_some_idxOf_lt (hTwf.1 y (hst.1.1 ▸ hy_lt))
      hz_last hx_mem_y hzx.symm⟩
  exact ⟨hy_lt, hz_lt, hy_len, hz_len, hy_mem, hx_mem_y, hz_last, hz_head, hzx, hpref_yxz⟩

private theorem findRotation_spec {I T : SRIInstance}
    (hwf : I.IsWellFormed) (hst : IsStableTable I T) {i₀ : ℕ}
    (hi₀_lt : i₀ < I.numAgents) (hi₀_len : 2 ≤ (T.prefList i₀).length) :
    let aRot := findRotation T i₀
    2 ≤ aRot.length ∧ aRot.Nodup ∧
    (∀ a ∈ aRot, a < I.numAgents ∧ 2 ≤ (T.prefList a).length) ∧
    (∀ t (ht : t < aRot.length),
      rotNext T aRot[t] = aRot[(t + 1) % aRot.length]'(Nat.mod_lt _ (by omega))) := by
  have hiter_good : ∀ r : ℕ,
      (rotNext T)^[r] i₀ < I.numAgents ∧ 2 ≤ (T.prefList ((rotNext T)^[r] i₀)).length := by
    intro r
    induction r with
    | zero => exact ⟨hi₀_lt, hi₀_len⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      have hs := hst.rotNext_spec hwf ih.1 ih.2
      exact ⟨hs.2.1, hs.2.2.2.1⟩
  let n := T.numAgents
  have hn_eq : n = I.numAgents := hst.1.1
  let seq := (List.range (n + 1)).map fun r => (rotNext T)^[r] i₀
  have hseq_len : seq.length = n + 1 := by simp [seq]
  have hseq_get : ∀ r < n + 1, seq.getD r 0 = (rotNext T)^[r] i₀ := by
    intro r hr
    rw [List.getD_eq_getElem _ _ (by rw [hseq_len]; exact hr)]
    dsimp only [seq]
    rw [List.getElem_map, List.getElem_range]
  have hex_rep : ∃ r ∈ List.range (n + 1),
      ((List.range r).any fun j => decide (seq.getD j 0 = seq.getD r 0)) = true := by
    let f : Fin (n + 1) → Fin n := fun k =>
      ⟨(rotNext T)^[k.val] i₀, by have := (hiter_good k.val).1; omega⟩
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at this
      omega
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨x, y, hxy, hne⟩ := hnotinj
    have hval : (rotNext T)^[x.val] i₀ = (rotNext T)^[y.val] i₀ := congrArg Fin.val hxy
    have hne_val : x.val ≠ y.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · refine ⟨y.val, List.mem_range.mpr y.isLt, ?_⟩
      rw [List.any_eq_true]
      exact ⟨x.val, List.mem_range.mpr hlt,
        by rw [hseq_get x.val x.isLt, hseq_get y.val y.isLt]; simp [hval]⟩
    · refine ⟨x.val, List.mem_range.mpr x.isLt, ?_⟩
      rw [List.any_eq_true]
      exact ⟨y.val, List.mem_range.mpr hgt,
        by rw [hseq_get y.val y.isLt, hseq_get x.val x.isLt]; simp [hval]⟩
  have hfind_some : ((List.range (n + 1)).find? fun idx =>
      (List.range idx).any fun j => decide (seq.getD j 0 = seq.getD idx 0)).isSome := by
    rw [List.find?_isSome]
    exact hex_rep
  obtain ⟨r, hr_find⟩ := Option.isSome_iff_exists.mp hfind_some
  have hr_lt : r < n + 1 := List.mem_range.mp (List.mem_of_find?_eq_some hr_find)
  have hr_any : ((List.range r).any fun j => decide (seq.getD j 0 = seq.getD r 0)) = true := by
    simpa using List.find?_some hr_find
  have hr_min : ∀ idx < r, ∀ j < idx, seq.getD j 0 ≠ seq.getD idx 0 := by
    intro idx hidx j hj hEq
    obtain ⟨_, xs, ys, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hr_find
    have hidx_in_xs : idx ∈ xs := by
      have hmem_range : idx ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_trans hidx hr_lt)
      rw [hsplit] at hmem_range
      rcases List.mem_append.mp hmem_range with hx | hy
      · exact hx
      · exfalso
        have hlen_xs : xs.length = r := by
          have := congrArg (fun l => l[xs.length]?) hsplit
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at this
          have hxs_lt : xs.length < n + 1 := by
            have hl := congrArg List.length hsplit
            simp only [List.length_range, List.length_append, List.length_cons] at hl
            omega
          rw [List.getElem?_eq_getElem (by simp [hxs_lt]), List.getElem_range] at this
          exact Option.some.inj this
        have hidx_xs_lt : idx < xs.length := hlen_xs ▸ hidx
        have hget := congrArg (fun l => l[idx]?) hsplit
        rw [List.getElem?_eq_getElem (by simp [Nat.lt_trans hidx hr_lt]), List.getElem_range,
          List.getElem?_append_left hidx_xs_lt] at hget
        have hnodup_r : (List.range (n + 1)).Nodup := List.nodup_range
        rw [hsplit, List.nodup_append] at hnodup_r
        have hidx_xs : idx ∈ xs := List.mem_of_getElem? hget.symm
        exact hnodup_r.2.2 idx hidx_xs idx hy rfl
    have hfalse_idx := hpre idx hidx_in_xs
    have htrue_idx :
        ((List.range idx).any fun j => decide (seq.getD j 0 = seq.getD idx 0)) = true := by
      rw [List.any_eq_true]
      exact ⟨j, List.mem_range.mpr hj, by rw [hEq]; exact decide_eq_true rfl⟩
    rw [htrue_idx] at hfalse_idx
    simp at hfalse_idx
  have hs_some : ((List.range r).find? fun j => decide (seq.getD j 0 = seq.getD r 0)).isSome := by
    rw [List.find?_isSome]
    obtain ⟨j, hj, hjd⟩ := List.any_eq_true.mp hr_any
    exact ⟨j, hj, hjd⟩
  obtain ⟨s, hs_find⟩ := Option.isSome_iff_exists.mp hs_some
  have hs_lt : s < r := List.mem_range.mp (List.mem_of_find?_eq_some hs_find)
  have hs_eq : seq.getD s 0 = seq.getD r 0 := by simpa using List.find?_some hs_find
  have haRot_eq : findRotation T i₀ = (List.range (r - s)).map fun t => seq.getD (s + t) 0 := by
    unfold findRotation
    dsimp only [n, seq]
    rw [hr_find]
    dsimp only [Option.getD_some]
    rw [hs_find]
    rfl
  have hlen_ge2 : 2 ≤ r - s := by
    by_contra hlt2
    have hrs : r = s + 1 := by omega
    rw [hseq_get s (Nat.lt_trans hs_lt hr_lt), hseq_get r hr_lt, hrs,
      Function.iterate_succ_apply'] at hs_eq
    have hspec := hst.rotNext_spec hwf (hiter_good s).1 (hiter_good s).2
    exact hspec.2.2.2.2.2.2.2.2.1 hs_eq.symm
  have hres :
      let L := (List.range (r - s)).map fun t => seq.getD (s + t) 0
      2 ≤ L.length ∧ L.Nodup ∧
      (∀ a ∈ L, a < I.numAgents ∧ 2 ≤ (T.prefList a).length) ∧
      (∀ t (ht : t < L.length),
        rotNext T L[t] = L[(t + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    refine ⟨by simp [hlen_ge2], ?_, ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hEq
      simp only [List.length_map, List.length_range] at ht₁ ht₂
      simp only [List.getElem_map, List.getElem_range] at hEq
      apply Fin.ext
      dsimp only
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hr_min (s + t₂) (by omega) (s + t₁) (by omega) hEq
      · exact hr_min (s + t₁) (by omega) (s + t₂) (by omega) hEq.symm
    · intro a ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      have ht_lt : t < r - s := List.mem_range.mp ht
      rw [hseq_get (s + t) (by omega)]
      exact hiter_good (s + t)
    · intro t ht
      simp only [List.length_map, List.length_range] at ht ⊢
      simp only [List.getElem_map, List.getElem_range]
      rw [hseq_get (s + t) (by omega)]
      by_cases hlast : t + 1 < r - s
      · rw [Nat.mod_eq_of_lt hlast, hseq_get (s + (t + 1)) (by omega)]
        rw [show s + (t + 1) = (s + t) + 1 by omega, Function.iterate_succ_apply']
      · have hteq : t + 1 = r - s := by omega
        rw [hteq, Nat.mod_self, Nat.add_zero, hs_eq, hseq_get r hr_lt]
        rw [show r = (s + t) + 1 by omega, Function.iterate_succ_apply']
  simpa only [← haRot_eq] using hres

/-- Phase 2 step invariant: preserves `IsStableTable` and the existence of a stable matching
contained in the table, and strictly decreases `totalLen` on every active step. -/
private theorem phase2Step_spec {I T : SRIInstance} (hwf : I.IsWellFormed)
    (hst : IsStableTable I T) :
    match phase2Step (some T) with
    | none => ¬ ∃ M, I.IsStable M ∧ ContainedIn T M
    | some T' =>
      IsStableTable I T' ∧
      ((∃ M, I.IsStable M ∧ ContainedIn T M) ↔ (∃ M, I.IsStable M ∧ ContainedIn T' M)) ∧
      (totalLen T' < totalLen T ∨ ∀ i < I.numAgents, (T.prefList i).length ≤ 1) := by
  unfold phase2Step
  dsimp only
  cases hfind : (List.range T.numAgents).find? (fun i => decide (2 ≤ (T.prefList i).length)) with
  | none =>
    refine ⟨hst, Iff.rfl, Or.inr fun i hi => ?_⟩
    have hnone := List.find?_eq_none.mp hfind i (List.mem_range.mpr (hst.1.1 ▸ hi))
    have : ¬ (2 ≤ (T.prefList i).length) := by simpa using hnone
    omega
  | some i₀ =>
    have hi₀_lt : i₀ < I.numAgents := hst.1.1 ▸ List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hi₀_len : 2 ≤ (T.prefList i₀).length := by simpa using List.find?_some hfind
    set aRot := findRotation T i₀
    set T' := elimRotation T aRot
    have hTwf := hst.1.isWellFormed hwf
    obtain ⟨hk_ge2, haRot_nodup, haRot_good, haRot_cyc⟩ :=
      findRotation_spec hwf hst hi₀_lt hi₀_len
    have hsub' : IsSubTable I T' := by
      refine ⟨by rw [elimRotation_numAgents, hst.1.1], fun u hu => ?_, fun u hu v hv => ?_⟩
      · exact (elimRotation_sublist (hst.1.1 ▸ hu)).trans (hst.1.2.1 u hu)
      · rw [mem_elimRotation_iff (hst.1.1 ▸ hu), mem_elimRotation_iff (hst.1.1 ▸ hv),
          hst.1.2.2 u hu v hv]
        constructor <;> rintro ⟨hm, hall⟩ <;>
          exact ⟨hm, fun a ha => ⟨(hall a ha).2, (hall a ha).1⟩⟩
    have hrot_idx : ∀ t (ht : t < aRot.length),
        let a := aRot[t]
        let bNext := (T.prefList a).getD 1 0
        let aNext := aRot[(t + 1) % aRot.length]'(Nat.mod_lt _ (by omega))
        a < I.numAgents ∧ 2 ≤ (T.prefList a).length ∧
        bNext < I.numAgents ∧ 2 ≤ (T.prefList bNext).length ∧
        bNext ∈ T.prefList a ∧ a ∈ T.prefList bNext ∧
        (T.prefList bNext).getLast? = some aNext ∧ (T.prefList aNext).head? = some bNext ∧
        T.Prefers bNext a aNext := by
      intro t ht
      have hgood := haRot_good aRot[t] (List.getElem_mem ht)
      have hs := hst.rotNext_spec hwf hgood.1 hgood.2
      have hcyc := haRot_cyc t ht
      refine ⟨hgood.1, hgood.2, hs.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hcyc ▸ hs.2.2.2.2.2.2.1, hcyc ▸ hs.2.2.2.2.2.2.2.1, hcyc ▸ hs.2.2.2.2.2.2.2.2.2⟩
    have hfirst_eq_b : ∀ a ∈ aRot, ∃ t, ∃ (ht : t < aRot.length),
        (T.prefList a).head? = some ((T.prefList aRot[t]).getD 1 0) := by
      intro a ha
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
      let t := if idx = 0 then aRot.length - 1 else idx - 1
      have ht : t < aRot.length := by dsimp only [t]; split_ifs <;> omega
      have hmod : (t + 1) % aRot.length = idx := by
        dsimp only [t]
        split_ifs with h0
        · subst h0
          rw [show aRot.length - 1 + 1 = aRot.length by omega, Nat.mod_self]
        · rw [show idx - 1 + 1 = idx by omega, Nat.mod_eq_of_lt hidx]
      have hri := hrot_idx t ht
      refine ⟨t, ht, ?_⟩
      simpa [hmod] using hri.2.2.2.2.2.2.2.1
    have hb_inj : ∀ t₁ t₂ (ht₁ : t₁ < aRot.length) (ht₂ : t₂ < aRot.length),
        (T.prefList aRot[t₁]).getD 1 0 = (T.prefList aRot[t₂]).getD 1 0 → t₁ = t₂ := by
      intro t₁ t₂ ht₁ ht₂ hEq
      have h1 := (hrot_idx t₁ ht₁).2.2.2.2.2.2.1
      have h2 := (hrot_idx t₂ ht₂).2.2.2.2.2.2.1
      rw [hEq, h2] at h1
      have hmod := (List.Nodup.getElem_inj_iff haRot_nodup).mp (Option.some.inj h1)
      by_cases h1lt : t₁ + 1 < aRot.length <;> by_cases h2lt : t₂ + 1 < aRot.length
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod; omega
      · rw [Nat.mod_eq_of_lt h1lt, show t₂ + 1 = aRot.length by omega, Nat.mod_self] at hmod
        omega
      · rw [show t₁ + 1 = aRot.length by omega, Nat.mod_self, Nat.mod_eq_of_lt h2lt] at hmod
        omega
      · omega
    have hall_or_nothing : ∀ M, I.IsStable M → ContainedIn T M →
        (∀ a ∈ aRot, M.ofPartner a = (T.prefList a).head?) ∨ ContainedIn T' M := by
      intro M hM hcont
      by_cases hall_first : ∀ a ∈ aRot, M.ofPartner a = (T.prefList a).head?
      · exact Or.inl hall_first
      · right
        have hstep_not : ∀ t (ht : t < aRot.length),
            M.ofPartner aRot[t] ≠ (T.prefList aRot[t]).head? →
            let bNext := (T.prefList aRot[t]).getD 1 0
            let aNext := aRot[(t + 1) % aRot.length]'(Nat.mod_lt _ (by omega))
            (∃ w, M.ofPartner bNext = some w ∧ (w = aRot[t] ∨ T.Prefers bNext w aRot[t])) ∧
            M.ofPartner aNext ≠ (T.prefList aNext).head? := by
          intro t ht hne_head
          have hri := hrot_idx t ht
          set a := aRot[t]
          set bNext := (T.prefList a).getD 1 0
          set aNext := aRot[(t + 1) % aRot.length]'(Nat.mod_lt _ (by omega))
          have ha_len : 2 ≤ (T.prefList a).length := hri.2.1
          have ha_ne : T.prefList a ≠ [] := fun hnil => by rw [hnil] at ha_len; simp at ha_len
          have hMa_some := hst.matched_of_nonempty hwf hM hcont hri.1 ha_ne
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hMa_some
          have hp_T : p ∈ T.prefList a := hcont a (hst.1.1.symm ▸ hri.1) p hp
          have hp_idx_ge1 : 1 ≤ (T.prefList a).idxOf p := by
            cases hl : T.prefList a with
            | nil => rw [hl] at hp_T; simp at hp_T
            | cons x xs =>
              have hpx : p ≠ x := fun hEq => by
                apply hne_head
                rw [hp, hl, hEq]; rfl
              rw [List.idxOf_cons_ne _ hpx.symm]
              omega
          have hb_idx1 : (T.prefList a).idxOf bNext = 1 := by
            have hnodup := hTwf.1 a (hst.1.1 ▸ hri.1)
            have h1 : bNext = (T.prefList a)[1]'(by omega) :=
              List.getD_eq_getElem _ _ (by omega)
            rw [h1, List.Nodup.idxOf_getElem hnodup]
          have hb_len : 2 ≤ (T.prefList bNext).length := hri.2.2.2.1
          have hb_ne : T.prefList bNext ≠ [] := fun hnil => by rw [hnil] at hb_len; simp at hb_len
          have hMb_some := hst.matched_of_nonempty hwf hM hcont hri.2.2.1 hb_ne
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hMb_some
          have hw_T : w ∈ T.prefList bNext := hcont bNext (hst.1.1.symm ▸ hri.2.2.1) w hw
          have hw_ge_a : w = a ∨ T.Prefers bNext w a := by
            by_cases hpb : p = bNext
            · left
              have := hM.1.symm hp
              rw [hpb, hw] at this
              exact Option.some.inj this
            · right
              have hp_idx_gt1 : 1 < (T.prefList a).idxOf p := by
                rcases Nat.lt_or_eq_of_le hp_idx_ge1 with hgt | heq
                · exact hgt
                · exact absurd (eq_of_idxOf_eq hp_T hri.2.2.2.2.1 (heq.symm.trans hb_idx1.symm))
                    hpb
              have hpref_abp : I.Prefers a bNext p :=
                ((hst.1.prefers_iff hwf hri.1).mp
                  ⟨hri.2.2.2.2.1, hp_T, by change (T.prefList a).idxOf bNext < _; omega⟩).2.2
              have hwa_ne : w ≠ a := fun hEq => by
                have := hM.1.symm (hEq ▸ hw); rw [hp] at this
                exact hpb (Option.some.inj this)
              rcases prefers_or_prefers_of_ne hw_T hri.2.2.2.2.2.1 hwa_ne with hwa | haw
              · exact hwa
              · exfalso
                have hacc : I.Acceptable a bNext :=
                  (hwf.acceptable_iff hri.1).mpr ((hst.1.2.1 a hri.1).subset hri.2.2.2.2.1)
                have hpref_ba := ((hst.1.prefers_iff hwf hri.2.2.1).mp haw).2.2
                exact hM.not_blockingPair ⟨hwf.ne_of_acceptable hacc, hacc,
                  ⟨hacc.mem_left, by rw [hp]; exact hpref_abp⟩,
                  ⟨hacc.mem_right, by rw [hw]; exact hpref_ba⟩⟩
          refine ⟨⟨w, hw, hw_ge_a⟩, ?_⟩
          intro hMaNext
          rw [hri.2.2.2.2.2.2.2.1] at hMaNext
          have hMb_eq : M.ofPartner bNext = some aNext := hM.1.symm hMaNext
          rw [hw] at hMb_eq
          have hwaNext : w = aNext := Option.some.inj hMb_eq
          subst hwaNext
          rcases hw_ge_a with hEq | hlt
          · exact hri.2.2.2.2.2.2.2.2.ne hEq.symm
          · exact hri.2.2.2.2.2.2.2.2.asymm hlt
        have hex_not : ∃ t, ∃ (ht : t < aRot.length),
            M.ofPartner aRot[t] ≠ (T.prefList aRot[t]).head? := by
          simp only [not_forall] at hall_first
          obtain ⟨a, ha, hne⟩ := hall_first
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
          exact ⟨t, ht, hne⟩
        obtain ⟨t₀, ht₀, hne₀⟩ := hex_not
        have hstep_all : ∀ d : ℕ,
            M.ofPartner (aRot[(t₀ + d) % aRot.length]'(Nat.mod_lt _ (by omega))) ≠
              (T.prefList (aRot[(t₀ + d) % aRot.length]'(Nat.mod_lt _ (by omega)))).head? := by
          intro d
          induction d with
          | zero => simpa [Nat.mod_eq_of_lt ht₀] using hne₀
          | succ d ih =>
            have hs := (hstep_not ((t₀ + d) % aRot.length) (Nat.mod_lt _ (by omega)) ih).2
            have hmod : ((t₀ + d) % aRot.length + 1) % aRot.length =
                (t₀ + (d + 1)) % aRot.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            simpa only [hmod] using hs
        have hnot_all : ∀ t (ht : t < aRot.length),
            M.ofPartner aRot[t] ≠ (T.prefList aRot[t]).head? := by
          intro t ht
          let d := (t + aRot.length - t₀) % aRot.length
          have hmod : (t₀ + d) % aRot.length = t := by
            dsimp only [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : t₀ + (t + aRot.length - t₀) = t + aRot.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          simpa only [hmod] using hstep_all d
        intro u hu v huv
        have hu_T : u < T.numAgents := elimRotation_numAgents T aRot ▸ hu
        have hv_T : v ∈ T.prefList u := hcont u hu_T v huv
        rw [mem_elimRotation_iff hu_T]
        refine ⟨hv_T, fun a ha => ⟨?_, ?_⟩⟩
        · rintro ⟨hu_eq, hpref⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
          obtain ⟨w, hw, hw_ge⟩ := (hstep_not t ht (hnot_all t ht)).1
          rw [← hu_eq, huv] at hw
          have hwv : w = v := Option.some.inj hw.symm
          subst hwv
          rw [hu_eq] at hpref
          rcases hw_ge with rfl | hlt
          · exact hpref.ne rfl
          · exact hpref.asymm hlt
        · rintro ⟨hv_eq, hpref⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
          obtain ⟨w, hw, hw_ge⟩ := (hstep_not t ht (hnot_all t ht)).1
          have hvu := hM.1.symm huv
          rw [← hv_eq, hvu] at hw
          have hwu : w = u := Option.some.inj hw.symm
          subst hwu
          rw [hv_eq] at hpref
          rcases hw_ge with rfl | hlt
          · exact hpref.ne rfl
          · exact hpref.asymm hlt
    have hdisj_of_all_first : ∀ M, I.IsStable M →
        (∀ a ∈ aRot, M.ofPartner a = (T.prefList a).head?) →
        ∀ a ∈ aRot, ∀ a' ∈ aRot, a ≠ (T.prefList a').getD 1 0 := by
      intro M hM hall a ha a' ha' hEq
      obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp ha'
      have hri' := hrot_idx t' ht'
      set b := (T.prefList aRot[t']).getD 1 0
      set aNext' := aRot[(t' + 1) % aRot.length]'(Nat.mod_lt _ (by omega))
      have hMa : M.ofPartner b = (T.prefList b).head? := hEq ▸ hall a ha
      have hMaNext : M.ofPartner aNext' = some b := by
        rw [hall aNext' (List.getElem_mem _), hri'.2.2.2.2.2.2.2.1]
      have hMb : M.ofPartner b = some aNext' := hM.1.symm hMaNext
      rw [hMb] at hMa
      have hpref_ba : T.Prefers b aRot[t'] aNext' := hri'.2.2.2.2.2.2.2.2
      have hlt_ba := hpref_ba.2.2
      rw [(head?_eq_some_idxOf_zero hMa.symm).2] at hlt_ba
      exact absurd hlt_ba (Nat.not_lt_zero _)
    have hnonempty_of_disj :
        (∀ a ∈ aRot, ∀ a' ∈ aRot, a ≠ (T.prefList a').getD 1 0) →
        ∀ x < I.numAgents, T.prefList x ≠ [] → T'.prefList x ≠ [] := by
      intro hdisj x hx_lt hx_ne
      by_cases hx_rot : x ∈ aRot
      · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx_rot
        have hri := hrot_idx t ht
        set a := aRot[t]
        set bNext := (T.prefList a).getD 1 0
        have hb_surv : bNext ∈ T'.prefList a := by
          rw [mem_elimRotation_iff (hst.1.1 ▸ hri.1)]
          refine ⟨hri.2.2.2.2.1, fun a' ha' => ⟨?_, ?_⟩⟩
          · rintro ⟨hEq, _⟩
            exact hdisj a (List.getElem_mem ht) a' ha' hEq
          · rintro ⟨hb_eq, hpref⟩
            obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp ha'
            have htt' := hb_inj t t' ht ht' hb_eq
            subst htt'
            exact hpref.ne rfl
        intro hnil; rw [hnil] at hb_surv; simp at hb_surv
      · set y := (T.prefList x).headD 0
        have hx_head : (T.prefList x).head? = some y := by
          cases hl : T.prefList x with
          | nil => exact absurd hl hx_ne
          | cons a as => simp [y, hl]
        have hy_mem : y ∈ T.prefList x := (head?_eq_some_idxOf_zero hx_head).1
        have hy_last : (T.prefList y).getLast? = some x := hst.2.2 x hx_lt y hx_head
        have hy_surv : y ∈ T'.prefList x := by
          rw [mem_elimRotation_iff (hst.1.1 ▸ hx_lt)]
          refine ⟨hy_mem, fun a' ha' => ⟨?_, ?_⟩⟩
          · rintro ⟨_, hpref⟩
            have hlt := hpref.2.2
            rw [(head?_eq_some_idxOf_zero hx_head).2] at hlt
            exact absurd hlt (Nat.not_lt_zero _)
          · rintro ⟨hy_eq, _⟩
            obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp ha'
            have hri' := hrot_idx t' ht'
            rw [hy_eq, hri'.2.2.2.2.2.2.1] at hy_last
            have hx_eq : aRot[(t' + 1) % aRot.length]'(Nat.mod_lt _ (by omega)) = x :=
              Option.some.inj hy_last
            exact hx_rot (hx_eq ▸ List.getElem_mem _)
        intro hnil; rw [hnil] at hy_surv; simp at hy_surv
    dsimp only
    split_ifs with hany
    · rintro ⟨M, hM, hcont⟩
      rw [List.any_eq_true] at hany
      obtain ⟨x, hx_mem, hx_cond⟩ := hany
      have hx_lt : x < I.numAgents := hst.1.1 ▸ List.mem_range.mp hx_mem
      have hx_ne : T.prefList x ≠ [] := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.isEmpty_iff] at hx_cond
        exact hx_cond.1
      have hx_empty' : T'.prefList x = [] := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.isEmpty_iff] at hx_cond
        exact hx_cond.2
      rcases hall_or_nothing M hM hcont with hall_first | hcont'
      · exact hnonempty_of_disj (hdisj_of_all_first M hM hall_first) x hx_lt hx_ne hx_empty'
      · have hMx := hst.matched_of_nonempty hwf hM hcont hx_lt hx_ne
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hMx
        have hx_T' : x < T'.numAgents := by rw [elimRotation_numAgents, hst.1.1]; exact hx_lt
        have hp' : p ∈ T'.prefList x := hcont' x hx_T' p hp
        rw [hx_empty'] at hp'
        simp at hp'
    · have hne_pres : ∀ x < I.numAgents, T.prefList x ≠ [] → T'.prefList x ≠ [] := by
        intro x hx_lt hx_ne hx_empty
        apply hany
        rw [List.any_eq_true]
        refine ⟨x, List.mem_range.mpr (hst.1.1 ▸ hx_lt), ?_⟩
        dsimp only [T', aRot] at hx_empty
        simp [List.isEmpty_eq_false_iff.mpr hx_ne, List.isEmpty_iff.mpr hx_empty]
      have hblk' : HoldsBlocked I T' := by
        intro a ha b hb hab_I hab_not'
        by_cases hab_T : b ∈ T.prefList a
        · rw [mem_elimRotation_iff (hst.1.1 ▸ ha)] at hab_not'
          have hex : ∃ u ∈ aRot,
              (a = (T.prefList u).getD 1 0 ∧ T.Prefers a u b) ∨
              (b = (T.prefList u).getD 1 0 ∧ T.Prefers b u a) := by
            by_contra hno
            push Not at hno
            exact hab_not'
              ⟨hab_T, fun u hu => ⟨fun h => (hno u hu).1 h.1 h.2, fun h => (hno u hu).2 h.1 h.2⟩⟩
          obtain ⟨u, hu_mem, ⟨ha_eq, hpref⟩ | ⟨hb_eq, hpref⟩⟩ := hex
          · have ha_ne' : T'.prefList a ≠ [] := hne_pres a ha (by
              intro hnil; rw [hnil] at hab_T; simp at hab_T)
            set la := (T'.prefList a).getLastD 0
            have hla_last : (T'.prefList a).getLast? = some la := getLast?_eq_getLastD ha_ne'
            have hla_mem' : la ∈ T'.prefList a := List.mem_of_getLast? hla_last
            have hla_not_lt : ¬ T.Prefers a u la := fun hp => by
              have := (mem_elimRotation_iff (hst.1.1 ▸ ha)).mp hla_mem'
              exact (this.2 u hu_mem).1 ⟨ha_eq, hp⟩
            have hla_mem_T : la ∈ T.prefList a :=
              (elimRotation_sublist (hst.1.1 ▸ ha)).subset hla_mem'
            have hpref_la_b : I.Prefers a la b := by
              by_cases hlau : la = u
              · rw [hlau]; exact ((hst.1.prefers_iff hwf ha).mp hpref).2.2
              · rcases prefers_or_prefers_of_ne hla_mem_T hpref.1 hlau with hl | hr
                · exact ((hst.1.prefers_iff hwf ha).mp (hl.trans hpref)).2.2
                · exact absurd hr hla_not_lt
            exact Or.inl ⟨la, hla_last, hpref_la_b⟩
          · have hb_ne' : T'.prefList b ≠ [] := hne_pres b hb (by
              intro hnil
              have hba_T : a ∈ T.prefList b := (hst.1.2.2 a ha b hb).mp hab_T
              rw [hnil] at hba_T; simp at hba_T)
            set lb := (T'.prefList b).getLastD 0
            have hlb_last : (T'.prefList b).getLast? = some lb := getLast?_eq_getLastD hb_ne'
            have hlb_mem' : lb ∈ T'.prefList b := List.mem_of_getLast? hlb_last
            have hlb_not_lt : ¬ T.Prefers b u lb := fun hp => by
              have := (mem_elimRotation_iff (hst.1.1 ▸ hb)).mp hlb_mem'
              exact (this.2 u hu_mem).1 ⟨hb_eq, hp⟩
            have hlb_mem_T : lb ∈ T.prefList b :=
              (elimRotation_sublist (hst.1.1 ▸ hb)).subset hlb_mem'
            have hpref_lb_a : I.Prefers b lb a := by
              by_cases hlbu : lb = u
              · rw [hlbu]; exact ((hst.1.prefers_iff hwf hb).mp hpref).2.2
              · rcases prefers_or_prefers_of_ne hlb_mem_T hpref.1 hlbu with hl | hr
                · exact ((hst.1.prefers_iff hwf hb).mp (hl.trans hpref)).2.2
                · exact absurd hr hlb_not_lt
            exact Or.inr ⟨lb, hlb_last, hpref_lb_a⟩
        · have hlift : ∀ {u v : ℕ}, u < I.numAgents →
              (∃ lu, (T.prefList u).getLast? = some lu ∧ I.Prefers u lu v) →
              ∃ lu', (T'.prefList u).getLast? = some lu' ∧ I.Prefers u lu' v := by
            intro u v hu ⟨lu, hlu_last, hpref⟩
            have hu_ne : T.prefList u ≠ [] := fun hnil => by
              rw [hnil] at hlu_last; simp at hlu_last
            have hu_ne' := hne_pres u hu hu_ne
            set lu' := (T'.prefList u).getLastD 0
            have hlu'_last : (T'.prefList u).getLast? = some lu' := getLast?_eq_getLastD hu_ne'
            have hlu'_mem : lu' ∈ T.prefList u :=
              (elimRotation_sublist (hst.1.1 ▸ hu)).subset (List.mem_of_getLast? hlu'_last)
            by_cases hEq : lu' = lu
            · exact ⟨lu', hlu'_last, hEq ▸ hpref⟩
            · have hTpref : T.Prefers u lu' lu :=
                ⟨hlu'_mem, List.mem_of_getLast? hlu_last,
                  getLast?_eq_some_idxOf_lt (hTwf.1 u (hst.1.1 ▸ hu)) hlu_last hlu'_mem hEq⟩
              exact ⟨lu', hlu'_last, (((hst.1.prefers_iff hwf hu).mp hTpref).2.2).trans hpref⟩
          rcases hst.2.1 a ha b hb hab_I hab_T with hL | hR
          · exact Or.inl (hlift ha hL)
          · exact Or.inr (hlift hb hR)
      have hfirst_last' : ∀ x < I.numAgents, ∀ y,
          (T'.prefList x).head? = some y → (T'.prefList y).getLast? = some x := by
        intro x hx_lt y hy_head
        have hx_ne : T.prefList x ≠ [] := by
          intro hnil
          have hsub_x := elimRotation_sublist (T := T) (aRot := aRot) (hst.1.1 ▸ hx_lt)
          rw [hnil] at hsub_x
          have hx_nil' := List.sublist_nil.mp hsub_x
          rw [hx_nil'] at hy_head; simp at hy_head
        by_cases hx_rot : x ∈ aRot
        · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx_rot
          have hri := hrot_idx t ht
          set a := aRot[t]
          set bNext := (T.prefList a).getD 1 0
          obtain ⟨tPrev, htPrev, ha_head_prev⟩ := hfirst_eq_b a (List.getElem_mem ht)
          have hriPrev := hrot_idx tPrev htPrev
          set bPrev := (T.prefList aRot[tPrev]).getD 1 0
          have hbPrev_del : bPrev ∉ T'.prefList a := by
            intro hmem
            have := (mem_elimRotation_iff (hst.1.1 ▸ hri.1)).mp hmem
            have ha_eq_next : aRot[(tPrev + 1) % aRot.length]'(Nat.mod_lt _ (by omega)) = a := by
              have hl := hst.2.2 a hri.1 bPrev ha_head_prev
              rw [hriPrev.2.2.2.2.2.2.1] at hl
              exact Option.some.inj hl
            exact (this.2 aRot[tPrev] (List.getElem_mem htPrev)).2
              ⟨rfl, ha_eq_next ▸ hriPrev.2.2.2.2.2.2.2.2⟩
          have hbNext_surv : bNext ∈ T'.prefList a := by
            rw [mem_elimRotation_iff (hst.1.1 ▸ hri.1)]
            refine ⟨hri.2.2.2.2.1, fun a' ha' => ⟨?_, ?_⟩⟩
            · rintro ⟨ha_eq, hpref⟩
              have ha'_idx : (T.prefList a).idxOf a' = 0 := by
                have hbNext_idx : (T.prefList a).idxOf bNext = 1 := by
                  have h1 : bNext = (T.prefList a)[1]'(by omega) :=
                    List.getD_eq_getElem _ _ (by omega)
                  rw [h1, List.Nodup.idxOf_getElem (hTwf.1 a (hst.1.1 ▸ hri.1))]
                have := hpref.2.2
                omega
              have hnil : T'.prefList a = [] := by
                rw [List.eq_nil_iff_forall_not_mem]
                intro z hz
                by_cases hzb : z = bPrev
                · exact hbPrev_del (hzb ▸ hz)
                · have hz_T : z ∈ T.prefList a :=
                    (elimRotation_sublist (hst.1.1 ▸ hri.1)).subset hz
                  have hz_idx_pos := head?_eq_some_idxOf_pos ha_head_prev hz_T hzb
                  have hpa'z : T.Prefers a a' z := ⟨hpref.1, hz_T, by omega⟩
                  exact (((mem_elimRotation_iff (hst.1.1 ▸ hri.1)).mp hz).2 a' ha').1
                    ⟨ha_eq, hpa'z⟩
              exact hne_pres a hri.1 hx_ne hnil
            · rintro ⟨hb_eq, hpref⟩
              obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp ha'
              have htt' := hb_inj t t' ht ht' hb_eq
              subst htt'
              exact hpref.ne rfl
          have hy_eq : y = bNext := by
            have hy_mem' : y ∈ T'.prefList a := (head?_eq_some_idxOf_zero hy_head).1
            have hy_mem_T : y ∈ T.prefList a :=
              (elimRotation_sublist (hst.1.1 ▸ hri.1)).subset hy_mem'
            have hy_ne_bPrev : y ≠ bPrev := fun hEq => hbPrev_del (hEq ▸ hy_mem')
            by_contra hy_ne
            have hT'pref : T'.Prefers a y bNext := by
              refine ⟨hy_mem', hbNext_surv, ?_⟩
              rw [(head?_eq_some_idxOf_zero hy_head).2]
              exact head?_eq_some_idxOf_pos hy_head hbNext_surv (Ne.symm hy_ne)
            have hTpref : T.Prefers a y bNext :=
              ⟨hy_mem_T, hri.2.2.2.2.1,
                idxOf_lt_of_sublist (elimRotation_sublist (hst.1.1 ▸ hri.1))
                  (hTwf.1 a (hst.1.1 ▸ hri.1)) hy_mem' hbNext_surv hT'pref.2.2⟩
            have hbNext_idx : (T.prefList a).idxOf bNext = 1 := by
              have h1 : bNext = (T.prefList a)[1]'(by omega) :=
                List.getD_eq_getElem _ _ (by omega)
              rw [h1, List.Nodup.idxOf_getElem (hTwf.1 a (hst.1.1 ▸ hri.1))]
            have hy_idx0 : (T.prefList a).idxOf y = 0 := by
              have hlt_yb := hTpref.2.2
              omega
            have hpos := head?_eq_some_idxOf_pos ha_head_prev hy_mem_T hy_ne_bPrev
            omega
          subst hy_eq
          have ha_mem_b' : a ∈ T'.prefList bNext :=
            (hsub'.2.2 a hri.1 bNext hri.2.2.1).mp hbNext_surv
          have hb_ne' : T'.prefList bNext ≠ [] := fun hnil => by
            rw [hnil] at ha_mem_b'; simp at ha_mem_b'
          set lb := (T'.prefList bNext).getLastD 0
          have hlb_last : (T'.prefList bNext).getLast? = some lb := getLast?_eq_getLastD hb_ne'
          have hlb_mem' : lb ∈ T'.prefList bNext := List.mem_of_getLast? hlb_last
          have hlb_eq : lb = a := by
            by_contra hne_a
            have hT'pref : T'.Prefers bNext a lb :=
              ⟨ha_mem_b', hlb_mem', getLast?_eq_some_idxOf_lt
                ((hsub'.isWellFormed hwf).1 bNext (hsub'.1 ▸ hri.2.2.1))
                hlb_last ha_mem_b' (Ne.symm hne_a)⟩
            have hTpref : T.Prefers bNext a lb :=
              ⟨hri.2.2.2.2.2.1, (elimRotation_sublist (hst.1.1 ▸ hri.2.2.1)).subset hlb_mem',
                idxOf_lt_of_sublist (elimRotation_sublist (hst.1.1 ▸ hri.2.2.1))
                  (hTwf.1 bNext (hst.1.1 ▸ hri.2.2.1)) ha_mem_b' hlb_mem' hT'pref.2.2⟩
            exact (((mem_elimRotation_iff (hst.1.1 ▸ hri.2.2.1)).mp hlb_mem').2 a
              (List.getElem_mem ht)).1 ⟨rfl, hTpref⟩
          rwa [hlb_eq] at hlb_last
        · set y₀ := (T.prefList x).headD 0
          have hx_head0 : (T.prefList x).head? = some y₀ := by
            cases hl : T.prefList x with
            | nil => exact absurd hl hx_ne
            | cons a as => simp [y₀, hl]
          have hy₀_mem : y₀ ∈ T.prefList x := (head?_eq_some_idxOf_zero hx_head0).1
          have hy₀_lt : y₀ < I.numAgents := hst.1.1 ▸ (hTwf.2.1 x (hst.1.1 ▸ hx_lt) y₀ hy₀_mem).1
          have hy₀_last : (T.prefList y₀).getLast? = some x := hst.2.2 x hx_lt y₀ hx_head0
          have hy₀_surv : y₀ ∈ T'.prefList x := by
            rw [mem_elimRotation_iff (hst.1.1 ▸ hx_lt)]
            refine ⟨hy₀_mem, fun a' ha' => ⟨?_, ?_⟩⟩
            · rintro ⟨_, hpref⟩
              have hlt := hpref.2.2
              rw [(head?_eq_some_idxOf_zero hx_head0).2] at hlt
              exact absurd hlt (Nat.not_lt_zero _)
            · rintro ⟨hy_eq, _⟩
              obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp ha'
              have hri' := hrot_idx t' ht'
              rw [hy_eq, hri'.2.2.2.2.2.2.1] at hy₀_last
              exact hx_rot ((Option.some.inj hy₀_last) ▸ List.getElem_mem _)
          have hy_eq : y = y₀ := by
            cases hl : T.prefList x with
            | nil => exact absurd hl hx_ne
            | cons z zs =>
              have hzy0 : z = y₀ := by rw [hl] at hx_head0; simpa using hx_head0
              subst hzy0
              rw [elimRotation_prefList (hst.1.1 ▸ hx_lt), hl, List.filter_cons]
                at hy_head hy₀_surv
              split_ifs at hy_head hy₀_surv with hcond
              · simpa using hy_head.symm
              · exfalso
                have hmem_zs : y₀ ∈ zs := (List.mem_filter.mp hy₀_surv).1
                have hnodup := hTwf.1 x (hst.1.1 ▸ hx_lt)
                rw [hl, List.nodup_cons] at hnodup
                exact hnodup.1 hmem_zs
          rw [hy_eq]
          have hx_in_y' : x ∈ T'.prefList y₀ := (hsub'.2.2 x hx_lt y₀ hy₀_lt).mp hy₀_surv
          rw [elimRotation_prefList (hst.1.1 ▸ hy₀_lt)] at hx_in_y' ⊢
          exact getLast?_filter_of_mem hy₀_last (List.mem_filter.mp hx_in_y').2
      have htot_lt : totalLen T' < totalLen T := by
        have hk : 2 ≤ aRot.length := hk_ge2
        have ha0_mem : aRot[0]'(by omega) ∈ aRot := List.getElem_mem (by omega)
        have hgood0 := haRot_good _ ha0_mem
        obtain ⟨tPrev, htPrev, ha0_head⟩ := hfirst_eq_b _ ha0_mem
        have hriPrev := hrot_idx tPrev htPrev
        set bPrev := (T.prefList aRot[tPrev]).getD 1 0
        have hbPrev_in : bPrev ∈ T.prefList (aRot[0]'(by omega)) :=
          (head?_eq_some_idxOf_zero ha0_head).1
        have hbPrev_out : bPrev ∉ T'.prefList (aRot[0]'(by omega)) := by
          intro hmem
          have ha_eq : aRot[(tPrev + 1) % aRot.length]'(Nat.mod_lt _ (by omega)) =
              aRot[0]'(by omega) := by
            have hl := hst.2.2 _ hgood0.1 bPrev ha0_head
            rw [hriPrev.2.2.2.2.2.2.1] at hl
            exact Option.some.inj hl
          exact (((mem_elimRotation_iff (hst.1.1 ▸ hgood0.1)).mp hmem).2 aRot[tPrev]
            (List.getElem_mem htPrev)).2 ⟨rfl, ha_eq ▸ hriPrev.2.2.2.2.2.2.2.2⟩
        have hlt_row : (T'.prefList (aRot[0]'(by omega))).length <
            (T.prefList (aRot[0]'(by omega))).length := by
          rw [elimRotation_prefList (hst.1.1 ▸ hgood0.1)]
          rw [List.length_filter_lt_length_iff_exists]
          refine ⟨bPrev, hbPrev_in, ?_⟩
          intro htrue
          apply hbPrev_out
          rw [elimRotation_prefList (hst.1.1 ▸ hgood0.1), List.mem_filter]
          exact ⟨hbPrev_in, htrue⟩
        exact totalLen_lt_of_sublist_of_lt (elimRotation_numAgents T aRot)
          (fun u hu => elimRotation_sublist (elimRotation_numAgents T aRot ▸ hu))
          (by rw [elimRotation_numAgents, hst.1.1]; exact hgood0.1) hlt_row
      have hequiv : (∃ M, I.IsStable M ∧ ContainedIn T M) ↔
          (∃ M, I.IsStable M ∧ ContainedIn T' M) := by
        constructor
        · rintro ⟨M, hM, hcont⟩
          rcases hall_or_nothing M hM hcont with hall_first | hcont'
          · have hdisj := hdisj_of_all_first M hM hall_first
            let flipPartner (u : ℕ) : Option ℕ :=
              match (List.range aRot.length).find? fun t => decide (aRot.getD t 0 = u) with
              | some t => some ((T.prefList (aRot.getD t 0)).getD 1 0)
              | none =>
                match (List.range aRot.length).find? fun t =>
                    decide ((T.prefList (aRot.getD t 0)).getD 1 0 = u) with
                | some t => some (aRot.getD t 0)
                | none => M.ofPartner u
            let M' : SRIMatching := ⟨(List.range I.numAgents).map flipPartner⟩
            have hM'_of : ∀ u < I.numAgents, M'.ofPartner u = flipPartner u := by
              intro u hu
              rw [SRIMatching.ofPartner_mk, List.getD_eq_getElem _ _ (by simp [hu])]
              simp
            have hflip_a : ∀ t (ht : t < aRot.length),
                flipPartner aRot[t] = some ((T.prefList aRot[t]).getD 1 0) := by
              intro t ht
              unfold flipPartner
              have hfind_a : ((List.range aRot.length).find? fun r =>
                  decide (aRot.getD r 0 = aRot[t])).isSome := by
                rw [List.find?_isSome]
                exact ⟨t, List.mem_range.mpr ht, by rw [List.getD_eq_getElem _ _ ht]; simp⟩
              obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hfind_a
              have hr_lt : r < aRot.length := List.mem_range.mp (List.mem_of_find?_eq_some hr)
              have hr_eq : aRot[r] = aRot[t] := by
                have := List.find?_some hr
                rw [List.getD_eq_getElem _ _ hr_lt] at this
                simpa using this
              have hrt : r = t := (List.Nodup.getElem_inj_iff haRot_nodup).mp hr_eq
              subst hrt
              rw [hr]
              dsimp only
              rw [List.getD_eq_getElem _ _ hr_lt]
            have hflip_b : ∀ t (ht : t < aRot.length),
                flipPartner ((T.prefList aRot[t]).getD 1 0) = some aRot[t] := by
              intro t ht
              unfold flipPartner
              have hnone_a : ((List.range aRot.length).find? fun r =>
                  decide (aRot.getD r 0 = (T.prefList aRot[t]).getD 1 0)) = none := by
                rw [List.find?_eq_none]
                intro r hr
                have hr_lt : r < aRot.length := List.mem_range.mp hr
                rw [List.getD_eq_getElem _ _ hr_lt]
                have hne := hdisj aRot[r] (List.getElem_mem hr_lt) aRot[t] (List.getElem_mem ht)
                rw [decide_eq_false hne]
                simp
              rw [hnone_a]
              have hfind_b : ((List.range aRot.length).find? fun r =>
                  decide ((T.prefList (aRot.getD r 0)).getD 1 0 =
                    (T.prefList aRot[t]).getD 1 0)).isSome := by
                rw [List.find?_isSome]
                exact ⟨t, List.mem_range.mpr ht, by rw [List.getD_eq_getElem _ _ ht]; simp⟩
              obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hfind_b
              have hr_lt : r < aRot.length := List.mem_range.mp (List.mem_of_find?_eq_some hr)
              have hr_eq : (T.prefList aRot[r]).getD 1 0 = (T.prefList aRot[t]).getD 1 0 := by
                have := List.find?_some hr
                rw [List.getD_eq_getElem _ _ hr_lt] at this
                simpa using this
              have hrt : r = t := hb_inj r t hr_lt ht hr_eq
              subst hrt
              rw [hr]
              dsimp only
              rw [List.getD_eq_getElem _ _ hr_lt]
            have hflip_other : ∀ u, (∀ t (ht : t < aRot.length), aRot[t] ≠ u) →
                (∀ t (ht : t < aRot.length), (T.prefList aRot[t]).getD 1 0 ≠ u) →
                flipPartner u = M.ofPartner u := by
              intro u hna hnb
              unfold flipPartner
              have h1 : ((List.range aRot.length).find? fun r =>
                  decide (aRot.getD r 0 = u)) = none := by
                rw [List.find?_eq_none]
                intro r hr
                have hr_lt : r < aRot.length := List.mem_range.mp hr
                rw [List.getD_eq_getElem _ _ hr_lt, decide_eq_false (hna r hr_lt)]
                simp
              have h2 : ((List.range aRot.length).find? fun r =>
                  decide ((T.prefList (aRot.getD r 0)).getD 1 0 = u)) = none := by
                rw [List.find?_eq_none]
                intro r hr
                have hr_lt : r < aRot.length := List.mem_range.mp hr
                rw [List.getD_eq_getElem _ _ hr_lt, decide_eq_false (hnb r hr_lt)]
                simp
              rw [h1, h2]
            have hM'_match : I.IsMatching M' := by
              refine ⟨by simp [M', numAgents], fun u hu v huv => ?_⟩
              rw [hM'_of u hu] at huv
              by_cases hua : ∃ t, ∃ (ht : t < aRot.length), aRot[t] = u
              · obtain ⟨t, ht, rfl⟩ := hua
                rw [hflip_a t ht] at huv
                have hv_eq : v = (T.prefList aRot[t]).getD 1 0 := (Option.some.inj huv).symm
                subst hv_eq
                have hri := hrot_idx t ht
                have hacc : I.Acceptable aRot[t] ((T.prefList aRot[t]).getD 1 0) :=
                  (hwf.acceptable_iff hri.1).mpr ((hst.1.2.1 _ hri.1).subset hri.2.2.2.2.1)
                refine ⟨hwf.ne_of_acceptable hacc, hacc, ?_⟩
                rw [hM'_of _ hri.2.2.1, hflip_b t ht]
              · by_cases hub : ∃ t, ∃ (ht : t < aRot.length), (T.prefList aRot[t]).getD 1 0 = u
                · obtain ⟨t, ht, rfl⟩ := hub
                  rw [hflip_b t ht] at huv
                  have hv_eq : v = aRot[t] := (Option.some.inj huv).symm
                  subst hv_eq
                  have hri := hrot_idx t ht
                  have hacc : I.Acceptable ((T.prefList aRot[t]).getD 1 0) aRot[t] :=
                    ((hwf.acceptable_iff hri.1).mpr
                      ((hst.1.2.1 _ hri.1).subset hri.2.2.2.2.1)).symm
                  refine ⟨hwf.ne_of_acceptable hacc, hacc, ?_⟩
                  rw [hM'_of _ hri.1, hflip_a t ht]
                · push Not at hua hub
                  rw [hflip_other u hua hub] at huv
                  have hv_lt := hM.1.partner_lt huv
                  have hva : ∀ t (ht : t < aRot.length), aRot[t] ≠ v := by
                    intro t ht hEq
                    subst hEq
                    obtain ⟨tP, htP, hhead_t⟩ := hfirst_eq_b aRot[t] (List.getElem_mem ht)
                    have hMt := hall_first aRot[t] (List.getElem_mem ht)
                    rw [hhead_t] at hMt
                    have hsym := hM.1.symm huv
                    rw [hMt] at hsym
                    exact hub tP htP (Option.some.inj hsym)
                  have hvb : ∀ t (ht : t < aRot.length), (T.prefList aRot[t]).getD 1 0 ≠ v := by
                    intro t ht hEq
                    subst hEq
                    have hri := hrot_idx t ht
                    have hMaNext := hall_first _
                      (List.getElem_mem (Nat.mod_lt (t + 1) (by omega)))
                    rw [hri.2.2.2.2.2.2.2.1] at hMaNext
                    have hsym := hM.1.symm hMaNext
                    have hsym' := hM.1.symm huv
                    rw [hsym] at hsym'
                    exact hua ((t + 1) % aRot.length) (Nat.mod_lt _ (by omega))
                      (Option.some.inj hsym')
                  refine ⟨hM.1.ne_partner huv, hM.1.acceptable huv, ?_⟩
                  rw [hM'_of v hv_lt, hflip_other v hva hvb]
                  exact hM.1.symm huv
            have hM'_cont : ContainedIn T' M' := by
              intro u hu v huv
              have hu_I : u < I.numAgents := hsub'.1 ▸ hu
              rw [hM'_of u hu_I] at huv
              by_cases hua : ∃ t, ∃ (ht : t < aRot.length), aRot[t] = u
              · obtain ⟨t, ht, rfl⟩ := hua
                rw [hflip_a t ht] at huv
                have hv_eq : v = (T.prefList aRot[t]).getD 1 0 := (Option.some.inj huv).symm
                subst hv_eq
                have hri := hrot_idx t ht
                rw [mem_elimRotation_iff (hst.1.1 ▸ hri.1)]
                refine ⟨hri.2.2.2.2.1, fun a' ha' => ⟨?_, ?_⟩⟩
                · rintro ⟨hEq, _⟩
                  exact hdisj aRot[t] (List.getElem_mem ht) a' ha' hEq
                · rintro ⟨hEq, hpref⟩
                  obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp ha'
                  have htt' := hb_inj t t' ht ht' hEq
                  subst htt'
                  exact hpref.ne rfl
              · by_cases hub : ∃ t, ∃ (ht : t < aRot.length), (T.prefList aRot[t]).getD 1 0 = u
                · obtain ⟨t, ht, rfl⟩ := hub
                  rw [hflip_b t ht] at huv
                  have hv_eq : v = aRot[t] := (Option.some.inj huv).symm
                  subst hv_eq
                  have hri := hrot_idx t ht
                  rw [mem_elimRotation_iff (hst.1.1 ▸ hri.2.2.1)]
                  refine ⟨hri.2.2.2.2.2.1, fun a' ha' => ⟨?_, ?_⟩⟩
                  · rintro ⟨hEq, hpref⟩
                    obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp ha'
                    have htt' := hb_inj t t' ht ht' hEq
                    subst htt'
                    exact hpref.ne rfl
                  · rintro ⟨hEq, _⟩
                    exact hdisj aRot[t] (List.getElem_mem ht) a' ha' hEq
                · push Not at hua hub
                  rw [hflip_other u hua hub] at huv
                  have hv_T : v ∈ T.prefList u := hcont u (hst.1.1 ▸ hu_I) v huv
                  rw [mem_elimRotation_iff (hst.1.1 ▸ hu_I)]
                  refine ⟨hv_T, fun a' ha' => ⟨?_, ?_⟩⟩
                  · rintro ⟨hEq, _⟩
                    obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp ha'
                    exact hub t' ht' hEq.symm
                  · rintro ⟨hEq, _⟩
                    obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp ha'
                    have hri' := hrot_idx t' ht'
                    have hMaNext := hall_first _
                      (List.getElem_mem (Nat.mod_lt (t' + 1) (by omega)))
                    rw [hri'.2.2.2.2.2.2.2.1] at hMaNext
                    have hMb := hM.1.symm hMaNext
                    have hvu := hM.1.symm huv
                    rw [hEq, hMb] at hvu
                    exact hua ((t' + 1) % aRot.length) (Nat.mod_lt _ (by omega))
                      (Option.some.inj hvu)
            have hM'_stab : I.IsStable M' := by
              refine ⟨hM'_match, fun u hu v hv hbp => ?_⟩
              by_cases huv_T : v ∈ T.prefList u
              · have hhappy : ∀ w (hw : w < I.numAgents),
                    (∀ t (ht : t < aRot.length), aRot[t] ≠ w) →
                    ∀ z ∈ T.prefList w, I.PrefersOpt w z (M'.ofPartner w) →
                      I.PrefersOpt w z (M.ofPartner w) := by
                  intro w hw hna z hz_T hpo'
                  rw [hM'_of w hw] at hpo'
                  by_cases hwb : ∃ t, ∃ (ht : t < aRot.length), (T.prefList aRot[t]).getD 1 0 = w
                  · obtain ⟨t, ht, rfl⟩ := hwb
                    rw [hflip_b t ht] at hpo'
                    have hri := hrot_idx t ht
                    have hMaNext := hall_first _
                      (List.getElem_mem (Nat.mod_lt (t + 1) (by omega)))
                    rw [hri.2.2.2.2.2.2.2.1] at hMaNext
                    have hMw := hM.1.symm hMaNext
                    rw [hMw]
                    exact ⟨hpo'.1, hpo'.2.trans ((hst.1.prefers_iff hwf hri.2.2.1).mp
                      hri.2.2.2.2.2.2.2.2).2.2⟩
                  · push Not at hwb
                    rwa [hflip_other w hna hwb] at hpo'
                have ha_only : ∀ t (ht : t < aRot.length), ∀ z ∈ T.prefList aRot[t],
                    I.PrefersOpt aRot[t] z (M'.ofPartner aRot[t]) →
                    ¬ I.PrefersOpt z aRot[t] (M'.ofPartner z) := by
                  intro t ht z hz_T hpo' hpoz'
                  have hri := hrot_idx t ht
                  rw [hM'_of _ hri.1, hflip_a t ht] at hpo'
                  have hTpref : T.Prefers aRot[t] z ((T.prefList aRot[t]).getD 1 0) :=
                    (hst.1.prefers_iff hwf hri.1).mpr ⟨hz_T, hri.2.2.2.2.1, hpo'.2⟩
                  have hb1_idx :
                      (T.prefList aRot[t]).idxOf ((T.prefList aRot[t]).getD 1 0) = 1 := by
                    have h1 :
                        (T.prefList aRot[t]).getD 1 0 = (T.prefList aRot[t])[1]'(by omega) :=
                      List.getD_eq_getElem _ _ (by omega)
                    rw [h1, List.Nodup.idxOf_getElem (hTwf.1 _ (hst.1.1 ▸ hri.1))]
                  have hz_idx0 : (T.prefList aRot[t]).idxOf z = 0 := by
                    have := hTpref.2.2; omega
                  obtain ⟨tP, htP, ha_headP⟩ := hfirst_eq_b aRot[t] (List.getElem_mem ht)
                  have hriP := hrot_idx tP htP
                  have hz_eq : z = (T.prefList aRot[tP]).getD 1 0 :=
                    eq_of_idxOf_eq hz_T (head?_eq_some_idxOf_zero ha_headP).1
                      (hz_idx0.trans (head?_eq_some_idxOf_zero ha_headP).2.symm)
                  subst hz_eq
                  rw [hM'_of _ hriP.2.2.1, hflip_b tP htP] at hpoz'
                  have ha_eq_next :
                      aRot[(tP + 1) % aRot.length]'(Nat.mod_lt _ (by omega)) = aRot[t] := by
                    have hl := hst.2.2 _ hri.1 _ ha_headP
                    rw [hriP.2.2.2.2.2.2.1] at hl
                    exact Option.some.inj hl
                  have hpref_za : I.Prefers ((T.prefList aRot[tP]).getD 1 0) aRot[tP] aRot[t] :=
                    ((hst.1.prefers_iff hwf hriP.2.2.1).mp
                      (ha_eq_next ▸ hriP.2.2.2.2.2.2.2.2)).2.2
                  exact hpref_za.asymm hpoz'.2
                by_cases hua : ∃ t, ∃ (ht : t < aRot.length), aRot[t] = u
                · obtain ⟨t, ht, rfl⟩ := hua
                  exact ha_only t ht v huv_T hbp.2.2.1 hbp.2.2.2
                · by_cases hva : ∃ t, ∃ (ht : t < aRot.length), aRot[t] = v
                  · obtain ⟨t, ht, rfl⟩ := hva
                    exact ha_only t ht u ((hst.1.2.2 u hu _ hv).mp huv_T) hbp.2.2.2 hbp.2.2.1
                  · push Not at hua hva
                    exact hM.not_blockingPair ⟨hbp.1, hbp.2.1,
                      hhappy u hu hua v huv_T hbp.2.2.1,
                      hhappy v hv hva u ((hst.1.2.2 u hu v hv).mp huv_T) hbp.2.2.2⟩
              · have hno_blk : ∀ {w z : ℕ}, w < I.numAgents →
                    (∃ lw, (T.prefList w).getLast? = some lw ∧ I.Prefers w lw z) →
                    ¬ I.PrefersOpt w z (M'.ofPartner w) := by
                  intro w z hw ⟨lw, hlw_last, hpref⟩ hpo'
                  have hw_ne : T.prefList w ≠ [] := fun hnil => by
                    rw [hnil] at hlw_last; simp at hlw_last
                  have hMw' : (M'.ofPartner w).isSome := by
                    by_cases hwa : ∃ t, ∃ (ht : t < aRot.length), aRot[t] = w
                    · obtain ⟨t, ht, rfl⟩ := hwa
                      rw [hM'_of _ hw, hflip_a t ht]; simp
                    · by_cases hwb : ∃ t, ∃ (ht : t < aRot.length),
                          (T.prefList aRot[t]).getD 1 0 = w
                      · obtain ⟨t, ht, rfl⟩ := hwb
                        rw [hM'_of _ hw, hflip_b t ht]; simp
                      · push Not at hwa hwb
                        rw [hM'_of _ hw, hflip_other w hwa hwb]
                        exact hst.matched_of_nonempty hwf hM hcont hw hw_ne
                  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hMw'
                  have hp_T : p ∈ T.prefList w :=
                    (elimRotation_sublist (hst.1.1 ▸ hw)).subset
                      (hM'_cont w (hsub'.1.symm ▸ hw) p hp)
                  rw [hp] at hpo'
                  by_cases hplw : p = lw
                  · subst hplw; exact hpref.asymm hpo'.2
                  · have hTpref : T.Prefers w p lw :=
                      ⟨hp_T, List.mem_of_getLast? hlw_last,
                        getLast?_eq_some_idxOf_lt (hTwf.1 w (hst.1.1 ▸ hw)) hlw_last hp_T hplw⟩
                    have hIpref := ((hst.1.prefers_iff hwf hw).mp hTpref).2.2
                    exact (hIpref.trans hpref).asymm hpo'.2
                rcases hst.2.1 u hu v hv hbp.2.1.mem_left huv_T with hL | hR
                · exact hno_blk hu hL hbp.2.2.1
                · exact hno_blk hv hR hbp.2.2.2
            exact ⟨M', hM'_stab, hM'_cont⟩
          · exact ⟨M, hM, hcont'⟩
        · rintro ⟨M, hM, hcont'⟩
          exact ⟨M, hM, fun a ha b hab =>
            (elimRotation_sublist ha).subset (hcont' a (elimRotation_numAgents T aRot ▸ ha) b hab)⟩
      exact ⟨⟨hsub', hblk', hfirst_last'⟩, hequiv, Or.inl htot_lt⟩

/-- **Soundness of Irving's algorithm**: whenever `I` is well-formed and `irving I = some M`,
`M` is a stable matching of `I`. -/
theorem irving_sound {I : SRIInstance} {M : SRIMatching}
    (hwf : I.IsWellFormed) (h : irving I = some M) : I.IsStable M := by
  unfold irving at h
  rw [(isWellFormedBool_eq_true_iff I).mpr hwf] at h
  simp only [↓reduceIte] at h
  obtain ⟨hst1, _⟩ := irvingPhase1_spec hwf
  have hiter : ∀ t : ℕ,
      match phase2Step^[t] (some (irvingPhase1 I)) with
      | none => True
      | some T =>
        IsStableTable I T ∧
        (totalLen T + t ≤ totalLen (irvingPhase1 I) ∨
          ∀ i < I.numAgents, (T.prefList i).length ≤ 1) := by
    intro t
    induction t with
    | zero => exact ⟨hst1, Or.inl (by simp)⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      cases hprev : phase2Step^[t] (some (irvingPhase1 I)) with
      | none => simp [phase2Step]
      | some T =>
        rw [hprev] at ih
        obtain ⟨hstT, hdec⟩ := ih
        have hstep := phase2Step_spec hwf hstT
        cases hnext : phase2Step (some T) with
        | none => trivial
        | some T' =>
          rw [hnext] at hstep
          obtain ⟨hst', _, hlt_or⟩ := hstep
          refine ⟨hst', ?_⟩
          have hfix_of : (∀ i < I.numAgents, (T.prefList i).length ≤ 1) →
              phase2Step (some T) = some T := by
            intro hle_t
            have hnone : (List.range T.numAgents).find?
                (fun i => decide (2 ≤ (T.prefList i).length)) = none := by
              rw [List.find?_eq_none]
              intro i hi
              have := hle_t i (hstT.1.1 ▸ List.mem_range.mp hi)
              simp; omega
            simp [phase2Step, hnone]
          rcases hlt_or with hlt | hle1
          · rcases hdec with hle | hle1'
            · exact Or.inl (by omega)
            · rw [hfix_of hle1'] at hnext
              have hEq := Option.some.inj hnext
              subst hEq
              exact Or.inr hle1'
          · rw [hfix_of hle1] at hnext
            have hEq := Option.some.inj hnext
            subst hEq
            exact Or.inr hle1
  have hfinal := hiter ((irvingPhase1 I).numAgents * (irvingPhase1 I).numAgents)
  unfold irvingPhase2 at h
  cases hres : phase2Step^[(irvingPhase1 I).numAgents * (irvingPhase1 I).numAgents]
      (some (irvingPhase1 I)) with
  | none => rw [hres] at h; cases h
  | some T =>
    rw [hres] at h hfinal
    have hM_eq : M = ⟨T.prefs.map List.head?⟩ := (Option.some.inj h).symm
    subst hM_eq
    obtain ⟨hstT, hdec⟩ := hfinal
    have hle1 : ∀ i < I.numAgents, (T.prefList i).length ≤ 1 := by
      rcases hdec with hle | h1
      · have hsq : totalLen (irvingPhase1 I) ≤
            (irvingPhase1 I).numAgents * (irvingPhase1 I).numAgents :=
          totalLen_le_sq (hst1.1.isWellFormed hwf)
        have hzero : totalLen T = 0 := by omega
        intro i hi
        have := length_prefList_le_totalLen (hstT.1.1.symm ▸ hi)
        omega
      · exact h1
    exact hstT.matching_of_length_le_one hwf hle1

/-- **Completeness of Irving's algorithm**: whenever `I` is well-formed and admits a stable
matching, `irving I` returns `some M` with `I.IsStable M`. -/
theorem irving_complete {I : SRIInstance} (hwf : I.IsWellFormed)
    (hadm : I.AdmitsStableMatching) :
    ∃ M, irving I = some M ∧ I.IsStable M := by
  obtain ⟨hst1, hcont1⟩ := irvingPhase1_spec hwf
  obtain ⟨M₀, hM₀⟩ := hadm
  have hex1 : ∃ M, I.IsStable M ∧ ContainedIn (irvingPhase1 I) M :=
    ⟨M₀, hM₀, hcont1 M₀ hM₀⟩
  have hiter : ∀ t : ℕ,
      ∃ T, phase2Step^[t] (some (irvingPhase1 I)) = some T ∧
        IsStableTable I T ∧ (∃ M, I.IsStable M ∧ ContainedIn T M) := by
    intro t
    induction t with
    | zero => exact ⟨irvingPhase1 I, rfl, hst1, hex1⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨T, hT, hstT, hexT⟩ := ih
      rw [hT]
      have hstep := phase2Step_spec hwf hstT
      cases hnext : phase2Step (some T) with
      | none => rw [hnext] at hstep; exact absurd hexT hstep
      | some T' =>
        rw [hnext] at hstep
        exact ⟨T', rfl, hstep.1, hstep.2.1.mp hexT⟩
  obtain ⟨T, hT, _, _⟩ := hiter ((irvingPhase1 I).numAgents * (irvingPhase1 I).numAgents)
  have hirv : irving I = some ⟨T.prefs.map List.head?⟩ := by
    unfold irving irvingPhase2
    rw [(isWellFormedBool_eq_true_iff I).mpr hwf]
    simp [hT]
  exact ⟨⟨T.prefs.map List.head?⟩, hirv, irving_sound hwf hirv⟩

/-- Decision characterization of Irving's algorithm for well-formed SRI instances. -/
theorem irving_isSome_iff {I : SRIInstance} (hwf : I.IsWellFormed) :
    (irving I).isSome ↔ I.AdmitsStableMatching := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp h
    exact ⟨M, irving_sound hwf hM⟩
  · intro hadm
    obtain ⟨M, hM, _⟩ := irving_complete hwf hadm
    simp [hM]

end Papers.arxiv_2110_02555
