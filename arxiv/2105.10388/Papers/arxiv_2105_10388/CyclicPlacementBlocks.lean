module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.CyclicPlacement

/-!
# Block Decomposition and V-Shaped Gap Words for Placement Fibers

Block-decomposition lemmas and V-shaped gap-word splitting characterizations for cyclic factor
placements under standard Lean axioms (re-exporting `CyclicPlacement`):

- Canonical linear-word comparison `Papers.arxiv_2105_10388.mk_eq_mk_iff_of_last_eq`,
  `Papers.arxiv_2105_10388.CyclicPlacement.toCyclicPerm_eq_iff_fullWord_eq`, and
  `Papers.arxiv_2105_10388.CyclicPlacement.filter_mem_insert_fullWord`.
- Unique block recovery across pinnacle separators (`Papers.arxiv_2105_10388.flatMap_blocks_inj`,
  `Papers.arxiv_2105_10388.exists_blocks_of_filter_eq`).
- Two-way V-shaped splitting of duplicate-free peak-free gap words
  (`Papers.arxiv_2105_10388.vShape_split_characterization`).

## Main declarations

- `Papers.arxiv_2105_10388.mk_eq_mk_iff_of_last_eq`,
  `Papers.arxiv_2105_10388.CyclicPlacement.toCyclicPerm_eq_iff_fullWord_eq`,
  `Papers.arxiv_2105_10388.CyclicPlacement.filter_mem_insert_fullWord`.
- `Papers.arxiv_2105_10388.flatMap_blocks_inj`,
  `Papers.arxiv_2105_10388.exists_blocks_of_filter_eq`,
  `Papers.arxiv_2105_10388.vShape_split_characterization`.

## Source correspondence

`main.tex` (``):
- `` and `` (Section 4, lines 1255–1260): block decomposition and
  V-shaped gap-word splitting (`vShape_split_characterization`) underlying the `2 ^ (|S| + 1)`
  placement fiber count.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

section PlacementBlocks

/-- Two permutations of `Fin (m + 1)` that both fix `Fin.last m` represent the same cyclic
permutation if and only if they are equal. -/
theorem mk_eq_mk_iff_of_last_eq {m : ℕ} {ω₁ ω₂ : Equiv.Perm (Fin (m + 1))}
    (h₁ : ω₁ (Fin.last m) = Fin.last m) (h₂ : ω₂ (Fin.last m) = Fin.last m) :
    CyclicPerm.mk ω₁ = CyclicPerm.mk ω₂ ↔ ω₁ = ω₂ := by
  refine ⟨fun h ↦ ?_, congrArg CyclicPerm.mk⟩
  obtain ⟨k, hk⟩ := CyclicPerm.mk_eq_mk_iff.mp h
  have hlast := hk (Fin.last m)
  rw [h₂] at hlast
  have hidx := congrArg Fin.val (ω₁.injective (hlast.symm.trans h₁.symm))
  simp only [Fin.val_last] at hidx
  have hk0 : k % (m + 1) = 0 := by
    have hlt1 : k % (m + 1) < m + 1 := Nat.mod_lt k (Nat.succ_pos m)
    have hmod : (m + k % (m + 1)) % (m + 1) = m := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self m)] at hidx; exact hidx
    by_contra hne
    have hge : m + 1 ≤ m + k % (m + 1) := by omega
    have hsub : m + k % (m + 1) - (m + 1) < m + 1 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at hmod
    omega
  ext i; rw [hk i]; congr 1; ext; simp [Nat.add_mod, hk0, Nat.mod_eq_of_lt i.isLt]

/-- When `S ⊆ Finset.Icc 1 n`, a placement `P : CyclicPlacement S n` induces
`c : CyclicPerm (n + 1)` if and only if `P.fullWord` equals the 1-based canonical linear word of `c`
ending at `n + 1`. -/
theorem CyclicPlacement.toCyclicPerm_eq_iff_fullWord_eq {S : Finset ℕ} {n : ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (P : CyclicPlacement S n) (c : CyclicPerm (n + 1)) :
    P.toCyclicPerm = c ↔
      P.fullWord =
        (extendPermLast (CyclicPerm.equivPermInit n c)).toWord.map (fun u ↦ u.val + 1) := by
  set ω := extendPermLast (CyclicPerm.equivPermInit n c)
  have hc : c = CyclicPerm.mk ω := ((CyclicPerm.equivPermInit n).symm_apply_apply c).symm
  rw [P.toCyclicPerm_of_subset hS, hc,
    mk_eq_mk_iff_of_last_eq (P.toExtPerm_last hS) (extendPermLast_last _)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine List.ext_getElem (by simp [P.length_fullWord hS]) fun i hi _ ↦ ?_
    rw [P.length_fullWord hS] at hi
    rw [List.getElem_map, Equiv.Perm.getElem_toWord, ← P.val_toExtPerm_add_one hS ⟨i, hi⟩, h]
  · ext i
    have h1 := P.val_toExtPerm_add_one hS i
    have hget : ((ω.toWord.map (fun u ↦ u.val + 1))[i.val]?) = some ((ω i).val + 1) := by
      rw [List.getElem?_eq_getElem (by simp [i.isLt])]; simp
    rw [← h, List.getElem?_eq_getElem (i.isLt.trans_eq (P.length_fullWord hS).symm),
      Option.some.injEq] at hget
    change (P.toExtPerm hS i).val = (ω i).val
    omega

private lemma append_pin_inj {S' : Finset ℕ} {p : ℕ} (hp : p ∈ S') :
    ∀ {l₁ r₁ l₂ r₂ : List ℕ},
      (∀ x ∈ l₁, x ∉ S') → (∀ x ∈ l₂, x ∉ S') →
      l₁ ++ p :: r₁ = l₂ ++ p :: r₂ → l₁ = l₂ ∧ r₁ = r₂
  | [], _, [], _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _, b :: _, _, _, h₂, h =>
    absurd ((List.cons.inj h).1 ▸ hp) (h₂ b (List.mem_cons_self ..))
  | a :: _, _, [], _, h₁, _, h =>
    absurd ((List.cons.inj h).1.symm ▸ hp) (h₁ a (List.mem_cons_self ..))
  | a :: l₁, r₁, b :: l₂, r₂, h₁, h₂, h => by
    obtain ⟨rfl, htl⟩ := List.cons.inj h
    obtain ⟨hl, hr⟩ := append_pin_inj hp (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ h₂ x (List.mem_cons_of_mem _ hx)) htl
    exact ⟨congrArg (a :: ·) hl, hr⟩

/-- Uniqueness of non-pinnacle gap blocks separated by pinnacle entries `p a ∈ S'`. -/
theorem flatMap_blocks_inj {S' : Finset ℕ} :
    ∀ {m : ℕ} {p : Fin m → ℕ} {u₁ u₂ : Fin m → List ℕ},
      (∀ a, p a ∈ S') →
      (∀ a, ∀ x ∈ u₁ a, x ∉ S') → (∀ a, ∀ x ∈ u₂ a, x ∉ S') →
      (List.finRange m).flatMap (fun a ↦ u₁ a ++ [p a]) =
        (List.finRange m).flatMap (fun a ↦ u₂ a ++ [p a]) →
      u₁ = u₂
  | 0, _, _, _, _, _, _, _ => funext fun a ↦ Fin.elim0 a
  | m + 1, p, u₁, u₂, hp, h₁, h₂, h => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_cons, List.flatMap_map,
      List.flatMap_map, List.append_assoc, List.append_assoc] at h
    obtain ⟨hu0, hrest⟩ := append_pin_inj (hp 0) (h₁ 0) (h₂ 0) h
    have htail := flatMap_blocks_inj (fun j ↦ hp j.succ) (fun j ↦ h₁ j.succ)
      (fun j ↦ h₂ j.succ) hrest
    exact funext (Fin.cases hu0 (fun j ↦ congrFun htail j))

/-- Every word `W` whose `S'`-filtered subword is `(List.finRange (m + 1)).map p` and whose final
entry is `p (Fin.last m)` decomposes into `S'`-free blocks `u a` followed by `[p a]`. -/
theorem exists_blocks_of_filter_eq {S' : Finset ℕ} :
    ∀ (m : ℕ) (W : List ℕ) (p : Fin (m + 1) → ℕ),
      W.filter (· ∈ S') = (List.finRange (m + 1)).map p →
      (∃ init, W = init ++ [p (Fin.last m)]) →
      ∃ u : Fin (m + 1) → List ℕ,
        (∀ a, ∀ x ∈ u a, x ∉ S') ∧
        W = (List.finRange (m + 1)).flatMap (fun a ↦ u a ++ [p a])
  | 0, W, p, hflt, ⟨init, hW⟩ => by
    have hfr : List.finRange 1 = [0] := rfl
    rw [hfr, List.map_singleton] at hflt
    obtain ⟨_, _, _, _, hp0, _⟩ := List.filter_eq_cons_iff.mp hflt
    have hp0' : decide (p 0 ∈ S') = true := hp0
    have hlast_eq : p (Fin.last 0) = p 0 := rfl
    rw [hW, hlast_eq, List.filter_append] at hflt
    have hsing : [p 0].filter (fun x ↦ decide (x ∈ S')) = [p 0] := by simp [hp0']
    rw [hsing] at hflt
    have hnil : init.filter (fun x ↦ decide (x ∈ S')) = [] := by
      have h := congrArg List.dropLast hflt; simpa using h
    refine ⟨fun _ ↦ init, fun _ x hx ↦ ?_, ?_⟩
    · have := List.filter_eq_nil_iff.mp hnil x hx; simpa using this
    · rw [hfr, List.flatMap_singleton]; exact hW
  | m + 1, W, p, hflt, ⟨init, hW⟩ => by
    rw [List.finRange_succ, List.map_cons, List.map_map] at hflt
    obtain ⟨l₁, l₂, rfl, hl₁, _, hl₂⟩ := List.filter_eq_cons_iff.mp hflt
    have hl₂_ne : l₂ ≠ [] := fun hnil ↦ by simp [hnil, List.finRange_succ] at hl₂
    have hl₂_last : ∃ init₂, l₂ = init₂ ++ [p (Fin.last (m + 1))] := by
      refine ⟨l₂.dropLast, ?_⟩
      have hg := congrArg (fun l : List ℕ ↦ l.getLast?) hW
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast?_eq_some_getLast (by simp)] at hg
      have hlast_eq := Option.some.inj hg
      rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons hl₂_ne,
        List.getLast_append_singleton] at hlast_eq
      have hdl := List.dropLast_append_getLast hl₂_ne
      rw [hlast_eq] at hdl
      exact hdl.symm
    obtain ⟨u', hu'_not, hu'_eq⟩ := exists_blocks_of_filter_eq m l₂ (p ∘ Fin.succ) hl₂ hl₂_last
    refine ⟨Fin.cases l₁ u', fun a ↦ Fin.cases (fun x hx ↦ by simpa using hl₁ x hx) hu'_not a, ?_⟩
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    simp [hu'_eq]

/-- Filtering `P.fullWord` to `insert (n + 1) S` extracts the pinnacle boundaries in the order of
`P.extOrder`. -/
theorem CyclicPlacement.filter_mem_insert_fullWord {S : Finset ℕ} {n : ℕ}
    (P : CyclicPlacement S n) :
    P.fullWord.filter (· ∈ insert (n + 1) S) =
      (List.finRange (S.card + 1)).map (fun a ↦ pinnacleBoundary S n ((P.extOrder a).val + 1)) := by
  rw [CyclicPlacement.fullWord_def]
  induction (List.finRange (S.card + 1)) with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.filter_append, List.filter_append, ih, List.map_cons]
    have hgap : (P.gapWord (cyclicPrev a)).filter (fun x ↦ decide (x ∈ insert (n + 1) S)) = [] :=
      List.filter_eq_nil_iff.mpr fun v hv ↦ by
        simpa using P.notMem_insert_of_mem_gapWord (cyclicPrev a) hv
    have hpin : decide (pinnacleBoundary S n ((P.extOrder a).val + 1) ∈ insert (n + 1) S) =
        true := decide_eq_true (pinnacleBoundary_mem_insert _)
    have hsing : [pinnacleBoundary S n ((P.extOrder a).val + 1)].filter
        (fun x ↦ decide (x ∈ insert (n + 1) S)) =
        [pinnacleBoundary S n ((P.extOrder a).val + 1)] := by
      have hp := @List.filter_cons_of_pos ℕ (fun x ↦ decide (x ∈ insert (n + 1) S))
        (pinnacleBoundary S n ((P.extOrder a).val + 1)) [] hpin
      simpa using hp
    rw [hgap, List.nil_append, hsing, List.singleton_append]

/-- Every nonempty duplicate-free word `w` bounded by `w.head < L` and `w.getLast < R` with no
interior peak in `[L] ++ w ++ [R]` splits into a strictly decreasing prefix (bounded by `L`) and a
strictly increasing suffix (bounded by `R`) at exactly the two cut positions `idx` and `idx + 1`
around the unique minimum of `w`. -/
theorem vShape_split_characterization {w : List ℕ} {L R : ℕ}
    (hne : w ≠ []) (hnodup : w.Nodup) (hL : w.head hne < L) (hR : w.getLast hne < R)
    (hno_peak : ∀ (j : ℕ) (hj : j < w.length),
      ¬ ((([L] ++ w ++ [R])[j]'(by simp; omega)) < w[j] ∧
        (([L] ++ w ++ [R])[j + 2]'(by simp; omega)) < w[j])) :
    let m := w.toFinset.min' ⟨w.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
    let idx := w.idxOf m
    idx < w.length ∧
      (∀ r : ℕ, r = idx ∨ r = idx + 1 →
        (∀ x ∈ w.take r, x < L) ∧ (∀ y ∈ w.drop r, y < R) ∧
          (((w.take r).toFinset.sort (· ≤ ·)).reverse ++
            (w.drop r).toFinset.sort (· ≤ ·) = w)) ∧
      (∀ A B : Finset ℕ,
        (A.sort (· ≤ ·)).reverse ++ B.sort (· ≤ ·) = w →
          A.card = idx ∨ A.card = idx + 1) := by
  intro m idx
  have hm_mem : m ∈ w := List.mem_toFinset.mp (Finset.min'_mem _ _)
  have hidx_lt : idx < w.length := List.idxOf_lt_length_iff.mpr hm_mem
  have hw_idx : w[idx] = m := List.getElem_idxOf hidx_lt
  have hm_lt_of_ne : ∀ (t : ℕ) (ht : t < w.length), t ≠ idx → m < w[t] := fun t ht hne_t ↦ by
    have hle : m ≤ w[t] := Finset.min'_le _ _ (List.mem_toFinset.mpr (List.getElem_mem ht))
    exact lt_of_le_of_ne hle fun heq ↦
      hne_t (hnodup.getElem_inj_iff.mp (heq.symm.trans hw_idx.symm))
  let extAt (t : ℕ) : ℕ :=
    if h : t < w.length + 2 then ([L] ++ w ++ [R])[t]'(by simp; omega) else 0
  have hext_zero : extAt 0 = L := rfl
  have hext_mid : ∀ (t : ℕ) (ht : t < w.length), extAt (t + 1) = w[t] := fun t ht ↦ by
    have hlt : t + 1 < w.length + 2 := by omega
    simp only [extAt, dite_eq_left_of_eq_true (eq_true hlt), List.singleton_append]
    exact List.getElem_append_left ht
  have hext_end : extAt (w.length + 1) = R := by
    have hlt : w.length + 1 < w.length + 2 := by omega
    simp [extAt, dite_eq_left_of_eq_true (eq_true hlt)]
  have hext_ne : ∀ (t : ℕ) (ht : t ≤ w.length), extAt t ≠ extAt (t + 1) := fun t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0
      rw [hext_zero, hext_mid 0 (List.length_pos_iff.mpr hne)]
      have hh : w[0]'(List.length_pos_iff.mpr hne) = w.head hne := List.getElem_zero _
      omega
    · by_cases htw : t = w.length
      · subst htw
        have hpos : 0 < w.length := List.length_pos_iff.mpr hne
        have hprev : extAt w.length = w[w.length - 1] := by
          simpa [Nat.sub_add_cancel hpos] using hext_mid (w.length - 1) (by omega)
        have hlast : w[w.length - 1] = w.getLast hne := (List.getLast_eq_getElem hne).symm
        rw [hprev, hlast, hext_end]; omega
      · have hp1 : extAt t = w[t - 1]'(by omega) := by
          simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)] using hext_mid (t - 1) (by omega)
        rw [hp1, hext_mid t (by omega)]
        exact fun heq ↦ (by have := hnodup.getElem_inj_iff.mp heq; omega)
  have hstep_down : ∀ (j : ℕ) (hj : j < w.length),
      extAt (j + 2) < extAt (j + 1) → extAt (j + 1) < extAt j := fun j hj hgt ↦ by
    have hnp := hno_peak j hj
    have hex0 : ([L] ++ w ++ [R])[j]'(by simp; omega) = extAt j := by
      simp [extAt, dite_eq_left_of_eq_true (eq_true (by omega : j < w.length + 2))]
    have hex2 : ([L] ++ w ++ [R])[j + 2]'(by simp; omega) = extAt (j + 2) := by
      simp [extAt, dite_eq_left_of_eq_true (eq_true (by omega : j + 2 < w.length + 2))]
    rw [hex0, hex2, ← hext_mid j hj] at hnp
    have hnot_lt : ¬ extAt j < extAt (j + 1) := fun hlt ↦ hnp ⟨hlt, hgt⟩
    exact lt_of_le_of_ne (le_of_not_gt hnot_lt) (hext_ne j (by omega)).symm
  have hdown_d : ∀ d : ℕ, extAt (idx - d + 1) < extAt (idx - d) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.sub_zero, hext_mid idx hidx_lt, hw_idx]
      by_cases h0 : idx = 0
      · have he0 : extAt idx = L := by simp [h0, hext_zero]
        have hh : w[0]'(List.length_pos_iff.mpr hne) = w.head hne := List.getElem_zero _
        have hwm : m = w.head hne := by rw [← hw_idx]; simp [h0, hh]
        rw [he0, hwm]; exact hL
      · have hp : extAt idx = w[idx - 1]'(by omega) := by
          simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] using hext_mid (idx - 1) (by omega)
        rw [hp]; exact hm_lt_of_ne (idx - 1) (by omega) (by omega)
    | succ d ih =>
      by_cases hle : d + 1 ≤ idx
      · have hsub1 : idx - d = (idx - (d + 1)) + 1 := by omega
        have hsub2 : (idx - d) + 1 = (idx - (d + 1)) + 2 := by omega
        exact hstep_down (idx - (d + 1)) (by omega) (by simpa only [hsub1, hsub2] using ih)
      · have heq : idx - (d + 1) = idx - d := by omega
        simpa only [heq] using ih
  have hdown_prefix : ∀ t ≤ idx, extAt (t + 1) < extAt t := fun t ht ↦ by
    have h := hdown_d (idx - t)
    have hsub : idx - (idx - t) = t := by omega
    simpa only [hsub] using h
  have hup_d : ∀ d : ℕ, idx + 1 + d ≤ w.length → extAt (idx + 1 + d) < extAt (idx + 1 + d + 1) := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.add_zero, hext_mid idx hidx_lt, hw_idx]
      by_cases hlast : idx + 1 = w.length
      · have hl : extAt (idx + 2) = R := by
          simpa [show idx + 2 = w.length + 1 by omega] using hext_end
        have hget : m = w.getLast hne := by
          rw [← hw_idx, List.getLast_eq_getElem hne]; congr 1; omega
        rw [hl, hget]; exact hR
      · rw [hext_mid (idx + 1) (by omega)]
        exact hm_lt_of_ne (idx + 1) (by omega) (by omega)
    | succ d ih =>
      have hprev := ih (by omega)
      by_contra hnot
      have hgt : extAt (idx + 1 + (d + 1) + 1) < extAt (idx + 1 + (d + 1)) :=
        lt_of_le_of_ne (le_of_not_gt hnot) (hext_ne _ hd).symm
      have hdown := hstep_down (idx + 1 + d) (by omega) (by simpa [Nat.add_assoc] using hgt)
      exact lt_asymm hprev hdown
  have hup_suffix : ∀ t, idx + 1 ≤ t → t ≤ w.length → extAt t < extAt (t + 1) :=
    fun t ht1 ht2 ↦ by
      have h := hup_d (t - (idx + 1)) (by omega)
      have hadd : idx + 1 + (t - (idx + 1)) = t := by omega
      simpa only [hadd] using h
  have hw_gt_prefix : ∀ t₁ t₂, (h12 : t₁ < t₂) → (h2 : t₂ ≤ idx) →
      w[t₂]'(Nat.lt_of_le_of_lt h2 hidx_lt) <
        w[t₁]'(Nat.lt_trans h12 (Nat.lt_of_le_of_lt h2 hidx_lt)) := by
    intro t₁ t₂ h12 h2
    have h1_lt : t₁ < w.length := Nat.lt_trans h12 (Nat.lt_of_le_of_lt h2 hidx_lt)
    have hd_all : ∀ d : ℕ, (hd : t₁ + 1 + d ≤ idx) →
        w[t₁ + 1 + d]'(Nat.lt_of_le_of_lt hd hidx_lt) < w[t₁]'h1_lt := by
      intro d hd_le
      induction d with
      | zero =>
        have hd := hdown_prefix (t₁ + 1) hd_le
        rwa [hext_mid (t₁ + 1) (Nat.lt_of_le_of_lt hd_le hidx_lt), hext_mid t₁ h1_lt] at hd
      | succ d ih =>
        have hd := hdown_prefix (t₁ + 1 + (d + 1)) hd_le
        have hlt_s : t₁ + 1 + (d + 1) < w.length := Nat.lt_of_le_of_lt hd_le hidx_lt
        have hlt_p : t₁ + 1 + d < w.length := Nat.lt_of_le_of_lt (by omega) hidx_lt
        have heq_a : t₁ + 1 + (d + 1) = (t₁ + 1 + d) + 1 := by omega
        have hd1 : w[t₁ + 1 + (d + 1)]'hlt_s < w[t₁ + 1 + d]'hlt_p := by
          rw [← hext_mid (t₁ + 1 + d) hlt_p, ← heq_a]
          rwa [hext_mid (t₁ + 1 + (d + 1)) hlt_s] at hd
        exact lt_trans hd1 (ih (by omega))
    have hres := hd_all (t₂ - t₁ - 1) (by omega)
    have heq : t₁ + 1 + (t₂ - t₁ - 1) = t₂ := by omega
    simpa only [heq] using hres
  have hw_lt_L : ∀ t, (ht : t ≤ idx) → w[t]'(Nat.lt_of_le_of_lt ht hidx_lt) < L := fun t ht ↦ by
    have h0 : w[0]'(List.length_pos_iff.mpr hne) < L := by rwa [List.getElem_zero]
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | hpos
    · exact h0
    · exact lt_trans (hw_gt_prefix 0 t hpos ht) h0
  have hw_lt_suffix : ∀ t₁ t₂, idx ≤ t₁ → (h12 : t₁ < t₂) → (ht₂ : t₂ < w.length) →
      w[t₁]'(Nat.lt_trans h12 ht₂) < w[t₂]'ht₂ := by
    intro t₁ t₂ h1 h12 ht₂
    have h1_lt : t₁ < w.length := Nat.lt_trans h12 ht₂
    have hu_all : ∀ d : ℕ, (hd : t₁ + 1 + d < w.length) →
        w[t₁]'h1_lt < w[t₁ + 1 + d]'hd := by
      intro d hd_lt
      induction d with
      | zero =>
        have hu := hup_suffix (t₁ + 1) (by omega) (Nat.le_of_lt hd_lt)
        rwa [hext_mid t₁ h1_lt, hext_mid (t₁ + 1) hd_lt] at hu
      | succ d ih =>
        have hu := hup_suffix (t₁ + 1 + d + 1) (by omega) (Nat.le_of_lt hd_lt)
        rw [hext_mid (t₁ + 1 + d) (Nat.lt_of_le_of_lt (by omega) hd_lt),
          hext_mid (t₁ + 1 + d + 1) hd_lt] at hu
        exact lt_trans (ih (by omega)) (by simpa [Nat.add_assoc] using hu)
    have hres := hu_all (t₂ - t₁ - 1) (by omega)
    have heq : t₁ + 1 + (t₂ - t₁ - 1) = t₂ := by omega
    simpa only [heq] using hres
  have hw_lt_R : ∀ (t : ℕ) (ht : t < w.length), idx ≤ t → w[t]'ht < R := fun t ht hge ↦ by
    have hlast_lt : w[w.length - 1]'(by omega) < R := by rwa [← List.getLast_eq_getElem hne]
    rcases eq_or_lt_of_le (by omega : t ≤ w.length - 1) with rfl | hlt
    · exact hlast_lt
    · exact lt_trans (hw_lt_suffix t (w.length - 1) hge hlt (by omega)) hlast_lt
  refine ⟨hidx_lt, fun r hr ↦ ?_, fun A B hAB ↦ ?_⟩
  · have hr_le1 : r ≤ idx + 1 := by omega
    have hr_ge : idx ≤ r := by omega
    have hr_len : r ≤ w.length := by omega
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_take] at ht; rw [List.getElem_take]; exact hw_lt_L t (by omega)
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_drop] at ht; rw [List.getElem_drop]
      exact hw_lt_R (r + t) (by omega) (by omega)
    · have htake_sort : (w.take r).toFinset.sort (· ≤ ·) = (w.take r).reverse := by
        have hnd : (w.take r).reverse.Nodup :=
          List.nodup_reverse.mpr (hnodup.sublist (List.take_sublist _ _))
        have hto : (w.take r).reverse.toFinset = (w.take r).toFinset := by ext; simp
        rw [← hto]
        refine (List.toFinset_sort (· ≤ ·) hnd).mpr ?_
        rw [List.pairwise_reverse, List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [List.length_take] at hi hj; rw [List.getElem_take, List.getElem_take]
        exact le_of_lt (hw_gt_prefix i j hij (by omega))
      have hdrop_sort : (w.drop r).toFinset.sort (· ≤ ·) = w.drop r := by
        have hnd : (w.drop r).Nodup := hnodup.sublist (List.drop_sublist _ _)
        refine (List.toFinset_sort (· ≤ ·) hnd).mpr ?_
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [List.length_drop] at hi hj; rw [List.getElem_drop, List.getElem_drop]
        exact le_of_lt (hw_lt_suffix (r + i) (r + j) (by omega) (by omega) (by omega))
      rw [htake_sort, List.reverse_reverse, hdrop_sort, List.take_append_drop]
  · set r := A.card
    have hlen_A : ((A.sort (· ≤ ·)).reverse).length = r := by simp [r]
    have hr_le_w : r ≤ w.length := by
      have := congrArg List.length hAB; rw [List.length_append, hlen_A] at this; omega
    have htake_eq : (A.sort (· ≤ ·)).reverse = w.take r := by
      have := congrArg (List.take r) hAB; rwa [List.take_left' hlen_A] at this
    have hdrop_eq : B.sort (· ≤ ·) = w.drop r := by
      have := congrArg (List.drop r) hAB; rwa [List.drop_left' hlen_A] at this
    by_contra hnot
    rcases lt_or_gt_of_ne (fun h : r = idx ↦ hnot (Or.inl h)) with hr_lt | hr_gt
    · have hpairB : (w.drop r).Pairwise (· < ·) := hdrop_eq ▸ (Finset.sortedLT_sort B).pairwise
      rw [List.pairwise_iff_getElem] at hpairB
      have hlt_m := hpairB (idx - 1 - r) (idx - r) (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega) (by omega)
      have hw1 : (w.drop r)[idx - 1 - r]'(by rw [List.length_drop]; omega) =
          w[idx - 1]'(by omega) := by rw [List.getElem_drop]; congr 1; omega
      have hw2 : (w.drop r)[idx - r]'(by rw [List.length_drop]; omega) = m := by
        rw [List.getElem_drop, ← hw_idx]; congr 1; omega
      rw [hw1, hw2] at hlt_m
      exact lt_asymm hlt_m (hm_lt_of_ne (idx - 1) (by omega) (by omega))
    · have hr_gt1 : idx + 1 < r := by omega
      have hpairA : (w.take r).Pairwise (· > ·) := by
        rw [← htake_eq, List.pairwise_reverse]; exact (Finset.sortedLT_sort A).pairwise
      rw [List.pairwise_iff_getElem] at hpairA
      have hgt_m := hpairA idx (idx + 1) (by rw [List.length_take]; omega)
        (by rw [List.length_take]; omega) (Nat.lt_succ_self idx)
      simp only [List.getElem_take, hw_idx] at hgt_m
      exact lt_asymm hgt_m (hm_lt_of_ne (idx + 1) (by omega) (by omega))

end PlacementBlocks

end Papers.arxiv_2105_10388
