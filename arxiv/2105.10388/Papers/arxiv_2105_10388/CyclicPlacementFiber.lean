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

public import Papers.arxiv_2105_10388.CyclicPlacementBlocks

/-!
# Uniform Placement Fiber over Target Cyclic Permutations

Uniform `2 ^ (|S| + 1)` placement fiber theorem under standard Lean axioms (re-exporting
`CyclicPlacementBlocks`): for any `1 ≤ n`, `S ∈ admissiblePinnacleSets n`, and any cyclic
permutation `c : CyclicPerm (n + 1)` with `cyclicPinnacleSet c = insert (n + 1) S`, there are
exactly `2 ^ (S.card + 1)` placements `P : CyclicPlacement S n` inducing `c`, corresponding to
assigning each gap's unique minimum element to either the decreasing factor on the left or the
increasing factor on the right (`Papers.arxiv_2105_10388.card_placements_toCyclicPerm_eq`).

## Main declarations

- `Papers.arxiv_2105_10388.card_placements_toCyclicPerm_eq`: uniform `2 ^ (S.card + 1)` fiber
  cardinality over any target cyclic permutation `c` with `cyclicPinnacleSet c = insert (n + 1) S`.

## Source correspondence

`main.tex` (``):
- `` and `` (Section 4, lines 1255–1260):
  `card_placements_toCyclicPerm_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

section PlacementFiber

private lemma gap_vShape_of_pinnacle {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n)
    (hS_sub : S ⊆ Finset.Icc 1 n)
    {c : CyclicPerm (n + 1)} (hc : cyclicPinnacleSet c = insert (n + 1) S)
    {σ_c : Equiv.Perm (Fin (S.card + 1))} (hσ_c_last : σ_c (Fin.last S.card) = Fin.last S.card)
    (u_c : Fin (S.card + 1) → List ℕ)
    (hu_c_notMem : ∀ a, ∀ x ∈ u_c a, x ∉ insert (n + 1) S)
    (hW_blocks : (extendPermLast (CyclicPerm.equivPermInit n c)).toWord.map (fun u ↦ u.val + 1) =
      (List.finRange (S.card + 1)).flatMap
        (fun a ↦ u_c a ++ [pinnacleBoundary S n ((σ_c a).val + 1)])) :
    ∀ g : Fin (S.card + 1),
      let w := u_c (cyclicNext g)
      let L := pinnacleBoundary S n ((σ_c g).val + 1)
      let R := pinnacleBoundary S n ((σ_c (cyclicNext g)).val + 1)
      ∃ hne : w ≠ [], w.Nodup ∧ w.head hne < L ∧ w.getLast hne < R ∧
        ∀ (j : ℕ) (hj : j < w.length),
          ¬ ((([L] ++ w ++ [R])[j]'(by simp; omega)) < w[j] ∧
            (([L] ++ w ++ [R])[j + 2]'(by simp; omega)) < w[j]) := by
  set ω := extendPermLast (CyclicPerm.equivPermInit n c)
  have hc_mk : CyclicPerm.mk ω = c := (CyclicPerm.equivPermInit n).symm_apply_apply c
  have hω_last : ω (Fin.last n) = Fin.last n := extendPermLast_last _
  set W := ω.toWord.map (fun u ↦ u.val + 1)
  have hW_nodup : W.Nodup := ω.nodup_toWord.map fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)
  have hW_len : W.length = n + 1 := by simp [W]
  have hW_mem : ∀ v, v ∈ W ↔ v ∈ Finset.Icc 1 (n + 1) := fun v ↦ by
    simp only [W, List.mem_map, Equiv.Perm.mem_toWord, true_and, Finset.mem_Icc]
    refine ⟨fun ⟨u, hu⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨⟨v - 1, by omega⟩, by simp; omega⟩⟩
  let p_c (a : Fin (S.card + 1)) : ℕ := pinnacleBoundary S n ((σ_c a).val + 1)
  have hp_c_last : p_c (Fin.last S.card) = n + 1 := by simp [p_c, hσ_c_last]
  have hcirc_W : circWord ω =
      ([p_c (Fin.last S.card)] ++ (List.finRange (S.card + 1)).flatMap
        (fun b ↦ u_c b ++ [p_c b])) ++ [(ω 0).val + 1] := by
    change [(ω (Fin.last n)).val + 1] ++ W ++ [(ω 0).val + 1] = _
    rw [hW_blocks, hω_last, hp_c_last]; simp [p_c]
  intro g w L R
  let a := cyclicNext g
  have hprev_a : cyclicPrev a = g := cyclicPrev_cyclicNext g
  obtain ⟨pre, post, hblk⟩ := block_infix_prepend_blocks u_c p_c a
  rw [hprev_a] at hblk
  have hpin_g : L ∈ cyclicPinnacleSet (CyclicPerm.mk ω) := by
    rw [hc_mk, hc]; exact pinnacleBoundary_mem_insert (σ_c g)
  have hpin_a : R ∈ cyclicPinnacleSet (CyclicPerm.mk ω) := by
    rw [hc_mk, hc]; exact pinnacleBoundary_mem_insert (σ_c a)
  have hp_g_eq : p_c g = L := rfl
  have hp_a_eq : p_c a = R := rfl
  have hne : w ≠ [] := by
    intro hnil
    by_cases hd0 : S.card = 0
    · have hlen := hW_len
      have ha0 : a = 0 := Fin.ext (by omega)
      have h1 : List.finRange (S.card + 1) = [0] :=
        List.ext_getElem (by simp [hd0]) fun i hi _ ↦ Fin.ext (by simp [hd0] at hi ⊢; omega)
      have hw0 : u_c 0 = [] := by simpa [w, a, ha0] using hnil
      change W = _ at hW_blocks
      rw [hW_blocks, h1, List.flatMap_singleton, hw0, List.nil_append,
        List.length_singleton] at hlen
      omega
    · have hnil' : u_c a = [] := hnil
      rw [hnil', List.append_nil] at hblk
      let z := (post ++ [(ω 0).val + 1]).head (by simp)
      have hpost_z : post ++ [(ω 0).val + 1] = z :: (post ++ [(ω 0).val + 1]).tail :=
        (List.cons_head_tail (by simp)).symm
      have hcirc_a : circWord ω = (pre ++ [L]).dropLast ++ [L, R, z] ++
          (post ++ [(ω 0).val + 1]).tail := by
        rw [hcirc_W, hblk, hp_g_eq, hp_a_eq]
        have hassoc : (pre ++ ([L] ++ [R]) ++ post) ++ [(ω 0).val + 1] =
            pre ++ [L, R] ++ (post ++ [(ω 0).val + 1]) := by simp [List.append_assoc]
        rw [hassoc, hpost_z]; simp [List.append_assoc]
      have hL_lt_R : L < R := ((mem_cyclicPinnacleSet_iff_of_circWord_eq ω hcirc_a).mp hpin_a).1
      by_cases ha0 : a.val = 0
      · have hg_last : g = Fin.last S.card := by
          rw [← hprev_a]; ext; simp [val_cyclicPrev, ha0, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
        have ha_ne : a ≠ Fin.last S.card := fun heq ↦ by
          have := congrArg Fin.val heq; simp [ha0] at this; omega
        have hσa_ne : σ_c a ≠ σ_c (Fin.last S.card) := fun heq ↦ ha_ne (σ_c.injective heq)
        have hp_lt : R < L := by
          change p_c a < p_c g; rw [hg_last]
          exact pinnacleBoundary_succ_strictMono hS_sub
            (lt_of_le_of_ne (hσ_c_last.symm ▸ Fin.le_last (σ_c a)) hσa_ne)
        exact lt_asymm hL_lt_R hp_lt
      · have hpre_ne : pre ≠ [] := by
          intro hp0
          rw [hp0, List.nil_append] at hblk
          have hhead := congrArg List.head? hblk
          simp only [List.cons_append, List.head?_cons] at hhead
          have hp_eq : pinnacleBoundary S n ((Fin.last S.card).val + 1) =
              pinnacleBoundary S n ((σ_c g).val + 1) := by
            simpa [p_c, hσ_c_last] using Option.some.inj hhead
          have hg_eq : g = Fin.last S.card :=
            σ_c.injective (((pinnacleBoundary_succ_strictMono hS_sub).injective
              hp_eq.symm).trans hσ_c_last.symm)
          have ha_eq : a = 0 := by
            have : a = cyclicNext (Fin.last S.card) := by simp [a, hg_eq]
            rw [this]; ext; simp [val_cyclicNext]
          exact ha0 (congrArg Fin.val ha_eq)
        let x := pre.getLast hpre_ne
        have hpre_x : pre = pre.dropLast ++ [x] := (List.dropLast_append_getLast hpre_ne).symm
        have hcirc_g : circWord ω = pre.dropLast ++ [x, L, R] ++ (post ++ [(ω 0).val + 1]) := by
          rw [hcirc_W, hblk, hpre_x, hp_g_eq, hp_a_eq]; simp [List.append_assoc]
        have hR_lt_L : R < L := ((mem_cyclicPinnacleSet_iff_of_circWord_eq ω hcirc_g).mp hpin_g).2
        exact lt_asymm hL_lt_R hR_lt_L
  have hnodup_w : w.Nodup := by
    have hsub : List.Sublist w W := by
      change List.Sublist (u_c a) W; rw [hW_blocks]
      obtain ⟨l₁, l₂, hfr⟩ := List.append_of_mem (List.mem_finRange a)
      rw [hfr, List.flatMap_append, List.flatMap_cons]
      exact (List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
    exact hW_nodup.sublist hsub
  have hhead_lt : w.head hne < L := by
    by_cases hg_last : g = Fin.last S.card
    · have hpg : L = n + 1 := by
        change pinnacleBoundary S n ((σ_c g).val + 1) = n + 1
        rw [hg_last]; exact hp_c_last
      rw [hpg]
      have hmem_W : w.head hne ∈ W := by
        rw [hW_blocks, List.mem_flatMap]
        exact ⟨a, List.mem_finRange a, List.mem_append_left _ (List.head_mem hne)⟩
      have hIcc := Finset.mem_Icc.mp ((hW_mem _).mp hmem_W)
      have hnotS' : w.head hne ∉ insert (n + 1) S := hu_c_notMem a _ (List.head_mem hne)
      have hne_n1 : w.head hne ≠ n + 1 := fun heq ↦ hnotS' (heq ▸ Finset.mem_insert_self _ _)
      omega
    · have hpre_ne : pre ≠ [] := by
        intro hp0
        rw [hp0, List.nil_append] at hblk
        have hhead := congrArg List.head? hblk
        simp only [List.cons_append, List.head?_cons] at hhead
        have hp_eq : pinnacleBoundary S n ((Fin.last S.card).val + 1) =
            pinnacleBoundary S n ((σ_c g).val + 1) := by
          simpa [p_c, hσ_c_last] using Option.some.inj hhead
        exact hg_last (σ_c.injective
          (((pinnacleBoundary_succ_strictMono hS_sub).injective hp_eq.symm).trans hσ_c_last.symm))
      let x := pre.getLast hpre_ne
      have hpre_x : pre = pre.dropLast ++ [x] := (List.dropLast_append_getLast hpre_ne).symm
      let hd_w := w.head hne
      have hw_cons : w = hd_w :: w.tail := (List.cons_head_tail hne).symm
      have hcirc_g : circWord ω = pre.dropLast ++ [x, L, hd_w] ++
          (w.tail ++ [R] ++ post ++ [(ω 0).val + 1]) := by
        rw [hcirc_W, hblk, hpre_x, hp_g_eq, hp_a_eq]
        conv_lhs => rw [show u_c a = w from rfl, hw_cons]
        simp [List.append_assoc]
      exact ((mem_cyclicPinnacleSet_iff_of_circWord_eq ω hcirc_g).mp hpin_g).2
  have hlast_lt : w.getLast hne < R := by
    let y := w.getLast hne
    have hw_snoc : w = w.dropLast ++ [y] := (List.dropLast_append_getLast hne).symm
    let z := (post ++ [(ω 0).val + 1]).head (by simp)
    have hpost_z : post ++ [(ω 0).val + 1] = z :: (post ++ [(ω 0).val + 1]).tail :=
      (List.cons_head_tail (by simp)).symm
    have hcirc_a : circWord ω = (pre ++ [L] ++ w.dropLast) ++ [y, R, z] ++
        (post ++ [(ω 0).val + 1]).tail := by
      rw [hcirc_W, hblk, hp_g_eq, hp_a_eq]
      have huw : u_c a = w := rfl
      rw [huw]
      conv_lhs => rw [hw_snoc]
      calc (pre ++ ([L] ++ ((w.dropLast ++ [y]) ++ [R])) ++ post) ++ [(ω 0).val + 1]
          = (pre ++ [L] ++ w.dropLast) ++ [y, R] ++ (post ++ [(ω 0).val + 1]) := by
            simp [List.append_assoc]
        _ = (pre ++ [L] ++ w.dropLast) ++ [y, R, z] ++ (post ++ [(ω 0).val + 1]).tail := by
            rw [hpost_z]; simp [List.append_assoc]
    exact ((mem_cyclicPinnacleSet_iff_of_circWord_eq ω hcirc_a).mp hpin_a).1
  refine ⟨hne, hnodup_w, hhead_lt, hlast_lt, fun j hj ↦ ?_⟩
  let ext := [L] ++ w ++ [R]
  have hext_split : [p_c g] ++ u_c a ++ [p_c a] = ext.take j ++
      [ext[j]'(by simp [ext]; omega), w[j], ext[j + 2]'(by simp [ext]; omega)] ++
      ext.drop (j + 3) := by
    change ext = _
    conv_lhs => rw [← List.take_append_drop j ext]
    have hd0 : ext.drop j = ext[j]'(by simp [ext]; omega) :: ext.drop (j + 1) :=
      List.drop_eq_getElem_cons (by simp [ext]; omega)
    have hd1 : ext.drop (j + 1) = w[j] :: ext.drop (j + 2) := by
      rw [List.drop_eq_getElem_cons (by simp [ext]; omega)]
      congr 1; simp [ext, List.append_assoc, List.getElem_append_left hj]
    have hd2 : ext.drop (j + 2) = ext[j + 2]'(by simp [ext]; omega) :: ext.drop (j + 3) :=
      List.drop_eq_getElem_cons (by simp [ext]; omega)
    rw [hd0, hd1, hd2]; simp [List.append_assoc]
  have hcirc_j : circWord ω = (pre ++ ext.take j) ++
      [ext[j]'(by simp [ext]; omega), w[j], ext[j + 2]'(by simp [ext]; omega)] ++
      (ext.drop (j + 3) ++ post ++ [(ω 0).val + 1]) := by
    rw [hcirc_W, hblk, hext_split]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [← mem_cyclicPinnacleSet_iff_of_circWord_eq ω hcirc_j, hc_mk, hc]
  exact hu_c_notMem a _ (List.getElem_mem hj)

/-- Uniform `2 ^ (|S| + 1)` placement fiber: for `1 ≤ n`, `S ∈ admissiblePinnacleSets n`, and any
cyclic permutation `c : CyclicPerm (n + 1)` with `cyclicPinnacleSet c = insert (n + 1) S`, there
are exactly `2 ^ (S.card + 1)` placements `P : CyclicPlacement S n` inducing `c`. -/
theorem card_placements_toCyclicPerm_eq {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n) {c : CyclicPerm (n + 1)}
    (hc : cyclicPinnacleSet c = insert (n + 1) S) :
    #{P : CyclicPlacement S n | P.toCyclicPerm = c} = 2 ^ (S.card + 1) := by
  classical
  have hS_sub : S ⊆ Finset.Icc 1 n := ((mem_admissiblePinnacleSets_iff_admissible hn).mp hS).2
  have hn1_notMem : n + 1 ∉ S := add_one_notMem_of_mem_admissiblePinnacleSets hS
  set S' := insert (n + 1) S
  have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hn1_notMem
  set ω := extendPermLast (CyclicPerm.equivPermInit n c)
  have hω_last : ω (Fin.last n) = Fin.last n := extendPermLast_last _
  set W := ω.toWord.map (fun u ↦ u.val + 1)
  have hW_nodup : W.Nodup := ω.nodup_toWord.map fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)
  have hW_len : W.length = n + 1 := by simp [W]
  have hW_mem : ∀ v, v ∈ W ↔ v ∈ Finset.Icc 1 (n + 1) := fun v ↦ by
    simp only [W, List.mem_map, Equiv.Perm.mem_toWord, true_and, Finset.mem_Icc]
    refine ⟨fun ⟨u, hu⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨⟨v - 1, by omega⟩, by simp; omega⟩⟩
  have hW_last : ∃ init, W = init ++ [n + 1] := by
    refine ⟨W.dropLast, ?_⟩
    have hne : W ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hget : W.getLast hne = n + 1 := by
      rw [List.getLast_eq_getElem hne]
      have hlen_m : W.length = n + 1 := hW_len
      simp only [W, hlen_m, Nat.add_sub_cancel, List.getElem_map, Equiv.Perm.getElem_toWord]
      have hfn : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [hfn, hω_last, Fin.val_last]
    rw [← hget]; exact (List.dropLast_append_getLast hne).symm
  let L_pin := W.filter (· ∈ S')
  have hL_nodup : L_pin.Nodup := hW_nodup.filter _
  have hL_mem : ∀ v, v ∈ L_pin ↔ v ∈ S' := fun v ↦ by
    simp only [L_pin, List.mem_filter, hW_mem, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hvS'
    rcases Finset.mem_insert.mp hvS' with rfl | hvS
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · have h := Finset.mem_Icc.mp (hS_sub hvS); exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
  have hL_len : L_pin.length = S.card + 1 := by
    have hto : L_pin.toFinset = S' := by ext v; rw [List.mem_toFinset, hL_mem]
    rw [← List.toFinset_card_of_nodup hL_nodup, hto, hS'_card]
  let idxFn (a : Fin (S.card + 1)) : Fin (S.card + 1) :=
    Classical.choose (exists_fin_pinnacleBoundary_eq (S := S) (n := n)
      ((hL_mem _).mp (List.getElem_mem (a.isLt.trans_eq hL_len.symm))))
  have hidxFn_spec : ∀ a : Fin (S.card + 1),
      pinnacleBoundary S n ((idxFn a).val + 1) = L_pin[a.val]'(a.isLt.trans_eq hL_len.symm) :=
    fun a ↦ Classical.choose_spec (exists_fin_pinnacleBoundary_eq (S := S) (n := n)
      ((hL_mem _).mp (List.getElem_mem (a.isLt.trans_eq hL_len.symm))))
  have hidxFn_inj : Function.Injective idxFn := fun a₁ a₂ heq ↦ by
    have hb := congrArg (fun k : Fin (S.card + 1) ↦ pinnacleBoundary S n (k.val + 1)) heq
    rw [hidxFn_spec a₁, hidxFn_spec a₂] at hb
    exact Fin.ext (hL_nodup.getElem_inj_iff.mp hb)
  let σ_c : Equiv.Perm (Fin (S.card + 1)) :=
    Equiv.ofBijective idxFn (Finite.injective_iff_bijective.mp hidxFn_inj)
  have hσ_c_last : σ_c (Fin.last S.card) = Fin.last S.card := by
    obtain ⟨init, hinit⟩ := hW_last
    have hn1_S' : decide (n + 1 ∈ S') = true := decide_eq_true (Finset.mem_insert_self _ _)
    have hL_end : L_pin = init.filter (· ∈ S') ++ [n + 1] := by simp [L_pin, hinit, hn1_S']
    have hlast_val : L_pin[S.card]'(by omega) = n + 1 := by
      have hlen_i : (init.filter (· ∈ S')).length = S.card := by
        have := congrArg List.length hL_end
        rw [hL_len, List.length_append, List.length_singleton] at this; omega
      simp [hL_end, hlen_i]
    have hspec := hidxFn_spec (Fin.last S.card)
    simp only [Fin.val_last, hlast_val] at hspec
    exact (pinnacleBoundary_succ_strictMono hS_sub).injective
      (hspec.trans (pinnacleBoundary_card_add_one S n).symm)
  let τ_c : CyclicPerm (S.card + 1) := CyclicPerm.mk σ_c
  have hτ_c_ext : extendPermLast (CyclicPerm.equivPermInit S.card τ_c) = σ_c :=
    (mk_eq_mk_iff_of_last_eq (extendPermLast_last _) hσ_c_last).mp
      ((CyclicPerm.equivPermInit S.card).symm_apply_apply τ_c)
  let p_c (a : Fin (S.card + 1)) : ℕ := pinnacleBoundary S n ((σ_c a).val + 1)
  have hL_eq_map : L_pin = (List.finRange (S.card + 1)).map p_c :=
    List.ext_getElem (by simp [hL_len]) fun i hi _ ↦ by
      simp only [List.getElem_map, List.getElem_finRange]
      exact (hidxFn_spec ⟨i, hi.trans_eq hL_len⟩).symm
  have hp_c_last : p_c (Fin.last S.card) = n + 1 := by simp [p_c, hσ_c_last]
  obtain ⟨u_c, hu_c_notMem, hW_blocks⟩ :=
    exists_blocks_of_filter_eq S.card W p_c hL_eq_map (hp_c_last.symm ▸ hW_last)
  let w_c (g : Fin (S.card + 1)) : List ℕ := u_c (cyclicNext g)
  have hw_c_eq : ∀ a : Fin (S.card + 1), u_c a = w_c (cyclicPrev a) := fun a ↦ by simp [w_c]
  have hP_iff : ∀ P : CyclicPlacement S n,
      P.toCyclicPerm = c ↔ P.order = τ_c ∧ ∀ g : Fin (S.card + 1), P.gapWord g = w_c g := by
    intro P
    rw [P.toCyclicPerm_eq_iff_fullWord_eq hS_sub c]
    constructor
    · intro hfull
      have hflt := P.filter_mem_insert_fullWord
      rw [hfull] at hflt; change L_pin = _ at hflt; rw [hL_eq_map] at hflt
      have hext_eq : P.extOrder = σ_c := by
        ext a
        have ha := congrArg (fun l : List ℕ ↦ l[a.val]?) hflt
        rw [List.getElem?_eq_getElem (by simp [a.isLt]),
          List.getElem?_eq_getElem (by simp [a.isLt])] at ha
        simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq] at ha
        have heq_b : pinnacleBoundary S n ((P.extOrder a).val + 1) =
            pinnacleBoundary S n ((σ_c a).val + 1) := by simpa using ha.symm
        exact congrArg Fin.val ((pinnacleBoundary_succ_strictMono hS_sub).injective heq_b)
      have hord : P.order = τ_c := by rw [← P.mk_extOrder, hext_eq]
      refine ⟨hord, fun g ↦ ?_⟩
      change P.fullWord = W at hfull
      rw [hW_blocks, CyclicPlacement.fullWord_def] at hfull
      have hfull' : (List.finRange (S.card + 1)).flatMap
          (fun a ↦ P.gapWord (cyclicPrev a) ++ [pinnacleBoundary S n ((σ_c a).val + 1)]) =
          (List.finRange (S.card + 1)).flatMap (fun a ↦ u_c a ++ [p_c a]) := by
        simpa only [hext_eq] using hfull
      have hu_eq := flatMap_blocks_inj (fun a ↦ pinnacleBoundary_mem_insert (σ_c a))
        (fun a x hx ↦ P.notMem_insert_of_mem_gapWord (cyclicPrev a) hx) hu_c_notMem hfull'
      simpa [w_c] using congrFun hu_eq (cyclicNext g)
    · rintro ⟨hord, hgap⟩
      have hext_eq : P.extOrder = σ_c := by rw [CyclicPlacement.extOrder_def, hord, hτ_c_ext]
      change P.fullWord = W; rw [CyclicPlacement.fullWord_def, hW_blocks]
      congr 1; funext a; rw [hgap (cyclicPrev a), ← hw_c_eq a]; simp [p_c, hext_eq]
  have hw_vshape := gap_vShape_of_pinnacle hn hS_sub hc hσ_c_last u_c hu_c_notMem hW_blocks
  let idxOfGap (g : Fin (S.card + 1)) : ℕ :=
    let hne := (hw_vshape g).choose
    (w_c g).idxOf ((w_c g).toFinset.min'
      ⟨(w_c g).head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩)
  have hv_gap : ∀ g : Fin (S.card + 1),
      idxOfGap g < (w_c g).length ∧
      (∀ r : ℕ, r = idxOfGap g ∨ r = idxOfGap g + 1 →
        (∀ x ∈ (w_c g).take r, x < p_c g) ∧ (∀ y ∈ (w_c g).drop r, y < p_c (cyclicNext g)) ∧
          ((((w_c g).take r).toFinset.sort (· ≤ ·)).reverse ++
            ((w_c g).drop r).toFinset.sort (· ≤ ·) = w_c g)) ∧
      (∀ A B : Finset ℕ,
        (A.sort (· ≤ ·)).reverse ++ B.sort (· ≤ ·) = w_c g →
          A.card = idxOfGap g ∨ A.card = idxOfGap g + 1) := fun g ↦ by
    obtain ⟨hnodup_w, hhead_lt, hlast_lt, hnp⟩ := (hw_vshape g).choose_spec
    exact vShape_split_characterization (hw_vshape g).choose hnodup_w hhead_lt hlast_lt hnp
  set U := Finset.Icc 1 (n + 1) \ S'
  have hmem_wc_of_U : ∀ x : ↑U, ∃! g : Fin (S.card + 1), x.1 ∈ w_c g := by
    intro ⟨x, hxU⟩
    obtain ⟨hxIcc, hxNotS'⟩ := Finset.mem_sdiff.mp hxU
    have hxW : x ∈ W := (hW_mem x).mpr hxIcc
    rw [hW_blocks, List.mem_flatMap] at hxW
    obtain ⟨a, _, hxa⟩ := hxW
    rcases List.mem_append.mp hxa with hxu | hxp
    · refine ⟨cyclicPrev a, by simpa [w_c] using hxu, fun g' hg' ↦ ?_⟩
      by_contra hne_g
      have hne_a : cyclicNext g' ≠ a := fun h ↦ hne_g (by rw [← h, cyclicPrev_cyclicNext])
      have hnd := hW_nodup; rw [hW_blocks, List.nodup_flatMap] at hnd
      have hp := List.pairwise_iff_getElem.mp hnd.2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_a) with hlt | hgt
      · have hd := hp (cyclicNext g').val a.val
          (by rw [List.length_finRange]; exact (cyclicNext g').isLt)
          (by rw [List.length_finRange]; exact a.isLt) hlt
        simp only [List.getElem_finRange] at hd
        exact hd (List.mem_append_left _ hg') (List.mem_append_left _ hxu)
      · have hd := hp a.val (cyclicNext g').val
          (by rw [List.length_finRange]; exact a.isLt)
          (by rw [List.length_finRange]; exact (cyclicNext g').isLt) hgt
        simp only [List.getElem_finRange] at hd
        exact hd (List.mem_append_left _ hxu) (List.mem_append_left _ hg')
    · rw [List.mem_singleton] at hxp
      exact absurd (hxp ▸ pinnacleBoundary_mem_insert (σ_c a)) hxNotS'
  let gOf (x : ↑U) : Fin (S.card + 1) := (hmem_wc_of_U x).choose
  have hgOf_mem : ∀ x : ↑U, x.1 ∈ w_c (gOf x) := fun x ↦ (hmem_wc_of_U x).choose_spec.1
  have hgOf_uniq : ∀ (x : ↑U) (g : Fin (S.card + 1)), x.1 ∈ w_c g → g = gOf x :=
    fun x g hg ↦ (hmem_wc_of_U x).choose_spec.2 g hg
  let mkPlacement (b : Fin (S.card + 1) → Bool) : CyclicPlacement S n :=
    { order := τ_c
      assign := fun x ↦
        if x.1 ∈ (w_c (gOf x)).take (idxOfGap (gOf x) + (b (gOf x)).toNat) then
          (σ_c (gOf x), .right)
        else (σ_c (cyclicNext (gOf x)), .left)
      valid := fun x ↦ by
        set g := gOf x; set r := idxOfGap g + (b g).toNat
        have hr : r = idxOfGap g ∨ r = idxOfGap g + 1 := by cases b g <;> simp [r]
        obtain ⟨hL_r, hR_r, _⟩ := (hv_gap g).2.1 r hr
        split_ifs with htake
        · exact hL_r x.1 htake
        · have hx_all : x.1 ∈ (w_c g).take r ++ (w_c g).drop r := by
            rw [List.take_append_drop]; exact hgOf_mem x
          rcases List.mem_append.mp hx_all with ht | hd
          · exact absurd ht htake
          · exact hR_r x.1 hd }
  have hfactor_mk : ∀ (b : Fin (S.card + 1) → Bool) (g : Fin (S.card + 1)),
      (mkPlacement b).factorSet (σ_c g, .right) =
        ((w_c g).take (idxOfGap g + (b g).toNat)).toFinset ∧
      (mkPlacement b).factorSet (σ_c (cyclicNext g), .left) =
        ((w_c g).drop (idxOfGap g + (b g).toNat)).toFinset := by
    intro b g; set r := idxOfGap g + (b g).toNat
    have hwc_sub_U : ∀ v ∈ w_c g, v ∈ U := fun v hv ↦ by
      have hvW : v ∈ W := by
        rw [hW_blocks, List.mem_flatMap]
        exact ⟨cyclicNext g, List.mem_finRange _, List.mem_append_left _ hv⟩
      exact Finset.mem_sdiff.mpr ⟨(hW_mem v).mp hvW, hu_c_notMem (cyclicNext g) v hv⟩
    have hdisj_td : Disjoint ((w_c g).take r).toFinset ((w_c g).drop r).toFinset := by
      have hnd : (w_c g).Nodup := (hw_vshape g).choose_spec.1
      rw [← List.take_append_drop r (w_c g), List.nodup_append] at hnd
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hnd.2.2 v (List.mem_toFinset.mp hv1) v (List.mem_toFinset.mp hv2) rfl
    refine ⟨?_, ?_⟩
    · ext v; simp only [(mkPlacement b).mem_factorSet_iff, List.mem_toFinset]
      constructor
      · rintro ⟨hvU, ha⟩; dsimp only [mkPlacement] at ha
        split_ifs at ha with htake
        · have hg_eq : gOf ⟨v, hvU⟩ = g := σ_c.injective (congrArg Prod.fst ha)
          rwa [hg_eq] at htake
        · exact absurd (congrArg Prod.snd ha) (by simp)
      · intro htake
        have hv_w : v ∈ w_c g := List.take_sublist r (w_c g) |>.subset htake
        have hvU : v ∈ U := hwc_sub_U v hv_w
        have hg_eq : gOf ⟨v, hvU⟩ = g := (hgOf_uniq ⟨v, hvU⟩ g hv_w).symm
        refine ⟨hvU, ?_⟩; dsimp only [mkPlacement]; rw [hg_eq]
        dsimp only [r] at htake; simp only [htake, ↓reduceIte]
    · ext v; simp only [(mkPlacement b).mem_factorSet_iff, List.mem_toFinset]
      constructor
      · rintro ⟨hvU, ha⟩; dsimp only [mkPlacement] at ha
        split_ifs at ha with htake
        · exact absurd (congrArg Prod.snd ha) (by simp)
        · have hg_eq : gOf ⟨v, hvU⟩ = g :=
            cyclicNext_injective (σ_c.injective (congrArg Prod.fst ha))
          rw [hg_eq] at htake
          have hv_w : v ∈ (w_c g).take r ++ (w_c g).drop r := by
            rw [List.take_append_drop]; exact hg_eq ▸ hgOf_mem ⟨v, hvU⟩
          exact (List.mem_append.mp hv_w).resolve_left htake
      · intro hdrop
        have hv_w : v ∈ w_c g := List.drop_sublist r (w_c g) |>.subset hdrop
        have hvU : v ∈ U := hwc_sub_U v hv_w
        have hg_eq : gOf ⟨v, hvU⟩ = g := (hgOf_uniq ⟨v, hvU⟩ g hv_w).symm
        have hnot_take : v ∉ (w_c g).take r := fun ht ↦
          Finset.disjoint_left.mp hdisj_td (List.mem_toFinset.mpr ht) (List.mem_toFinset.mpr hdrop)
        refine ⟨hvU, ?_⟩; dsimp only [mkPlacement]; rw [hg_eq]
        dsimp only [r] at hnot_take; simp only [hnot_take, ↓reduceIte]
  have hcard_bool : (Finset.univ : Finset (Fin (S.card + 1) → Bool)).card = 2 ^ (S.card + 1) := by
    simp
  rw [← hcard_bool]; symm
  refine Finset.card_bij (fun b _ ↦ mkPlacement b) (fun b _ ↦ ?_) (fun b₁ _ b₂ _ heq ↦ ?_)
    (fun P hP ↦ ?_)
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (hP_iff (mkPlacement b)).mpr ⟨rfl, fun g ↦ ?_⟩⟩
    have hext : (mkPlacement b).extOrder = σ_c := by
      simp [CyclicPlacement.extOrder_def, mkPlacement, hτ_c_ext]
    obtain ⟨hfR, hfL⟩ := hfactor_mk b g
    have hr : idxOfGap g + (b g).toNat = idxOfGap g ∨
        idxOfGap g + (b g).toNat = idxOfGap g + 1 := by cases b g <;> simp
    rw [CyclicPlacement.gapWord_def, hext, hfR, hfL]
    exact ((hv_gap g).2.1 _ hr).2.2
  · funext g
    have hcard_eq : ((mkPlacement b₁).factorSet (σ_c g, .right)).card =
        ((mkPlacement b₂).factorSet (σ_c g, .right)).card := by rw [heq]
    rw [(hfactor_mk b₁ g).1, (hfactor_mk b₂ g).1] at hcard_eq
    have hnd1 : ((w_c g).take (idxOfGap g + (b₁ g).toNat)).Nodup :=
      (hw_vshape g).choose_spec.1.sublist (List.take_sublist _ _)
    have hnd2 : ((w_c g).take (idxOfGap g + (b₂ g).toNat)).Nodup :=
      (hw_vshape g).choose_spec.1.sublist (List.take_sublist _ _)
    rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2,
      List.length_take, List.length_take] at hcard_eq
    have hlt := (hv_gap g).1
    have hb1_le : (b₁ g).toNat ≤ 1 := Bool.toNat_le (b₁ g)
    have hb2_le : (b₂ g).toNat ≤ 1 := Bool.toNat_le (b₂ g)
    have hnat_eq : (b₁ g).toNat = (b₂ g).toNat := by omega
    cases hb1 : b₁ g <;> cases hb2 : b₂ g <;> simp_all
  · obtain ⟨hord, hgap⟩ := (hP_iff P).mp (Finset.mem_filter.mp hP).2
    have hext : P.extOrder = σ_c := by rw [CyclicPlacement.extOrder_def, hord, hτ_c_ext]
    let b (g : Fin (S.card + 1)) : Bool :=
      decide ((P.factorSet (σ_c g, .right)).card = idxOfGap g + 1)
    refine ⟨b, Finset.mem_univ _, ?_⟩
    have hr_eq : ∀ g : Fin (S.card + 1),
        (P.factorSet (σ_c g, .right)).card = idxOfGap g + (b g).toNat := fun g ↦ by
      have hgw := hgap g; rw [CyclicPlacement.gapWord_def, hext] at hgw
      rcases (hv_gap g).2.2 _ _ hgw with hc' | hc' <;> simp [b, hc']
    have hR_set : ∀ g : Fin (S.card + 1),
        P.factorSet (σ_c g, .right) =
          ((w_c g).take (idxOfGap g + (b g).toNat)).toFinset := fun g ↦ by
      have hgw := hgap g; rw [CyclicPlacement.gapWord_def, hext] at hgw
      have hlen : (((P.factorSet (σ_c g, .right)).sort (· ≤ ·)).reverse).length =
          idxOfGap g + (b g).toNat := by simp [hr_eq g]
      have htake := congrArg (List.take (idxOfGap g + (b g).toNat)) hgw
      rw [List.take_left' hlen] at htake
      simpa using congrArg List.toFinset htake
    refine CyclicPlacement.ext hord.symm (funext fun x ↦ ?_)
    have hx_mem := hgOf_mem x
    rw [← hgap (gOf x), P.mem_gapWord_iff, CyclicPlacement.gapElemSet_def, hext, Finset.mem_union]
      at hx_mem
    dsimp only [mkPlacement]
    rcases hx_mem with hfR | hfL
    · have htake : x.1 ∈ (w_c (gOf x)).take (idxOfGap (gOf x) + (b (gOf x)).toNat) := by
        rw [← List.mem_toFinset, ← hR_set (gOf x)]; exact hfR
      simp only [htake, ↓reduceIte, ((P.mem_factorSet_iff _).mp hfR).2]
    · have hnot_take : x.1 ∉ (w_c (gOf x)).take (idxOfGap (gOf x) + (b (gOf x)).toNat) := by
        rw [← List.mem_toFinset, ← hR_set (gOf x)]
        intro hfR
        have ha1 := ((P.mem_factorSet_iff _).mp hfR).2
        have ha2 := ((P.mem_factorSet_iff _).mp hfL).2
        exact absurd (congrArg Prod.snd (ha1.symm.trans ha2)) (by simp)
      simp only [hnot_take, ↓reduceIte, ((P.mem_factorSet_iff _).mp hfL).2]

end PlacementFiber

end Papers.arxiv_2105_10388
