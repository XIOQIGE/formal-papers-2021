module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold, Christian Kondor,
   "Topological invariants of sorting networks", arXiv:2104.12715,
   https://arxiv.org/abs/2104.12715, DOI: https://doi.org/10.2140/involve.2022.15.39. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12715.LoopMilnor

/-!
# Walk Monotonicity & Sharp General-`n` Repairs of Theorem 2 (`arXiv:2104.12715`, Section 4.3)

This module proves how `diffTriples` transforms under commutation (`m = 2`) and Yang–Baxter braid
(`m = 3`) moves in `reducedWordGraph Fin.revPerm`, derives the general lower bound
`(diffTriples hS hU).card ≤ braidMoveDistance hS hU`, and establishes the sharp general-`n`
counting formulas repairing Theorem 2 (`thm:Bruhat2Mu`, Section 4.3):

1. `card_diffTriples_le_braidMoveCount`, `card_diffTriples_le_braidMoveDistance`: each `m = 2`
   commutation move preserves `diffTriples` and each `m = 3` braid move changes `diffTriples` by a
   symmetric difference with a single triple, so `(diffTriples hS hU).card ≤ ⟨S, U⟩`.
2. `card_unlinked_nontrivial_of_braidMoveDistance_conjugate_eq_zero`: when `⟨S, T^*⟩ = 0`, every
   unlinked sorting loop braid on `S ++ T` equals `1`, giving `0` nontrivial unlinked signatures.
3. `card_unlinked_nontrivial_of_braidMoveDistance_conjugate_eq_one`: when `⟨S, T^*⟩ = 1`, `3 ≤ n`
   holds and out of the `2 ^ (n.choose 2)` unlinked signatures on `S ++ T`, **exactly
   `2 ^ (n.choose 2 - 2)`** yield `milnorThreeWeight ≠ 0` (and **exactly `2 ^ (n.choose 2 - 2)`**
   yield `g ≠ 1`).
4. `card_unlinked_nontrivial_map_rev`: at `T = S.map Fin.rev`, **exactly
   `2 ^ (n.choose 2) - n.factorial`** unlinked signatures yield `g ≠ 1` (and
   `milnorThreeWeight ≠ 0`).
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section BraidDistanceBoundsAndSharpTheorem2

private lemma swap_braid' {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
  ext y
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> simp_all

private lemma transposition_comm_of_far {n : ℕ} {a b : Fin (n - 1)}
    (hab : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a) :
    transposition a * transposition b = transposition b * transposition a := by
  have h1 : strand a ≠ strand b := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strand] at this; omega
  have h2 : strand a ≠ strandSucc b := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
  have h3 : strandSucc a ≠ strand b := by
    intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strand] at this; omega
  have h4 : strandSucc a ≠ strandSucc b := by
    intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strandSucc] at this; omega
  ext y
  simp only [Equiv.Perm.mul_apply, transposition_eq_swap]
  by_cases hy1 : y = strand a
  · rw [hy1, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h3 h4]
  · by_cases hy2 : y = strandSucc a
    · rw [hy2, Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h1 h2]
    · by_cases hy3 : y = strand b
      · rw [hy3, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm,
          Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_left]
      · by_cases hy4 : y = strandSucc b
        · rw [hy4, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
            Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hy3 hy4, Equiv.swap_apply_of_ne_of_ne hy1 hy2,
            Equiv.swap_apply_of_ne_of_ne hy3 hy4]

private lemma transposition_braid_of_adj {n : ℕ} {a b : Fin (n - 1)}
    (hadj : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) :
    transposition a * transposition b * transposition a =
      transposition b * transposition a * transposition b := by
  have ha2 := a.2; have hb2 := b.2
  set c0 : Fin (n - 1) := ⟨min (a : ℕ) b, by omega⟩
  set c1 : Fin (n - 1) := ⟨c0.1 + 1, by dsimp only [c0]; omega⟩
  have hsc01 : strandSucc c0 = strand c1 := Fin.ext (by simp [val_strandSucc, val_strand, c1])
  have hs1 : strand c0 ≠ strand c1 := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strand] at this
    dsimp [c1, c0] at this; omega
  have hs2 : strand c1 ≠ strandSucc c1 := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
  have hs3 : strand c0 ≠ strandSucc c1 := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this
    dsimp [c1, c0] at this; omega
  rcases hadj with h1 | h2
  · have ha : a = c0 := Fin.ext (by dsimp [c0]; omega)
    have hb : b = c1 := Fin.ext (by dsimp [c1, c0]; omega)
    rw [ha, hb]
    simpa only [transposition_eq_swap, hsc01, mul_assoc] using swap_braid' hs1 hs2 hs3
  · have ha : a = c1 := Fin.ext (by dsimp [c1, c0]; omega)
    have hb : b = c0 := Fin.ext (by dsimp [c0]; omega)
    rw [ha, hb]
    simpa only [transposition_eq_swap, hsc01, mul_assoc] using (swap_braid' hs1 hs2 hs3).symm

private lemma crossingPair_congr {n : ℕ} {w₁ w₂ : List (Fin (n - 1))} (h : w₁ = w₂)
    (m : ℕ) (hm₁ : m < w₁.length) :
    crossingPair w₁ ⟨m, hm₁⟩ = crossingPair w₂ ⟨m, h ▸ hm₁⟩ := by
  subst h; rfl

private lemma crossingPair_prefix_eq {n : ℕ} (pre rest₁ rest₂ : List (Fin (n - 1)))
    (m : ℕ) (hm : m < pre.length) :
    crossingPair (pre ++ rest₁) ⟨m, by simp; omega⟩ =
      crossingPair (pre ++ rest₂) ⟨m, by simp; omega⟩ := by
  have ht1 : (pre ++ rest₁).take m = pre.take m :=
    List.take_append_of_le_length (Nat.le_of_lt hm)
  have ht2 : (pre ++ rest₂).take m = pre.take m :=
    List.take_append_of_le_length (Nat.le_of_lt hm)
  have hg1 : (pre ++ rest₁)[m]'(by simp; omega) = pre[m]'hm := List.getElem_append_left hm
  have hg2 : (pre ++ rest₂)[m]'(by simp; omega) = pre[m]'hm := List.getElem_append_left hm
  simp only [crossingPair_def, config_def, ht1, ht2, Fin.getElem_fin, hg1, hg2]

private lemma crossingPair_suffix_eq {n : ℕ} (u₁ u₂ suf : List (Fin (n - 1)))
    (_hlen : u₁.length = u₂.length) (hperm : wordPerm u₁ = wordPerm u₂)
    (k : ℕ) (hk : k < suf.length) :
    crossingPair (u₁ ++ suf) ⟨u₁.length + k, by simp; omega⟩ =
      crossingPair (u₂ ++ suf) ⟨u₂.length + k, by simp; omega⟩ := by
  have ht1 : (u₁ ++ suf).take (u₁.length + k) = u₁ ++ suf.take k := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have ht2 : (u₂ ++ suf).take (u₂.length + k) = u₂ ++ suf.take k := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have hcfg : config (u₁ ++ suf) (u₁.length + k) = config (u₂ ++ suf) (u₂.length + k) := by
    rw [config_def, config_def, ht1, ht2, wordPerm_append, wordPerm_append, hperm]
  have hg1 : (u₁ ++ suf)[u₁.length + k]'(by simp; omega) = suf[k]'hk := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
  have hg2 : (u₂ ++ suf)[u₂.length + k]'(by simp; omega) = suf[k]'hk := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
  simp only [crossingPair_def, Fin.getElem_fin, hg1, hg2, hcfg]

private lemma crossingPair_at_split {n : ℕ} (u : List (Fin (n - 1))) (g : Fin (n - 1))
    (v : List (Fin (n - 1))) (hw : IsSortingNetwork n (u ++ (g :: v))) :
    crossingPair (u ++ (g :: v)) ⟨u.length, by simp⟩ =
      (wordPerm u (strand g), wordPerm u (strandSucc g)) := by
  have h0 := crossingPair_eq_of_isSortingNetwork hw ⟨u.length, by simp⟩
  have hcfg : config (u ++ (g :: v)) u.length = wordPerm u := by
    rw [config_def, List.take_append_of_le_length (le_refl _), List.take_length]
  have hg : (u ++ (g :: v))[u.length]'(by simp) = g := by
    rw [List.getElem_append_right (le_refl _)]; simp
  simpa only [Fin.getElem_fin, hcfg, hg] using h0

theorem diffTriples_eq_of_isCommutationStep {n : ℕ} {u v w : List (Fin (n - 1))}
    (hu : IsSortingNetwork n u) (hv : IsSortingNetwork n v) (hw : IsSortingNetwork n w)
    (hstep : IsCommutationStep u v) :
    diffTriples hu hw = diffTriples hv hw := by
  cases hstep with
  | swap pre suf a b hab =>
    ext ⟨⟨i, j, k⟩, ⟨hij, hjk⟩⟩
    have hik := hij.trans hjk
    rw [mem_diffTriples_iff, mem_diffTriples_iff]
    dsimp only
    suffices hsame : (firstCrossing hu i j hij < firstCrossing hu i k hik) ↔
        (firstCrossing hv i j hij < firstCrossing hv i k hik) by
      rw [hsame]
    set L := pre.length
    have hu_assoc : pre ++ [a, b] ++ suf = pre ++ (a :: b :: suf) := by simp [List.append_assoc]
    have hv_assoc : pre ++ [b, a] ++ suf = pre ++ (b :: a :: suf) := by simp [List.append_assoc]
    have hcp_lt : ∀ m (hm : m < L),
        crossingPair (pre ++ [b, a] ++ suf) ⟨m, by simp; omega⟩ =
          crossingPair (pre ++ [a, b] ++ suf) ⟨m, by simp; omega⟩ := by
      intro m hm
      rw [crossingPair_congr hv_assoc, crossingPair_congr hu_assoc]
      exact crossingPair_prefix_eq pre (b :: a :: suf) (a :: b :: suf) m hm
    have hcp_gt : ∀ m (hm1 : L + 2 ≤ m) (hm2 : m < (pre ++ [a, b] ++ suf).length),
        crossingPair (pre ++ [b, a] ++ suf) ⟨m, by simp at hm2 ⊢; omega⟩ =
          crossingPair (pre ++ [a, b] ++ suf) ⟨m, hm2⟩ := by
      intro m hm1 hm2
      have hk : m - (L + 2) < suf.length := by simp at hm2; omega
      have hperm : wordPerm (pre ++ [b, a]) = wordPerm (pre ++ [a, b]) := by
        simp only [wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one]
        rw [transposition_comm_of_far hab]
      have hlen : (pre ++ [b, a]).length = (pre ++ [a, b]).length := by simp
      have hs := crossingPair_suffix_eq (pre ++ [b, a]) (pre ++ [a, b]) suf hlen hperm
        (m - (L + 2)) hk
      have hm_eq1 : (⟨(pre ++ [b, a]).length + (m - (L + 2)), by simp; omega⟩ :
          Fin (pre ++ [b, a] ++ suf).length) = ⟨m, by simp at hm2 ⊢; omega⟩ := by
        ext; simp [L]; omega
      have hm_eq2 : (⟨(pre ++ [a, b]).length + (m - (L + 2)), by simp; omega⟩ :
          Fin (pre ++ [a, b] ++ suf).length) = ⟨m, hm2⟩ := by
        ext; simp [L]; omega
      rwa [hm_eq1, hm_eq2] at hs
    have hcp_uL : crossingPair (pre ++ [a, b] ++ suf) ⟨L, by simp [L]⟩ =
        (wordPerm pre (strand a), wordPerm pre (strandSucc a)) := by
      have hw1 : IsSortingNetwork n (pre ++ (a :: b :: suf)) := hu_assoc ▸ hu
      rw [crossingPair_congr hu_assoc]
      exact crossingPair_at_split pre a (b :: suf) hw1
    have hcp_uL1 : crossingPair (pre ++ [a, b] ++ suf) ⟨L + 1, by simp [L]⟩ =
        (wordPerm pre (strand b), wordPerm pre (strandSucc b)) := by
      have hsplit : pre ++ [a, b] ++ suf = (pre ++ [a]) ++ (b :: suf) := by
        simp [List.append_assoc]
      have hw1 : IsSortingNetwork n ((pre ++ [a]) ++ (b :: suf)) := hsplit ▸ hu
      have hc := crossingPair_at_split (pre ++ [a]) b suf hw1
      have hta1 : transposition a (strand b) = strand b := by
        rw [transposition_eq_swap]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; have := congrArg Fin.val h; rw [val_strand, val_strand] at this; omega
        · intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
      have hta2 : transposition a (strandSucc b) = strandSucc b := by
        rw [transposition_eq_swap]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strand] at this; omega
        · intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strandSucc] at this; omega
      have hc' : crossingPair (pre ++ [a, b] ++ suf) ⟨L + 1, by simp [L]⟩ =
          (wordPerm (pre ++ [a]) (strand b), wordPerm (pre ++ [a]) (strandSucc b)) := by
        rw [crossingPair_congr hsplit,
          show (⟨L + 1, _⟩ : Fin ((pre ++ [a]) ++ (b :: suf)).length) =
            ⟨(pre ++ [a]).length, by simp⟩ from Fin.ext (by simp [L])]
        exact hc
      simpa only [wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, Equiv.Perm.mul_apply,
        hta1, hta2] using hc'
    have hnot_both_mid : ¬ (((firstCrossing hu i j hij).1 = L ∨
          (firstCrossing hu i j hij).1 = L + 1) ∧
        ((firstCrossing hu i k hik).1 = L ∨ (firstCrossing hu i k hik).1 = L + 1)) := by
      rintro ⟨h1, h2⟩
      have hne_idx : (firstCrossing hu i j hij).1 ≠ (firstCrossing hu i k hik).1 := fun h ↦ by
        have := congrArg (crossingPair (pre ++ [a, b] ++ suf)) (Fin.ext h)
        simp [hjk.ne] at this
      have hi_a : i = wordPerm pre (strand a) := by
        rcases h1 with hL | hL1
        · have hc := crossingPair_firstCrossing hu i j hij
          rw [show firstCrossing hu i j hij = ⟨L, by simp [L]⟩ from Fin.ext hL, hcp_uL] at hc
          exact (Prod.mk.inj hc).1.symm
        · have hL2 : (firstCrossing hu i k hik).1 = L := by omega
          have hc := crossingPair_firstCrossing hu i k hik
          rw [show firstCrossing hu i k hik = ⟨L, by simp [L]⟩ from Fin.ext hL2, hcp_uL] at hc
          exact (Prod.mk.inj hc).1.symm
      have hi_b : i = wordPerm pre (strand b) := by
        rcases h1 with hL | hL1
        · have hL2 : (firstCrossing hu i k hik).1 = L + 1 := by omega
          have hc := crossingPair_firstCrossing hu i k hik
          rw [show firstCrossing hu i k hik = ⟨L + 1, by simp [L]⟩ from Fin.ext hL2, hcp_uL1] at hc
          exact (Prod.mk.inj hc).1.symm
        · have hc := crossingPair_firstCrossing hu i j hij
          rw [show firstCrossing hu i j hij = ⟨L + 1, by simp [L]⟩ from Fin.ext hL1, hcp_uL1] at hc
          exact (Prod.mk.inj hc).1.symm
      have hval := congrArg Fin.val ((wordPerm pre).injective (hi_a.symm.trans hi_b))
      rw [val_strand, val_strand] at hval
      omega
    have hbounds : ∀ (p q : Fin n) (hpq : p < q),
        ((firstCrossing hu p q hpq).1 < L ↔ (firstCrossing hv p q hpq).1 < L) ∧
        (L + 2 ≤ (firstCrossing hu p q hpq).1 ↔ L + 2 ≤ (firstCrossing hv p q hpq).1) ∧
        ((firstCrossing hu p q hpq).1 < L →
          (firstCrossing hv p q hpq).1 = (firstCrossing hu p q hpq).1) ∧
        (L + 2 ≤ (firstCrossing hu p q hpq).1 →
          (firstCrossing hv p q hpq).1 = (firstCrossing hu p q hpq).1) := by
      intro p q hpq
      set ku := firstCrossing hu p q hpq
      set kv := firstCrossing hv p q hpq
      have u_lt : ku.1 < L → kv.1 = ku.1 := fun hlt ↦ by
        have hc : crossingPair (pre ++ [b, a] ++ suf) ⟨ku.1, by simp; omega⟩ = (p, q) := by
          rw [hcp_lt ku.1 hlt]; exact crossingPair_firstCrossing hu p q hpq
        exact congrArg Fin.val ((firstCrossing_eq_iff hv p q hpq _).mpr hc)
      have v_lt : kv.1 < L → ku.1 = kv.1 := fun hlt ↦ by
        have hc : crossingPair (pre ++ [a, b] ++ suf) ⟨kv.1, by simp; omega⟩ = (p, q) := by
          rw [← hcp_lt kv.1 hlt]; exact crossingPair_firstCrossing hv p q hpq
        exact congrArg Fin.val ((firstCrossing_eq_iff hu p q hpq _).mpr hc)
      have u_ge : L + 2 ≤ ku.1 → kv.1 = ku.1 := fun hge ↦ by
        have hc : crossingPair (pre ++ [b, a] ++ suf)
            ⟨ku.1, by have := ku.2; simp at this ⊢; omega⟩ = (p, q) := by
          rw [hcp_gt ku.1 hge ku.2]; exact crossingPair_firstCrossing hu p q hpq
        exact congrArg Fin.val ((firstCrossing_eq_iff hv p q hpq _).mpr hc)
      have v_ge : L + 2 ≤ kv.1 → ku.1 = kv.1 := fun hge ↦ by
        have hc : crossingPair (pre ++ [a, b] ++ suf)
            ⟨kv.1, by have := kv.2; simp at this ⊢; omega⟩ = (p, q) := by
          rw [← hcp_gt kv.1 hge (by have := kv.2; simp at this ⊢; omega)]
          exact crossingPair_firstCrossing hv p q hpq
        exact congrArg Fin.val ((firstCrossing_eq_iff hu p q hpq _).mpr hc)
      exact ⟨⟨fun h ↦ by rw [u_lt h]; exact h, fun h ↦ by rw [v_lt h]; exact h⟩,
        ⟨fun h ↦ by rw [u_ge h]; exact h, fun h ↦ by rw [v_ge h]; exact h⟩, u_lt, u_ge⟩
    rcases hbounds i j hij with ⟨hb_ij_lt, hb_ij_ge, heq_ij_lt, heq_ij_ge⟩
    rcases hbounds i k hik with ⟨hb_ik_lt, hb_ik_ge, heq_ik_lt, heq_ik_ge⟩
    simp only [Fin.lt_def]
    by_cases hij_lt : (firstCrossing hu i j hij).1 < L
    · have := heq_ij_lt hij_lt
      by_cases hik_lt : (firstCrossing hu i k hik).1 < L
      · have := heq_ik_lt hik_lt; omega
      · have : L ≤ (firstCrossing hv i k hik).1 :=
          Nat.le_of_not_lt (mt hb_ik_lt.mpr hik_lt)
        omega
    · by_cases hij_ge : L + 2 ≤ (firstCrossing hu i j hij).1
      · have := heq_ij_ge hij_ge
        by_cases hik_ge : L + 2 ≤ (firstCrossing hu i k hik).1
        · have := heq_ik_ge hik_ge; omega
        · have : (firstCrossing hv i k hik).1 < L + 2 :=
            Nat.lt_of_not_ge (mt hb_ik_ge.mpr hik_ge)
          omega
      · have hu_ij_mid : (firstCrossing hu i j hij).1 = L ∨
            (firstCrossing hu i j hij).1 = L + 1 := by omega
        have hv_ij_mid : L ≤ (firstCrossing hv i j hij).1 ∧
            (firstCrossing hv i j hij).1 < L + 2 :=
          ⟨Nat.le_of_not_lt (mt hb_ij_lt.mpr hij_lt),
           Nat.lt_of_not_ge (mt hb_ij_ge.mpr hij_ge)⟩
        have hu_ik_not_mid : ¬ ((firstCrossing hu i k hik).1 = L ∨
            (firstCrossing hu i k hik).1 = L + 1) :=
          fun h ↦ hnot_both_mid ⟨hu_ij_mid, h⟩
        by_cases hik_lt : (firstCrossing hu i k hik).1 < L
        · have := heq_ik_lt hik_lt; omega
        · have hik_ge : L + 2 ≤ (firstCrossing hu i k hik).1 := by omega
          have := heq_ik_ge hik_ge; omega

private lemma braid3_mid_crossingPairs {n : ℕ} (pre suf : List (Fin (n - 1)))
    {c0 c1 : Fin (n - 1)} (hc : (c0 : ℕ) + 1 = c1)
    (hw01 : IsSortingNetwork n (pre ++ [c0, c1, c0] ++ suf)) :
    let x := wordPerm pre (strand c0)
    let y := wordPerm pre (strand c1)
    let z := wordPerm pre (strandSucc c1)
    crossingPair (pre ++ [c0, c1, c0] ++ suf) ⟨pre.length, by simp⟩ = (x, y) ∧
    crossingPair (pre ++ [c0, c1, c0] ++ suf) ⟨pre.length + 1, by simp⟩ = (x, z) ∧
    crossingPair (pre ++ [c0, c1, c0] ++ suf) ⟨pre.length + 2, by simp⟩ = (y, z) := by
  intro x y z
  have hsc01 : strandSucc c0 = strand c1 := Fin.ext (by simp [val_strandSucc, val_strand, hc])
  have hs01 : strand c0 ≠ strand c1 := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strand] at this; omega
  have hs12 : strand c1 ≠ strandSucc c1 := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
  have hs02 : strand c0 ≠ strandSucc c1 := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
  have h0 : crossingPair (pre ++ [c0, c1, c0] ++ suf) ⟨pre.length, by simp⟩ = (x, y) := by
    have heq : pre ++ [c0, c1, c0] ++ suf = pre ++ (c0 :: c1 :: c0 :: suf) := by
      simp [List.append_assoc]
    rw [crossingPair_congr heq]
    simpa only [hsc01, x, y] using crossingPair_at_split pre c0 (c1 :: c0 :: suf) (heq ▸ hw01)
  have h1 : crossingPair (pre ++ [c0, c1, c0] ++ suf) ⟨pre.length + 1, by simp⟩ = (x, z) := by
    have heq : pre ++ [c0, c1, c0] ++ suf = (pre ++ [c0]) ++ (c1 :: c0 :: suf) := by
      simp [List.append_assoc]
    have hc1 := crossingPair_at_split (pre ++ [c0]) c1 (c0 :: suf) (heq ▸ hw01)
    have hc1' : crossingPair (pre ++ [c0, c1, c0] ++ suf) ⟨pre.length + 1, by simp⟩ =
        (wordPerm (pre ++ [c0]) (strand c1), wordPerm (pre ++ [c0]) (strandSucc c1)) := by
      rw [crossingPair_congr heq,
        show (⟨pre.length + 1, _⟩ : Fin ((pre ++ [c0]) ++ (c1 :: c0 :: suf)).length) =
          ⟨(pre ++ [c0]).length, by simp⟩ from Fin.ext (by simp)]
      exact hc1
    rw [hc1', wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, transposition_eq_swap, hsc01, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hs02.symm hs12.symm]
  have h2 : crossingPair (pre ++ [c0, c1, c0] ++ suf) ⟨pre.length + 2, by simp⟩ = (y, z) := by
    have heq : pre ++ [c0, c1, c0] ++ suf = (pre ++ [c0, c1]) ++ (c0 :: suf) := by
      simp [List.append_assoc]
    have hc2 := crossingPair_at_split (pre ++ [c0, c1]) c0 suf (heq ▸ hw01)
    have hc2' : crossingPair (pre ++ [c0, c1, c0] ++ suf) ⟨pre.length + 2, by simp⟩ =
        (wordPerm (pre ++ [c0, c1]) (strand c0), wordPerm (pre ++ [c0, c1]) (strandSucc c0)) := by
      rw [crossingPair_congr heq,
        show (⟨pre.length + 2, _⟩ : Fin ((pre ++ [c0, c1]) ++ (c0 :: suf)).length) =
          ⟨(pre ++ [c0, c1]).length, by simp⟩ from Fin.ext (by simp)]
      exact hc2
    rw [hc2', wordPerm_append, wordPerm_cons, wordPerm_cons, wordPerm_nil, mul_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      transposition_eq_swap, transposition_eq_swap, hsc01,
      Equiv.swap_apply_of_ne_of_ne hs01 hs02, Equiv.swap_apply_left,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hs02.symm hs12.symm]
  exact ⟨h0, h1, h2⟩

private lemma braid3_mid_crossingPairs_rev {n : ℕ} (pre suf : List (Fin (n - 1)))
    {c0 c1 : Fin (n - 1)} (hc : (c0 : ℕ) + 1 = c1)
    (hw10 : IsSortingNetwork n (pre ++ [c1, c0, c1] ++ suf)) :
    let x := wordPerm pre (strand c0)
    let y := wordPerm pre (strand c1)
    let z := wordPerm pre (strandSucc c1)
    crossingPair (pre ++ [c1, c0, c1] ++ suf) ⟨pre.length, by simp⟩ = (y, z) ∧
    crossingPair (pre ++ [c1, c0, c1] ++ suf) ⟨pre.length + 1, by simp⟩ = (x, z) ∧
    crossingPair (pre ++ [c1, c0, c1] ++ suf) ⟨pre.length + 2, by simp⟩ = (x, y) := by
  intro x y z
  have hsc01 : strandSucc c0 = strand c1 := Fin.ext (by simp [val_strandSucc, val_strand, hc])
  have hs01 : strand c0 ≠ strand c1 := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strand] at this; omega
  have hs12 : strand c1 ≠ strandSucc c1 := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
  have hs02 : strand c0 ≠ strandSucc c1 := by
    intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
  have h0 : crossingPair (pre ++ [c1, c0, c1] ++ suf) ⟨pre.length, by simp⟩ = (y, z) := by
    have heq : pre ++ [c1, c0, c1] ++ suf = pre ++ (c1 :: c0 :: c1 :: suf) := by
      simp [List.append_assoc]
    rw [crossingPair_congr heq]
    simpa only [y, z] using crossingPair_at_split pre c1 (c0 :: c1 :: suf) (heq ▸ hw10)
  have h1 : crossingPair (pre ++ [c1, c0, c1] ++ suf) ⟨pre.length + 1, by simp⟩ = (x, z) := by
    have heq : pre ++ [c1, c0, c1] ++ suf = (pre ++ [c1]) ++ (c0 :: c1 :: suf) := by
      simp [List.append_assoc]
    have hc1 := crossingPair_at_split (pre ++ [c1]) c0 (c1 :: suf) (heq ▸ hw10)
    have hc1' : crossingPair (pre ++ [c1, c0, c1] ++ suf) ⟨pre.length + 1, by simp⟩ =
        (wordPerm (pre ++ [c1]) (strand c0), wordPerm (pre ++ [c1]) (strandSucc c0)) := by
      rw [crossingPair_congr heq,
        show (⟨pre.length + 1, _⟩ : Fin ((pre ++ [c1]) ++ (c0 :: c1 :: suf)).length) =
          ⟨(pre ++ [c1]).length, by simp⟩ from Fin.ext (by simp)]
      exact hc1
    rw [hc1', wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, transposition_eq_swap, hsc01,
      Equiv.swap_apply_of_ne_of_ne hs01 hs02, Equiv.swap_apply_left]
  have h2 : crossingPair (pre ++ [c1, c0, c1] ++ suf) ⟨pre.length + 2, by simp⟩ = (x, y) := by
    have heq : pre ++ [c1, c0, c1] ++ suf = (pre ++ [c1, c0]) ++ (c1 :: suf) := by
      simp [List.append_assoc]
    have hc2 := crossingPair_at_split (pre ++ [c1, c0]) c1 suf (heq ▸ hw10)
    have hc2' : crossingPair (pre ++ [c1, c0, c1] ++ suf) ⟨pre.length + 2, by simp⟩ =
        (wordPerm (pre ++ [c1, c0]) (strand c1), wordPerm (pre ++ [c1, c0]) (strandSucc c1)) := by
      rw [crossingPair_congr heq,
        show (⟨pre.length + 2, _⟩ : Fin ((pre ++ [c1, c0]) ++ (c1 :: suf)).length) =
          ⟨(pre ++ [c1, c0]).length, by simp⟩ from Fin.ext (by simp)]
      exact hc2
    rw [hc2', wordPerm_append, wordPerm_cons, wordPerm_cons, wordPerm_nil, mul_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      transposition_eq_swap, transposition_eq_swap, hsc01,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hs01 hs02,
      Equiv.swap_apply_of_ne_of_ne hs02.symm hs12.symm, Equiv.swap_apply_right]
  exact ⟨h0, h1, h2⟩

/-- Under a single `m = 3` braid move `pre ++ [a, b, a] ++ suf ↦ pre ++ [b, a, b] ++ suf`
(`|a - b| = 1`), there is a unique ordered triple `t₀` whose crossing order flips:
`diffTriples hu hw = symmDiff {t₀} (diffTriples hv hw)`. -/
theorem exists_unique_flip_of_braidMove3 {n : ℕ} (pre suf : List (Fin (n - 1)))
    {a b : Fin (n - 1)} (hadj : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a)
    (hu : IsSortingNetwork n (pre ++ [a, b, a] ++ suf))
    (hv : IsSortingNetwork n (pre ++ [b, a, b] ++ suf)) :
    ∃ t₀ : OrderedTriple n,
      diffTriples hu hv = {t₀} ∧
      ∀ {w : List (Fin (n - 1))} (hw : IsSortingNetwork n w),
        diffTriples hu hw = symmDiff {t₀} (diffTriples hv hw) := by
  set L := pre.length
  have ha2 := a.2; have hb2 := b.2
  set c0 : Fin (n - 1) := ⟨min (a : ℕ) b, by omega⟩
  set c1 : Fin (n - 1) := ⟨c0.1 + 1, by dsimp only [c0]; omega⟩
  have hc01 : (c0 : ℕ) + 1 = c1 := rfl
  have hab_cases : (a = c0 ∧ b = c1) ∨ (a = c1 ∧ b = c0) := by
    rcases hadj with h1 | h2
    · left; exact ⟨Fin.ext (by dsimp [c0]; omega), Fin.ext (by dsimp [c1, c0]; omega)⟩
    · right; exact ⟨Fin.ext (by dsimp [c1, c0]; omega), Fin.ext (by dsimp [c0]; omega)⟩
  clear_value c0 c1
  set x := wordPerm pre (strand c0)
  set y := wordPerm pre (strand c1)
  set z := wordPerm pre (strandSucc c1)
  have hmid_pairs :
      ((crossingPair (pre ++ [a, b, a] ++ suf) ⟨L, by simp [L]⟩ = (x, y) ∧
        crossingPair (pre ++ [a, b, a] ++ suf) ⟨L + 1, by simp [L]⟩ = (x, z) ∧
        crossingPair (pre ++ [a, b, a] ++ suf) ⟨L + 2, by simp [L]⟩ = (y, z)) ∧
       (crossingPair (pre ++ [b, a, b] ++ suf) ⟨L, by simp [L]⟩ = (y, z) ∧
        crossingPair (pre ++ [b, a, b] ++ suf) ⟨L + 1, by simp [L]⟩ = (x, z) ∧
        crossingPair (pre ++ [b, a, b] ++ suf) ⟨L + 2, by simp [L]⟩ = (x, y))) ∧
        (x < y ∧ y < z) ∨
      ((crossingPair (pre ++ [a, b, a] ++ suf) ⟨L, by simp [L]⟩ = (y, z) ∧
        crossingPair (pre ++ [a, b, a] ++ suf) ⟨L + 1, by simp [L]⟩ = (x, z) ∧
        crossingPair (pre ++ [a, b, a] ++ suf) ⟨L + 2, by simp [L]⟩ = (x, y)) ∧
       (crossingPair (pre ++ [b, a, b] ++ suf) ⟨L, by simp [L]⟩ = (x, y) ∧
        crossingPair (pre ++ [b, a, b] ++ suf) ⟨L + 1, by simp [L]⟩ = (x, z) ∧
        crossingPair (pre ++ [b, a, b] ++ suf) ⟨L + 2, by simp [L]⟩ = (y, z))) ∧
        (x < y ∧ y < z) := by
    rcases hab_cases with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · subst ha0; subst hb1
      have m1 := braid3_mid_crossingPairs pre suf hc01 hu
      have m2 := braid3_mid_crossingPairs_rev pre suf hc01 hv
      have hxy : x < y := by
        have hlt := crossingPair_lt (pre ++ [a, b, a] ++ suf) ⟨L, by simp [L]⟩
        rw [m1.1] at hlt; exact hlt
      have hyz : y < z := by
        have hlt := crossingPair_lt (pre ++ [b, a, b] ++ suf) ⟨L, by simp [L]⟩
        rw [m2.1] at hlt; exact hlt
      exact Or.inl ⟨⟨m1, m2⟩, hxy, hyz⟩
    · subst ha1; subst hb0
      have m1 := braid3_mid_crossingPairs_rev pre suf hc01 hu
      have m2 := braid3_mid_crossingPairs pre suf hc01 hv
      have hxy : x < y := by
        have hlt := crossingPair_lt (pre ++ [b, a, b] ++ suf) ⟨L, by simp [L]⟩
        rw [m2.1] at hlt; exact hlt
      have hyz : y < z := by
        have hlt := crossingPair_lt (pre ++ [a, b, a] ++ suf) ⟨L, by simp [L]⟩
        rw [m1.1] at hlt; exact hlt
      exact Or.inr ⟨⟨m1, m2⟩, hxy, hyz⟩
  have hxy : x < y := by rcases hmid_pairs with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
  have hyz : y < z := by rcases hmid_pairs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
  have hxz : x < z := hxy.trans hyz
  let t₀ : OrderedTriple n := ⟨(x, y, z), ⟨hxy, hyz⟩⟩
  have hbu : pre ++ [b, a, b] ++ suf = pre ++ (b :: a :: b :: suf) := by simp [List.append_assoc]
  have hau : pre ++ [a, b, a] ++ suf = pre ++ (a :: b :: a :: suf) := by simp [List.append_assoc]
  have hcp_lt : ∀ m (hm : m < L),
      crossingPair (pre ++ [b, a, b] ++ suf) ⟨m, by simp; omega⟩ =
        crossingPair (pre ++ [a, b, a] ++ suf) ⟨m, by simp; omega⟩ := fun m hm ↦ by
    rw [crossingPair_congr hbu, crossingPair_congr hau]
    exact crossingPair_prefix_eq pre (b :: a :: b :: suf) (a :: b :: a :: suf) m hm
  have hcp_gt : ∀ m (hm1 : L + 3 ≤ m) (hm2 : m < (pre ++ [a, b, a] ++ suf).length),
      crossingPair (pre ++ [b, a, b] ++ suf) ⟨m, by simp at hm2 ⊢; omega⟩ =
        crossingPair (pre ++ [a, b, a] ++ suf) ⟨m, hm2⟩ := fun m hm1 hm2 ↦ by
    have hk : m - (L + 3) < suf.length := by simp at hm2; omega
    have hperm : wordPerm (pre ++ [b, a, b]) = wordPerm (pre ++ [a, b, a]) := by
      simp only [wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one]
      rw [← mul_assoc (transposition b), ← mul_assoc (transposition a),
        transposition_braid_of_adj hadj]
    have hlen : (pre ++ [b, a, b]).length = (pre ++ [a, b, a]).length := by simp
    have hs := crossingPair_suffix_eq (pre ++ [b, a, b]) (pre ++ [a, b, a]) suf hlen hperm
      (m - (L + 3)) hk
    have hm_eq1 : (⟨(pre ++ [b, a, b]).length + (m - (L + 3)), by simp; omega⟩ :
        Fin (pre ++ [b, a, b] ++ suf).length) = ⟨m, by simp at hm2 ⊢; omega⟩ := by
      ext; simp [L]; omega
    have hm_eq2 : (⟨(pre ++ [a, b, a]).length + (m - (L + 3)), by simp; omega⟩ :
        Fin (pre ++ [a, b, a] ++ suf).length) = ⟨m, hm2⟩ := by
      ext; simp [L]; omega
    rwa [hm_eq1, hm_eq2] at hs
  have hflip_iff : ∀ t : OrderedTriple n,
      ((firstCrossing hu t.1.1 t.1.2.1 t.2.1 <
          firstCrossing hu t.1.1 t.1.2.2 (t.2.1.trans t.2.2)) ↔
        ¬ (firstCrossing hv t.1.1 t.1.2.1 t.2.1 <
          firstCrossing hv t.1.1 t.1.2.2 (t.2.1.trans t.2.2))) ↔ t = t₀ := by
    intro ⟨⟨i, j, k⟩, ⟨hij, hjk⟩⟩
    have hik := hij.trans hjk
    dsimp only
    by_cases ht : (⟨(i, j, k), ⟨hij, hjk⟩⟩ : OrderedTriple n) = t₀
    · have hij_eq : i = x ∧ j = y ∧ k = z := by
        have hv0 := congrArg Subtype.val ht; simpa [t₀] using hv0
      rcases hij_eq with ⟨rfl, rfl, rfl⟩
      simp only [ht, iff_true]
      rcases hmid_pairs with ⟨⟨⟨hu0, hu1, _⟩, ⟨_, hv1, hv2⟩⟩, _⟩ |
        ⟨⟨⟨_, hu1, hu2⟩, ⟨hv0, hv1, _⟩⟩, _⟩
      · have fu1 := (firstCrossing_eq_iff hu x y hxy ⟨L, by simp [L]⟩).mpr hu0
        have fu2 := (firstCrossing_eq_iff hu x z hxz ⟨L + 1, by simp [L]⟩).mpr hu1
        have fv1 := (firstCrossing_eq_iff hv x y hxy ⟨L + 2, by simp [L]⟩).mpr hv2
        have fv2 := (firstCrossing_eq_iff hv x z hxz ⟨L + 1, by simp [L]⟩).mpr hv1
        simp only [fu1, fu2, fv1, fv2, Fin.lt_def]; omega
      · have fu1 := (firstCrossing_eq_iff hu x y hxy ⟨L + 2, by simp [L]⟩).mpr hu2
        have fu2 := (firstCrossing_eq_iff hu x z hxz ⟨L + 1, by simp [L]⟩).mpr hu1
        have fv1 := (firstCrossing_eq_iff hv x y hxy ⟨L, by simp [L]⟩).mpr hv0
        have fv2 := (firstCrossing_eq_iff hv x z hxz ⟨L + 1, by simp [L]⟩).mpr hv1
        simp only [fu1, fu2, fv1, fv2, Fin.lt_def]; omega
    · simp only [ht, iff_false, not_iff, not_iff_not]
      have hnot_both_mid : ¬ ((L ≤ (firstCrossing hu i j hij).1 ∧
            (firstCrossing hu i j hij).1 < L + 3) ∧
          (L ≤ (firstCrossing hu i k hik).1 ∧
            (firstCrossing hu i k hik).1 < L + 3)) := by
        rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        have hmem_xyz : ∀ m (hm1 : L ≤ m) (hm2 : m < L + 3),
            let pq := crossingPair (pre ++ [a, b, a] ++ suf) ⟨m, by simp; omega⟩
            pq = (x, y) ∨ pq = (x, z) ∨ pq = (y, z) := by
          intro m hm1 hm2
          have hcases : m = L ∨ m = L + 1 ∨ m = L + 2 := by omega
          rcases hmid_pairs with ⟨⟨⟨hu0, hu1, hu2⟩, _⟩, _⟩ | ⟨⟨⟨hu0, hu1, hu2⟩, _⟩, _⟩ <;>
            rcases hcases with rfl | rfl | rfl <;>
            simp [hu0, hu1, hu2]
        have hc1 := hmem_xyz (firstCrossing hu i j hij).1 h1a h1b
        have hc2 := hmem_xyz (firstCrossing hu i k hik).1 h2a h2b
        dsimp only at hc1 hc2
        rw [crossingPair_firstCrossing] at hc1 hc2
        have hij_n : (i : ℕ) < j := hij
        have hjk_n : (j : ℕ) < k := hjk
        have hxy_n : (x : ℕ) < y := hxy
        have hyz_n : (y : ℕ) < z := hyz
        rcases hc1 with h1 | h1 | h1 <;> rcases hc2 with h2 | h2 | h2
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨_, rfl⟩; omega
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨_, rfl⟩
          exact ht rfl
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨heq, _⟩
          exact absurd heq hxy.ne
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨_, rfl⟩; omega
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨_, rfl⟩; omega
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨heq, _⟩
          exact absurd heq hxy.ne
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨heq, _⟩
          exact absurd heq.symm hxy.ne
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨heq, _⟩
          exact absurd heq.symm hxy.ne
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨_, rfl⟩; omega
      have hbounds : ∀ (p q : Fin n) (hpq : p < q),
          ((firstCrossing hu p q hpq).1 < L ↔ (firstCrossing hv p q hpq).1 < L) ∧
          (L + 3 ≤ (firstCrossing hu p q hpq).1 ↔ L + 3 ≤ (firstCrossing hv p q hpq).1) ∧
          ((firstCrossing hu p q hpq).1 < L →
            (firstCrossing hv p q hpq).1 = (firstCrossing hu p q hpq).1) ∧
          (L + 3 ≤ (firstCrossing hu p q hpq).1 →
            (firstCrossing hv p q hpq).1 = (firstCrossing hu p q hpq).1) := by
        intro p q hpq
        set ku := firstCrossing hu p q hpq
        set kv := firstCrossing hv p q hpq
        have u_lt : ku.1 < L → kv.1 = ku.1 := fun hlt ↦ by
          have hc : crossingPair (pre ++ [b, a, b] ++ suf) ⟨ku.1, by simp; omega⟩ = (p, q) := by
            rw [hcp_lt ku.1 hlt]; exact crossingPair_firstCrossing hu p q hpq
          exact congrArg Fin.val ((firstCrossing_eq_iff hv p q hpq _).mpr hc)
        have v_lt : kv.1 < L → ku.1 = kv.1 := fun hlt ↦ by
          have hc : crossingPair (pre ++ [a, b, a] ++ suf) ⟨kv.1, by simp; omega⟩ = (p, q) := by
            rw [← hcp_lt kv.1 hlt]; exact crossingPair_firstCrossing hv p q hpq
          exact congrArg Fin.val ((firstCrossing_eq_iff hu p q hpq _).mpr hc)
        have u_ge : L + 3 ≤ ku.1 → kv.1 = ku.1 := fun hge ↦ by
          have hc : crossingPair (pre ++ [b, a, b] ++ suf)
              ⟨ku.1, by have := ku.2; simp at this ⊢; omega⟩ = (p, q) := by
            rw [hcp_gt ku.1 hge ku.2]; exact crossingPair_firstCrossing hu p q hpq
          exact congrArg Fin.val ((firstCrossing_eq_iff hv p q hpq _).mpr hc)
        have v_ge : L + 3 ≤ kv.1 → ku.1 = kv.1 := fun hge ↦ by
          have hc : crossingPair (pre ++ [a, b, a] ++ suf)
              ⟨kv.1, by have := kv.2; simp at this ⊢; omega⟩ = (p, q) := by
            rw [← hcp_gt kv.1 hge (by have := kv.2; simp at this ⊢; omega)]
            exact crossingPair_firstCrossing hv p q hpq
          exact congrArg Fin.val ((firstCrossing_eq_iff hu p q hpq _).mpr hc)
        exact ⟨⟨fun h ↦ by rw [u_lt h]; exact h, fun h ↦ by rw [v_lt h]; exact h⟩,
          ⟨fun h ↦ by rw [u_ge h]; exact h, fun h ↦ by rw [v_ge h]; exact h⟩, u_lt, u_ge⟩
      rcases hbounds i j hij with ⟨hb_ij_lt, hb_ij_ge, heq_ij_lt, heq_ij_ge⟩
      rcases hbounds i k hik with ⟨hb_ik_lt, hb_ik_ge, heq_ik_lt, heq_ik_ge⟩
      simp only [Fin.lt_def]
      by_cases hij_lt : (firstCrossing hu i j hij).1 < L
      · have := heq_ij_lt hij_lt
        by_cases hik_lt : (firstCrossing hu i k hik).1 < L
        · have := heq_ik_lt hik_lt; omega
        · have : L ≤ (firstCrossing hv i k hik).1 :=
            Nat.le_of_not_lt (mt hb_ik_lt.mpr hik_lt)
          omega
      · by_cases hij_ge : L + 3 ≤ (firstCrossing hu i j hij).1
        · have := heq_ij_ge hij_ge
          by_cases hik_ge : L + 3 ≤ (firstCrossing hu i k hik).1
          · have := heq_ik_ge hik_ge; omega
          · have : (firstCrossing hv i k hik).1 < L + 3 :=
              Nat.lt_of_not_ge (mt hb_ik_ge.mpr hik_ge)
            omega
        · have hu_ij_mid : L ≤ (firstCrossing hu i j hij).1 ∧
              (firstCrossing hu i j hij).1 < L + 3 := ⟨by omega, by omega⟩
          have hv_ij_mid : L ≤ (firstCrossing hv i j hij).1 ∧
              (firstCrossing hv i j hij).1 < L + 3 :=
            ⟨Nat.le_of_not_lt (mt hb_ij_lt.mpr hij_lt),
             Nat.lt_of_not_ge (mt hb_ij_ge.mpr hij_ge)⟩
          have hu_ik_not_mid : ¬ (L ≤ (firstCrossing hu i k hik).1 ∧
              (firstCrossing hu i k hik).1 < L + 3) :=
            fun h ↦ hnot_both_mid ⟨hu_ij_mid, h⟩
          by_cases hik_lt : (firstCrossing hu i k hik).1 < L
          · have := heq_ik_lt hik_lt; omega
          · have hik_ge : L + 3 ≤ (firstCrossing hu i k hik).1 := by omega
            have := heq_ik_ge hik_ge; omega
  refine ⟨t₀, ?_, ?_⟩
  · ext t
    rw [mem_diffTriples_iff, Finset.mem_singleton]
    exact hflip_iff t
  · intro w hw
    ext t
    rw [Finset.mem_symmDiff, Finset.mem_singleton, mem_diffTriples_iff, mem_diffTriples_iff]
    have hf := hflip_iff t
    by_cases heq : t = t₀
    · have hprop : ∀ P Q R : Prop, (P ↔ ¬ Q) → ((P ↔ ¬ R) ↔ ((t = t₀ ∧ ¬ (Q ↔ ¬ R)) ∨
          (Q ↔ ¬ R) ∧ t ≠ t₀)) := by
        intro P Q R hpq
        by_cases p : P <;> by_cases q : Q <;> by_cases r : R <;> simp_all
      exact hprop _ _ _ (hf.mpr heq)
    · have hf' : (firstCrossing hu t.1.1 t.1.2.1 t.2.1 <
          firstCrossing hu t.1.1 t.1.2.2 (t.2.1.trans t.2.2)) ↔
        (firstCrossing hv t.1.1 t.1.2.1 t.2.1 <
          firstCrossing hv t.1.1 t.1.2.2 (t.2.1.trans t.2.2)) :=
        not_iff_not.mp (by simpa only [heq, iff_false, not_iff] using hf)
      simp only [heq, false_and, not_false_eq_true, and_true, false_or, hf']

private lemma coxeterMatrixA_val_eq {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    ((a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) ∧ CoxeterMatrix.A m a b = 3 ∨
      ((a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a) ∧ CoxeterMatrix.A m a b = 2 := by
  have hne : (a : ℕ) ≠ b := Fin.val_ne_of_ne hab
  by_cases hadj : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a
  · left
    refine ⟨hadj, ?_⟩
    simp only [CoxeterMatrix.A, Matrix.of_apply, hab, ↓reduceIte]
    split_ifs <;> omega
  · right
    have hdiff : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a := by omega
    refine ⟨hdiff, ?_⟩
    simp only [CoxeterMatrix.A, Matrix.of_apply, hab, ↓reduceIte]
    split_ifs <;> omega

private lemma leftBraidWord_triple_of_M_eq_three {n : ℕ} {i j : Fin (n - 1)}
    (hij : i ≠ j) (hM3 : CoxeterMatrix.A (n - 1) i j = 3) :
    CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) i j = [i, j, i] ∧
      CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) j i = [j, i, j] := by
  have hM3' : CoxeterMatrix.A (n - 1) j i = 3 := by
    rcases coxeterMatrixA_val_eq hij.symm with ⟨_, h⟩ | ⟨_, _⟩
    · exact h
    · rcases coxeterMatrixA_val_eq hij with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine ⟨?_, ?_⟩
  · rw [CoxeterSystem.leftBraidWord_def, hM3,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]
  · rw [CoxeterSystem.leftBraidWord_def, hM3',
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]

private lemma leftBraidWord_pair_of_M_eq_two {n : ℕ} {i j : Fin (n - 1)}
    (hij : i ≠ j) (hM2 : CoxeterMatrix.A (n - 1) i j = 2) :
    CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) i j = [i, j] ∧
      CoxeterSystem.leftBraidWord (CoxeterMatrix.A (n - 1)) j i = [j, i] := by
  have hM2' : CoxeterMatrix.A (n - 1) j i = 2 := by
    rcases coxeterMatrixA_val_eq hij.symm with ⟨_, _⟩ | ⟨_, h⟩
    · rcases coxeterMatrixA_val_eq hij with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · exact h
  refine ⟨?_, ?_⟩
  · rw [CoxeterSystem.leftBraidWord_def, hM2,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_zero]
  · rw [CoxeterSystem.leftBraidWord_def, hM2',
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_zero]

/-- Along any walk `p` in `reducedWordGraph Fin.revPerm`, `(diffTriples hu hv).card` never exceeds
`braidMoveCount p`. -/
theorem card_diffTriples_le_braidMoveCount {n : ℕ}
    {u v : (permCoxeterSystem n).ReducedWord (Fin.revPerm : Equiv.Perm (Fin n))}
    (p : ((permCoxeterSystem n).reducedWordGraph (Fin.revPerm : Equiv.Perm (Fin n))).Walk u v) :
    (diffTriples ((isSortingNetwork_iff_isReduced u.1).mpr u.2)
      ((isSortingNetwork_iff_isReduced v.1).mpr v.2)).card ≤ braidMoveCount p := by
  induction p with
  | nil => simp [diffTriples_self]
  | @cons a b c hadj rest ih =>
    rw [braidMoveCount_cons]
    have ha : IsSortingNetwork n a.1 := (isSortingNetwork_iff_isReduced a.1).mpr a.2
    have hb : IsSortingNetwork n b.1 := (isSortingNetwork_iff_isReduced b.1).mpr b.2
    have hc : IsSortingNetwork n c.1 := (isSortingNetwork_iff_isReduced c.1).mpr c.2
    rw [CoxeterSystem.reducedWordGraph_adj_iff] at hadj
    rcases hadj with ⟨m, hm⟩
    rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt] at hm
    rcases hm with ⟨i, j, hM, hmove⟩
    have hmove' := hmove
    rw [CoxeterSystem.isBraidMoveAt_iff] at hmove'
    rcases hmove' with ⟨pre, suf, hij, _, ha_eq, hb_eq⟩
    rcases coxeterMatrixA_val_eq hij with ⟨hadj_ij, hM3⟩ | ⟨hdiff_ij, hM2⟩
    · have hlen3 : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 3 a.1 b.1 := by
        rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt]
        exact ⟨i, j, hM3, hmove⟩
      simp only [hlen3, ↓reduceIte]
      rcases leftBraidWord_triple_of_M_eq_three hij hM3 with ⟨hl1, hl2⟩
      rw [hl1] at ha_eq; rw [hl2] at hb_eq
      have ha' : IsSortingNetwork n (pre ++ [i, j, i] ++ suf) := ha_eq ▸ ha
      have hb' : IsSortingNetwork n (pre ++ [j, i, j] ++ suf) := hb_eq ▸ hb
      rcases exists_unique_flip_of_braidMove3 pre suf hadj_ij ha' hb' with ⟨t₀, _, hsymm⟩
      have heq_a : diffTriples ha hc = diffTriples ha' hc := by
        rcases a with ⟨aw, har⟩; dsimp only at ha_eq ha ha'; subst ha_eq; rfl
      have heq_b : diffTriples hb hc = diffTriples hb' hc := by
        rcases b with ⟨bw, hbr⟩; dsimp only at hb_eq hb hb'; subst hb_eq; rfl
      rw [heq_a, hsymm hc, ← heq_b]
      have hcard_le : (symmDiff {t₀} (diffTriples hb hc)).card ≤
          ({t₀} : Finset (OrderedTriple n)).card + (diffTriples hb hc).card :=
        (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)
      rw [Finset.card_singleton] at hcard_le
      omega
    · rcases leftBraidWord_pair_of_M_eq_two hij hM2 with ⟨hl1, hl2⟩
      rw [hl1] at ha_eq; rw [hl2] at hb_eq
      have hcomm : IsCommutationStep a.1 b.1 := by
        rw [ha_eq, hb_eq]; exact IsCommutationStep.swap pre suf i j hdiff_ij
      have hnot3 : ¬ CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 3 a.1 b.1 := by
        intro h3
        rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt] at h3
        rcases h3 with ⟨x, y, hxy3, hm3⟩
        rw [CoxeterSystem.isBraidMoveAt_iff] at hm3
        rcases hm3 with ⟨p2, s2, hxy_ne, _, ha2, hb2⟩
        rcases coxeterMatrixA_val_eq hxy_ne with ⟨hadj_xy, _⟩ | ⟨_, _⟩
        · rcases leftBraidWord_triple_of_M_eq_three hxy_ne hxy3 with ⟨hl_xy, hl_yx⟩
          rw [hl_xy] at ha2; rw [hl_yx] at hb2
          -- On an m=3 move diffTriples ha hb has card 1; on an m=2 move diffTriples ha hb = ∅!
          have ha'' : IsSortingNetwork n (p2 ++ [x, y, x] ++ s2) := ha2 ▸ ha
          have hb'' : IsSortingNetwork n (p2 ++ [y, x, y] ++ s2) := hb2 ▸ hb
          rcases exists_unique_flip_of_braidMove3 p2 s2 hadj_xy ha'' hb'' with ⟨t₀, ht₀, _⟩
          have heq1 : diffTriples ha'' hb'' = diffTriples ha hb := by
            rcases a with ⟨aw, _⟩; rcases b with ⟨bw, _⟩
            dsimp only at ha2 hb2 ha hb ha'' hb''; subst ha2; subst hb2; rfl
          have heq0 : diffTriples ha hb = ∅ := by
            rw [diffTriples_eq_of_isCommutationStep ha hb hb hcomm, diffTriples_self]
          rw [heq1, heq0] at ht₀
          exact Finset.singleton_ne_empty t₀ ht₀.symm
        · omega
      simp only [hnot3, ↓reduceIte, zero_add]
      rw [diffTriples_eq_of_isCommutationStep ha hb hc hcomm]
      exact ih

/-- **General lower bound on minimal braid-move distance**: for any `S, U ∈ sort(n)`,
`(diffTriples hS hU).card ≤ braidMoveDistance hS hU`. -/
theorem card_diffTriples_le_braidMoveDistance {n : ℕ} {S U : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (hU : IsSortingNetwork n U) :
    (diffTriples hS hU).card ≤ braidMoveDistance hS hU := by
  rw [braidMoveDistance_def]
  rcases (CoxeterSystem.connected_reducedWordGraph (permCoxeterSystem n)
    (Fin.revPerm : Equiv.Perm (Fin n))) hS.toReducedWord hU.toReducedWord with ⟨p₀⟩
  refine le_csInf ⟨braidMoveCount p₀, p₀, rfl⟩ ?_
  rintro k ⟨p, rfl⟩
  exact card_diffTriples_le_braidMoveCount p

/-- A walk `p` with `braidMoveCount p = 0` yields `IsCommutationEquiv u.1 v.1`. -/
theorem isCommutationEquiv_of_braidMoveCount_eq_zero {n : ℕ}
    {u v : (permCoxeterSystem n).ReducedWord (Fin.revPerm : Equiv.Perm (Fin n))}
    {p : ((permCoxeterSystem n).reducedWordGraph (Fin.revPerm : Equiv.Perm (Fin n))).Walk u v}
    (hp : braidMoveCount p = 0) :
    IsCommutationEquiv u.1 v.1 := by
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c hadj rest ih =>
    rw [braidMoveCount_cons] at hp
    have hnot3 : ¬ CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 3 a.1 b.1 := by
      intro h3; simp [h3] at hp
    simp only [hnot3, ↓reduceIte, zero_add] at hp
    rw [CoxeterSystem.reducedWordGraph_adj_iff] at hadj
    rcases hadj with ⟨m, hm⟩
    rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt] at hm
    rcases hm with ⟨i, j, hM, hmove⟩
    have hmove' := hmove
    rw [CoxeterSystem.isBraidMoveAt_iff] at hmove'
    rcases hmove' with ⟨pre, suf, hij, _, ha_eq, hb_eq⟩
    rcases coxeterMatrixA_val_eq hij with ⟨_, hM3⟩ | ⟨hdiff_ij, hM2⟩
    · exfalso; apply hnot3
      rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt]
      exact ⟨i, j, hM3, hmove⟩
    · rcases leftBraidWord_pair_of_M_eq_two hij hM2 with ⟨hl1, hl2⟩
      rw [hl1] at ha_eq; rw [hl2] at hb_eq
      have hstep : IsCommutationStep a.1 b.1 := by
        rw [ha_eq, hb_eq]; exact IsCommutationStep.swap pre suf i j hdiff_ij
      exact Relation.ReflTransGen.head hstep (ih hp)

/-- Signed braid words agree across any commutation equivalence when pair signs agree. -/
theorem signedBraidWord_eq_of_isCommutationEquiv {n : ℕ} {S U : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (hU : IsSortingNetwork n U)
    (hcomm : IsCommutationEquiv S U)
    (σS : Fin S.length → Sign) (σU : Fin U.length → Sign)
    (hsig : ∀ p q (hpq : p < q),
      σU (firstCrossing hU p q hpq) = σS (firstCrossing hS p q hpq)) :
    signedBraidWord S σS = signedBraidWord U σU := by
  rcases exists_commutation_perm hcomm with ⟨e, _, hbraid, hcp⟩
  rw [hbraid σS]
  congr 1
  ext k
  have hlt := crossingPair_lt U k
  set p := (crossingPair U k).1
  set q := (crossingPair U k).2
  have hfcU : firstCrossing hU p q hlt = k := (firstCrossing_eq_iff hU p q hlt k).mpr rfl
  have hfcS : firstCrossing hS p q hlt = e k :=
    (firstCrossing_eq_iff hS p q hlt (e k)).mpr (hcp k).symm
  rw [Function.comp_apply, ← hfcS, ← hsig p q hlt, hfcU]

/-- **Sharp General-`n` Repair of Theorem 2 at `⟨S, T^*⟩ = 0` (Section 4.3)**:
whenever `braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT) = 0`, every unlinked
sorting loop braid on `S ++ T` is trivial (`g = 1`), so the count of nontrivial unlinked
signatures (`milnorThreeWeight g ≠ 0` or `g ≠ 1`) is `0`. -/
theorem card_unlinked_nontrivial_of_braidMoveDistance_conjugate_eq_zero {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (hdist : braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT) = 0) :
    (∀ σ : Fin (S ++ T).length → Sign,
      IsUnlinked (sortingLoopBraid S hS T hT σ) → sortingLoopBraid S hS T hT σ = 1) ∧
    (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
      IsUnlinked (sortingLoopBraid S hS T hT σ) ∧
        milnorThreeWeight (sortingLoopBraid S hS T hT σ) ≠ 0).card = 0 ∧
    (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
      IsUnlinked (sortingLoopBraid S hS T hT σ) ∧
        sortingLoopBraid S hS T hT σ ≠ 1).card = 0 := by
  let hU := isSortingNetwork_conjugateNetwork hT
  have hne : ({k : ℕ | ∃ p : ((permCoxeterSystem n).reducedWordGraph
      (Fin.revPerm : Equiv.Perm (Fin n))).Walk hS.toReducedWord hU.toReducedWord,
        braidMoveCount p = k}).Nonempty := by
    rcases (CoxeterSystem.connected_reducedWordGraph (permCoxeterSystem n)
      (Fin.revPerm : Equiv.Perm (Fin n))) hS.toReducedWord hU.toReducedWord with ⟨p₀⟩
    exact ⟨braidMoveCount p₀, p₀, rfl⟩
  have hmem0 : 0 ∈ {k : ℕ | ∃ p : ((permCoxeterSystem n).reducedWordGraph
      (Fin.revPerm : Equiv.Perm (Fin n))).Walk hS.toReducedWord hU.toReducedWord,
        braidMoveCount p = k} := by
    have hm := Nat.sInf_mem hne
    rwa [← braidMoveDistance_def, hdist] at hm
  rcases hmem0 with ⟨p, hp⟩
  have hcomm : IsCommutationEquiv S (conjugateNetwork T) :=
    isCommutationEquiv_of_braidMoveCount_eq_zero hp
  have htriv : ∀ σ : Fin (S ++ T).length → Sign,
      IsUnlinked (sortingLoopBraid S hS T hT σ) → sortingLoopBraid S hS T hT σ = 1 := by
    intro σ hunl
    ext
    rw [coe_sortingLoopBraid_eq_mul_inv S hS T hT σ, Subgroup.coe_one]
    have heq := signedBraidWord_eq_of_isCommutationEquiv hS hU hcomm
      (loopFirstSig σ) (loopConjSecondSig σ)
      (loopConjSecondSig_firstCrossing_eq_of_isUnlinked hunl)
    rw [heq, mul_inv_cancel]
  refine ⟨htriv, ?_, ?_⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro σ _ ⟨hunl, hne_w⟩
    apply hne_w
    rw [htriv σ hunl, milnorThreeWeight_def]
    simp [milnorThree_one]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro σ _ ⟨hunl, hne1⟩
    exact hne1 (htriv σ hunl)

/-- Under a single `m = 3` braid move whose unique flipped triple `t₀` is non-alternating,
the signed braid words agree. -/
theorem signedBraidWord_eq_of_braidMove3_not_alt {n : ℕ}
    (pre suf : List (Fin (n - 1))) {a b : Fin (n - 1)}
    (hadj : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a)
    (hu : IsSortingNetwork n (pre ++ [a, b, a] ++ suf))
    (hv : IsSortingNetwork n (pre ++ [b, a, b] ++ suf))
    (t₀ : OrderedTriple n) (ht₀ : diffTriples hu hv = {t₀})
    (σu : Fin (pre ++ [a, b, a] ++ suf).length → Sign)
    (σv : Fin (pre ++ [b, a, b] ++ suf).length → Sign)
    (hsig : ∀ p q (hpq : p < q),
      σv (firstCrossing hv p q hpq) = σu (firstCrossing hu p q hpq))
    (hnot_alt : ¬ ((σu (firstCrossing hu t₀.1.1 t₀.1.2.1 t₀.2.1) = .pos ∧
        σu (firstCrossing hu t₀.1.1 t₀.1.2.2 (t₀.2.1.trans t₀.2.2)) = .neg ∧
        σu (firstCrossing hu t₀.1.2.1 t₀.1.2.2 t₀.2.2) = .pos) ∨
      (σu (firstCrossing hu t₀.1.1 t₀.1.2.1 t₀.2.1) = .neg ∧
        σu (firstCrossing hu t₀.1.1 t₀.1.2.2 (t₀.2.1.trans t₀.2.2)) = .pos ∧
        σu (firstCrossing hu t₀.1.2.1 t₀.1.2.2 t₀.2.2) = .neg))) :
    signedBraidWord (pre ++ [a, b, a] ++ suf) σu =
      signedBraidWord (pre ++ [b, a, b] ++ suf) σv := by
  rw [signedBraidWord_append, signedBraidWord_append,
    signedBraidWord_append (pre ++ [b, a, b]) suf, signedBraidWord_append pre [b, a, b]]
  have hpre_eq : signedBraidWord pre (fun k ↦ σu ⟨k.1, by simp; omega⟩) =
      signedBraidWord pre (fun k ↦ σv ⟨k.1, by simp; omega⟩) := by
    congr 1; ext k
    have hbu : pre ++ [b, a, b] ++ suf = pre ++ (b :: a :: b :: suf) := by simp [List.append_assoc]
    have hau : pre ++ [a, b, a] ++ suf = pre ++ (a :: b :: a :: suf) := by simp [List.append_assoc]
    have hcp : crossingPair (pre ++ [b, a, b] ++ suf) ⟨k.1, by simp; omega⟩ =
        crossingPair (pre ++ [a, b, a] ++ suf) ⟨k.1, by simp; omega⟩ := by
      rw [crossingPair_congr hbu, crossingPair_congr hau]
      exact crossingPair_prefix_eq pre (b :: a :: b :: suf) (a :: b :: a :: suf) k.1 k.2
    have hlt := crossingPair_lt (pre ++ [a, b, a] ++ suf) ⟨k.1, by simp; omega⟩
    have fu := (firstCrossing_eq_iff hu _ _ hlt ⟨k.1, by simp; omega⟩).mpr rfl
    have fv := (firstCrossing_eq_iff hv _ _ hlt ⟨k.1, by simp; omega⟩).mpr hcp
    rw [← fu, ← fv, hsig]
  have hsuf_eq : signedBraidWord suf
      (fun k ↦ σu ⟨(pre ++ [a, b, a]).length + k.1, by simp; omega⟩) =
      signedBraidWord suf
        (fun k ↦ σv ⟨(pre ++ [b, a, b]).length + k.1, by simp; omega⟩) := by
    congr 1; ext k
    have hperm : wordPerm (pre ++ [b, a, b]) = wordPerm (pre ++ [a, b, a]) := by
      simp only [wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one]
      rw [← mul_assoc (transposition b), ← mul_assoc (transposition a),
        transposition_braid_of_adj hadj]
    have hlen : (pre ++ [b, a, b]).length = (pre ++ [a, b, a]).length := by simp
    have hcp := crossingPair_suffix_eq (pre ++ [b, a, b]) (pre ++ [a, b, a]) suf hlen hperm
      k.1 k.2
    have hlt := crossingPair_lt (pre ++ [a, b, a] ++ suf)
      ⟨(pre ++ [a, b, a]).length + k.1, by simp; omega⟩
    have fu := (firstCrossing_eq_iff hu _ _ hlt
      ⟨(pre ++ [a, b, a]).length + k.1, by simp; omega⟩).mpr rfl
    have fv := (firstCrossing_eq_iff hv _ _ hlt
      ⟨(pre ++ [b, a, b]).length + k.1, by simp; omega⟩).mpr hcp
    rw [← fu, ← fv, hsig]
  rw [hpre_eq, hsuf_eq]
  congr 1; congr 1
  have hsbw3 : ∀ (x y z : Fin (n - 1)) (τ : Fin [x, y, z].length → Sign),
      signedBraidWord [x, y, z] τ =
        sigma x ^ (τ ⟨0, by simp⟩).toInt * sigma y ^ (τ ⟨1, by simp⟩).toInt *
          sigma z ^ (τ ⟨2, by simp⟩).toInt := fun x y z τ ↦ by
    simp [signedBraidWord_def, List.finRange_succ, List.finRange_zero, mul_assoc]
  rw [hsbw3, hsbw3]
  have ha2 := a.2; have hb2 := b.2
  set c0 : Fin (n - 1) := ⟨min (a : ℕ) b, by omega⟩
  set c1 : Fin (n - 1) := ⟨c0.1 + 1, by dsimp only [c0]; omega⟩
  have hc01 : (c0 : ℕ) + 1 = c1 := rfl
  have hab_cases : (a = c0 ∧ b = c1 ∧ (a : ℕ) + 1 = b) ∨
      (a = c1 ∧ b = c0 ∧ (b : ℕ) + 1 = a) := by
    rcases hadj with h1 | h2
    · left; exact ⟨Fin.ext (by dsimp [c0]; omega), Fin.ext (by dsimp [c1, c0]; omega), h1⟩
    · right; exact ⟨Fin.ext (by dsimp [c1, c0]; omega), Fin.ext (by dsimp [c0]; omega), h2⟩
  clear_value c0 c1
  set x0 := wordPerm pre (strand c0)
  set y0 := wordPerm pre (strand c1)
  set z0 := wordPerm pre (strandSucc c1)
  rcases hab_cases with ⟨ha0, hb1, h1⟩ | ⟨ha1, hb0, h2⟩
  · subst ha0; subst hb1
    rcases braid3_mid_crossingPairs pre suf hc01 hu with ⟨hu0, hu1, hu2⟩
    rcases braid3_mid_crossingPairs_rev pre suf hc01 hv with ⟨hv0, hv1, hv2⟩
    have hxy : x0 < y0 := by
      have h := crossingPair_lt (pre ++ [a, b, a] ++ suf) ⟨pre.length, by simp⟩
      rwa [hu0] at h
    have hyz : y0 < z0 := by
      have h := crossingPair_lt (pre ++ [b, a, b] ++ suf) ⟨pre.length, by simp⟩
      rwa [hv0] at h
    have hxz : x0 < z0 := hxy.trans hyz
    have fu0 := (firstCrossing_eq_iff hu x0 y0 hxy _).mpr hu0
    have fu1 := (firstCrossing_eq_iff hu x0 z0 hxz _).mpr hu1
    have fu2 := (firstCrossing_eq_iff hu y0 z0 hyz _).mpr hu2
    have fv0 := (firstCrossing_eq_iff hv y0 z0 hyz _).mpr hv0
    have fv1 := (firstCrossing_eq_iff hv x0 z0 hxz _).mpr hv1
    have fv2 := (firstCrossing_eq_iff hv x0 y0 hxy _).mpr hv2
    have ht0_mem : (⟨(x0, y0, z0), ⟨hxy, hyz⟩⟩ : OrderedTriple n) ∈ diffTriples hu hv := by
      rw [mem_diffTriples_iff]; dsimp only
      simp only [fu0, fu1, fv2, fv1, Fin.lt_def]; omega
    rw [ht₀, Finset.mem_singleton] at ht0_mem
    subst ht0_mem
    have sv0 : σv ⟨pre.length + 0, by simp⟩ = σu ⟨pre.length + 2, by simp⟩ := by
      rw [show (⟨pre.length + 0, by simp⟩ : Fin (pre ++ [b, a, b] ++ suf).length) =
        ⟨pre.length, by simp⟩ from Fin.ext (by simp), ← fv0, hsig, fu2]
    have sv1 : σv ⟨pre.length + 1, by simp⟩ = σu ⟨pre.length + 1, by simp⟩ := by
      rw [← fv1, hsig, fu1]
    have sv2 : σv ⟨pre.length + 2, by simp⟩ = σu ⟨pre.length + 0, by simp⟩ := by
      rw [show (⟨pre.length + 0, by simp⟩ : Fin (pre ++ [a, b, a] ++ suf).length) =
        ⟨pre.length, by simp⟩ from Fin.ext (by simp), ← fv2, hsig, fu0]
    rw [sv0, sv1, sv2,
      show (⟨pre.length + 0, by simp⟩ : Fin (pre ++ [a, b, a] ++ suf).length) =
        ⟨pre.length, by simp⟩ from Fin.ext (by simp)]
    dsimp only at hnot_alt
    rw [fu0, fu1, fu2, not_or] at hnot_alt
    exact sigma_signed_braid_of_not_alt (Or.inl h1) _ _ _ hnot_alt.1 hnot_alt.2
  · subst ha1; subst hb0
    rcases braid3_mid_crossingPairs_rev pre suf hc01 hu with ⟨hu0, hu1, hu2⟩
    rcases braid3_mid_crossingPairs pre suf hc01 hv with ⟨hv0, hv1, hv2⟩
    have hxy : x0 < y0 := by
      have h := crossingPair_lt (pre ++ [b, a, b] ++ suf) ⟨pre.length, by simp⟩
      rwa [hv0] at h
    have hyz : y0 < z0 := by
      have h := crossingPair_lt (pre ++ [a, b, a] ++ suf) ⟨pre.length, by simp⟩
      rwa [hu0] at h
    have hxz : x0 < z0 := hxy.trans hyz
    have fu0 := (firstCrossing_eq_iff hu y0 z0 hyz _).mpr hu0
    have fu1 := (firstCrossing_eq_iff hu x0 z0 hxz _).mpr hu1
    have fu2 := (firstCrossing_eq_iff hu x0 y0 hxy _).mpr hu2
    have fv0 := (firstCrossing_eq_iff hv x0 y0 hxy _).mpr hv0
    have fv1 := (firstCrossing_eq_iff hv x0 z0 hxz _).mpr hv1
    have fv2 := (firstCrossing_eq_iff hv y0 z0 hyz _).mpr hv2
    have ht0_mem : (⟨(x0, y0, z0), ⟨hxy, hyz⟩⟩ : OrderedTriple n) ∈ diffTriples hu hv := by
      rw [mem_diffTriples_iff]; dsimp only
      simp only [fu2, fu1, fv0, fv1, Fin.lt_def]; omega
    rw [ht₀, Finset.mem_singleton] at ht0_mem
    subst ht0_mem
    have sv0 : σv ⟨pre.length + 0, by simp⟩ = σu ⟨pre.length + 2, by simp⟩ := by
      rw [show (⟨pre.length + 0, by simp⟩ : Fin (pre ++ [b, a, b] ++ suf).length) =
        ⟨pre.length, by simp⟩ from Fin.ext (by simp), ← fv0, hsig, fu2]
    have sv1 : σv ⟨pre.length + 1, by simp⟩ = σu ⟨pre.length + 1, by simp⟩ := by
      rw [← fv1, hsig, fu1]
    have sv2 : σv ⟨pre.length + 2, by simp⟩ = σu ⟨pre.length + 0, by simp⟩ := by
      rw [show (⟨pre.length + 0, by simp⟩ : Fin (pre ++ [a, b, a] ++ suf).length) =
        ⟨pre.length, by simp⟩ from Fin.ext (by simp), ← fv2, hsig, fu0]
    rw [sv0, sv1, sv2,
      show (⟨pre.length + 0, by simp⟩ : Fin (pre ++ [a, b, a] ++ suf).length) =
        ⟨pre.length, by simp⟩ from Fin.ext (by simp)]
    dsimp only at hnot_alt
    rw [fu0, fu1, fu2, not_or] at hnot_alt
    exact sigma_signed_braid_of_not_alt (Or.inr h2) _ _ _
      (fun ⟨hA, hB, hC⟩ ↦ hnot_alt.1 ⟨hC, hB, hA⟩)
      (fun ⟨hA, hB, hC⟩ ↦ hnot_alt.2 ⟨hC, hB, hA⟩)

private lemma decompose_braidMoveCount_eq_one {n : ℕ}
    {u v : (permCoxeterSystem n).ReducedWord (Fin.revPerm : Equiv.Perm (Fin n))}
    (p : ((permCoxeterSystem n).reducedWordGraph (Fin.revPerm : Equiv.Perm (Fin n))).Walk u v)
    (hp : braidMoveCount p = 1) :
    ∃ (pre suf : List (Fin (n - 1))) (a b : Fin (n - 1)),
      ((a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) ∧
      IsCommutationEquiv u.1 (pre ++ [a, b, a] ++ suf) ∧
      IsCommutationEquiv (pre ++ [b, a, b] ++ suf) v.1 := by
  induction p with
  | nil => simp at hp
  | @cons x y z hadj rest ih =>
    rw [braidMoveCount_cons] at hp
    have hadj' := hadj
    rw [CoxeterSystem.reducedWordGraph_adj_iff] at hadj'
    rcases hadj' with ⟨m, hm⟩
    rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt] at hm
    rcases hm with ⟨i, j, hM, hmove⟩
    have hmove' := hmove
    rw [CoxeterSystem.isBraidMoveAt_iff] at hmove'
    rcases hmove' with ⟨pre, suf, hij, _, hx_eq, hy_eq⟩
    by_cases h3 : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 3 x.1 y.1
    · simp only [h3, ↓reduceIte] at hp
      have hrest0 : braidMoveCount rest = 0 := by omega
      have hcomm_yz := isCommutationEquiv_of_braidMoveCount_eq_zero hrest0
      rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt] at h3
      rcases h3 with ⟨a, b, hM3, hm3⟩
      rw [CoxeterSystem.isBraidMoveAt_iff] at hm3
      rcases hm3 with ⟨p2, s2, hab_ne, _, hx2, hy2⟩
      rcases coxeterMatrixA_val_eq hab_ne with ⟨hadj_ab, _⟩ | ⟨_, _⟩
      · rcases leftBraidWord_triple_of_M_eq_three hab_ne hM3 with ⟨hl1, hl2⟩
        rw [hl1] at hx2; rw [hl2] at hy2
        exact ⟨p2, s2, a, b, hadj_ab, hx2 ▸ Relation.ReflTransGen.refl, hy2 ▸ hcomm_yz⟩
      · omega
    · simp only [h3, ↓reduceIte, zero_add] at hp
      rcases coxeterMatrixA_val_eq hij with ⟨_, hM3⟩ | ⟨hdiff_ij, hM2⟩
      · exfalso; apply h3
        rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt]
        exact ⟨i, j, hM3, hmove⟩
      · rcases leftBraidWord_pair_of_M_eq_two hij hM2 with ⟨hl1, hl2⟩
        rw [hl1] at hx_eq; rw [hl2] at hy_eq
        have hstep : IsCommutationStep x.1 y.1 := by
          rw [hx_eq, hy_eq]; exact IsCommutationStep.swap pre suf i j hdiff_ij
        rcases ih hp with ⟨p2, s2, a, b, hadj_ab, hc1, hc2⟩
        exact ⟨p2, s2, a, b, hadj_ab, Relation.ReflTransGen.head hstep hc1, hc2⟩

theorem isSortingNetwork_of_isCommutationEquiv {n : ℕ} {u v : List (Fin (n - 1))}
    (hu : IsSortingNetwork n u) (hcomm : IsCommutationEquiv u v) :
    IsSortingNetwork n v := by
  induction hcomm with
  | refl => exact hu
  | tail _ hstep ih =>
    cases hstep with
    | swap pre suf a b hab =>
      refine ⟨by have h := ih.1; simp at h ⊢; omega, ?_⟩
      have hw := ih.2
      simp only [wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one] at hw ⊢
      rw [← transposition_comm_of_far hab]
      exact hw

theorem isCommutationStep_symm {n : ℕ} {u v : List (Fin (n - 1))}
    (h : IsCommutationStep u v) : IsCommutationStep v u := by
  cases h with
  | swap pre suf a b hab => exact IsCommutationStep.swap pre suf b a hab.symm

theorem isCommutationEquiv_symm {n : ℕ} {u v : List (Fin (n - 1))}
    (h : IsCommutationEquiv u v) : IsCommutationEquiv v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (isCommutationStep_symm hstep) ih

private lemma card_alt_on_three_indices {m : ℕ} {k₁ k₂ k₃ : Fin m}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) :
    (Finset.univ.filter fun τ : Fin m → Sign ↦
      (τ k₁ = .pos ∧ τ k₂ = .neg ∧ τ k₃ = .pos) ∨
        (τ k₁ = .neg ∧ τ k₂ = .pos ∧ τ k₃ = .neg)).card = 2 ^ (m - 2) := by
  classical
  set K : Finset (Fin m) := {k₁, k₂, k₃}
  have hK_card : K.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hm3 : 3 ≤ m := by
    have hle := Finset.card_le_univ K
    rwa [hK_card, Fintype.card_fin] at hle
  have hKc_card : Fintype.card {x : Fin m // x ∉ K} = m - 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hK_card]
  let Φ : Bool × ({x : Fin m // x ∉ K} → Sign) → (Fin m → Sign) :=
    fun ⟨b, rest⟩ x ↦
      if hx1 : x = k₁ then (if b then .pos else .neg)
      else if hx2 : x = k₂ then (if b then .neg else .pos)
      else if hx3 : x = k₃ then (if b then .pos else .neg)
      else rest ⟨x, by simp [K, hx1, hx2, hx3]⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ heq
    have hb : b₁ = b₂ := by
      have h := congrFun heq k₁
      simp only [Φ, ↓reduceDIte] at h
      cases b₁ <;> cases b₂ <;> simp_all
    subst hb
    congr 1
    ext ⟨x, hx⟩
    have hx' : x ≠ k₁ ∧ x ≠ k₂ ∧ x ≠ k₃ := by simpa [K] using hx
    simpa [Φ, hx'.1, hx'.2.1, hx'.2.2] using congrFun heq x
  have hfilter_eq : (Finset.univ.filter fun τ : Fin m → Sign ↦
      (τ k₁ = .pos ∧ τ k₂ = .neg ∧ τ k₃ = .pos) ∨
        (τ k₁ = .neg ∧ τ k₂ = .pos ∧ τ k₃ = .neg)) =
      Finset.univ.image Φ := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro (⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩)
      · refine ⟨(true, fun x ↦ τ x.1), ?_⟩
        ext x; simp only [Φ, ↓reduceIte]; split_ifs with h1 h2 h3
        · subst h1; exact s1.symm
        · subst h2; exact s2.symm
        · subst h3; exact s3.symm
        · rfl
      · refine ⟨(false, fun x ↦ τ x.1), ?_⟩
        ext x; simp only [Φ, Bool.false_eq_true, ↓reduceIte]; split_ifs with h1 h2 h3
        · subst h1; exact s1.symm
        · subst h2; exact s2.symm
        · subst h3; exact s3.symm
        · rfl
    · rintro ⟨⟨b, r⟩, rfl⟩
      cases b
      · exact Or.inr (by simp [Φ, h12.symm, h13.symm, h23.symm])
      · exact Or.inl (by simp [Φ, h12.symm, h13.symm, h23.symm])
  rw [hfilter_eq, Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Sign.card_eq_two, hKc_card]
  have hexp : m - 2 = (m - 3) + 1 := by omega
  rw [hexp, pow_succ, mul_comm]

/-- **Sharp General-`n` Repair of Theorem 2 at `⟨S, T^*⟩ = 1` (Section 4.3)**:
whenever `braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT) = 1`, we have `3 ≤ n` and
out of the `2 ^ (n.choose 2)` pairwise-unlinked signatures on `S ++ T`, **exactly
`2 ^ (n.choose 2 - 2)`** yield `milnorThreeWeight ≠ 0` (and **exactly `2 ^ (n.choose 2 - 2)`**
yield a nontrivial braid `g ≠ 1`). -/
theorem card_unlinked_nontrivial_of_braidMoveDistance_conjugate_eq_one {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (hdist : braidMoveDistance hS (isSortingNetwork_conjugateNetwork hT) = 1) :
    3 ≤ n ∧
    (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
      IsUnlinked (sortingLoopBraid S hS T hT σ) ∧
        milnorThreeWeight (sortingLoopBraid S hS T hT σ) ≠ 0).card =
      2 ^ (n.choose 2 - 2) ∧
    (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
      IsUnlinked (sortingLoopBraid S hS T hT σ) ∧
        sortingLoopBraid S hS T hT σ ≠ 1).card =
      2 ^ (n.choose 2 - 2) := by
  let U := conjugateNetwork T
  let hU := isSortingNetwork_conjugateNetwork hT
  have hne : ({k : ℕ | ∃ p : ((permCoxeterSystem n).reducedWordGraph
      (Fin.revPerm : Equiv.Perm (Fin n))).Walk hS.toReducedWord hU.toReducedWord,
        braidMoveCount p = k}).Nonempty := by
    rcases (CoxeterSystem.connected_reducedWordGraph (permCoxeterSystem n)
      (Fin.revPerm : Equiv.Perm (Fin n))) hS.toReducedWord hU.toReducedWord with ⟨p₀⟩
    exact ⟨braidMoveCount p₀, p₀, rfl⟩
  have hmem1 : 1 ∈ {k : ℕ | ∃ p : ((permCoxeterSystem n).reducedWordGraph
      (Fin.revPerm : Equiv.Perm (Fin n))).Walk hS.toReducedWord hU.toReducedWord,
        braidMoveCount p = k} := by
    have hm := Nat.sInf_mem hne
    rwa [← braidMoveDistance_def, hdist] at hm
  rcases hmem1 with ⟨p, hp⟩
  rcases decompose_braidMoveCount_eq_one p hp with ⟨pre, suf, a, b, hadj, hcomm1, hcomm2⟩
  have hmid1 : IsSortingNetwork n (pre ++ [a, b, a] ++ suf) :=
    isSortingNetwork_of_isCommutationEquiv hS hcomm1
  have hmid2 : IsSortingNetwork n (pre ++ [b, a, b] ++ suf) :=
    isSortingNetwork_of_isCommutationEquiv hU (isCommutationEquiv_symm hcomm2)
  rcases exists_unique_flip_of_braidMove3 pre suf hadj hmid1 hmid2 with ⟨t₀, ht₀_mid, _⟩
  have hdiff_comm : ∀ {w₁ w₂ w₃ : List (Fin (n - 1))}
      (hw₁ : IsSortingNetwork n w₁) (hw₂ : IsSortingNetwork n w₂) (hw₃ : IsSortingNetwork n w₃),
      IsCommutationEquiv w₁ w₂ → diffTriples hw₁ hw₃ = diffTriples hw₂ hw₃ := by
    intro w₁ w₂ w₃ hw₁ hw₂ hw₃ hc
    induction hc with
    | refl => rfl
    | tail hprev hstep ih =>
      rename_i m₁ m₂
      have hm₁ : IsSortingNetwork n m₁ := isSortingNetwork_of_isCommutationEquiv hw₁ hprev
      exact (ih hm₁).trans (diffTriples_eq_of_isCommutationStep hm₁ hw₂ hw₃ hstep)
  have hdiff_SU : diffTriples hS hU = {t₀} := by
    rw [hdiff_comm hS hmid1 hU hcomm1, diffTriples_comm hmid1 hU,
      hdiff_comm hU hmid2 hmid1 (isCommutationEquiv_symm hcomm2),
      diffTriples_comm hmid2 hmid1, ht₀_mid]
  have hn3 : 3 ≤ n := by
    have h12 := t₀.2.1; have h23 := t₀.2.2; have hfin := t₀.1.2.2.2; omega
  let isAltOnT0 : (Fin S.length → Sign) → Prop := fun τ ↦
    let s_ij := τ (firstCrossing hS t₀.1.1 t₀.1.2.1 t₀.2.1)
    let s_ik := τ (firstCrossing hS t₀.1.1 t₀.1.2.2 (t₀.2.1.trans t₀.2.2))
    let s_jk := τ (firstCrossing hS t₀.1.2.1 t₀.1.2.2 t₀.2.2)
    (s_ij = .pos ∧ s_ik = .neg ∧ s_jk = .pos) ∨
      (s_ij = .neg ∧ s_ik = .pos ∧ s_jk = .neg)
  have hweight_iff : ∀ σ : Fin (S ++ T).length → Sign,
      IsUnlinked (sortingLoopBraid S hS T hT σ) →
        (milnorThreeWeight (sortingLoopBraid S hS T hT σ) ≠ 0 ↔ isAltOnT0 (loopFirstSig σ)) := by
    intro σ hunl
    rw [milnorThreeWeight_sortingLoopBraid_of_isUnlinked S hS T hT σ hunl, hdiff_SU,
      ne_eq, Finset.card_eq_zero, Finset.filter_singleton]
    change (if isAltOnT0 (loopFirstSig σ) then ({t₀} : Finset _) else ∅) ≠ ∅ ↔
      isAltOnT0 (loopFirstSig σ)
    split_ifs with h <;> simp [h]
  have hne1_iff : ∀ σ : Fin (S ++ T).length → Sign,
      IsUnlinked (sortingLoopBraid S hS T hT σ) →
        (sortingLoopBraid S hS T hT σ ≠ 1 ↔ isAltOnT0 (loopFirstSig σ)) := by
    intro σ hunl
    constructor
    · intro hne1
      by_contra hnot_alt
      apply hne1
      ext
      rw [coe_sortingLoopBraid_eq_mul_inv S hS T hT σ, Subgroup.coe_one]
      let σ1 : Fin (pre ++ [a, b, a] ++ suf).length → Sign := fun k ↦
        loopFirstSig σ (firstCrossing hS (crossingPair _ k).1 (crossingPair _ k).2
          (crossingPair_lt _ k))
      let σ2 : Fin (pre ++ [b, a, b] ++ suf).length → Sign := fun k ↦
        loopFirstSig σ (firstCrossing hS (crossingPair _ k).1 (crossingPair _ k).2
          (crossingPair_lt _ k))
      have hsig1 : ∀ p q (hpq : p < q),
          σ1 (firstCrossing hmid1 p q hpq) = loopFirstSig σ (firstCrossing hS p q hpq) := by
        intro p q hpq; dsimp only [σ1]; congr 1
        refine ((firstCrossing_eq_iff hS p q hpq _).mpr ?_).symm
        rw [crossingPair_firstCrossing, Prod.mk.eta, crossingPair_firstCrossing]
      have hsig2 : ∀ p q (hpq : p < q),
          σ2 (firstCrossing hmid2 p q hpq) = loopFirstSig σ (firstCrossing hS p q hpq) := by
        intro p q hpq; dsimp only [σ2]; congr 1
        refine ((firstCrossing_eq_iff hS p q hpq _).mpr ?_).symm
        rw [crossingPair_firstCrossing, Prod.mk.eta, crossingPair_firstCrossing]
      have heq1 := signedBraidWord_eq_of_isCommutationEquiv hS hmid1 hcomm1 (loopFirstSig σ) σ1
        hsig1
      have heq2 := signedBraidWord_eq_of_isCommutationEquiv hmid2 hU hcomm2 σ2
        (loopConjSecondSig σ) (fun p q hpq ↦ by
          rw [loopConjSecondSig_firstCrossing_eq_of_isUnlinked hunl p q hpq, hsig2 p q hpq])
      have heq_mid := signedBraidWord_eq_of_braidMove3_not_alt pre suf hadj hmid1 hmid2 t₀ ht₀_mid
        σ1 σ2 (fun p q hpq ↦ by rw [hsig1, hsig2])
        (by rw [hsig1, hsig1, hsig1]; exact hnot_alt)
      rw [heq1, heq_mid, heq2, mul_inv_cancel]
    · intro halt h1
      apply (hweight_iff σ hunl).mpr halt
      rw [h1, milnorThreeWeight_def]; simp [milnorThree_one]
  have hcard_alt : (Finset.univ.filter isAltOnT0).card = 2 ^ (n.choose 2 - 2) := by
    have hd1 : firstCrossing hS t₀.1.1 t₀.1.2.1 t₀.2.1 ≠
        firstCrossing hS t₀.1.1 t₀.1.2.2 (t₀.2.1.trans t₀.2.2) := by
      intro h; have := congrArg (crossingPair S) h; simp [t₀.2.2.ne] at this
    have hd2 : firstCrossing hS t₀.1.1 t₀.1.2.1 t₀.2.1 ≠
        firstCrossing hS t₀.1.2.1 t₀.1.2.2 t₀.2.2 := by
      intro h; have := congrArg Prod.fst (congrArg (crossingPair S) h)
      simp only [crossingPair_firstCrossing] at this; exact t₀.2.1.ne this
    have hd3 : firstCrossing hS t₀.1.1 t₀.1.2.2 (t₀.2.1.trans t₀.2.2) ≠
        firstCrossing hS t₀.1.2.1 t₀.1.2.2 t₀.2.2 := by
      intro h; have := congrArg Prod.fst (congrArg (crossingPair S) h)
      simp only [crossingPair_firstCrossing] at this; exact t₀.2.1.ne this
    simpa [isAltOnT0, hS.1] using card_alt_on_three_indices hd1 hd2 hd3
  have hbij_card : ∀ (P : (Fin (S ++ T).length → Sign) → Prop) [DecidablePred P],
      (∀ σ, IsUnlinked (sortingLoopBraid S hS T hT σ) → (P σ ↔ isAltOnT0 (loopFirstSig σ))) →
      (Finset.univ.filter fun σ ↦ IsUnlinked (sortingLoopBraid S hS T hT σ) ∧ P σ).card =
        (Finset.univ.filter isAltOnT0).card := by
    intro P _ hP
    refine Finset.card_bij (fun σ hσ ↦
      unlinkedLoopSigEquiv S hS T hT ⟨σ, (Finset.mem_filter.mp hσ).2.1⟩) ?_ ?_ ?_
    · intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hunl, hpσ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP σ hunl).mp hpσ⟩
    · intro σ₁ _ σ₂ _ heq
      exact congrArg Subtype.val ((unlinkedLoopSigEquiv S hS T hT).injective heq)
    · intro τ hτ
      set σsub := (unlinkedLoopSigEquiv S hS T hT).symm τ
      have happ : unlinkedLoopSigEquiv S hS T hT σsub = τ :=
        (unlinkedLoopSigEquiv S hS T hT).apply_symm_apply τ
      refine ⟨σsub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σsub.2, ?_⟩, happ⟩
      rw [hP σsub.1 σsub.2]
      change isAltOnT0 (unlinkedLoopSigEquiv S hS T hT σsub)
      rw [happ]
      exact (Finset.mem_filter.mp hτ).2
  exact ⟨hn3, (hbij_card _ hweight_iff).trans hcard_alt,
    (hbij_card _ hne1_iff).trans hcard_alt⟩

end BraidDistanceBoundsAndSharpTheorem2

end Papers.arxiv_2104_12715
