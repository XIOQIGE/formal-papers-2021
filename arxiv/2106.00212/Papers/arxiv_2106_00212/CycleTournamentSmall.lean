module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Lyu, "A note on extremal digraphs
   containing at most $t$ walks of length $k$ with the same endpoints", arXiv:2106.00212,
   https://arxiv.org/abs/2106.00212, DOI: https://doi.org/10.1007/s00373-021-02449-9. Original
   paper copyright (c) 2022 Zhenhua Lyu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00212.CycleTournament

/-!
# Small-Case (`t = 1`) Cycle–Tournament Obstructions (`arXiv:2106.00212`)

This module formalizes the small-case (`t = 1`) cycle–tournament obstructions needed for the
threshold `z(1) = 4`, the `t = 1` case of Theorem `\ref{th2}`, and small-`k` large-order extremal
characterizations.

## Main declarations

- `not_isWalkFamilyFree_two_of_loop_joined_tournament`,
  `not_isWalkFamilyFree_two_of_two_loops_joined_pair`,
  `not_isWalkFamilyFree_two_of_twoCycle_joined_tournament`,
  `not_isWalkFamilyFree_two_of_threeCycle_joined_tournament`,
  `not_isWalkFamilyFree_two_of_shortest_cycle_joined_tournament`: `\mathscr{F}_{k, 2}`
  obstructions for cycles of lengths `1`, `2`, `3`, and shortest cycles of length `≥ 4` joined to
  small tournaments

## Source correspondence

- `main.tex`:
  - Section 1 (``, `z(1) = 4`, and `t = 1` small-case obstructions)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00212

open Finset Function Digraph

section SmallCaseTOne
variable {V : Type*}

private lemma loop_pair_kills {D : Digraph V} {k : ℕ} {v x y : V}
    (hx_ne : x ≠ v) (hloop : D.Adj v v) (hxy : D.Adj x y)
    (hvx : D.Adj v x) (hvy : D.Adj v y) (hk : 2 ≤ k) : ¬ IsWalkFamilyFree D k 2 := by
  let w₀ : Fin (k + 1) → V := fun idx ↦ if idx.val < k then v else y
  let w₁ : Fin (k + 1) → V := fun idx ↦
    if idx.val < k - 1 then v else if idx.val = k - 1 then x else y
  refine two_walks_of_seq v y w₀ w₁ (fun heq ↦ ?_) ⟨?_, ?_, fun idx ↦ ?_⟩
      ⟨?_, ?_, fun idx ↦ ?_⟩
  · have hval := congrFun heq ⟨k - 1, by omega⟩
    simp only [w₀, w₁, show k - 1 < k by omega, show ¬ k - 1 < k - 1 by omega, ↓reduceIte] at hval
    exact hx_ne hval.symm
  · simp [w₀, show 0 < k by omega]
  · simp [w₀]
  · change D.Adj (w₀ ⟨idx.val, by omega⟩) (w₀ ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 < k
    · simp [w₀, h1, show idx.val < k by omega, hloop]
    · have heq : idx.val = k - 1 := by omega
      simp [w₀, heq, show k - 1 < k by omega, show ¬ k - 1 + 1 < k by omega, hvy]
  · simp [w₁, show 0 < k - 1 by omega]
  · simp [w₁, show ¬ k < k - 1 by omega, show k ≠ k - 1 by omega]
  · change D.Adj (w₁ ⟨idx.val, by omega⟩) (w₁ ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 < k - 1
    · simp [w₁, h1, show idx.val < k - 1 by omega, hloop]
    · by_cases h0 : idx.val < k - 1
      · have heq : idx.val + 1 = k - 1 := by omega
        simp [w₁, h0, heq, hvx]
      · have heq : idx.val = k - 1 := by omega
        dsimp only [w₁]
        rw [ite_eq_right (by omega), ite_eq_left heq, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hxy

/-- A self-loop joined completely to a disjoint tournament `T` of order `≥ 3` prevents
`\mathscr{F}_{k, 2}`-freeness for all `k ≥ 2`. -/
theorem not_isWalkFamilyFree_two_of_loop_joined_tournament {D : Digraph V} {k : ℕ} {v : V}
    (hloop : D.Adj v v) (T : Finset V) (hvT : v ∉ T)
    (hT : (D.induce (T : Set V)).IsTournament)
    (hjoin : ∀ x ∈ T, D.Adj v x ∨ D.Adj x v)
    (hcard : 3 ≤ #T) (hk : 2 ≤ k) :
    ¬ IsWalkFamilyFree D k 2 := by
  classical
  let outS := T.filter fun x ↦ D.Adj v x
  let inS := T.filter fun x ↦ D.Adj x v
  have hout_or_in : 2 ≤ #outS ∨ 2 ≤ #inS := by
    have hT_sub : T ⊆ outS ∪ inS := fun x hx ↦ by
      simp only [outS, inS, mem_union, mem_filter, hx, true_and]; exact hjoin x hx
    have := (Finset.card_le_card hT_sub).trans (Finset.card_union_le outS inS)
    omega
  rcases hout_or_in with hout | hin
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hout)
    simp only [outS, mem_filter] at ha hb
    have hne' : (⟨a, ha.1⟩ : ↥(T : Set V)) ≠ ⟨b, hb.1⟩ := fun h ↦ hab (congrArg Subtype.val h)
    rcases hT.adj_or_adj hne' with h | h
    · exact loop_pair_kills (show a ≠ v from fun heq ↦ hvT (heq ▸ ha.1)) hloop
        (induce_adj.mp h) ha.2 hb.2 hk
    · exact loop_pair_kills (show b ≠ v from fun heq ↦ hvT (heq ▸ hb.1)) hloop
        (induce_adj.mp h) hb.2 ha.2 hk
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hin)
    simp only [inS, mem_filter] at ha hb
    have hne' : (⟨a, ha.1⟩ : ↥(T : Set V)) ≠ ⟨b, hb.1⟩ := fun h ↦ hab (congrArg Subtype.val h)
    rw [← isWalkFamilyFree_reverse_iff]
    rcases hT.adj_or_adj hne' with h | h
    · exact loop_pair_kills (D := D.reverse) (show b ≠ v from fun heq ↦ hvT (heq ▸ hb.1))
        ((D.reverse_adj v v).mpr hloop) (show D.reverse.Adj b a from induce_adj.mp h)
        hb.2 ha.2 hk
    · exact loop_pair_kills (D := D.reverse) (show a ≠ v from fun heq ↦ hvT (heq ▸ ha.1))
        ((D.reverse_adj v v).mpr hloop) (show D.reverse.Adj a b from induce_adj.mp h)
        ha.2 hb.2 hk

/-- Two distinct looped vertices `v₁ ≠ v₂` both joined completely to an arc `x → y` (with
`x, y ∉ {v₁, v₂}`) prevent `\mathscr{F}_{k, 2}`-freeness for all `k ≥ 3`. -/
theorem not_isWalkFamilyFree_two_of_two_loops_joined_pair {D : Digraph V} {k : ℕ}
    {v₁ v₂ x y : V} (hvne : v₁ ≠ v₂) (hxy_ne : x ≠ y)
    (hx₁ : x ≠ v₁) (hx₂ : x ≠ v₂) (hy₁ : y ≠ v₁) (hy₂ : y ≠ v₂)
    (hloop₁ : D.Adj v₁ v₁) (hloop₂ : D.Adj v₂ v₂) (hxy : D.Adj x y)
    (hj₁x : D.Adj v₁ x ∨ D.Adj x v₁) (hj₁y : D.Adj v₁ y ∨ D.Adj y v₁)
    (hj₂x : D.Adj v₂ x ∨ D.Adj x v₂) (hj₂y : D.Adj v₂ y ∨ D.Adj y v₂)
    (hk : 3 ≤ k) :
    ¬ IsWalkFamilyFree D k 2 := by
  have kill_3cycle : ∀ {v : V}, x ≠ v → y ≠ v → D.Adj v v → D.Adj v x → D.Adj y v →
      ¬ IsWalkFamilyFree D k 2 := by
    intro v hxv hyv hvloop hvx hyv_adj
    let C₁ : D.IndexedCycle 1 := ⟨fun _ ↦ v, fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ hvloop⟩
    let C₂ : D.IndexedCycle 3 :=
      ⟨fun r ↦ match r with | 0 => v | 1 => x | 2 => y,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all,
        fun r ↦ by fin_cases r <;> assumption⟩
    have hne : IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂ := by
      intro heq
      have ha : (IndexedCycle.toDigraph C₂).Adj x y := ⟨1, rfl, rfl⟩
      rw [← heq] at ha
      obtain ⟨i, hi, -⟩ := ha
      exact hxv hi.symm
    exact not_isWalkFamilyFree_of_joint_indexedCycle le_rfl (by decide) C₁ C₂ hne ⟨0, 0, rfl⟩
      (by simpa [show Nat.lcm 1 3 = 3 by decide, show Nat.clog 2 2 = 1 by decide] using hk)
  rcases hj₁x with hv₁x | hxv₁ <;> rcases hj₁y with hv₁y | hyv₁
  · exact loop_pair_kills hx₁ hloop₁ hxy hv₁x hv₁y (by omega)
  · exact kill_3cycle hx₁ hy₁ hloop₁ hv₁x hyv₁
  · rcases hj₂x with hv₂x | hxv₂ <;> rcases hj₂y with hv₂y | hyv₂
    · exact loop_pair_kills hx₂ hloop₂ hxy hv₂x hv₂y (by omega)
    · exact kill_3cycle hx₂ hy₂ hloop₂ hv₂x hyv₂
    · let w₀ : Fin (k + 1) → V := fun idx ↦
        if idx.val = 0 then x else if idx.val < k then v₁ else y
      let w₁ : Fin (k + 1) → V := fun idx ↦
        if idx.val = 0 then x else if idx.val < k then v₂ else y
      refine two_walks_of_seq x y w₀ w₁ (fun heq ↦ ?_) ⟨?_, ?_, fun idx ↦ ?_⟩
          ⟨?_, ?_, fun idx ↦ ?_⟩
      · have hval := congrFun heq ⟨1, by omega⟩
        simp only [w₀, w₁, show (1 : ℕ) ≠ 0 by decide, show 1 < k by omega, ↓reduceIte] at hval
        exact hvne hval
      · simp [w₀]
      · simp [w₀, show k ≠ 0 by omega]
      · change D.Adj (w₀ ⟨idx.val, by omega⟩) (w₀ ⟨idx.val + 1, by omega⟩)
        by_cases h0 : idx.val = 0
        · simp [w₀, h0, show 1 < k by omega, hxv₁]
        · by_cases h1 : idx.val + 1 < k
          · simp [w₀, h0, h1, show idx.val < k by omega, hloop₁]
          · have heq : idx.val = k - 1 := by omega
            dsimp only [w₀]
            rw [ite_eq_right h0, ite_eq_left (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]
            exact hv₁y
      · simp [w₁]
      · simp [w₁, show k ≠ 0 by omega]
      · change D.Adj (w₁ ⟨idx.val, by omega⟩) (w₁ ⟨idx.val + 1, by omega⟩)
        by_cases h0 : idx.val = 0
        · simp [w₁, h0, show 1 < k by omega, hxv₂]
        · by_cases h1 : idx.val + 1 < k
          · simp [w₁, h0, h1, show idx.val < k by omega, hloop₂]
          · have heq : idx.val = k - 1 := by omega
            dsimp only [w₁]
            rw [ite_eq_right h0, ite_eq_left (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]
            exact hv₂y
    · rw [← isWalkFamilyFree_reverse_iff]
      exact loop_pair_kills hy₂ ((D.reverse_adj v₂ v₂).mpr hloop₂) hxy hyv₂ hxv₂ (by omega)
  · rw [← isWalkFamilyFree_reverse_iff]
    exact loop_pair_kills hy₁ ((D.reverse_adj v₁ v₁).mpr hloop₁) hxy hyv₁ hxv₁ (by omega)

private lemma altBack_adj_of_lt {D : Digraph V} {u v : V} (huv : D.Adj u v) (hvu : D.Adj v u)
    {m i : ℕ} (hi : i < m) :
    D.Adj (if (m - i) % 2 = 0 then u else v) (if (m - (i + 1)) % 2 = 0 then u else v) := by
  by_cases hp : (m - i) % 2 = 0
  · simp [hp, show (m - (i + 1)) % 2 ≠ 0 by omega, huv]
  · simp [hp, show (m - (i + 1)) % 2 = 0 by omega, hvu]

private lemma altFwd_adj {D : Digraph V} {u v : V} (huv : D.Adj u v) (hvu : D.Adj v u)
    (i : ℕ) : D.Adj (if i % 2 = 0 then u else v) (if (i + 1) % 2 = 0 then u else v) := by
  by_cases hp : i % 2 = 0
  · simp [hp, show (i + 1) % 2 ≠ 0 by omega, huv]
  · simp [hp, show (i + 1) % 2 = 0 by omega, hvu]

private lemma twoCycle_Cuv2_kill {D : Digraph V} {k : ℕ} {u v x y : V}
    (hxy : x ≠ y) (huv : D.Adj u v) (hvu : D.Adj v u)
    (hux : D.Adj u x) (hxv : D.Adj x v) (huy : D.Adj u y) (hyv : D.Adj y v)
    (hk : 4 ≤ k) : ¬ IsWalkFamilyFree D k 2 := by
  let alt := fun idx : ℕ ↦ if (k - 2 - idx) % 2 = 0 then u else v
  let mkW (z : V) : Fin (k + 1) → V := fun idx ↦
    if idx.val ≤ k - 2 then alt idx.val else if idx.val = k - 1 then z else v
  have hspec : ∀ {z : V}, D.Adj u z → D.Adj z v →
      (mkW z 0 = alt 0 ∧ mkW z (Fin.last k) = v ∧
        ∀ i : Fin k, D.Adj (mkW z i.castSucc) (mkW z i.succ)) := by
    intro z huz hzv
    refine ⟨by simp [mkW], by simp [mkW, show ¬ k ≤ k - 2 by omega, show k ≠ k - 1 by omega],
      fun idx ↦ ?_⟩
    change D.Adj (mkW z ⟨idx.val, by omega⟩) (mkW z ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 ≤ k - 2
    · have h0 : idx.val ≤ k - 2 := by omega
      simp only [mkW, h0, h1, ↓reduceIte, alt]
      exact altBack_adj_of_lt huv hvu (by omega)
    · by_cases h0 : idx.val ≤ k - 2
      · have heq : idx.val = k - 2 := by omega
        simp only [mkW, heq, le_rfl, show k - 2 + 1 = k - 1 by omega,
          show ¬ k - 1 ≤ k - 2 by omega, ↓reduceIte, alt, Nat.sub_self]
        exact huz
      · have heq : idx.val = k - 1 := by omega
        simp only [mkW, heq, show ¬ k - 1 ≤ k - 2 by omega, show ¬ k - 1 + 1 ≤ k - 2 by omega,
          show k - 1 + 1 ≠ k - 1 by omega, ↓reduceIte]
        exact hzv
  refine two_walks_of_seq (alt 0) v (mkW x) (mkW y) (fun heq ↦ hxy ?_)
    (hspec hux hxv) (hspec huy hyv)
  have := congrFun heq ⟨k - 1, by omega⟩
  simpa [mkW, show ¬ k - 1 ≤ k - 2 by omega] using this

private lemma twoCycle_AC_kill {D : Digraph V} {k : ℕ} {x y p q : V} (T : Finset V)
    (hExy : D.Adj x y) (hEyx : D.Adj y x) (hyT : y ∉ T) (hqT : q ∈ T)
    (hxp : D.Adj x p) (hyp : D.Adj y p) (hxq : D.Adj x q) (hqy : D.Adj q y)
    (hk : 4 ≤ k) : ¬ IsWalkFamilyFree D k 2 := by
  let alt := fun idx : ℕ ↦ if (k - 3 - idx) % 2 = 0 then x else y
  let w₀ : Fin (k + 1) → V := fun idx ↦
    if idx.val ≤ k - 3 then alt idx.val
    else if idx.val = k - 2 then q else if idx.val = k - 1 then y else p
  let w₁ : Fin (k + 1) → V := fun idx ↦
    if idx.val ≤ k - 3 then alt idx.val
    else if idx.val = k - 2 then y else if idx.val = k - 1 then x else p
  refine two_walks_of_seq (alt 0) p w₀ w₁ (fun heq ↦ ?_) ⟨?_, ?_, fun idx ↦ ?_⟩
      ⟨?_, ?_, fun idx ↦ ?_⟩
  · have hval := congrFun heq ⟨k - 2, by omega⟩
    simp only [w₀, w₁, show ¬ k - 2 ≤ k - 3 by omega, ↓reduceIte] at hval
    exact hyT (hval ▸ hqT)
  · simp [w₀]
  · simp [w₀, show ¬ k ≤ k - 3 by omega, show k ≠ k - 2 by omega, show k ≠ k - 1 by omega]
  · change D.Adj (w₀ ⟨idx.val, by omega⟩) (w₀ ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 ≤ k - 3
    · have h0 : idx.val ≤ k - 3 := by omega
      simp only [w₀, h0, h1, ↓reduceIte, alt]
      exact altBack_adj_of_lt hExy hEyx (by omega)
    · by_cases h0 : idx.val ≤ k - 3
      · have heq : idx.val = k - 3 := by omega
        simp only [w₀, heq, le_rfl, show k - 3 + 1 = k - 2 by omega,
          show ¬ k - 2 ≤ k - 3 by omega, ↓reduceIte, alt, Nat.sub_self]
        exact hxq
      · by_cases heq2 : idx.val = k - 2
        · simp only [w₀, heq2, show ¬ k - 2 ≤ k - 3 by omega, show k - 2 + 1 = k - 1 by omega,
            show ¬ k - 1 ≤ k - 3 by omega, show k - 1 ≠ k - 2 by omega, ↓reduceIte]
          exact hqy
        · have heq1 : idx.val = k - 1 := by omega
          simp only [w₀, heq1, show ¬ k - 1 ≤ k - 3 by omega, show k - 1 ≠ k - 2 by omega,
            show ¬ k - 1 + 1 ≤ k - 3 by omega, show k - 1 + 1 ≠ k - 2 by omega,
            show k - 1 + 1 ≠ k - 1 by omega, ↓reduceIte]
          exact hyp
  · simp [w₁]
  · simp [w₁, show ¬ k ≤ k - 3 by omega, show k ≠ k - 2 by omega, show k ≠ k - 1 by omega]
  · change D.Adj (w₁ ⟨idx.val, by omega⟩) (w₁ ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 ≤ k - 3
    · have h0 : idx.val ≤ k - 3 := by omega
      simp only [w₁, h0, h1, ↓reduceIte, alt]
      exact altBack_adj_of_lt hExy hEyx (by omega)
    · by_cases h0 : idx.val ≤ k - 3
      · have heq : idx.val = k - 3 := by omega
        simp only [w₁, heq, le_rfl, show k - 3 + 1 = k - 2 by omega,
          show ¬ k - 2 ≤ k - 3 by omega, ↓reduceIte, alt, Nat.sub_self]
        exact hExy
      · by_cases heq2 : idx.val = k - 2
        · simp only [w₁, heq2, show ¬ k - 2 ≤ k - 3 by omega, show k - 2 + 1 = k - 1 by omega,
            show ¬ k - 1 ≤ k - 3 by omega, show k - 1 ≠ k - 2 by omega, ↓reduceIte]
          exact hEyx
        · have heq1 : idx.val = k - 1 := by omega
          simp only [w₁, heq1, show ¬ k - 1 ≤ k - 3 by omega, show k - 1 ≠ k - 2 by omega,
            show ¬ k - 1 + 1 ≤ k - 3 by omega, show k - 1 + 1 ≠ k - 2 by omega,
            show k - 1 + 1 ≠ k - 1 by omega, ↓reduceIte]
          exact hxp

private lemma twoCycle_A2_kill {D : Digraph V} {k : ℕ} {u v a b : V} (T : Finset V)
    (huT : u ∉ T) (hvT : v ∉ T) (haT : a ∈ T)
    (huv : D.Adj u v) (hvu : D.Adj v u) (hua : D.Adj u a) (hva : D.Adj v a)
    (hub : D.Adj u b) (hvb : D.Adj v b) (hab : D.Adj a b) (hk : 4 ≤ k) :
    ¬ IsWalkFamilyFree D k 2 := by
  let w₀ : Fin (k + 1) → V := fun idx ↦
    if idx.val ≤ k - 2 then (if idx.val % 2 = 0 then u else v)
    else if idx.val = k - 1 then a else b
  let w₁ : Fin (k + 1) → V := fun idx ↦
    if idx.val ≤ k - 1 then (if idx.val % 2 = 0 then u else v) else b
  refine two_walks_of_seq u b w₀ w₁ (fun heq ↦ ?_) ⟨?_, ?_, fun idx ↦ ?_⟩ ⟨?_, ?_, fun idx ↦ ?_⟩
  · have hval := congrFun heq ⟨k - 1, by omega⟩
    simp only [w₀, w₁, show ¬ k - 1 ≤ k - 2 by omega, le_rfl, ↓reduceIte] at hval
    split_ifs at hval <;> [exact huT (hval ▸ haT); exact hvT (hval ▸ haT)]
  · simp [w₀]
  · simp [w₀, show ¬ k ≤ k - 2 by omega, show k ≠ k - 1 by omega]
  · change D.Adj (w₀ ⟨idx.val, by omega⟩) (w₀ ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 ≤ k - 2
    · simp only [w₀, show idx.val ≤ k - 2 by omega, h1, ↓reduceIte]
      exact altFwd_adj huv hvu idx.val
    · by_cases h0 : idx.val ≤ k - 2
      · have heq : idx.val = k - 2 := by omega
        simp only [w₀, heq, le_rfl, show k - 2 + 1 = k - 1 by omega,
          show ¬ k - 1 ≤ k - 2 by omega, ↓reduceIte]
        split_ifs <;> [exact hua; exact hva]
      · have heq : idx.val = k - 1 := by omega
        simp only [w₀, heq, show ¬ k - 1 ≤ k - 2 by omega, show ¬ k - 1 + 1 ≤ k - 2 by omega,
          show k - 1 + 1 ≠ k - 1 by omega, ↓reduceIte]
        exact hab
  · simp [w₁]
  · simp [w₁, show ¬ k ≤ k - 1 by omega]
  · change D.Adj (w₁ ⟨idx.val, by omega⟩) (w₁ ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 ≤ k - 1
    · simp only [w₁, show idx.val ≤ k - 1 by omega, h1, ↓reduceIte]
      exact altFwd_adj huv hvu idx.val
    · have heq : idx.val = k - 1 := by omega
      simp only [w₁, heq, le_rfl, show ¬ k - 1 + 1 ≤ k - 1 by omega, ↓reduceIte]
      split_ifs <;> [exact hub; exact hvb]

private lemma twoCycle_same_dir_nontrans {D : Digraph V} {k : ℕ} {u v : V} (T : Finset V)
    (huT : u ∉ T) (hvT : v ∉ T) (huv : D.Adj u v) (hvu : D.Adj v u)
    (C₃ : D.IndexedCycle 3) (hC₃ : ∀ j : Fin 3, C₃.vertex j ∈ T)
    (hu : ∀ j : Fin 3, D.Adj u (C₃.vertex j)) (hv : ∀ j : Fin 3, D.Adj v (C₃.vertex j))
    (hk : 4 ≤ k) : ¬ IsWalkFamilyFree D k 2 := by
  let w₀ : Fin (k + 1) → V := fun idx ↦
    if idx.val ≤ k - 4 then (if idx.val % 2 = 0 then u else v)
    else IndexedCycle.walkVertex C₃ 0 (idx.val - (k - 3))
  let w₁ : Fin (k + 1) → V := fun idx ↦
    if idx.val ≤ k - 1 then (if idx.val % 2 = 0 then u else v) else C₃.vertex 0
  refine two_walks_of_seq u (C₃.vertex 0) w₀ w₁ (fun heq ↦ ?_) ⟨?_, ?_, fun idx ↦ ?_⟩
      ⟨?_, ?_, fun idx ↦ ?_⟩
  · have hval := congrFun heq ⟨k - 1, by omega⟩
    simp only [w₀, w₁, show ¬ k - 1 ≤ k - 4 by omega, le_rfl, ↓reduceIte] at hval
    have hmemT : IndexedCycle.walkVertex C₃ 0 (k - 1 - (k - 3)) ∈ T := hC₃ _
    rw [hval] at hmemT
    split_ifs at hmemT <;> [exact huT hmemT; exact hvT hmemT]
  · simp [w₀]
  · simp only [w₀, Fin.val_last, show ¬ k ≤ k - 4 by omega, ↓reduceIte]
    rw [show k - (k - 3) = 3 by omega]
    simpa using IndexedCycle.walkVertex_mul C₃ 0 1
  · change D.Adj (w₀ ⟨idx.val, by omega⟩) (w₀ ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 ≤ k - 4
    · simp only [w₀, show idx.val ≤ k - 4 by omega, h1, ↓reduceIte]
      exact altFwd_adj huv hvu idx.val
    · by_cases h0 : idx.val ≤ k - 4
      · have heq : idx.val = k - 4 := by omega
        simp only [w₀, heq, le_rfl, ↓reduceIte, show ¬ k - 4 + 1 ≤ k - 4 by omega,
          show k - 4 + 1 - (k - 3) = 0 by omega, IndexedCycle.walkVertex_zero C₃]
        split_ifs <;> [exact hu 0; exact hv 0]
      · simp only [w₀, h0, h1, ↓reduceIte, show idx.val + 1 - (k - 3) = (idx.val - (k - 3)) + 1
          by omega]
        exact IndexedCycle.adj_walkVertex C₃ 0 _
  · simp [w₁]
  · simp [w₁, show ¬ k ≤ k - 1 by omega]
  · change D.Adj (w₁ ⟨idx.val, by omega⟩) (w₁ ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 ≤ k - 1
    · simp only [w₁, show idx.val ≤ k - 1 by omega, h1, ↓reduceIte]
      exact altFwd_adj huv hvu idx.val
    · have heq : idx.val = k - 1 := by omega
      simp only [w₁, heq, le_rfl, show ¬ k - 1 + 1 ≤ k - 1 by omega, ↓reduceIte]
      split_ifs <;> [exact hu 0; exact hv 0]

private lemma twoCycle_opp_nontrans {D : Digraph V} {k : ℕ} {x y : V} (T : Finset V)
    (hxT : x ∉ T) (hyT : y ∉ T) (hxy_ne : x ≠ y) (hyx : D.Adj y x)
    (C₃ : D.IndexedCycle 3) (hC₃ : ∀ j : Fin 3, C₃.vertex j ∈ T)
    (hx_out : ∀ j : Fin 3, D.Adj x (C₃.vertex j))
    (hy_in : ∀ j : Fin 3, D.Adj (C₃.vertex j) y) (hk : 3 ≤ k) :
    ¬ IsWalkFamilyFree D k 2 := by
  have hne01 : C₃.vertex 0 ≠ C₃.vertex 1 := C₃.injective.ne (by decide)
  have hx1 : x ≠ C₃.vertex 1 := fun h ↦ hxT (h ▸ hC₃ 1)
  let mkC (j : Fin 3) : D.IndexedCycle 3 :=
    ⟨fun r ↦ match r with | 0 => x | 1 => C₃.vertex j | 2 => y,
      fun a b h ↦ by
        have hxj : x ≠ C₃.vertex j := fun heq ↦ hxT (heq ▸ hC₃ j)
        have hyj : y ≠ C₃.vertex j := fun heq ↦ hyT (heq ▸ hC₃ j)
        fin_cases a <;> fin_cases b <;> simp_all,
      fun r ↦ by fin_cases r <;> [exact hx_out j; exact hy_in j; exact hyx]⟩
  have hneAB : (IndexedCycle.toDigraph (mkC 0)) ≠ (IndexedCycle.toDigraph (mkC 1)) := by
    intro heq
    have ha : (IndexedCycle.toDigraph (mkC 0)).Adj x (C₃.vertex 0) := ⟨0, rfl, rfl⟩
    rw [heq] at ha; obtain ⟨r, hr1, hr2⟩ := ha
    fin_cases r
    · exact hne01 hr2.symm
    · exact hx1 hr1.symm
    · exact hxy_ne.symm hr1
  exact not_isWalkFamilyFree_of_joint_indexedCycle (by decide) (by decide) (mkC 0) (mkC 1)
    hneAB ⟨0, 0, rfl⟩ (by simpa [(show Nat.lcm 3 3 = 3 by decide),
      (show Nat.clog 2 2 = 1 by decide)] using hk)

private lemma pure_on_threeCycle_of_free {D : Digraph V} {k : ℕ} (C₃ : D.IndexedCycle 3)
    (hfree : IsWalkFamilyFree D k 2) (hk : 3 ≤ k) {z : V}
    (hne_z : ∀ j : Fin 3, z ≠ C₃.vertex j)
    (hz : ∀ j : Fin 3, D.Adj z (C₃.vertex j) ∨ D.Adj (C₃.vertex j) z) :
    (∀ j : Fin 3, D.Adj z (C₃.vertex j)) ∨ (∀ j : Fin 3, D.Adj (C₃.vertex j) z) := by
  by_contra hmixed
  push Not at hmixed
  obtain ⟨⟨j₁, hnj₁⟩, ⟨j₂, hnj₂⟩⟩ := hmixed
  have hex_out : ∃ a : Fin 3, D.Adj z (C₃.vertex a) := ⟨j₂, (hz j₂).resolve_right hnj₂⟩
  have hex_in : ∃ b : Fin 3, D.Adj (C₃.vertex b) z := ⟨j₁, (hz j₁).resolve_left hnj₁⟩
  have hex_pair : ∃ a : Fin 3, D.Adj z (C₃.vertex a) ∧
      D.Adj (C₃.vertex ⟨(a.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) z := by
    by_contra hno
    push Not at hno
    obtain ⟨a₀, ha₀⟩ := hex_out
    have ha1 : D.Adj z (C₃.vertex ⟨(a₀.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) :=
      (hz _).resolve_right (hno a₀ ha₀)
    have ha2 : D.Adj z (C₃.vertex ⟨(((a₀.val + 1) % 3) + 1) % 3, Nat.mod_lt _ (by decide)⟩) :=
      (hz _).resolve_right (hno _ ha1)
    obtain ⟨b, hb⟩ := hex_in
    have hall : ∀ c : Fin 3, D.Adj z (C₃.vertex c) ∧ ¬ D.Adj (C₃.vertex c) z := by
      intro c
      have hc : D.Adj z (C₃.vertex c) := by fin_cases a₀ <;> fin_cases c <;> simp_all
      refine ⟨hc, fun hbc ↦ ?_⟩
      have hc_prev : D.Adj z (C₃.vertex ⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩) := by
        fin_cases c <;> fin_cases a₀ <;> simp_all
      have hc_succ : (⟨((c.val + 2) % 3 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = c := by
        fin_cases c <;> decide
      exact hno ⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ hc_prev (hc_succ ▸ hbc)
    exact (hall b).2 hb
  obtain ⟨a, ha, hb⟩ := hex_pair
  let a1 : Fin 3 := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  have hne01 : z ≠ C₃.vertex a := hne_z a
  have hne02 : z ≠ C₃.vertex a1 := hne_z a1
  have hne12 : C₃.vertex a ≠ C₃.vertex a1 := C₃.injective.ne (by fin_cases a <;> decide)
  let C' : D.IndexedCycle 3 :=
    ⟨fun r ↦ match r with | 0 => z | 1 => C₃.vertex a | 2 => C₃.vertex a1,
      fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all,
      fun r ↦ by fin_cases r <;> [exact ha; exact C₃.adj_step a; exact hb]⟩
  have hneC : IndexedCycle.toDigraph C' ≠ IndexedCycle.toDigraph C₃ := by
    intro heq
    have hadj : (IndexedCycle.toDigraph C').Adj z (C₃.vertex a) := ⟨0, rfl, rfl⟩
    rw [heq] at hadj
    obtain ⟨r, hr, -⟩ := hadj
    exact hne_z r hr.symm
  exact absurd hfree (not_isWalkFamilyFree_of_joint_indexedCycle (by decide) (by decide) C' C₃
    hneC ⟨1, a, rfl⟩ (by simpa [(show Nat.lcm 3 3 = 3 by decide),
      (show Nat.clog 2 2 = 1 by decide)] using hk))

/-- A directed `2`-cycle `{u, v}` joined completely to a disjoint tournament `T` of order `≥ 2`
prevents `\mathscr{F}_{k, 2}`-freeness for all `k ≥ 4`. -/
theorem not_isWalkFamilyFree_two_of_twoCycle_joined_tournament {D : Digraph V} {k : ℕ}
    {u v : V} (huv_ne : u ≠ v) (huv : D.Adj u v) (hvu : D.Adj v u) (T : Finset V)
    (huT : u ∉ T) (hvT : v ∉ T) (hT : (D.induce (T : Set V)).IsTournament)
    (hjoin : ∀ w ∈ T, (D.Adj u w ∨ D.Adj w u) ∧ (D.Adj v w ∨ D.Adj w v))
    (hcard : 2 ≤ #T) (hk : 4 ≤ k) :
    ¬ IsWalkFamilyFree D k 2 := by
  classical
  by_cases htrans : IsTrans (↥(T : Set V)) (D.induce (T : Set V)).Adj
  · let A := T.filter fun w ↦ D.Adj u w ∧ D.Adj v w
    let B := T.filter fun w ↦ D.Adj w u ∧ D.Adj w v
    let Cuv := T.filter fun w ↦ D.Adj u w ∧ D.Adj w v
    let Cvu := T.filter fun w ↦ D.Adj v w ∧ D.Adj w u
    have hTpart : T ⊆ A ∪ B ∪ Cuv ∪ Cvu := fun w hw ↦ by
      rcases hjoin w hw with ⟨h1 | h1, h2 | h2⟩ <;> simp [A, B, Cuv, Cvu, hw, h1, h2]
    by_cases hCuv2 : 2 ≤ #Cuv
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hCuv2)
      simp only [Cuv, mem_filter] at hx hy
      exact twoCycle_Cuv2_kill hxy huv hvu hx.2.1 hx.2.2 hy.2.1 hy.2.2 hk
    · by_cases hCvu2 : 2 ≤ #Cvu
      · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hCvu2)
        simp only [Cvu, mem_filter] at hx hy
        exact twoCycle_Cuv2_kill hxy hvu huv hx.2.1 hx.2.2 hy.2.1 hy.2.2 hk
      · by_cases hAB : A.Nonempty ∧ B.Nonempty
        · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hAB
          simp only [A, B, mem_filter] at ha hb
          let mkW (p q : V) : Fin (k + 1) → V := fun idx ↦
            if idx.val = 0 then b else if idx.val < k then
              (if (idx.val - 1) % 2 = 0 then p else q)
            else a
          have hspec : ∀ {p q : V}, D.Adj p q → D.Adj q p → D.Adj b p →
              D.Adj p a → D.Adj q a →
              mkW p q 0 = b ∧ mkW p q (Fin.last k) = a ∧
                ∀ idx : Fin k, D.Adj (mkW p q idx.castSucc) (mkW p q idx.succ) := by
            intro p q hpq hqp hbp hpa hqa
            refine ⟨by simp [mkW], by simp [mkW, show k ≠ 0 by omega], fun idx ↦ ?_⟩
            change D.Adj (mkW p q ⟨idx.val, by omega⟩) (mkW p q ⟨idx.val + 1, by omega⟩)
            by_cases h0 : idx.val = 0
            · simp [mkW, h0, show 1 < k by omega, hbp]
            · by_cases h1 : idx.val + 1 < k
              · simp only [mkW, h0, show idx.val < k by omega, h1, show idx.val + 1 ≠ 0 by omega,
                  ↓reduceIte, show idx.val + 1 - 1 = (idx.val - 1) + 1 by omega]
                exact altFwd_adj hpq hqp (idx.val - 1)
              · have heq : idx.val = k - 1 := by omega
                simp only [mkW, heq, show k - 1 ≠ 0 by omega, show k - 1 < k by omega,
                  show k - 1 + 1 ≠ 0 by omega, show ¬ k - 1 + 1 < k by omega, ↓reduceIte]
                split_ifs <;> [exact hpa; exact hqa]
          refine two_walks_of_seq b a (mkW u v) (mkW v u) (fun heq ↦ huv_ne ?_)
            (hspec huv hvu hb.2.1 ha.2.1 ha.2.2) (hspec hvu huv hb.2.2 ha.2.2 ha.2.1)
          have hval := congrFun heq ⟨1, by omega⟩
          simpa [mkW, show 1 < k by omega] using hval
        · by_cases hA_ne : A.Nonempty
          · have hB_empty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hB ↦ hAB ⟨hA_ne, hB⟩
            by_cases hCuv_ne : Cuv.Nonempty
            · obtain ⟨p, hp⟩ := hA_ne; obtain ⟨q, hq⟩ := hCuv_ne
              simp only [A, Cuv, mem_filter] at hp hq
              exact twoCycle_AC_kill T huv hvu hvT hq.1 hp.2.1 hp.2.2 hq.2.1 hq.2.2 hk
            · by_cases hCvu_ne : Cvu.Nonempty
              · obtain ⟨p, hp⟩ := hA_ne; obtain ⟨q, hq⟩ := hCvu_ne
                simp only [A, Cvu, mem_filter] at hp hq
                exact twoCycle_AC_kill T hvu huv huT hq.1 hp.2.2 hp.2.1 hq.2.1 hq.2.2 hk
              · have hA2 : 2 ≤ #A := by
                  have hCuv0 : Cuv = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCuv_ne
                  have hCvu0 : Cvu = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCvu_ne
                  exact hcard.trans (Finset.card_le_card fun w hw ↦ by
                    simpa [hB_empty, hCuv0, hCvu0] using hTpart hw)
                obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hA2)
                simp only [A, mem_filter] at ha hb
                have hne' : (⟨a, ha.1⟩ : ↥(T : Set V)) ≠ ⟨b, hb.1⟩ :=
                  fun h ↦ hab (congrArg Subtype.val h)
                rcases hT.adj_or_adj hne' with h | h
                · exact twoCycle_A2_kill T huT hvT ha.1 huv hvu ha.2.1 ha.2.2 hb.2.1 hb.2.2
                    (induce_adj.mp h) hk
                · exact twoCycle_A2_kill T huT hvT hb.1 huv hvu hb.2.1 hb.2.2 ha.2.1 ha.2.2
                    (induce_adj.mp h) hk
          · have hA_empty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA_ne
            by_cases hB_ne : B.Nonempty
            · by_cases hCuv_ne : Cuv.Nonempty
              · obtain ⟨p, hp⟩ := hB_ne; obtain ⟨q, hq⟩ := hCuv_ne
                simp only [B, Cuv, mem_filter] at hp hq
                rw [← isWalkFamilyFree_reverse_iff]
                exact twoCycle_AC_kill T (D := D.reverse) huv hvu huT hq.1 hp.2.2 hp.2.1 hq.2.2
                  hq.2.1 hk
              · by_cases hCvu_ne : Cvu.Nonempty
                · obtain ⟨p, hp⟩ := hB_ne; obtain ⟨q, hq⟩ := hCvu_ne
                  simp only [B, Cvu, mem_filter] at hp hq
                  rw [← isWalkFamilyFree_reverse_iff]
                  exact twoCycle_AC_kill T (D := D.reverse) hvu huv hvT hq.1 hp.2.1 hp.2.2 hq.2.2
                    hq.2.1 hk
                · have hB2 : 2 ≤ #B := by
                    have hCuv0 : Cuv = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCuv_ne
                    have hCvu0 : Cvu = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCvu_ne
                    exact hcard.trans (Finset.card_le_card fun w hw ↦ by
                      simpa [hA_empty, hCuv0, hCvu0] using hTpart hw)
                  obtain ⟨a, ha, b, hb, hab⟩ :=
                    Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hB2)
                  simp only [B, mem_filter] at ha hb
                  have hne' : (⟨a, ha.1⟩ : ↥(T : Set V)) ≠ ⟨b, hb.1⟩ :=
                    fun h ↦ hab (congrArg Subtype.val h)
                  rw [← isWalkFamilyFree_reverse_iff]
                  rcases hT.adj_or_adj hne' with h | h
                  · exact twoCycle_A2_kill T huT hvT hb.1 (D := D.reverse) hvu huv hb.2.1 hb.2.2
                      ha.2.1 ha.2.2 (show D.reverse.Adj b a from induce_adj.mp h) hk
                  · exact twoCycle_A2_kill T huT hvT ha.1 (D := D.reverse) hvu huv ha.2.1 ha.2.2
                      hb.2.1 hb.2.2 (show D.reverse.Adj a b from induce_adj.mp h) hk
            · have hB_empty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB_ne
              have hle_sum : #T ≤ #Cuv + #Cvu := (Finset.card_le_card fun w hw ↦ by
                have hmem := hTpart hw
                simp only [hA_empty, hB_empty, Finset.empty_union, Finset.union_empty] at hmem
                exact hmem).trans (Finset.card_union_le Cuv Cvu)
              have hCuv1 : #Cuv = 1 := by omega
              have hCvu1 : #Cvu = 1 := by omega
              obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hCuv1
              obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hCvu1
              have hqmem : q ∈ Cuv := hq ▸ Finset.mem_singleton_self q
              have hrmem : r ∈ Cvu := hr ▸ Finset.mem_singleton_self r
              simp only [Cuv, Cvu, mem_filter] at hqmem hrmem
              have hqu : q ≠ u := fun h ↦ huT (h ▸ hqmem.1)
              have hqv : q ≠ v := fun h ↦ hvT (h ▸ hqmem.1)
              have hru : r ≠ u := fun h ↦ huT (h ▸ hrmem.1)
              have hrv : r ≠ v := fun h ↦ hvT (h ▸ hrmem.1)
              let C₃₁ : D.IndexedCycle 3 :=
                ⟨fun i ↦ match i with | 0 => u | 1 => q | 2 => v,
                  fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all,
                  fun i ↦ by fin_cases i <;> [exact hqmem.2.1; exact hqmem.2.2; exact hvu]⟩
              let C₃₂ : D.IndexedCycle 3 :=
                ⟨fun i ↦ match i with | 0 => v | 1 => r | 2 => u,
                  fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [huv_ne.symm],
                  fun i ↦ by fin_cases i <;> [exact hrmem.2.1; exact hrmem.2.2; exact huv]⟩
              have hneC : IndexedCycle.toDigraph C₃₁ ≠ IndexedCycle.toDigraph C₃₂ := by
                intro heqC
                have ha : (IndexedCycle.toDigraph C₃₁).Adj u q := ⟨0, rfl, rfl⟩
                rw [heqC] at ha
                obtain ⟨i, hi1, hi2⟩ := ha
                fin_cases i
                · exact huv_ne hi1.symm
                · exact hru hi1
                · exact hqv hi2.symm
              exact not_isWalkFamilyFree_of_joint_indexedCycle (by decide) (by decide) C₃₁ C₃₂
                hneC ⟨0, 2, rfl⟩ (by simpa [(show Nat.lcm 3 3 = 3 by decide),
                  (show Nat.clog 2 2 = 1 by decide)] using show 3 ≤ k by omega)
  · intro hfree
    obtain ⟨C₃, hC₃T⟩ := exists_threeCycle_in_finset_of_not_isTrans T hT htrans
    have hu_pure := pure_on_threeCycle_of_free (z := u) C₃ hfree (by omega)
      (fun j h ↦ huT (by rw [h]; exact hC₃T j)) fun j ↦ (hjoin (C₃.vertex j) (hC₃T j)).1
    have hv_pure := pure_on_threeCycle_of_free (z := v) C₃ hfree (by omega)
      (fun j h ↦ hvT (by rw [h]; exact hC₃T j)) fun j ↦ (hjoin (C₃.vertex j) (hC₃T j)).2
    rcases hu_pure with hu_out | hu_in <;> rcases hv_pure with hv_out | hv_in
    · exact twoCycle_same_dir_nontrans T huT hvT huv hvu C₃ hC₃T hu_out hv_out hk hfree
    · exact twoCycle_opp_nontrans T huT hvT huv_ne hvu C₃ hC₃T hu_out hv_in (by omega) hfree
    · exact twoCycle_opp_nontrans T hvT huT huv_ne.symm huv C₃ hC₃T hv_out hu_in (by omega) hfree
    · rw [← isWalkFamilyFree_reverse_iff] at hfree
      exact twoCycle_same_dir_nontrans T huT hvT hvu huv (IndexedCycle.reverse C₃)
        (fun j ↦ hC₃T j.rev)
        (fun j ↦ hu_in j.rev) (fun j ↦ hv_in j.rev) hk hfree

private lemma cycle_same_pair_kill {D : Digraph V} {p k : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ k)
    (T : Finset V) {a b : V} (hbT : b ∈ T) (hab : D.Adj a b)
    (C : D.IndexedCycle p) (hdisj : ∀ i : Fin p, C.vertex i ∉ T)
    (ha_adj : ∀ i : Fin p, D.Adj a (C.vertex i)) (hb_adj : ∀ i : Fin p, D.Adj b (C.vertex i)) :
    ¬ IsWalkFamilyFree D k 2 := by
  let i₀ : Fin p := ⟨0, hp⟩
  let w₀ : Fin (k + 1) → V := fun idx ↦
    if idx.val = 0 then a
    else if idx.val = 1 then b
    else IndexedCycle.walkVertexBack C i₀ (k - 2) (idx.val - 2)
  let w₁ : Fin (k + 1) → V := fun idx ↦
    if idx.val = 0 then a
    else IndexedCycle.walkVertexBack C i₀ (k - 1) (idx.val - 1)
  refine two_walks_of_seq a (C.vertex i₀) w₀ w₁ (fun heq ↦ ?_) ⟨?_, ?_, fun idx ↦ ?_⟩
      ⟨?_, ?_, fun idx ↦ ?_⟩
  · have hval := congrFun heq ⟨1, by omega⟩
    simp only [w₀, w₁, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hval
    obtain ⟨i, hi⟩ := IndexedCycle.walkVertex_mem_range C i₀ _
    exact hdisj i (hi ▸ hval ▸ hbT)
  · simp [w₀]
  · simp only [w₀, Fin.val_last, show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte]
    exact IndexedCycle.walkVertexBack_self C i₀ (k - 2)
  · change D.Adj (w₀ ⟨idx.val, by omega⟩) (w₀ ⟨idx.val + 1, by omega⟩)
    by_cases h0 : idx.val = 0
    · simp [w₀, h0, hab]
    · by_cases h1 : idx.val = 1
      · simp only [w₀, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, Nat.sub_self]
        exact hb_adj _
      · simp only [w₀, h0, h1, show idx.val + 1 ≠ 0 by omega, show idx.val + 1 ≠ 1 by omega,
          ↓reduceIte, show idx.val + 1 - 2 = idx.val - 2 + 1 by omega]
        exact IndexedCycle.adj_walkVertexBack C i₀ (k - 2) _
  · simp [w₁]
  · simp only [w₁, Fin.val_last, show k ≠ 0 by omega, ↓reduceIte]
    exact IndexedCycle.walkVertexBack_self C i₀ (k - 1)
  · change D.Adj (w₁ ⟨idx.val, by omega⟩) (w₁ ⟨idx.val + 1, by omega⟩)
    by_cases h0 : idx.val = 0
    · simp only [w₁, h0, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Nat.sub_self]
      exact ha_adj _
    · simp only [w₁, h0, show idx.val + 1 ≠ 0 by omega, ↓reduceIte,
        show idx.val + 1 - 1 = idx.val - 1 + 1 by omega]
      exact IndexedCycle.adj_walkVertexBack C i₀ (k - 1) _

private lemma cycle_opp_pair_kill {D : Digraph V} {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    {x y : V} (C : D.IndexedCycle p)
    (hx_out : ∀ i : Fin p, D.Adj x (C.vertex i)) (hy_in : ∀ i : Fin p, D.Adj (C.vertex i) y) :
    ¬ IsWalkFamilyFree D k 2 := by
  let mkW (j₀ : Fin p) : Fin (k + 1) → V := fun idx ↦
    if idx.val = 0 then x else if idx.val < k then IndexedCycle.walkVertex C j₀ (idx.val - 1) else y
  have hspec (j₀ : Fin p) : mkW j₀ 0 = x ∧ mkW j₀ (Fin.last k) = y ∧
      ∀ idx : Fin k, D.Adj (mkW j₀ idx.castSucc) (mkW j₀ idx.succ) := by
    refine ⟨by simp [mkW], by simp [mkW, show k ≠ 0 by omega], fun idx ↦ ?_⟩
    change D.Adj (mkW j₀ ⟨idx.val, by omega⟩) (mkW j₀ ⟨idx.val + 1, by omega⟩)
    by_cases h0 : idx.val = 0
    · simp [mkW, h0, show 1 < k by omega, hx_out j₀]
    · by_cases h1 : idx.val + 1 < k
      · simp only [mkW, h0, h1, show idx.val < k by omega, show idx.val + 1 ≠ 0 by omega,
          ↓reduceIte, show idx.val + 1 - 1 = idx.val - 1 + 1 by omega]
        exact IndexedCycle.adj_walkVertex C j₀ _
      · have heq : idx.val = k - 1 := by omega
        simp only [mkW, heq, show k - 1 ≠ 0 by omega, show k - 1 < k by omega,
          show k - 1 + 1 ≠ 0 by omega, show ¬ k - 1 + 1 < k by omega, ↓reduceIte]
        obtain ⟨i, hi⟩ := IndexedCycle.walkVertex_mem_range C j₀ (k - 1 - 1)
        exact hi ▸ hy_in i
  refine two_walks_of_seq x y (mkW ⟨0, by omega⟩) (mkW ⟨1, by omega⟩) (fun heq ↦ ?_)
    (hspec ⟨0, by omega⟩) (hspec ⟨1, by omega⟩)
  have hval := congrFun heq ⟨1, by omega⟩
  simp only [mkW, show (1 : ℕ) ≠ 0 by decide, show 1 < k by omega, ↓reduceIte,
    Nat.sub_self, IndexedCycle.walkVertex_zero C] at hval
  have h01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  exact C.injective.ne h01 hval

/-- A directed `3`-cycle `C` joined completely to a disjoint tournament `T` of order `≥ 2`
prevents `\mathscr{F}_{k, 2}`-freeness for all `k ≥ 3`. -/
theorem not_isWalkFamilyFree_two_of_threeCycle_joined_tournament {D : Digraph V} {k : ℕ}
    (C : D.IndexedCycle 3) (T : Finset V) (hdisj : ∀ i : Fin 3, C.vertex i ∉ T)
    (hT : (D.induce (T : Set V)).IsTournament)
    (hjoin : ∀ (i : Fin 3) (x : V), x ∈ T → D.Adj (C.vertex i) x ∨ D.Adj x (C.vertex i))
    (hcard : 2 ≤ #T) (hk : 3 ≤ k) :
    ¬ IsWalkFamilyFree D k 2 := by
  classical
  intro hfree
  have hpure : ∀ x ∈ T, (∀ i : Fin 3, D.Adj x (C.vertex i)) ∨
      (∀ i : Fin 3, D.Adj (C.vertex i) x) := fun x hxT ↦
    pure_on_threeCycle_of_free C hfree hk (fun j h ↦ hdisj j (h.symm ▸ hxT))
      fun j ↦ (hjoin j x hxT).symm
  obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hcard)
  wlog hxy : D.Adj x y generalizing x y
  · have hne' : (⟨x, hx⟩ : ↥(T : Set V)) ≠ ⟨y, hy⟩ := fun h ↦ hxy_ne (congrArg Subtype.val h)
    exact this y hy x hx hxy_ne.symm (induce_adj.mp ((hT.adj_or_adj hne').resolve_left
      fun h ↦ hxy (induce_adj.mp h)))
  rcases hpure x hx with hx_out | hx_in <;> rcases hpure y hy with hy_out | hy_in
  · exact cycle_same_pair_kill (by decide) (by omega) T hy hxy C hdisj hx_out hy_out hfree
  · exact cycle_opp_pair_kill (by decide) (by omega) C hx_out hy_in hfree
  · have h01 : C.vertex 0 ≠ C.vertex 1 := C.injective.ne (by decide)
    have hx0 : C.vertex 0 ≠ x := fun h ↦ hdisj 0 (h ▸ hx)
    have hy0 : C.vertex 0 ≠ y := fun h ↦ hdisj 0 (h ▸ hy)
    have hx1 : C.vertex 1 ≠ x := fun h ↦ hdisj 1 (h ▸ hx)
    have hy1 : C.vertex 1 ≠ y := fun h ↦ hdisj 1 (h ▸ hy)
    let C₁ : D.IndexedCycle 3 :=
      ⟨fun i ↦ match i with | 0 => C.vertex 0 | 1 => x | 2 => y,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [hxy_ne.symm],
        fun i ↦ by fin_cases i <;> [exact hx_in 0; exact hxy; exact hy_out 0]⟩
    let C₂ : D.IndexedCycle 3 :=
      ⟨fun i ↦ match i with | 0 => C.vertex 1 | 1 => x | 2 => y,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [hxy_ne.symm],
        fun i ↦ by fin_cases i <;> [exact hx_in 1; exact hxy; exact hy_out 1]⟩
    have hneC : IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂ := by
      intro heq
      have ha : (IndexedCycle.toDigraph C₁).Adj (C.vertex 0) x := ⟨0, rfl, rfl⟩
      rw [heq] at ha; obtain ⟨i, hi1, hi2⟩ := ha
      fin_cases i
      · exact h01 hi1.symm
      · exact hx0 hi1.symm
      · exact hx1 hi2
    exact absurd hfree (not_isWalkFamilyFree_of_joint_indexedCycle (by decide) (by decide) C₁ C₂
      hneC ⟨1, 1, rfl⟩ (by simpa [(show Nat.lcm 3 3 = 3 by decide),
        (show Nat.clog 2 2 = 1 by decide)] using hk))
  · rw [← isWalkFamilyFree_reverse_iff] at hfree
    exact cycle_same_pair_kill (by decide) (by omega) T hx hxy (IndexedCycle.reverse C)
      (fun i ↦ hdisj i.rev)
      (fun i ↦ hy_in i.rev) (fun i ↦ hx_in i.rev) hfree

/-- A shortest directed cycle `C` of length `p ≥ 4` (`(p : ℕ∞) ≤ D.egirth`) joined completely to
a disjoint tournament `T` of order `≥ 2` prevents `\mathscr{F}_{k, 2}`-freeness for all `k ≥ 2`.
-/
theorem not_isWalkFamilyFree_two_of_shortest_cycle_joined_tournament {D : Digraph V}
    {p k : ℕ} (hp : 4 ≤ p) (hmin : (p : ℕ∞) ≤ D.egirth) (C : D.IndexedCycle p) (T : Finset V)
    (hdisj : ∀ i : Fin p, C.vertex i ∉ T) (hT : (D.induce (T : Set V)).IsTournament)
    (hjoin : ∀ (i : Fin p) (x : V), x ∈ T → D.Adj (C.vertex i) x ∨ D.Adj x (C.vertex i))
    (hcard : 2 ≤ #T) (hk : 2 ≤ k) :
    ¬ IsWalkFamilyFree D k 2 := by
  classical
  have hno2 : ∀ {a b : V}, a ≠ b → ¬ (D.Adj a b ∧ D.Adj b a) := by
    intro a b hab ⟨h1, h2⟩
    let C₂ : D.IndexedCycle 2 :=
      ⟨fun i ↦ if i = 0 then a else b,
        fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [hab.symm],
        fun i ↦ by fin_cases i <;> [exact h1; exact h2]⟩
    have heg : D.egirth ≤ (2 : ℕ) :=
      egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr ⟨2, by decide, le_rfl, ⟨C₂⟩⟩
    have hp2 : p ≤ 2 := by exact_mod_cast hmin.trans heg
    omega
  have hno3 : ∀ {a b c : V}, a ≠ b → b ≠ c → a ≠ c → ¬ (D.Adj a b ∧ D.Adj b c ∧ D.Adj c a) := by
    intro a b c hab hbc hac ⟨h1, h2, h3⟩
    let C₃ : D.IndexedCycle 3 :=
      ⟨fun i ↦ match i with | 0 => a | 1 => b | 2 => c,
        fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all,
        fun i ↦ by fin_cases i <;> [exact h1; exact h2; exact h3]⟩
    have heg : D.egirth ≤ (3 : ℕ) :=
      egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr ⟨3, by decide, le_rfl, ⟨C₃⟩⟩
    have hp3 : p ≤ 3 := by exact_mod_cast hmin.trans heg
    omega
  have hpure : ∀ x ∈ T, (∀ i : Fin p, D.Adj x (C.vertex i)) ∨
      (∀ i : Fin p, D.Adj (C.vertex i) x) := by
    intro x hxT
    by_contra hmixed
    push Not at hmixed
    obtain ⟨⟨j₁, hnj₁⟩, ⟨j₂, hnj₂⟩⟩ := hmixed
    have hx_out : D.Adj x (C.vertex j₂) := (hjoin j₂ x hxT).resolve_left hnj₂
    have hx_in : D.Adj (C.vertex j₁) x := (hjoin j₁ x hxT).resolve_right hnj₁
    have hex_pair : ∃ a : Fin p, D.Adj x (C.vertex a) ∧
        D.Adj (C.vertex ⟨(a.val + 1) % p, Nat.mod_lt _ (by omega)⟩) x := by
      by_contra hno
      push Not at hno
      have hall : ∀ r : ℕ, D.Adj x (C.vertex ⟨(j₂.val + r) % p, Nat.mod_lt _ (by omega)⟩) := by
        intro r
        induction r with
        | zero => simpa [Nat.mod_eq_of_lt j₂.isLt] using hx_out
        | succ r ih =>
          let cur : Fin p := ⟨(j₂.val + r) % p, Nat.mod_lt _ (by omega)⟩
          let nxt : Fin p := ⟨(cur.val + 1) % p, Nat.mod_lt _ (by omega)⟩
          have hnxt : nxt = ⟨(j₂.val + (r + 1)) % p, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            change ((j₂.val + r) % p + 1) % p = (j₂.val + (r + 1)) % p
            rw [Nat.mod_add_mod, add_assoc]
          rw [← hnxt]
          exact (hjoin nxt x hxT).resolve_left (hno cur ih)
      let r₁ := (j₁.val + p - j₂.val) % p
      have hr₁_eq : (⟨(j₂.val + r₁) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = j₁ := by
        apply Fin.ext
        have := j₁.isLt; have := j₂.isLt
        dsimp only [r₁]
        rw [Nat.add_mod_mod, show j₂.val + (j₁.val + p - j₂.val) = j₁.val + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hx_j₁ : D.Adj x (C.vertex j₁) := hr₁_eq ▸ hall r₁
      exact hno2 (fun h ↦ hdisj j₁ (by rw [← h]; exact hxT)) ⟨hx_j₁, hx_in⟩
    obtain ⟨a, ha, hb⟩ := hex_pair
    let a1 : Fin p := ⟨(a.val + 1) % p, Nat.mod_lt _ (by omega)⟩
    have ha1_ne : a ≠ a1 := by
      intro h; have hval := congrArg Fin.val h; have := a.isLt
      by_cases hlast : a.val + 1 < p
      · change a.val = (a.val + 1) % p at hval; rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · change a.val = (a.val + 1) % p at hval
        rw [show a.val + 1 = p by omega, Nat.mod_self] at hval; omega
    exact hno3 (fun h ↦ hdisj a (by rw [← h]; exact hxT)) (C.injective.ne ha1_ne)
      (fun h ↦ hdisj a1 (by rw [← h]; exact hxT)) ⟨ha, C.adj_step a, hb⟩
  obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hcard)
  wlog hxy : D.Adj x y generalizing x y
  · have hne' : (⟨x, hx⟩ : ↥(T : Set V)) ≠ ⟨y, hy⟩ := fun h ↦ hxy_ne (congrArg Subtype.val h)
    exact this y hy x hx hxy_ne.symm (induce_adj.mp ((hT.adj_or_adj hne').resolve_left
      fun h ↦ hxy (induce_adj.mp h)))
  rcases hpure x hx with hx_out | hx_in <;> rcases hpure y hy with hy_out | hy_in
  · exact cycle_same_pair_kill (by omega) hk T hy hxy C hdisj hx_out hy_out
  · exact cycle_opp_pair_kill (by omega) hk C hx_out hy_in
  · exact (hno3 (fun h ↦ hdisj ⟨0, by omega⟩ (by rw [h]; exact hx)) hxy_ne
      (fun h ↦ hdisj ⟨0, by omega⟩ (by rw [h]; exact hy))
      ⟨hx_in ⟨0, by omega⟩, hxy, hy_out ⟨0, by omega⟩⟩).elim
  · rw [← isWalkFamilyFree_reverse_iff]
    exact cycle_same_pair_kill (by omega) hk T hx hxy (IndexedCycle.reverse C) (fun i ↦ hdisj i.rev)
      (fun i ↦ hy_in i.rev) (fun i ↦ hx_in i.rev)

end SmallCaseTOne

end Papers.arxiv_2106_00212
