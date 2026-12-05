module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02135.PodPairs

import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Exact Evaluations and Table 3 Orbit Witnesses for $\mathcal{POD}_{-2}$ (`arXiv:2103.02135`)

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of the
exact convolution formula `card_podPair`, the evaluation $pod_{-2}(5) = 18 = 6 \cdot 3$,
the non-vacuous $n = 5$ equidistribution witness, and the concrete orbit $O_1$ witnesses
`(5, ∅)`, `(4 + 1, ∅)`, and `(1, 4)` from Section 5 (Table `\ref{table-3}`) of Robert X. J. Hao,
*Combinatorial proofs of the Ramanujan type congruences modulo 3*, Discrete Mathematics (2022),
`arXiv:2103.02135` (`main.tex`).

## Main declarations

- `Papers.arxiv_2103_02135.card_podPair`, `Papers.arxiv_2103_02135.pod_pair_card_five`,
  `Papers.arxiv_2103_02135.pod_pair_nonvacuous_five`: exact count
  `Fintype.card (PodPair 5) = 18` and equal-sized residue classes modulo `3`.
- `Papers.arxiv_2103_02135.pod5Empty`, `Papers.arxiv_2103_02135.pod41Empty`,
  `Papers.arxiv_2103_02135.pod14`, `Papers.arxiv_2103_02135.pod_pair_table3_orbit_o1`:
  explicit orbit $O_1$ elements at `n = 5`, their `lambdaPodEquiv 5` images and $V_R$-ranks
  (`0`, `1`, `-1`), and the cyclic `vrOrbitEquiv` transitions.

## Source correspondence

Corresponds to `main.tex`, Section 5:
- Table `\ref{table-3}` (lines 734–839): `card_podPair`, `pod_pair_card_five`,
  `pod_pair_nonvacuous_five`, `pod5Empty`, `pod41Empty`, `pod14`, `pod_pair_table3_orbit_o1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Convolution Formula and $n = 5$ Enumeration -/

/-- Convolution cardinality formula for `Fintype.card (PodPair n)` via `Nat.Partition.podCount`. -/
theorem card_podPair (n : ℕ) :
    Fintype.card (PodPair n) =
      ∑ k ∈ Finset.range (n + 1), Nat.Partition.podCount k * Nat.Partition.podCount (n - k) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, ← Nat.Partition.podCount_def]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ Nat.Partition.podCount k * Nat.Partition.podCount (n - k)) (n + 1)

private theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  rw [← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (Nat.Partition.sort_parts_injective (n := 2))]
  have himg :
      (Finset.univ : Finset (Nat.Partition 2)).image (fun μ ↦ μ.parts.sort (· ≥ ·)) =
        {[2], [1, 1]} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨μ, hμ⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst hμ
      have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
      have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
      have hsum : (μ.parts.sort (· ≥ ·)).sum = 2 := Nat.Partition.sum_sort_parts μ
      generalize μ.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
    · rcases h with rfl | rfl
      · exact ⟨{ parts := ([2] : Multiset ℕ), parts_pos := by decide, parts_sum := by decide },
          by rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ (by decide)⟩
      · exact ⟨{ parts := ([1, 1] : Multiset ℕ), parts_pos := by decide, parts_sum := by decide },
          by rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ (by decide)⟩
  rw [himg]; decide

private theorem mem_image_oddDistincts_iff (k : ℕ) (l : List ℕ) :
    l ∈ (Nat.Partition.oddDistincts k).image (fun p ↦ p.parts.sort (· ≥ ·)) ↔
      l.Pairwise (· > ·) ∧ (∀ a ∈ l, 0 < a ∧ Odd a) ∧ l.sum = k := by
  simp only [Finset.mem_image, Nat.Partition.oddDistincts, Finset.mem_inter, Nat.Partition.odds,
    Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨p, ⟨hodd, hnd⟩, hp⟩ ↦ ?_, fun ⟨hpw, hpos, hsum⟩ ↦ ?_⟩
  · subst hp
    have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hnd' : (p.parts.sort (· ≥ ·)).Nodup := by
      rw [← Multiset.coe_nodup, Multiset.sort_eq]; exact hnd
    have hgt : (p.parts.sort (· ≥ ·)).Pairwise (· > ·) := by
      rw [List.pairwise_iff_getElem] at hs ⊢
      intro i j hi hj hij
      have hge := hs i j hi hj hij
      have hne : (p.parts.sort (· ≥ ·))[i] ≠ (p.parts.sort (· ≥ ·))[j] :=
        fun h ↦ absurd ((List.nodup_iff_injective_getElem.mp hnd')
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h) (by simp; omega)
      omega
    exact ⟨hgt, fun a ha ↦ ⟨p.parts_pos ((Multiset.mem_sort _).mp ha),
        Nat.not_even_iff_odd.mp (hodd a ((Multiset.mem_sort _).mp ha))⟩,
      Nat.Partition.sum_sort_parts p⟩
  · refine ⟨⟨(l : Multiset ℕ), fun ha ↦ (hpos _ (Multiset.mem_coe.mp ha)).1,
        by simpa using hsum⟩, ⟨fun a ha ↦ Nat.not_even_iff_odd.mpr (hpos a ha).2, ?_⟩, ?_⟩
    · simpa [Multiset.coe_nodup] using hpw.nodup
    · rw [Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (hpw.imp fun h ↦ Nat.le_of_lt h)

private theorem oddDistincts_card_eq_of_image {k : ℕ} (S : Finset (List ℕ))
    (hS : ∀ l : List ℕ,
      (l.Pairwise (· > ·) ∧ (∀ a ∈ l, 0 < a ∧ Odd a) ∧ l.sum = k) ↔ l ∈ S) :
    (Nat.Partition.oddDistincts k).card = S.card := by
  have himg : (Nat.Partition.oddDistincts k).image (fun p ↦ p.parts.sort (· ≥ ·)) = S := by
    ext l; rw [mem_image_oddDistincts_iff, hS]
  rw [← himg,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.Partition.sort_parts_injective h)]

private theorem oddDistincts_len_le_two {k : ℕ} (hk : k ≤ 5) {l : List ℕ}
    (hpw : l.Pairwise (· > ·)) (hpos : ∀ a ∈ l, 0 < a ∧ Odd a) (hsum : l.sum = k) :
    l.length ≤ 2 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp
  · simp
  · simp
  · have hpw1 := List.pairwise_cons.mp hpw
    have hpw2 := List.pairwise_cons.mp hpw1.2
    have ha := hpos a (by simp); have hb := hpos b (by simp); have hc := hpos c (by simp)
    have hab : a > b := hpw1.1 b (by simp); have hbc : b > c := hpw2.1 c (by simp)
    have hsum' : a + (b + (c + t.sum)) = k := by simpa using hsum
    rcases ha.2 with ⟨ma, hma⟩; rcases hb.2 with ⟨mb, hmb⟩; rcases hc.2 with ⟨mc, hmc⟩
    omega

private theorem card_oddDistincts_val {k : ℕ} (hk : k ≤ 5) :
    (Nat.Partition.oddDistincts k).card = if k = 2 then 0 else 1 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact (oddDistincts_card_eq_of_image {[]} fun l ↦ by
      refine ⟨fun ⟨_, hpos, hsum⟩ ↦ ?_,
        fun h ↦ by rw [Finset.mem_singleton] at h; subst h; decide⟩
      rcases l with _ | ⟨a, t⟩
      · simp
      · have ha := hpos a (by simp); rw [List.sum_cons] at hsum; omega)
  · exact (oddDistincts_card_eq_of_image {[1]} fun l ↦ by
      refine ⟨fun ⟨_, hpos, hsum⟩ ↦ ?_,
        fun h ↦ by rw [Finset.mem_singleton] at h; subst h; decide⟩
      rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp at hsum
      · have ha : a = 1 := by simpa using hsum
        subst ha; simp
      · have ha := hpos a (by simp); have hb := hpos b (by simp)
        rw [List.sum_cons, List.sum_cons] at hsum; omega)
  · exact (oddDistincts_card_eq_of_image ∅ fun l ↦ by
      refine ⟨fun ⟨hpw, hpos, hsum⟩ ↦ ?_, fun h ↦ by simp at h⟩
      have hlen := oddDistincts_len_le_two (by decide) hpw hpos hsum
      rcases l with _ | ⟨a, _ | ⟨b, _ | t⟩⟩
      · simp at hsum
      · have ha := (hpos a (by simp)).2; have heq : a = 2 := by simpa using hsum
        subst heq; exact absurd ha (by decide)
      · have ha := hpos a (by simp); have hb := hpos b (by simp)
        have hab : a > b := (List.pairwise_cons.mp hpw).1 b (by simp)
        have hs : a + b = 2 := by simpa using hsum
        rcases ha.2 with ⟨ma, hma⟩; rcases hb.2 with ⟨mb, hmb⟩; omega
      · simp at hlen)
  · exact (oddDistincts_card_eq_of_image {[3]} fun l ↦ by
      refine ⟨fun ⟨hpw, hpos, hsum⟩ ↦ ?_,
        fun h ↦ by rw [Finset.mem_singleton] at h; subst h; decide⟩
      have hlen := oddDistincts_len_le_two (by decide) hpw hpos hsum
      rcases l with _ | ⟨a, _ | ⟨b, _ | t⟩⟩
      · simp at hsum
      · have hs : a = 3 := by simpa using hsum
        subst hs; simp
      · have ha := hpos a (by simp); have hb := hpos b (by simp)
        have hab : a > b := (List.pairwise_cons.mp hpw).1 b (by simp)
        have hs : a + b = 3 := by simpa using hsum
        rcases ha.2 with ⟨ma, hma⟩; rcases hb.2 with ⟨mb, hmb⟩; omega
      · simp at hlen)
  · exact (oddDistincts_card_eq_of_image {[3, 1]} fun l ↦ by
      refine ⟨fun ⟨hpw, hpos, hsum⟩ ↦ ?_,
        fun h ↦ by rw [Finset.mem_singleton] at h; subst h; decide⟩
      have hlen := oddDistincts_len_le_two (by decide) hpw hpos hsum
      rcases l with _ | ⟨a, _ | ⟨b, _ | t⟩⟩
      · simp at hsum
      · have ha := (hpos a (by simp)).2; have hs : a = 4 := by simpa using hsum
        subst hs; exact absurd ha (by decide)
      · have ha := hpos a (by simp); have hb := hpos b (by simp)
        have hab : a > b := (List.pairwise_cons.mp hpw).1 b (by simp)
        have hs : a + b = 4 := by simpa using hsum
        rcases ha.2 with ⟨ma, hma⟩; rcases hb.2 with ⟨mb, hmb⟩
        have h13 : a = 3 ∧ b = 1 := by omega
        simp [h13.1, h13.2]
      · simp at hlen)
  · exact (oddDistincts_card_eq_of_image {[5]} fun l ↦ by
      refine ⟨fun ⟨hpw, hpos, hsum⟩ ↦ ?_,
        fun h ↦ by rw [Finset.mem_singleton] at h; subst h; decide⟩
      have hlen := oddDistincts_len_le_two (by decide) hpw hpos hsum
      rcases l with _ | ⟨a, _ | ⟨b, _ | t⟩⟩
      · simp at hsum
      · have hs : a = 5 := by simpa using hsum
        subst hs; simp
      · have ha := hpos a (by simp); have hb := hpos b (by simp)
        have hab : a > b := (List.pairwise_cons.mp hpw).1 b (by simp)
        have hs : a + b = 5 := by simpa using hsum
        rcases ha.2 with ⟨ma, hma⟩; rcases hb.2 with ⟨mb, hmb⟩; omega
      · simp at hlen)

private theorem podCount_val_le_five {n : ℕ} (hn : n ≤ 5) :
    Nat.Partition.podCount n =
      ∑ k ∈ Finset.range (n + 1),
        (if k = 2 then 0 else 1) *
          if Even (n - k) then if (n - k) / 2 = 2 then 2 else 1 else 0 := by
  rw [Nat.Partition.podCount_eq_sum_antidiagonal, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (Nat.Partition.oddDistincts a).card *
      if Even b then Fintype.card (Nat.Partition (b / 2)) else 0)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk5 : k ≤ 5 := by rw [Finset.mem_range] at hk; omega
  rw [card_oddDistincts_val hk5]
  by_cases hev : Even (n - k)
  · rw [ite_eq_left hev, ite_eq_left hev]
    have hm : (n - k) / 2 = 0 ∨ (n - k) / 2 = 1 ∨ (n - k) / 2 = 2 := by omega
    rcases hm with h | h | h <;> rw [h]
    · simp
    · simp
    · simp [card_partition_two]
  · simp [hev]

/-- Exact count of $\mathcal{POD}_{-2}^5$: $pod_{-2}(5) = 18 = 6 \cdot 3$. -/
theorem pod_pair_card_five : Fintype.card (PodPair 5) = 18 := by
  rw [card_podPair]
  have h0 := podCount_val_le_five (n := 0) (by decide)
  have h1 := podCount_val_le_five (n := 1) (by decide)
  have h2 := podCount_val_le_five (n := 2) (by decide)
  have h3 := podCount_val_le_five (n := 3) (by decide)
  have h4 := podCount_val_le_five (n := 4) (by decide)
  have h5 := podCount_val_le_five (n := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h0, h1, h2, h3, h4, h5]
  decide

/-- Non-vacuous intended-domain witness for $\mathcal{POD}_{-2}^5$: nonempty with `18 = 6 * 3`
elements, and each residue class of $r_V \pmod{3}$ has size `6`. -/
theorem pod_pair_nonvacuous_five (c : ZMod 3) :
    0 < Fintype.card (PodPair 5) ∧
      Fintype.card (PodPair 5) = 6 * 3 ∧
      Fintype.card { x : PodPair 5 // (vrRank (lambdaPodEquiv 5) x : ZMod 3) = c } = 6 := by
  have h18 : Fintype.card (PodPair 5) = 18 := pod_pair_card_five
  have heq := pod_pair_equidistribution_mod_three 1 c
  rw [show 3 * 1 + 2 = 5 from rfl, h18] at heq
  exact ⟨by omega, by omega, heq⟩

/-! ### Orbit $O_1$ Witnesses at $n = 5$ -/

private def partOfList (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a) : Nat.Partition l.sum where
  parts := (l : Multiset ℕ)
  parts_pos ha := hpos _ (Multiset.mem_coe.mp ha)
  parts_sum := Multiset.sum_coe l

private theorem partOfList_oddDistinctParts (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a)
    (hodd : ∀ a ∈ l, Odd a → (l : Multiset ℕ).count a ≤ 1) :
    partOfList l hpos ∈ Nat.Partition.oddDistinctParts l.sum :=
  Nat.Partition.mem_oddDistinctParts.mpr fun a ha ↦ hodd a (Multiset.mem_coe.mp ha)

private theorem partOfList_oddDistincts (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a)
    (hodd : ∀ a ∈ l, ¬ Even a) (hnd : l.Nodup) :
    partOfList l hpos ∈ Nat.Partition.oddDistincts l.sum :=
  Finset.mem_inter.mpr
    ⟨by simpa [Nat.Partition.odds, Nat.Partition.restricted, partOfList] using hodd,
     by simpa [Nat.Partition.distincts, partOfList] using hnd⟩

/-- Concrete bipartition `(5, ∅)` in $\mathcal{POD}_{-2}^5$. -/
def pod5Empty : PodPair 5 :=
  ⟨⟨5, by decide⟩,
    (⟨partOfList [5] (by decide), partOfList_oddDistinctParts [5] (by decide) (by decide)⟩,
     ⟨partOfList [] (by decide), partOfList_oddDistinctParts [] (by decide) (by decide)⟩)⟩

/-- Concrete bipartition `(4 + 1, ∅)` in $\mathcal{POD}_{-2}^5$. -/
def pod41Empty : PodPair 5 :=
  ⟨⟨5, by decide⟩,
    (⟨partOfList [4, 1] (by decide), partOfList_oddDistinctParts [4, 1] (by decide) (by decide)⟩,
     ⟨partOfList [] (by decide), partOfList_oddDistinctParts [] (by decide) (by decide)⟩)⟩

/-- Concrete bipartition `(1, 4)` in $\mathcal{POD}_{-2}^5$. -/
def pod14 : PodPair 5 :=
  ⟨⟨1, by decide⟩,
    (⟨partOfList [1] (by decide), partOfList_oddDistinctParts [1] (by decide) (by decide)⟩,
     ⟨partOfList [4] (by decide), partOfList_oddDistinctParts [4] (by decide) (by decide)⟩)⟩

private def oddSingleton (a₀ : ℕ) : { d // d ∈ Nat.Partition.oddDistincts (2 * a₀ + 1) } :=
  ⟨partOfList [2 * a₀ + 1] (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega),
   partOfList_oddDistincts [2 * a₀ + 1] _
     (fun x hx ⟨k, hk⟩ ↦ by
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
     (by simp)⟩

private def oddEmpty : { d // d ∈ Nat.Partition.oddDistincts 0 } :=
  ⟨partOfList [] (by decide), partOfList_oddDistincts [] (by decide) (by decide) (by decide)⟩

private theorem modifiedWright_singleton_odd (a₀ : ℕ)
    (d₂ : { d // d ∈ Nat.Partition.oddDistincts (2 * a₀ + 1 - (2 * a₀ + 1)) })
    (hd₂ : d₂.1.parts = 0) :
    let w := modifiedWrightEquiv (2 * a₀ + 1) ⟨⟨2 * a₀ + 1, by omega⟩, (oddSingleton a₀, d₂)⟩
    w.2.1.1.parts.sort (· ≥ ·) = (if a₀ = 0 then [] else [2 * a₀]) ∧ w.2.2.1 = 1 := by
  intro w
  let d₁ := oddSingleton a₀
  have hcore := modifiedWrightEquiv_apply_core (2 * a₀ + 1) ⟨2 * a₀ + 1, by omega⟩ d₁ d₂
  dsimp only at hcore
  let fa : Fin 1 → ℕ := ![a₀]
  let fb : Fin 0 → ℕ := Fin.elim0
  have ha : StrictAnti fa := Fin.strictAnti_iff_succ_lt.mpr (fun i ↦ Fin.elim0 i)
  have hb : StrictAnti fb := fun i ↦ Fin.elim0 i
  have hsum1 : ∑ i : Fin 1, (2 * fa i + 1) = 2 * a₀ + 1 := by
    rw [Fin.sum_univ_one]; dsimp [fa]
  have hsum2 : ∑ i : Fin 0, (2 * fb i + 1) = 0 := by simp
  have heq1 : oddDistinctsEquivStrictAnti (2 * a₀ + 1) d₁ = ⟨1, ⟨fa, ha, hsum1⟩⟩ := by
    rw [← (oddDistinctsEquivStrictAnti (2 * a₀ + 1)).eq_symm_apply]
    refine Subtype.ext (Nat.Partition.ext ?_)
    rw [oddDistinctsEquivStrictAnti_symm_parts fa ha hsum1, List.ofFn_succ, List.ofFn_zero]
    rfl
  have heq2 : oddDistinctsEquivStrictAnti (2 * a₀ + 1 - (2 * a₀ + 1)) d₂ =
      ⟨0, ⟨fb, hb, by simp⟩⟩ := by
    rw [← (oddDistinctsEquivStrictAnti (2 * a₀ + 1 - (2 * a₀ + 1))).eq_symm_apply]
    refine Subtype.ext (Nat.Partition.ext ?_)
    rw [oddDistinctsEquivStrictAnti_symm_parts fb hb (by simp), List.ofFn_zero]
    exact hd₂
  have hp1 : (⟨(oddDistinctsEquivStrictAnti (2 * a₀ + 1) d₁).1,
      ⟨(oddDistinctsEquivStrictAnti (2 * a₀ + 1) d₁).2.1,
       (oddDistinctsEquivStrictAnti (2 * a₀ + 1) d₁).2.2.1⟩⟩ :
        Σ l : ℕ, { a : Fin l → ℕ // StrictAnti a }) = ⟨1, ⟨fa, ha⟩⟩ := by rw [heq1]
  have hp2 : (⟨(oddDistinctsEquivStrictAnti (2 * a₀ + 1 - (2 * a₀ + 1)) d₂).1,
      ⟨(oddDistinctsEquivStrictAnti (2 * a₀ + 1 - (2 * a₀ + 1)) d₂).2.1,
       (oddDistinctsEquivStrictAnti (2 * a₀ + 1 - (2 * a₀ + 1)) d₂).2.2.1⟩⟩ :
        Σ l : ℕ, { a : Fin l → ℕ // StrictAnti a }) = ⟨0, ⟨fb, hb⟩⟩ := by rw [heq2]
  have hpair_eq :
      (⟨(oddDistinctsEquivStrictAnti (2 * a₀ + 1) d₁).1,
          ⟨(oddDistinctsEquivStrictAnti (2 * a₀ + 1) d₁).2.1,
           (oddDistinctsEquivStrictAnti (2 * a₀ + 1) d₁).2.2.1⟩⟩,
       ⟨(oddDistinctsEquivStrictAnti (2 * a₀ + 1 - (2 * a₀ + 1)) d₂).1,
          ⟨(oddDistinctsEquivStrictAnti (2 * a₀ + 1 - (2 * a₀ + 1)) d₂).2.1,
           (oddDistinctsEquivStrictAnti (2 * a₀ + 1 - (2 * a₀ + 1)) d₂).2.2.1⟩⟩) =
      ((⟨1, ⟨fa, ha⟩⟩, ⟨0, ⟨fb, hb⟩⟩) :
        (Σ l₁ : ℕ, { a : Fin l₁ → ℕ // StrictAnti a }) ×
        (Σ l₂ : ℕ, { b : Fin l₂ → ℕ // StrictAnti b })) := Prod.ext hp1 hp2
  have hpair := congrArg coreWrightEquiv hpair_eq
  have hcore1 : (coreWrightEquiv (⟨1, ⟨fa, ha⟩⟩, ⟨0, ⟨fb, hb⟩⟩)).1 = 1 := by
    rw [coreWrightEquiv_fst]; norm_num
  have hdia : (coreWrightEquiv (⟨1, ⟨fa, ha⟩⟩, ⟨0, ⟨fb, hb⟩⟩)).2 = _ :=
    (congrArg Prod.snd (coreWrightEquiv_of_le (by decide : 0 ≤ 1) fa ha fb hb)).trans
      (wrightDiagram_def _ _ _ _ _ _)
  have hrow0 : (coreWrightEquiv (⟨1, ⟨fa, ha⟩⟩, ⟨0, ⟨fb, hb⟩⟩)).2.rowLen 0 = a₀ := by
    rw [hdia, rowLen_prependTopRows_lt _ _ _ _ ⟨0, by decide⟩, wrightTopRows_apply]
    rfl
  have hrow1 : (coreWrightEquiv (⟨1, ⟨fa, ha⟩⟩, ⟨0, ⟨fb, hb⟩⟩)).2.rowLen 1 = 0 := by
    have hbot : ∀ {m₀ : ℕ} (a' : Fin (m₀ + 0) → ℕ) (ha' : StrictAnti a'),
        wrightFrobenius m₀ 0 a' fb ha' hb = ⊥ := fun a' ha' ↦
      YoungDiagram.durfeeLen_eq_zero_iff.mp
        ((congrArg YoungDiagram.durfeeLen (wrightFrobenius_def _ _ a' fb ha' hb)).trans
          (YoungDiagram.durfeeLen_ofFrobenius _ _ _ _))
    rw [hdia]
    exact (rowLen_prependTopRows_add _ _ _ _ 0).trans
      ((congrArg (·.rowLen 0) (hbot _ _)).trans (YoungDiagram.rowLen_bot 0))
  have hrl : (coreWrightEquiv (⟨1, ⟨fa, ha⟩⟩, ⟨0, ⟨fb, hb⟩⟩)).2.rowLens =
      if a₀ = 0 then [] else [a₀] := by
    by_cases ha0 : a₀ = 0
    · subst ha0
      rw [ite_eq_left rfl]
      have hcol : (coreWrightEquiv (⟨1, ⟨fa, ha⟩⟩, ⟨0, ⟨fb, hb⟩⟩)).2.colLen 0 = 0 := by
        refine Nat.eq_zero_of_not_pos fun hpos ↦ ?_
        have hm := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hpos)
        rw [hrow0] at hm; exact lt_irrefl 0 hm
      rw [YoungDiagram.rowLens, hcol, List.range_zero, List.map_nil]
    · rw [ite_eq_right ha0]
      have hcol : (coreWrightEquiv (⟨1, ⟨fa, ha⟩⟩, ⟨0, ⟨fb, hb⟩⟩)).2.colLen 0 = 1 := by
        refine le_antisymm ?_ (YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; omega)))
        by_contra! hgt
        have hm := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt)
        rw [hrow1] at hm; omega
      rw [YoungDiagram.rowLens, hcol, List.range_one, List.map_singleton, hrow0]
  refine ⟨?_, ?_⟩
  · change (modifiedWrightEquiv (2 * a₀ + 1) ⟨⟨2 * a₀ + 1, _⟩, (d₁, d₂)⟩).2.1.1.parts.sort
        (· ≥ ·) = _
    rw [hcore.2.1, hpair, hrl]
    split_ifs <;> simp
  · change (modifiedWrightEquiv (2 * a₀ + 1) ⟨⟨2 * a₀ + 1, _⟩, (d₁, d₂)⟩).2.2.1 = _
    rw [hcore.2.2, hpair, hcore1]

private theorem parts_eq_of_sort_eq {p : Multiset ℕ} {l : List ℕ}
    (h : p.sort (· ≥ ·) = l) : p = (l : Multiset ℕ) := by
  rw [← Multiset.sort_eq p (· ≥ ·), h]

/-- Orbit $O_1$ verification at `n = 5`: evaluations of `lambdaPodEquiv 5` on `pod5Empty`,
`pod41Empty`, and `pod14`, their $V_R$-ranks (`0`, `1`, `-1`), and the cyclic `vrOrbitEquiv`
transitions `pod5Empty ↦ pod41Empty ↦ pod14 ↦ pod5Empty`. -/
theorem pod_pair_table3_orbit_o1 :
    let v₁ := lambdaPodEquiv 5 pod5Empty
    let v₂ := lambdaPodEquiv 5 pod41Empty
    let v₃ := lambdaPodEquiv 5 pod14
    (v₁.head 0).1.parts = 0 ∧ (v₁.head 1).1.parts = 0 ∧
      (v₁.head 2).1.parts = ({4} : Multiset ℕ) ∧ (v₁.tail 0).1.1.parts = ({1} : Multiset ℕ) ∧
      (v₁.tail 0).1.2 = ∅ ∧ vrRank (lambdaPodEquiv 5) pod5Empty = 0 ∧
    (v₂.head 0).1.parts = ({4} : Multiset ℕ) ∧ (v₂.head 1).1.parts = 0 ∧
      (v₂.head 2).1.parts = 0 ∧ (v₂.tail 0).1.1.parts = ({1} : Multiset ℕ) ∧
      (v₂.tail 0).1.2 = ∅ ∧ vrRank (lambdaPodEquiv 5) pod41Empty = 1 ∧
    (v₃.head 0).1.parts = 0 ∧ (v₃.head 1).1.parts = ({4} : Multiset ℕ) ∧
      (v₃.head 2).1.parts = 0 ∧ (v₃.tail 0).1.1.parts = ({1} : Multiset ℕ) ∧
      (v₃.tail 0).1.2 = ∅ ∧ vrRank (lambdaPodEquiv 5) pod14 = -1 ∧
    vrOrbitEquiv (lambdaPodEquiv 5) pod5Empty = pod41Empty ∧
      vrOrbitEquiv (lambdaPodEquiv 5) pod41Empty = pod14 ∧
      vrOrbitEquiv (lambdaPodEquiv 5) pod14 = pod5Empty := by
  have h10 : ((lambdaPodEquiv 5 pod5Empty).head 0).1.parts = 0 := by
    rw [lambdaPodEquiv_head_zero_parts]; decide
  have h11 : ((lambdaPodEquiv 5 pod5Empty).head 1).1.parts = 0 := by
    rw [lambdaPodEquiv_head_one_parts]; decide
  have hr1 : vrRank (lambdaPodEquiv 5) pod5Empty = 0 := by
    rw [vrRank_def, vrRankOfVElement_def, h10, h11]; decide
  have h20 : ((lambdaPodEquiv 5 pod41Empty).head 0).1.parts = ({4} : Multiset ℕ) := by
    rw [lambdaPodEquiv_head_zero_parts]; decide
  have h21 : ((lambdaPodEquiv 5 pod41Empty).head 1).1.parts = 0 := by
    rw [lambdaPodEquiv_head_one_parts]; decide
  have hr2 : vrRank (lambdaPodEquiv 5) pod41Empty = 1 := by
    rw [vrRank_def, vrRankOfVElement_def, h20, h21]; decide
  have h30 : ((lambdaPodEquiv 5 pod14).head 0).1.parts = 0 := by
    rw [lambdaPodEquiv_head_zero_parts]; decide
  have h31 : ((lambdaPodEquiv 5 pod14).head 1).1.parts = ({4} : Multiset ℕ) := by
    rw [lambdaPodEquiv_head_one_parts]; decide
  have hr3 : vrRank (lambdaPodEquiv 5) pod14 = -1 := by
    rw [vrRank_def, vrRankOfVElement_def, h30, h31]; decide
  have hw5 := modifiedWright_singleton_odd 2 oddEmpty rfl
  have hw1 := modifiedWright_singleton_odd 0 oddEmpty rfl
  have ht1 := lambdaPodEquiv_head_two_and_tail pod5Empty (r := 5) (o := 5) (by decide)
    (le_refl 5) (oddSingleton 2) oddEmpty (by decide) (by decide)
  have ht2 := lambdaPodEquiv_head_two_and_tail pod41Empty (r := 1) (o := 1) (by decide)
    (le_refl 1) (oddSingleton 0) oddEmpty (by decide) (by decide)
  have ht3 := lambdaPodEquiv_head_two_and_tail pod14 (r := 1) (o := 1) (by decide)
    (le_refl 1) (oddSingleton 0) oddEmpty (by decide) (by decide)
  have h12 : ((lambdaPodEquiv 5 pod5Empty).head 2).1.parts = ({4} : Multiset ℕ) :=
    ht1.1.trans (parts_eq_of_sort_eq (by simpa using hw5.1))
  have h1t : ((lambdaPodEquiv 5 pod5Empty).tail 0).1.1.parts = ({1} : Multiset ℕ) := by
    rw [ht1.2.1, hw5.2, oddStaircaseParts_def]; decide
  have h1o : ((lambdaPodEquiv 5 pod5Empty).tail 0).1.2 = ∅ := by
    rw [ht1.2.2, hw5.2]; decide
  have h22 : ((lambdaPodEquiv 5 pod41Empty).head 2).1.parts = 0 :=
    ht2.1.trans (parts_eq_of_sort_eq (by simpa using hw1.1))
  have h2t : ((lambdaPodEquiv 5 pod41Empty).tail 0).1.1.parts = ({1} : Multiset ℕ) := by
    rw [ht2.2.1, hw1.2, oddStaircaseParts_def]; decide
  have h2o : ((lambdaPodEquiv 5 pod41Empty).tail 0).1.2 = ∅ := by
    rw [ht2.2.2, hw1.2]; decide
  have h32 : ((lambdaPodEquiv 5 pod14).head 2).1.parts = 0 :=
    ht3.1.trans (parts_eq_of_sort_eq (by simpa using hw1.1))
  have h3t : ((lambdaPodEquiv 5 pod14).tail 0).1.1.parts = ({1} : Multiset ℕ) := by
    rw [ht3.2.1, hw1.2, oddStaircaseParts_def]; decide
  have h3o : ((lambdaPodEquiv 5 pod14).tail 0).1.2 = ∅ := by
    rw [ht3.2.2, hw1.2]; decide
  have step_eq : ∀ {x y : PodPair 5},
      (∀ i : Fin 3, ∀ a ∈ ((lambdaPodEquiv 5 x).head i).1.parts, a % 3 = 1) →
      ((lambdaPodEquiv 5 x).head 0).1.parts = ((lambdaPodEquiv 5 y).head 1).1.parts →
      ((lambdaPodEquiv 5 x).head 1).1.parts = ((lambdaPodEquiv 5 y).head 2).1.parts →
      ((lambdaPodEquiv 5 x).head 2).1.parts = ((lambdaPodEquiv 5 y).head 0).1.parts →
      ((lambdaPodEquiv 5 x).tail 0).1.1.parts = ((lambdaPodEquiv 5 y).tail 0).1.1.parts →
      ((lambdaPodEquiv 5 x).tail 0).1.2 = ((lambdaPodEquiv 5 y).tail 0).1.2 →
      headModCount 1 (lambdaPodEquiv 5 x) = 1 →
      vrOrbitEquiv (lambdaPodEquiv 5) x = y := by
    intro x y hmod1 e0 e1 e2 et eo hm1
    rw [vrOrbitEquiv_apply, Equiv.symm_apply_eq]
    have h1nz : headModCount 1 (lambdaPodEquiv 5 x) % 3 ≠ 0 := by omega
    have htw : (lambdaPodEquiv 5 x).tailWeights = (lambdaPodEquiv 5 y).tailWeights :=
      funext fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        rw [← ((lambdaPodEquiv 5 x).tail 0).1.1.parts_sum, et,
          ((lambdaPodEquiv 5 y).tail 0).1.1.parts_sum]
    have htw' : (oHat (lambdaPodEquiv 5 x)).tailWeights = (lambdaPodEquiv 5 y).tailWeights :=
      (oHat_tailWeights _).trans htw
    have htail_eq : ∀ {tw₁ tw₂ : Fin 1 → ℕ} (htw : tw₁ = tw₂)
        (t₁ : ∀ i : Fin 1, V24PodTail i (tw₁ i)) (t₂ : ∀ i : Fin 1, V24PodTail i (tw₂ i)),
        (t₁ 0).1.1.parts = (t₂ 0).1.1.parts → (t₁ 0).1.2 = (t₂ 0).1.2 → t₁ ≍ t₂ := by
      intro tw₁ tw₂ htw' t₁ t₂ hp hs
      subst htw'
      exact heq_of_eq (funext fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i; exact OddStaircaseOverline.ext hp hs)
    refine VElement.eq_of_head_parts_eq (fun i ↦ ?_) htw'
      ((oHat_tail _).trans (htail_eq htw _ _ et eo))
    rw [oHat_head_parts_of_mod_one_ne_zero h1nz i,
      Multiset.filter_eq_nil.mpr (fun a ha ↦ by simp [hmod1 i a ha]),
      Multiset.filter_eq_self.mpr (fun a ha ↦ hmod1 (i - 1) a ha), zero_add]
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
    · obtain rfl : i = 0 := Fin.ext h; exact e2
    · obtain rfl : i = 1 := Fin.ext h; exact e0
    · obtain rfl : i = 2 := Fin.ext h; exact e1
  refine ⟨h10, h11, h12, h1t, h1o, hr1, h20, h21, h22, h2t, h2o, hr2,
    h30, h31, h32, h3t, h3o, hr3, ?_, ?_, ?_⟩
  · refine step_eq (fun i ↦ by fin_cases i <;> simp [h10, h11, h12])
      (h10.trans h21.symm) (h11.trans h22.symm) (h12.trans h20.symm)
      (h1t.trans h2t.symm) (h1o.trans h2o.symm) ?_
    rw [headModCount_def, Fin.sum_univ_three, h10, h11, h12]; decide
  · refine step_eq (fun i ↦ by fin_cases i <;> simp [h20, h21, h22])
      (h20.trans h31.symm) (h21.trans h32.symm) (h22.trans h30.symm)
      (h2t.trans h3t.symm) (h2o.trans h3o.symm) ?_
    rw [headModCount_def, Fin.sum_univ_three, h20, h21, h22]; decide
  · refine step_eq (fun i ↦ by fin_cases i <;> simp [h30, h31, h32])
      (h30.trans h11.symm) (h31.trans h12.symm) (h32.trans h10.symm)
      (h3t.trans h1t.symm) (h3o.trans h1o.symm) ?_
    rw [headModCount_def, Fin.sum_univ_three, h30, h31, h32]; decide

end Papers.arxiv_2103_02135
