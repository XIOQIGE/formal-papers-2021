module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Judit
   Nagy-György, Addisu Paulos, Chuanqi Xiao, Oscar Zamora, "Book free 3-uniform hypergraphs",
   arXiv:2110.01184v2, https://arxiv.org/abs/2110.01184, DOI:
   https://doi.org/10.1016/j.disc.2023.113828. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01184.Defs

import PaperLib.Combinatorics.Hypergraph.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2110_01184.RedHyperedges

/-!
# Blue-Rich Hyperedges, Linear Extraction, and Repaired Claim 7 for `arxiv-2110.01184`

Upper bound on the blue-rich subhypergraph $H_b = \mathrm{blueRichSubhypergraph}(H)$ in a
Berge-$B_k$-free `3`-uniform hypergraph (`main.tex:193-232`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Claim 6 (`codegree_blueRich_le`)**: every pair `{u, v}` (`u ≠ v`) has codegree at most
   `2 * k - 2` in `blueRichSubhypergraph H`.
2. **Linear and Berge-$C_3$-free extraction**:
   - `lemma_six_linear_extraction`: `blueRichSubhypergraph H` contains a linear subhypergraph `H'`
     with `#(blueRichSubhypergraph H).edges ≤ (6 * k - 8) * #H'.edges`.
   - `exists_isBergeFree_cycleGraph_three_of_isLinear_isBergeFree_bookGraph`: every linear
     Berge-$B_k$-free `3`-uniform hypergraph `H'` (`2 ≤ k`) contains a linear Berge-$C_3$-free
     subhypergraph `H''` with `#H'.edges ≤ (6 * k - 5) * #H''.edges` (using the two-matching lemma
     from `Papers.arxiv_2110_01184.RedHyperedges`).
   - `extract_isLinear_isBergeFree_cycleGraph_three`: combined extraction from
     `blueRichSubhypergraph H` with factor `(6 * k - 8) * (6 * k - 5)`.
3. **Repaired Claim 7 (`lemma_seven_blueRich_threshold`, `lemma_seven_blueRich_fn_threshold`,
   `lemma_seven_blueRich_unconditional`)**: threshold-explicit and unconditional $o(|V|^2)$ upper
   bounds on `#(blueRichSubhypergraph H).edges`.

## Source correspondence

- `main.tex` (`arXiv:2110.01184v2`):
  - `main.tex:193-214` (Claim 6): `codegree_blueRich_le`.
  - `main.tex:217-232` (Claim 7): `lemma_six_linear_extraction`,
    `exists_isBergeFree_cycleGraph_three_of_isLinear_isBergeFree_bookGraph`,
    `extract_isLinear_isBergeFree_cycleGraph_three`, `lemma_seven_blueRich_threshold`,
    `lemma_seven_blueRich_fn_threshold`, `lemma_seven_blueRich_unconditional`.

Note: Inside the proof of Claim 7 (`main.tex:225-232`), the intermediate bound of at most `k - 1`
Berge triangles on a hyperedge is disproved in `Papers/arxiv_2110_01184/Counterexamples.lean` and
documented in `README.md#formalization-notes`; this module proves the corrected `(6 * k - 5)`
extraction factor and `n₀(ε / ((6 * k - 8) * (6 * k - 5)))` threshold in place of
`n₀(ε / (6 * k^2 - 8 * k))` (`main.tex:164, 230`).
-/

public section

namespace Papers.arxiv_2110_01184

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

section LemmaSixCodegree

private lemma codegree_blueRich_le_zero {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph 0)) {u v : V} (huv : u ≠ v) :
    (blueRichSubhypergraph H).codegree {u, v} ≤ 0 := by
  by_contra! hpos
  rw [codegree_def, card_pos] at hpos
  obtain ⟨e₀, he₀f⟩ := hpos
  rcases mem_filter.mp he₀f with ⟨he₀H₂, huv_sub⟩
  have he₀H : e₀ ∈ H.edges := blueRichSubhypergraph_edges_subset H he₀H₂
  have hberge : H.ContainsBerge (bookGraph 0) := by
    rw [containsBerge_bookGraph_iff]
    refine ⟨u, v, huv, e₀, he₀H, huv_sub (mem_insert_self _ _),
      huv_sub (mem_insert_of_mem (mem_singleton_self _)), ∅, rfl, notMem_empty _,
      notMem_empty _, fun _ ↦ ∅, fun _ ↦ ∅, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  exact (isBergeFree_bookGraph_iff.mp hfree) hberge

private lemma codegree_blueRich_le_one {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph 1)) {u v : V} :
    (blueRichSubhypergraph H).codegree {u, v} ≤ 0 := by
  by_contra! hpos
  rw [codegree_def, card_pos] at hpos
  obtain ⟨e₁, he₁f⟩ := hpos
  rcases mem_blueRichSubhypergraph_edges_iff.mp (mem_filter.mp he₁f).1 with ⟨he₁H, hblue⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp hblue
  rcases mem_filter.mp hp₁ with ⟨hp₁_pow, hp₁_cod⟩
  rcases mem_filter.mp hp₂ with ⟨hp₂_pow, hp₂_cod⟩
  rcases mem_powersetCard.mp hp₁_pow with ⟨hp₁_sub, hp₁_card⟩
  rcases mem_powersetCard.mp hp₂_pow with ⟨hp₂_sub, hp₂_card⟩
  have hcard_union : #(p₁ ∪ p₂) ≤ 3 :=
    (card_le_card (union_subset hp₁_sub hp₂_sub)).trans_eq (H.edge_card e₁ he₁H)
  have hcard_inter : 1 ≤ #(p₁ ∩ p₂) := by have h := card_union_add_card_inter p₁ p₂; omega
  obtain ⟨w, hw_inter⟩ := card_pos.mp hcard_inter
  rcases mem_inter.mp hw_inter with ⟨hwp₁, hwp₂⟩
  obtain ⟨y, hy⟩ := card_eq_one.mp (by rw [card_erase_of_mem hwp₁, hp₁_card] : #(p₁.erase w) = 1)
  obtain ⟨x, hx⟩ := card_eq_one.mp (by rw [card_erase_of_mem hwp₂, hp₂_card] : #(p₂.erase w) = 1)
  have hyp₁ : y ∈ p₁.erase w := hy ▸ mem_singleton_self y
  have hxp₂ : x ∈ p₂.erase w := hx ▸ mem_singleton_self x
  have hyw : y ≠ w := (mem_erase.mp hyp₁).1
  have hxw : x ≠ w := (mem_erase.mp hxp₂).1
  have hy₁ : y ∈ e₁ := hp₁_sub (mem_erase.mp hyp₁).2
  have hw₁ : w ∈ e₁ := hp₁_sub hwp₁
  have hx₁ : x ∈ e₁ := hp₂_sub (mem_erase.mp hxp₂).2
  have hp₁_eq : p₁ = {y, w} := by rw [← insert_erase hwp₁, hy, pair_comm]
  have hp₂_eq : p₂ = {w, x} := by rw [← insert_erase hwp₂, hx]
  have hyx : y ≠ x := fun hEq ↦ by subst hEq; exact hp₁₂ (by rw [hp₁_eq, hp₂_eq, pair_comm])
  have hc₂ : 1 ≤ #((H.edges.filter (p₁ ⊆ ·)).erase e₁) := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨he₁H, hp₁_sub⟩), ← codegree_def]; omega
  have hc₃ : 1 ≤ #((H.edges.filter (p₂ ⊆ ·)).erase e₁) := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨he₁H, hp₂_sub⟩), ← codegree_def]; omega
  obtain ⟨e₂, he₂'⟩ := card_pos.mp hc₂
  obtain ⟨e₃, he₃'⟩ := card_pos.mp hc₃
  have he₂_ne : e₂ ≠ e₁ := (mem_erase.mp he₂').1
  have he₃_ne : e₃ ≠ e₁ := (mem_erase.mp he₃').1
  rcases mem_filter.mp (mem_erase.mp he₂').2 with ⟨he₂H, hp₁e₂⟩
  rcases mem_filter.mp (mem_erase.mp he₃').2 with ⟨he₃H, hp₂e₃⟩
  have he₂₃ : e₂ ≠ e₃ := fun hEq ↦ by
    subst hEq
    have hsub : ({y, w, x} : Finset V) ⊆ e₂ :=
      insert_subset (hp₁e₂ (hp₁_eq ▸ mem_insert_self y _))
        (insert_subset (hp₁e₂ hwp₁) (singleton_subset_iff.mpr (hp₂e₃ (mem_erase.mp hxp₂).2)))
    have hcard3 : #({y, w, x} : Finset V) = 3 := by
      rw [card_insert_of_notMem, card_pair hxw.symm]; simp [hyw, hyx]
    have heq2 : ({y, w, x} : Finset V) = e₂ :=
      eq_of_subset_of_card_le hsub (by rw [H.edge_card e₂ he₂H, hcard3])
    have heq1 : ({y, w, x} : Finset V) = e₁ := eq_of_subset_of_card_le
      (insert_subset hy₁ (insert_subset hw₁ (singleton_subset_iff.mpr hx₁)))
      (by rw [H.edge_card e₁ he₁H, hcard3])
    exact he₂_ne (heq2.symm.trans heq1)
  have hberge : H.ContainsBerge (bookGraph 1) := by
    rw [containsBerge_bookGraph_iff]
    refine ⟨w, y, hyw.symm, e₂, he₂H, hp₁e₂ hwp₁, hp₁e₂ (mem_erase.mp hyp₁).2, {x},
      card_singleton x, by simp [hxw.symm], by simp [hyx], fun _ ↦ e₃, fun _ ↦ e₁,
      fun z hz ↦ (mem_singleton.mp hz) ▸ ⟨he₃H, hp₂e₃ hwp₂, hp₂e₃ (mem_erase.mp hxp₂).2⟩,
      fun z hz ↦ (mem_singleton.mp hz) ▸ ⟨he₁H, hy₁, hx₁⟩,
      fun _ _ ↦ ⟨he₂₃.symm, he₂_ne.symm⟩, fun _ _ _ _ ↦ he₃_ne,
      fun z₁ hz₁ z₂ hz₂ hne ↦ (hne ((mem_singleton.mp hz₁).trans (mem_singleton.mp hz₂).symm)).elim⟩
  exact (isBergeFree_bookGraph_iff.mp hfree) hberge

private lemma exists_good_bad_partition {V : Type*} [DecidableEq V]
    (X : Finset V) (g : V → Finset V) (partner : V → V)
    (hgx : ∀ x ∈ X, x ∈ g x) (hp : ∀ x ∈ X, ∀ z ∈ X, z ≠ x → z ≠ partner x → z ∉ g x) :
    ∃ S B : Finset V, S ⊆ X ∧ B ⊆ X ∧ Disjoint S B ∧ S ∪ B = X ∧ #B ≤ #S ∧
      ∀ w ∈ S, ∀ y ∈ S, w ≠ y → g w ≠ g y := by
  suffices h : ∀ n : ℕ, ∀ S B R : Finset V, #R = n →
      S ⊆ X → B ⊆ X → R ⊆ X → Disjoint S B → Disjoint S R → Disjoint B R →
      S ∪ B ∪ R = X → #B ≤ #S → (∀ w ∈ S, ∀ z ∈ R, z ∉ g w) →
      (∀ w ∈ S, ∀ y ∈ S, w ≠ y → g w ≠ g y) →
      ∃ S' B' : Finset V, S' ⊆ X ∧ B' ⊆ X ∧ Disjoint S' B' ∧ S' ∪ B' = X ∧ #B' ≤ #S' ∧
        ∀ w ∈ S', ∀ y ∈ S', w ≠ y → g w ≠ g y from
    h (#X) ∅ ∅ X rfl (empty_subset _) (empty_subset _) Subset.rfl (disjoint_empty_left _)
      (disjoint_empty_left _) (disjoint_empty_left _) (by simp) (by simp)
      (fun _ hw ↦ (notMem_empty _ hw).elim) (fun _ hw ↦ (notMem_empty _ hw).elim)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S B R hn hSX hBX hRX hSB hSR hBR hSBR hcard hno hit
    rcases R.eq_empty_or_nonempty with rfl | ⟨x, hxR⟩
    · exact ⟨S, B, hSX, hBX, hSB, by simpa using hSBR, hcard, hit⟩
    · let S₁ := insert x S
      let R₁ := (R.erase x).erase (partner x)
      let B₁ := if partner x ∈ R.erase x then insert (partner x) B else B
      have hxX : x ∈ X := hRX hxR
      have hx_not_S : x ∉ S := Finset.disjoint_right.mp hSR hxR
      have hx_not_B : x ∉ B := Finset.disjoint_right.mp hBR hxR
      have hR₁_sub_R : R₁ ⊆ R :=
        (Finset.erase_subset (partner x) (R.erase x)).trans (Finset.erase_subset x R)
      have hR₁_lt : #R₁ < n := by
        rw [← hn]
        exact (card_le_card (Finset.erase_subset _ _)).trans_lt (card_erase_lt_of_mem hxR)
      have hS₁X : S₁ ⊆ X := insert_subset hxX hSX
      have hB₁X : B₁ ⊆ X := by
        dsimp [B₁]; split_ifs with hmem
        · exact insert_subset (hRX (Finset.erase_subset x R hmem)) hBX
        · exact hBX
      have hR₁X : R₁ ⊆ X := hR₁_sub_R.trans hRX
      have hS₁B₁ : Disjoint S₁ B₁ := by
        dsimp [S₁, B₁]; split_ifs with hmem
        · refine disjoint_insert_left.mpr ⟨?_, disjoint_insert_right.mpr ⟨?_, hSB⟩⟩
          · intro hmemB
            rcases mem_insert.mp hmemB with hx_eq | hxB
            · exact (mem_erase.mp hmem).1 hx_eq.symm
            · exact hx_not_B hxB
          · exact Finset.disjoint_right.mp hSR (Finset.erase_subset x R hmem)
        · exact disjoint_insert_left.mpr ⟨hx_not_B, hSB⟩
      have hS₁R₁ : Disjoint S₁ R₁ := disjoint_insert_left.mpr
        ⟨fun hmem ↦ (mem_erase.mp (Finset.erase_subset (partner x) (R.erase x) hmem)).1 rfl,
          hSR.mono_right hR₁_sub_R⟩
      have hB₁R₁ : Disjoint B₁ R₁ := by
        dsimp [B₁]; split_ifs with hmem
        · exact disjoint_insert_left.mpr ⟨notMem_erase _ _, hBR.mono_right hR₁_sub_R⟩
        · exact hBR.mono_right hR₁_sub_R
      have hS₁B₁R₁ : S₁ ∪ B₁ ∪ R₁ = X := by
        apply Subset.antisymm (union_subset (union_subset hS₁X hB₁X) hR₁X)
        intro z hzX
        rcases mem_union.mp (hSBR.symm ▸ hzX : z ∈ S ∪ B ∪ R) with hzSB | hzR
        · rcases mem_union.mp hzSB with hzS | hzB
          · exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem hzS))
          · refine mem_union_left _ (mem_union_right _ ?_)
            dsimp [B₁]; split_ifs <;> [exact mem_insert_of_mem hzB; exact hzB]
        · by_cases hzx : z = x
          · rw [hzx]; exact mem_union_left _ (mem_union_left _ (mem_insert_self _ S))
          · have hz_er : z ∈ R.erase x := mem_erase.mpr ⟨hzx, hzR⟩
            by_cases hzp : z = partner x
            · rw [hzp]; refine mem_union_left _ (mem_union_right _ ?_)
              dsimp [B₁]; rw [ite_eq_left_iff.mpr fun h ↦ (h (hzp ▸ hz_er)).elim]
              exact mem_insert_self _ B
            · exact mem_union_right _ (mem_erase.mpr ⟨hzp, hz_er⟩)
      have hcard₁ : #B₁ ≤ #S₁ := by
        have hS₁_card : #S₁ = #S + 1 := card_insert_of_notMem hx_not_S
        dsimp [B₁]; split_ifs with hmem
        · have hp_not_B : partner x ∉ B :=
            Finset.disjoint_right.mp hBR (Finset.erase_subset x R hmem)
          rw [card_insert_of_notMem hp_not_B, hS₁_card]; omega
        · omega
      have hno₁ : ∀ w ∈ S₁, ∀ z ∈ R₁, z ∉ g w := fun w hw z hz ↦ by
        rcases mem_insert.mp hw with hwx | hwS
        · have hz_er : z ∈ R.erase x := Finset.erase_subset (partner x) (R.erase x) hz
          exact hwx ▸ hp x hxX z (hR₁X hz) (mem_erase.mp hz_er).1 (mem_erase.mp hz).1
        · exact hno w hwS z (hR₁_sub_R hz)
      have hit₁ : ∀ w ∈ S₁, ∀ y ∈ S₁, w ≠ y → g w ≠ g y := fun w hw y hy hwy ↦ by
        rcases mem_insert.mp hw with hwx | hwS <;> rcases mem_insert.mp hy with hyx | hyS
        · exact (hwy (hwx.trans hyx.symm)).elim
        · intro hEq; rw [hwx] at hEq; exact hno y hyS x hxR (hEq ▸ hgx x hxX)
        · intro hEq; rw [hyx] at hEq; exact hno w hwS x hxR (hEq.symm ▸ hgx x hxX)
        · exact hit w hwS y hyS hwy
      exact ih (#R₁) hR₁_lt S₁ B₁ R₁ rfl hS₁X hB₁X hR₁X hS₁B₁ hS₁R₁ hB₁R₁
        hS₁B₁R₁ hcard₁ hno₁ hit₁

private lemma two_blue_pairs_implies_adj_blue {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v x : V} (huv : u ≠ v)
    (hblue : 2 ≤ #((({u, v, x} : Finset V).powersetCard 2).filter fun p ↦ 2 ≤ H.codegree p)) :
    2 ≤ H.codegree {u, x} ∨ 2 ≤ H.codegree {v, x} := by
  by_contra! hnot
  rcases hnot with ⟨hux_lt, hvx_lt⟩
  let P := (({u, v, x} : Finset V).powersetCard 2).filter fun p ↦ 2 ≤ H.codegree p
  have hsub : P ⊆ ({({u, v} : Finset V)} : Finset (Finset V)) := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hp_pow, hp_cod⟩
    rcases mem_powersetCard.mp hp_pow with ⟨hp_sub, hp_card⟩
    rw [mem_singleton]
    by_cases hxp : x ∈ p
    · obtain ⟨z, hz⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxp, hp_card] : #(p.erase x) = 1)
      have hzp : z ∈ p.erase x := hz ▸ mem_singleton_self z
      have hzx : z ≠ x := (mem_erase.mp hzp).1
      have hp_eq : p = {z, x} := by rw [← insert_erase hxp, hz, pair_comm]
      have hz_mem : z ∈ ({u, v, x} : Finset V) := hp_sub (mem_erase.mp hzp).2
      simp only [mem_insert, mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl | rfl
      · exact absurd (hp_eq ▸ hp_cod) (by omega)
      · exact absurd (hp_eq ▸ hp_cod) (by omega)
      · exact (hzx rfl).elim
    · refine eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [hp_card, card_pair huv])
      have hy3 : y ∈ ({u, v, x} : Finset V) := hp_sub hy
      simp only [mem_insert, mem_singleton] at hy3
      rcases hy3 with rfl | rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact (hxp hy).elim
  have hle : #P ≤ 1 := (card_le_card hsub).trans (by simp)
  change 2 ≤ #P at hblue; omega

/-- Every pair `{u, v}` (`u ≠ v`) lies in at most `2 * k - 2` hyperedges of
`blueRichSubhypergraph H` whenever `H` is Berge-$B_k$-free. -/
theorem codegree_blueRich_le {V : Type*} [DecidableEq V] {k : ℕ}
    (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph k)) (u v : V) (huv : u ≠ v) :
    (blueRichSubhypergraph H).codegree {u, v} ≤ 2 * k - 2 := by
  classical
  by_cases hk0 : k = 0
  · subst hk0; exact codegree_blueRich_le_zero H hfree huv
  by_cases hk1 : k = 1
  · subst hk1; exact codegree_blueRich_le_one H hfree
  have hk2 : 2 ≤ k := by omega
  by_contra! hgt
  have hcod_ge : 2 * k - 1 ≤ (blueRichSubhypergraph H).codegree {u, v} := by omega
  rw [codegree_def] at hcod_ge
  obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := exists_subset_card_eq hcod_ge
  let third (e : Finset V) : V := if h : (e \ {u, v}).Nonempty then h.choose else u
  have hthird_spec : ∀ e ∈ E₀, third e ∈ e ∧ third e ≠ u ∧ third e ≠ v ∧ e = {u, v, third e} := by
    intro e he
    rcases mem_filter.mp (hE₀_sub he) with ⟨heH₂, huv_sub⟩
    have heH : e ∈ H.edges := blueRichSubhypergraph_edges_subset H heH₂
    have hdiff_card : #(e \ {u, v}) = 1 := by
      have hadd := card_sdiff_add_card_eq_card huv_sub
      have he3 := H.edge_card e heH; have huv2 := card_pair huv; omega
    have hne : (e \ {u, v}).Nonempty := card_pos.mp (by omega)
    have hmem : third e ∈ e \ {u, v} := by
      simp only [third, hne, ↓reduceDIte]; exact hne.choose_spec
    rcases mem_sdiff.mp hmem with ⟨hm_e, hm_uv⟩
    simp only [mem_insert, mem_singleton, not_or] at hm_uv
    have htu : third e ≠ u := hm_uv.1; have htv : third e ≠ v := hm_uv.2
    have hsub3 : ({u, v, third e} : Finset V) ⊆ e :=
      insert_subset (huv_sub (mem_insert_self _ _))
        (insert_subset (huv_sub (mem_insert_of_mem (mem_singleton_self _)))
          (singleton_subset_iff.mpr hm_e))
    have hcard3 : #({u, v, third e} : Finset V) = 3 := by
      rw [card_insert_of_notMem, card_pair htv.symm]; simp [huv, htu.symm]
    exact ⟨hm_e, htu, htv, (eq_of_subset_of_card_le hsub3 (by rw [H.edge_card e heH, hcard3])).symm⟩
  let X := E₀.image third
  have hX_inj : Set.InjOn third E₀ := fun e₁ he₁ e₂ he₂ hEq ↦ by
    rw [(hthird_spec e₁ he₁).2.2.2, (hthird_spec e₂ he₂).2.2.2, hEq]
  have hX_card : #X = 2 * k - 1 := by rw [card_image_of_injOn hX_inj, hE₀_card]
  have huX : u ∉ X := fun hu ↦ by
    rcases mem_image.mp hu with ⟨e, he, heq⟩; exact (hthird_spec e he).2.1 heq
  have hvX : v ∉ X := fun hv ↦ by
    rcases mem_image.mp hv with ⟨e, he, heq⟩; exact (hthird_spec e he).2.2.1 heq
  have hbase_mem : ∀ x ∈ X, ({u, v, x} : Finset V) ∈ (blueRichSubhypergraph H).edges := by
    intro x hx; rcases mem_image.mp hx with ⟨e, he, rfl⟩
    rw [← (hthird_spec e he).2.2.2]; exact (mem_filter.mp (hE₀_sub he)).1
  have hbase_edges : ∀ x ∈ X, ({u, v, x} : Finset V) ∈ H.edges := fun x hx ↦
    blueRichSubhypergraph_edges_subset H (hbase_mem x hx)
  have hs_cod : ∀ x ∈ X, 2 ≤ H.codegree {u, x} ∨ 2 ≤ H.codegree {v, x} := fun x hx ↦
    two_blue_pairs_implies_adj_blue huv (mem_blueRichSubhypergraph_edges_iff.mp (hbase_mem x hx)).2
  let s (x : V) : V := if 2 ≤ H.codegree {u, x} then u else v
  have hs_cases : ∀ x ∈ X, s x = u ∨ s x = v := fun x _ ↦ by dsimp [s]; split_ifs <;> simp
  have hs_cod2 : ∀ x ∈ X, 2 ≤ H.codegree {s x, x} := fun x hx ↦ by
    dsimp [s]; split_ifs with h <;> [exact h; exact (hs_cod x hx).resolve_left h]
  let g (x : V) : Finset V :=
    if h : ((H.edges.filter ({s x, x} ⊆ ·)).erase {u, v, x}).Nonempty then h.choose else ∅
  have hg_spec : ∀ x ∈ X,
      g x ∈ H.edges ∧ g x ≠ {u, v, x} ∧ {s x, x} ⊆ g x ∧ ¬ ({u, v} ⊆ g x) := fun x hx ↦ by
    have hsub_sx : ({s x, x} : Finset V) ⊆ {u, v, x} := by
      rcases hs_cases x hx with h | h <;> rw [h]
      · exact insert_subset (mem_insert_self _ _)
          (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
      · exact insert_subset (mem_insert_of_mem (mem_insert_self _ _))
          (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    have hpos : 1 ≤ #((H.edges.filter ({s x, x} ⊆ ·)).erase {u, v, x}) := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hbase_edges x hx, hsub_sx⟩), ← codegree_def]
      have hc := hs_cod2 x hx; omega
    have hne : ((H.edges.filter ({s x, x} ⊆ ·)).erase {u, v, x}).Nonempty := card_pos.mp hpos
    have hspec : g x ∈ (H.edges.filter ({s x, x} ⊆ ·)).erase {u, v, x} := by
      simp only [g, hne, ↓reduceDIte]; exact hne.choose_spec
    rcases mem_erase.mp hspec with ⟨hne_base, hf_mem⟩
    rcases mem_filter.mp hf_mem with ⟨hgH, hsub_gx⟩
    have hnot_uv : ¬ ({u, v} ⊆ g x) := fun huv_g ↦ by
      have hsub3 : ({u, v, x} : Finset V) ⊆ g x :=
        insert_subset (huv_g (mem_insert_self _ _))
          (insert_subset (huv_g (mem_insert_of_mem (mem_singleton_self _)))
            (singleton_subset_iff.mpr (hsub_gx (mem_insert_of_mem (mem_singleton_self _)))))
      have hux : u ≠ x := fun h ↦ huX (h ▸ hx)
      have hvx : v ≠ x := fun h ↦ hvX (h ▸ hx)
      have hcard3 : #({u, v, x} : Finset V) = 3 := by
        rw [card_insert_of_notMem, card_pair hvx]; simp [huv, hux]
      exact hne_base (eq_of_subset_of_card_le hsub3 (by rw [H.edge_card _ hgH, hcard3])).symm
    exact ⟨hgH, hne_base, hsub_gx, hnot_uv⟩
  let partner (x : V) : V := if h : (g x \ {s x, x}).Nonempty then h.choose else u
  have hg_eq_triple : ∀ x ∈ X, g x = {s x, x, partner x} := fun x hx ↦ by
    rcases hg_spec x hx with ⟨hgH, _, hsub_gx, _⟩
    have hsx_ne : s x ≠ x := fun hEq ↦ by
      rcases hs_cases x hx with h | h <;> rw [h] at hEq <;>
        [exact huX (hEq ▸ hx); exact hvX (hEq ▸ hx)]
    have hdiff_card : #(g x \ {s x, x}) = 1 := by
      have hadd := card_sdiff_add_card_eq_card hsub_gx
      have hg3 := H.edge_card _ hgH; have hs2 := card_pair hsx_ne; omega
    have hne : (g x \ {s x, x}).Nonempty := card_pos.mp (by omega)
    have hmem : partner x ∈ g x \ {s x, x} := by
      simp only [partner, hne, ↓reduceDIte]; exact hne.choose_spec
    rcases mem_sdiff.mp hmem with ⟨hp_gx, hp_not⟩
    simp only [mem_insert, mem_singleton, not_or] at hp_not
    have hps : partner x ≠ s x := hp_not.1; have hpx : partner x ≠ x := hp_not.2
    have hsub3 : ({s x, x, partner x} : Finset V) ⊆ g x :=
      insert_subset (hsub_gx (mem_insert_self _ _))
        (insert_subset (hsub_gx (mem_insert_of_mem (mem_singleton_self _)))
          (singleton_subset_iff.mpr hp_gx))
    have hcard3 : #({s x, x, partner x} : Finset V) = 3 := by
      rw [card_insert_of_notMem, card_pair hpx.symm]; simp [hsx_ne, hps.symm]
    exact (eq_of_subset_of_card_le hsub3 (by rw [H.edge_card _ hgH, hcard3])).symm
  have hgx_mem : ∀ x ∈ X, x ∈ g x := fun x hx ↦
    (hg_spec x hx).2.2.1 (mem_insert_of_mem (mem_singleton_self _))
  have hp_not_mem : ∀ x ∈ X, ∀ z ∈ X, z ≠ x → z ≠ partner x → z ∉ g x := by
    intro x hx z hz hzx hzp hzg
    rw [hg_eq_triple x hx] at hzg; simp only [mem_insert, mem_singleton] at hzg
    rcases hzg with rfl | rfl | rfl
    · rcases hs_cases x hx with h | h <;> rw [h] at hz <;> [exact huX hz; exact hvX hz]
    · exact hzx rfl
    · exact hzp rfl
  obtain ⟨S, B, hSX, hBX, hSB, hSBR, hBS, hSinj⟩ :=
    exists_good_bad_partition X g partner hgx_mem hp_not_mem
  have hcard_SB : #S + #B = 2 * k - 1 := by rw [← card_union_of_disjoint hSB, hSBR, hX_card]
  have hkS : k ≤ #S := by omega
  have hex_bad : ∃ x_bad ∈ X, ∃ S₀ ⊆ S, x_bad ∉ S₀ ∧ k ≤ #S₀ := by
    rcases B.eq_empty_or_nonempty with rfl | ⟨x_bad, hxB⟩
    · have hS_eq : #S = 2 * k - 1 := by simpa using hcard_SB
      obtain ⟨x_bad, hxS⟩ := card_pos.mp (by omega : 0 < #S)
      refine ⟨x_bad, hSX hxS, S.erase x_bad, Finset.erase_subset x_bad S, notMem_erase _ _, ?_⟩
      rw [card_erase_of_mem hxS]; omega
    · exact ⟨x_bad, hBX hxB, S, Subset.rfl, Finset.disjoint_right.mp hSB hxB, hkS⟩
  obtain ⟨x_bad, hx_badX, S₀, hS₀S, hx_bad_not, hkS₀⟩ := hex_bad
  obtain ⟨xs, hxsS₀, hxs_card⟩ := exists_subset_card_eq hkS₀
  have hxsS : xs ⊆ S := hxsS₀.trans hS₀S
  have hxsX : xs ⊆ X := hxsS.trans hSX
  let e₀ : Finset V := {u, v, x_bad}
  let e₁ (x : V) : Finset V := if s x = u then g x else {u, v, x}
  let e₂ (x : V) : Finset V := if s x = u then {u, v, x} else g x
  have hnot_uv_g : ∀ x ∈ X, ∀ y : V, g x ≠ {u, v, y} := fun x hx y hEq ↦
    (hg_spec x hx).2.2.2 (hEq ▸ insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _))))
  have hbase_inj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ({u, v, x} : Finset V) ≠ {u, v, y} :=
    fun x hx y _ hxy hEq ↦ by
      have hx_mem : x ∈ ({u, v, y} : Finset V) :=
        hEq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      simp only [mem_insert, mem_singleton] at hx_mem
      rcases hx_mem with rfl | rfl | rfl <;> [exact huX hx; exact hvX hx; exact hxy rfl]
  have hberge : H.ContainsBerge (bookGraph k) := by
    rw [containsBerge_bookGraph_iff]
    refine ⟨u, v, huv, e₀, hbase_edges x_bad hx_badX, mem_insert_self _ _,
      mem_insert_of_mem (mem_insert_self _ _), xs, hxs_card, fun h ↦ huX (hxsX h),
      fun h ↦ hvX (hxsX h), e₁, e₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; have hxX := hxsX hx; dsimp [e₁]; split_ifs with hsu
      · exact ⟨(hg_spec x hxX).1, hsu ▸ (hg_spec x hxX).2.2.1 (mem_insert_self _ _),
          hgx_mem x hxX⟩
      · exact ⟨hbase_edges x hxX, mem_insert_self _ _,
          mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
    · intro x hx; have hxX := hxsX hx; dsimp [e₂]; split_ifs with hsu
      · exact ⟨hbase_edges x hxX, mem_insert_of_mem (mem_insert_self _ _),
          mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
      · have hsv : s x = v := (hs_cases x hxX).resolve_left hsu
        exact ⟨(hg_spec x hxX).1, hsv ▸ (hg_spec x hxX).2.2.1 (mem_insert_self _ _),
          hgx_mem x hxX⟩
    · intro x hx; have hxX := hxsX hx
      have hne_bad : x ≠ x_bad := fun hEq ↦ hx_bad_not (hEq ▸ hxsS₀ hx)
      dsimp [e₀, e₁, e₂]; split_ifs
      · exact ⟨hnot_uv_g x hxX x_bad, hbase_inj x hxX x_bad hx_badX hne_bad⟩
      · exact ⟨hbase_inj x hxX x_bad hx_badX hne_bad, hnot_uv_g x hxX x_bad⟩
    · intro x hx y hy; have hxX := hxsX hx; have hyX := hxsX hy; dsimp [e₁, e₂]
      split_ifs with hsu₁ hsu₂ hsu₂
      · exact hnot_uv_g x hxX y
      · exact hSinj x (hxsS hx) y (hxsS hy) (fun hEq ↦ hsu₂ (hEq ▸ hsu₁))
      · exact hbase_inj x hxX y hyX (fun hEq ↦ hsu₁ (hEq ▸ hsu₂))
      · exact (hnot_uv_g y hyX x).symm
    · intro x hx y hy hxy; have hxX := hxsX hx; have hyX := hxsX hy; dsimp [e₁, e₂]
      constructor <;> split_ifs
      · exact hSinj x (hxsS hx) y (hxsS hy) hxy
      · exact hnot_uv_g x hxX y
      · exact (hnot_uv_g y hyX x).symm
      · exact hbase_inj x hxX y hyX hxy
      · exact hbase_inj x hxX y hyX hxy
      · exact (hnot_uv_g y hyX x).symm
      · exact hnot_uv_g x hxX y
      · exact hSinj x (hxsS hx) y (hxsS hy) hxy
  exact (isBergeFree_bookGraph_iff.mp hfree) hberge

end LemmaSixCodegree

section Extraction

/-- **Linear extraction from `blueRichSubhypergraph H`**: for `2 ≤ k`, `blueRichSubhypergraph H`
contains a linear subhypergraph `H'` with
`#(blueRichSubhypergraph H).edges ≤ (6 * k - 8) * #H'.edges`. -/
theorem lemma_six_linear_extraction {V : Type*} [DecidableEq V] {k : ℕ}
    (hk : 2 ≤ k) (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph k)) :
    ∃ H' : UniformHypergraph 3 V,
      H'.edges ⊆ (blueRichSubhypergraph H).edges ∧
      H'.IsLinear ∧
      #(blueRichSubhypergraph H).edges ≤ (6 * k - 8) * #H'.edges := by
  classical
  let H₂ := blueRichSubhypergraph H
  let S : Finset V := H₂.edges.biUnion id
  let ι : ↥S ↪ V := ⟨Subtype.val, Subtype.coe_injective⟩
  have hsubS : ∀ e ∈ H₂.edges, e ⊆ S := fun e he _ hv ↦ mem_biUnion.mpr ⟨e, he, hv⟩
  let toSub (e : Finset V) : Finset ↥S := e.preimage Subtype.val Subtype.coe_injective.injOn
  have htoSub_map : ∀ e ∈ H₂.edges, (toSub e).map ι = e := fun e he ↦ by
    ext v; simp only [toSub, ι, mem_map, mem_preimage, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ hw, fun hv ↦ ⟨⟨v, hsubS e he hv⟩, hv, rfl⟩⟩
  have htoSub_card : ∀ e ∈ H₂.edges, #(toSub e) = 3 := fun e he ↦ by
    rw [← card_map ι, htoSub_map e he, H₂.edge_card e he]
  let H₂_sub : UniformHypergraph 3 ↥S :=
    { edges := H₂.edges.image toSub
      edge_card := fun _ hf ↦ by rcases mem_image.mp hf with ⟨e, he, rfl⟩; exact htoSub_card e he }
  have hH₂_sub_map : H₂_sub.mapEmb ι = H₂ := by
    ext e; rw [mem_mapEmb_edges_iff]
    refine ⟨?_, fun he ↦ ⟨toSub e, mem_image_of_mem toSub he, htoSub_map e he⟩⟩
    rintro ⟨f, hf, rfl⟩; rcases mem_image.mp hf with ⟨e', he', rfl⟩; rwa [htoSub_map e' he']
  have hmax : ∀ p ∈ (Finset.univ : Finset ↥S).powersetCard 2, H₂_sub.codegree p ≤ 2 * k - 2 := by
    intro p hp
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    have hcod_le : H₂_sub.codegree {u, v} ≤ H₂.codegree {ι u, ι v} := by
      rw [codegree_def, codegree_def]
      refine card_le_card_of_injOn (fun f ↦ f.map ι) ?_
        (fun _ _ _ _ hEq ↦ Finset.map_injective ι hEq)
      intro f hf
      rcases mem_filter.mp (mem_coe.mp hf) with ⟨hfH, huvf⟩
      rcases mem_image.mp hfH with ⟨e, he, rfl⟩
      dsimp only; rw [htoSub_map e he]
      refine mem_coe.mpr (mem_filter.mpr ⟨he, insert_subset ?_ (singleton_subset_iff.mpr ?_)⟩)
      · rw [← htoSub_map e he]; exact mem_map_of_mem ι (huvf (mem_insert_self _ _))
      · rw [← htoSub_map e he]
        exact mem_map_of_mem ι (huvf (mem_insert_of_mem (mem_singleton_self _)))
    exact hcod_le.trans (codegree_blueRich_le H hfree (ι u) (ι v) (fun h ↦ huv (ι.injective h)))
  obtain ⟨H'_sub, hsub', hlin', hcard'⟩ :=
    exists_isLinear_subhypergraph_of_maxCodegree_le H₂_sub hmax
  have hfac : 1 + Nat.choose 3 2 * (2 * k - 2 - 1) = 6 * k - 8 := by
    have h3 : Nat.choose 3 2 = 3 := by decide
    rw [h3]; omega
  rw [hfac] at hcard'
  refine ⟨H'_sub.mapEmb ι, ?_, hlin'.mapEmb ι, ?_⟩
  · intro e he; rcases mem_mapEmb_edges_iff.mp he with ⟨f, hf, rfl⟩
    change f.map ι ∈ H₂.edges; rw [← hH₂_sub_map]; exact mem_mapEmb_edges_iff.mpr ⟨f, hsub' hf, rfl⟩
  · change #H₂.edges ≤ (6 * k - 8) * #(H'_sub.mapEmb ι).edges
    rw [← hH₂_sub_map, card_edges_mapEmb, card_edges_mapEmb]; exact hcard'

private def NoBergeTriangle {V : Type*} (E : Finset (Finset V)) : Prop :=
  ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ e₃ ∈ E, e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      a ∈ e₁ → b ∈ e₁ → b ∈ e₂ → c ∈ e₂ → a ∈ e₃ → c ∉ e₃

private noncomputable def pairFirst {V : Type*} [DecidableEq V] (p : Finset V) (hp : #p = 2) : V :=
  (Finset.card_eq_two.mp hp).choose

private noncomputable def pairSecond {V : Type*} [DecidableEq V] (p : Finset V) (hp : #p = 2) :
    V := (Finset.card_eq_two.mp hp).choose_spec.choose

private lemma pairFirst_second_spec {V : Type*} [DecidableEq V] (p : Finset V) (hp : #p = 2) :
    pairFirst p hp ≠ pairSecond p hp ∧ p = {pairFirst p hp, pairSecond p hp} := by
  dsimp only [pairFirst, pairSecond]; exact (Finset.card_eq_two.mp hp).choose_spec.choose_spec

private lemma exists_triangle_witness_of_insert {V : Type*} [DecidableEq V]
    {E : Finset (Finset V)} {e : Finset V} (hE : NoBergeTriangle E) (he : e ∉ E)
    (hins : ¬ NoBergeTriangle (insert e E)) :
    ∃ a b d : V, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ a ∈ e ∧ b ∈ e ∧
      ∃ f₁ ∈ E, ∃ f₂ ∈ E, f₁ ≠ f₂ ∧ a ∈ f₁ ∧ d ∈ f₁ ∧ b ∈ f₂ ∧ d ∈ f₂ := by
  rw [NoBergeTriangle] at hins; push Not at hins
  rcases hins with ⟨a, b, c, hab, hac, hbc, e₁, he₁, e₂, he₂, e₃, he₃,
    h12, h13, h23, ha₁, hb₁, hb₂, hc₂, ha₃, hc₃⟩
  rcases mem_insert.mp he₁ with rfl | he₁E
  · have he₂E : e₂ ∈ E := (mem_insert.mp he₂).resolve_left (fun h ↦ h12 h.symm)
    have he₃E : e₃ ∈ E := (mem_insert.mp he₃).resolve_left (fun h ↦ h13 h.symm)
    exact ⟨a, b, c, hab, hac, hbc, ha₁, hb₁, e₃, he₃E, e₂, he₂E, h23.symm, ha₃, hc₃, hb₂, hc₂⟩
  · rcases mem_insert.mp he₂ with rfl | he₂E
    · have he₃E : e₃ ∈ E := (mem_insert.mp he₃).resolve_left (fun h ↦ h23 h.symm)
      exact ⟨b, c, a, hbc, hab.symm, hac.symm, hb₂, hc₂, e₁, he₁E, e₃, he₃E, h13, hb₁, ha₁,
        hc₃, ha₃⟩
    · rcases mem_insert.mp he₃ with rfl | he₃E
      · exact ⟨a, c, b, hac, hab, hbc.symm, ha₃, hc₃, e₁, he₁E, e₂, he₂E, h12, ha₁, hb₁,
          hc₂, hb₂⟩
      · exact (hE a b c hab hac hbc e₁ he₁E e₂ he₂E e₃ he₃E h12 h13 h23
          ha₁ hb₁ hb₂ hc₂ ha₃ hc₃).elim

private lemma card_triangle_witness_set_le {V : Type*} [DecidableEq V] {k : ℕ}
    (hk : 2 ≤ k) {H' : UniformHypergraph 3 V} (hlin : H'.IsLinear)
    (hfree : H'.IsBergeFree (bookGraph k)) {E'' : Finset (Finset V)} (hE''_sub : E'' ⊆ H'.edges)
    {f₁ p : Finset V} (hf₁ : f₁ ∈ E'') (hp_sub : p ⊆ f₁) (hp2 : #p = 2) :
    #((H'.edges.biUnion id).filter fun b : V ↦
      b ∉ f₁ ∧ ∃ e₁ ∈ H'.edges, ∃ e₂ ∈ H'.edges,
        pairFirst p hp2 ∈ e₁ ∧ b ∈ e₁ ∧ pairSecond p hp2 ∈ e₂ ∧ b ∈ e₂ ∧
        ((e₁ ∉ E'' ∧ e₂ ∈ E'') ∨ (e₂ ∉ E'' ∧ e₁ ∈ E''))) ≤ 2 * k - 2 := by
  classical
  let a := pairFirst p hp2; let d := pairSecond p hp2
  have had_spec := pairFirst_second_spec p hp2
  have had : a ≠ d := had_spec.1
  have ha_f₁ : a ∈ f₁ := hp_sub (had_spec.2 ▸ mem_insert_self _ _)
  have hd_f₁ : d ∈ f₁ := hp_sub (had_spec.2 ▸ mem_insert_of_mem (mem_singleton_self _))
  let B : Finset V := (H'.edges.biUnion id).filter fun b : V ↦
    b ∉ f₁ ∧ ∃ e₁ ∈ H'.edges, ∃ e₂ ∈ H'.edges,
      a ∈ e₁ ∧ b ∈ e₁ ∧ d ∈ e₂ ∧ b ∈ e₂ ∧ ((e₁ ∉ E'' ∧ e₂ ∈ E'') ∨ (e₂ ∉ E'' ∧ e₁ ∈ E''))
  by_contra! hgt
  change 2 * k - 2 < #B at hgt
  have hB_ge : 2 * k - 1 ≤ #B := by omega
  let g₁ (b : V) : Finset V := if h : H'.primalGraph.Adj a b then hlin.uniqueEdge h else ∅
  let g₂ (b : V) : Finset V := if h : H'.primalGraph.Adj d b then hlin.uniqueEdge h else ∅
  have hg₁_spec : ∀ b ∈ B, g₁ b ∈ H'.edges ∧ a ∈ g₁ b ∧ b ∈ g₁ b := fun b hb ↦ by
    rcases (mem_filter.mp hb).2 with ⟨hb_not, e₁, he₁, _, _, ha₁, hb₁, _⟩
    have hadj : H'.primalGraph.Adj a b :=
      primalGraph_adj.mpr ⟨fun h ↦ hb_not (h ▸ ha_f₁), e₁, he₁, ha₁, hb₁⟩
    simp only [g₁, hadj, ↓reduceDIte]
    exact ⟨hlin.uniqueEdge_mem hadj, hlin.left_mem_uniqueEdge hadj, hlin.right_mem_uniqueEdge hadj⟩
  have hg₂_spec : ∀ b ∈ B, g₂ b ∈ H'.edges ∧ d ∈ g₂ b ∧ b ∈ g₂ b := fun b hb ↦ by
    rcases (mem_filter.mp hb).2 with ⟨hb_not, _, _, e₂, he₂, _, _, hd₂, hb₂, _⟩
    have hadj : H'.primalGraph.Adj d b :=
      primalGraph_adj.mpr ⟨fun h ↦ hb_not (h ▸ hd_f₁), e₂, he₂, hd₂, hb₂⟩
    simp only [g₂, hadj, ↓reduceDIte]
    exact ⟨hlin.uniqueEdge_mem hadj, hlin.left_mem_uniqueEdge hadj, hlin.right_mem_uniqueEdge hadj⟩
  have h₁ : ∀ b ∈ B, #(B.filter fun y ↦ g₁ y = g₁ b) ≤ 2 := fun b hb ↦ by
    have hsub : B.filter (fun y ↦ g₁ y = g₁ b) ⊆ (g₁ b).erase a := fun y hy ↦ by
      rcases mem_filter.mp hy with ⟨hyB, hEq⟩
      exact mem_erase.mpr ⟨fun h ↦ (mem_filter.mp hyB).2.1 (h ▸ ha_f₁), hEq ▸ (hg₁_spec y hyB).2.2⟩
    have hcard_er : #((g₁ b).erase a) = 2 := by
      rw [card_erase_of_mem (hg₁_spec b hb).2.1, H'.edge_card _ (hg₁_spec b hb).1]
    exact (card_le_card hsub).trans hcard_er.le
  have h₂ : ∀ b ∈ B, #(B.filter fun y ↦ g₂ y = g₂ b) ≤ 2 := fun b hb ↦ by
    have hsub : B.filter (fun y ↦ g₂ y = g₂ b) ⊆ (g₂ b).erase d := fun y hy ↦ by
      rcases mem_filter.mp hy with ⟨hyB, hEq⟩
      exact mem_erase.mpr ⟨fun h ↦ (mem_filter.mp hyB).2.1 (h ▸ hd_f₁), hEq ▸ (hg₂_spec y hyB).2.2⟩
    have hcard_er : #((g₂ b).erase d) = 2 := by
      rw [card_erase_of_mem (hg₂_spec b hb).2.1, H'.edge_card _ (hg₂_spec b hb).1]
    exact (card_le_card hsub).trans hcard_er.le
  obtain ⟨S, hSB, hScard, hSinj⟩ := exists_subset_disjoint_maps_card_ge B g₁ g₂ h₁ h₂
  obtain ⟨xs, hxsS, hxs_card⟩ := exists_subset_card_eq (by omega : k ≤ #S)
  have hxsB : xs ⊆ B := hxsS.trans hSB
  have hberge : H'.ContainsBerge (bookGraph k) := by
    rw [containsBerge_bookGraph_iff]
    refine ⟨a, d, had, f₁, hE''_sub hf₁, ha_f₁, hd_f₁, xs, hxs_card,
      fun h ↦ (mem_filter.mp (hxsB h)).2.1 ha_f₁,
      fun h ↦ (mem_filter.mp (hxsB h)).2.1 hd_f₁, g₁, g₂,
      fun x hx ↦ hg₁_spec x (hxsB hx), fun x hx ↦ hg₂_spec x (hxsB hx), ?_, ?_,
      fun x hx y hy hxy ↦ hSinj x (hxsS hx) y (hxsS hy) hxy⟩
    · intro x hx; have hxB := hxsB hx; have hx_not := (mem_filter.mp hxB).2.1
      exact ⟨fun h ↦ hx_not (h ▸ (hg₁_spec x hxB).2.2), fun h ↦ hx_not (h ▸ (hg₂_spec x hxB).2.2)⟩
    · intro x hx y hy hEq; have hxB := hxsB hx; have hyB := hxsB hy
      have h_eq_f₁ : g₁ x = f₁ := hlin.eq_of_pair_subset (hg₁_spec x hxB).1 (hE''_sub hf₁) had
        (hg₁_spec x hxB).2.1 (hEq ▸ (hg₂_spec y hyB).2.1) ha_f₁ hd_f₁
      exact (mem_filter.mp hxB).2.1 (h_eq_f₁ ▸ (hg₁_spec x hxB).2.2)
  exact (isBergeFree_bookGraph_iff.mp hfree) hberge

/-- **Berge-$C_3$-free extraction from a linear Berge-$B_k$-free hypergraph**: for `2 ≤ k`,
any linear Berge-$B_k$-free `3`-uniform hypergraph `H'` contains a linear Berge-$C_3$-free
subhypergraph `H''` with `#H'.edges ≤ (6 * k - 5) * #H''.edges`. -/
theorem exists_isBergeFree_cycleGraph_three_of_isLinear_isBergeFree_bookGraph
    {V : Type*} {k : ℕ} (hk : 2 ≤ k)
    (H' : UniformHypergraph 3 V) (hlin : H'.IsLinear) (hfree : H'.IsBergeFree (bookGraph k)) :
    ∃ H'' : UniformHypergraph 3 V,
      H''.edges ⊆ H'.edges ∧
      H''.IsLinear ∧
      H''.IsBergeFree (cycleGraph 3) ∧
      #H'.edges ≤ (6 * k - 5) * #H''.edges := by
  classical
  let P : Finset (Finset (Finset V)) := H'.edges.powerset.filter NoBergeTriangle
  have hPne : P.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
    intro _ _ _ _ _ _ _ he; exact (notMem_empty _ he).elim⟩⟩
  obtain ⟨E'', hE''P, hE''max⟩ := exists_max_image P Finset.card hPne
  rcases mem_filter.mp hE''P with ⟨hE''_pow, hE''_noTri⟩
  have hE''_sub : E'' ⊆ H'.edges := mem_powerset.mp hE''_pow
  let B (f₁ p : Finset V) : Finset V :=
    if hp : #p = 2 then
      (H'.edges.biUnion id).filter fun b : V ↦
        b ∉ f₁ ∧ ∃ e₁ ∈ H'.edges, ∃ e₂ ∈ H'.edges,
          pairFirst p hp ∈ e₁ ∧ b ∈ e₁ ∧ pairSecond p hp ∈ e₂ ∧ b ∈ e₂ ∧
          ((e₁ ∉ E'' ∧ e₂ ∈ E'') ∨ (e₂ ∉ E'' ∧ e₁ ∈ E''))
    else ∅
  let outEdge (p : Finset V) (b : V) : Finset V :=
    if hp : #p = 2 then
      if h₁ : ∃ e₁ ∈ H'.edges \ E'', pairFirst p hp ∈ e₁ ∧ b ∈ e₁ then h₁.choose
      else if h₂ : ∃ e₂ ∈ H'.edges \ E'', pairSecond p hp ∈ e₂ ∧ b ∈ e₂ then h₂.choose else ∅
    else ∅
  have hsdiff_sub : H'.edges \ E'' ⊆
      E''.biUnion fun f₁ ↦ (f₁.powersetCard 2).biUnion fun p ↦ (B f₁ p).image (outEdge p) := by
    intro e he; rcases mem_sdiff.mp he with ⟨heH', he_not⟩
    have hins_not_P : insert e E'' ∉ P := fun hmem ↦ by
      have hle := hE''max (insert e E'') hmem; rw [card_insert_of_notMem he_not] at hle; omega
    have hins_noTri : ¬ NoBergeTriangle (insert e E'') := fun hno ↦
      hins_not_P (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heH' hE''_sub), hno⟩)
    obtain ⟨a', b', d', ha'b', ha'd', hb'd', ha'e, hb'e, f₁, hf₁, f₂, hf₂,
      hf₁₂, ha'f₁, hd'f₁, hb'f₂, hd'f₂⟩ :=
      exists_triangle_witness_of_insert hE''_noTri he_not hins_noTri
    have hb'_not_f₁ : b' ∉ f₁ := fun hb'f₁ ↦
      he_not ((hlin.eq_of_pair_subset heH' (hE''_sub hf₁) ha'b' ha'e hb'e ha'f₁ hb'f₁) ▸ hf₁)
    let p : Finset V := {a', d'}
    have hp2 : #p = 2 := card_pair ha'd'
    have hp_pow : p ∈ f₁.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset ha'f₁ (singleton_subset_iff.mpr hd'f₁), hp2⟩
    have had_spec := pairFirst_second_spec p hp2
    have hcases : (pairFirst p hp2 = a' ∧ pairSecond p hp2 = d') ∨
        (pairFirst p hp2 = d' ∧ pairSecond p hp2 = a') := by
      have ha_mem : pairFirst p hp2 ∈ ({a', d'} : Finset V) :=
        had_spec.2.symm.subset (mem_insert_self _ _)
      have hd_mem : pairSecond p hp2 ∈ ({a', d'} : Finset V) :=
        had_spec.2.symm.subset (mem_insert_of_mem (mem_singleton_self _))
      rcases mem_insert.mp ha_mem with ha1 | ha2 <;>
        rcases mem_insert.mp hd_mem with hd1 | hd2
      · exact (had_spec.1 (ha1.trans hd1.symm)).elim
      · exact Or.inl ⟨ha1, mem_singleton.mp hd2⟩
      · exact Or.inr ⟨mem_singleton.mp ha2, hd1⟩
      · exact (had_spec.1 ((mem_singleton.mp ha2).trans (mem_singleton.mp hd2).symm)).elim
    have hb'_mem_B : b' ∈ B f₁ p := by
      simp only [B, hp2, ↓reduceDIte, mem_filter]
      refine ⟨mem_biUnion.mpr ⟨e, heH', hb'e⟩, hb'_not_f₁, ?_⟩
      rcases hcases with ⟨ha_eq, hd_eq⟩ | ⟨ha_eq, hd_eq⟩
      · rw [ha_eq, hd_eq]
        exact ⟨e, heH', f₂, hE''_sub hf₂, ha'e, hb'e, hd'f₂, hb'f₂, Or.inl ⟨he_not, hf₂⟩⟩
      · rw [ha_eq, hd_eq]
        exact ⟨f₂, hE''_sub hf₂, e, heH', hd'f₂, hb'f₂, ha'e, hb'e, Or.inr ⟨he_not, hf₂⟩⟩
    have hout_eq : outEdge p b' = e := by
      simp only [outEdge, hp2, ↓reduceDIte]
      rcases hcases with ⟨ha_eq, hd_eq⟩ | ⟨ha_eq, hd_eq⟩
      · have h₁ : ∃ e₁ ∈ H'.edges \ E'', pairFirst p hp2 ∈ e₁ ∧ b' ∈ e₁ :=
          ⟨e, mem_sdiff.mpr ⟨heH', he_not⟩, ha_eq ▸ ha'e, hb'e⟩
        simp only [h₁, ↓reduceDIte]; have hspec := h₁.choose_spec
        exact hlin.eq_of_pair_subset (mem_sdiff.mp hspec.1).1 heH' (ha_eq ▸ ha'b')
          hspec.2.1 hspec.2.2 (ha_eq ▸ ha'e) hb'e
      · have hno₁ : ¬ ∃ e₁ ∈ H'.edges \ E'', pairFirst p hp2 ∈ e₁ ∧ b' ∈ e₁ := by
          rintro ⟨e₁, he₁, ha₁, hb₁⟩
          have heq := hlin.eq_of_pair_subset (mem_sdiff.mp he₁).1 (hE''_sub hf₂)
            (ha_eq ▸ hb'd'.symm) ha₁ hb₁ (ha_eq ▸ hd'f₂) hb'f₂
          exact (mem_sdiff.mp he₁).2 (heq ▸ hf₂)
        have h₂ : ∃ e₂ ∈ H'.edges \ E'', pairSecond p hp2 ∈ e₂ ∧ b' ∈ e₂ :=
          ⟨e, mem_sdiff.mpr ⟨heH', he_not⟩, hd_eq ▸ ha'e, hb'e⟩
        simp only [hno₁, h₂, ↓reduceDIte]; have hspec := h₂.choose_spec
        exact hlin.eq_of_pair_subset (mem_sdiff.mp hspec.1).1 heH' (hd_eq ▸ ha'b')
          hspec.2.1 hspec.2.2 (hd_eq ▸ ha'e) hb'e
    exact mem_biUnion.mpr ⟨f₁, hf₁, mem_biUnion.mpr ⟨p, hp_pow,
      mem_image.mpr ⟨b', hb'_mem_B, hout_eq⟩⟩⟩
  have hB_bound : ∀ f₁ ∈ E'', ∀ p ∈ f₁.powersetCard 2, #(B f₁ p) ≤ 2 * k - 2 := fun f₁ hf₁ p hp ↦ by
    rcases mem_powersetCard.mp hp with ⟨hp_sub, hp2⟩
    simpa only [B, hp2, ↓reduceDIte] using
      card_triangle_witness_set_le hk hlin hfree hE''_sub hf₁ hp_sub hp2
  have h3_choose : Nat.choose 3 2 = 3 := by decide
  have hsdiff_card : #(H'.edges \ E'') ≤ 3 * (2 * k - 2) * #E'' := by
    calc #(H'.edges \ E'')
        ≤ #(E''.biUnion fun f₁ ↦ (f₁.powersetCard 2).biUnion fun p ↦
            (B f₁ p).image (outEdge p)) := card_le_card hsdiff_sub
      _ ≤ ∑ f₁ ∈ E'', #((f₁.powersetCard 2).biUnion fun p ↦
            (B f₁ p).image (outEdge p)) := card_biUnion_le
      _ ≤ ∑ f₁ ∈ E'', ∑ p ∈ f₁.powersetCard 2, #((B f₁ p).image (outEdge p)) :=
          sum_le_sum fun _ _ ↦ card_biUnion_le
      _ ≤ ∑ f₁ ∈ E'', ∑ p ∈ f₁.powersetCard 2, (2 * k - 2) :=
          sum_le_sum fun f₁ hf₁ ↦ sum_le_sum fun p hp ↦
            card_image_le.trans (hB_bound f₁ hf₁ p hp)
      _ = ∑ f₁ ∈ E'', 3 * (2 * k - 2) := sum_congr rfl fun f₁ hf₁ ↦ by
          rw [sum_const, card_powersetCard, H'.edge_card f₁ (hE''_sub hf₁), h3_choose, smul_eq_mul]
      _ = 3 * (2 * k - 2) * #E'' := by rw [sum_const, smul_eq_mul, mul_comm]
  let H'' : UniformHypergraph 3 V := ⟨E'', fun e he ↦ H'.edge_card e (hE''_sub he)⟩
  have hadd : #(H'.edges \ E'') + #E'' = #H'.edges := card_sdiff_add_card_eq_card hE''_sub
  have hfac : 3 * (2 * k - 2) + 1 = 6 * k - 5 := by omega
  refine ⟨H'', hE''_sub, hlin.of_edges_subset hE''_sub,
    isBergeFree_cycleGraph_three_iff.mpr hE''_noTri, ?_⟩
  calc #H'.edges = #(H'.edges \ E'') + #E'' := hadd.symm
    _ ≤ 3 * (2 * k - 2) * #E'' + #E'' := Nat.add_le_add_right hsdiff_card _
    _ = (3 * (2 * k - 2) + 1) * #E'' := by rw [add_mul, one_mul]
    _ = (6 * k - 5) * #H''.edges := by rw [hfac]

/-- Combined extraction from `blueRichSubhypergraph H`: for `2 ≤ k`, `blueRichSubhypergraph H`
contains a linear Berge-$C_3$-free subhypergraph `H''` with
`#(blueRichSubhypergraph H).edges ≤ (6 * k - 8) * (6 * k - 5) * #H''.edges`. -/
theorem extract_isLinear_isBergeFree_cycleGraph_three {V : Type*} [DecidableEq V]
    {k : ℕ} (hk : 2 ≤ k) (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph k)) :
    ∃ H'' : UniformHypergraph 3 V,
      H''.edges ⊆ (blueRichSubhypergraph H).edges ∧
      H''.IsLinear ∧
      H''.IsBergeFree (cycleGraph 3) ∧
      #(blueRichSubhypergraph H).edges ≤ (6 * k - 8) * (6 * k - 5) * #H''.edges := by
  obtain ⟨H', hH'_sub, hH'_lin, hH'_card⟩ := lemma_six_linear_extraction hk H hfree
  have hH'_free : H'.IsBergeFree (bookGraph k) :=
    hfree.anti_edges (hH'_sub.trans (blueRichSubhypergraph_edges_subset H))
  obtain ⟨H'', hH''_sub, hH''_lin, hH''_free, hH''_card⟩ :=
    exists_isBergeFree_cycleGraph_three_of_isLinear_isBergeFree_bookGraph hk H' hH'_lin hH'_free
  refine ⟨H'', hH''_sub.trans hH'_sub, hH''_lin, hH''_free, ?_⟩
  calc #(blueRichSubhypergraph H).edges ≤ (6 * k - 8) * #H'.edges := hH'_card
    _ ≤ (6 * k - 8) * ((6 * k - 5) * #H''.edges) := Nat.mul_le_mul_left _ hH''_card
    _ = (6 * k - 8) * (6 * k - 5) * #H''.edges := by rw [mul_assoc]

end Extraction

section LemmaSeven

/-- **Repaired blue-rich hyperedge bound (threshold-explicit form)**: given `2 ≤ k`, `ε : ℝ`,
and any Ruzsa–Szemerédi threshold `N₀` at density `ε / ((6 * k - 8) * (6 * k - 5))`, every
Berge-$B_k$-free `3`-uniform hypergraph `H` on `V` with `N₀ ≤ |V|` satisfies
`#(blueRichSubhypergraph H).edges ≤ ε * |V|^2`. -/
theorem lemma_seven_blueRich_threshold.{u} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} {N₀ : ℕ}
    (hRS : ∀ {W : Type u} [Fintype W] [DecidableEq W], N₀ ≤ Fintype.card W →
      ∀ L : UniformHypergraph 3 W, L.IsLinear → L.IsBergeFree (cycleGraph 3) →
        (#L.edges : ℝ) ≤
          (ε / (((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ))) * (Fintype.card W : ℝ) ^ 2)
    {V : Type u} [Fintype V] [DecidableEq V] (hN₀ : N₀ ≤ Fintype.card V)
    (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph k)) :
    (#(blueRichSubhypergraph H).edges : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨H'', _, hH''_lin, hH''_free, hcard⟩ :=
    extract_isLinear_isBergeFree_cycleGraph_three hk H hfree
  have h1_pos : (0 : ℕ) < 6 * k - 8 := by omega
  have h2_pos : (0 : ℕ) < 6 * k - 5 := by omega
  have hfac_pos : (0 : ℝ) < ((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ) := by positivity
  have hcard_r : (#(blueRichSubhypergraph H).edges : ℝ) ≤
      (((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ)) * (#H''.edges : ℝ) := by exact_mod_cast hcard
  have hRS_H'' := hRS hN₀ H'' hH''_lin hH''_free
  calc (#(blueRichSubhypergraph H).edges : ℝ)
      ≤ (((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ)) * (#H''.edges : ℝ) := hcard_r
    _ ≤ (((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ)) *
        ((ε / (((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ))) *
          (Fintype.card V : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hRS_H'' hfac_pos.le
    _ = ε * (Fintype.card V : ℝ) ^ 2 := by rw [← mul_assoc, mul_div_cancel₀ _ hfac_pos.ne']

/-- **Repaired blue-rich hyperedge bound (threshold-function form)**: for any threshold function
`n₀ : ℝ → ℕ` witnessing Ruzsa–Szemerédi, if `2 ≤ k`, `0 < ε`, and
`n₀ (ε / ((6 * k - 8) * (6 * k - 5))) < |V|`, then
`#(blueRichSubhypergraph H).edges ≤ ε * |V|^2`. -/
theorem lemma_seven_blueRich_fn_threshold.{u} {n₀ : ℝ → ℕ}
    (hn₀ : ∀ {δ : ℝ}, 0 < δ → ∀ {W : Type u} [Fintype W] [DecidableEq W],
      n₀ δ ≤ Fintype.card W →
      ∀ L : UniformHypergraph 3 W, L.IsLinear → L.IsBergeFree (cycleGraph 3) →
        (#L.edges : ℝ) ≤ δ * (Fintype.card W : ℝ) ^ 2)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {V : Type u} [Fintype V] [DecidableEq V]
    (hn : n₀ (ε / (((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ))) < Fintype.card V)
    (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph k)) :
    (#(blueRichSubhypergraph H).edges : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have h1_pos : (0 : ℕ) < 6 * k - 8 := by omega
  have h2_pos : (0 : ℕ) < 6 * k - 5 := by omega
  have hfac_pos : (0 : ℝ) < ((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ) := by positivity
  exact lemma_seven_blueRich_threshold hk (hn₀ (div_pos hε hfac_pos)) hn.le H hfree

/-- **Repaired blue-rich hyperedge bound (unconditional asymptotic form)**: for every
`2 ≤ k` and `0 < ε`, there exists `N₀ : ℕ` such that every Berge-$B_k$-free `3`-uniform hypergraph
`H` on `V` with `N₀ ≤ |V|` satisfies `#(blueRichSubhypergraph H).edges ≤ ε * |V|^2`. -/
theorem lemma_seven_blueRich_unconditional.{u} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ H : UniformHypergraph 3 V, H.IsBergeFree (bookGraph k) →
        (#(blueRichSubhypergraph H).edges : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have h1_pos : (0 : ℕ) < 6 * k - 8 := by omega
  have h2_pos : (0 : ℕ) < 6 * k - 5 := by omega
  have hfac_pos : (0 : ℝ) < ((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ) := by positivity
  obtain ⟨N₀, hRS⟩ := ruzsa_szemeredi_linear_berge_triangle.{u} (div_pos hε hfac_pos)
  exact ⟨N₀, fun hN₀ H hfree ↦ lemma_seven_blueRich_threshold hk hRS hN₀ H hfree⟩

end LemmaSeven

end Papers.arxiv_2110_01184
