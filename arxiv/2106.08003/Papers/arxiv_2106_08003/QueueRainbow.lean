module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LinearLayout

import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFoundedSet

/-!
# Rainbows, Necklaces, Twists, and the Heath–Rosenberg Equivalence

This module formalizes the preliminary linear-layout concepts of Section 2 (`sec:preliminaries`)
of Bekos, Gronemann, and Raftopoulou, *On the Queue Number of Planar Graphs* (`arXiv:2106.08003`),
on top of the canonical `SimpleGraph.IsQueuePage` and `SimpleGraph.HasQueueNumberLe` carriers from
`PaperLib.Combinatorics.SimpleGraph.LinearLayout`.

## Main definitions

* `Papers.arxiv_2106_08003.IsRainbow`: a `k`-rainbow of `k` pairwise nested independent edges
  with respect to a vertex placement `π : V → ℕ`.
* `Papers.arxiv_2106_08003.IsNecklace`: a `k`-necklace of `k` pairwise disjoint edges in `π`.
* `Papers.arxiv_2106_08003.IsTwist`: a `k`-twist of `k` pairwise crossing edges in `π`.
* `Papers.arxiv_2106_08003.HasNoRainbow`: absence of any `k`-rainbow in `(G, π)`.
* `Papers.arxiv_2106_08003.queueNumber`: the queue number `qn(G)` defined as the least `k` such
  that `G.HasQueueNumberLe k`.

## Main results

* `Papers.arxiv_2106_08003.exists_queuePages_of_hasNoRainbow`: Heath–Rosenberg / Mirsky
  partition of a finite graph avoiding a `(k + 1)`-rainbow in `π` into `k` queue pages in `π`.
* `Papers.arxiv_2106_08003.hasQueueNumberLe_iff_exists_hasNoRainbow`: Heath–Rosenberg
  equivalence for finite graphs (`G.HasQueueNumberLe k` iff `G` admits an injective placement
  avoiding `(k + 1)`-rainbows).
* `Papers.arxiv_2106_08003.hasQueueNumberLe_of_forall_connectedComponent`: queue number bounds
  assemble across connected components of a finite graph.
* `Papers.arxiv_2106_08003.hasQueueNumberLe_one_of_card_le_three`: every graph on at most `3`
  vertices admits a `1`-queue layout.
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

/-! ### 1. Rainbows, Necklaces, and Twists -/

section RainbowDefs

variable {V : Type*}

/-- A `k`-rainbow in `(G, π)` consists of `k` edges `(u i, v i)` of `G` with
`π (u 0) < ⋯ < π (u (k-1)) < π (v (k-1)) < ⋯ < π (v 0)`. -/
@[expose] def IsRainbow (G : SimpleGraph V) (π : V → ℕ) (k : ℕ) (u v : Fin k → V) : Prop :=
  (∀ i : Fin k, G.Adj (u i) (v i)) ∧
    StrictMono (fun i : Fin k ↦ π (u i)) ∧
    StrictAnti (fun i : Fin k ↦ π (v i)) ∧
    ∀ i j : Fin k, π (u i) < π (v j)

/-- A `k`-necklace in `(G, π)` consists of `k` edges `(u i, v i)` of `G` with
`π (u 0) < π (v 0) < π (u 1) < π (v 1) < ⋯ < π (u (k-1)) < π (v (k-1))`. -/
@[expose] def IsNecklace (G : SimpleGraph V) (π : V → ℕ) (k : ℕ) (u v : Fin k → V) : Prop :=
  (∀ i : Fin k, G.Adj (u i) (v i)) ∧
    (∀ i : Fin k, π (u i) < π (v i)) ∧
    ∀ ⦃i j : Fin k⦄, i < j → π (v i) < π (u j)

/-- A `k`-twist in `(G, π)` consists of `k` edges `(u i, v i)` of `G` with
`π (u 0) < ⋯ < π (u (k-1)) < π (v 0) < ⋯ < π (v (k-1))`. -/
@[expose] def IsTwist (G : SimpleGraph V) (π : V → ℕ) (k : ℕ) (u v : Fin k → V) : Prop :=
  (∀ i : Fin k, G.Adj (u i) (v i)) ∧
    StrictMono (fun i : Fin k ↦ π (u i)) ∧
    StrictMono (fun i : Fin k ↦ π (v i)) ∧
    ∀ i j : Fin k, π (u i) < π (v j)

/-- A graph `G` with placement `π` avoids `k`-rainbows if no `k`-rainbow exists in `(G, π)`. -/
@[expose] def HasNoRainbow (G : SimpleGraph V) (π : V → ℕ) (k : ℕ) : Prop :=
  ¬ ∃ u v : Fin k → V, IsRainbow G π k u v

/-- Monotonicity of `IsRainbow` in the graph. -/
theorem IsRainbow.mono {G₁ G₂ : SimpleGraph V} {π : V → ℕ} {k : ℕ} {u v : Fin k → V}
    (h : IsRainbow G₁ π k u v) (hle : G₁ ≤ G₂) : IsRainbow G₂ π k u v :=
  ⟨fun i ↦ hle (h.1 i), h.2.1, h.2.2.1, h.2.2.2⟩

/-- Antitonicity of `HasNoRainbow` in the graph. -/
theorem HasNoRainbow.mono {G₁ G₂ : SimpleGraph V} {π : V → ℕ} {k : ℕ}
    (h : HasNoRainbow G₂ π k) (hle : G₁ ≤ G₂) : HasNoRainbow G₁ π k :=
  fun ⟨u, v, hr⟩ ↦ h ⟨u, v, hr.mono hle⟩

/-- Transferring `IsRainbow` to an order-compatible placement. -/
theorem IsRainbow.congr_lt {G : SimpleGraph V} {π₁ π₂ : V → ℕ} {k : ℕ} {u v : Fin k → V}
    (h : IsRainbow G π₁ k u v) (hord : ∀ a b : V, π₁ a < π₁ b → π₂ a < π₂ b) :
    IsRainbow G π₂ k u v :=
  ⟨h.1, fun _ _ hij ↦ hord _ _ (h.2.1 hij), fun _ _ hij ↦ hord _ _ (h.2.2.1 hij),
    fun i j ↦ hord _ _ (h.2.2.2 i j)⟩

/-- Transferring `HasNoRainbow` to an order-compatible placement. -/
theorem HasNoRainbow.congr_lt {G : SimpleGraph V} {π₁ π₂ : V → ℕ} {k : ℕ}
    (h : HasNoRainbow G π₁ k) (hord : ∀ a b : V, π₂ a < π₂ b → π₁ a < π₁ b) :
    HasNoRainbow G π₂ k :=
  fun ⟨u, v, hr⟩ ↦ h ⟨u, v, hr.congr_lt hord⟩

/-- In a `k`-rainbow, the left endpoints are pairwise distinct. -/
theorem IsRainbow.injective_left {G : SimpleGraph V} {π : V → ℕ} {k : ℕ} {u v : Fin k → V}
    (h : IsRainbow G π k u v) : Function.Injective u :=
  fun _ _ heq ↦ h.2.1.injective (congrArg π heq)

/-- In a `k`-rainbow, the right endpoints are pairwise distinct. -/
theorem IsRainbow.injective_right {G : SimpleGraph V} {π : V → ℕ} {k : ℕ} {u v : Fin k → V}
    (h : IsRainbow G π k u v) : Function.Injective v :=
  fun _ _ heq ↦ h.2.2.1.injective (congrArg π heq)

/-- In a `k`-rainbow, every left endpoint is distinct from every right endpoint. -/
theorem IsRainbow.left_ne_right {G : SimpleGraph V} {π : V → ℕ} {k : ℕ} {u v : Fin k → V}
    (h : IsRainbow G π k u v) (i j : Fin k) : u i ≠ v j :=
  fun heq ↦ ne_of_lt (h.2.2.2 i j) (congrArg π heq)

/-- A graph `H` is a single queue page in `π` if and only if it avoids `2`-rainbows in `π`. -/
theorem isQueuePage_iff_hasNoRainbow_two {H : SimpleGraph V} {π : V → ℕ} :
    H.IsQueuePage π ↔ HasNoRainbow H π 2 := by
  constructor
  · rintro hH ⟨u, v, hadj, hu, hv, huv⟩
    have h01 : (0 : Fin 2) < 1 := by decide
    exact hH (hadj 0) (hadj 1) (hu h01) (huv 1 1) (hv h01)
  · intro hno a b c d hab hcd hac hcd' hdb
    apply hno
    refine ⟨![a, c], ![b, d], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp <;> omega

/-- If `G` is covered by `k` queue pages in `π`, then `(G, π)` has no `(k + 1)`-rainbow. -/
theorem hasNoRainbow_of_queuePages {G : SimpleGraph V} {π : V → ℕ} {k : ℕ}
    {P : Fin k → SimpleGraph V} (hP : ∀ i, (P i).IsQueuePage π) (hcov : G ≤ ⨆ i, P i) :
    HasNoRainbow G π (k + 1) := by
  rintro ⟨u, v, hadj, hu, hv, huv⟩
  have hcol : ∀ t : Fin (k + 1), ∃ c : Fin k, (P c).Adj (u t) (v t) := fun t ↦
    iSup_adj.mp (hcov (hadj t))
  choose c hc using hcol
  obtain ⟨i, j, hij, hcij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hP (c i) (hc i) (hcij ▸ hc j) (hu hlt) (huv j j) (hv hlt)
  · exact hP (c j) (hc j) (hcij.symm ▸ hc i) (hu hlt) (huv i i) (hv hlt)

end RainbowDefs

/-! ### 2. Heath–Rosenberg / Mirsky Partition into Queue Pages -/

section HeathRosenberg

variable {V : Type*}

/-- Oriented edge `(a, b)` of `G` with `π a < π b`. -/
private structure DirEdge (G : SimpleGraph V) (π : V → ℕ) where
  fst : V
  snd : V
  adj : G.Adj fst snd
  lt : π fst < π snd

private def DirEdge.Nests {G : SimpleGraph V} {π : V → ℕ} (e₁ e₂ : DirEdge G π) : Prop :=
  π e₁.fst < π e₂.fst ∧ π e₂.snd < π e₁.snd

private lemma DirEdge.Nests.trans {G : SimpleGraph V} {π : V → ℕ}
    {e₁ e₂ e₃ : DirEdge G π} (h₁₂ : e₁.Nests e₂) (h₂₃ : e₂.Nests e₃) : e₁.Nests e₃ :=
  ⟨lt_trans h₁₂.1 h₂₃.1, lt_trans h₂₃.2 h₁₂.2⟩

private lemma DirEdge.Nests.irrefl {G : SimpleGraph V} {π : V → ℕ} (e : DirEdge G π) :
    ¬ e.Nests e :=
  fun h ↦ lt_irrefl _ h.1

private lemma DirEdge.span_lt_of_nests {G : SimpleGraph V} {π : V → ℕ}
    {e₁ e₂ : DirEdge G π} (h : e₁.Nests e₂) :
    π e₂.snd - π e₂.fst < π e₁.snd - π e₁.fst := by
  have := e₁.lt; have := e₂.lt; have := h.1; have := h.2; omega

/-- Length of a strictly nested chain of directed edges ending inside `e`. -/
private def IsNestedChain {G : SimpleGraph V} {π : V → ℕ} (e : DirEdge G π) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → DirEdge G π,
    f (Fin.last m) = e ∧ ∀ ⦃i j : Fin (m + 1)⦄, i < j → (f i).Nests (f j)

private lemma isNestedChain_zero {G : SimpleGraph V} {π : V → ℕ} (e : DirEdge G π) :
    IsNestedChain e 0 :=
  ⟨fun _ ↦ e, rfl, fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij⟩

private lemma isNestedChain_to_rainbow {G : SimpleGraph V} {π : V → ℕ}
    {e : DirEdge G π} {m : ℕ} (h : IsNestedChain e m) :
    ∃ u v : Fin (m + 1) → V, IsRainbow G π (m + 1) u v := by
  obtain ⟨f, _, hf⟩ := h
  refine ⟨fun i ↦ (f i).fst, fun i ↦ (f i).snd, fun i ↦ (f i).adj,
    fun _ _ hij ↦ (hf hij).1, fun _ _ hij ↦ (hf hij).2, fun i j ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact lt_trans (hf hij).1 (f j).lt
  · exact (f i).lt
  · exact lt_trans (f i).lt (hf hij).2

private lemma isNestedChain_lt_of_hasNoRainbow {G : SimpleGraph V} {π : V → ℕ} {k : ℕ}
    (hno : HasNoRainbow G π (k + 1)) {e : DirEdge G π} {m : ℕ} (hm : IsNestedChain e m) :
    m < k := by
  by_contra hge
  have hk : k ≤ m := Nat.le_of_not_lt hge
  obtain ⟨f, _, hf⟩ := hm
  let g : Fin (k + 1) → DirEdge G π := fun i ↦ f ⟨i.val, by omega⟩
  have hg : IsNestedChain (g (Fin.last k)) k :=
    ⟨g, rfl, fun i j hij ↦ hf (Fin.mk_lt_mk.mpr hij)⟩
  exact hno (isNestedChain_to_rainbow hg)

private lemma isNestedChain_succ_of_nests {G : SimpleGraph V} {π : V → ℕ}
    {e₁ e₂ : DirEdge G π} (hnest : e₁.Nests e₂) {m : ℕ} (hm : IsNestedChain e₁ m) :
    IsNestedChain e₂ (m + 1) := by
  obtain ⟨f, hflast, hf⟩ := hm
  let g : Fin (m + 2) → DirEdge G π := Fin.snoc f e₂
  refine ⟨g, by simp [g], fun i j hij ↦ ?_⟩
  induction j using Fin.lastCases with
  | last =>
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hij)
    simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
    rcases eq_or_lt_of_le (Fin.le_last i') with rfl | hilt
    · rwa [hflast]
    · exact (hf hilt).trans (hflast ▸ hnest)
  | cast j' =>
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hij j'.castSucc_lt_last))
    simp only [g, Fin.snoc_castSucc]
    exact hf (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- **Heath–Rosenberg Partition Theorem (one direction)**: if `(G, π)` avoids `(k + 1)`-rainbows,
then `G` can be covered by `k` queue pages with respect to the **same** vertex order `π`
(proved via Mirsky's chain-height decomposition on the nesting partial order). -/
theorem exists_queuePages_of_hasNoRainbow {G : SimpleGraph V} {π : V → ℕ}
    (hπ : Function.Injective π) {k : ℕ} (hno : HasNoRainbow G π (k + 1)) :
    ∃ P : Fin k → SimpleGraph V, (∀ i, (P i).IsQueuePage π) ∧ G ≤ ⨆ i, P i := by
  classical
  have hS_ne : ∀ e : DirEdge G π,
      (Finset.univ.filter fun m : Fin k ↦ IsNestedChain e m.val).Nonempty := fun e ↦ by
    have hk0 : 0 < k := isNestedChain_lt_of_hasNoRainbow hno (isNestedChain_zero e)
    exact ⟨⟨0, hk0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isNestedChain_zero e⟩⟩
  let h : DirEdge G π → Fin k := fun e ↦
    (Finset.univ.filter fun m : Fin k ↦ IsNestedChain e m.val).max' (hS_ne e)
  have hh_chain : ∀ e : DirEdge G π, IsNestedChain e (h e).val := fun e ↦
    (Finset.mem_filter.mp (Finset.max'_mem _ (hS_ne e))).2
  have hh_lt : ∀ {e₁ e₂ : DirEdge G π}, e₁.Nests e₂ → h e₁ < h e₂ := by
    intro e₁ e₂ hnest
    have hsucc : IsNestedChain e₂ ((h e₁).val + 1) :=
      isNestedChain_succ_of_nests hnest (hh_chain e₁)
    have hlt_k : (h e₁).val + 1 < k := isNestedChain_lt_of_hasNoRainbow hno hsucc
    let m : Fin k := ⟨(h e₁).val + 1, hlt_k⟩
    have hm_mem : m ∈ Finset.univ.filter fun m : Fin k ↦ IsNestedChain e₂ m.val :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hsucc⟩
    have hle : m ≤ h e₂ := Finset.le_max' _ m hm_mem
    exact lt_of_lt_of_le (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)) hle
  let P : Fin k → SimpleGraph V := fun i ↦
    { Adj := fun a b ↦
        (∃ e : DirEdge G π, e.fst = a ∧ e.snd = b ∧ h e = i) ∨
        (∃ e : DirEdge G π, e.fst = b ∧ e.snd = a ∧ h e = i)
      symm := ⟨fun _ _ hab ↦ hab.symm⟩
      loopless := ⟨fun a ha ↦ by
        rcases ha with ⟨e, rfl, he2, _⟩ | ⟨e, rfl, he2, _⟩ <;>
          exact ne_of_lt e.lt (congrArg π he2.symm)⟩ }
  refine ⟨P, fun i a b c d hab hcd hac hcd' hdb ↦ ?_, fun a b hab ↦ ?_⟩
  · have hlt_ab : π a < π b := lt_trans (lt_trans hac hcd') hdb
    have he₁ : ∃ e₁ : DirEdge G π, e₁.fst = a ∧ e₁.snd = b ∧ h e₁ = i := by
      rcases hab with h1 | ⟨e, rfl, rfl, _⟩
      · exact h1
      · exact absurd (lt_trans e.lt hlt_ab) (lt_irrefl _)
    have he₂ : ∃ e₂ : DirEdge G π, e₂.fst = c ∧ e₂.snd = d ∧ h e₂ = i := by
      rcases hcd with h1 | ⟨e, rfl, rfl, _⟩
      · exact h1
      · exact absurd (lt_trans e.lt hcd') (lt_irrefl _)
    obtain ⟨e₁, rfl, rfl, hi₁⟩ := he₁
    obtain ⟨e₂, rfl, rfl, hi₂⟩ := he₂
    have hlt := hh_lt (e₁ := e₁) (e₂ := e₂) ⟨hac, hdb⟩
    rw [hi₁, hi₂] at hlt
    exact lt_irrefl i hlt
  · rcases lt_or_gt_of_ne (hπ.ne hab.ne) with hlt | hlt
    · let e : DirEdge G π := ⟨a, b, hab, hlt⟩
      exact iSup_adj.mpr ⟨h e, Or.inl ⟨e, rfl, rfl, rfl⟩⟩
    · let e : DirEdge G π := ⟨b, a, hab.symm, hlt⟩
      exact iSup_adj.mpr ⟨h e, Or.inr ⟨e, rfl, rfl, rfl⟩⟩

/-- **Heath–Rosenberg Theorem**: a simple graph `G` has queue number at most `k` if and only if it
admits an injective vertex placement `π : V → ℕ` avoiding `(k + 1)`-rainbows. -/
theorem hasQueueNumberLe_iff_exists_hasNoRainbow (G : SimpleGraph V) (k : ℕ) :
    G.HasQueueNumberLe k ↔ ∃ π : V → ℕ, Function.Injective π ∧ HasNoRainbow G π (k + 1) := by
  constructor
  · rintro ⟨π, hπ, P, hP, hcov⟩
    exact ⟨π, hπ, hasNoRainbow_of_queuePages hP hcov⟩
  · rintro ⟨π, hπ, hno⟩
    obtain ⟨P, hP, hcov⟩ := exists_queuePages_of_hasNoRainbow hπ hno
    exact ⟨π, hπ, P, hP, hcov⟩

/-- Combining queue pages covering two subgraphs `G₁, G₂` under the **same** vertex order `π`. -/
theorem exists_queuePages_sup {G₁ G₂ : SimpleGraph V} {π : V → ℕ} {k₁ k₂ : ℕ}
    (h₁ : ∃ P₁ : Fin k₁ → SimpleGraph V, (∀ i, (P₁ i).IsQueuePage π) ∧ G₁ ≤ ⨆ i, P₁ i)
    (h₂ : ∃ P₂ : Fin k₂ → SimpleGraph V, (∀ i, (P₂ i).IsQueuePage π) ∧ G₂ ≤ ⨆ i, P₂ i) :
    ∃ P : Fin (k₁ + k₂) → SimpleGraph V, (∀ i, (P i).IsQueuePage π) ∧ G₁ ⊔ G₂ ≤ ⨆ i, P i := by
  obtain ⟨P₁, hP₁, hc₁⟩ := h₁
  obtain ⟨P₂, hP₂, hc₂⟩ := h₂
  let P : Fin (k₁ + k₂) → SimpleGraph V := Fin.addCases P₁ P₂
  refine ⟨P, fun i ↦ ?_, sup_le ?_ ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa [P] using hP₁ a
    · simpa [P] using hP₂ b
  · exact hc₁.trans (iSup_le fun a ↦ by
      have : P (Fin.castAdd k₂ a) = P₁ a := Fin.addCases_left a
      exact this ▸ le_iSup P (Fin.castAdd k₂ a))
  · exact hc₂.trans (iSup_le fun b ↦ by
      have : P (Fin.natAdd k₁ b) = P₂ b := Fin.addCases_right b
      exact this ▸ le_iSup P (Fin.natAdd k₁ b))

/-- Combining queue pages covering an indexed family `G : ι → SimpleGraph V` under the same
vertex order `π`. -/
theorem exists_queuePages_iSup {ι : Type*} [Fintype ι] {G : ι → SimpleGraph V} {π : V → ℕ}
    {k : ι → ℕ}
    (h : ∀ j : ι, ∃ P : Fin (k j) → SimpleGraph V,
      (∀ i, (P i).IsQueuePage π) ∧ G j ≤ ⨆ i, P i) :
    ∃ P : Fin (∑ j : ι, k j) → SimpleGraph V,
      (∀ i, (P i).IsQueuePage π) ∧ (⨆ j : ι, G j) ≤ ⨆ i, P i := by
  classical
  choose P hP hcov using h
  let e : (Σ j : ι, Fin (k j)) ≃ Fin (∑ j : ι, k j) :=
    (Fintype.equivFinOfCardEq (by simp)).trans (Equiv.refl _)
  refine ⟨fun i ↦ P (e.symm i).1 (e.symm i).2, fun i ↦ hP _ _, iSup_le fun j ↦ ?_⟩
  exact (hcov j).trans (iSup_le fun t ↦ by
    have heq : P (e.symm (e ⟨j, t⟩)).1 (e.symm (e ⟨j, t⟩)).2 = P j t := by
      rw [e.symm_apply_apply]
    exact heq ▸ le_iSup (fun i ↦ P (e.symm i).1 (e.symm i).2) (e ⟨j, t⟩))

/-- **Queue number** `qn(G)` of a graph `G`, defined as the minimum `k : ℕ` for which `G` admits a
`k`-queue layout. -/
noncomputable def queueNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasQueueNumberLe k}

/-- Every finite graph admits a trivial queue layout with at most `Fintype.card V` queues. -/
theorem hasQueueNumberLe_card [Fintype V] (G : SimpleGraph V) :
    G.HasQueueNumberLe (Fintype.card V) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [hasQueueNumberLe_iff_exists_hasNoRainbow]
  refine ⟨Fin.val ∘ e, Fin.val_injective.comp e.injective, ?_⟩
  rintro ⟨u, _, _, hu, _, _⟩
  have hcard := Fintype.card_le_of_injective u (fun _ _ h ↦ hu.injective (congrArg (Fin.val ∘ e) h))
  simp at hcard

/-- If `G.HasQueueNumberLe k`, then `queueNumber G ≤ k`. -/
theorem queueNumber_le_of_hasQueueNumberLe {G : SimpleGraph V} {k : ℕ}
    (h : G.HasQueueNumberLe k) : queueNumber G ≤ k :=
  Nat.sInf_le h

/-- On a finite vertex type, `G` admits a `(queueNumber G)`-queue layout. -/
theorem hasQueueNumberLe_queueNumber [Finite V] (G : SimpleGraph V) :
    G.HasQueueNumberLe (queueNumber G) := by
  have _ : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {k : ℕ | G.HasQueueNumberLe k}) ⟨Fintype.card V, hasQueueNumberLe_card G⟩

/-- On a finite vertex type, `queueNumber G ≤ k` iff `G.HasQueueNumberLe k`. -/
theorem queueNumber_le_iff_hasQueueNumberLe [Finite V] (G : SimpleGraph V) (k : ℕ) :
    queueNumber G ≤ k ↔ G.HasQueueNumberLe k :=
  ⟨fun hle ↦ (hasQueueNumberLe_queueNumber G).mono_queue hle, queueNumber_le_of_hasQueueNumberLe⟩

/-- Every graph on at most `3` vertices admits a `1`-queue layout. -/
theorem hasQueueNumberLe_one_of_card_le_three [Finite V] (G : SimpleGraph V)
    (hcard : Nat.card V ≤ 3) : G.HasQueueNumberLe 1 := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [hasQueueNumberLe_iff_exists_hasNoRainbow]
  refine ⟨Fin.val ∘ e, Fin.val_injective.comp e.injective, ?_⟩
  rintro ⟨u, v, _, hu, hv, huv⟩
  have h01 : (0 : Fin 2) < 1 := by decide
  have h1 := hu h01
  have h2 := huv 1 1
  have h3 := hv h01
  have hlt : (e (v 0)).val < Fintype.card V := (e (v 0)).isLt
  dsimp at h1 h2 h3
  omega

/-- If every connected component of a finite graph `G` has queue number at most `k`, then `G`
itself has queue number at most `k`. -/
theorem hasQueueNumberLe_of_forall_connectedComponent [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hcomp : ∀ C : G.ConnectedComponent, C.toSimpleGraph.HasQueueNumberLe k) :
    G.HasQueueNumberLe k := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let eC : G.ConnectedComponent ≃ Fin (Fintype.card G.ConnectedComponent) :=
    Fintype.equivFin G.ConnectedComponent
  have hC_lay : ∀ C : G.ConnectedComponent,
      ∃ (πC : C → ℕ), Function.Injective πC ∧ (∀ x : C, πC x < Fintype.card V) ∧
        HasNoRainbow C.toSimpleGraph πC (k + 1) := fun C ↦ by
    obtain ⟨e, P, _, hP, heq⟩ :=
      (hasQueueNumberLe_iff_exists_equiv (G := C.toSimpleGraph)).mp (hcomp C)
    refine ⟨Fin.val ∘ e, Fin.val_injective.comp e.injective, fun x ↦ ?_,
      hasNoRainbow_of_queuePages hP heq.le⟩
    exact lt_of_lt_of_le (e x).isLt (Fintype.card_subtype_le _)
  choose πC hπC_inj hπC_lt hπC_no using hC_lay
  let M : ℕ := Fintype.card V + 1
  have hmem_mk : ∀ v : V, v ∈ (G.connectedComponentMk v : Set V) := fun v ↦
    (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  let π : V → ℕ := fun v ↦ (eC (G.connectedComponentMk v)).val * M +
    πC (G.connectedComponentMk v) ⟨v, hmem_mk v⟩
  have hcast : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (x : V)
      (hx₁ : x ∈ (C₁ : Set V)) (hx₂ : x ∈ (C₂ : Set V)),
      πC C₁ ⟨x, hx₁⟩ = πC C₂ ⟨x, hx₂⟩ := by
    intro C₁ C₂ h x hx₁ hx₂; subst h; rfl
  have hπ_inj : Function.Injective π := by
    intro a b hab
    have hlt_a : πC (G.connectedComponentMk a) ⟨a, hmem_mk a⟩ < M :=
      lt_trans (hπC_lt _ _) (Nat.lt_succ_self _)
    have hlt_b : πC (G.connectedComponentMk b) ⟨b, hmem_mk b⟩ < M :=
      lt_trans (hπC_lt _ _) (Nat.lt_succ_self _)
    have hq : (eC (G.connectedComponentMk a)).val = (eC (G.connectedComponentMk b)).val := by
      have h1 : π a / M = (eC (G.connectedComponentMk a)).val := by
        dsimp [π]
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt_a, add_zero]
      have h2 : π b / M = (eC (G.connectedComponentMk b)).val := by
        dsimp [π]
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt_b, add_zero]
      rw [← h1, ← h2, hab]
    have hc : G.connectedComponentMk a = G.connectedComponentMk b :=
      eC.injective (Fin.ext hq)
    have hr : πC (G.connectedComponentMk a) ⟨a, hmem_mk a⟩ =
        πC (G.connectedComponentMk b) ⟨b, hmem_mk b⟩ := by
      dsimp [π] at hab; rw [hq] at hab; omega
    have hsub : (⟨a, hmem_mk a⟩ : (G.connectedComponentMk a : Set V)) =
        ⟨b, (ConnectedComponent.mem_supp_iff _ _).mpr hc.symm⟩ := by
      apply hπC_inj
      exact hr.trans
        (hcast hc.symm b (hmem_mk b) ((ConnectedComponent.mem_supp_iff _ _).mpr hc.symm))
    exact congrArg Subtype.val hsub
  rw [hasQueueNumberLe_iff_exists_hasNoRainbow]
  refine ⟨π, hπ_inj, ?_⟩
  rintro ⟨u, v, hadj, hu, hv, huv⟩
  let C₀ : G.ConnectedComponent := G.connectedComponentMk (u 0)
  have hsame : ∀ i : Fin (k + 1),
      G.connectedComponentMk (u i) = C₀ ∧ G.connectedComponentMk (v i) = C₀ := by
    intro i
    have hcomp_eq : ∀ j : Fin (k + 1),
        G.connectedComponentMk (u j) = G.connectedComponentMk (v j) := fun j ↦
      ConnectedComponent.sound (hadj j).reachable
    have hle_c : ∀ x y : V, π x < π y →
        (eC (G.connectedComponentMk x)).val ≤ (eC (G.connectedComponentMk y)).val := by
      intro x y hxy
      have hlt_x : πC (G.connectedComponentMk x) ⟨x, hmem_mk x⟩ < M :=
        lt_trans (hπC_lt _ _) (Nat.lt_succ_self _)
      have hlt_y : πC (G.connectedComponentMk y) ⟨y, hmem_mk y⟩ < M :=
        lt_trans (hπC_lt _ _) (Nat.lt_succ_self _)
      dsimp [π] at hxy
      by_contra hgt
      have hge : (eC (G.connectedComponentMk y)).val + 1 ≤
          (eC (G.connectedComponentMk x)).val := by omega
      have hmul : ((eC (G.connectedComponentMk y)).val + 1) * M ≤
          (eC (G.connectedComponentMk x)).val * M := Nat.mul_le_mul_right M hge
      rw [Nat.add_mul, one_mul] at hmul
      omega
    have h1 : (eC C₀).val ≤ (eC (G.connectedComponentMk (u i))).val := by
      rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
      · exact le_rfl
      · exact hle_c _ _ (hu hpos)
    have h2 : (eC (G.connectedComponentMk (v i))).val ≤
        (eC (G.connectedComponentMk (v 0))).val := by
      rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
      · exact le_rfl
      · exact hle_c _ _ (hv hpos)
    rw [← hcomp_eq i, ← hcomp_eq 0] at h2
    have heq : G.connectedComponentMk (u i) = C₀ :=
      eC.injective (Fin.ext (le_antisymm h2 h1))
    exact ⟨heq, (hcomp_eq i).symm.trans heq⟩
  have hpi_C0 : ∀ (x : V) (hx : G.connectedComponentMk x = C₀),
      π x = (eC C₀).val * M +
        πC C₀ ⟨x, (ConnectedComponent.mem_supp_iff _ _).mpr hx⟩ := fun x hx ↦ by
    dsimp only [π]
    rw [hcast hx x (hmem_mk x) ((ConnectedComponent.mem_supp_iff _ _).mpr hx)]
    exact congrArg (fun C ↦ (eC C).val * M + _) hx
  apply hπC_no C₀
  refine ⟨fun i ↦ ⟨u i, (ConnectedComponent.mem_supp_iff _ _).mpr (hsame i).1⟩,
    fun i ↦ ⟨v i, (ConnectedComponent.mem_supp_iff _ _).mpr (hsame i).2⟩,
    fun i ↦ hadj i, ?_, ?_, ?_⟩
  · intro i j hij
    have hlt : π (u i) < π (u j) := hu hij
    rw [hpi_C0 _ (hsame i).1, hpi_C0 _ (hsame j).1] at hlt
    dsimp only; omega
  · intro i j hij
    have hlt : π (v j) < π (v i) := hv hij
    rw [hpi_C0 _ (hsame j).2, hpi_C0 _ (hsame i).2] at hlt
    dsimp only; omega
  · intro i j
    have hlt : π (u i) < π (v j) := huv i j
    rw [hpi_C0 _ (hsame i).1, hpi_C0 _ (hsame j).2] at hlt
    dsimp only; omega

end HeathRosenberg

/-- Noncrossing edge predicate for a graph on cyclic vertices `Fin n`: no two chords `(a, c)` and
`(b, d)` with `a < b < c < d` cross. -/
@[expose] def HasNoncrossingPolygonEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃a b c d : Fin n⦄, a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d

theorem HasNoncrossingPolygonEdges.not_adj_of_lt {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : HasNoncrossingPolygonEdges G) {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hac : G.Adj a c) (hbd : G.Adj b d) : False :=
  h hab hbc hcd hac hbd

theorem hasNoncrossingPolygonEdges_iff {n : ℕ} {G : SimpleGraph (Fin n)} :
    HasNoncrossingPolygonEdges G ↔
      ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ G.Adj a c ∧ G.Adj b d := by
  constructor
  · rintro h ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩; exact h hab hbc hcd hac hbd
  · intro h a b c d hab hbc hcd hac hbd; exact h ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩

end Papers.arxiv_2106_08003
