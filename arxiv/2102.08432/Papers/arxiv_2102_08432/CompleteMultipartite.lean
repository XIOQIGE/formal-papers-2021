module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinya Fujita, Sergey Kitaev, Shizuka Sato,
   Li-Da Tong, "On properly ordered coloring of vertices in a vertex-weighted graph",
   arXiv:2102.08432, https://arxiv.org/abs/2102.08432, DOI:
   https://doi.org/10.1007/s11083-021-09554-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Papers.arxiv_2102_08432.Defs

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Properly Ordered Colorings on Complete Multipartite Graphs
This module formalizes consecutive vertex colorings, maximum ordered cliques (MOCs), complement
path systems (`(H₁, ..., Hₜ)`-paths), the constructive POC upper bound on weighted complete
multipartite graphs, and the worked `(K_{1,3,5}, w)` example from Fujita–Kitaev–Sato–Tong
(`arXiv:2102.08432`), proved under standard Lean axioms.
## Main declarations
- `IsConsecutivelyColoredFromTo`, `IsConsecutivelyColoredFrom`, `IsConsecutivelyColored`
- `IsOrderedCliqueFamily`, `IsMOC`, `exists_isMOC`, `IsMOC.part_mem_iff`, `IsMOC.card_eq`
- `IsMOCPath`, `IsMOCPathSystem`, `mocPathSubgraph`, `IsMOCPathSubgraph`, `IsMaxMOCPathSubgraph`
- `pocColorable_completeMultipartiteGraph_of_isMOCPathSystem`,
  `chiPOC_completeMultipartiteGraph_le_of_isMaxMOCPathSubgraph`, `chiPOC_k135_eq_five`
## Source correspondence & errata
- `main.tex`: Section 3, lines 205–262 (Proposition `\ref{p1}`).
- In `(K_{1,3,5}, w)` (`main.tex` line 261), 1-indexed `c(z₅) = 2` collides with `c(y₁) = 2` on
  edge `y₁z₅`; Proposition `\ref{p1}`'s rule (`line 255`) gives `c(z₅) = c(z₂) = 3` (`2 : Fin 5`).
-/
public section
open Finset Function SimpleGraph
namespace Papers.arxiv_2102_08432
section ConsecutiveColoring
variable {V : Type*} {c : V → ℕ} {S : Finset V}
/-- `S` is consecutively colored from `x₁` with color `m` to `xₛ` under `c : V → ℕ`. -/
def IsConsecutivelyColoredFromTo (c : V → ℕ) (S : Finset V) (x₁ xₛ : V) (m : ℕ) : Prop :=
  ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧ L.head? = some x₁ ∧ L.getLast? = some xₛ ∧
    ∀ j (hj : j < L.length), c L[j] = m + j
lemma isConsecutivelyColoredFromTo_def (c : V → ℕ) (S : Finset V) (x₁ xₛ : V) (m : ℕ) :
    IsConsecutivelyColoredFromTo c S x₁ xₛ m = ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧
      L.head? = some x₁ ∧ L.getLast? = some xₛ ∧ ∀ j (hj : j < L.length), c L[j] = m + j := by rfl
@[simp, grind =] theorem isConsecutivelyColoredFromTo_iff {x₁ xₛ : V} {m : ℕ} :
    IsConsecutivelyColoredFromTo c S x₁ xₛ m ↔ ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧
      L.head? = some x₁ ∧ L.getLast? = some xₛ ∧ ∀ j (hj : j < L.length), c L[j] = m + j := by rfl
/-- `S` is consecutively colored starting at color `m` under `c : V → ℕ`. -/
def IsConsecutivelyColoredFrom (c : V → ℕ) (S : Finset V) (m : ℕ) : Prop :=
  S = ∅ ∨ ∃ x₁ xₛ : V, IsConsecutivelyColoredFromTo c S x₁ xₛ m
lemma isConsecutivelyColoredFrom_def (c : V → ℕ) (S : Finset V) (m : ℕ) :
    IsConsecutivelyColoredFrom c S m =
      (S = ∅ ∨ ∃ x₁ xₛ : V, IsConsecutivelyColoredFromTo c S x₁ xₛ m) := by rfl
@[simp, grind =] theorem isConsecutivelyColoredFrom_iff {m : ℕ} : IsConsecutivelyColoredFrom c S m ↔
    S = ∅ ∨ ∃ x₁ xₛ : V, IsConsecutivelyColoredFromTo c S x₁ xₛ m := by rfl
/-- `S` is consecutively colored under `c : V → ℕ` if consecutively colored from some `m`. -/
def IsConsecutivelyColored (c : V → ℕ) (S : Finset V) : Prop :=
  ∃ m : ℕ, IsConsecutivelyColoredFrom c S m
lemma isConsecutivelyColored_def (c : V → ℕ) (S : Finset V) :
    IsConsecutivelyColored c S = ∃ m : ℕ, IsConsecutivelyColoredFrom c S m := by rfl
@[simp, grind =] theorem isConsecutivelyColored_iff :
    IsConsecutivelyColored c S ↔ ∃ m : ℕ, IsConsecutivelyColoredFrom c S m := by rfl
private lemma list_len_eq_card {L : List V} (hn : L.Nodup) (hm : ∀ v, v ∈ L ↔ v ∈ S) :
    L.length = #S := by
  classical rw [← show L.toFinset = S by ext v; simp [hm], List.toFinset_card_of_nodup hn]
theorem IsConsecutivelyColoredFromTo.endpoints {x₁ xₛ : V} {m : ℕ}
    (h : IsConsecutivelyColoredFromTo c S x₁ xₛ m) :
    x₁ ∈ S ∧ xₛ ∈ S ∧ c x₁ = m ∧ c xₛ = m + (#S - 1) := by
  obtain ⟨L, hn, hm, hhd, hlt, hcol⟩ := h; have hne : L ≠ [] := by rintro rfl; simp at hhd
  have hpos := List.length_pos_of_ne_nil hne; have hlen := list_len_eq_card hn hm
  rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem_zero] at hhd
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hlt
  exact ⟨(hm x₁).mp (hhd ▸ List.getElem_mem hpos), (hm xₛ).mp (hlt ▸ List.getElem_mem (by omega)),
    by simpa [hhd] using hcol 0 hpos,
    by have hc := hcol (L.length - 1) (by omega); rwa [hlt, hlen] at hc⟩
theorem IsConsecutivelyColoredFromTo.bounds_and_injOn {x₁ xₛ : V} {m : ℕ}
    (h : IsConsecutivelyColoredFromTo c S x₁ xₛ m) :
    (∀ v ∈ S, m ≤ c v ∧ c v < m + #S) ∧ Set.InjOn c (S : Set V) := by
  obtain ⟨L, hn, hm, _, _, hcol⟩ := h; have hlen := list_len_eq_card hn hm
  refine ⟨fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hm v).mpr hv); rw [hcol j hj]; omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hm u).mpr hu)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hm v).mpr hv)
    rw [hcol i hi, hcol j hj] at huv; obtain rfl : i = j := (by omega); rfl
theorem IsConsecutivelyColoredFrom.bounds_and_injOn {m : ℕ} (h : IsConsecutivelyColoredFrom c S m) :
    (∀ v ∈ S, m ≤ c v ∧ c v < m + #S) ∧ Set.InjOn c (S : Set V) :=
  h.elim (fun he ↦ by subst he; simp [Set.injOn_empty]) fun ⟨_, _, hto⟩ ↦ hto.bounds_and_injOn
theorem IsConsecutivelyColoredFromTo.isConsecutivelyColoredFrom {x₁ xₛ m}
    (h : IsConsecutivelyColoredFromTo c S x₁ xₛ m) : IsConsecutivelyColoredFrom c S m :=
  .inr ⟨x₁, xₛ, h⟩
theorem IsConsecutivelyColoredFrom.isConsecutivelyColored {m : ℕ}
    (h : IsConsecutivelyColoredFrom c S m) : IsConsecutivelyColored c S := ⟨m, h⟩
theorem exists_consecutivelyColoredFromTo_of_ne {x₁ xₛ : V} (hx₁ : x₁ ∈ S) (hxₛ : xₛ ∈ S)
    (hne : x₁ ≠ xₛ) (m : ℕ) : ∃ c : V → ℕ, IsConsecutivelyColoredFromTo c S x₁ xₛ m := by
  classical
  let L : List V := x₁ :: (((S.erase x₁).erase xₛ).toList ++ [xₛ])
  have hn : L.Nodup := List.nodup_cons.mpr ⟨by simp [hne], List.nodup_append.mpr
    ⟨Finset.nodup_toList _, List.nodup_singleton xₛ, fun a ha b hb h ↦ by
      simp only [List.mem_singleton] at hb; subst hb h; simp at ha⟩⟩
  have hm : ∀ v, v ∈ L ↔ v ∈ S := fun v ↦ by
    simp only [L, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, mem_toList, mem_erase]
    exact ⟨fun h ↦ by rcases h with rfl | ⟨_, _, hv⟩ | rfl <;> assumption, fun hv ↦
      if h1 : v = x₁ then .inl h1 else if h2 : v = xₛ then .inr (.inr h2)
        else .inr (.inl ⟨h2, h1, hv⟩)⟩
  exact ⟨fun v ↦ m + L.idxOf v, L, hn, hm, rfl,
    by rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_concat],
    fun j hj ↦ by simp only [hn.idxOf_getElem j hj]⟩
theorem exists_consecutivelyColoredFromTo_of_fst_mem {x₁ : V} (hx₁ : x₁ ∈ S) (m : ℕ) :
    ∃ (c : V → ℕ) (xₛ : V), IsConsecutivelyColoredFromTo c S x₁ xₛ m := by
  classical
  rcases (S.erase x₁).eq_empty_or_nonempty with hem | ⟨xₛ, hxₛ⟩
  · refine ⟨fun _ ↦ m, x₁, [x₁], List.nodup_singleton x₁, fun v ↦ ⟨fun hv ↦
      (List.mem_singleton.mp hv) ▸ hx₁, fun hv ↦ List.mem_singleton.mpr (by_contra fun hne ↦
        Finset.notMem_empty v (hem ▸ Finset.mem_erase.mpr ⟨hne, hv⟩))⟩, rfl, rfl, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := (by simp at hj; omega); simp
  · obtain ⟨hne, hxₛS⟩ := Finset.mem_erase.mp hxₛ
    obtain ⟨c, hc⟩ := exists_consecutivelyColoredFromTo_of_ne hx₁ hxₛS hne.symm m; exact ⟨c, xₛ, hc⟩
theorem exists_consecutivelyColoredFromTo_of_snd_mem {xₛ : V} (hxₛ : xₛ ∈ S) (m : ℕ) :
    ∃ (c : V → ℕ) (x₁ : V), IsConsecutivelyColoredFromTo c S x₁ xₛ m := by
  classical
  rcases (S.erase xₛ).eq_empty_or_nonempty with hem | ⟨x₁, hx₁⟩
  · obtain ⟨c, y, hc⟩ := exists_consecutivelyColoredFromTo_of_fst_mem hxₛ m
    obtain rfl : y = xₛ := by_contra fun hne ↦
      Finset.notMem_empty y (hem ▸ Finset.mem_erase.mpr ⟨hne, hc.endpoints.2.1⟩); exact ⟨c, y, hc⟩
  · obtain ⟨hne, hx₁S⟩ := Finset.mem_erase.mp hx₁
    obtain ⟨c, hc⟩ := exists_consecutivelyColoredFromTo_of_ne hx₁S hxₛ hne m; exact ⟨c, x₁, hc⟩
theorem exists_consecutivelyColoredFrom (S : Finset V) (m : ℕ) :
    ∃ c : V → ℕ, IsConsecutivelyColoredFrom c S m :=
  S.eq_empty_or_nonempty.elim (fun h ↦ ⟨fun _ ↦ m, .inl h⟩) fun ⟨x₁, hx₁⟩ ↦
    let ⟨c, xₛ, hc⟩ := exists_consecutivelyColoredFromTo_of_fst_mem hx₁ m; ⟨c, .inr ⟨x₁, xₛ, hc⟩⟩
end ConsecutiveColoring
section MOC
variable {ι : Type*} {t : ℕ} {P : ι → Type*} {w : (Σ r, P r) → Fin t}
  {H : Fin t → Finset (Σ r, P r)}
/-- `H` is an ordered clique family of `(completeMultipartiteGraph P, w)`. -/
def IsOrderedCliqueFamily (P : ι → Type*) (w : (Σ r, P r) → Fin t)
    (H : Fin t → Finset (Σ r, P r)) : Prop :=
  ∀ i : Fin t, (completeMultipartiteGraph P).IsClique (H i : Set (Σ r, P r)) ∧ ∀ x ∈ H i, w x = i
lemma isOrderedCliqueFamily_def (P : ι → Type*) (w : (Σ r, P r) → Fin t)
    (H : Fin t → Finset (Σ r, P r)) : IsOrderedCliqueFamily P w H = ∀ i : Fin t,
      (completeMultipartiteGraph P).IsClique (H i : Set (Σ r, P r)) ∧ ∀ x ∈ H i, w x = i := by rfl
@[simp, grind =] theorem isOrderedCliqueFamily_iff : IsOrderedCliqueFamily P w H ↔ ∀ i : Fin t,
    (completeMultipartiteGraph P).IsClique (H i : Set (Σ r, P r)) ∧ ∀ x ∈ H i, w x = i := by rfl
theorem IsOrderedCliqueFamily.fst_injOn (hH : IsOrderedCliqueFamily P w H) (i : Fin t) :
    Set.InjOn Sigma.fst (H i : Set (Σ r, P r)) :=
  fun _ hx _ hy hfst ↦ by_contra fun hne ↦ (hH i).1 hx hy hne hfst
theorem IsOrderedCliqueFamily.disjoint (hH : IsOrderedCliqueFamily P w H) {i j : Fin t}
    (hij : i ≠ j) : Disjoint (H i) (H j) :=
  Finset.disjoint_left.mpr fun x hxi hxj ↦ hij (by rw [← (hH i).2 x hxi, ← (hH j).2 x hxj])
/-- `H` is a *maximum ordered clique* family (MOC) if it maximizes `∑ i, #(H i)`. -/
def IsMOC (P : ι → Type*) (w : (Σ r, P r) → Fin t) (H : Fin t → Finset (Σ r, P r)) : Prop :=
  IsOrderedCliqueFamily P w H ∧
    ∀ H' : Fin t → Finset (Σ r, P r), IsOrderedCliqueFamily P w H' → ∑ i, #(H' i) ≤ ∑ i, #(H i)
lemma isMOC_def (P : ι → Type*) (w : (Σ r, P r) → Fin t) (H : Fin t → Finset (Σ r, P r)) :
    IsMOC P w H = (IsOrderedCliqueFamily P w H ∧ ∀ H' : Fin t → Finset (Σ r, P r),
      IsOrderedCliqueFamily P w H' → ∑ i, #(H' i) ≤ ∑ i, #(H i)) := by rfl
@[simp, grind =] theorem isMOC_iff : IsMOC P w H ↔ IsOrderedCliqueFamily P w H ∧
    ∀ H', IsOrderedCliqueFamily P w H' → ∑ i, #(H' i) ≤ ∑ i, #(H i) := by rfl
theorem IsMOC.part_mem_iff (hH : IsMOC P w H) (r : ι) (i : Fin t) :
    ((∃ y : P r, w ⟨r, y⟩ = i) ↔ ∃ y : P r, ⟨r, y⟩ ∈ H i) ∧
      Set.InjOn Sigma.fst (H i : Set (Σ r, P r)) := by
  refine ⟨⟨fun ⟨y, hy⟩ ↦ by_contra fun hnone ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨y, (hH.1 i).2 _ hy⟩⟩,
    hH.1.fst_injOn i⟩
  classical
  have hnot : (⟨r, y⟩ : Σ r', P r') ∉ H i := fun hmem ↦ hnone ⟨y, hmem⟩
  let H' := Function.update H i (insert ⟨r, y⟩ (H i))
  have hH' : IsOrderedCliqueFamily P w H' := fun j ↦ by
    by_cases hji : j = i; swap; · simpa [H', Function.update_of_ne hji] using hH.1 j
    subst hji; simp only [H', Function.update_self]
    refine ⟨fun a ha b hb hab ↦ ?_, fun z hz ↦ (mem_insert.mp hz).elim (· ▸ hy) ((hH.1 j).2 z)⟩
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · rcases b with ⟨rb, yb⟩; intro hrb; change r = rb at hrb; subst hrb; exact hnone ⟨yb, hb'⟩
    · rcases a with ⟨ra, ya⟩; intro hra; change ra = r at hra; subst hra; exact hnone ⟨ya, ha'⟩
    · exact (hH.1 j).1 ha' hb' hab
  exact not_lt_of_ge (hH.2 H' hH') (Finset.sum_lt_sum
    (fun j _ ↦ by by_cases h : j = i <;> simp [H', h, Finset.card_insert_of_notMem hnot])
    ⟨i, mem_univ i, by simp [H', Finset.card_insert_of_notMem hnot]⟩)
/-- Every finite-part `(completeMultipartiteGraph P, w)` admits an MOC `H`. -/
theorem exists_isMOC [Finite ι] (P : ι → Type*) (w : (Σ r, P r) → Fin t) :
    ∃ H : Fin t → Finset (Σ r, P r), IsMOC P w H := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S (i : Fin t) : Finset ι := univ.filter fun r : ι ↦ ∃ y : P r, w ⟨r, y⟩ = i
  let pick (i : Fin t) (x : {r // r ∈ S i}) : Σ r, P r := ⟨x.1, (Finset.mem_filter.mp x.2).2.choose⟩
  refine ⟨fun i ↦ (S i).attach.image (pick i), fun i ↦ ⟨fun x hx y hy hne ↦ ?_, fun x hx ↦ ?_⟩,
    fun H' hH' ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hx; obtain ⟨b, -, rfl⟩ := mem_image.mp hy
    exact fun hr ↦ hne (congrArg (pick i) (Subtype.ext hr))
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hx; exact (Finset.mem_filter.mp a.2).2.choose_spec
  · rw [card_image_of_injOn (fun a _ b _ h ↦ Subtype.ext (congrArg Sigma.fst h)), card_attach,
      ← card_image_of_injOn (hH'.fst_injOn i)]
    refine Finset.card_le_card fun r hr ↦ ?_; obtain ⟨⟨r', y⟩, hm, rfl⟩ := mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨mem_univ r', y, (hH' i).2 ⟨r', y⟩ hm⟩
theorem IsMOC.nonempty_of_surjective (hH : IsMOC P w H) (hw : Surjective w) (i : Fin t) :
    (H i).Nonempty :=
  let ⟨⟨r, y⟩, hy⟩ := hw i; let ⟨y', hy'⟩ := (hH.part_mem_iff r i).1.mp ⟨y, hy⟩; ⟨⟨r, y'⟩, hy'⟩
theorem IsMOC.card_eq [Fintype ι] [∀ r, Fintype (P r)] (hH : IsMOC P w H) (i : Fin t) :
    #(H i) = #(univ.filter fun r : ι ↦ ∃ y : P r, w ⟨r, y⟩ = i) ∧ #(H i) ≤ Fintype.card ι := by
  classical
  have hc : #(H i) = #(univ.filter fun r : ι ↦ ∃ y : P r, w ⟨r, y⟩ = i) := by
    rw [← card_image_of_injOn (hH.1.fst_injOn i)]; congr 1; ext r
    simp only [mem_image, Finset.mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨⟨_, y⟩, hm, hr⟩ ↦ hr ▸ ⟨y, (hH.1 i).2 _ hm⟩,
      fun hr ↦ let ⟨y, hy⟩ := (hH.part_mem_iff r i).1.mp hr; ⟨⟨r, y⟩, hy, rfl⟩⟩
  exact ⟨hc, hc ▸ Finset.card_filter_le _ _⟩
theorem IsOrderedCliqueFamily.card_le_card [Fintype ι] (hH : IsOrderedCliqueFamily P w H)
    (i : Fin t) : #(H i) ≤ Fintype.card ι := by
  classical rw [← card_image_of_injOn (hH.fst_injOn i)]; exact Finset.card_le_univ _
theorem IsMOC.exists_unique_same_part (hH : IsMOC P w H) (v : Σ r, P r) :
    ∃! u : Σ r, P r, u ∈ H (w v) ∧ u.1 = v.1 := by
  rcases v with ⟨r, y⟩; obtain ⟨y', hy'⟩ := (hH.part_mem_iff r (w ⟨r, y⟩)).1.mp ⟨y, rfl⟩
  exact ⟨⟨r, y'⟩, ⟨hy', rfl⟩, fun _ ⟨hm, hf⟩ ↦ hH.1.fst_injOn (w ⟨r, y⟩) hm hy' hf⟩
end MOC
section MOCPaths
variable {ι : Type*} {t : ℕ} {P : ι → Type*} {w : (Σ r, P r) → Fin t}
  {H : Fin t → Finset (Σ r, P r)}
/-- A list `L` of vertices is an `(H₁, ..., Hₜ)`-component path. -/
def IsMOCPath (P : ι → Type*) (w : (Σ r, P r) → Fin t) (H : Fin t → Finset (Σ r, P r))
    (L : List (Σ r, P r)) : Prop :=
  2 ≤ L.length ∧ L.Nodup ∧ (∃ r : ι, ∀ x ∈ L, x.1 = r) ∧ (∀ x ∈ L, x ∈ H (w x)) ∧
    (∀ j : ℕ, (hj : j + 1 < L.length) → (w L[j + 1]).val = (w L[j]).val + 1) ∧
    (2 < L.length → ∀ j : ℕ, (hj : j + 1 < L.length) → 1 ≤ j → ∀ x ∈ H (w L[j]), x = L[j])
lemma isMOCPath_def (P : ι → Type*) (w : (Σ r, P r) → Fin t) (H : Fin t → Finset (Σ r, P r))
    (L : List (Σ r, P r)) : IsMOCPath P w H L = (2 ≤ L.length ∧ L.Nodup ∧
      (∃ r : ι, ∀ x ∈ L, x.1 = r) ∧ (∀ x ∈ L, x ∈ H (w x)) ∧
      (∀ j : ℕ, (hj : j + 1 < L.length) → (w L[j + 1]).val = (w L[j]).val + 1) ∧
      (2 < L.length → ∀ j (hj : j + 1 < L.length), 1 ≤ j → ∀ x ∈ H (w L[j]), x = L[j])) := by rfl
@[simp, grind =] theorem isMOCPath_iff {L : List (Σ r, P r)} : IsMOCPath P w H L ↔ 2 ≤ L.length ∧
    L.Nodup ∧ (∃ r : ι, ∀ x ∈ L, x.1 = r) ∧ (∀ x ∈ L, x ∈ H (w x)) ∧
    (∀ j : ℕ, (hj : j + 1 < L.length) → (w L[j + 1]).val = (w L[j]).val + 1) ∧
    (2 < L.length → ∀ j (hj : j + 1 < L.length), 1 ≤ j → ∀ x ∈ H (w L[j]), x = L[j]) := by rfl
/-- `Ps` is an `(H₁, ..., Hₜ)`-path system of vertex-disjoint complement paths. -/
def IsMOCPathSystem (P : ι → Type*) (w : (Σ r, P r) → Fin t) (H : Fin t → Finset (Σ r, P r))
    (Ps : List (List (Σ r, P r))) : Prop :=
  (∀ L ∈ Ps, IsMOCPath P w H L) ∧ Ps.Pairwise List.Disjoint ∧
    Ps.Pairwise (fun L₁ L₂ ↦ ({i : Fin t | (∃ x ∈ L₁, x ∈ H i) ∧ (∃ y ∈ L₂, y ∈ H i)}).ncard ≤ 1) ∧
    ∀ i : Fin t, ({x : Σ r, P r | x ∈ H i ∧ ∃ L ∈ Ps, x ∈ L}).ncard ≤ 2
lemma isMOCPathSystem_def (P : ι → Type*) (w : (Σ r, P r) → Fin t)
    (H : Fin t → Finset (Σ r, P r)) (Ps : List (List (Σ r, P r))) :
    IsMOCPathSystem P w H Ps = ((∀ L ∈ Ps, IsMOCPath P w H L) ∧ Ps.Pairwise List.Disjoint ∧
      Ps.Pairwise (fun L₁ L₂ ↦ ({i | (∃ x ∈ L₁, x ∈ H i) ∧ ∃ y ∈ L₂, y ∈ H i}).ncard ≤ 1) ∧
      ∀ i : Fin t, ({x : Σ r, P r | x ∈ H i ∧ ∃ L ∈ Ps, x ∈ L}).ncard ≤ 2) := by rfl
@[simp, grind =] theorem isMOCPathSystem_iff {Ps : List (List (Σ r, P r))} :
    IsMOCPathSystem P w H Ps ↔ (∀ L ∈ Ps, IsMOCPath P w H L) ∧ Ps.Pairwise List.Disjoint ∧
      Ps.Pairwise (fun L₁ L₂ ↦ ({i | (∃ x ∈ L₁, x ∈ H i) ∧ ∃ y ∈ L₂, y ∈ H i}).ncard ≤ 1) ∧
      ∀ i : Fin t, ({x : Σ r, P r | x ∈ H i ∧ ∃ L ∈ Ps, x ∈ L}).ncard ≤ 2 := by rfl
/-- Complement subgraph $\mathcal{S}(H_1, \ldots, H_t)$ generated by path system `Ps`. -/
def mocPathSubgraph (P : ι → Type*)
    (Ps : List (List (Σ r, P r))) : (completeMultipartiteGraph P)ᶜ.Subgraph where
  verts := {x | ∃ L ∈ Ps, x ∈ L}
  Adj u v := (completeMultipartiteGraph P)ᶜ.Adj u v ∧ ∃ L ∈ Ps, ∃ j : ℕ, ∃ hj : j + 1 < L.length,
    (L[j]'(Nat.lt_of_succ_lt hj) = u ∧ L[j + 1]'hj = v) ∨
      (L[j]'(Nat.lt_of_succ_lt hj) = v ∧ L[j + 1]'hj = u)
  adj_sub h := h.1
  edge_vert := by
    rintro u v ⟨_, L, hL, j, hj, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    exacts [⟨L, hL, List.getElem_mem (Nat.lt_of_succ_lt hj)⟩, ⟨L, hL, List.getElem_mem hj⟩]
  symm := ⟨fun _ _ ⟨hadj, L, hL, j, hj, hp⟩ ↦ ⟨hadj.symm, L, hL, j, hj, hp.symm⟩⟩
@[simp] theorem mocPathSubgraph_verts (P : ι → Type*) (Ps : List (List (Σ r, P r))) :
    (mocPathSubgraph P Ps).verts = {x | ∃ L ∈ Ps, x ∈ L} := by rfl
@[simp] theorem mocPathSubgraph_nil (P : ι → Type*) : mocPathSubgraph P [] = ⊥ := by
  apply SimpleGraph.Subgraph.ext <;> [ext x; funext u v] <;> simp [mocPathSubgraph]
/-- `S` is an `(H₁, ..., Hₜ)`-path subgraph of `(completeMultipartiteGraph P)ᶜ`. -/
def IsMOCPathSubgraph (P : ι → Type*) (w : (Σ r, P r) → Fin t) (H : Fin t → Finset (Σ r, P r))
    (S : (completeMultipartiteGraph P)ᶜ.Subgraph) : Prop :=
  ∃ Ps : List (List (Σ r, P r)), IsMOCPathSystem P w H Ps ∧ S = mocPathSubgraph P Ps
lemma isMOCPathSubgraph_def (P : ι → Type*) (w : (Σ r, P r) → Fin t)
    (H : Fin t → Finset (Σ r, P r)) (S : (completeMultipartiteGraph P)ᶜ.Subgraph) :
    IsMOCPathSubgraph P w H S = ∃ Ps, IsMOCPathSystem P w H Ps ∧ S = mocPathSubgraph P Ps := by rfl
@[simp, grind =] theorem isMOCPathSubgraph_iff {S : (completeMultipartiteGraph P)ᶜ.Subgraph} :
    IsMOCPathSubgraph P w H S ↔ ∃ Ps, IsMOCPathSystem P w H Ps ∧ S = mocPathSubgraph P Ps := by rfl
/-- `S` is a *maximum `(H₁, ..., Hₜ)`-path subgraph* maximizing `S.verts.ncard`. -/
def IsMaxMOCPathSubgraph (P : ι → Type*) (w : (Σ r, P r) → Fin t)
    (H : Fin t → Finset (Σ r, P r)) (S : (completeMultipartiteGraph P)ᶜ.Subgraph) : Prop :=
  IsMOCPathSubgraph P w H S ∧ ∀ S' : (completeMultipartiteGraph P)ᶜ.Subgraph,
    IsMOCPathSubgraph P w H S' → S'.verts.ncard ≤ S.verts.ncard
lemma isMaxMOCPathSubgraph_def (P : ι → Type*) (w : (Σ r, P r) → Fin t)
    (H : Fin t → Finset (Σ r, P r)) (S : (completeMultipartiteGraph P)ᶜ.Subgraph) :
    IsMaxMOCPathSubgraph P w H S = (IsMOCPathSubgraph P w H S ∧
      ∀ S', IsMOCPathSubgraph P w H S' → S'.verts.ncard ≤ S.verts.ncard) := by rfl
@[simp, grind =] theorem isMaxMOCPathSubgraph_iff {S : (completeMultipartiteGraph P)ᶜ.Subgraph} :
    IsMaxMOCPathSubgraph P w H S ↔ IsMOCPathSubgraph P w H S ∧
      ∀ S', IsMOCPathSubgraph P w H S' → S'.verts.ncard ≤ S.verts.ncard := by rfl
theorem isMOCPathSubgraph_bot (P : ι → Type*) (w : (Σ r, P r) → Fin t)
    (H : Fin t → Finset (Σ r, P r)) : IsMOCPathSubgraph P w H ⊥ :=
  ⟨[], by simp [IsMOCPathSystem], (mocPathSubgraph_nil P).symm⟩
theorem exists_isMaxMOCPathSubgraph [Finite ι] (P : ι → Type*) [∀ r, Finite (P r)]
    (w : (Σ r, P r) → Fin t) (H : Fin t → Finset (Σ r, P r)) :
    ∃ S : (completeMultipartiteGraph P)ᶜ.Subgraph, IsMaxMOCPathSubgraph P w H S := by
  let _ : Fintype (Σ r, P r) := Fintype.ofFinite (Σ r, P r)
  let A : Set ℕ := {n : ℕ | ∃ S, IsMOCPathSubgraph P w H S ∧ S.verts.ncard = n}
  have hbdd : BddAbove A := ⟨Fintype.card (Σ r, P r), by
    rintro _ ⟨S, -, rfl⟩; exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])⟩
  obtain ⟨S, hS, hcard⟩ := Nat.sSup_mem (⟨_, ⊥, isMOCPathSubgraph_bot P w H, rfl⟩ : A.Nonempty) hbdd
  exact ⟨S, hS, fun S' hS' ↦ hcard ▸ le_csSup hbdd ⟨S', hS', rfl⟩⟩
private lemma set_finite_mocPathSubgraph_verts (P : ι → Type*) (Ps : List (List (Σ r, P r))) :
    (mocPathSubgraph P Ps).verts.Finite := by
  classical
  induction Ps with | nil => simp | cons L Ps' ih =>
    exact (show (mocPathSubgraph P (L :: Ps')).verts =
      (L.toFinset : Set _) ∪ (mocPathSubgraph P Ps').verts by ext x; simp) ▸
      (Finset.finite_toSet _).union ih
private lemma pairwise_disjoint_getElem {α : Type*} {Ps : List (List α)}
    (h : Ps.Pairwise List.Disjoint) {i j : ℕ} (hi : i < Ps.length) (hj : j < Ps.length)
    (hij : i ≠ j) : List.Disjoint Ps[i] Ps[j] :=
  (Nat.lt_or_gt_of_ne hij).elim (List.pairwise_iff_getElem.mp h i j hi hj) fun hgt ↦
    (List.pairwise_iff_getElem.mp h j i hj hi hgt).symm
theorem mocPathSubgraph_verts_ncard {Ps : List (List (Σ r, P r))}
    (hPs : IsMOCPathSystem P w H Ps) :
    (mocPathSubgraph P Ps).verts.ncard = (Ps.map List.length).sum := by
  classical
  obtain ⟨hpaths, hdisj, -, -⟩ := hPs; induction Ps with
  | nil => simp | cons L Ps' ih =>
    rw [List.pairwise_cons] at hdisj
    have heq : (mocPathSubgraph P (L :: Ps')).verts =
        (L.toFinset : Set (Σ r, P r)) ∪ (mocPathSubgraph P Ps').verts := by ext x; simp
    have hd : Disjoint (L.toFinset : Set (Σ r, P r)) (mocPathSubgraph P Ps').verts :=
      Set.disjoint_left.mpr fun x hx ⟨L', hL', hx'⟩ ↦ hdisj.1 L' hL' (List.mem_toFinset.mp hx) hx'
    rw [heq, Set.ncard_union_eq hd (Finset.finite_toSet _) (set_finite_mocPathSubgraph_verts P Ps'),
      Set.ncard_coe_finset, List.toFinset_card_of_nodup (hpaths L List.mem_cons_self).2.1,
      ih (fun L' hL' ↦ hpaths L' (List.mem_cons_of_mem L hL')) hdisj.2]; simp
theorem mocPathSubgraph_comp_card {Ps : List (List (Σ r, P r))} (hPs : IsMOCPathSystem P w H Ps) :
    Nat.card (mocPathSubgraph P Ps).coe.ConnectedComponent = Ps.length := by
  let S := mocPathSubgraph P Ps
  have hpos : ∀ k : Fin Ps.length, 0 < Ps[k.val].length := fun k ↦ by
    have := (hPs.1 Ps[k.val] (List.getElem_mem k.isLt)).1; omega
  have hmem0 : ∀ k : Fin Ps.length, Ps[k.val][0]'(hpos k) ∈ S.verts := fun k ↦
    ⟨Ps[k.val], List.getElem_mem k.isLt, List.getElem_mem (hpos k)⟩
  let φ : Fin Ps.length → S.coe.ConnectedComponent := fun k ↦
    S.coe.connectedComponentMk ⟨Ps[k.val][0]'(hpos k), hmem0 k⟩
  have hreach : ∀ (k : Fin Ps.length) (j : ℕ) (hj : j < Ps[k.val].length),
      S.coe.Reachable ⟨Ps[k.val][0]'(hpos k), hmem0 k⟩
        ⟨Ps[k.val][j]'hj, ⟨Ps[k.val], List.getElem_mem k.isLt, List.getElem_mem hj⟩⟩ := by
    intro k j; induction j with
    | zero => intro _; exact SimpleGraph.Reachable.rfl
    | succ j ih =>
      intro hj; have hj' := Nat.lt_of_succ_lt hj; have hpath := hPs.1 _ (List.getElem_mem k.isLt)
      obtain ⟨r, hr⟩ := hpath.2.2.1
      have hne : Ps[k.val][j]'hj' ≠ Ps[k.val][j + 1]'hj := fun heq ↦ by
        have := (List.Nodup.getElem_inj_iff hpath.2.1).mp heq; omega
      have hc : (completeMultipartiteGraph P)ᶜ.Adj (Ps[k.val][j]'hj') (Ps[k.val][j + 1]'hj) := by
        rw [compl_adj]; refine ⟨hne, ?_⟩; simp only [comap_adj, top_adj, ne_eq, not_not]
        exact (hr _ (List.getElem_mem hj')).trans (hr _ (List.getElem_mem hj)).symm
      exact (ih hj').trans (SimpleGraph.Adj.reachable
        ⟨hc, _, List.getElem_mem k.isLt, j, hj, .inl ⟨rfl, rfl⟩⟩)
  have hclosed : ∀ {u v : S.verts} (L : List (Σ r, P r)), L ∈ Ps →
      S.coe.Reachable u v → u.1 ∈ L → v.1 ∈ L := by
    intro u v L hL hr; rw [SimpleGraph.reachable_iff_reflTransGen] at hr; induction hr with
    | refl => exact id
    | @tail b c _ hadj ih =>
      intro hu; have hbL : b.1 ∈ L := ih hu; obtain ⟨_, L', hL', j, hj, hp⟩ := hadj
      have hbL' : b.1 ∈ L' := hp.elim (fun ⟨h1, _⟩ ↦ h1 ▸ List.getElem_mem (Nat.lt_of_succ_lt hj))
        fun ⟨_, h2⟩ ↦ h2 ▸ List.getElem_mem hj
      have hcL' : c.1 ∈ L' := hp.elim (fun ⟨_, h2⟩ ↦ h2 ▸ List.getElem_mem hj)
        fun ⟨h1, _⟩ ↦ h1 ▸ List.getElem_mem (Nat.lt_of_succ_lt hj)
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hL
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hL'
      exact if hij : i₁ = i₂ then hij ▸ hcL' else
        (pairwise_disjoint_getElem hPs.2.1 hi₁ hi₂ hij hbL hbL').elim
  have hinj : Function.Injective φ := fun k₁ k₂ heq ↦ by
    have hm := hclosed Ps[k₁.val] (List.getElem_mem k₁.isLt)
      (SimpleGraph.ConnectedComponent.exact heq) (List.getElem_mem (hpos k₁))
    exact by_contra fun hne ↦ pairwise_disjoint_getElem hPs.2.1 k₁.isLt k₂.isLt
      (fun h ↦ hne (Fin.ext h)) hm (List.getElem_mem (hpos k₂))
  have hsurj : Function.Surjective φ := fun C ↦ ConnectedComponent.ind (fun ⟨v, L, hL, hvL⟩ ↦ by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hL; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvL
    exact ⟨⟨k, hk⟩, SimpleGraph.ConnectedComponent.sound (hreach ⟨k, hk⟩ j hj)⟩) C
  rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_fin]
private def pathStart (w : (Σ r, P r) → Fin t) : List (Σ r, P r) → ℕ
  | [] => 0 | x :: _ => (w x).val
private def pathEnd (w : (Σ r, P r) → Fin t) (L : List (Σ r, P r)) : ℕ :=
  pathStart w L + L.length - 1
private def mocLayerVerts (H : Fin t → Finset (Σ r, P r)) (Ps : List (List (Σ r, P r)))
    (i : Fin t) : Set (Σ r, P r) := {x | x ∈ H i ∧ ∃ L ∈ Ps, x ∈ L}
private lemma isMOCPath_weight_getElem {L : List (Σ r, P r)} (hL : IsMOCPath P w H L) (j : ℕ)
    (hj : j < L.length) : (w L[j]).val = pathStart w L + j := by
  have h0 : 0 < L.length := by have := hL.1; omega
  have hs : pathStart w L = (w L[0]).val := by cases L with | nil => simp at h0 | cons _ _ => rfl
  rw [hs]; induction j with
  | zero => simp | succ j ih => rw [hL.2.2.2.2.1 j hj, ih (Nat.lt_of_succ_lt hj)]; omega
private lemma isMOCPath_start_lt_end {L : List (Σ r, P r)} (hL : IsMOCPath P w H L) :
    pathStart w L < pathEnd w L ∧ pathEnd w L < t := by
  have hlen := hL.1; have hlt : L.length - 1 < L.length := by omega
  have hw := isMOCPath_weight_getElem hL (L.length - 1) hlt
  have hb : (w (L[L.length - 1]'hlt)).val < t := (w _).isLt; dsimp [pathEnd]; omega
private lemma isMOCPath_meets_iff {L : List (Σ r, P r)} (hH : IsOrderedCliqueFamily P w H)
    (hL : IsMOCPath P w H L) (i : Fin t) :
    (∃ x ∈ L, x ∈ H i) ↔ pathStart w L ≤ i.val ∧ i.val ≤ pathEnd w L := by
  refine ⟨fun ⟨x, hxL, hxH⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxL
    have := (hH i).2 L[j] hxH ▸ isMOCPath_weight_getElem hL j hj; dsimp [pathEnd]; omega
  · have hlt := isMOCPath_start_lt_end hL
    have hj : i.val - pathStart w L < L.length := by dsimp [pathEnd] at hhi hlt; omega
    have hwi : w (L[i.val - pathStart w L]'hj) = i :=
      Fin.ext (by rw [isMOCPath_weight_getElem hL _ hj]; omega)
    exact ⟨_, List.getElem_mem hj, by simpa [hwi] using hL.2.2.2.1 _ (List.getElem_mem hj)⟩
private lemma isMOCPathSystem_interval_sep {Ps : List (List (Σ r, P r))}
    (hH : IsOrderedCliqueFamily P w H) (hPs : IsMOCPathSystem P w H Ps) {p q : ℕ}
    (hp : p < Ps.length) (hq : q < Ps.length) (hpq : p ≠ q) :
    pathEnd w Ps[p] ≤ pathStart w Ps[q] ∨ pathEnd w Ps[q] ≤ pathStart w Ps[p] := by
  by_contra hnot; push Not at hnot
  have hp_p := hPs.1 Ps[p] (List.getElem_mem hp); have hq_p := hPs.1 Ps[q] (List.getElem_mem hq)
  have hp_lt := isMOCPath_start_lt_end hp_p; have hq_lt := isMOCPath_start_lt_end hq_p
  let m := max (pathStart w Ps[p]) (pathStart w Ps[q])
  let M := min (pathEnd w Ps[p]) (pathEnd w Ps[q])
  let i₁ : Fin t := ⟨m, by dsimp [m]; omega⟩; let i₂ : Fin t := ⟨M, by dsimp [M]; omega⟩
  have hne : i₁ ≠ i₂ := by rw [ne_eq, Fin.ext_iff]; dsimp [i₁, i₂, m, M]; omega
  let I : Set (Fin t) := {i : Fin t | (∃ x ∈ Ps[p], x ∈ H i) ∧ (∃ y ∈ Ps[q], y ∈ H i)}
  have hsub : ({i₁, i₂} : Set (Fin t)) ⊆ I := fun i hi ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    simp only [I, Set.mem_ofPred_eq, isMOCPath_meets_iff hH hp_p, isMOCPath_meets_iff hH hq_p]
    rcases hi with rfl | rfl <;> dsimp [i₁, i₂, m, M] <;> omega
  have hle1 : I.ncard ≤ 1 := (Nat.lt_or_gt_of_ne hpq).elim
    (List.pairwise_iff_getElem.mp hPs.2.2.1 p q hp hq) fun hgt ↦ by
      have hs := List.pairwise_iff_getElem.mp hPs.2.2.1 q p hq hp hgt
      rwa [show {i : Fin t | (∃ x ∈ Ps[q], x ∈ H i) ∧ ∃ y ∈ Ps[p], y ∈ H i} = I from
        Set.ext fun _ ↦ and_comm] at hs
  have := (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite I)); omega
private lemma isMOCPathSystem_endpoint_ncard_le_one {Ps : List (List (Σ r, P r))}
    (hH : IsOrderedCliqueFamily P w H) (hPs : IsMOCPathSystem P w H Ps) {i : Fin t}
    (hi : i.val = 0 ∨ i.val = t - 1) : (mocLayerVerts H Ps i).ncard ≤ 1 := by
  have hfin : (mocLayerVerts H Ps i).Finite := (Finset.finite_toSet (H i)).subset fun _ hx ↦ hx.1
  rw [Set.ncard_le_one hfin]; rintro x ⟨hxH, L₁, hL₁, hxL₁⟩ y ⟨hyH, L₂, hL₂, hyL₂⟩
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hL₁; obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hL₂
  have hp_p := hPs.1 Ps[p] (List.getElem_mem hp); have hq_p := hPs.1 Ps[q] (List.getElem_mem hq)
  have := (isMOCPath_meets_iff hH hp_p i).mp ⟨x, hxL₁, hxH⟩
  have := (isMOCPath_meets_iff hH hq_p i).mp ⟨y, hyL₂, hyH⟩
  have := isMOCPath_start_lt_end hp_p; have := isMOCPath_start_lt_end hq_p
  obtain rfl : p = q := by_contra fun hne ↦ by
    have := isMOCPathSystem_interval_sep hH hPs hp hq hne; omega
  obtain ⟨j₁, hj₁, rfl⟩ := List.getElem_of_mem hxL₁
  obtain ⟨j₂, hj₂, rfl⟩ := List.getElem_of_mem hyL₂
  have hw₁ := (hH i).2 _ hxH ▸ isMOCPath_weight_getElem hp_p j₁ hj₁
  have hw₂ := (hH i).2 _ hyH ▸ isMOCPath_weight_getElem hp_p j₂ hj₂
  obtain rfl : j₁ = j₂ := (by omega); rfl
private lemma mocPathSubgraph_verts_ncard_eq_sum {Ps : List (List (Σ r, P r))}
    (hH : IsOrderedCliqueFamily P w H) (hPs : IsMOCPathSystem P w H Ps) :
    (mocPathSubgraph P Ps).verts.ncard = ∑ i : Fin t, (mocLayerVerts H Ps i).ncard := by
  classical
  have hfin : ∀ i, (mocLayerVerts H Ps i).Finite := fun i ↦
    (Finset.finite_toSet (H i)).subset fun _ hx ↦ hx.1
  let f (i : Fin t) : Finset (Σ r, P r) := (hfin i).toFinset
  have heq : (mocPathSubgraph P Ps).verts = ((univ.biUnion f : Finset (Σ r, P r)) : Set _) := by
    ext x; refine ⟨fun ⟨L, hL, hxL⟩ ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨w x, mem_univ _, (hfin (w x)).mem_toFinset.mpr ⟨(hPs.1 L hL).2.2.2.1 x hxL, L, hL, hxL⟩⟩),
      fun hx ↦ let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx);
        ((hfin i).mem_toFinset.mp hi).2⟩
  have hd : ((univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint f := fun i _ j _ hij ↦ by
    change Disjoint (f i) (f j); rw [← Finset.disjoint_coe]
    exact Set.disjoint_left.mpr fun x hxi hxj ↦ hij (by
      rw [Set.Finite.coe_toFinset] at hxi hxj; rw [← (hH i).2 x hxi.1, ← (hH j).2 x hxj.1])
  rw [heq, Set.ncard_coe_finset, Finset.card_biUnion hd]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Set.ncard_coe_finset]; simp [f]
private def layerCap (t : ℕ) (i : Fin t) : ℕ := if i.val = 0 ∨ i.val = t - 1 then 1 else 2
private lemma mocLayerVerts_ncard_le_cap {Ps : List (List (Σ r, P r))}
    (hH : IsOrderedCliqueFamily P w H) (hPs : IsMOCPathSystem P w H Ps) (i : Fin t) :
    (mocLayerVerts H Ps i).ncard ≤ layerCap t i := by
  dsimp [layerCap]; split_ifs with hi
  exacts [isMOCPathSystem_endpoint_ncard_le_one hH hPs hi, hPs.2.2.2 i]
private lemma sum_layerCap (ht : 2 ≤ t) : ∑ i : Fin t, layerCap t i = 2 * t - 2 := by
  let i₀ : Fin t := ⟨0, by omega⟩; let i₁ : Fin t := ⟨t - 1, by omega⟩
  have hpt (i : Fin t) : (layerCap t i + if i = i₀ then 1 else 0) + (if i = i₁ then 1 else 0) = 2 :=
    by dsimp [layerCap]; split_ifs <;> simp_all [i₀, i₁, Fin.ext_iff]; omega
  have hs := Finset.sum_congr (s₁ := (univ : Finset (Fin t))) rfl fun i _ ↦ hpt i
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_fin, smul_eq_mul] at hs; omega
theorem IsMOCPathSubgraph.verts_ncard_le_two_mul_sub_two {S} (hH : IsOrderedCliqueFamily P w H)
    (hS : IsMOCPathSubgraph P w H S) : S.verts.ncard ≤ 2 * t - 2 := by
  obtain ⟨Ps, hPs, rfl⟩ := hS; by_cases ht : 2 ≤ t
  · rw [mocPathSubgraph_verts_ncard_eq_sum hH hPs, ← sum_layerCap ht]
    exact Finset.sum_le_sum fun i _ ↦ mocLayerVerts_ncard_le_cap hH hPs i
  · cases Ps with | nil => simp | cons L _ =>
      have := isMOCPath_start_lt_end (hPs.1 L List.mem_cons_self); omega
theorem IsMOCPathSubgraph.eq_two_mul_sub_two_imp {S} (ht : 2 ≤ t) (hH : IsOrderedCliqueFamily P w H)
    (hS : IsMOCPathSubgraph P w H S) (heq : S.verts.ncard = 2 * t - 2) :
    ({x : Σ r, P r | x ∈ H ⟨0, by omega⟩ ∧ x ∈ S.verts}).ncard = 1 ∧
      ({x : Σ r, P r | x ∈ H ⟨t - 1, by omega⟩ ∧ x ∈ S.verts}).ncard = 1 ∧
      ∀ i : Fin t, 0 < i.val → i.val < t - 1 →
        ({x : Σ r, P r | x ∈ H i ∧ x ∈ S.verts}).ncard = 2 := by
  obtain ⟨Ps, hPs, rfl⟩ := hS
  have hall : ∀ i : Fin t, (mocLayerVerts H Ps i).ncard = layerCap t i := fun i ↦
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ mocLayerVerts_ncard_le_cap hH hPs j).mp
      ((mocPathSubgraph_verts_ncard_eq_sum hH hPs).symm.trans (heq.trans (sum_layerCap ht).symm))
      i (mem_univ i)
  refine ⟨by have h := hall ⟨0, by omega⟩; simpa [mocLayerVerts, layerCap] using h,
    by have h := hall ⟨t - 1, by omega⟩; simpa [mocLayerVerts, layerCap] using h, fun i h0 ht1 ↦ ?_⟩
  have h := hall i; dsimp [mocLayerVerts, layerCap] at h; split_ifs at h <;> [omega; exact h]
private def hasPrev (w : (Σ r, P r) → Fin t) (Ps : List (List (Σ r, P r))) (k : ℕ) : Prop :=
  ∃ p : ℕ, ∃ hp : p < Ps.length, pathStart w (Ps[p]'hp) < k ∧ k ≤ pathEnd w (Ps[p]'hp)
private def hasStart (w : (Σ r, P r) → Fin t) (Ps : List (List (Σ r, P r))) (k : ℕ) : Prop :=
  ∃ p : ℕ, ∃ hp : p < Ps.length, pathStart w (Ps[p]'hp) = k
private noncomputable def layerDelta (w : (Σ r, P r) → Fin t) (Ps : List (List (Σ r, P r)))
    (i : Fin t) : ℕ := by classical exact if hasPrev w Ps i.val then 1 else 0
private noncomputable def layerOffset (w : (Σ r, P r) → Fin t) (H : Fin t → Finset (Σ r, P r))
    (Ps : List (List (Σ r, P r))) (k : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin t ↦ i.val < k), (#(H i) - layerDelta w Ps i)
private lemma layerOffset_succ (w : (Σ r, P r) → Fin t) (H) (Ps) (i : Fin t) :
    layerOffset w H Ps (i.val + 1) = layerOffset w H Ps i.val + (#(H i) - layerDelta w Ps i) := by
  have hf : univ.filter (fun j : Fin t ↦ j.val < i.val + 1) =
      insert i (univ.filter (fun j : Fin t ↦ j.val < i.val)) := by
    ext j; simp only [Finset.mem_filter, mem_univ, true_and, mem_insert]
    exact ⟨fun h ↦ if hj : j = i then .inl hj else .inr (Nat.lt_of_le_of_ne (by omega)
      (fun hv ↦ hj (Fin.ext hv))), fun h ↦ h.elim (fun hj ↦ by subst hj; omega) (by omega)⟩
  dsimp [layerOffset]; rw [hf, Finset.sum_insert (by simp)]; omega
private lemma layerOffset_mono (w : (Σ r, P r) → Fin t) (H) (Ps) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    layerOffset w H Ps k₁ ≤ layerOffset w H Ps k₂ :=
  Finset.sum_le_sum_of_subset fun _ hi ↦ by
    simp only [Finset.mem_filter, mem_univ, true_and] at hi ⊢; omega
/-- Constructive POC upper bound from any MOC `H` and `(H₁, ..., Hₜ)`-path system `Ps`. -/
theorem pocColorable_completeMultipartiteGraph_of_isMOCPathSystem {Ps : List (List (Σ r, P r))}
    (hH : IsMOC P w H) (hPs : IsMOCPathSystem P w H Ps) : POCColorable (completeMultipartiteGraph P)
      w (∑ i, #(H i) - (Ps.map List.length).sum + Ps.length) := by
  classical
  by_cases hem : IsEmpty (Σ r, P r); · exact pocColorable_of_isEmpty _ _ _
  have hprev_uniq : ∀ {k p q : ℕ} (hp : p < Ps.length) (hq : q < Ps.length),
      pathStart w Ps[p] < k → k ≤ pathEnd w Ps[p] → pathStart w Ps[q] < k → k ≤ pathEnd w Ps[q] →
      p = q := fun hp hq _ _ _ _ ↦ by_contra fun hne ↦ by
    have := isMOCPathSystem_interval_sep hH.1 hPs hp hq hne; omega
  have hstart_uniq : ∀ {k p q : ℕ} (hp : p < Ps.length) (hq : q < Ps.length),
      pathStart w Ps[p] = k → pathStart w Ps[q] = k → p = q := fun {k p q} hp hq _ _ ↦
    by_contra fun hne ↦ by
      have := isMOCPathSystem_interval_sep hH.1 hPs hp hq hne
      have := isMOCPath_start_lt_end (hPs.1 Ps[p] (List.getElem_mem hp))
      have := isMOCPath_start_lt_end (hPs.1 Ps[q] (List.getElem_mem hq)); omega
  have hp_vert : ∀ (i : Fin t) {p : ℕ} (hp : p < Ps.length), pathStart w Ps[p] ≤ i.val →
      i.val ≤ pathEnd w Ps[p] → ∃ hj : i.val - pathStart w Ps[p] < Ps[p].length,
        Ps[p][i.val - pathStart w Ps[p]]'hj ∈ H i := fun i {p} hp hlo hhi ↦ by
    have hp_path := hPs.1 Ps[p] (List.getElem_mem hp); have hlt := isMOCPath_start_lt_end hp_path
    have hj : i.val - pathStart w Ps[p] < Ps[p].length := by dsimp [pathEnd] at hhi hlt; omega
    have hwi : w (Ps[p][i.val - pathStart w Ps[p]]'hj) = i :=
      Fin.ext (by rw [isMOCPath_weight_getElem hp_path _ hj]; omega)
    exact ⟨hj, by simpa [hwi] using hp_path.2.2.2.1 _ (List.getElem_mem hj)⟩
  have hstart_mem : ∀ (i : Fin t) {p : ℕ} (hpo : p < Ps.length), pathStart w Ps[p] = i.val →
      ∃ h0 : 0 < Ps[p].length, Ps[p][0]'h0 ∈ H i := fun i {p} hpo hp0 ↦ by
    have hlen := (hPs.1 _ (List.getElem_mem hpo)).1
    obtain ⟨_, hm⟩ := hp_vert i hpo (by omega) (by dsimp [pathEnd]; omega)
    exact ⟨by omega, by convert hm using 2; omega⟩
  have hdelta_le : ∀ i : Fin t, layerDelta w Ps i ≤ #(H i) := fun i ↦ by
    dsimp [layerDelta]; split_ifs with hp; swap; · exact Nat.zero_le _
    obtain ⟨p, hpl, _, hhi⟩ := hp; exact card_pos.mpr ⟨_, (hp_vert i hpl (by omega) hhi).2⟩
  have hpos_start : ∀ (i : Fin t), hasStart w Ps i.val → 1 ≤ #(H i) - layerDelta w Ps i := by
    rintro i ⟨p_out, hpo, hp_out⟩; obtain ⟨h0_o, hm_o⟩ := hstart_mem i hpo hp_out
    dsimp [layerDelta]; split_ifs with hp
    · obtain ⟨p_in, hpi, hlo, hhi⟩ := hp; obtain ⟨hj_i, hm_i⟩ := hp_vert i hpi (by omega) hhi
      have hv_ne : Ps[p_in][i.val - pathStart w Ps[p_in]]'hj_i ≠ Ps[p_out][0]'h0_o := fun heq ↦
        pairwise_disjoint_getElem hPs.2.1 hpi hpo (fun h ↦ by subst h; omega)
          (List.getElem_mem hj_i) (heq ▸ List.getElem_mem h0_o)
      have := Finset.one_lt_card.mpr ⟨_, hm_i, _, hm_o, hv_ne⟩; omega
    · have := card_pos.mpr ⟨_, hm_o⟩; omega
  have hoff_pos : ∀ (i : Fin t), hasPrev w Ps i.val → 1 ≤ layerOffset w H Ps i.val := by
    rintro i ⟨p, hpl, hlo, _⟩; let a : Fin t := ⟨pathStart w Ps[p], by have := i.isLt; omega⟩
    have := hpos_start a ⟨p, hpl, rfl⟩; have := layerOffset_succ w H Ps a
    have := layerOffset_mono w H Ps (k₁ := a.val + 1) (k₂ := i.val) (by dsimp [a]; omega); omega
  have hlayer : ∀ i : Fin t, ∃ c_i : (Σ r, P r) → ℕ, Set.InjOn c_i (H i : Set (Σ r, P r)) ∧
      (∀ x ∈ H i, c_i x < layerOffset w H Ps (i.val + 1)) ∧ (∀ y ∈ H i, layerOffset w H Ps i.val ≤
        c_i y ∨ ∃ (p : ℕ) (hpl : p < Ps.length) (hj : i.val - pathStart w Ps[p] < Ps[p].length),
          pathStart w Ps[p] < i.val ∧ i.val ≤ pathEnd w Ps[p] ∧
          y = Ps[p][i.val - pathStart w Ps[p]]'hj ∧ c_i y = layerOffset w H Ps i.val - 1) ∧
      (∀ (p : ℕ) (hpl : p < Ps.length) (h0 : 0 < Ps[p].length), pathStart w Ps[p] = i.val →
        ∀ x ∈ H i, x ≠ Ps[p][0]'h0 → c_i x < layerOffset w H Ps (i.val + 1) - 1) := fun i ↦ by
    let m := layerOffset w H Ps i.val - layerDelta w Ps i
    have hex : ∃ c_i : (Σ r, P r) → ℕ, IsConsecutivelyColoredFrom c_i (H i) m ∧
        (∀ {p : ℕ} (hpl : p < Ps.length) (hj : i.val - pathStart w Ps[p] < Ps[p].length),
          pathStart w Ps[p] < i.val → i.val ≤ pathEnd w Ps[p] →
          c_i (Ps[p][i.val - pathStart w Ps[p]]'hj) = m) ∧
        (∀ {p : ℕ} (hpl : p < Ps.length) (h0 : 0 < Ps[p].length), pathStart w Ps[p] = i.val →
          c_i (Ps[p][0]'h0) = m + (#(H i) - 1)) := by
      by_cases hp : hasPrev w Ps i.val
      · obtain ⟨p_in, hpi, hlo_in, hhi_in⟩ := hp
        obtain ⟨hj_in, hm_in⟩ := hp_vert i hpi (by omega) hhi_in
        by_cases hs : hasStart w Ps i.val
        · obtain ⟨p_out, hpo, hp_out⟩ := hs; obtain ⟨h0_o, hm_out⟩ := hstart_mem i hpo hp_out
          have hv_ne : Ps[p_in][i.val - pathStart w Ps[p_in]]'hj_in ≠ Ps[p_out][0]'h0_o := fun h ↦
            pairwise_disjoint_getElem hPs.2.1 hpi hpo (fun e ↦ by subst e; omega)
              (List.getElem_mem hj_in) (h ▸ List.getElem_mem h0_o)
          obtain ⟨c_i, hto⟩ := exists_consecutivelyColoredFromTo_of_ne hm_in hm_out hv_ne m
          exact ⟨c_i, hto.isConsecutivelyColoredFrom,
            fun hpl _ h1 h2 ↦ hprev_uniq hpl hpi h1 h2 hlo_in hhi_in ▸ hto.endpoints.2.2.1,
            fun hpl _ hp0 ↦ hstart_uniq hpl hpo hp0 hp_out ▸ hto.endpoints.2.2.2⟩
        · obtain ⟨c_i, _, hto⟩ := exists_consecutivelyColoredFromTo_of_fst_mem hm_in m
          exact ⟨c_i, hto.isConsecutivelyColoredFrom,
            fun hpl _ h1 h2 ↦ hprev_uniq hpl hpi h1 h2 hlo_in hhi_in ▸ hto.endpoints.2.2.1,
            fun hpl _ hp0 ↦ (hs ⟨_, hpl, hp0⟩).elim⟩
      · by_cases hs : hasStart w Ps i.val
        · obtain ⟨p_out, hpo, hp_out⟩ := hs; obtain ⟨h0_o, hm_out⟩ := hstart_mem i hpo hp_out
          obtain ⟨c_i, _, hto⟩ := exists_consecutivelyColoredFromTo_of_snd_mem hm_out m
          exact ⟨c_i, hto.isConsecutivelyColoredFrom, fun hpl _ h1 h2 ↦ (hp ⟨_, hpl, h1, h2⟩).elim,
            fun hpl _ hp0 ↦ hstart_uniq hpl hpo hp0 hp_out ▸ hto.endpoints.2.2.2⟩
        · obtain ⟨c_i, hc_i⟩ := exists_consecutivelyColoredFrom (H i) m
          exact ⟨c_i, hc_i, fun h _ a b ↦ (hp ⟨_, h, a, b⟩).elim, fun h _ a ↦ (hs ⟨_, h, a⟩).elim⟩
    obtain ⟨c_i, hc_i, h_in, h_out⟩ := hex; obtain ⟨hbnd, hinj⟩ := hc_i.bounds_and_injOn
    have hm_add : 1 ≤ #(H i) → m + #(H i) = layerOffset w H Ps (i.val + 1) := fun _ ↦ by
      rw [layerOffset_succ]; dsimp [m, layerDelta]; split_ifs with hp <;>
        [have := hoff_pos i hp; skip] <;> omega
    refine ⟨c_i, hinj, fun x h ↦ by have := hbnd x h; have := hm_add (card_pos.mpr ⟨x, h⟩); omega,
      fun y hy ↦ ?_, fun p hpl h0 hp0 x hx hne ↦ ?_⟩
    · by_cases hp : hasPrev w Ps i.val
      · have hdel : layerDelta w Ps i = 1 := by simp [layerDelta, hp]
        have hm_pos := hoff_pos i hp; obtain ⟨p_in, hpi, hlo_in, hhi_in⟩ := hp
        obtain ⟨hj_in, hm_in⟩ := hp_vert i hpi (by omega) hhi_in
        exact if hyv : y = Ps[p_in][i.val - pathStart w Ps[p_in]]'hj_in then .inr ⟨p_in, hpi,
          hj_in, hlo_in, hhi_in, hyv, by rw [hyv, h_in hpi hj_in hlo_in hhi_in]; dsimp [m]; omega⟩
        else .inl (by have := hbnd y hy; have : c_i y ≠ m := fun h ↦ hyv (hinj hy hm_in
          (h.trans (h_in hpi hj_in hlo_in hhi_in).symm)); dsimp [m] at *; omega)
      · exact .inl (by have := (hbnd y hy).1; simp [m, layerDelta, hp] at this; omega)
    · obtain ⟨_, hm_out⟩ := hstart_mem i hpl hp0
      have hc_out := h_out hpl h0 hp0; have := hbnd x hx; have := hm_add (card_pos.mpr ⟨x, hx⟩)
      have : c_i x ≠ m + (#(H i) - 1) := fun h ↦ hne (hinj hx hm_out (h.trans hc_out.symm)); omega
  have hoff_t : layerOffset w H Ps t = ∑ i, #(H i) - (Ps.map List.length).sum + Ps.length := by
    have hadd_H : layerOffset w H Ps t + ∑ i : Fin t, layerDelta w Ps i = ∑ i : Fin t, #(H i) := by
      dsimp [layerOffset]; rw [show univ.filter (fun i : Fin t ↦ i.val < t) = univ by ext; simp,
        ← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hdelta_le i)
    let Dp (p : Fin Ps.length) : Finset (Fin t) :=
      univ.filter fun i : Fin t ↦ pathStart w Ps[p.val] < i.val ∧ i.val ≤ pathEnd w Ps[p.val]
    have hbi : (univ.filter fun i : Fin t ↦ hasPrev w Ps i.val) = univ.biUnion Dp := by
      ext i; rw [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨_, p, hp, h⟩ ↦ ⟨⟨p, hp⟩, mem_univ _, Finset.mem_filter.mpr ⟨mem_univ _, h⟩⟩,
        fun ⟨p, _, hip⟩ ↦ ⟨mem_univ _, p.val, p.isLt, (Finset.mem_filter.mp hip).2⟩⟩
    have hd : ((univ : Finset (Fin Ps.length)) : Set (Fin Ps.length)).PairwiseDisjoint Dp :=
      fun p _ q _ hpq ↦ Finset.disjoint_left.mpr fun i hip hiq ↦ hpq (Fin.ext (by
        simp only [Dp, Finset.mem_filter, mem_univ, true_and] at hip hiq
        exact hprev_uniq p.isLt q.isLt hip.1 hip.2 hiq.1 hiq.2))
    have hDp_card : ∀ p : Fin Ps.length, #(Dp p) = Ps[p.val].length - 1 := fun p ↦ by
      have hp_lt := isMOCPath_start_lt_end (hPs.1 Ps[p.val] (List.getElem_mem p.isLt))
      have himg : (Dp p).image Fin.val = Ioc (pathStart w Ps[p.val]) (pathEnd w Ps[p.val]) := by
        ext n; simp only [Dp, mem_image, Finset.mem_filter, mem_univ, true_and, Finset.mem_Ioc]
        exact ⟨fun ⟨i, h, he⟩ ↦ he ▸ h, fun ⟨h1, h2⟩ ↦ ⟨⟨n, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ioc]
      dsimp [pathEnd] at hp_lt ⊢; omega
    have hdelta_sum : ∑ i, layerDelta w Ps i = ∑ p : Fin Ps.length, (Ps[p.val].length - 1) := by
      rw [show (∑ i : Fin t, layerDelta w Ps i) = #(univ.filter fun i : Fin t ↦ hasPrev w Ps i.val)
        by simp [layerDelta, Finset.sum_boole], hbi, Finset.card_biUnion hd]
      exact Finset.sum_congr rfl fun p _ ↦ hDp_card p
    have h1 : (∑ p : Fin Ps.length, (Ps[p.val].length - 1)) + ∑ _p : Fin Ps.length, 1 =
        ∑ p : Fin Ps.length, Ps[p.val].length := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by have := (hPs.1 _ (List.getElem_mem p.isLt)).1; omega
    have h2 : (∑ _p : Fin Ps.length, 1) = Ps.length := by simp
    have h3 : (∑ p : Fin Ps.length, Ps[p.val].length) = (Ps.map List.length).sum := by simp
    have hV_le_H : (Ps.map List.length).sum ≤ ∑ i : Fin t, #(H i) := by
      rw [← mocPathSubgraph_verts_ncard hPs, mocPathSubgraph_verts_ncard_eq_sum hH.1 hPs]
      exact Finset.sum_le_sum fun i _ ↦ (Set.ncard_le_ncard (s := mocLayerVerts H Ps i)
        (t := (H i : Set _)) (fun _ h ↦ h.1) (Finset.finite_toSet _)).trans_eq
        (Set.ncard_coe_finset _)
    omega
  obtain ⟨cl, hcl⟩ := Classical.axiomOfChoice hlayer
  obtain ⟨rep, hrep⟩ := Classical.axiomOfChoice fun v ↦ (hH.exists_unique_same_part v).exists
  have hstrict : ∀ {u v : Σ r, P r}, (completeMultipartiteGraph P).Adj u v → w u < w v →
      cl (w u) (rep u) < cl (w v) (rep v) := fun {u v} huv hw_lt ↦ by
    have hfst_ne : (rep u).1 ≠ (rep v).1 := by rw [(hrep u).2, (hrep v).2]; exact huv
    have hx_lt := (hcl (w u)).2.1 (rep u) (hrep u).1
    rcases (hcl (w v)).2.2.1 (rep v) (hrep v).1 with hy_ge | ⟨p, hpl, hj, hlo, hhi, hy_eq, hy_c⟩
    · have := layerOffset_mono w H Ps (k₁ := (w u).val + 1) (k₂ := (w v).val) hw_lt; omega
    · have hp_path := hPs.1 Ps[p] (List.getElem_mem hpl); obtain ⟨r_p, hr_p⟩ := hp_path.2.2.1
      have hy_fst : (rep v).1 = r_p := hy_eq ▸ hr_p _ (List.getElem_mem hj)
      rcases lt_trichotomy (w u).val (pathStart w Ps[p]) with hua | hua | hua
      · let ia : Fin t := ⟨pathStart w Ps[p], by have := (w v).isLt; omega⟩
        have hm1 := layerOffset_mono w H Ps (k₁ := (w u).val + 1) (k₂ := ia.val) hua
        have ha_pos := hpos_start ia ⟨p, hpl, rfl⟩; have hstep := layerOffset_succ w H Ps ia
        have hm2 := layerOffset_mono w H Ps (k₁ := ia.val + 1) (k₂ := (w v).val) hlo; omega
      · have h0 : 0 < Ps[p].length := by have := hp_path.1; omega
        have hxu_ne : rep u ≠ Ps[p][0]'h0 := fun hx0 ↦
          hfst_ne ((hx0 ▸ hr_p _ (List.getElem_mem h0)).trans hy_fst.symm)
        have hxc := (hcl (w u)).2.2.2 p hpl h0 hua.symm (rep u) (hrep u).1 hxu_ne
        have hm2 := layerOffset_mono w H Ps (k₁ := (w u).val + 1) (k₂ := (w v).val) hw_lt; omega
      · have h2lt : 2 < Ps[p].length := by dsimp [pathEnd] at hhi; omega
        have hju : ((w u).val - pathStart w Ps[p]) + 1 < Ps[p].length := by
          dsimp [pathEnd] at hhi; omega
        have hw_mid : w (Ps[p][(w u).val - pathStart w Ps[p]]'(Nat.lt_of_succ_lt hju)) = w u :=
          Fin.ext (by rw [isMOCPath_weight_getElem hp_path _ (Nat.lt_of_succ_lt hju)]; omega)
        have hsing := hp_path.2.2.2.2.2 h2lt _ hju (by omega) (rep u) (hw_mid.symm ▸ (hrep u).1)
        exact (hfst_ne ((hsing ▸ hr_p _ (List.getElem_mem (Nat.lt_of_succ_lt hju))).trans
          hy_fst.symm)).elim
  refine pocColorable_iff.mpr ⟨fun v ↦ ⟨cl (w v) (rep v), by
    have := (hcl (w v)).2.1 (rep v) (hrep v).1
    have := layerOffset_mono w H Ps (k₁ := (w v).val + 1) (k₂ := t) (by omega); omega⟩,
    isPOC_iff_proper_and_lt.mpr ⟨fun u v huv heq ↦ ?_, fun u v huv hw_lt ↦ hstrict huv hw_lt⟩⟩
  have hval : cl (w u) (rep u) = cl (w v) (rep v) := congrArg Fin.val heq
  rcases lt_trichotomy (w u) (w v) with hlt | hw_eq | hgt
  · exact ne_of_lt (hstrict huv hlt) hval
  · have hne : (rep u).1 ≠ (rep v).1 := by rw [(hrep u).2, (hrep v).2]; exact huv
    exact hne (congrArg Sigma.fst ((hcl (w v)).1 (hw_eq ▸ (hrep u).1) (hrep v).1 (hw_eq ▸ hval)))
  · exact ne_of_gt (hstrict huv.symm hgt) hval
/-- Constructive POC colorability bound from an arbitrary `(H₁, ..., Hₜ)`-path subgraph `S`:
`POCColorable (completeMultipartiteGraph P) w (∑ i, #(H i) - S.verts.ncard + compCount)`. -/
theorem pocColorable_completeMultipartiteGraph_of_isMOCPathSubgraph {S} (hH : IsMOC P w H)
    (hS : IsMOCPathSubgraph P w H S) : POCColorable (completeMultipartiteGraph P) w
      (∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent) := by
  obtain ⟨Ps, hPs, rfl⟩ := hS; rw [mocPathSubgraph_verts_ncard hPs, mocPathSubgraph_comp_card hPs]
  exact pocColorable_completeMultipartiteGraph_of_isMOCPathSystem hH hPs
/-- Upper bound on `chiPOC` of a complete multipartite graph from an `(H₁, ..., Hₜ)`-path
subgraph `S`. -/
theorem chiPOC_completeMultipartiteGraph_le_of_isMOCPathSubgraph {S} (hH : IsMOC P w H)
    (hS : IsMOCPathSubgraph P w H S) : chiPOC (completeMultipartiteGraph P) w ≤
      ∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent :=
  chiPOC_le (pocColorable_completeMultipartiteGraph_of_isMOCPathSubgraph hH hS)
/-- Constructive POC colorability bound for a maximum `(H₁, ..., Hₜ)`-path subgraph `S`. -/
theorem pocColorable_completeMultipartiteGraph_of_isMaxMOCPathSubgraph {S} (hH : IsMOC P w H)
    (hS : IsMaxMOCPathSubgraph P w H S) : POCColorable (completeMultipartiteGraph P) w
      (∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent) :=
  pocColorable_completeMultipartiteGraph_of_isMOCPathSubgraph hH hS.1
/-- Upper bound on `chiPOC` of a complete multipartite graph for a maximum `(H₁, ..., Hₜ)`-path
subgraph `S`. -/
theorem chiPOC_completeMultipartiteGraph_le_of_isMaxMOCPathSubgraph {S} (hH : IsMOC P w H)
    (hS : IsMaxMOCPathSubgraph P w H S) : chiPOC (completeMultipartiteGraph P) w ≤
      ∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent :=
  chiPOC_completeMultipartiteGraph_le_of_isMOCPathSubgraph hH hS.1
end MOCPaths
section ExampleK135
/-- Part sizes `![1, 3, 5]` of $K_{1,3,5}$. -/
def k135Parts : Fin 3 → ℕ := ![1, 3, 5]
@[simp] theorem k135Parts_zero : k135Parts 0 = 1 := by rfl
@[simp] theorem k135Parts_one : k135Parts 1 = 3 := by rfl
@[simp] theorem k135Parts_two : k135Parts 2 = 5 := by rfl
/-- Weight function `w : V(K_{1,3,5}) → Fin 4` in the worked example (`0`-indexed). -/
def k135Weight (v : Σ r : Fin 3, Fin (k135Parts r)) : Fin 4 := match v.1.val, v.2.val with
  | 0, _ | 1, 0 | 2, 0 => 0 | 2, 1 => 1 | 1, 1 | 2, 2 => 2 | 1, _ | 2, 3 => 3 | _, _ => 1
/-- The explicit MOC family `H₀, H₁, H₂, H₃` on `(K_{1,3,5}, k135Weight)` of total size `8`. -/
def k135MOC : Fin 4 → Finset (Σ r : Fin 3, Fin (k135Parts r))
  | 0 => {⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩}
  | 1 => {⟨2, ⟨1, by decide⟩⟩}
  | 2 => {⟨1, ⟨1, by decide⟩⟩, ⟨2, ⟨2, by decide⟩⟩}
  | 3 => {⟨1, ⟨2, by decide⟩⟩, ⟨2, ⟨3, by decide⟩⟩}
/-- Two-component path system `P₁ = [z₁, z₂, z₃]`, `P₂ = [y₂, y₃]` on `(K_{1,3,5}, w)`. -/
def k135Paths : List (List (Σ r : Fin 3, Fin (k135Parts r))) :=
  [[⟨2, ⟨0, by decide⟩⟩, ⟨2, ⟨1, by decide⟩⟩, ⟨2, ⟨2, by decide⟩⟩],
    [⟨1, ⟨1, by decide⟩⟩, ⟨1, ⟨2, by decide⟩⟩]]
/-- The 5-color POC produced by the MOC-path coloring procedure on `(K_{1,3,5}, k135Weight)`. -/
def k135Coloring (v : Σ r : Fin 3, Fin (k135Parts r)) : Fin 5 :=
  match v.1.val, v.2.val with | 0, _ => 0 | 1, 0 => 1 | 1, _ => 3 | 2, 3 => 4 | _, _ => 2
/-- `k135MOC` is an MOC of `(K_{1,3,5}, k135Weight)`. -/
theorem isMOC_k135 : IsMOC (fun r : Fin 3 ↦ Fin (k135Parts r)) k135Weight k135MOC := by
  have hmax : (∑ i : Fin 4, #(univ.filter fun r : Fin 3 ↦
      ∃ y : Fin (k135Parts r), k135Weight ⟨r, y⟩ = i)) = ∑ i : Fin 4, #(k135MOC i) := by decide
  refine ⟨fun i ↦ ⟨fun x hx y hy hne ↦ ?_, fun x hx ↦ ?_⟩, fun H' hH' ↦
    (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hmax⟩
  · fin_cases i <;> simp only [k135MOC, mem_coe, mem_insert, mem_singleton] at hx hy <;>
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · fin_cases i <;> simp only [k135MOC, mem_insert, mem_singleton] at hx <;>
      rcases hx with rfl | rfl | rfl <;> rfl
  · rw [← Finset.card_image_of_injOn (hH'.fst_injOn i)]; refine Finset.card_le_card fun r hr ↦ ?_
    obtain ⟨⟨r, y⟩, hm, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨mem_univ r, y, (hH' i).2 ⟨r, y⟩ hm⟩
/-- `k135Paths` generates a maximum `(H₀, ..., H₃)`-path subgraph of cardinality `5`. -/
theorem isMaxMOCPathSubgraph_k135 :
    IsMOCPathSystem (fun r : Fin 3 ↦ Fin (k135Parts r)) k135Weight k135MOC k135Paths ∧
      IsMaxMOCPathSubgraph (fun r : Fin 3 ↦ Fin (k135Parts r)) k135Weight k135MOC
        (mocPathSubgraph (fun r : Fin 3 ↦ Fin (k135Parts r)) k135Paths) := by
  have hsys : IsMOCPathSystem _ k135Weight k135MOC k135Paths := by
    refine ⟨?_, by simp [k135Paths, List.Disjoint], ?_, fun i ↦ ?_⟩
    · intro L hL; simp only [k135Paths, List.mem_cons, List.mem_nil_iff, or_false] at hL
      rcases hL with rfl | rfl
      · refine ⟨by decide, by decide, ⟨2, by decide⟩, by decide, fun j hj ↦ ?_,
          fun _ j hj _ x hx ↦ ?_⟩
        · change j + 1 < 3 at hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
        · change j + 1 < 3 at hj; obtain rfl : j = 1 := (by omega)
          simpa [k135Weight, k135MOC] using hx
      · refine ⟨by decide, by decide, ⟨1, by decide⟩, by decide, fun j hj ↦ ?_,
          fun h2 ↦ by simp at h2⟩
        change j + 1 < 2 at hj; obtain rfl : j = 0 := (by omega); rfl
    · simp only [k135Paths, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq, List.Pairwise.nil, and_true]
      refine ⟨(Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb ↦ by
        fin_cases a <;> fin_cases b <;> first | rfl | (revert ha; decide) | (revert hb; decide),
        fun _ h ↦ h.elim⟩
    · rw [show {x : Σ r : Fin 3, Fin (k135Parts r) | x ∈ k135MOC i ∧ ∃ L ∈ k135Paths, x ∈ L} =
          (((k135MOC i).filter fun x ↦ ∃ L ∈ k135Paths, x ∈ L : Finset _) : Set _)
        by ext x; simp, Set.ncard_coe_finset]; fin_cases i <;> decide
  refine ⟨hsys, ⟨k135Paths, hsys, rfl⟩, fun S' hS' ↦ ?_⟩
  rw [mocPathSubgraph_verts_ncard hsys]; change S'.verts.ncard ≤ 5
  have hle6 := hS'.verts_ncard_le_two_mul_sub_two isMOC_k135.1; by_contra hgt
  have hmid := (hS'.eq_two_mul_sub_two_imp (by omega) isMOC_k135.1 (by omega)).2.2 1
    (by decide) (by decide)
  have hc1 : #(k135MOC 1) = 1 := by decide
  have hle1 := (Set.ncard_le_ncard (s := {x | x ∈ k135MOC 1 ∧ x ∈ S'.verts})
    (t := (k135MOC 1 : Set _)) (fun _ h ↦ h.1) (Set.toFinite _)).trans_eq
    (by rw [Set.ncard_coe_finset, hc1]); omega
/-- `k135Coloring` is a valid 5-color POC on `(K_{1,3,5}, k135Weight)`. -/
theorem isPOC_k135Coloring : IsPOC (completeMultipartiteGraph (fun r : Fin 3 ↦ Fin (k135Parts r)))
    k135Weight k135Coloring := by
  rw [isPOC_iff]
  rintro ⟨⟨r₁, hr₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨x₂, hx₂⟩⟩
  simp only [comap_adj, top_adj, ne_eq]
  interval_cases r₁ <;> interval_cases r₂ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    k135Parts_zero, k135Parts_one, k135Parts_two] at hx₁ hx₂ <;>
    interval_cases x₁ <;> interval_cases x₂ <;>
    simp [k135Weight, k135Coloring]
/-- The exact POC chromatic number of `(K_{1,3,5}, k135Weight)` equals `5`. -/
theorem chiPOC_k135_eq_five :
    chiPOC (completeMultipartiteGraph (fun r : Fin 3 ↦ Fin (k135Parts r))) k135Weight = 5 := by
  refine le_antisymm (chiPOC_le (pocColorable_iff.mpr ⟨k135Coloring, isPOC_k135Coloring⟩)) ?_
  rw [le_chiPOC_iff]; rintro θ _ hcol; obtain ⟨c, hc⟩ := pocColorable_iff.mp hcol
  let mkV (r : Fin 3) (x : Fin (k135Parts r)) : Σ r, Fin (k135Parts r) := ⟨r, x⟩
  let x₁ := mkV 0 ⟨0, by decide⟩; let y₁ := mkV 1 ⟨0, by decide⟩; let z₂ := mkV 2 ⟨1, by decide⟩
  let y₂ := mkV 1 ⟨1, by decide⟩; let z₄ := mkV 2 ⟨3, by decide⟩
  have : (c x₁).val ≠ (c y₁).val := fun h ↦ hc.ne_of_adj (by decide) (Fin.ext h)
  have := hc.lt_of_adj (u := x₁) (v := z₂) (by decide) (by decide)
  have := hc.lt_of_adj (u := y₁) (v := z₂) (by decide) (by decide)
  have := hc.lt_of_adj (u := z₂) (v := y₂) (by decide) (by decide)
  have := hc.lt_of_adj (u := y₂) (v := z₄) (by decide) (by decide); have := (c z₄).isLt; omega
end ExampleK135
end Papers.arxiv_2102_08432
