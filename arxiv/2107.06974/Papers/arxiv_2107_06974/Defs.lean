module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jaroslaw Grytczuk, Andrzej
   Rucinski, "Multiple twins in permutations", arXiv:2107.06974,
   https://arxiv.org/abs/2107.06974. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Data.Nat.Find

/-!
# Definitions, Concatenation, and Narrow $r$-Twins

Core definitions for multiple twins in permutations from Sections 1, 2.1, and 4 of Dudek, Grytczuk,
and Ruciński, *Multiple twins in permutations* (`arXiv:2107.06974`):

1. **Similarity and $r$-twins**: `AreRTwins` (a family of $r$ pairwise disjoint, pairwise
   order-isomorphic subsequences of length $k$), `ContainsRTwins`, `twinLength` ($t^{(r)}(\pi)$),
   and `minTwinLength` ($t^{(r)}(n)$), plus unique realization on a prescribed finite set.
2. **$r$-squares**: `IsRSquare`, `squareNumber` ($s(\pi)$), and `minSquareNumber` ($s(n)$).
3. **Concatenation and narrowness**: `finsetWidth`, `AreNarrowRTwins`, and the concatenation
   criterion `AreRTwins.concat` (together with its `max`/`min` characterization).
4. **Concrete witnesses**: Examples from Section 2 on $n = 30$.

## Main declarations

- `Papers.arxiv_2107_06974.AreRTwins`, `Papers.arxiv_2107_06974.ContainsRTwins`,
  `Papers.arxiv_2107_06974.twinLength`, `Papers.arxiv_2107_06974.minTwinLength`.
- `Papers.arxiv_2107_06974.IsRSquare`, `Papers.arxiv_2107_06974.squareNumber`,
  `Papers.arxiv_2107_06974.minSquareNumber`.
- `Papers.arxiv_2107_06974.finsetWidth`, `Papers.arxiv_2107_06974.AreNarrowRTwins`,
  `Papers.arxiv_2107_06974.AreRTwins.concat`.
- `Papers.arxiv_2107_06974.existsUnique_isOrderIsomorphic_range_eq`.
- `Papers.arxiv_2107_06974.example_concat_len_six`,
  `Papers.arxiv_2107_06974.example_blocks_len_three`.

## Source correspondence

Source file: `main.tex` (Sections 1, 2.1, and 4):
- Definitions of `r`-twins and `r`-squares (`AreRTwins`, `ContainsRTwins`, `twinLength`,
  `minTwinLength`, `IsRSquare`, `squareNumber`, `minSquareNumber`).
- Narrowness and concatenation (`finsetWidth`, `AreNarrowRTwins`, `AreRTwins.concat_of_max_min`,
  Section 2.1).
- Concrete witnesses (`examplePerm30`, `example_concat_len_six` for Example 2.2,
  `example_blocks_len_three` for Example 2.3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_06974

section SimilarityAndTwins

/-- Given an injective finite sequence `x : Fin k → α` and a `k`-element finite subset `S` of a
linear order `β`, there is a unique sequence `y : Fin k → β` with range `S` that is
order-isomorphic to `x`. -/
theorem existsUnique_isOrderIsomorphic_range_eq {k : ℕ} {α β : Type*} [LinearOrder α]
    [LinearOrder β] (x : Fin k → α) (hx : Function.Injective x) (S : Finset β)
    (hS : S.card = k) :
    ∃! y : Fin k → β, Set.range y = (S : Set β) ∧ IsOrderIsomorphic y x := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨Fin.elim0, ⟨?_, fun i ↦ i.elim0⟩, fun y _ ↦ funext fun i ↦ i.elim0⟩
    rw [Finset.card_eq_zero.mp hS]
    ext b
    simp
  let p : Equiv.Perm (Fin k) := (PatternPerm.ofTuple hk x hx).perm
  have hp_iso : IsOrderIsomorphic (⇑p) x :=
    PatternPerm.isOrderIsomorphic_ofTuple hk x hx
  let e : Fin k ↪o β := S.orderEmbOfFin hS
  let y₀ : Fin k → β := fun i ↦ e (p i)
  have hy₀_range : Set.range y₀ = (S : Set β) := by
    ext b
    simp only [Set.mem_range, Finset.mem_coe, y₀]
    constructor
    · rintro ⟨i, rfl⟩
      exact S.orderEmbOfFin_mem hS (p i)
    · intro hb
      obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin S hS).symm.subset hb
      exact ⟨p.symm j, by simp [e, hj]⟩
  have hy₀_iso : IsOrderIsomorphic y₀ x := by
    intro i j
    simpa [y₀, e.lt_iff_lt] using hp_iso i j
  refine ⟨y₀, ⟨hy₀_range, hy₀_iso⟩, ?_⟩
  rintro y ⟨hy_range, hy_iso⟩
  have hy_inj : Function.Injective y := by
    intro i j hij
    rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
    · exact absurd ((hy_iso i j).mpr hlt) (by simp [hij])
    · exact hx heq
    · exact absurd ((hy_iso j i).mpr hgt) (by simp [hij])
  let g : Fin k → Fin k := fun i ↦ (S.orderIsoOfFin hS).symm ⟨y i, by
    rw [← Finset.mem_coe, ← hy_range]
    exact Set.mem_range_self i⟩
  have hg_iso : IsOrderIsomorphic g x := by
    intro i j
    have h1 : g i < g j ↔ y i < y j := (S.orderIsoOfFin hS).symm.lt_iff_lt
    exact h1.trans (hy_iso i j)
  have hg_inj : Function.Injective g := fun i j hij ↦
    hy_inj (congrArg Subtype.val ((S.orderIsoOfFin hS).symm.injective hij))
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  let q : Equiv.Perm (Fin k) := Equiv.ofBijective g hg_bij
  have hqp : q = p := by
    have hqp_iso : IsOrderIsomorphic (⇑q) (⇑p) := fun i j ↦
      (hg_iso i j).trans (hp_iso i j).symm
    exact IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm hqp_iso
  ext i
  have hy_eq : y i = e (q i) := by
    change y i = S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨y i, _⟩)
    rw [← Finset.coe_orderIsoOfFin_apply (s := S) (h := hS)]
    simp
  have hy₀_eq : y₀ i = e (p i) := rfl
  rw [hy_eq, hy₀_eq, hqp]

/-- A family `e : Fin r → (Fin k ↪o Fin n)` of `r` subsequences of length `k` forms `$r$-twins`
in `π : Fin n → α` when the index images are pairwise disjoint and all `r` value sequences are
pairwise order-isomorphic. -/
def AreRTwins {n k r : ℕ} {α : Type*} [LT α] (π : Fin n → α)
    (e : Fin r → (Fin k ↪o Fin n)) : Prop :=
  (Pairwise fun j₁ j₂ ↦ Disjoint (Set.range (e j₁)) (Set.range (e j₂))) ∧
    ∀ j₁ j₂ : Fin r, IsOrderIsomorphic (fun i ↦ π (e j₁ i)) (fun i ↦ π (e j₂ i))

theorem areRTwins_def {n k r : ℕ} {α : Type*} [LT α] (π : Fin n → α)
    (e : Fin r → (Fin k ↪o Fin n)) :
    AreRTwins π e ↔
      (Pairwise fun j₁ j₂ ↦ Disjoint (Set.range (e j₁)) (Set.range (e j₂))) ∧
        ∀ j₁ j₂ : Fin r, IsOrderIsomorphic (fun i ↦ π (e j₁ i)) (fun i ↦ π (e j₂ i)) :=
  Iff.rfl

/-- `ContainsRTwins π r k` holds if the sequence `π : Fin n → α` contains `$r$-twins` of length
`k`. -/
def ContainsRTwins {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) (r k : ℕ) : Prop :=
  ∃ e : Fin r → (Fin k ↪o Fin n), AreRTwins π e

theorem containsRTwins_def {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) (r k : ℕ) :
    ContainsRTwins π r k ↔ ∃ e : Fin r → (Fin k ↪o Fin n), AreRTwins π e :=
  Iff.rfl

@[simp]
theorem containsRTwins_zero {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) (r : ℕ) :
    ContainsRTwins π r 0 := by
  refine ⟨fun _ ↦ ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, fun {a} ↦ a.elim0⟩, ?_, ?_⟩
  · intro j₁ j₂ _
    rw [Set.disjoint_left]
    rintro x ⟨i, _⟩
    exact i.elim0
  · intro _ _ i
    exact i.elim0

theorem AreRTwins.card_mul_le {n k r : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    {e : Fin r → (Fin k ↪o Fin n)} (he : AreRTwins π e) : r * k ≤ n := by
  classical
  let S : Fin r → Finset (Fin n) := fun j ↦ Finset.univ.image (e j)
  have hdisj : Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨i₁, _, rfl⟩ := hx₁
    obtain ⟨i₂, _, hi₂⟩ := hx₂
    exact (he.1 hne).le_bot ⟨⟨i₁, rfl⟩, ⟨i₂, hi₂⟩⟩
  have hcard : ∀ j : Fin r, (S j).card = k := fun j ↦ by
    rw [Finset.card_image_of_injective _ (e j).injective, Finset.card_fin]
  have hle : (Finset.univ.biUnion S).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion S)
  rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hdisj hne)] at hle
  simpa [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hle

theorem ContainsRTwins.mul_le {n r k : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    (h : ContainsRTwins π r k) : r * k ≤ n := by
  obtain ⟨_, he⟩ := h
  exact he.card_mul_le

theorem ContainsRTwins.le_of_pos {n r k : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    (hr : 0 < r) (h : ContainsRTwins π r k) : k ≤ n :=
  le_trans (Nat.le_mul_of_pos_left k hr) h.mul_le

/-- Restricting `$r$-twins` of length `k` along an order embedding `f : Fin k' ↪o Fin k` yields
`$r$-twins` of length `k'`. -/
theorem AreRTwins.comp {n k k' r : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    {e : Fin r → (Fin k ↪o Fin n)} (he : AreRTwins π e) (f : Fin k' ↪o Fin k) :
    AreRTwins π (fun j ↦ f.trans (e j)) := by
  refine ⟨fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ ↦ (he.2 j₁ j₂).comp f⟩
  exact (he.1 hne).mono (Set.range_comp_subset_range f (e j₁))
    (Set.range_comp_subset_range f (e j₂))

theorem ContainsRTwins.mono {n r k k' : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    (hk : k' ≤ k) (h : ContainsRTwins π r k) : ContainsRTwins π r k' := by
  obtain ⟨e, he⟩ := h
  exact ⟨fun j ↦ (Fin.castLEOrderEmb hk).trans (e j), he.comp (Fin.castLEOrderEmb hk)⟩

theorem containsRTwins_comp_strictMono {n r k : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {π : Fin n → α} {f : α → β} (hf : StrictMono f) :
    ContainsRTwins (f ∘ π) r k ↔ ContainsRTwins π r k := by
  have hiso : ∀ (e : Fin r → (Fin k ↪o Fin n)) (j₁ j₂ : Fin r),
      IsOrderIsomorphic (fun i ↦ f (π (e j₁ i))) (fun i ↦ f (π (e j₂ i))) ↔
        IsOrderIsomorphic (fun i ↦ π (e j₁ i)) (fun i ↦ π (e j₂ i)) := by
    intro e j₁ j₂
    simp only [isOrderIsomorphic_def, hf.lt_iff_lt]
  constructor <;> rintro ⟨e, hdisj, hord⟩
  · exact ⟨e, hdisj, fun j₁ j₂ ↦ (hiso e j₁ j₂).mp (hord j₁ j₂)⟩
  · exact ⟨e, hdisj, fun j₁ j₂ ↦ (hiso e j₁ j₂).mpr (hord j₁ j₂)⟩

theorem containsRTwins_perm_val_iff {n r k : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsRTwins (fun i : Fin n ↦ (σ i : ℕ)) r k ↔ ContainsRTwins σ r k :=
  containsRTwins_comp_strictMono (f := Fin.val) Fin.val_strictMono

/-- Precomposing with a strictly increasing subsequence embedding `g : Fin m ↪o Fin n` preserves
`$r$-twins`. -/
theorem ContainsRTwins.of_subsequence {m n r k : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    (g : Fin m ↪o Fin n) (h : ContainsRTwins (π ∘ g) r k) : ContainsRTwins π r k := by
  obtain ⟨e, hdisj, hord⟩ := h
  refine ⟨fun j ↦ (e j).trans g, fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ ↦ hord j₁ j₂⟩
  change Disjoint (Set.range ((e j₁).trans g)) (Set.range ((e j₂).trans g))
  rw [Set.disjoint_left]
  rintro x ⟨i₁, rfl⟩ ⟨i₂, hi₂⟩
  have hgi : e j₁ i₁ = e j₂ i₂ := g.injective hi₂.symm
  exact (hdisj hne).le_bot ⟨⟨i₁, rfl⟩, ⟨i₂, hgi.symm⟩⟩

/-- `twinLength π r` is $t^{(r)}(\pi)$, the largest integer `k ≤ n` such that `π` contains
`$r$-twins` of length `k`. -/
noncomputable def twinLength {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) (r : ℕ) : ℕ :=
  by classical exact Nat.findGreatest (ContainsRTwins π r) n

theorem twinLength_def {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) (r : ℕ) :
    twinLength π r = by classical exact Nat.findGreatest (ContainsRTwins π r) n :=
  rfl

theorem twinLength_le {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) (r : ℕ) :
    twinLength π r ≤ n := by
  classical
  exact Nat.findGreatest_le n

theorem containsRTwins_twinLength {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) (r : ℕ) :
    ContainsRTwins π r (twinLength π r) := by
  classical
  exact Nat.findGreatest_spec (P := ContainsRTwins π r) (Nat.zero_le n) (containsRTwins_zero π r)

theorem le_twinLength_of_containsRTwins {n r k : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    (hk : k ≤ n) (h : ContainsRTwins π r k) : k ≤ twinLength π r := by
  classical
  exact Nat.le_findGreatest hk h

theorem le_twinLength_iff {n r k : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    (hr : 0 < r) : k ≤ twinLength π r ↔ ContainsRTwins π r k := by
  refine ⟨fun hk ↦ (containsRTwins_twinLength π r).mono hk, fun h ↦ ?_⟩
  exact le_twinLength_of_containsRTwins (h.le_of_pos hr) h

theorem twinLength_lt_of_not_containsRTwins {n r k : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    (hr : 0 < r) (h : ¬ ContainsRTwins π r k) : twinLength π r < k :=
  lt_of_not_ge fun hk ↦ h ((le_twinLength_iff hr).mp hk)

theorem twinLength_mul_le {n r : ℕ} {α : Type*} [LT α] (π : Fin n → α) :
    r * twinLength π r ≤ n :=
  (containsRTwins_twinLength π r).mul_le

theorem twinLength_comp_strictMono {n r : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (π : Fin n → α) {f : α → β} (hf : StrictMono f) (hr : 0 < r) :
    twinLength (f ∘ π) r = twinLength π r := by
  apply le_antisymm
  · rw [le_twinLength_iff hr, ← containsRTwins_comp_strictMono hf]
    exact containsRTwins_twinLength (f ∘ π) r
  · rw [le_twinLength_iff hr, containsRTwins_comp_strictMono hf]
    exact containsRTwins_twinLength π r

theorem twinLength_of_subsequence {m n r : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    (g : Fin m ↪o Fin n) (hr : 0 < r) :
    twinLength (π ∘ g) r ≤ twinLength π r := by
  rw [le_twinLength_iff hr]
  exact (containsRTwins_twinLength (π ∘ g) r).of_subsequence g

/-- `minTwinLength r n` is $t^{(r)}(n)$, the minimum of $t^{(r)}(\pi)$ over all permutations
$\pi$ of $[n]$. -/
noncomputable def minTwinLength (r n : ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦ twinLength σ r)

theorem minTwinLength_def (r n : ℕ) :
    minTwinLength r n =
      Finset.univ.inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦ twinLength σ r) :=
  rfl

theorem minTwinLength_le_twinLength (r : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    minTwinLength r n ≤ twinLength σ r :=
  Finset.inf'_le _ (Finset.mem_univ σ)

theorem exists_twinLength_eq_minTwinLength (r n : ℕ) :
    ∃ σ : Equiv.Perm (Fin n), twinLength σ r = minTwinLength r n := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin n) ↦ twinLength σ r)
  exact ⟨σ, hσ.symm⟩

theorem le_minTwinLength_iff {r n k : ℕ} (hr : 0 < r) :
    k ≤ minTwinLength r n ↔ ∀ σ : Equiv.Perm (Fin n), ContainsRTwins σ r k := by
  simp only [minTwinLength, Finset.le_inf'_iff, Finset.mem_univ, forall_true_left,
    le_twinLength_iff hr]

theorem minTwinLength_zero (r : ℕ) : minTwinLength r 0 = 0 :=
  Nat.eq_zero_of_le_zero ((minTwinLength_le_twinLength r (1 : Equiv.Perm (Fin 0))).trans
    (twinLength_le _ r))

theorem mul_minTwinLength_le (r n : ℕ) : r * minTwinLength r n ≤ n := by
  obtain ⟨σ, hσ⟩ := exists_twinLength_eq_minTwinLength r n
  rw [← hσ]
  exact twinLength_mul_le σ

end SimilarityAndTwins

section Squares

/-- A sequence `π` contains an `$r$-square` if it contains `$r$-twins` of length `r`. -/
def IsRSquare {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) (r : ℕ) : Prop :=
  ContainsRTwins π r r

theorem isRSquare_def {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) (r : ℕ) :
    IsRSquare π r ↔ ContainsRTwins π r r :=
  Iff.rfl

@[simp]
theorem isRSquare_zero {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) : IsRSquare π 0 :=
  containsRTwins_zero π 0

theorem IsRSquare.mono {n r r' : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    (hr : r' ≤ r) (h : IsRSquare π r) : IsRSquare π r' := by
  obtain ⟨e, hdisj, hord⟩ := h
  let f : Fin r' ↪o Fin r := Fin.castLEOrderEmb hr
  refine ⟨fun j ↦ f.trans (e (Fin.castLE hr j)), fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ ↦ ?_⟩
  · have hne' : Fin.castLE hr j₁ ≠ Fin.castLE hr j₂ :=
      fun heq ↦ hne (Fin.castLE_injective hr heq)
    exact (hdisj hne').mono (Set.range_comp_subset_range f (e (Fin.castLE hr j₁)))
      (Set.range_comp_subset_range f (e (Fin.castLE hr j₂)))
  · exact (hord (Fin.castLE hr j₁) (Fin.castLE hr j₂)).comp f

theorem IsRSquare.sq_le {n r : ℕ} {α : Type*} [LT α] {π : Fin n → α} (h : IsRSquare π r) :
    r ^ 2 ≤ n := by
  simpa [sq] using h.mul_le

/-- `squareNumber π` is $s(\pi)$, the largest integer `r` such that `π` contains an `$r$-square`.
-/
noncomputable def squareNumber {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) : ℕ :=
  by classical exact Nat.findGreatest (IsRSquare π) n

theorem squareNumber_def {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) :
    squareNumber π = by classical exact Nat.findGreatest (IsRSquare π) n :=
  rfl

theorem isRSquare_squareNumber {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) :
    IsRSquare π (squareNumber π) := by
  classical
  exact Nat.findGreatest_spec (P := IsRSquare π) (Nat.zero_le n) (isRSquare_zero π)

theorem le_squareNumber_iff {n r : ℕ} {α : Type*} [LT α] {π : Fin n → α} :
    r ≤ squareNumber π ↔ IsRSquare π r := by
  classical
  refine ⟨fun hr ↦ (isRSquare_squareNumber π).mono hr, fun h ↦ ?_⟩
  have hrn : r ≤ n := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) r) h.sq_le
  exact Nat.le_findGreatest hrn h

theorem squareNumber_sq_le {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) :
    (squareNumber π) ^ 2 ≤ n :=
  (isRSquare_squareNumber π).sq_le

/-- `minSquareNumber n` is $s(n)$, the minimum of $s(\pi)$ over all permutations $\pi$ of $[n]$. -/
noncomputable def minSquareNumber (n : ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦ squareNumber σ)

theorem minSquareNumber_def (n : ℕ) :
    minSquareNumber n =
      Finset.univ.inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦ squareNumber σ) :=
  rfl

theorem le_minSquareNumber_iff {n r : ℕ} :
    r ≤ minSquareNumber n ↔ ∀ σ : Equiv.Perm (Fin n), IsRSquare σ r := by
  simp only [minSquareNumber, Finset.le_inf'_iff, Finset.mem_univ, forall_true_left,
    le_squareNumber_iff]

theorem minSquareNumber_sq_le (n : ℕ) : (minSquareNumber n) ^ 2 ≤ n := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin n) ↦ squareNumber σ)
  calc
    (minSquareNumber n) ^ 2
        = (squareNumber σ) ^ 2 := by simp only [minSquareNumber_def, ← hσ]
    _ ≤ n := squareNumber_sq_le σ

end Squares

section NarrownessAndConcatenation

/-- The width $\max A - \min A$ of a finite set of integers (defined as `0` when empty). -/
def finsetWidth (A : Finset ℤ) : ℤ :=
  if h : A.Nonempty then A.max' h - A.min' h else 0

theorem finsetWidth_def (A : Finset ℤ) :
    finsetWidth A = if h : A.Nonempty then A.max' h - A.min' h else 0 :=
  rfl

theorem finsetWidth_nonneg (A : Finset ℤ) : 0 ≤ finsetWidth A := by
  rw [finsetWidth_def]
  split_ifs with h
  · exact sub_nonneg.mpr (Finset.min'_le A _ (Finset.max'_mem A h))
  · exact le_rfl

theorem finsetWidth_le_iff {A : Finset ℤ} (hA : A.Nonempty) (w : ℤ) :
    finsetWidth A ≤ w ↔ ∀ x ∈ A, ∀ y ∈ A, x - y ≤ w := by
  rw [finsetWidth_def, dite_eq_left hA]
  refine ⟨fun hw x hx y hy ↦ ?_, fun h ↦ h _ (Finset.max'_mem A hA) _ (Finset.min'_mem A hA)⟩
  have hx' : x ≤ A.max' hA := Finset.le_max' A x hx
  have hy' : A.min' hA ≤ y := Finset.min'_le A y hy
  omega

/-- `$w$-narrow` `$r$-twins`: `$r$-twins` where at every position `i`, the `r` chosen values
have width at most `w`. -/
def AreNarrowRTwins {n k r : ℕ} (π : Fin n → ℤ) (w : ℤ)
    (e : Fin r → (Fin k ↪o Fin n)) : Prop :=
  AreRTwins π e ∧ ∀ i : Fin k, finsetWidth (Finset.univ.image (fun j ↦ π (e j i))) ≤ w

theorem areNarrowRTwins_def {n k r : ℕ} (π : Fin n → ℤ) (w : ℤ)
    (e : Fin r → (Fin k ↪o Fin n)) :
    AreNarrowRTwins π w e ↔
      AreRTwins π e ∧ ∀ i : Fin k, finsetWidth (Finset.univ.image (fun j ↦ π (e j i))) ≤ w :=
  Iff.rfl

theorem areNarrowRTwins_iff_sub_le {n k r : ℕ} (hr : 0 < r) (π : Fin n → ℤ) (w : ℤ)
    (e : Fin r → (Fin k ↪o Fin n)) :
    AreNarrowRTwins π w e ↔
      AreRTwins π e ∧ ∀ i : Fin k, ∀ j₁ j₂ : Fin r, π (e j₁ i) - π (e j₂ i) ≤ w := by
  rw [areNarrowRTwins_def, and_congr_right_iff]
  intro _
  refine forall_congr' fun i ↦ ?_
  have hne : (Finset.univ.image (fun j : Fin r ↦ π (e j i))).Nonempty :=
    ⟨π (e ⟨0, hr⟩ i), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [finsetWidth_le_iff hne]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h j₁ j₂
    exact h _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
  · rintro h x ⟨j₁, rfl⟩ y ⟨j₂, rfl⟩
    exact h j₁ j₂

/-- Concatenation embedding of two position embeddings `e₁ : Fin s ↪o Fin n` and
`e₂ : Fin t ↪o Fin n` when every position of `e₁` lies strictly to the left of every position
of `e₂`. -/
def concatOrderEmb {n s t : ℕ} (e₁ : Fin s ↪o Fin n) (e₂ : Fin t ↪o Fin n)
    (hlt : ∀ i₁ : Fin s, ∀ i₂ : Fin t, e₁ i₁ < e₂ i₂) : Fin (s + t) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (Fin.addCases e₁ e₂) fun a b hab ↦ by
    cases a using Fin.addCases with
    | left a₁ =>
      cases b using Fin.addCases with
      | left b₁ =>
        simp only [Fin.addCases_left]
        refine e₁.strictMono ?_
        simp only [Fin.lt_def, Fin.val_castAdd] at hab
        exact Fin.lt_def.mpr hab
      | right b₂ =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        exact hlt a₁ b₂
    | right a₂ =>
      cases b using Fin.addCases with
      | left b₁ =>
        exfalso
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hab
        have hb₁ : (b₁ : ℕ) < s := b₁.isLt
        omega
      | right b₂ =>
        simp only [Fin.addCases_right]
        refine e₂.strictMono ?_
        simp only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] at hab
        exact Fin.lt_def.mpr hab

@[simp]
theorem concatOrderEmb_castAdd {n s t : ℕ} (e₁ : Fin s ↪o Fin n) (e₂ : Fin t ↪o Fin n)
    (hlt : ∀ i₁ : Fin s, ∀ i₂ : Fin t, e₁ i₁ < e₂ i₂) (i : Fin s) :
    concatOrderEmb e₁ e₂ hlt (Fin.castAdd t i) = e₁ i := by
  change Fin.addCases (⇑e₁) (⇑e₂) (Fin.castAdd t i) = e₁ i
  exact Fin.addCases_left i

@[simp]
theorem concatOrderEmb_natAdd {n s t : ℕ} (e₁ : Fin s ↪o Fin n) (e₂ : Fin t ↪o Fin n)
    (hlt : ∀ i₁ : Fin s, ∀ i₂ : Fin t, e₁ i₁ < e₂ i₂) (i : Fin t) :
    concatOrderEmb e₁ e₂ hlt (Fin.natAdd s i) = e₂ i := by
  change Fin.addCases (⇑e₁) (⇑e₂) (Fin.natAdd s i) = e₂ i
  exact Fin.addCases_right i

/-- Full concatenation of two `$r$-twins` of lengths `s` and `t`: if every position of the first
lies strictly to the left of every position of the second, and for every `(i₁, i₂)` either all
`r` values of the second at `i₂` lie strictly below all `r` values of the first at `i₁` or all lie
strictly above, then concatenating them produces `$r$-twins` of length `s + t`. -/
theorem AreRTwins.concat {n s t r : ℕ} {α : Type*} [LinearOrder α] {π : Fin n → α}
    {e₁ : Fin r → (Fin s ↪o Fin n)} {e₂ : Fin r → (Fin t ↪o Fin n)}
    (h₁ : AreRTwins π e₁) (h₂ : AreRTwins π e₂)
    (hpos : ∀ j₁ j₂ : Fin r, ∀ i₁ : Fin s, ∀ i₂ : Fin t, e₁ j₁ i₁ < e₂ j₂ i₂)
    (hval : ∀ (i₁ : Fin s) (i₂ : Fin t),
      (∀ j₁ j₂ : Fin r, π (e₂ j₂ i₂) < π (e₁ j₁ i₁)) ∨
        (∀ j₁ j₂ : Fin r, π (e₁ j₁ i₁) < π (e₂ j₂ i₂))) :
    AreRTwins π (fun j ↦ concatOrderEmb (e₁ j) (e₂ j) (hpos j j)) := by
  refine ⟨fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ a b ↦ ?_⟩
  · change Disjoint (Set.range (concatOrderEmb (e₁ j₁) (e₂ j₁) (hpos j₁ j₁)))
      (Set.range (concatOrderEmb (e₁ j₂) (e₂ j₂) (hpos j₂ j₂)))
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    cases a using Fin.addCases with
    | left a₁ =>
      cases b using Fin.addCases with
      | left b₁ =>
        simp only [concatOrderEmb_castAdd] at hb
        exact (h₁.1 hne).le_bot ⟨⟨a₁, rfl⟩, ⟨b₁, hb⟩⟩
      | right b₂ =>
        simp only [concatOrderEmb_castAdd, concatOrderEmb_natAdd] at hb
        exact (hpos j₁ j₂ a₁ b₂).ne hb.symm
    | right a₂ =>
      cases b using Fin.addCases with
      | left b₁ =>
        simp only [concatOrderEmb_castAdd, concatOrderEmb_natAdd] at hb
        exact (hpos j₂ j₁ b₁ a₂).ne hb
      | right b₂ =>
        simp only [concatOrderEmb_natAdd] at hb
        exact (h₂.1 hne).le_bot ⟨⟨a₂, rfl⟩, ⟨b₂, hb⟩⟩
  · cases a using Fin.addCases with
    | left a₁ =>
      cases b using Fin.addCases with
      | left b₁ =>
        simpa only [concatOrderEmb_castAdd] using h₁.2 j₁ j₂ a₁ b₁
      | right b₂ =>
        simp only [concatOrderEmb_castAdd, concatOrderEmb_natAdd]
        rcases hval a₁ b₂ with hlt | hgt
        · exact ⟨fun h ↦ False.elim (lt_asymm (hlt j₁ j₁) h),
            fun h ↦ False.elim (lt_asymm (hlt j₂ j₂) h)⟩
        · exact ⟨fun _ ↦ hgt j₂ j₂, fun _ ↦ hgt j₁ j₁⟩
    | right a₂ =>
      cases b using Fin.addCases with
      | left b₁ =>
        simp only [concatOrderEmb_castAdd, concatOrderEmb_natAdd]
        rcases hval b₁ a₂ with hlt | hgt
        · exact ⟨fun _ ↦ hlt j₂ j₂, fun _ ↦ hlt j₁ j₁⟩
        · exact ⟨fun h ↦ False.elim (lt_asymm (hgt j₁ j₁) h),
            fun h ↦ False.elim (lt_asymm (hgt j₂ j₂) h)⟩
      | right b₂ =>
        simpa only [concatOrderEmb_natAdd] using h₂.2 j₁ j₂ a₂ b₂

/-- `Finset.max'`/`Finset.min'` formulation of the concatenation criterion for `1 ≤ r`:
two `$r$-twins` whose positions are ordered blockwise and whose column value intervals `[min, max]`
are strictly separated at every column pair concatenate to `$r$-twins` of length `s + t`. -/
theorem AreRTwins.concat_of_max_min {n s t r : ℕ} (hr : 0 < r) {α : Type*} [LinearOrder α]
    {π : Fin n → α} {e₁ : Fin r → (Fin s ↪o Fin n)} {e₂ : Fin r → (Fin t ↪o Fin n)}
    (h₁ : AreRTwins π e₁) (h₂ : AreRTwins π e₂)
    (hpos : ∀ j₁ j₂ : Fin r, ∀ i₁ : Fin s, ∀ i₂ : Fin t, e₁ j₁ i₁ < e₂ j₂ i₂)
    (hval : ∀ (i₁ : Fin s) (i₂ : Fin t),
      let X : Finset α := Finset.univ.image (fun j ↦ π (e₁ j i₁))
      let Y : Finset α := Finset.univ.image (fun j ↦ π (e₂ j i₂))
      have hX : X.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hr⟩)⟩
      have hY : Y.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hr⟩)⟩
      Y.max' hY < X.min' hX ∨ X.max' hX < Y.min' hY) :
    AreRTwins π (fun j ↦ concatOrderEmb (e₁ j) (e₂ j) (hpos j j)) := by
  refine h₁.concat h₂ hpos fun i₁ i₂ ↦ ?_
  rcases hval i₁ i₂ with hlt | hgt
  · left
    intro j₁ j₂
    have hY := Finset.le_max' (Finset.univ.image (fun j ↦ π (e₂ j i₂))) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
    have hX := Finset.min'_le (Finset.univ.image (fun j ↦ π (e₁ j i₁))) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
    exact lt_of_le_of_lt hY (lt_of_lt_of_le hlt hX)
  · right
    intro j₁ j₂
    have hX := Finset.le_max' (Finset.univ.image (fun j ↦ π (e₁ j i₁))) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
    have hY := Finset.min'_le (Finset.univ.image (fun j ↦ π (e₂ j i₂))) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
    exact lt_of_le_of_lt hX (lt_of_lt_of_le hgt hY)

end NarrownessAndConcatenation

section ConcreteExamples

/-- Concrete permutation of `[30]` (shifted to `Fin 30 → ℤ`) used for the narrow-twin witness
checks below. -/
def examplePerm30 : Fin 30 → ℤ :=
  ![26, 16, 28, 29, 10, 5, 24, 27, 1, 22, 11, 8, 2, 23, 15,
    19, 25, 21, 20, 13, 9, 30, 17, 12, 18, 7, 3, 14, 4, 6]

/-- Three-element strictly increasing embedding into `Fin 30`. -/
def embOf30 (a b c : Fin 30) (hab : a < b) (hbc : b < c) : Fin 3 ↪o Fin 30 :=
  OrderEmbedding.ofStrictMono ![a, b, c] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [lt_trans hab hbc]

@[simp]
lemma embOf30_apply (a b c : Fin 30) (hab : a < b) (hbc : b < c) (i : Fin 3) :
    embOf30 a b c hab hbc i = ![a, b, c] i :=
  rfl

/-- Two pairs of `2`-twins of length `3` in `examplePerm30` (the second being `1`-narrow)
concatenate to `2`-twins of length `6`. -/
theorem example_concat_len_six :
    let e₁ : Fin 2 → (Fin 3 ↪o Fin 30) :=
      ![embOf30 0 4 7 (by decide) (by decide),
        embOf30 6 11 16 (by decide) (by decide)]
    let e₂ : Fin 2 → (Fin 3 ↪o Fin 30) :=
      ![embOf30 19 22 26 (by decide) (by decide),
        embOf30 23 24 28 (by decide) (by decide)]
    AreRTwins examplePerm30 e₁ ∧
      AreNarrowRTwins examplePerm30 1 e₂ ∧
      ContainsRTwins examplePerm30 2 6 := by
  intro e₁ e₂
  have h₁ : AreRTwins examplePerm30 e₁ := by
    refine ⟨fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ i₁ i₂ ↦ ?_⟩
    · change Disjoint (Set.range (e₁ j₁)) (Set.range (e₁ j₂))
      rw [Set.disjoint_left]
      rintro x ⟨a, rfl⟩ ⟨b, hb⟩
      fin_cases j₁ <;> fin_cases j₂ <;> simp only [ne_eq, not_true_eq_false] at hne <;>
        fin_cases a <;> fin_cases b <;>
        exact absurd hb (by decide)
    · fin_cases j₁ <;> fin_cases j₂ <;> fin_cases i₁ <;> fin_cases i₂ <;> decide
  have h₂ : AreNarrowRTwins examplePerm30 1 e₂ := by
    rw [areNarrowRTwins_iff_sub_le (by decide : 0 < 2)]
    refine ⟨⟨fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ i₁ i₂ ↦ ?_⟩, fun i j₁ j₂ ↦ ?_⟩
    · change Disjoint (Set.range (e₂ j₁)) (Set.range (e₂ j₂))
      rw [Set.disjoint_left]
      rintro x ⟨a, rfl⟩ ⟨b, hb⟩
      fin_cases j₁ <;> fin_cases j₂ <;> simp only [ne_eq, not_true_eq_false] at hne <;>
        fin_cases a <;> fin_cases b <;>
        exact absurd hb (by decide)
    · fin_cases j₁ <;> fin_cases j₂ <;> fin_cases i₁ <;> fin_cases i₂ <;> decide
    · fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
  have hpos : ∀ j₁ j₂ : Fin 2, ∀ i₁ i₂ : Fin 3, e₁ j₁ i₁ < e₂ j₂ i₂ := by
    intro j₁ j₂ i₁ i₂
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases i₁ <;> fin_cases i₂ <;> decide
  have hval : ∀ i₁ i₂ : Fin 3,
      (∀ j₁ j₂ : Fin 2, examplePerm30 (e₂ j₂ i₂) < examplePerm30 (e₁ j₁ i₁)) ∨
        (∀ j₁ j₂ : Fin 2, examplePerm30 (e₁ j₁ i₁) < examplePerm30 (e₂ j₂ i₂)) := by
    intro i₁ i₂
    fin_cases i₁ <;> fin_cases i₂
    · left; intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
    · left; intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
    · left; intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
    · right; intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
    · right; intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
    · left; intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
    · left; intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
    · left; intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
    · left; intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> decide
  exact ⟨h₁, h₂, ⟨_, h₁.concat h₂.1 hpos hval⟩⟩

/-- Block decomposition on `examplePerm30` with `r = 3` and `N = 6` yields `4`-narrow `3`-twins
of length `3`. -/
theorem example_blocks_len_three :
    let e : Fin 3 → (Fin 3 ↪o Fin 30) :=
      ![embOf30 0 1 8 (by decide) (by decide),
        embOf30 2 24 26 (by decide) (by decide),
        embOf30 3 15 28 (by decide) (by decide)]
    AreNarrowRTwins examplePerm30 4 e := by
  intro e
  rw [areNarrowRTwins_iff_sub_le (by decide : 0 < 3)]
  refine ⟨⟨fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ i₁ i₂ ↦ ?_⟩, fun i j₁ j₂ ↦ ?_⟩
  · change Disjoint (Set.range (e j₁)) (Set.range (e j₂))
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    fin_cases j₁ <;> fin_cases j₂ <;> simp only [ne_eq, not_true_eq_false] at hne <;>
      fin_cases a <;> fin_cases b <;>
      exact absurd hb (by decide)
  · fin_cases j₁ <;> fin_cases j₂ <;> fin_cases i₁ <;> fin_cases i₂ <;> decide
  · fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> decide

end ConcreteExamples

end Papers.arxiv_2107_06974
