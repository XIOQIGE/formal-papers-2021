module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Giorgis Petridis, "Almost
   orthogonal subsets of vector spaces over finite fields", arXiv:2101.09597,
   https://arxiv.org/abs/2101.09597, DOI: https://doi.org/10.1016/j.ejc.2022.103515. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09597.BilinearStructure
public import Papers.arxiv_2101_09597.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Odd-Characteristic Almost Orthogonal Constructions and Sharp Lower Bounds

This module formalizes all odd-characteristic $(3, 2)$-orthogonal and $(4, 2)$-orthogonal
constructions (`ex:1`–`ex:3`, general odd-$q$ $\varepsilon = \gamma$ construction, and dimension-$4$
$(4, 2)$ construction) and prior Ahmadi–Mohammadian odd-characteristic lower bounds from
`arXiv:2101.09597` (Ali Mohammadi and Giorgis Petridis, *Almost orthogonal subsets of vector spaces
over finite fields*), proved under standard Lean axioms. Characteristic-$2$ constructions and
small-dimension examples live in `Papers.arxiv_2101_09597.ExamplesCharTwo`.

## Main declarations

* `Papers.arxiv_2101_09597.example1Set`, `Papers.arxiv_2101_09597.example2Set`,
  `Papers.arxiv_2101_09597.example3Set`, `Papers.arxiv_2101_09597.example3DimTwoSet`, and
  `Papers.arxiv_2101_09597.evenGammaSet`: odd-characteristic $(3, 2)$-orthogonal constructions
  and sharp lower bounds on `maxKLOrthogonalCard B 3 2`.
* `Papers.arxiv_2101_09597.ahmadi_mohammadian_odd_lower_bound`: prior odd-characteristic lower
  bounds.
* `Papers.arxiv_2101_09597.fourTwoSet` and
  `Papers.arxiv_2101_09597.le_maxKLOrthogonalCard_four_two_of_epsilon_eq_one`: the
  $(4, 2)$-orthogonal construction of size $3(q^2 - 1)$ in $F^4$.
-/

public section

namespace Papers.arxiv_2101_09597

open LinearMap (BilinForm)

/-! ### Combinatorial and coordinate-block helpers -/

private lemma card_filter_add_neg {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => by_cases hp : p a <;> simp [Finset.filter_insert, hp, ha] <;> omega

private lemma exists_orth_pair_of_mem {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} (hB : B.IsSymm) {T : Finset V} {x y : V}
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) (h0 : B x y = 0) :
    ∃ U ⊆ T, U.card = 2 ∧ (U : Set V).Pairwise fun a b ↦ B a b = 0 := by
  classical
  refine ⟨{x, y}, fun z hz ↦ ?_, Finset.card_pair hne, fun a ha b hb hab ↦ ?_⟩
  · rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · exact Finset.mem_singleton.mp hz' ▸ hy
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact h0
    · rw [hB.eq]; exact h0
    · exact absurd rfl hab

private lemma exists_orth_pair_of_sub {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} {S : Set V} (hS : S.Pairwise fun a b ↦ B a b = 0)
    {T R : Finset V} (hRT : R ⊆ T) (hRS : (R : Set V) ⊆ S) (hc : 2 ≤ R.card) :
    ∃ U ⊆ T, U.card = 2 ∧ (U : Set V).Pairwise fun a b ↦ B a b = 0 := by
  obtain ⟨U, hUR, hUc⟩ := Finset.exists_subset_card_eq hc
  exact ⟨U, hUR.trans hRT, hUc, hS.mono (Set.Subset.trans hUR hRS)⟩

private lemma isKLOrthogonal_three_two_union3_of_isOrthogonalSet {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V} (hB : B.IsSymm) {S₁ S₂ S₃ : Set V}
    (h₁ : IsOrthogonalSet B S₁) (h₂ : IsOrthogonalSet B S₂) (h₃ : IsOrthogonalSet B S₃)
    (htri : ∀ a ∈ S₁, ∀ b ∈ S₂, ∀ c ∈ S₃, B a b = 0 ∨ B a c = 0 ∨ B b c = 0) :
    IsKLOrthogonal B 3 2 (S₁ ∪ S₂ ∪ S₃) := by
  classical
  obtain ⟨h₁0, h₁p⟩ := isOrthogonalSet_iff.mp h₁
  obtain ⟨h₂0, h₂p⟩ := isOrthogonalSet_iff.mp h₂
  obtain ⟨h₃0, h₃p⟩ := isOrthogonalSet_iff.mp h₃
  rw [isKLOrthogonal_iff]
  refine ⟨fun v hv ↦ ?_, fun T hTS hT ↦ ?_⟩
  · rcases hv with (hv | hv) | hv <;> [exact h₁0 v hv; exact h₂0 v hv; exact h₃0 v hv]
  · let T₁ := T.filter (· ∈ S₁); let R := T.filter (· ∉ S₁)
    let T₂ := R.filter (· ∈ S₂); let T₃ := R.filter (· ∉ S₂)
    have hR : T₁.card + R.card = 3 := (card_filter_add_neg T (· ∈ S₁)).trans hT
    have hR₂ : T₂.card + T₃.card = R.card := card_filter_add_neg R (· ∈ S₂)
    have hT₃S₃ : (T₃ : Set V) ⊆ S₃ := fun x hx ↦ by
      have hx₃ := Finset.mem_filter.mp hx; have hxR := Finset.mem_filter.mp hx₃.1
      exact (hTS hxR.1).resolve_left fun hs ↦ hs.elim hxR.2 hx₃.2
    by_cases hc₁ : 2 ≤ T₁.card
    · exact exists_orth_pair_of_sub h₁p (Finset.filter_subset _ T)
        (fun _ hx ↦ (Finset.mem_filter.mp hx).2) hc₁
    · by_cases hc₂ : 2 ≤ T₂.card
      · exact exists_orth_pair_of_sub h₂p ((Finset.filter_subset _ R).trans
          (Finset.filter_subset _ T)) (fun _ hx ↦ (Finset.mem_filter.mp hx).2) hc₂
      · by_cases hc₃ : 2 ≤ T₃.card
        · exact exists_orth_pair_of_sub h₃p ((Finset.filter_subset _ R).trans
            (Finset.filter_subset _ T)) hT₃S₃ hc₃
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : T₁.card = 1)
          obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by omega : T₂.card = 1)
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by omega : T₃.card = 1)
          have ha₁ := Finset.mem_filter.mp (ha ▸ Finset.mem_singleton_self a)
          have hb₂ := Finset.mem_filter.mp (hb ▸ Finset.mem_singleton_self b)
          have hbR := Finset.mem_filter.mp hb₂.1
          have hc₃' := Finset.mem_filter.mp (hc ▸ Finset.mem_singleton_self c)
          have hcR := Finset.mem_filter.mp hc₃'.1
          rcases htri a ha₁.2 b hb₂.2 c (hT₃S₃ (hc ▸ Finset.mem_singleton_self c)) with
            hab | hac | hbc
          · exact exists_orth_pair_of_mem hB ha₁.1 hbR.1 (fun h ↦ hbR.2 (h ▸ ha₁.2)) hab
          · exact exists_orth_pair_of_mem hB ha₁.1 hcR.1 (fun h ↦ hcR.2 (h ▸ ha₁.2)) hac
          · exact exists_orth_pair_of_mem hB hbR.1 hcR.1 (fun h ↦ hc₃'.2 (h ▸ hb₂.2)) hbc

private lemma isKLOrthogonal_three_two_union_of_isOrthogonalSet {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V} (hB : B.IsSymm) {S₁ S₂ : Set V}
    (h₁ : IsOrthogonalSet B S₁) (h₂ : IsOrthogonalSet B S₂) :
    IsKLOrthogonal B 3 2 (S₁ ∪ S₂) := by
  rw [← Set.union_empty (S₁ ∪ S₂)]
  exact isKLOrthogonal_three_two_union3_of_isOrthogonalSet hB h₁ h₂
    (isOrthogonalSet_iff.mpr ⟨fun _ h ↦ h.elim, Set.pairwise_empty _⟩) fun _ _ _ _ _ hc ↦ hc.elim

private lemma isKLOrthogonal_four_two_union3_of_isOrthogonalSet {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V} {S₁ S₂ S₃ : Set V}
    (h₁ : IsOrthogonalSet B S₁) (h₂ : IsOrthogonalSet B S₂) (h₃ : IsOrthogonalSet B S₃) :
    IsKLOrthogonal B 4 2 (S₁ ∪ S₂ ∪ S₃) := by
  classical
  obtain ⟨h₁0, h₁p⟩ := isOrthogonalSet_iff.mp h₁
  obtain ⟨h₂0, h₂p⟩ := isOrthogonalSet_iff.mp h₂
  obtain ⟨h₃0, h₃p⟩ := isOrthogonalSet_iff.mp h₃
  rw [isKLOrthogonal_iff]
  refine ⟨fun v hv ↦ ?_, fun T hTS hT ↦ ?_⟩
  · rcases hv with (hv | hv) | hv <;> [exact h₁0 v hv; exact h₂0 v hv; exact h₃0 v hv]
  · let T₁ := T.filter (· ∈ S₁); let R := T.filter (· ∉ S₁)
    let T₂ := R.filter (· ∈ S₂); let T₃ := R.filter (· ∉ S₂)
    have hR : T₁.card + R.card = 4 := (card_filter_add_neg T (· ∈ S₁)).trans hT
    have hR₂ : T₂.card + T₃.card = R.card := card_filter_add_neg R (· ∈ S₂)
    by_cases hc₁ : 2 ≤ T₁.card
    · exact exists_orth_pair_of_sub h₁p (Finset.filter_subset _ T)
        (fun _ hx ↦ (Finset.mem_filter.mp hx).2) hc₁
    · by_cases hc₂ : 2 ≤ T₂.card
      · exact exists_orth_pair_of_sub h₂p ((Finset.filter_subset _ R).trans
          (Finset.filter_subset _ T)) (fun _ hx ↦ (Finset.mem_filter.mp hx).2) hc₂
      · have hT₃sub : T₃ ⊆ T := (Finset.filter_subset _ R).trans (Finset.filter_subset _ T)
        refine exists_orth_pair_of_sub h₃p hT₃sub (fun x hx ↦ ?_) (by omega)
        have hx₃ := Finset.mem_filter.mp hx; have hxR := Finset.mem_filter.mp hx₃.1
        exact (hTS hxR.1).resolve_left fun hs ↦ hs.elim hxR.2 hx₃.2

private lemma isOrthogonalSet_singleton {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) {u : V} (hu : u ≠ 0) : IsOrthogonalSet B ({u} : Set V) :=
  isOrthogonalSet_iff.mpr
    ⟨fun _ hv ↦ (Set.mem_singleton_iff.mp hv) ▸ hu, Set.pairwise_singleton _ _⟩

private lemma isOrthogonalSet_insert_of_orth {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] {B : BilinForm F V} (hB : B.IsSymm) {S : Set V} {u : V}
    (hS : IsOrthogonalSet B S) (hu0 : u ≠ 0) (huS : ∀ x ∈ S, B x u = 0) :
    IsOrthogonalSet B (insert u S) := by
  obtain ⟨hS0, hSp⟩ := isOrthogonalSet_iff.mp hS
  rw [isOrthogonalSet_iff]
  refine ⟨fun v hv ↦ hv.elim (fun h ↦ h ▸ hu0) (hS0 v), fun v hv w hw hvw ↦ ?_⟩
  rcases hv with rfl | hv' <;> rcases hw with rfl | hw'
  · exact absurd rfl hvw
  · rw [hB.eq]; exact huS w hw'
  · exact huS v hv'
  · exact hSp hv' hw' hvw

private lemma single_val {F : Type*} [Zero F] {n : ℕ} (i j : Fin n) (a : F) :
    (Pi.single i a : Fin n → F) j = if (j : ℕ) = (i : ℕ) then a else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h, show (j : ℕ) ≠ (i : ℕ) from fun e ↦ h (Fin.ext e)]

private lemma single_one_ne_zero {F : Type*} [Zero F] [One F] [NeZero (1 : F)] {n : ℕ}
    (i : Fin n) : (Pi.single i 1 : Fin n → F) ≠ 0 := by
  intro h; have hi : (Pi.single i 1 : Fin n → F) i = 0 := congr_fun h i
  rw [Pi.single_eq_same] at hi; exact one_ne_zero hi

private def pairPos {F : Type*} [Zero F] (m n : ℕ) (x : Fin m → F) : Fin n → F :=
  fun i ↦ if h : (i : ℕ) / 2 < m then x ⟨(i : ℕ) / 2, h⟩ else 0
private def pairAlt {F : Type*} [CommRing F] (m n : ℕ) (x : Fin m → F) : Fin n → F :=
  fun i ↦ if h : (i : ℕ) / 2 < m then (-1 : F) ^ (i : ℕ) * x ⟨(i : ℕ) / 2, h⟩ else 0
private lemma pairPos_zero {F : Type*} [Zero F] (m n : ℕ) : pairPos m n (0 : Fin m → F) = 0 := by
  ext i; simp [pairPos]
private lemma pairAlt_zero {F : Type*} [CommRing F] (m n : ℕ) :
    pairAlt m n (0 : Fin m → F) = 0 := by ext i; simp [pairAlt]
private lemma pairPos_even {F : Type*} [Zero F] {m n : ℕ} (hm : 2 * m ≤ n)
    (x : Fin m → F) (j : Fin m) : pairPos m n x ⟨2 * j, by omega⟩ = x j := by
  simp [pairPos, show (2 * (j : ℕ)) / 2 = j by omega, j.isLt]
private lemma pairPos_odd {F : Type*} [Zero F] {m n : ℕ} (hm : 2 * m ≤ n)
    (x : Fin m → F) (j : Fin m) : pairPos m n x ⟨2 * j + 1, by omega⟩ = x j := by
  simp [pairPos, show (2 * (j : ℕ) + 1) / 2 = j by omega, j.isLt]
private lemma pairAlt_even {F : Type*} [CommRing F] {m n : ℕ} (hm : 2 * m ≤ n)
    (x : Fin m → F) (j : Fin m) : pairAlt m n x ⟨2 * j, by omega⟩ = x j := by
  simp [pairAlt, show (2 * (j : ℕ)) / 2 = j by omega, j.isLt, (even_two_mul (j : ℕ)).neg_one_pow]
private lemma pairAlt_odd {F : Type*} [CommRing F] {m n : ℕ} (hm : 2 * m ≤ n)
    (x : Fin m → F) (j : Fin m) : pairAlt m n x ⟨2 * j + 1, by omega⟩ = -x j := by
  simp [pairAlt, show (2 * (j : ℕ) + 1) / 2 = j by omega, j.isLt, Odd.neg_one_pow ⟨j, rfl⟩]
private lemma pairPos_ge {F : Type*} [Zero F] {m n : ℕ} (x : Fin m → F) {i : Fin n}
    (hi : 2 * m ≤ (i : ℕ)) : pairPos m n x i = 0 := by
  simp [pairPos, show ¬ (i : ℕ) / 2 < m by omega]
private lemma pairAlt_ge {F : Type*} [CommRing F] {m n : ℕ} (x : Fin m → F) {i : Fin n}
    (hi : 2 * m ≤ (i : ℕ)) : pairAlt m n x i = 0 := by
  simp [pairAlt, show ¬ (i : ℕ) / 2 < m by omega]
private lemma pairPos_injective {F : Type*} [Zero F] {m n : ℕ} (hm : 2 * m ≤ n) :
    Function.Injective (pairPos m n : (Fin m → F) → Fin n → F) :=
  fun x y h ↦ funext fun j ↦ by simpa [pairPos_even hm] using congr_fun h ⟨2 * j, by omega⟩
private lemma pairAlt_injective {F : Type*} [CommRing F] {m n : ℕ} (hm : 2 * m ≤ n) :
    Function.Injective (pairAlt m n : (Fin m → F) → Fin n → F) :=
  fun x y h ↦ funext fun j ↦ by simpa [pairAlt_even hm] using congr_fun h ⟨2 * j, by omega⟩

private lemma pair_last_eq_pos {F : Type*} [CommRing F] {m n : ℕ} (hm1 : 1 ≤ m) (_hm : 2 * m ≤ n)
    {i₁ i₂ : Fin n} (hi₁ : (i₁ : ℕ) = 2 * m - 2) (hi₂ : (i₂ : ℕ) = 2 * m - 1) :
    (Pi.single i₁ (1 : F) + Pi.single i₂ 1 : Fin n → F) =
      pairPos m n (Pi.single ⟨m - 1, by omega⟩ 1) := by
  ext i; simp only [Pi.add_apply, pairPos, single_val, hi₁, hi₂]
  split_ifs <;> first | omega | ring

private lemma pair_last_eq_alt {F : Type*} [CommRing F] {m n : ℕ} (hm1 : 1 ≤ m) (_hm : 2 * m ≤ n)
    {i₁ i₂ : Fin n} (hi₁ : (i₁ : ℕ) = 2 * m - 2) (hi₂ : (i₂ : ℕ) = 2 * m - 1) :
    (Pi.single i₁ (1 : F) - Pi.single i₂ 1 : Fin n → F) =
      pairAlt m n (Pi.single ⟨m - 1, by omega⟩ 1) := by
  ext i; simp only [Pi.sub_apply, pairAlt, single_val, hi₁, hi₂]
  split_ifs with h1 h2 h3 h4 <;> try omega
  · rw [show (i : ℕ) = 2 * (m - 1) by omega, (even_two_mul (m - 1)).neg_one_pow]; ring
  · rw [show (i : ℕ) = 2 * (m - 1) + 1 by omega, Odd.neg_one_pow ⟨m - 1, rfl⟩]; ring
  · ring
  · ring

private noncomputable def nonzeroImage {α β : Type*} [Fintype α] [Zero α] (f : α → β) :
    Finset β := by classical exact ((Finset.univ : Finset α).erase 0).image f
private lemma mem_nonzeroImage_iff {α β : Type*} [Fintype α] [Zero α] {f : α → β} {v : β} :
    v ∈ nonzeroImage f ↔ ∃ x : α, x ≠ 0 ∧ f x = v := by classical simp [nonzeroImage]
private lemma card_nonzeroImage {α β : Type*} [Fintype α] [Zero α] {f : α → β}
    (hf : Function.Injective f) : (nonzeroImage f).card = Fintype.card α - 1 := by
  classical simp [nonzeroImage, Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem]

private lemma isOrthogonalSet_nonzeroImage {F α V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] [Fintype α] [Zero α] {B : BilinForm F V} {f : α → V}
    (hf : Function.Injective f) (hf0 : f 0 = 0) (horth : ∀ x y : α, B (f x) (f y) = 0) :
    IsOrthogonalSet B (nonzeroImage f : Set V) := by
  rw [isOrthogonalSet_iff]
  refine ⟨fun v hv ↦ ?_, fun v hv w hw _ ↦ ?_⟩
  · obtain ⟨x, hx0, rfl⟩ := mem_nonzeroImage_iff.mp hv; exact fun h ↦ hx0 (hf (h.trans hf0.symm))
  · obtain ⟨x, -, rfl⟩ := mem_nonzeroImage_iff.mp hv
    obtain ⟨y, -, rfl⟩ := mem_nonzeroImage_iff.mp hw; exact horth x y

private lemma sum_prefix_pairs {F : Type*} [CommRing F] {m n : ℕ} (hm : 2 * m ≤ n)
    (d : Fin n → F) (hd : ∀ i : Fin n, (i : ℕ) < 2 * m → d i = (-1 : F) ^ (i : ℕ))
    (u v : Fin n → F) (hsupp : ∀ i : Fin n, 2 * m ≤ (i : ℕ) → u i * v i = 0) :
    ∑ i : Fin n, d i * (u i * v i) =
      ∑ j : Fin m, (u ⟨2 * j, by omega⟩ * v ⟨2 * j, by omega⟩ -
        u ⟨2 * j + 1, by omega⟩ * v ⟨2 * j + 1, by omega⟩) := by
  let g : ℕ → F := fun r ↦ if hr : r < n then d ⟨r, hr⟩ * (u ⟨r, hr⟩ * v ⟨r, hr⟩) else 0
  have htot : (∑ i : Fin n, d i * (u i * v i)) = ∑ r ∈ Finset.range n, g r := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt]
  rw [htot, ← Finset.sum_subset (Finset.range_mono hm)]
  · suffices ∀ k (hk : k ≤ m), ∑ r ∈ Finset.range (2 * k), g r =
        ∑ j : Fin k, (u ⟨2 * j, by omega⟩ * v ⟨2 * j, by omega⟩ -
          u ⟨2 * j + 1, by omega⟩ * v ⟨2 * j + 1, by omega⟩) from this m le_rfl
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih (by omega), Fin.sum_univ_castSucc]
      have hk0 : 2 * k < n := by omega
      have hk1 : 2 * k + 1 < n := by omega
      simp only [g, hk0, hk1, ↓reduceDIte, Fin.val_castSucc, Fin.val_last]
      rw [hd ⟨2 * k, hk0⟩ (by change 2 * k < 2 * m; omega),
        hd ⟨2 * k + 1, hk1⟩ (by change 2 * k + 1 < 2 * m; omega),
        (even_two_mul k).neg_one_pow, Odd.neg_one_pow ⟨k, rfl⟩]; ring
  · intro r hrn hrm; rw [Finset.mem_range] at hrn hrm
    simp [g, hrn, hsupp ⟨r, hrn⟩ (by change 2 * m ≤ r; omega)]

private lemma sum_pair_cancels {F : Type*} [CommRing F] {m n : ℕ} (hm : 2 * m ≤ n)
    (d : Fin n → F) (hd : ∀ i : Fin n, (i : ℕ) < 2 * m → d i = (-1 : F) ^ (i : ℕ))
    (u v : Fin n → F)
    (huv : ∀ j : Fin m,
      u ⟨2 * j, by omega⟩ * v ⟨2 * j, by omega⟩ =
        u ⟨2 * j + 1, by omega⟩ * v ⟨2 * j + 1, by omega⟩)
    (hsupp : ∀ i : Fin n, 2 * m ≤ (i : ℕ) → u i * v i = 0) :
    ∑ i : Fin n, d i * (u i * v i) = 0 := by
  rw [sum_prefix_pairs hm d hd u v hsupp]
  exact Finset.sum_eq_zero fun j _ ↦ sub_eq_zero.mpr (huv j)

private lemma sum_pairPos_pairAlt {F : Type*} [CommRing F] {m n : ℕ} (hm : 2 * m ≤ n)
    (d : Fin n → F) (hd : ∀ i : Fin n, (i : ℕ) < 2 * m → d i = (-1 : F) ^ (i : ℕ))
    (x y : Fin m → F) :
    ∑ i : Fin n, d i * (pairPos m n x i * pairAlt m n y i) = 2 * ∑ j : Fin m, x j * y j := by
  rw [sum_prefix_pairs hm d hd _ _ (fun i hi ↦ by simp [pairPos_ge x hi]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairPos_even hm, pairAlt_even hm, pairPos_odd hm, pairAlt_odd hm]; ring

private lemma disjoint_pairPos_pairAlt {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2)
    {m n : ℕ} (hm : 2 * m ≤ n) :
    Disjoint (nonzeroImage (pairPos m n : (Fin m → F) → Fin n → F))
      (nonzeroImage (pairAlt m n : (Fin m → F) → Fin n → F)) := by
  rw [Finset.disjoint_left]; intro v hv₁ hv₂
  obtain ⟨x, hx0, rfl⟩ := mem_nonzeroImage_iff.mp hv₁
  obtain ⟨y, _, hy⟩ := mem_nonzeroImage_iff.mp hv₂
  apply hx0; ext j
  have h0 := congr_fun hy ⟨2 * j, by omega⟩; have h1 := congr_fun hy ⟨2 * j + 1, by omega⟩
  rw [pairAlt_even hm, pairPos_even hm] at h0; rw [pairAlt_odd hm, pairPos_odd hm] at h1
  exact (mul_eq_zero.mp (by linear_combination -h0 - h1 : (2 : F) * x j = 0)).resolve_left
    (Ring.two_ne_zero hchar)

/-! ### Odd characteristic, odd dimension -/

/-- First orthogonal component $S_1$ of the odd-dimension construction over $F$ ($n \ge 3$). -/
noncomputable def example1S1 (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset (Fin n → F) := by
  classical
  exact if hn : 3 ≤ n then
    insert (Pi.single ⟨n - 3, by omega⟩ 1 + Pi.single ⟨n - 2, by omega⟩ 1 +
        Pi.single ⟨n - 1, by omega⟩ 1)
      (nonzeroImage (pairPos ((n - 1) / 2) n : (Fin ((n - 1) / 2) → F) → Fin n → F))
  else ∅

/-- Second orthogonal component $S_2$ of the odd-dimension construction for `oddNormalForm n e`. -/
noncomputable def example1S2 (F : Type*) [Field F] [Fintype F] (n : ℕ) (e : F) :
    Finset (Fin n → F) := by
  classical
  exact if hn : 3 ≤ n then
    insert (Pi.single ⟨n - 3, by omega⟩ 1 - Pi.single ⟨n - 2, by omega⟩ 1 -
        (2 * e⁻¹) • Pi.single ⟨n - 1, by omega⟩ 1)
      (nonzeroImage (pairAlt ((n - 1) / 2) n : (Fin ((n - 1) / 2) → F) → Fin n → F))
  else ∅

/-- Explicit $(3, 2)$-orthogonal subset $S = S_1 \sqcup S_2 \sqcup \{e_n\}$ of $F^n$ of size
$2q^{(n-1)/2} + 1$ for odd $n \ge 3$ and `oddNormalForm n e`. -/
noncomputable def example1Set (F : Type*) [Field F] [Fintype F] (n : ℕ) (e : F) :
    Finset (Fin n → F) := by
  classical
  exact if hn : 3 ≤ n then
    example1S1 F n ∪ example1S2 F n e ∪ {Pi.single ⟨n - 1, by omega⟩ 1}
  else ∅

@[simp]
theorem mem_example1Set_iff {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn3 : 3 ≤ n) (e : F)
    (v : Fin n → F) :
    v ∈ example1Set F n e ↔
      v = Pi.single ⟨n - 1, by omega⟩ 1 ∨ v ∈ example1S1 F n ∨ v ∈ example1S2 F n e := by
  classical simp [example1Set, hn3]

/-- Every nonzero block-constant vector $(x_1, x_1, \dots, x_k, x_k, 0)$ lies in `example1S1`. -/
theorem mem_example1S1_of_block {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn3 : 3 ≤ n)
    {x : Fin ((n - 1) / 2) → F} (hx : x ≠ 0) :
    (fun i : Fin n ↦ if h : (i : ℕ) / 2 < (n - 1) / 2 then x ⟨(i : ℕ) / 2, h⟩ else 0) ∈
      example1S1 F n := by
  classical
  simp only [example1S1, hn3, ↓reduceDIte, Finset.mem_insert]
  exact Or.inr (mem_nonzeroImage_iff.mpr ⟨x, hx, rfl⟩)

private lemma oddNormalForm_orth_last {F : Type*} [CommRing F] {k n : ℕ} (hn_eq : 2 * k + 1 = n)
    (e : F) {u v : Fin n → F} (hu : u ⟨n - 1, by omega⟩ = 0)
    (hv : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ → v i = 0) :
    oddNormalForm n e u v = 0 := by
  rw [oddNormalForm_apply, Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · simp [hu]
  · intro i _ hi; simp [hv i hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma oddNormalForm_pair_orth {F : Type*} [CommRing F] {k n : ℕ} (hn_eq : 2 * k + 1 = n)
    (e : F) :
    (∀ x y : Fin k → F, oddNormalForm n e (pairPos k n x) (pairPos k n y) = 0) ∧
      (∀ x y : Fin k → F, oddNormalForm n e (pairAlt k n x) (pairAlt k n y) = 0) := by
  have h2k : 2 * k ≤ n := by omega
  have hd : ∀ i : Fin n, (i : ℕ) < 2 * k →
      (if (i : ℕ) + 1 = n then e else (-1 : F) ^ (i : ℕ)) = (-1 : F) ^ (i : ℕ) :=
    fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> rw [oddNormalForm_apply]
  · exact sum_pair_cancels h2k _ hd _ _ (fun j ↦ by simp [pairPos_even h2k, pairPos_odd h2k])
      (fun i hi ↦ by simp [pairPos_ge x hi])
  · exact sum_pair_cancels h2k _ hd _ _ (fun j ↦ by simp [pairAlt_even h2k, pairAlt_odd h2k])
      (fun i hi ↦ by simp [pairAlt_ge x hi])

/-- `example1S1 F n` is an orthogonal set with respect to `oddNormalForm n e` for odd $n \ge 3$. -/
theorem isOrthogonalSet_example1S1 {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : Odd n)
    (hn3 : 3 ≤ n) (e : F) :
    IsOrthogonalSet (oddNormalForm n e) (example1S1 F n : Set (Fin n → F)) := by
  classical
  let k := (n - 1) / 2; have hn_eq : 2 * k + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
  have h2k : 2 * k ≤ n := by omega
  have hpos_orth := (oddNormalForm_pair_orth hn_eq e).1
  have hv₁ := pair_last_eq_pos (F := F) (m := k) (n := n) (by omega) h2k
    (i₁ := ⟨n - 3, by omega⟩) (i₂ := ⟨n - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  simp only [example1S1, hn3, ↓reduceDIte, Finset.coe_insert, hv₁]
  refine isOrthogonalSet_insert_of_orth (isSymm_oddNormalForm n e)
    (isOrthogonalSet_nonzeroImage (pairPos_injective h2k) (pairPos_zero k n) hpos_orth) ?_ ?_
  · intro h; have h0 := congr_fun h ⟨n - 1, by omega⟩
    rw [Pi.add_apply, pairPos_ge _ (by change 2 * k ≤ n - 1; omega), Pi.single_eq_same,
      zero_add] at h0; exact one_ne_zero h0
  · intro w hw; obtain ⟨x, -, rfl⟩ := mem_nonzeroImage_iff.mp hw
    rw [map_add, hpos_orth, zero_add]
    exact oddNormalForm_orth_last hn_eq e (pairPos_ge x (by change 2 * k ≤ n - 1; omega))
      fun i hi ↦ Pi.single_eq_of_ne hi _

/-- `example1S2 F n e` is an orthogonal set with respect to `oddNormalForm n e`
for odd $n \ge 3$. -/
theorem isOrthogonalSet_example1S2 {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : Odd n)
    (hn3 : 3 ≤ n) (e : F) :
    IsOrthogonalSet (oddNormalForm n e) (example1S2 F n e : Set (Fin n → F)) := by
  classical
  let k := (n - 1) / 2; have hn_eq : 2 * k + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
  have h2k : 2 * k ≤ n := by omega
  have halt_orth := (oddNormalForm_pair_orth hn_eq e).2
  have hv₂ := pair_last_eq_alt (F := F) (m := k) (n := n) (by omega) h2k
    (i₁ := ⟨n - 3, by omega⟩) (i₂ := ⟨n - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  simp only [example1S2, hn3, ↓reduceDIte, Finset.coe_insert, hv₂]
  refine isOrthogonalSet_insert_of_orth (isSymm_oddNormalForm n e)
    (isOrthogonalSet_nonzeroImage (pairAlt_injective h2k) (pairAlt_zero k n) halt_orth) ?_ ?_
  · intro h; have h0 := congr_fun h ⟨2 * (k - 1), by omega⟩
    rw [Pi.sub_apply, pairAlt_even h2k _ ⟨k - 1, by omega⟩, Pi.single_eq_same, Pi.smul_apply,
      single_val, ite_eq_right_iff.mpr (by dsimp; omega), smul_zero, sub_zero] at h0
    exact one_ne_zero h0
  · intro w hw; obtain ⟨x, -, rfl⟩ := mem_nonzeroImage_iff.mp hw
    rw [map_sub, halt_orth, zero_sub, neg_eq_zero]
    exact oddNormalForm_orth_last hn_eq e (pairAlt_ge x (by change 2 * k ≤ n - 1; omega))
      fun i hi ↦ by simp [Pi.single_eq_of_ne hi]

/-- `example1S1 F n` and `example1S2 F n e` are disjoint in odd characteristic. -/
theorem disjoint_example1S1_example1S2 {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {e : F} (he : e ≠ 0) :
    Disjoint (example1S1 F n) (example1S2 F n e) := by
  classical
  let k := (n - 1) / 2; have hn_eq : 2 * k + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
  have h2k : 2 * k ≤ n := by omega
  have hv₁ := pair_last_eq_pos (F := F) (m := k) (n := n) (by omega) h2k
    (i₁ := ⟨n - 3, by omega⟩) (i₂ := ⟨n - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have hv₂ := pair_last_eq_alt (F := F) (m := k) (n := n) (by omega) h2k
    (i₁ := ⟨n - 3, by omega⟩) (i₂ := ⟨n - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  rw [Finset.disjoint_left]; intro v hvA hvB
  simp only [example1S1, example1S2, hn3, ↓reduceDIte, Finset.mem_insert, hv₁, hv₂] at hvA hvB
  rcases hvA with rfl | hvA' <;> rcases hvB with h | hvB'
  · have h2 := congr_fun h ⟨2 * (k - 1) + 1, by omega⟩
    rw [Pi.add_apply, Pi.sub_apply, pairPos_odd h2k _ ⟨k - 1, by omega⟩,
      pairAlt_odd h2k _ ⟨k - 1, by omega⟩, Pi.single_eq_same, Pi.smul_apply, single_val,
      ite_eq_right_iff.mpr (by dsimp; omega)] at h2
    exact Ring.two_ne_zero hchar (by simp at h2; linear_combination h2)
  · obtain ⟨y, -, hy⟩ := mem_nonzeroImage_iff.mp hvB'
    have h3 := (congr_fun hy ⟨n - 1, by omega⟩).symm.trans
      (pairAlt_ge y (by change 2 * k ≤ n - 1; omega))
    rw [Pi.add_apply, pairPos_ge _ (by change 2 * k ≤ n - 1; omega), Pi.single_eq_same,
      zero_add] at h3; exact one_ne_zero h3
  · obtain ⟨x, -, hx⟩ := mem_nonzeroImage_iff.mp hvA'
    have h3 := (congr_fun (hx.trans h) ⟨n - 1, by omega⟩).symm.trans
      (pairPos_ge x (by change 2 * k ≤ n - 1; omega))
    rw [Pi.sub_apply, pairAlt_ge _ (by change 2 * k ≤ n - 1; omega), Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, zero_sub, neg_eq_zero] at h3
    exact mul_ne_zero (Ring.two_ne_zero hchar) (inv_ne_zero he) h3
  · exact Finset.disjoint_left.mp (disjoint_pairPos_pairAlt hchar h2k) hvA' hvB'

/-- `example1Set F n e` is $(3, 2)$-orthogonal with respect to `oddNormalForm n e`. -/
theorem isKLOrthogonal_example1Set {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : Odd n)
    (hn3 : 3 ≤ n) {e : F} (he : e ≠ 0) :
    IsKLOrthogonal (oddNormalForm n e) 3 2 (example1Set F n e : Set (Fin n → F)) := by
  classical
  let k := (n - 1) / 2; have hn_eq : 2 * k + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
  have h2k : 2 * k ≤ n := by omega
  let i₃ : Fin n := ⟨n - 1, by omega⟩; let j₀ : Fin k := ⟨k - 1, by omega⟩
  have hd : ∀ i : Fin n, (i : ℕ) < 2 * k →
      (if (i : ℕ) + 1 = n then e else (-1 : F) ^ (i : ℕ)) = (-1 : F) ^ (i : ℕ) :=
    fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hv₁ := pair_last_eq_pos (F := F) (m := k) (n := n) (by omega) h2k
    (i₁ := ⟨n - 3, by omega⟩) (i₂ := ⟨n - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have hv₂ := pair_last_eq_alt (F := F) (m := k) (n := n) (by omega) h2k
    (i₁ := ⟨n - 3, by omega⟩) (i₂ := ⟨n - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have hset : (example1Set F n e : Set (Fin n → F)) =
      (example1S1 F n : Set (Fin n → F)) ∪ (example1S2 F n e : Set (Fin n → F)) ∪
        ({Pi.single i₃ 1} : Set (Fin n → F)) := by simp [example1Set, hn3, i₃]
  rw [hset]
  refine isKLOrthogonal_three_two_union3_of_isOrthogonalSet (isSymm_oddNormalForm n e)
    (isOrthogonalSet_example1S1 hn hn3 e) (isOrthogonalSet_example1S2 hn hn3 e)
    (isOrthogonalSet_singleton _ (single_one_ne_zero i₃)) fun a ha b hb c hc ↦ ?_
  rw [Set.mem_singleton_iff] at hc; subst hc
  simp only [Finset.mem_coe, example1S1, example1S2, hn3, ↓reduceDIte, Finset.mem_insert] at ha hb
  rcases ha with rfl | ha'
  · rcases hb with rfl | hb'
    · left; rw [hv₁, hv₂]
      change oddNormalForm n e (pairPos k n (Pi.single j₀ 1) + Pi.single i₃ 1)
        (pairAlt k n (Pi.single j₀ 1) - (2 * e⁻¹) • Pi.single i₃ 1) = 0
      simp only [map_add, map_sub, LinearMap.add_apply]
      have h11 : oddNormalForm n e (pairPos k n (Pi.single j₀ 1))
          (pairAlt k n (Pi.single j₀ 1)) = 2 := by
        rw [oddNormalForm_apply, sum_pairPos_pairAlt h2k _ hd, Finset.sum_eq_single j₀]
        · simp [j₀]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h12 : oddNormalForm n e (pairPos k n (Pi.single j₀ 1)) (Pi.single i₃ 1) = 0 :=
        oddNormalForm_orth_last hn_eq e
          (pairPos_ge (Pi.single j₀ (1 : F)) (by change 2 * k ≤ n - 1; omega))
          fun i hi ↦ by simp [i₃, Pi.single_eq_of_ne hi]
      have h21 : oddNormalForm n e (Pi.single i₃ 1) (pairAlt k n (Pi.single j₀ 1)) = 0 := by
        rw [(isSymm_oddNormalForm n e).eq]
        exact oddNormalForm_orth_last hn_eq e
          (pairAlt_ge (Pi.single j₀ (1 : F)) (by change 2 * k ≤ n - 1; omega))
          fun i hi ↦ by simp [i₃, Pi.single_eq_of_ne hi]
      have h22 : oddNormalForm n e (Pi.single i₃ 1) ((2 * e⁻¹) • Pi.single i₃ 1) = 2 := by
        rw [oddNormalForm_apply, Finset.sum_eq_single i₃]
        · simp only [i₃, show n - 1 + 1 = n by omega, ↓reduceIte, Pi.smul_apply,
            Pi.single_eq_same, smul_eq_mul]; field_simp [he]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [BilinForm.smul_right, h11, h12, h21, h22]; ring
    · obtain ⟨y, -, rfl⟩ := mem_nonzeroImage_iff.mp hb'
      exact Or.inr (Or.inr (oddNormalForm_orth_last hn_eq e
        (pairAlt_ge y (by change 2 * k ≤ n - 1; omega)) fun i hi ↦ Pi.single_eq_of_ne hi _))
  · obtain ⟨x, -, rfl⟩ := mem_nonzeroImage_iff.mp ha'
    exact Or.inr (Or.inl (oddNormalForm_orth_last hn_eq e
      (pairPos_ge x (by change 2 * k ≤ n - 1; omega)) fun i hi ↦ Pi.single_eq_of_ne hi _))

/-- `example1Set F n e` has cardinality $2q^{(n-1)/2} + 1$. -/
theorem card_example1Set {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2)
    {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {e : F} (he : e ≠ 0) :
    (example1Set F n e).card = 2 * Fintype.card F ^ ((n - 1) / 2) + 1 := by
  classical
  let k := (n - 1) / 2; have hn_eq : 2 * k + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
  have h2k : 2 * k ≤ n := by omega
  let i₃ : Fin n := ⟨n - 1, by omega⟩
  let j₀ : Fin k := ⟨k - 1, by omega⟩
  let i_e : Fin n := ⟨2 * j₀, by omega⟩
  have hv₁ := pair_last_eq_pos (F := F) (m := k) (n := n) (by omega) h2k
    (i₁ := ⟨n - 3, by omega⟩) (i₂ := ⟨n - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have hv₂ := pair_last_eq_alt (F := F) (m := k) (n := n) (by omega) h2k
    (i₁ := ⟨n - 3, by omega⟩) (i₂ := ⟨n - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have hpos : 1 ≤ Fintype.card F ^ k := Nat.one_le_pow k _ Fintype.card_pos
  have hc₁ : (example1S1 F n).card = Fintype.card F ^ k := by
    simp only [example1S1, hn3, ↓reduceDIte, hv₁]
    rw [Finset.card_insert_of_notMem, card_nonzeroImage (pairPos_injective h2k),
      Fintype.card_fun, Fintype.card_fin]; · omega
    intro hm; obtain ⟨x, -, hx⟩ := mem_nonzeroImage_iff.mp hm
    have h := (congr_fun hx i₃).symm.trans (pairPos_ge x (by dsimp [i₃]; omega))
    rw [Pi.add_apply, pairPos_ge _ (by dsimp [i₃]; omega), Pi.single_eq_same, zero_add] at h
    exact one_ne_zero h
  have hc₂ : (example1S2 F n e).card = Fintype.card F ^ k := by
    simp only [example1S2, hn3, ↓reduceDIte, hv₂]
    rw [Finset.card_insert_of_notMem, card_nonzeroImage (pairAlt_injective h2k),
      Fintype.card_fun, Fintype.card_fin]; · omega
    intro hm; obtain ⟨y, -, hy⟩ := mem_nonzeroImage_iff.mp hm
    have h := (congr_fun hy i₃).symm.trans (pairAlt_ge y (by dsimp [i₃]; omega))
    rw [Pi.sub_apply, pairAlt_ge _ (by dsimp [i₃]; omega), Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, zero_sub, neg_eq_zero] at h
    exact mul_ne_zero (Ring.two_ne_zero hchar) (inv_ne_zero he) h
  have hdisj₃ : Disjoint (example1S1 F n ∪ example1S2 F n e) {Pi.single i₃ (1 : F)} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union, not_or]
    simp only [example1S1, example1S2, hn3, ↓reduceDIte, Finset.mem_insert, hv₁, hv₂, not_or]
    refine ⟨⟨fun h ↦ ?_, fun hm ↦ ?_⟩, ⟨fun h ↦ ?_, fun hm ↦ ?_⟩⟩
    · have h1 := congr_fun h i_e
      rw [Pi.add_apply, pairPos_even h2k _ j₀, Pi.single_eq_same, single_val,
        ite_eq_right_iff.mpr (by dsimp [i_e, i₃, j₀]; omega)] at h1
      exact one_ne_zero (by linear_combination -h1)
    · obtain ⟨x, -, hx⟩ := mem_nonzeroImage_iff.mp hm
      have h1 := (congr_fun hx i₃).symm.trans (pairPos_ge x (by dsimp [i₃]; omega))
      rw [Pi.single_eq_same] at h1; exact one_ne_zero h1
    · have h1 := congr_fun h i_e
      rw [Pi.sub_apply, pairAlt_even h2k _ j₀, Pi.single_eq_same, Pi.smul_apply, single_val,
        ite_eq_right_iff.mpr (by dsimp [i_e, i₃, j₀]; omega), smul_zero] at h1
      exact one_ne_zero (by linear_combination -h1)
    · obtain ⟨y, -, hy⟩ := mem_nonzeroImage_iff.mp hm
      have h1 := (congr_fun hy i₃).symm.trans (pairAlt_ge y (by dsimp [i₃]; omega))
      rw [Pi.single_eq_same] at h1; exact one_ne_zero h1
  simp only [example1Set, hn3, ↓reduceDIte]
  change (example1S1 F n ∪ example1S2 F n e ∪ {Pi.single i₃ (1 : F)}).card =
    2 * Fintype.card F ^ k + 1
  rw [Finset.card_union_of_disjoint hdisj₃,
    Finset.card_union_of_disjoint (disjoint_example1S1_example1S2 hchar hn hn3 he),
    hc₁, hc₂, Finset.card_singleton]; ring

/-- Lower bound $\mathcal{S}_{3,2} \ge 2q^{(n-1)/2} + 1$ for any non-degenerate symmetric bilinear
form over an odd-characteristic finite field in odd dimension $n \ge 3$. -/
theorem le_maxKLOrthogonalCard_three_two_of_odd {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    2 * Fintype.card F ^ ((n - 1) / 2) + 1 ≤ maxKLOrthogonalCard B 3 2 := by
  obtain ⟨γ, hγ⟩ := FiniteField.exists_nonsquare hchar
  have he0 : epsilon γ B ≠ 0 := by
    rcases epsilon_eq_one_or_gamma γ hBnd with h | h <;> rw [h]
    · exact one_ne_zero
    · exact fun h0 ↦ hγ (h0 ▸ IsSquare.zero)
  obtain ⟨iso⟩ := equivalent_oddNormalForm hγ hn hBsymm hBnd
  rw [maxKLOrthogonalCard_eq_of_isometryEquiv iso 3 2, ← card_example1Set hchar hn hn3 he0]
  exact card_le_maxKLOrthogonalCard (isKLOrthogonal_example1Set hn hn3 he0)

/-! ### Odd characteristic, even dimension with $\varepsilon(\mathcal{B}) = 1$ -/

/-- First orthogonal component $S_1$ of the even-dimension $\varepsilon = 1$ construction. -/
noncomputable def example2S1 (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset (Fin n → F) :=
  nonzeroImage (pairPos (n / 2) n : (Fin (n / 2) → F) → Fin n → F)

/-- Second orthogonal component $S_2$ of the even-dimension $\varepsilon = 1$ construction. -/
noncomputable def example2S2 (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset (Fin n → F) :=
  nonzeroImage (pairAlt (n / 2) n : (Fin (n / 2) → F) → Fin n → F)

/-- Explicit $(3, 2)$-orthogonal subset $S = S_1 \sqcup S_2$ of $F^n$ of size $2q^{n/2} - 2$
for even $n \ge 2$ and `evenNormalForm n 1`. -/
noncomputable def example2Set (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Finset (Fin n → F) := by classical exact example2S1 F n ∪ example2S2 F n

private lemma evenNormalForm_one_diag {F : Type*} [CommRing F] {n : ℕ} (hn : Even n) (i : Fin n) :
    (if (i : ℕ) + 1 = n then -(1 : F) else (-1 : F) ^ (i : ℕ)) = (-1 : F) ^ (i : ℕ) := by
  by_cases hi : (i : ℕ) + 1 = n
  · obtain ⟨k, hk⟩ := hn
    have hodd : Odd (i : ℕ) := ⟨k - 1, by omega⟩
    simp [hi, hodd.neg_one_pow]
  · simp [hi]

/-- `example2S1 F n` is an orthogonal set with respect to `evenNormalForm n 1` for even $n$. -/
theorem isOrthogonalSet_example2S1 {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : Even n) :
    IsOrthogonalSet (evenNormalForm n 1) (example2S1 F n : Set (Fin n → F)) := by
  have h2k : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  exact isOrthogonalSet_nonzeroImage (pairPos_injective h2k) (pairPos_zero _ n) fun x y ↦ by
    rw [evenNormalForm_apply]
    exact sum_pair_cancels h2k _ (fun i _ ↦ evenNormalForm_one_diag hn i) _ _
      (fun j ↦ by simp [pairPos_even h2k, pairPos_odd h2k])
      (fun i hi ↦ by simp [pairPos_ge x hi])

/-- `example2S2 F n` is an orthogonal set with respect to `evenNormalForm n 1` for even $n$. -/
theorem isOrthogonalSet_example2S2 {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : Even n) :
    IsOrthogonalSet (evenNormalForm n 1) (example2S2 F n : Set (Fin n → F)) := by
  have h2k : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  exact isOrthogonalSet_nonzeroImage (pairAlt_injective h2k) (pairAlt_zero _ n) fun x y ↦ by
    rw [evenNormalForm_apply]
    exact sum_pair_cancels h2k _ (fun i _ ↦ evenNormalForm_one_diag hn i) _ _
      (fun j ↦ by simp [pairAlt_even h2k, pairAlt_odd h2k])
      (fun i hi ↦ by simp [pairAlt_ge x hi])

/-- `example2Set F n` is $(3, 2)$-orthogonal with respect to `evenNormalForm n 1` for even $n$. -/
theorem isKLOrthogonal_example2Set {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : Even n) :
    IsKLOrthogonal (evenNormalForm n 1) 3 2 (example2Set F n : Set (Fin n → F)) := by
  classical
  have hcoe : (example2Set F n : Set (Fin n → F)) =
      (example2S1 F n : Set (Fin n → F)) ∪ (example2S2 F n : Set (Fin n → F)) := by
    simp [example2Set]
  exact hcoe ▸ isKLOrthogonal_three_two_union_of_isOrthogonalSet (isSymm_evenNormalForm n 1)
    (isOrthogonalSet_example2S1 hn) (isOrthogonalSet_example2S2 hn)

/-- `example2Set F n` has cardinality $2q^{n/2} - 2$ in odd characteristic for even $n$. -/
theorem card_example2Set {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2)
    {n : ℕ} (_hn : Even n) :
    (example2Set F n).card = 2 * Fintype.card F ^ (n / 2) - 2 := by
  classical
  have h2k : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  simp only [example2Set, example2S1, example2S2]
  rw [Finset.card_union_of_disjoint (disjoint_pairPos_pairAlt hchar h2k),
    card_nonzeroImage (pairPos_injective h2k), card_nonzeroImage (pairAlt_injective h2k),
    Fintype.card_fun, Fintype.card_fin]
  have hpos : 1 ≤ Fintype.card F ^ (n / 2) := Nat.one_le_pow _ _ Fintype.card_pos; omega

/-- Lower bound $\mathcal{S}_{3,2} \ge 2q^{n/2} - 2$ for any non-degenerate symmetric bilinear
form with $\varepsilon(\mathcal{B}) = 1$ in even dimension $n \ge 2$. -/
theorem le_maxKLOrthogonalCard_three_two_of_even_epsilon_eq_one {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) {n : ℕ} (hn : Even n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (heps : epsilon γ B = 1) :
    2 * Fintype.card F ^ (n / 2) - 2 ≤ maxKLOrthogonalCard B 3 2 := by
  have hchar : ringChar F ≠ 2 := fun hc ↦ hγ (FiniteField.isSquare_of_char_two hc γ)
  obtain ⟨iso⟩ := heps ▸ equivalent_evenNormalForm hγ hn hBsymm hBnd
  rw [maxKLOrthogonalCard_eq_of_isometryEquiv iso 3 2, ← card_example2Set hchar hn]
  exact card_le_maxKLOrthogonalCard (isKLOrthogonal_example2Set hn)

/-! ### Even dimension $n = 2$ and $\varepsilon(\mathcal{B}) = \gamma$ -/

/-- Explicit $4$-element $(3, 2)$-orthogonal subset $\{e_1, 2e_1, e_2, 2e_2\} \subseteq F^2$. -/
noncomputable def example3DimTwoSet (F : Type*) [Field F] : Finset (Fin 2 → F) := by
  classical
  exact {Pi.single (0 : Fin 2) 1, (2 : F) • Pi.single (0 : Fin 2) 1,
    Pi.single (1 : Fin 2) 1, (2 : F) • Pi.single (1 : Fin 2) 1}

/-- `example3DimTwoSet F` is $(3, 2)$-orthogonal of size $4$ with respect to `evenNormalForm 2 e`
whenever $\mathrm{char}(F) \neq 2$. -/
theorem isKLOrthogonal_and_card_example3DimTwoSet {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) (e : F) :
    IsKLOrthogonal (evenNormalForm 2 e) 3 2 (example3DimTwoSet F : Set (Fin 2 → F)) ∧
      (example3DimTwoSet F).card = 4 := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h21 : (2 : F) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h)
  let e₀ : Fin 2 → F := Pi.single (0 : Fin 2) 1; let e₁ : Fin 2 → F := Pi.single (1 : Fin 2) 1
  have he₀ : e₀ ≠ 0 := single_one_ne_zero (0 : Fin 2)
  have he₁ : e₁ ≠ 0 := single_one_ne_zero (1 : Fin 2)
  have hB01 : evenNormalForm 2 e e₀ e₁ = 0 := by
    rw [evenNormalForm_apply, Fin.sum_univ_two]; simp [e₀, e₁]
  have hA₁ : IsOrthogonalSet (evenNormalForm 2 e) ({e₀, e₁} : Set (Fin 2 → F)) :=
    isOrthogonalSet_insert_of_orth (isSymm_evenNormalForm 2 e) (isOrthogonalSet_singleton _ he₁)
      he₀ fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, (isSymm_evenNormalForm 2 e).eq, hB01]
  have hA₂ : IsOrthogonalSet (evenNormalForm 2 e)
      ({(2 : F) • e₀, (2 : F) • e₁} : Set (Fin 2 → F)) :=
    isOrthogonalSet_insert_of_orth (isSymm_evenNormalForm 2 e)
      (isOrthogonalSet_singleton _ (smul_ne_zero h2 he₁)) (smul_ne_zero h2 he₀) fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx, (isSymm_evenNormalForm 2 e).eq]; simp [hB01]
  have hset : (example3DimTwoSet F : Set (Fin 2 → F)) =
      ({e₀, e₁} : Set (Fin 2 → F)) ∪ {(2 : F) • e₀, (2 : F) • e₁} := by
    ext v; simp [example3DimTwoSet, e₀, e₁]; tauto
  refine ⟨hset ▸ isKLOrthogonal_three_two_union_of_isOrthogonalSet
    (isSymm_evenNormalForm 2 e) hA₁ hA₂, ?_⟩
  change ({e₀, (2 : F) • e₀, e₁, (2 : F) • e₁} : Finset (Fin 2 → F)).card = 4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · intro h; have h1 := congr_fun (Finset.mem_singleton.mp h) 1
    simp only [e₁, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
    exact h21 h1.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := congr_fun h 0
      simp only [e₀, e₁, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one] at h0
      exact h2 h0
    · have h0 := congr_fun h 0
      simp only [e₀, e₁, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one, mul_zero] at h0
      exact h2 h0
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := congr_fun h 0
      simp only [e₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h0
      exact h21 h0.symm
    · have h0 := congr_fun h 0; simp [e₀, e₁] at h0
    · have h0 := congr_fun h 0; simp [e₀, e₁] at h0

/-- Lower bound $\mathcal{S}_{3,2} \ge 4$ for any non-degenerate symmetric bilinear form on $F^2$
over an odd-characteristic finite field. -/
theorem le_maxKLOrthogonalCard_three_two_dim_two {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {B : BilinForm F (Fin 2 → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) : 4 ≤ maxKLOrthogonalCard B 3 2 := by
  classical
  cases nonempty_fintype F
  obtain ⟨γ, hγ⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨iso⟩ := equivalent_evenNormalForm hγ ⟨1, rfl⟩ hBsymm hBnd
  obtain ⟨hkl, hcard⟩ := isKLOrthogonal_and_card_example3DimTwoSet hchar (epsilon γ B)
  rw [maxKLOrthogonalCard_eq_of_isometryEquiv iso 3 2, ← hcard]
  exact card_le_maxKLOrthogonalCard hkl

private def tail2 {F : Type*} [AddCommGroup F] {n : ℕ} (hn2 : 2 ≤ n) (s t : F) : Fin n → F :=
  Pi.single ⟨n - 2, by omega⟩ s + Pi.single ⟨n - 1, by omega⟩ t
private lemma tail2_low {F : Type*} [AddCommGroup F] {n : ℕ} (hn2 : 2 ≤ n) (s t : F) {i : Fin n}
    (hi : (i : ℕ) < n - 2) : tail2 hn2 s t i = 0 := by
  simp [tail2, single_val, show (i : ℕ) ≠ n - 2 by omega, show (i : ℕ) ≠ n - 1 by omega]
private lemma tail2_fst {F : Type*} [AddCommGroup F] {n : ℕ} (hn2 : 2 ≤ n) (s t : F) :
    tail2 hn2 s t ⟨n - 2, by omega⟩ = s := by simp [tail2, show n - 2 ≠ n - 1 by omega]
private lemma tail2_snd {F : Type*} [AddCommGroup F] {n : ℕ} (hn2 : 2 ≤ n) (s t : F) :
    tail2 hn2 s t ⟨n - 1, by omega⟩ = t := by simp [tail2, show n - 1 ≠ n - 2 by omega]

private lemma evenNormalForm_tail2 {F : Type*} [CommRing F] {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (e s₁ t₁ s₂ t₂ : F) :
    evenNormalForm n e (tail2 hn2 s₁ t₁) (tail2 hn2 s₂ t₂) = s₁ * s₂ - e * (t₁ * t₂) := by
  obtain ⟨k, hk⟩ := hn
  let a : Fin n := ⟨n - 2, by omega⟩; let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  rw [evenNormalForm_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase a).erase b,
      (if (i : ℕ) + 1 = n then -e else (-1 : F) ^ (i : ℕ)) *
        (tail2 hn2 s₁ t₁ i * tail2 hn2 s₂ t₂ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have h2 := (Finset.mem_erase.mp hi).1
      have : (i : ℕ) ≠ n - 2 := fun hv ↦ h1 (Fin.ext hv)
      have : (i : ℕ) ≠ n - 1 := fun hv ↦ h2 (Fin.ext hv)
      have hlt : (i : ℕ) < n - 2 := by omega
      simp [tail2_low hn2 s₁ t₁ hlt]
  have hev : (-1 : F) ^ (n - 2) = 1 := by
    rw [show n - 2 = 2 * (k - 1) by omega]; exact (even_two_mul (k - 1)).neg_one_pow
  rw [hrest, add_zero]
  simp only [a, b, tail2_fst, tail2_snd, show n - 2 + 1 ≠ n by omega,
    show n - 1 + 1 = n by omega, ↓reduceIte, hev]; ring

private noncomputable def evenBlockS1 {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn2 : 2 ≤ n) (hm1 : 1 ≤ n / 2 - 1) (s₁ t₁ s₂ t₂ : F) : Finset (Fin n → F) := by
  classical
  let m := n / 2 - 1; let v₁ := pairPos m n (Pi.single ⟨m - 1, by omega⟩ (1 : F))
  exact nonzeroImage (pairPos m n : (Fin m → F) → Fin n → F) ∪
    {v₁ + tail2 hn2 s₁ t₁, v₁ + tail2 hn2 s₂ t₂}

private noncomputable def evenBlockS2 {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn2 : 2 ≤ n) (hm1 : 1 ≤ n / 2 - 1) (c₂₁ c₂₂ d s₁ t₁ s₂ t₂ : F) : Finset (Fin n → F) := by
  classical
  let m := n / 2 - 1; let a₀ : Fin m → F := Pi.single ⟨m - 1, by omega⟩ 1
  exact nonzeroImage (pairAlt m n : (Fin m → F) → Fin n → F) ∪
    {pairAlt m n (c₂₁ • a₀) + tail2 hn2 (d * s₁) (d * t₁),
      pairAlt m n (c₂₂ • a₀) + tail2 hn2 (d * s₂) (d * t₂)}

private noncomputable def evenBlockS3 {F : Type*} [AddCommGroup F] {n : ℕ}
    (hn2 : 2 ≤ n) (s₁ t₁ s₂ t₂ : F) : Finset (Fin n → F) := by
  classical exact {tail2 hn2 s₁ t₁, tail2 hn2 s₂ t₂}

private lemma even_block_orth_and_card {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) (hm1 : 1 ≤ n / 2 - 1)
    (e c₂₁ c₂₂ d : F) (hc₂₁ : c₂₁ ≠ 0) (hc₂₂ : c₂₂ ≠ 0) (hd0 : d ≠ 0) (s₁ t₁ s₂ t₂ : F)
    (ht10 : s₁ ≠ 0 ∨ t₁ ≠ 0) (ht20 : s₂ ≠ 0 ∨ t₂ ≠ 0) (ht12 : (s₁, t₁) ≠ (s₂, t₂))
    (hB12 : s₁ * s₂ - e * (t₁ * t₂) = 0)
    (hB11 : 2 * c₂₁ + d * (s₁ * s₁ - e * (t₁ * t₁)) = 0)
    (hB22 : 2 * c₂₂ + d * (s₂ * s₂ - e * (t₂ * t₂)) = 0) :
    let S₁ := evenBlockS1 hn2 hm1 s₁ t₁ s₂ t₂
    let S₂ := evenBlockS2 hn2 hm1 c₂₁ c₂₂ d s₁ t₁ s₂ t₂
    let S₃ := evenBlockS3 hn2 s₁ t₁ s₂ t₂
    let S : Finset (Fin n → F) := by classical exact S₁ ∪ S₂ ∪ S₃
    IsOrthogonalSet (evenNormalForm n e) (S₁ : Set (Fin n → F)) ∧
      IsOrthogonalSet (evenNormalForm n e) (S₂ : Set (Fin n → F)) ∧
      IsOrthogonalSet (evenNormalForm n e) (S₃ : Set (Fin n → F)) ∧
      IsKLOrthogonal (evenNormalForm n e) 3 2 (S : Set (Fin n → F)) ∧
      S.card = 2 * Fintype.card F ^ (n / 2 - 1) + 4 := by
  classical
  let m := n / 2 - 1; have hm_eq : 2 * m = n - 2 := by obtain ⟨k, rfl⟩ := hn; omega
  have h2m : 2 * m ≤ n := by omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hdst₁ : d * s₁ ≠ 0 ∨ d * t₁ ≠ 0 := ht10.imp (mul_ne_zero hd0) (mul_ne_zero hd0)
  have hdst₂ : d * s₂ ≠ 0 ∨ d * t₂ ≠ 0 := ht20.imp (mul_ne_zero hd0) (mul_ne_zero hd0)
  have hd : ∀ i : Fin n, (i : ℕ) < 2 * m →
      (if (i : ℕ) + 1 = n then -e else (-1 : F) ^ (i : ℕ)) = (-1 : F) ^ (i : ℕ) :=
    fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hSymm := isSymm_evenNormalForm n e
  let j₀ : Fin m := ⟨m - 1, by omega⟩; let a₀ : Fin m → F := Pi.single j₀ 1
  let v₁ := pairPos m n a₀; let r₁ := tail2 hn2 s₁ t₁; let r₂ := tail2 hn2 s₂ t₂
  let r₁' := tail2 hn2 (d * s₁) (d * t₁); let r₂' := tail2 hn2 (d * s₂) (d * t₂)
  let q₁ := pairAlt m n (c₂₁ • a₀) + r₁'; let q₂ := pairAlt m n (c₂₂ • a₀) + r₂'
  have hpos_orth : ∀ x y : Fin m → F, evenNormalForm n e (pairPos m n x) (pairPos m n y) = 0 :=
    fun x y ↦ by
      rw [evenNormalForm_apply]
      exact sum_pair_cancels h2m _ hd _ _ (fun j ↦ by simp [pairPos_even h2m, pairPos_odd h2m])
        (fun i hi ↦ by simp [pairPos_ge x hi])
  have halt_orth : ∀ x y : Fin m → F, evenNormalForm n e (pairAlt m n x) (pairAlt m n y) = 0 :=
    fun x y ↦ by
      rw [evenNormalForm_apply]
      exact sum_pair_cancels h2m _ hd _ _ (fun j ↦ by simp [pairAlt_even h2m, pairAlt_odd h2m])
        (fun i hi ↦ by simp [pairAlt_ge x hi])
  have hlow_tail : ∀ (u : Fin n → F), (∀ i : Fin n, 2 * m ≤ (i : ℕ) → u i = 0) →
      ∀ s t : F, evenNormalForm n e u (tail2 hn2 s t) = 0 := fun u hu s t ↦ by
    rw [evenNormalForm_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < n - 2 <;> [simp [tail2_low hn2 s t hi]; simp [hu i (by omega)]]
  have hB_ut : ∀ {u w : Fin n → F}, (∀ i : Fin n, 2 * m ≤ (i : ℕ) → u i = 0) →
      (∀ i : Fin n, 2 * m ≤ (i : ℕ) → w i = 0) → ∀ a₁ b₁ a₂ b₂ : F,
      evenNormalForm n e (u + tail2 hn2 a₁ b₁) (w + tail2 hn2 a₂ b₂) =
        evenNormalForm n e u w + (a₁ * a₂ - e * (b₁ * b₂)) := fun {u w} hu hw a₁ b₁ a₂ b₂ ↦ by
    simp only [map_add, LinearMap.add_apply]
    rw [hlow_tail _ hu, hSymm.eq (tail2 hn2 a₁ b₁) w, hlow_tail _ hw,
      evenNormalForm_tail2 hn hn2]; ring
  have hpa_a₀ : ∀ c : F, evenNormalForm n e v₁ (pairAlt m n (c • a₀)) = 2 * c := fun c ↦ by
    rw [evenNormalForm_apply, sum_pairPos_pairAlt h2m _ hd, Finset.sum_eq_single j₀]
    · simp [a₀]
    · intro j _ hj; simp [a₀, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htail_val : ∀ (u : Fin n → F), (∀ i : Fin n, 2 * m ≤ (i : ℕ) → u i = 0) →
      ∀ s t : F, (u + tail2 hn2 s t) ⟨n - 2, by omega⟩ = s ∧
        (u + tail2 hn2 s t) ⟨n - 1, by omega⟩ = t := fun u hu s t ↦
    ⟨by rw [Pi.add_apply, hu _ (by change 2 * m ≤ n - 2; omega), tail2_fst, zero_add],
      by rw [Pi.add_apply, hu _ (by change 2 * m ≤ n - 1; omega), tail2_snd, zero_add]⟩
  have hne0_ut : ∀ (u : Fin n → F), (∀ i : Fin n, 2 * m ≤ (i : ℕ) → u i = 0) →
      ∀ s t : F, (s ≠ 0 ∨ t ≠ 0) → u + tail2 hn2 s t ≠ 0 := fun u hu s t hst h0 ↦
    hst.elim (fun h ↦ h ((htail_val u hu s t).1.symm.trans (congr_fun h0 _)))
      (fun h ↦ h ((htail_val u hu s t).2.symm.trans (congr_fun h0 _)))
  have hnot_im : ∀ {f : (Fin m → F) → Fin n → F},
      (∀ x, ∀ i : Fin n, 2 * m ≤ (i : ℕ) → f x i = 0) →
      ∀ (u : Fin n → F), (∀ i : Fin n, 2 * m ≤ (i : ℕ) → u i = 0) →
      ∀ s t : F, (s ≠ 0 ∨ t ≠ 0) → u + tail2 hn2 s t ∉ nonzeroImage f :=
    fun hf u hu s t hst hm' ↦ by
      obtain ⟨x, -, hx⟩ := mem_nonzeroImage_iff.mp hm'
      exact hst.elim
        (fun h ↦ h ((htail_val u hu s t).1.symm.trans ((congr_fun hx _).symm.trans
          (hf x _ (by change 2 * m ≤ n - 2; omega)))))
        (fun h ↦ h ((htail_val u hu s t).2.symm.trans ((congr_fun hx _).symm.trans
          (hf x _ (by change 2 * m ≤ n - 1; omega)))))
  have hr_ne : ∀ {s s' t t' : F}, (s, t) ≠ (s', t') → ∀ (u₁ u₂ : Fin n → F),
      (∀ i : Fin n, 2 * m ≤ (i : ℕ) → u₁ i = 0) → (∀ i : Fin n, 2 * m ≤ (i : ℕ) → u₂ i = 0) →
      u₁ + tail2 hn2 s t ≠ u₂ + tail2 hn2 s' t' := fun hne u₁ u₂ hu₁ hu₂ h ↦ hne <| Prod.ext
    ((htail_val u₁ hu₁ _ _).1.symm.trans ((congr_fun h _).trans (htail_val u₂ hu₂ _ _).1))
    ((htail_val u₁ hu₁ _ _).2.symm.trans ((congr_fun h _).trans (htail_val u₂ hu₂ _ _).2))
  have hpos : 1 ≤ Fintype.card F ^ m := Nat.one_le_pow m _ Fintype.card_pos
  have hcomp : ∀ (f : (Fin m → F) → Fin n → F) (hf_inj : Function.Injective f) (hf0 : f 0 = 0)
      (hfo : ∀ x y, evenNormalForm n e (f x) (f y) = 0)
      (hf_ge : ∀ x, ∀ i : Fin n, 2 * m ≤ (i : ℕ) → f x i = 0)
      (x₁ x₂ : Fin m → F) (a₁ b₁ a₂ b₂ : F) (ha₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) (ha₂ : a₂ ≠ 0 ∨ b₂ ≠ 0)
      (hne : (a₁, b₁) ≠ (a₂, b₂)) (hab0 : a₁ * a₂ - e * (b₁ * b₂) = 0),
      let C : Finset (Fin n → F) :=
        nonzeroImage f ∪ {f x₁ + tail2 hn2 a₁ b₁, f x₂ + tail2 hn2 a₂ b₂}
      IsOrthogonalSet (evenNormalForm n e) (C : Set (Fin n → F)) ∧
        C.card = Fintype.card F ^ m + 1 :=
    fun f hf_inj hf0 hfo hf_ge x₁ x₂ a₁ b₁ a₂ b₂ ha₁ ha₂ hne hab0 ↦ by
      refine ⟨?_, ?_⟩
      · have hcoe : ((nonzeroImage f ∪ {f x₁ + tail2 hn2 a₁ b₁, f x₂ + tail2 hn2 a₂ b₂} :
            Finset _) : Set (Fin n → F)) = insert (f x₁ + tail2 hn2 a₁ b₁)
            (insert (f x₂ + tail2 hn2 a₂ b₂) (nonzeroImage f : Set _)) := by ext v; simp
        rw [hcoe]
        refine isOrthogonalSet_insert_of_orth hSymm (isOrthogonalSet_insert_of_orth hSymm
          (isOrthogonalSet_nonzeroImage hf_inj hf0 hfo)
          (hne0_ut _ (hf_ge x₂) _ _ ha₂) fun w hw ↦ ?_)
          (hne0_ut _ (hf_ge x₁) _ _ ha₁) fun w hw ↦ ?_
        · obtain ⟨x, -, rfl⟩ := mem_nonzeroImage_iff.mp hw
          rw [map_add, hfo, hlow_tail _ (hf_ge x), add_zero]
        · rcases hw with rfl | hw'
          · rw [hB_ut (hf_ge x₂) (hf_ge x₁), hfo, zero_add]; linear_combination hab0
          · obtain ⟨x, -, rfl⟩ := mem_nonzeroImage_iff.mp hw'
            rw [map_add, hfo, hlow_tail _ (hf_ge x), add_zero]
      · rw [Finset.card_union_of_disjoint, card_nonzeroImage hf_inj,
          Finset.card_pair (hr_ne hne _ _ (hf_ge x₁) (hf_ge x₂)),
          Fintype.card_fun, Fintype.card_fin]; · omega
        rw [Finset.disjoint_right]; intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hnot_im hf_ge _ (hf_ge x₁) _ _ ha₁
        · rw [Finset.mem_singleton.mp hw']; exact hnot_im hf_ge _ (hf_ge x₂) _ _ ha₂
  let S₁ := evenBlockS1 hn2 hm1 s₁ t₁ s₂ t₂
  let S₂ := evenBlockS2 hn2 hm1 c₂₁ c₂₂ d s₁ t₁ s₂ t₂
  let S₃ := evenBlockS3 hn2 s₁ t₁ s₂ t₂
  have hS₁_def : S₁ = nonzeroImage (pairPos m n : (Fin m → F) → Fin n → F) ∪
      {v₁ + r₁, v₁ + r₂} := rfl
  have hS₂_def : S₂ = nonzeroImage (pairAlt m n : (Fin m → F) → Fin n → F) ∪ {q₁, q₂} := rfl
  have hS₃_def : S₃ = {r₁, r₂} := rfl
  have hdt12 : (d * s₁, d * t₁) ≠ (d * s₂, d * t₂) := fun h ↦
    ht12 (Prod.ext (mul_left_cancel₀ hd0 (Prod.mk.inj h).1)
      (mul_left_cancel₀ hd0 (Prod.mk.inj h).2))
  obtain ⟨hS₁, hcS₁⟩ := hcomp (pairPos m n) (pairPos_injective h2m) (pairPos_zero m n) hpos_orth
    (fun x _ hi ↦ pairPos_ge x hi) a₀ a₀ s₁ t₁ s₂ t₂ ht10 ht20 ht12 hB12
  obtain ⟨hS₂, hcS₂⟩ := hcomp (pairAlt m n) (pairAlt_injective h2m) (pairAlt_zero m n) halt_orth
    (fun y _ hi ↦ pairAlt_ge y hi) (c₂₁ • a₀) (c₂₂ • a₀) (d * s₁) (d * t₁) (d * s₂) (d * t₂)
    hdst₁ hdst₂ hdt12 (by linear_combination d ^ 2 * hB12)
  have hr₁0 : r₁ ≠ 0 := by simpa [r₁] using hne0_ut 0 (fun _ _ ↦ rfl) s₁ t₁ ht10
  have hr₂0 : r₂ ≠ 0 := by simpa [r₂] using hne0_ut 0 (fun _ _ ↦ rfl) s₂ t₂ ht20
  have hS₃ : IsOrthogonalSet (evenNormalForm n e) (S₃ : Set (Fin n → F)) := by
    have hcoe : (S₃ : Set (Fin n → F)) = insert r₁ ({r₂} : Set _) := by simp [hS₃_def]
    rw [hcoe]
    exact isOrthogonalSet_insert_of_orth hSymm (isOrthogonalSet_singleton _ hr₂0) hr₁0 fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx, hSymm.eq, evenNormalForm_tail2 hn hn2, hB12]
  have hKL : IsKLOrthogonal (evenNormalForm n e) 3 2 ((S₁ ∪ S₂ ∪ S₃ : Finset _) : Set _) := by
    simp only [Finset.coe_union]
    refine isKLOrthogonal_three_two_union3_of_isOrthogonalSet hSymm hS₁ hS₂ hS₃
      fun a ha b hb c hc ↦ ?_
    have hc' : c = r₁ ∨ c = r₂ := by simpa [hS₃_def] using hc
    simp only [Finset.mem_coe, hS₁_def, hS₂_def, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at ha hb
    rcases ha with ha_im | (rfl | rfl)
    · obtain ⟨x, -, rfl⟩ := mem_nonzeroImage_iff.mp ha_im
      rcases hc' with rfl | rfl <;>
        exact Or.inr (Or.inl (hlow_tail _ (fun _ hi ↦ pairPos_ge x hi) _ _))
    · rcases hb with hb_im | (rfl | rfl)
      · obtain ⟨y, -, rfl⟩ := mem_nonzeroImage_iff.mp hb_im
        rcases hc' with rfl | rfl <;>
          exact Or.inr (Or.inr (hlow_tail _ (fun _ hi ↦ pairAlt_ge y hi) _ _))
      · left; dsimp only [q₁, r₁, r₁']
        rw [hB_ut (fun _ hi ↦ pairPos_ge a₀ hi) (fun _ hi ↦ pairAlt_ge _ hi), hpa_a₀]
        linear_combination hB11
      · rcases hc' with rfl | rfl
        · right; right; simp only [q₂, map_add, LinearMap.add_apply]
          rw [hlow_tail _ (fun _ hi ↦ pairAlt_ge _ hi), evenNormalForm_tail2 hn hn2]
          linear_combination d * hB12
        · right; left; simp only [map_add, LinearMap.add_apply]
          rw [hlow_tail _ (fun _ hi ↦ pairPos_ge a₀ hi), evenNormalForm_tail2 hn hn2,
            hB12, add_zero]
    · rcases hb with hb_im | (rfl | rfl)
      · obtain ⟨y, -, rfl⟩ := mem_nonzeroImage_iff.mp hb_im
        rcases hc' with rfl | rfl <;>
          exact Or.inr (Or.inr (hlow_tail _ (fun _ hi ↦ pairAlt_ge y hi) _ _))
      · rcases hc' with rfl | rfl
        · right; left; simp only [map_add, LinearMap.add_apply]
          rw [hlow_tail _ (fun _ hi ↦ pairPos_ge a₀ hi), hSymm.eq r₂ r₁,
            evenNormalForm_tail2 hn hn2, hB12, add_zero]
        · right; right; simp only [q₁, map_add, LinearMap.add_apply]
          rw [hlow_tail _ (fun _ hi ↦ pairAlt_ge _ hi), evenNormalForm_tail2 hn hn2]
          linear_combination d * hB12
      · left; dsimp only [q₂, r₂, r₂']
        rw [hB_ut (fun _ hi ↦ pairPos_ge a₀ hi) (fun _ hi ↦ pairAlt_ge _ hi), hpa_a₀]
        linear_combination hB22
  let idx_e : Fin n := ⟨2 * j₀, by omega⟩; let idx_o : Fin n := ⟨2 * j₀ + 1, by omega⟩
  have hv₁_eo : v₁ idx_e = 1 ∧ v₁ idx_o = 1 :=
    ⟨by simpa [v₁, idx_e, a₀] using pairPos_even h2m a₀ j₀,
      by simpa [v₁, idx_o, a₀] using pairPos_odd h2m a₀ j₀⟩
  have hq_eo : ∀ c : F, pairAlt m n (c • a₀) idx_e = c ∧ pairAlt m n (c • a₀) idx_o = -c :=
    fun c ↦ ⟨by simpa [idx_e, a₀] using pairAlt_even h2m (c • a₀) j₀,
      by simpa [idx_o, a₀] using pairAlt_odd h2m (c • a₀) j₀⟩
  have hr_eo : ∀ s t : F, tail2 hn2 s t idx_e = 0 ∧ tail2 hn2 s t idx_o = 0 := fun s t ↦
    ⟨tail2_low hn2 s t (by dsimp [idx_e, j₀]; omega),
      tail2_low hn2 s t (by dsimp [idx_o, j₀]; omega)⟩
  have hpq_ne : ∀ s t s' t' c : F, v₁ + tail2 hn2 s t ≠ pairAlt m n (c • a₀) + tail2 hn2 s' t' :=
    fun s t s' t' c h ↦ by
      have he' := congr_fun h idx_e; have ho' := congr_fun h idx_o
      simp only [Pi.add_apply, hv₁_eo.1, hv₁_eo.2, (hq_eo c).1, (hq_eo c).2,
        (hr_eo s t).1, (hr_eo s t).2, (hr_eo s' t').1, (hr_eo s' t').2, add_zero] at he' ho'
      exact h2 (by linear_combination he' + ho')
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    simp only [hS₁_def, hS₂_def, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with hw₁ | (rfl | rfl) <;> rcases hw₂ with hw₂ | (h | h)
    · exact Finset.disjoint_left.mp (disjoint_pairPos_pairAlt hchar h2m) hw₁ hw₂
    · subst h; exact hnot_im (fun x _ hi ↦ pairPos_ge x hi) _
        (fun _ hi ↦ pairAlt_ge _ hi) _ _ hdst₁ hw₁
    · subst h; exact hnot_im (fun x _ hi ↦ pairPos_ge x hi) _
        (fun _ hi ↦ pairAlt_ge _ hi) _ _ hdst₂ hw₁
    · exact hnot_im (fun y _ hi ↦ pairAlt_ge y hi) v₁
        (fun _ hi ↦ pairPos_ge a₀ hi) s₁ t₁ ht10 hw₂
    · exact hpq_ne s₁ t₁ (d * s₁) (d * t₁) c₂₁ h
    · exact hpq_ne s₁ t₁ (d * s₂) (d * t₂) c₂₂ h
    · exact hnot_im (fun y _ hi ↦ pairAlt_ge y hi) v₁
        (fun _ hi ↦ pairPos_ge a₀ hi) s₂ t₂ ht20 hw₂
    · exact hpq_ne s₂ t₂ (d * s₁) (d * t₁) c₂₁ h
    · exact hpq_ne s₂ t₂ (d * s₂) (d * t₂) c₂₂ h
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
    have hnot_tail : ∀ s t : F, (s ≠ 0 ∨ t ≠ 0) → tail2 hn2 s t ∉ S₁ ∪ S₂ := fun s t hst hmem ↦ by
      simp only [Finset.mem_union, hS₁_def, hS₂_def, Finset.mem_insert,
        Finset.mem_singleton] at hmem
      rcases hmem with (hm' | h | h) | (hm' | h | h)
      · exact hnot_im (fun x _ hi ↦ pairPos_ge x hi) 0 (fun _ _ ↦ rfl) s t hst (by simpa using hm')
      · have h0 := congr_fun h idx_e; dsimp only [r₁] at h0
        rw [Pi.add_apply, hv₁_eo.1, (hr_eo s t).1, (hr_eo s₁ t₁).1, add_zero] at h0
        exact one_ne_zero h0.symm
      · have h0 := congr_fun h idx_e; dsimp only [r₂] at h0
        rw [Pi.add_apply, hv₁_eo.1, (hr_eo s t).1, (hr_eo s₂ t₂).1, add_zero] at h0
        exact one_ne_zero h0.symm
      · exact hnot_im (fun y _ hi ↦ pairAlt_ge y hi) 0 (fun _ _ ↦ rfl) s t hst (by simpa using hm')
      · have h0 := congr_fun h idx_e; dsimp only [q₁, r₁'] at h0
        rw [Pi.add_apply, (hq_eo c₂₁).1, (hr_eo s t).1, (hr_eo _ _).1, add_zero] at h0
        exact hc₂₁ h0.symm
      · have h0 := congr_fun h idx_e; dsimp only [q₂, r₂'] at h0
        rw [Pi.add_apply, (hq_eo c₂₂).1, (hr_eo s t).1, (hr_eo _ _).1, add_zero] at h0
        exact hc₂₂ h0.symm
    rw [Finset.disjoint_right]; intro r hr; rw [hS₃_def] at hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hnot_tail s₁ t₁ ht10
    · rw [Finset.mem_singleton.mp hr']; exact hnot_tail s₂ t₂ ht20
  have hr12 : r₁ ≠ r₂ := by simpa [r₁, r₂] using hr_ne ht12 0 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact ⟨hS₁, hS₂, hS₃, hKL, by
    change (S₁ ∪ S₂ ∪ S₃).card = 2 * Fintype.card F ^ m + 4
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      hS₁_def, hS₂_def, hS₃_def, hcS₁, hcS₂, Finset.card_pair hr12]; ring⟩

/-- First orthogonal component $S_1$ of the $q \equiv 3 \pmod 4$ construction. -/
noncomputable def example3S1 (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset (Fin n → F) := by
  classical
  exact if hn : 4 ≤ n then
    let v₁ : Fin n → F := Pi.single ⟨n - 4, by omega⟩ 1 + Pi.single ⟨n - 3, by omega⟩ 1
    nonzeroImage (pairPos (n / 2 - 1) n) ∪
      {v₁ + (Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1),
        v₁ + (Pi.single ⟨n - 2, by omega⟩ 1 - Pi.single ⟨n - 1, by omega⟩ 1)}
  else ∅

/-- Second orthogonal component $S_2$ of the $q \equiv 3 \pmod 4$ construction. -/
noncomputable def example3S2 (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset (Fin n → F) := by
  classical
  exact if hn : 4 ≤ n then
    let v₂ : Fin n → F := Pi.single ⟨n - 4, by omega⟩ 1 - Pi.single ⟨n - 3, by omega⟩ 1
    nonzeroImage (pairAlt (n / 2 - 1) n) ∪
      {v₂ - (Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1),
        v₂ - (Pi.single ⟨n - 2, by omega⟩ 1 - Pi.single ⟨n - 1, by omega⟩ 1)}
  else ∅

/-- Third orthogonal component $S_3 = \{e_{n-1} + e_n, e_{n-1} - e_n\}$ of the $q \equiv 3 \pmod 4$
construction. -/
noncomputable def example3S3 (F : Type*) [Field F] (n : ℕ) : Finset (Fin n → F) := by
  classical
  exact if hn : 4 ≤ n then
    {Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1,
      Pi.single ⟨n - 2, by omega⟩ 1 - Pi.single ⟨n - 1, by omega⟩ 1}
  else ∅

/-- Explicit $(3, 2)$-orthogonal subset $S = S_1 \sqcup S_2 \sqcup S_3$ of size
$2q^{n/2 - 1} + 4$ for `evenNormalForm n (-1)` in even dimension $n \ge 4$. -/
noncomputable def example3Set (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Finset (Fin n → F) := by classical exact example3S1 F n ∪ example3S2 F n ∪ example3S3 F n

/-- `example3Set F n` has pairwise orthogonal components $S_1, S_2, S_3$, is $(3, 2)$-orthogonal
with respect to `evenNormalForm n (-1)`, and has cardinality $2q^{n/2 - 1} + 4$. -/
theorem isKLOrthogonal_and_card_example3Set {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) :
    IsOrthogonalSet (evenNormalForm n (-1)) (example3S1 F n : Set (Fin n → F)) ∧
      IsOrthogonalSet (evenNormalForm n (-1)) (example3S2 F n : Set (Fin n → F)) ∧
      IsOrthogonalSet (evenNormalForm n (-1)) (example3S3 F n : Set (Fin n → F)) ∧
      IsKLOrthogonal (evenNormalForm n (-1)) 3 2 (example3Set F n : Set (Fin n → F)) ∧
      (example3Set F n).card = 2 * Fintype.card F ^ (n / 2 - 1) + 4 := by
  classical
  let m := n / 2 - 1; have hm_eq : 2 * m = n - 2 := by obtain ⟨k, rfl⟩ := hn; omega
  have hm1 : 1 ≤ n / 2 - 1 := by omega
  have h2m : 2 * m ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hv₁ := pair_last_eq_pos (F := F) (m := m) (n := n) hm1 h2m
    (i₁ := ⟨n - 4, by omega⟩) (i₂ := ⟨n - 3, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have hv₂ := pair_last_eq_alt (F := F) (m := m) (n := n) hm1 h2m
    (i₁ := ⟨n - 4, by omega⟩) (i₂ := ⟨n - 3, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have hu₁ : (Pi.single ⟨n - 2, by omega⟩ (1 : F) + Pi.single ⟨n - 1, by omega⟩ 1 : Fin n → F) =
      tail2 hn2 (1 : F) 1 := rfl
  have hu₂ : (Pi.single ⟨n - 2, by omega⟩ (1 : F) - Pi.single ⟨n - 1, by omega⟩ 1 : Fin n → F) =
      tail2 hn2 (1 : F) (-1) := by
    ext i; simp only [Pi.sub_apply, tail2, Pi.add_apply, single_val]; split_ifs <;> ring
  have heq₁ : example3S1 F n = evenBlockS1 hn2 hm1 (1 : F) 1 1 (-1) := by
    simp only [example3S1, hn4, ↓reduceDIte, evenBlockS1, hv₁, hu₁, hu₂, m]
  have heq₂ : example3S2 F n = evenBlockS2 hn2 hm1 (1 : F) 1 (-1) 1 1 1 (-1) := by
    simp only [example3S2, hn4, ↓reduceDIte, evenBlockS2, one_smul]
    congr 1; congr 1
    · rw [hv₂]; ext i; simp only [Pi.sub_apply, Pi.add_apply, tail2, single_val]; split_ifs <;> ring
    · congr 1; rw [hv₂]; ext i
      simp only [Pi.sub_apply, Pi.add_apply, tail2, single_val]; split_ifs <;> ring
  have heq₃ : example3S3 F n = evenBlockS3 hn2 (1 : F) 1 1 (-1) := by
    simp only [example3S3, hn4, ↓reduceDIte, evenBlockS3, hu₁, hu₂]
  have heq : example3Set F n = evenBlockS1 hn2 hm1 (1 : F) 1 1 (-1) ∪
      evenBlockS2 hn2 hm1 (1 : F) 1 (-1) 1 1 1 (-1) ∪ evenBlockS3 hn2 (1 : F) 1 1 (-1) := by
    simp only [example3Set, heq₁, heq₂, heq₃]
  rw [heq, heq₁, heq₂, heq₃]
  exact even_block_orth_and_card hchar hn hn2 hm1 (-1) 1 1 (-1) one_ne_zero one_ne_zero
    (neg_ne_zero.mpr one_ne_zero) 1 1 1 (-1) (Or.inl one_ne_zero) (Or.inl one_ne_zero)
    (fun h ↦ Ring.two_ne_zero hchar (by linear_combination (Prod.mk.inj h).2))
    (by ring) (by ring) (by ring)

/-- For $q \equiv 3 \pmod 4$, even $n \ge 4$, and any non-degenerate symmetric bilinear form $B$
with $\varepsilon(-1, B) = -1$, we have $\mathcal{S}_{3,2} \ge 2q^{n/2 - 1} + 4$. -/
theorem le_maxKLOrthogonalCard_three_two_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (heps : epsilon (-1 : F) B = -1) :
    2 * Fintype.card F ^ (n / 2 - 1) + 4 ≤ maxKLOrthogonalCard B 3 2 := by
  have hnsq : ¬ IsSquare (-1 : F) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  have hchar : ringChar F ≠ 2 := fun hc ↦ hnsq (FiniteField.isSquare_of_char_two hc (-1))
  obtain ⟨iso⟩ := heps ▸ equivalent_evenNormalForm hnsq hn hBsymm hBnd
  obtain ⟨-, -, -, hkl, hcard⟩ := isKLOrthogonal_and_card_example3Set hchar hn hn4
  rw [maxKLOrthogonalCard_eq_of_isometryEquiv iso 3 2, ← hcard]
  exact card_le_maxKLOrthogonalCard hkl

/-- First orthogonal component $S_1$ of the general odd-$q$ $\varepsilon(\mathcal{B}) = \gamma$
construction in even dimension $n \ge 4$. -/
noncomputable def evenGammaS1 (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset (Fin n → F) := by
  classical
  exact if hn : 4 ≤ n then
    let v₁ : Fin n → F := Pi.single ⟨n - 4, by omega⟩ 1 + Pi.single ⟨n - 3, by omega⟩ 1
    nonzeroImage (pairPos (n / 2 - 1) n) ∪
      {v₁ + Pi.single ⟨n - 2, by omega⟩ 1, v₁ + Pi.single ⟨n - 1, by omega⟩ 1}
  else ∅

/-- Second orthogonal component $S_2$ of the general odd-$q$ $\varepsilon(\mathcal{B}) = \gamma$
construction in even dimension $n \ge 4$. -/
noncomputable def evenGammaS2 (F : Type*) [Field F] [Fintype F] (n : ℕ) (γ : F) :
    Finset (Fin n → F) := by
  classical
  exact if hn : 4 ≤ n then
    let v₂ : Fin n → F :=
      (2⁻¹ : F) • (Pi.single ⟨n - 4, by omega⟩ 1 - Pi.single ⟨n - 3, by omega⟩ 1)
    nonzeroImage (pairAlt (n / 2 - 1) n) ∪
      {-v₂ + Pi.single ⟨n - 2, by omega⟩ 1, γ • v₂ + Pi.single ⟨n - 1, by omega⟩ 1}
  else ∅

/-- Third orthogonal component $S_3 = \{e_{n-1}, e_n\}$ of the general odd-$q$
$\varepsilon(\mathcal{B}) = \gamma$ construction. -/
noncomputable def evenGammaS3 (F : Type*) [Field F] (n : ℕ) : Finset (Fin n → F) := by
  classical
  exact if hn : 4 ≤ n then
    {Pi.single ⟨n - 2, by omega⟩ 1, Pi.single ⟨n - 1, by omega⟩ 1}
  else ∅

/-- General odd-$q$ $(3, 2)$-orthogonal subset $S = S_1 \sqcup S_2 \sqcup S_3$ of size
$2q^{n/2 - 1} + 4$ for `evenNormalForm n γ` in even dimension $n \ge 4$. -/
noncomputable def evenGammaSet (F : Type*) [Field F] [Fintype F] (n : ℕ) (γ : F) :
    Finset (Fin n → F) := by classical exact evenGammaS1 F n ∪ evenGammaS2 F n γ ∪ evenGammaS3 F n

/-- `evenGammaSet F n γ` has pairwise orthogonal components $S_1, S_2, S_3$, is $(3, 2)$-orthogonal
with respect to `evenNormalForm n γ`, and has cardinality $2q^{n/2 - 1} + 4$. -/
theorem isKLOrthogonal_and_card_evenGammaSet {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) {γ : F} (hγ0 : γ ≠ 0) :
    IsOrthogonalSet (evenNormalForm n γ) (evenGammaS1 F n : Set (Fin n → F)) ∧
      IsOrthogonalSet (evenNormalForm n γ) (evenGammaS2 F n γ : Set (Fin n → F)) ∧
      IsOrthogonalSet (evenNormalForm n γ) (evenGammaS3 F n : Set (Fin n → F)) ∧
      IsKLOrthogonal (evenNormalForm n γ) 3 2 (evenGammaSet F n γ : Set (Fin n → F)) ∧
      (evenGammaSet F n γ).card = 2 * Fintype.card F ^ (n / 2 - 1) + 4 := by
  classical
  let m := n / 2 - 1; have hm_eq : 2 * m = n - 2 := by obtain ⟨k, rfl⟩ := hn; omega
  have hm1 : 1 ≤ n / 2 - 1 := by omega
  have h2m : 2 * m ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hv₁ := pair_last_eq_pos (F := F) (m := m) (n := n) hm1 h2m
    (i₁ := ⟨n - 4, by omega⟩) (i₂ := ⟨n - 3, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have hv₂ := pair_last_eq_alt (F := F) (m := m) (n := n) hm1 h2m
    (i₁ := ⟨n - 4, by omega⟩) (i₂ := ⟨n - 3, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have hw₁ : (Pi.single ⟨n - 2, by omega⟩ (1 : F) : Fin n → F) = tail2 hn2 1 0 := by simp [tail2]
  have hw₂ : (Pi.single ⟨n - 1, by omega⟩ (1 : F) : Fin n → F) = tail2 hn2 0 1 := by simp [tail2]
  have heq₁ : evenGammaS1 F n = evenBlockS1 hn2 hm1 (1 : F) 0 0 1 := by
    simp only [evenGammaS1, hn4, ↓reduceDIte, evenBlockS1, hv₁, hw₁, hw₂, m]
  have heq₂ : evenGammaS2 F n γ = evenBlockS2 hn2 hm1 (-2⁻¹) (γ * 2⁻¹) 1 1 0 0 1 := by
    simp only [evenGammaS2, hn4, ↓reduceDIte, evenBlockS2, mul_one, mul_zero]
    congr 1; congr 1
    · rw [hv₂, ← hw₁]; ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, pairAlt]
      split_ifs <;> ring
    · congr 1; rw [hv₂, ← hw₂]; ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairAlt]; split_ifs <;> ring
  have heq₃ : evenGammaS3 F n = evenBlockS3 hn2 (1 : F) 0 0 1 := by
    simp only [evenGammaS3, hn4, ↓reduceDIte, evenBlockS3, hw₁, hw₂]
  have heq : evenGammaSet F n γ = evenBlockS1 hn2 hm1 (1 : F) 0 0 1 ∪
      evenBlockS2 hn2 hm1 (-2⁻¹) (γ * 2⁻¹) 1 1 0 0 1 ∪ evenBlockS3 hn2 (1 : F) 0 0 1 := by
    simp only [evenGammaSet, heq₁, heq₂, heq₃]
  rw [heq, heq₁, heq₂, heq₃]
  exact even_block_orth_and_card hchar hn hn2 hm1 γ (-2⁻¹) (γ * 2⁻¹) 1
    (neg_ne_zero.mpr (inv_ne_zero h2)) (mul_ne_zero hγ0 (inv_ne_zero h2)) one_ne_zero 1 0 0 1
    (Or.inl one_ne_zero) (Or.inr one_ne_zero) (fun h ↦ one_ne_zero (Prod.mk.inj h).1)
    (by ring) (by field_simp [h2]; ring) (by field_simp [h2]; ring)

/-- Lower bound $\mathcal{S}_{3,2} \ge 2q^{n/2 - 1} + 4$ for any non-degenerate symmetric bilinear
form with $\varepsilon(\mathcal{B}) = \gamma$ in even dimension $n \ge 4$ over any
odd-characteristic finite field. -/
theorem le_maxKLOrthogonalCard_three_two_of_even_epsilon_eq_gamma {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (heps : epsilon γ B = γ) :
    2 * Fintype.card F ^ (n / 2 - 1) + 4 ≤ maxKLOrthogonalCard B 3 2 := by
  have hchar : ringChar F ≠ 2 := fun hc ↦ hγ (FiniteField.isSquare_of_char_two hc γ)
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ (h0 ▸ IsSquare.zero)
  obtain ⟨iso⟩ := heps ▸ equivalent_evenNormalForm hγ hn hBsymm hBnd
  obtain ⟨-, -, -, hkl, hcard⟩ := isKLOrthogonal_and_card_evenGammaSet hchar hn hn4 hγ0
  rw [maxKLOrthogonalCard_eq_of_isometryEquiv iso 3 2, ← hcard]
  exact card_le_maxKLOrthogonalCard hkl

/-! ### Prior Ahmadi–Mohammadian lower bounds -/

/-- Prior Ahmadi–Mohammadian lower bounds on $\mathcal{S}_{3,2}(q, n, \mathcal{B})$ in odd
characteristic, deduced as corollaries of the improved lower bounds. -/
theorem ahmadi_mohammadian_odd_lower_bound {F : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) {n : ℕ} {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) :
    (Odd n → 3 ≤ n → epsilon γ B = 1 →
        2 * Fintype.card F ^ ((n - 1) / 2) ≤ maxKLOrthogonalCard B 3 2) ∧
      (Odd n → 3 ≤ n → epsilon γ B = γ →
        2 * Fintype.card F ^ ((n - 1) / 2) - Fintype.card F + 1 ≤ maxKLOrthogonalCard B 3 2) ∧
      (Even n → 2 ≤ n → epsilon γ B = 1 →
        2 * Fintype.card F ^ (n / 2) - Fintype.card F - 1 ≤ maxKLOrthogonalCard B 3 2) ∧
      (Even n → 2 ≤ n → epsilon γ B = γ →
        2 * Fintype.card F ^ (n / 2 - 1) + 2 ≤ maxKLOrthogonalCard B 3 2) := by
  have hchar : ringChar F ≠ 2 := fun hc ↦ hγ (FiniteField.isSquare_of_char_two hc γ)
  have hq3 : 3 ≤ Fintype.card F := by
    have := FiniteField.odd_card_of_char_ne_two hchar
    have : 1 < Fintype.card F := Fintype.one_lt_card; omega
  refine ⟨fun hn hn3 _ ↦ ?_, fun hn hn3 _ ↦ ?_, fun hn hn2 heps ↦ ?_, fun hn hn2 heps ↦ ?_⟩
  · have := le_maxKLOrthogonalCard_three_two_of_odd hchar hn hn3 hBsymm hBnd; omega
  · have := le_maxKLOrthogonalCard_three_two_of_odd hchar hn hn3 hBsymm hBnd
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) (by omega : 1 ≤ (n - 1) / 2)
    simp only [pow_one] at hpow; omega
  · have := le_maxKLOrthogonalCard_three_two_of_even_epsilon_eq_one hγ hn hBsymm hBnd heps
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) (by omega : 1 ≤ n / 2)
    simp only [pow_one] at hpow; omega
  · by_cases hn4 : 4 ≤ n
    · have := le_maxKLOrthogonalCard_three_two_of_even_epsilon_eq_gamma hγ hn hn4 hBsymm hBnd heps
      omega
    · obtain ⟨k, hk⟩ := hn; obtain rfl : n = 2 := by omega
      simpa using le_maxKLOrthogonalCard_three_two_dim_two hchar hBsymm hBnd

/-! ### Dimension-$4$ $(4, 2)$-orthogonal example -/

private def fourTwoEmbed3 {F : Type*} [Neg F] (x : Fin 2 → F) : Fin 4 → F :=
  ![x 0, x 1, x 1, -x 0]

/-- Third orthogonal component $S_3 = \{(x_1, x_2, x_2, -x_1)\} \setminus \{0\}$ of the
$(4, 2)$-orthogonal example in $F^4$. -/
noncomputable def fourTwoS3 (F : Type*) [Field F] [Fintype F] : Finset (Fin 4 → F) :=
  nonzeroImage (fourTwoEmbed3 : (Fin 2 → F) → Fin 4 → F)

/-- Explicit $(4, 2)$-orthogonal subset $S = S_1 \sqcup S_2 \sqcup S_3 \subseteq F^4$ of size
$3(q^2 - 1)$ for `evenNormalForm 4 1`. -/
noncomputable def fourTwoSet (F : Type*) [Field F] [Fintype F] : Finset (Fin 4 → F) := by
  classical exact example2S1 F 4 ∪ example2S2 F 4 ∪ fourTwoS3 F

/-- `fourTwoSet F` is $(4, 2)$-orthogonal of size $3(q^2 - 1)$ with respect to
`evenNormalForm 4 1` whenever $\mathrm{char}(F) \neq 2$. -/
theorem isKLOrthogonal_and_card_fourTwoSet {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    IsOrthogonalSet (evenNormalForm 4 1) (fourTwoS3 F : Set (Fin 4 → F)) ∧
      IsKLOrthogonal (evenNormalForm 4 1) 4 2 (fourTwoSet F : Set (Fin 4 → F)) ∧
      (fourTwoSet F).card = 3 * (Fintype.card F ^ 2 - 1) := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar; have h24 : 2 * 2 ≤ 4 := by omega
  have hf3_inj : Function.Injective (fourTwoEmbed3 : (Fin 2 → F) → Fin 4 → F) := fun x y h ↦ by
    ext j; fin_cases j <;> [simpa [fourTwoEmbed3] using congr_fun h 0;
      simpa [fourTwoEmbed3] using congr_fun h 1]
  have hS₃ : IsOrthogonalSet (evenNormalForm 4 1) (fourTwoS3 F : Set (Fin 4 → F)) :=
    isOrthogonalSet_nonzeroImage hf3_inj (by ext i; fin_cases i <;> simp [fourTwoEmbed3])
      fun x y ↦ by rw [evenNormalForm_apply, Fin.sum_univ_four]; simp [fourTwoEmbed3]
  have hKL : IsKLOrthogonal (evenNormalForm 4 1) 4 2 (fourTwoSet F : Set (Fin 4 → F)) := by
    have hcoe : (fourTwoSet F : Set (Fin 4 → F)) =
        (example2S1 F 4 : Set _) ∪ (example2S2 F 4 : Set _) ∪ (fourTwoS3 F : Set _) := by
      ext v; simp [fourTwoSet, or_assoc]
    exact hcoe ▸ isKLOrthogonal_four_two_union3_of_isOrthogonalSet
      (isOrthogonalSet_example2S1 ⟨2, rfl⟩) (isOrthogonalSet_example2S2 ⟨2, rfl⟩) hS₃
  have hd12 : Disjoint (example2S1 F 4) (example2S2 F 4) := disjoint_pairPos_pairAlt hchar h24
  have hd123 : Disjoint (example2S1 F 4 ∪ example2S2 F 4) (fourTwoS3 F) := by
    rw [Finset.disjoint_right]; intro v hv₃
    obtain ⟨z, hz0, rfl⟩ := mem_nonzeroImage_iff.mp hv₃
    simp only [Finset.mem_union, example2S1, example2S2, not_or]
    refine ⟨fun hv₁ ↦ ?_, fun hv₂ ↦ ?_⟩
    · obtain ⟨x, -, hx⟩ := mem_nonzeroImage_iff.mp hv₁
      have h0 : x 0 = z 0 := (pairPos_even h24 x 0).symm.trans (congr_fun hx 0)
      have h1 : x 0 = z 1 := (pairPos_odd h24 x 0).symm.trans (congr_fun hx 1)
      have h2' : x 1 = z 1 := (pairPos_even h24 x 1).symm.trans (congr_fun hx 2)
      have h3 : x 1 = -z 0 := (pairPos_odd h24 x 1).symm.trans (congr_fun hx 3)
      have hz0' : z 0 = 0 := (mul_eq_zero.mp
        (by linear_combination -h0 + h1 - h2' + h3 : (2 : F) * z 0 = 0)).resolve_left h2
      have hz1' : z 1 = 0 := h1.symm.trans (h0.trans hz0')
      exact hz0 (funext fun j ↦ by fin_cases j <;> assumption)
    · obtain ⟨y, -, hy⟩ := mem_nonzeroImage_iff.mp hv₂
      have h0 : y 0 = z 0 := (pairAlt_even h24 y 0).symm.trans (congr_fun hy 0)
      have h1 : -y 0 = z 1 := (pairAlt_odd h24 y 0).symm.trans (congr_fun hy 1)
      have h2' : y 1 = z 1 := (pairAlt_even h24 y 1).symm.trans (congr_fun hy 2)
      have h3 : -y 1 = -z 0 := (pairAlt_odd h24 y 1).symm.trans (congr_fun hy 3)
      have hz0' : z 0 = 0 := (mul_eq_zero.mp
        (by linear_combination -h0 - h1 + h2' + h3 : (2 : F) * z 0 = 0)).resolve_left h2
      have hz1' : z 1 = 0 := by rw [← h1, h0, hz0', neg_zero]
      exact hz0 (funext fun j ↦ by fin_cases j <;> assumption)
  refine ⟨hS₃, hKL, ?_⟩
  simp only [fourTwoSet]
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    example2S1, example2S2, fourTwoS3, card_nonzeroImage (pairPos_injective h24),
    card_nonzeroImage (pairAlt_injective h24), card_nonzeroImage hf3_inj,
    Fintype.card_fun, Fintype.card_fin]; ring

/-- Lower bound $\mathcal{S}_{4,2} \ge 3(q^2 - 1)$ for any non-degenerate symmetric bilinear form
on $F^4$ with $\varepsilon(\mathcal{B}) = 1$. -/
theorem le_maxKLOrthogonalCard_four_two_of_epsilon_eq_one {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) {B : BilinForm F (Fin 4 → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) (heps : epsilon γ B = 1) :
    3 * (Fintype.card F ^ 2 - 1) ≤ maxKLOrthogonalCard B 4 2 := by
  have hchar : ringChar F ≠ 2 := fun hc ↦ hγ (FiniteField.isSquare_of_char_two hc γ)
  obtain ⟨iso⟩ := heps ▸ equivalent_evenNormalForm hγ ⟨2, rfl⟩ hBsymm hBnd
  obtain ⟨-, hkl, hcard⟩ := isKLOrthogonal_and_card_fourTwoSet hchar
  rw [maxKLOrthogonalCard_eq_of_isometryEquiv iso 4 2, ← hcard]
  exact card_le_maxKLOrthogonalCard hkl

end Papers.arxiv_2101_09597
