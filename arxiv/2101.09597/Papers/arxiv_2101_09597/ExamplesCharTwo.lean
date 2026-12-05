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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Characteristic-Two Almost Orthogonal Constructions and Small-Dimension Examples

This module formalizes the characteristic-$2$ $(3, 2)$-orthogonal constructions (`ex:4`–`ex:6`),
prior Ahmadi–Mohammadian lower bounds over $\mathbb{F}_2$, and the small-dimension counterexamples
(`rem:2`) from `arXiv:2101.09597` (Ali Mohammadi and Giorgis Petridis, *Almost orthogonal subsets
of vector spaces over finite fields*), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_09597.example4Set`, `Papers.arxiv_2101_09597.example5Set`, and
  `Papers.arxiv_2101_09597.example6Set`: characteristic-$2$ constructions for `dotProductForm`
  and `Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)`.
* `Papers.arxiv_2101_09597.ahmadi_mohammadian_char_two_lower_bound`: prior lower bounds over
  $\mathbb{F}_2$.
* `Papers.arxiv_2101_09597.maxKLOrthogonalCard_dotProductForm_zmod_two_two` and
  `Papers.arxiv_2101_09597.seven_le_maxKLOrthogonalCard_dotProductForm_zmod_two_four`:
  small-$n$ values showing that the large-$n$ bound in Theorem 2.2 fails for $n = 2$ and $n = 4$.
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
private lemma pairPos_zero {F : Type*} [Zero F] (m n : ℕ) : pairPos m n (0 : Fin m → F) = 0 := by
  ext i; simp [pairPos]
private lemma pairPos_even {F : Type*} [Zero F] {m n : ℕ} (hm : 2 * m ≤ n)
    (x : Fin m → F) (j : Fin m) : pairPos m n x ⟨2 * j, by omega⟩ = x j := by
  simp [pairPos, show (2 * (j : ℕ)) / 2 = j by omega, j.isLt]
private lemma pairPos_odd {F : Type*} [Zero F] {m n : ℕ} (hm : 2 * m ≤ n)
    (x : Fin m → F) (j : Fin m) : pairPos m n x ⟨2 * j + 1, by omega⟩ = x j := by
  simp [pairPos, show (2 * (j : ℕ) + 1) / 2 = j by omega, j.isLt]
private lemma pairPos_ge {F : Type*} [Zero F] {m n : ℕ} (x : Fin m → F) {i : Fin n}
    (hi : 2 * m ≤ (i : ℕ)) : pairPos m n x i = 0 := by
  simp [pairPos, show ¬ (i : ℕ) / 2 < m by omega]
private lemma pairPos_injective {F : Type*} [Zero F] {m n : ℕ} (hm : 2 * m ≤ n) :
    Function.Injective (pairPos m n : (Fin m → F) → Fin n → F) :=
  fun x y h ↦ funext fun j ↦ by simpa [pairPos_even hm] using congr_fun h ⟨2 * j, by omega⟩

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

/-! ### Characteristic $2$ constructions -/

private lemma dotProduct_pairPos_zmod_two {m n : ℕ} (hm : 2 * m ≤ n) (x y : Fin m → ZMod 2) :
    dotProductForm (ZMod 2) n (pairPos m n x) (pairPos m n y) = 0 := by
  rw [dotProductForm_apply]
  have hd : ∀ i : Fin n, (i : ℕ) < 2 * m → (1 : ZMod 2) = (-1 : ZMod 2) ^ (i : ℕ) :=
    fun _ _ ↦ by have : (-1 : ZMod 2) = 1 := rfl; simp [this]
  simpa using sum_pair_cancels hm (fun _ ↦ (1 : ZMod 2)) hd (pairPos m n x) (pairPos m n y)
    (fun j ↦ by simp [pairPos_even hm, pairPos_odd hm]) (fun i hi ↦ by simp [pairPos_ge x hi])

private def revVec {F : Type*} {n : ℕ} (v : Fin n → F) : Fin n → F := v ∘ Fin.revPerm
private lemma revVec_involutive {F : Type*} {n : ℕ} :
    Function.Involutive (revVec (F := F) (n := n)) := fun v ↦ by ext i; simp [revVec]
private lemma dotProduct_revVec {F : Type*} [CommRing F] {n : ℕ} (u v : Fin n → F) :
    dotProductForm F n (revVec u) (revVec v) = dotProductForm F n u v := by
  simp only [dotProductForm_apply, revVec, Function.comp_apply]
  exact Equiv.sum_comp Fin.revPerm fun i ↦ u i * v i

/-- First orthogonal component $S_1$ of the odd-dimension $\mathbb{F}_2$ dot-product example. -/
noncomputable def example4S1 (n : ℕ) : Finset (Fin n → ZMod 2) :=
  if _ : 3 ≤ n then
    insert (Pi.single ⟨0, by omega⟩ 1)
      (nonzeroImage (fun x : Fin ((n - 1) / 2) → ZMod 2 ↦ revVec (pairPos ((n - 1) / 2) n x)))
  else ∅

/-- Second orthogonal component $S_2$ of the odd-dimension $\mathbb{F}_2$ dot-product example. -/
noncomputable def example4S2 (n : ℕ) : Finset (Fin n → ZMod 2) :=
  if _ : 3 ≤ n then
    insert (Pi.single ⟨n - 1, by omega⟩ 1)
      (nonzeroImage (pairPos ((n - 1) / 2) n : (Fin ((n - 1) / 2) → ZMod 2) → Fin n → ZMod 2))
  else ∅

/-- Explicit $(3, 2)$-orthogonal subset $S = S_1 \sqcup S_2 \sqcup \{\sum_i e_i\}$ of
$\mathbb{F}_2^n$ of size $2^{(n+1)/2} + 1$ for odd $n \ge 3$. -/
noncomputable def example4Set (n : ℕ) : Finset (Fin n → ZMod 2) :=
  if _ : 3 ≤ n then example4S1 n ∪ example4S2 n ∪ {fun _ ↦ 1} else ∅

/-- `example4Set n` is $(3, 2)$-orthogonal of size $2^{(n+1)/2} + 1$ for odd $n \ge 3$. -/
theorem isKLOrthogonal_and_card_example4Set {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    IsOrthogonalSet (dotProductForm (ZMod 2) n) (example4S1 n : Set (Fin n → ZMod 2)) ∧
      IsOrthogonalSet (dotProductForm (ZMod 2) n) (example4S2 n : Set (Fin n → ZMod 2)) ∧
      Disjoint (example4S1 n) (example4S2 n) ∧
      IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2 (example4Set n : Set (Fin n → ZMod 2)) ∧
      (example4Set n).card = 2 ^ ((n + 1) / 2) + 1 := by
  let k := (n - 1) / 2; have hn_eq : 2 * k + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
  have h2k : 2 * k ≤ n := by omega
  let f₂ : (Fin k → ZMod 2) → Fin n → ZMod 2 := pairPos k n
  let f₁ : (Fin k → ZMod 2) → Fin n → ZMod 2 := fun x ↦ revVec (f₂ x)
  have hrev_inj : Function.Injective (revVec (F := ZMod 2) (n := n)) := revVec_involutive.injective
  have hf₂_inj : Function.Injective f₂ := pairPos_injective h2k
  have hf₁_inj : Function.Injective f₁ := hrev_inj.comp hf₂_inj
  have hf₁_0 : ∀ x : Fin k → ZMod 2, f₁ x ⟨0, by omega⟩ = 0 := fun x ↦
    pairPos_ge x (by simp [Fin.rev]; omega)
  have hf₂_last : ∀ x : Fin k → ZMod 2, f₂ x ⟨n - 1, by omega⟩ = 0 := fun x ↦
    pairPos_ge x (by change 2 * k ≤ n - 1; omega)
  have hS1_eq : example4S1 n = (example4S2 n).image revVec := by
    simp only [example4S1, example4S2, hn3, ↓reduceDIte, Finset.image_insert, nonzeroImage,
      Finset.image_image]
    congr 1
    · ext i; have hi := i.isLt
      simp only [revVec, Function.comp_apply, Fin.revPerm_apply, single_val, Fin.val_rev]
      by_cases hi0 : (i : ℕ) = 0
      · simp [hi0]
      · simp [hi0, show n - ((i : ℕ) + 1) ≠ n - 1 by omega]
    · ext v; simp
  have hS₂ : IsOrthogonalSet (dotProductForm (ZMod 2) n) (example4S2 n : Set _) := by
    simp only [example4S2, hn3, ↓reduceDIte, Finset.coe_insert]
    refine isOrthogonalSet_insert_of_orth (isSymm_dotProductForm n)
      (isOrthogonalSet_nonzeroImage hf₂_inj (pairPos_zero k n) (dotProduct_pairPos_zmod_two h2k))
      (single_one_ne_zero ⟨n - 1, by omega⟩) fun w hw ↦ ?_
    obtain ⟨x, -, rfl⟩ := mem_nonzeroImage_iff.mp hw
    rw [dotProductForm_apply, Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · exact mul_eq_zero_of_left (hf₂_last x) _
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS₁ : IsOrthogonalSet (dotProductForm (ZMod 2) n) (example4S1 n : Set _) := by
    obtain ⟨h20, h2p⟩ := isOrthogonalSet_iff.mp hS₂
    rw [hS1_eq, Finset.coe_image, isOrthogonalSet_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ h0
      exact h20 u hu (hrev_inj (h0.trans (by ext i; rfl)))
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ hne
      exact (dotProduct_revVec u w).trans (h2p hu hw fun h ↦ hne (congrArg revVec h))
  have hf₁_pair : ∀ (x : Fin k → ZMod 2) (j : Fin k),
      f₁ x ⟨2 * j + 1, by omega⟩ = f₁ x ⟨2 * j + 2, by omega⟩ := fun x j ↦ by
    let j' : Fin k := ⟨k - 1 - j, by omega⟩
    have hr1 : Fin.rev (⟨2 * j + 1, by omega⟩ : Fin n) = ⟨2 * j' + 1, by omega⟩ := by
      ext; simp [Fin.rev, j']; omega
    have hr2 : Fin.rev (⟨2 * j + 2, by omega⟩ : Fin n) = ⟨2 * j', by omega⟩ := by
      ext; simp [Fin.rev, j']; omega
    change pairPos k n x (Fin.rev ⟨2 * j + 1, by omega⟩) =
      pairPos k n x (Fin.rev ⟨2 * j + 2, by omega⟩)
    rw [hr1, hr2, pairPos_odd h2k, pairPos_even h2k]
  have he0_not_im : ∀ y : Fin k → ZMod 2, f₂ y ≠ Pi.single ⟨0, by omega⟩ 1 := fun y hy ↦ by
    have h0 : f₂ y ⟨0, by omega⟩ = 1 := by simpa [f₂] using congr_fun hy ⟨0, by omega⟩
    have h1 : f₂ y ⟨1, by omega⟩ = 0 := by simpa [f₂, single_val] using congr_fun hy ⟨1, by omega⟩
    exact one_ne_zero (h0.symm.trans (((pairPos_even h2k y ⟨0, by omega⟩).trans
      (pairPos_odd h2k y ⟨0, by omega⟩).symm).trans h1))
  have hd12 : Disjoint (example4S1 n) (example4S2 n) := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    simp only [example4S1, example4S2, hn3, ↓reduceDIte, Finset.mem_insert] at hv₁ hv₂
    rcases hv₁ with rfl | hv₁' <;> rcases hv₂ with h | hv₂'
    · have h0 := congr_fun h ⟨0, by omega⟩
      simp only [single_val, show 0 ≠ n - 1 by omega, ↓reduceIte] at h0; exact one_ne_zero h0
    · obtain ⟨y, -, hy⟩ := mem_nonzeroImage_iff.mp hv₂'; exact he0_not_im y hy
    · obtain ⟨x, -, hx⟩ := mem_nonzeroImage_iff.mp hv₁'
      refine he0_not_im x ?_
      have hrev := congrArg revVec (hx.trans h)
      rw [revVec_involutive (f₂ x)] at hrev; exact hrev.trans (by
        ext i; have hi := i.isLt
        simp only [revVec, Function.comp_apply, Fin.revPerm_apply, single_val, Fin.val_rev]
        by_cases hi0 : (i : ℕ) = 0
        · simp [hi0]
        · simp [hi0, show n - ((i : ℕ) + 1) ≠ n - 1 by omega])
    · obtain ⟨x, hx0, rfl⟩ := mem_nonzeroImage_iff.mp hv₁'
      obtain ⟨y, -, hy⟩ := mem_nonzeroImage_iff.mp hv₂'
      have hzero : ∀ r : ℕ, (hr : r < n) → f₁ x ⟨r, hr⟩ = 0 := by
        intro r; induction r with
        | zero => intro _; exact hf₁_0 x
        | succ r ih =>
          intro hr; rcases Nat.even_or_odd r with ⟨m, hm_r⟩ | ⟨m, hm_r⟩
          · have hm : m < k := by omega
            have hi0 : (⟨r, by omega⟩ : Fin n) = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi1 : (⟨r + 1, hr⟩ : Fin n) = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hy0 : f₂ y ⟨2 * m, by omega⟩ = f₁ x ⟨2 * m, by omega⟩ :=
              congr_fun hy ⟨2 * m, by omega⟩
            have hy1 : f₂ y ⟨2 * m + 1, by omega⟩ = f₁ x ⟨2 * m + 1, by omega⟩ :=
              congr_fun hy ⟨2 * m + 1, by omega⟩
            have hyp : f₂ y ⟨2 * m, by omega⟩ = f₂ y ⟨2 * m + 1, by omega⟩ :=
              (pairPos_even h2k y ⟨m, hm⟩).trans (pairPos_odd h2k y ⟨m, hm⟩).symm
            rw [hi1, ← hy1, ← hyp, hy0, ← hi0]; exact ih (by omega)
          · have hm : m < k := by omega
            have hi0 : (⟨r, by omega⟩ : Fin n) = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi1 : (⟨r + 1, hr⟩ : Fin n) = ⟨2 * m + 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi1, ← hf₁_pair x ⟨m, hm⟩, ← hi0]; exact ih (by omega)
      exact hx0 (hf₁_inj (funext fun i ↦ (hzero i i.isLt).trans
        (by simp [f₁, f₂, revVec, pairPos_zero])))
  let ones : Fin n → ZMod 2 := fun _ ↦ 1
  have hS₃ := isOrthogonalSet_singleton (dotProductForm (ZMod 2) n)
    (u := ones) fun h ↦ one_ne_zero (congr_fun h ⟨0, by omega⟩)
  have hsum_f₂ : ∀ y : Fin k → ZMod 2, dotProductForm (ZMod 2) n (f₂ y) ones = 0 := fun y ↦ by
    rw [dotProductForm_apply]
    have hd : ∀ i : Fin n, (i : ℕ) < 2 * k → (1 : ZMod 2) = (-1 : ZMod 2) ^ (i : ℕ) :=
      fun _ _ ↦ by have : (-1 : ZMod 2) = 1 := rfl; simp [this]
    simpa [ones] using sum_pair_cancels h2k (fun _ ↦ (1 : ZMod 2)) hd (f₂ y) ones
      (fun j ↦ by simp [f₂, ones, pairPos_even h2k, pairPos_odd h2k])
      (fun i hi ↦ by simp [f₂, pairPos_ge y hi])
  have hKL : IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2 (example4Set n : Set _) := by
    have hcoe : (example4Set n : Set (Fin n → ZMod 2)) =
        (example4S1 n : Set _) ∪ (example4S2 n : Set _) ∪ ({ones} : Set _) := by
      simp [example4Set, hn3, ones]
    rw [hcoe]
    refine isKLOrthogonal_three_two_union3_of_isOrthogonalSet (isSymm_dotProductForm n)
      hS₁ hS₂ hS₃ fun a ha b hb c hc ↦ ?_
    rw [Set.mem_singleton_iff] at hc; subst hc
    simp only [Finset.mem_coe, example4S1, example4S2, hn3, ↓reduceDIte, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · left; rw [dotProductForm_apply, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega) :
            (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩)]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · obtain ⟨y, -, rfl⟩ := mem_nonzeroImage_iff.mp hb'; exact Or.inr (Or.inr (hsum_f₂ y))
    · obtain ⟨x, -, rfl⟩ := mem_nonzeroImage_iff.mp ha'; right; left
      exact (dotProduct_revVec (f₂ x) ones).trans (hsum_f₂ x)
  have hcard : (example4Set n).card = 2 ^ ((n + 1) / 2) + 1 := by
    have hk_exp : (n + 1) / 2 = k + 1 := by omega
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hc₂ : (example4S2 n).card = 2 ^ k := by
      simp only [example4S2, hn3, ↓reduceDIte]
      rw [Finset.card_insert_of_notMem, card_nonzeroImage hf₂_inj, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]; · omega
      intro hm; obtain ⟨y, -, hy⟩ := mem_nonzeroImage_iff.mp hm
      have h0 := (congr_fun hy ⟨n - 1, by omega⟩).symm.trans (hf₂_last y)
      rw [Pi.single_eq_same] at h0; exact one_ne_zero h0
    have hc₁ : (example4S1 n).card = 2 ^ k := by
      rw [hS1_eq, Finset.card_image_of_injective _ hrev_inj, hc₂]
    have hnot2 : ones ∉ example4S2 n := by
      simp only [example4S2, hn3, ↓reduceDIte, Finset.mem_insert, not_or]
      refine ⟨fun h ↦ ?_, fun hm ↦ ?_⟩
      · have h0 := congr_fun h ⟨0, by omega⟩
        simp [ones, show (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ from
          Fin.ne_of_val_ne (by dsimp; omega)] at h0
      · obtain ⟨y, -, hy⟩ := mem_nonzeroImage_iff.mp hm
        exact one_ne_zero ((congr_fun hy ⟨n - 1, by omega⟩).symm.trans (hf₂_last y))
    have hd3 : Disjoint (example4S1 n ∪ example4S2 n) {ones} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, not_or]
      refine ⟨fun hm ↦ hnot2 ?_, hnot2⟩
      rw [hS1_eq] at hm; obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp hm
      have hrev_ones : revVec ones = ones := rfl
      exact hrev_inj (hu_eq.trans hrev_ones.symm) ▸ hu
    simp only [example4Set, hn3, ↓reduceDIte]
    change (example4S1 n ∪ example4S2 n ∪ {ones}).card = 2 ^ ((n + 1) / 2) + 1
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd12, hc₁, hc₂,
      Finset.card_singleton, hk_exp, pow_succ]; ring
  exact ⟨hS₁, hS₂, hd12, hKL, hcard⟩

/-- Lower bound $\mathcal{S}_{3,2}(2, n, \cdot) \ge 2^{(n+1)/2} + 1$ for odd $n \ge 3$. -/
theorem le_maxKLOrthogonalCard_dotProductForm_zmod_two_of_odd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    2 ^ ((n + 1) / 2) + 1 ≤ maxKLOrthogonalCard (dotProductForm (ZMod 2) n) 3 2 := by
  obtain ⟨-, -, -, hkl, hcard⟩ := isKLOrthogonal_and_card_example4Set hn hn3
  rw [← hcard]; exact card_le_maxKLOrthogonalCard hkl

private def rotEquiv {n : ℕ} (hn : 1 ≤ n) : Fin n ≃ Fin n where
  toFun i := if h : (i : ℕ) + 1 < n then ⟨(i : ℕ) + 1, h⟩ else ⟨0, by omega⟩
  invFun i := if (i : ℕ) = 0 then ⟨n - 1, by omega⟩ else ⟨(i : ℕ) - 1, by omega⟩
  left_inv i := by
    ext; have hi := i.isLt; dsimp only
    by_cases h1 : (i : ℕ) + 1 < n
    · simp [h1]
    · simp [h1]; omega
  right_inv i := by
    ext; have hi := i.isLt; dsimp only
    by_cases h1 : (i : ℕ) = 0
    · simp [h1, show ¬ (n - 1) + 1 < n by omega]
    · simp [h1, show (i : ℕ) - 1 + 1 < n by omega]; omega

private lemma rotEquiv_of_lt {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    rotEquiv hn i = ⟨(i : ℕ) + 1, hi⟩ := by simp [rotEquiv, hi]

private lemma eq_one_of_ne_zero_zmod_two {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z <;> [exact absurd rfl hz; rfl]

/-- First orthogonal component $S_1$ of the even-dimension $\mathbb{F}_2$ dot-product example. -/
noncomputable def example5S1 (n : ℕ) : Finset (Fin n → ZMod 2) :=
  nonzeroImage (pairPos (n / 2) n : (Fin (n / 2) → ZMod 2) → Fin n → ZMod 2)

/-- Second orthogonal component $S_2$ of the even-dimension $\mathbb{F}_2$ dot-product example. -/
noncomputable def example5S2 (n : ℕ) : Finset (Fin n → ZMod 2) :=
  if _ : 2 ≤ n then
    nonzeroImage (fun x : Fin (n / 2) → ZMod 2 ↦
      pairPos (n / 2) n x ∘ rotEquiv (by omega : 1 ≤ n))
  else ∅

/-- Explicit $(3, 2)$-orthogonal subset $S = S_1 \cup S_2$ of $\mathbb{F}_2^n$ of size
$2^{n/2 + 1} - 3$ for even $n \ge 2$. -/
noncomputable def example5Set (n : ℕ) : Finset (Fin n → ZMod 2) := example5S1 n ∪ example5S2 n

/-- `example5Set n` is $(3, 2)$-orthogonal of size $2^{n/2 + 1} - 3$ for even $n \ge 2$. -/
theorem isKLOrthogonal_and_card_example5Set {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    IsOrthogonalSet (dotProductForm (ZMod 2) n) (example5S1 n : Set (Fin n → ZMod 2)) ∧
      IsOrthogonalSet (dotProductForm (ZMod 2) n) (example5S2 n : Set (Fin n → ZMod 2)) ∧
      example5S1 n ∩ example5S2 n = {fun _ ↦ 1} ∧
      IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2 (example5Set n : Set (Fin n → ZMod 2)) ∧
      (example5Set n).card = 2 ^ (n / 2 + 1) - 3 := by
  let k := n / 2; have hn_eq : 2 * k = n := by obtain ⟨m, rfl⟩ := hn; omega
  have h2k : 2 * k ≤ n := by omega
  let rot := rotEquiv (by omega : 1 ≤ n)
  let g : (Fin k → ZMod 2) → Fin n → ZMod 2 := fun x ↦ pairPos k n x ∘ rot
  have hg_inj : Function.Injective g := fun x y h ↦
    pairPos_injective h2k (funext fun i ↦ by simpa [g] using congr_fun h (rot.symm i))
  have hS₁ : IsOrthogonalSet (dotProductForm (ZMod 2) n) (example5S1 n : Set _) :=
    isOrthogonalSet_nonzeroImage (pairPos_injective h2k) (pairPos_zero k n)
      (dotProduct_pairPos_zmod_two h2k)
  have hS₂ : IsOrthogonalSet (dotProductForm (ZMod 2) n) (example5S2 n : Set _) := by
    simp only [example5S2, hn2, ↓reduceDIte]
    refine isOrthogonalSet_nonzeroImage hg_inj (by ext i; simp [pairPos_zero]) fun x y ↦ ?_
    have hcomp : dotProductForm (ZMod 2) n (g x) (g y) =
        dotProductForm (ZMod 2) n (pairPos k n x) (pairPos k n y) := by
      simp only [dotProductForm_apply, g, Function.comp_apply]
      exact Equiv.sum_comp rot fun i ↦ pairPos k n x i * pairPos k n y i
    rw [hcomp]; exact dotProduct_pairPos_zmod_two h2k x y
  have hinter : example5S1 n ∩ example5S2 n = {fun _ ↦ 1} := by
    ext v; simp only [Finset.mem_inter, example5S1, example5S2, hn2, ↓reduceDIte,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hv₁, hv₂⟩
      obtain ⟨x, hx0, rfl⟩ := mem_nonzeroImage_iff.mp hv₁
      obtain ⟨y, -, hy⟩ := mem_nonzeroImage_iff.mp hv₂
      have hconst : ∀ r : ℕ, (hr : r < n) →
          pairPos k n x ⟨r, hr⟩ = pairPos k n x ⟨0, by omega⟩ := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ih =>
          intro hr; rcases Nat.even_or_odd r with ⟨m, hm_r⟩ | ⟨m, hm_r⟩
          · have hm : m < k := by omega
            have hi0 : (⟨r, by omega⟩ : Fin n) = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi1 : (⟨r + 1, hr⟩ : Fin n) = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi1, pairPos_odd h2k x ⟨m, hm⟩, ← pairPos_even h2k x ⟨m, hm⟩, ← hi0]
            exact ih (by omega)
          · have hm1 : m + 1 < k := by omega
            have hi0 : (⟨r, by omega⟩ : Fin n) = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi1 : (⟨r + 1, hr⟩ : Fin n) = ⟨2 * m + 2, by omega⟩ := Fin.ext (by dsimp; omega)
            have hr1 : rot ⟨2 * m + 1, by omega⟩ = ⟨2 * (m + 1), by omega⟩ := by
              rw [rotEquiv_of_lt _ (by dsimp; omega)]; ext; dsimp; omega
            have hr2 : rot ⟨2 * m + 2, by omega⟩ = ⟨2 * (m + 1) + 1, by omega⟩ := by
              rw [rotEquiv_of_lt _ (by dsimp; omega)]; ext; dsimp; omega
            have hy1 : pairPos k n y (rot ⟨2 * m + 1, by omega⟩) =
                pairPos k n x ⟨2 * m + 1, by omega⟩ := congr_fun hy ⟨2 * m + 1, by omega⟩
            have hy2 : pairPos k n y (rot ⟨2 * m + 2, by omega⟩) =
                pairPos k n x ⟨2 * m + 2, by omega⟩ := congr_fun hy ⟨2 * m + 2, by omega⟩
            rw [hr1] at hy1; rw [hr2] at hy2
            have hyp := (pairPos_even h2k y ⟨m + 1, hm1⟩).trans
              (pairPos_odd h2k y ⟨m + 1, hm1⟩).symm
            rw [hi1, ← hy2, ← hyp, hy1, ← hi0]; exact ih (by omega)
      have hc0 : pairPos k n x ⟨0, by omega⟩ ≠ 0 := fun h0 ↦
        hx0 (pairPos_injective h2k (funext fun i ↦
          (hconst i i.isLt).trans (h0.trans (by simp [pairPos_zero]))))
      exact funext fun i ↦ (hconst i i.isLt).trans (eq_one_of_ne_zero_zmod_two hc0)
    · rintro rfl
      let u1 : Fin k → ZMod 2 := fun _ ↦ 1
      have hk0 : u1 ≠ 0 := fun h ↦ one_ne_zero (congr_fun h ⟨0, by omega⟩)
      have hp1 : pairPos k n u1 = fun _ ↦ 1 := by
        ext i; simp [u1, pairPos, show (i : ℕ) / 2 < k by omega]
      exact ⟨mem_nonzeroImage_iff.mpr ⟨u1, hk0, hp1⟩,
        mem_nonzeroImage_iff.mpr ⟨u1, hk0, funext fun i ↦ congr_fun hp1 (rot i)⟩⟩
  have hKL : IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2 (example5Set n : Set _) := by
    have hcoe : (example5Set n : Set (Fin n → ZMod 2)) =
        (example5S1 n : Set _) ∪ (example5S2 n : Set _) := by simp [example5Set]
    exact hcoe ▸ isKLOrthogonal_three_two_union_of_isOrthogonalSet (isSymm_dotProductForm n) hS₁ hS₂
  have hcard : (example5Set n).card = 2 ^ (n / 2 + 1) - 3 := by
    have hsum := Finset.card_union_add_card_inter (example5S1 n) (example5S2 n)
    have hc₁ : (example5S1 n).card = 2 ^ k - 1 := by
      rw [example5S1, card_nonzeroImage (pairPos_injective h2k), Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
    have hc₂ : (example5S2 n).card = 2 ^ k - 1 := by
      simp only [example5S2, hn2, ↓reduceDIte]; exact (card_nonzeroImage hg_inj).trans (by simp [k])
    rw [hinter, Finset.card_singleton, hc₁, hc₂] at hsum
    have hpos : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k)
    change (example5S1 n ∪ example5S2 n).card = 2 ^ (k + 1) - 3; rw [pow_succ]; omega
  exact ⟨hS₁, hS₂, hinter, hKL, hcard⟩

/-- Lower bound $\mathcal{S}_{3,2}(2, n, \cdot) \ge 2^{n/2 + 1} - 3$ for even $n \ge 2$. -/
theorem le_maxKLOrthogonalCard_dotProductForm_zmod_two_of_even {n : ℕ} (hn : Even n)
    (hn2 : 2 ≤ n) :
    2 ^ (n / 2 + 1) - 3 ≤ maxKLOrthogonalCard (dotProductForm (ZMod 2) n) 3 2 := by
  obtain ⟨-, -, -, hkl, hcard⟩ := isKLOrthogonal_and_card_example5Set hn hn2
  rw [← hcard]; exact card_le_maxKLOrthogonalCard hkl

private def evenCoordEmbed (m n : ℕ) (x : Fin m → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if h : (i : ℕ) % 2 = 0 ∧ (i : ℕ) / 2 < m then x ⟨(i : ℕ) / 2, h.2⟩ else 0
private def oddCoordEmbed (m n : ℕ) (x : Fin m → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if h : (i : ℕ) % 2 = 1 ∧ (i : ℕ) / 2 < m then x ⟨(i : ℕ) / 2, h.2⟩ else 0

/-- First orthogonal component $S_1 = \langle e_0, e_2, \dots, e_{2m-2} \rangle \setminus \{0\}$
for `Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)`. -/
noncomputable def example6S1 (m : ℕ) : Finset (Fin (2 * m) → ZMod 2) :=
  nonzeroImage (evenCoordEmbed m (2 * m))

/-- Second orthogonal component $S_2 = \langle e_1, e_3, \dots, e_{2m-1} \rangle \setminus \{0\}$
for `Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)`. -/
noncomputable def example6S2 (m : ℕ) : Finset (Fin (2 * m) → ZMod 2) :=
  nonzeroImage (oddCoordEmbed m (2 * m))

/-- Explicit $(3, 2)$-orthogonal subset $S = S_1 \sqcup S_2$ of $\mathbb{F}_2^{2m}$ of size
$2^{m + 1} - 2$ for `Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)`. -/
noncomputable def example6Set (m : ℕ) : Finset (Fin (2 * m) → ZMod 2) :=
  example6S1 m ∪ example6S2 m

/-- `example6Set m` is $(3, 2)$-orthogonal of size $2^{m + 1} - 2$ with respect to
`Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)`. -/
theorem isKLOrthogonal_and_card_example6Set (m : ℕ) :
    IsOrthogonalSet (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m))
        (example6S1 m : Set (Fin (2 * m) → ZMod 2)) ∧
      IsOrthogonalSet (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m))
        (example6S2 m : Set (Fin (2 * m) → ZMod 2)) ∧
      Disjoint (example6S1 m) (example6S2 m) ∧
      IsKLOrthogonal (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) 3 2
        (example6Set m : Set (Fin (2 * m) → ZMod 2)) ∧
      (example6Set m).card = 2 ^ (m + 1) - 2 := by
  have he_inj : Function.Injective (evenCoordEmbed m (2 * m)) := fun x y h ↦ funext fun j ↦ by
    simpa [evenCoordEmbed, show (2 * (j : ℕ)) % 2 = 0 by omega,
      show (2 * (j : ℕ)) / 2 = j by omega, j.isLt] using congr_fun h ⟨2 * j, by omega⟩
  have ho_inj : Function.Injective (oddCoordEmbed m (2 * m)) := fun x y h ↦ funext fun j ↦ by
    simpa [oddCoordEmbed, show (2 * (j : ℕ) + 1) % 2 = 1 by omega,
      show (2 * (j : ℕ) + 1) / 2 = j by omega, j.isLt] using congr_fun h ⟨2 * j + 1, by omega⟩
  have hS₁ : IsOrthogonalSet (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m))
      (example6S1 m : Set _) :=
    isOrthogonalSet_nonzeroImage he_inj (by ext i; simp [evenCoordEmbed]) fun x y ↦ by
      rw [Matrix.toBilin'_blockHyperbolic_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hodd : ∀ z : Fin m → ZMod 2,
          evenCoordEmbed m (2 * m) z ⟨2 * k.1 + 1, by omega⟩ = 0 := fun z ↦ by
        simp [evenCoordEmbed]
      simp [hodd x, hodd y]
  have hS₂ : IsOrthogonalSet (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m))
      (example6S2 m : Set _) :=
    isOrthogonalSet_nonzeroImage ho_inj (by ext i; simp [oddCoordEmbed]) fun x y ↦ by
      rw [Matrix.toBilin'_blockHyperbolic_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have heven : ∀ z : Fin m → ZMod 2,
          oddCoordEmbed m (2 * m) z ⟨2 * k.1, by omega⟩ = 0 := fun z ↦ by
        simp [oddCoordEmbed]
      simp [heven x, heven y]
  have hd12 : Disjoint (example6S1 m) (example6S2 m) := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    obtain ⟨x, hx0, rfl⟩ := mem_nonzeroImage_iff.mp hv₁
    obtain ⟨y, -, hy⟩ := mem_nonzeroImage_iff.mp hv₂
    exact hx0 (he_inj (funext fun i ↦ by
      by_cases hp : (i : ℕ) % 2 = 0
      · exact (congr_fun hy i).symm.trans (by simp [oddCoordEmbed, evenCoordEmbed, hp])
      · simp [evenCoordEmbed, hp]))
  have hKL : IsKLOrthogonal (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) 3 2
      (example6Set m : Set _) := by
    have hcoe : (example6Set m : Set (Fin (2 * m) → ZMod 2)) =
        (example6S1 m : Set _) ∪ (example6S2 m : Set _) := by simp [example6Set]
    exact hcoe ▸ isKLOrthogonal_three_two_union_of_isOrthogonalSet
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isSymm_blockHyperbolic (ZMod 2) m)) hS₁ hS₂
  have hcard : (example6Set m).card = 2 ^ (m + 1) - 2 := by
    change (example6S1 m ∪ example6S2 m).card = 2 ^ (m + 1) - 2
    rw [Finset.card_union_of_disjoint hd12, example6S1, example6S2, card_nonzeroImage he_inj,
      card_nonzeroImage ho_inj, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ]
    have := Nat.one_le_pow m 2 (by omega); omega
  exact ⟨hS₁, hS₂, hd12, hKL, hcard⟩

/-- Lower bound $\mathcal{S}_{3,2}(2, 2m, \mathcal{H}_m) \ge 2^{m + 1} - 2$. -/
theorem le_maxKLOrthogonalCard_blockHyperbolic_zmod_two (m : ℕ) :
    2 ^ (m + 1) - 2 ≤
      maxKLOrthogonalCard (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) 3 2 := by
  obtain ⟨-, -, -, hkl, hcard⟩ := isKLOrthogonal_and_card_example6Set m
  rw [← hcard]; exact card_le_maxKLOrthogonalCard hkl

/-! ### Prior Ahmadi–Mohammadian lower bounds over $\mathbb{F}_2$ -/

/-- Prior Ahmadi–Mohammadian lower bounds on $\mathcal{S}_{3,2}(2, n, \cdot)$ over
$\mathbb{F}_2$. -/
theorem ahmadi_mohammadian_char_two_lower_bound (n : ℕ) :
    (Odd n → 3 ≤ n →
        2 ^ ((n + 1) / 2) ≤ maxKLOrthogonalCard (dotProductForm (ZMod 2) n) 3 2) ∧
      (Even n → 2 ≤ n →
        2 ^ (n / 2 + 1) - 3 ≤ maxKLOrthogonalCard (dotProductForm (ZMod 2) n) 3 2) :=
  ⟨fun hn hn3 ↦ Nat.le_of_succ_le (le_maxKLOrthogonalCard_dotProductForm_zmod_two_of_odd hn hn3),
    fun hn hn2 ↦ le_maxKLOrthogonalCard_dotProductForm_zmod_two_of_even hn hn2⟩

/-! ### Small-dimension counterexamples over $\mathbb{F}_2$ -/

private lemma isKLOrthogonal_and_card_of_vec {n N : ℕ} (v : Fin N → Fin n → ZMod 2)
    (hne0 : ∀ i : Fin N, v i ≠ 0) (hinj : ∀ i j : Fin N, i ≠ j → v i ≠ v j)
    (htri : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      (∑ r : Fin n, v i r * v j r) = 0 ∨ (∑ r : Fin n, v i r * v k r) = 0 ∨
        (∑ r : Fin n, v j r * v k r) = 0) :
    IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2
      ((Finset.univ.image v : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) ∧
      (Finset.univ.image v).card = N := by
  have hvinj : Function.Injective v := fun i j h ↦
    Decidable.byContradiction fun hij ↦ hinj i j hij h
  refine ⟨isKLOrthogonal_iff.mpr ⟨fun w hw ↦ ?_, fun T hTS hTc ↦ ?_⟩, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw; exact hne0 i
  · let I : Finset (Fin N) := Finset.univ.filter fun i ↦ v i ∈ T
    have hIT : I.image v = T := by
      ext w; simp only [Finset.mem_image, I, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hw ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hTS hw); exact ⟨i, hw, rfl⟩
    have hIc : I.card = 3 := by rw [← Finset.card_image_of_injective I hvinj, hIT, hTc]
    obtain ⟨a, b, c, hab, hac, hbc, hI⟩ := Finset.card_eq_three.mp hIc
    have hmem : ∀ i ∈ I, v i ∈ T := fun i hi ↦ (Finset.mem_filter.mp hi).2
    have haT := hmem a (by rw [hI]; simp); have hbT := hmem b (by rw [hI]; simp)
    have hcT := hmem c (by rw [hI]; simp)
    rcases htri a b c hab hac hbc with h0 | h0 | h0
    · exact exists_orth_pair_of_mem (isSymm_dotProductForm n) haT hbT (hinj a b hab)
        (by rw [dotProductForm_apply]; exact h0)
    · exact exists_orth_pair_of_mem (isSymm_dotProductForm n) haT hcT (hinj a c hac)
        (by rw [dotProductForm_apply]; exact h0)
    · exact exists_orth_pair_of_mem (isSymm_dotProductForm n) hbT hcT (hinj b c hbc)
        (by rw [dotProductForm_apply]; exact h0)
  · rw [Finset.card_image_of_injective _ hvinj, Finset.card_univ, Fintype.card_fin]

/-- For $n = 2$ over $\mathbb{F}_2$, $\mathcal{S}_{3,2}(2, 2, \cdot) = 3 > 2^{2/2 + 1} - 3 = 1$,
realized by $\mathbb{F}_2^2 \setminus \{0\}$. -/
theorem maxKLOrthogonalCard_dotProductForm_zmod_two_two :
    maxKLOrthogonalCard (dotProductForm (ZMod 2) 2) 3 2 = 3 := by
  apply le_antisymm
  · rw [maxKLOrthogonalCard_le_iff (by omega)]; intro S hS
    have hsub : S ⊆ (Finset.univ : Finset (Fin 2 → ZMod 2)).erase 0 := fun v hv ↦
      Finset.mem_erase.mpr ⟨(isKLOrthogonal_iff.mp hS).1 v hv, Finset.mem_univ v⟩
    exact (Finset.card_le_card hsub).trans (by decide)
  · let vec : Fin 3 → Fin 2 → ZMod 2 := ![![1, 0], ![0, 1], ![1, 1]]
    obtain ⟨hkl, hcard⟩ := isKLOrthogonal_and_card_of_vec vec (by decide) (by decide) (by decide)
    rw [← hcard]; exact card_le_maxKLOrthogonalCard hkl

private def remark2Vec : Fin 7 → Fin 4 → ZMod 2 :=
  ![![1, 1, 1, 0], ![1, 0, 0, 0], ![1, 0, 1, 1], ![0, 0, 0, 1], ![0, 1, 1, 1], ![0, 1, 1, 0],
    ![1, 1, 0, 1]]

/-- Explicit $7$-element $(3, 2)$-orthogonal subset of $\mathbb{F}_2^4$ showing that the large-$n$
upper bound $2^{4/2 + 1} - 3 = 5$ fails at $n = 4$. -/
def remark2DimFourSet : Finset (Fin 4 → ZMod 2) := Finset.univ.image remark2Vec

/-- `remark2DimFourSet` is $(3, 2)$-orthogonal of size $7$ with respect to the dot product on
$\mathbb{F}_2^4$. -/
theorem isKLOrthogonal_and_card_remark2DimFourSet :
    IsKLOrthogonal (dotProductForm (ZMod 2) 4) 3 2 (remark2DimFourSet : Set (Fin 4 → ZMod 2)) ∧
      remark2DimFourSet.card = 7 :=
  isKLOrthogonal_and_card_of_vec remark2Vec (by decide) (by decide) (by decide)

/-- For $n = 4$ over $\mathbb{F}_2$, we have
$\mathcal{S}_{3,2}(2, 4, \cdot) \ge 7 > 2^{4/2 + 1} - 3 = 5$. -/
theorem seven_le_maxKLOrthogonalCard_dotProductForm_zmod_two_four :
    7 ≤ maxKLOrthogonalCard (dotProductForm (ZMod 2) 4) 3 2 ∧
      2 ^ (4 / 2 + 1) - 3 < maxKLOrthogonalCard (dotProductForm (ZMod 2) 4) 3 2 := by
  obtain ⟨hkl, hcard⟩ := isKLOrthogonal_and_card_remark2DimFourSet
  have h7 : 7 ≤ maxKLOrthogonalCard (dotProductForm (ZMod 2) 4) 3 2 := by
    rw [← hcard]; exact card_le_maxKLOrthogonalCard hkl
  exact ⟨h7, by omega⟩

end Papers.arxiv_2101_09597
