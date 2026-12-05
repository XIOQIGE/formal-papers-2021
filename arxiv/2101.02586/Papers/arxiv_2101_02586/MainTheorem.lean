module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Janos Nagy, Peter Pal
   Pach, "Sum-full sets are not zero-sum-free", arXiv:2101.02586 (v2),
   https://arxiv.org/abs/2101.02586. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2101_02586.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finsupp.SMul
import Papers.arxiv_2101_02586.MatrixLemma

/-!
# Sum-Full Sets Are Not Zero-Sum-Free

This module proves the main theorem of *Sum-full sets are not zero-sum-free*
(`main.tex`), together with its multiplicative form, the direct
elementary-abelian `2`-group proof (without finiteness or the matrix lemma), the finite-sequence
and multiset extensions, and concrete intended-domain non-vacuity witnesses.

## Main declarations

All declarations live in `namespace Papers.arxiv_2101_02586`:

* **Main theorem (sets and `Finset`s)**: `exists_nonempty_zeroSum_subset_of_isSumFull`,
  `not_isZeroSumFree_of_isSumFull`, `finset_not_isZeroSumFree_of_isSumFull`,
  `not_isOneProdFree_of_isMulFull`, `exists_nonempty_oneProd_subset_of_isMulFull`.
* **Elementary abelian `2`-groups**: `not_isZeroSumFree_of_isSumFull_elemAbelianTwo`,
  `not_isZeroSumFree_of_isSumFull_zmod_two`.
* **Finite sequences and multisets**: `not_isZeroSumFree_of_isSumFull_range`,
  `not_isOneProdFree_of_isMulFull_range`, `multiset_not_isZeroSumFree_of_isSumFull`,
  `multiset_not_isOneProdFree_of_isMulFull`.
* **Non-vacuity witnesses**: `isSumFull_zmod_five_witness`,
  `isSumFull_finsupp_zmod_two_witness`,
  `seq_isSumFull_not_isZeroSumFree_repeat_witness`,
  `multiset_isSumFull_not_isZeroSumFree_repeat_witness`.

## Source correspondence

* `` (`main.tex:109-114`, proved at
  `main.tex:129-143`, `arXiv:2101.02586v2`) — `exists_nonempty_zeroSum_subset_of_isSumFull`,
  `not_isZeroSumFree_of_isSumFull`, `finset_not_isZeroSumFree_of_isSumFull`,
  `not_isOneProdFree_of_isMulFull`, and `exists_nonempty_oneProd_subset_of_isMulFull`.
* Section 1, Remark 1 (`main.tex:155-157`) —
  `not_isZeroSumFree_of_isSumFull_elemAbelianTwo` and
  `not_isZeroSumFree_of_isSumFull_zmod_two`.
* Section 1, Remark 2 (`main.tex:159-162`) —
  `not_isZeroSumFree_of_isSumFull_range`,
  `not_isOneProdFree_of_isMulFull_range`, `multiset_not_isZeroSumFree_of_isSumFull`,
  and `multiset_not_isOneProdFree_of_isMulFull`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_02586

/-! ### 1. Main theorem for finite sum-full sets -/

/-- Every finite, nonempty sum-full subset `A` of an additive abelian group contains a nonempty
finite subset whose elements sum to `0`. -/
theorem exists_nonempty_zeroSum_subset_of_isSumFull {G : Type*} [AddCommGroup G]
    {A : Set G} (hAfin : A.Finite) (hAne : A.Nonempty) (hAsum : IsSumFull A) :
    ∃ S : Finset G, S.Nonempty ∧ (S : Set G) ⊆ A ∧ ∑ x ∈ S, x = 0 := by
  classical
  let F : Finset G := hAfin.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAne
    exact ⟨a₀, hAfin.mem_toFinset.mpr ha₀⟩
  let n : ℕ := F.card
  have hn : 0 < n := Finset.card_pos.mpr hFne
  let e : F ≃ Fin n := F.equivFin
  let a : Fin n → G := fun k ↦ (e.symm k).1
  have ha_mem : ∀ k : Fin n, a k ∈ A := fun k ↦ hAfin.mem_toFinset.mp (e.symm k).2
  have ha_inj : Function.Injective a := Subtype.val_injective.comp e.symm.injective
  have ha_surj : ∀ x ∈ A, ∃ k : Fin n, a k = x := by
    intro x hx
    refine ⟨e ⟨x, hAfin.mem_toFinset.mpr hx⟩, ?_⟩
    simp [a]
  have hrep : ∀ k : Fin n, ∃ p : Fin n × Fin n, a p.1 + a p.2 = a k := by
    intro k
    obtain ⟨b, hb, c, hc, hbc⟩ := isSumFull_iff.mp hAsum (ha_mem k)
    obtain ⟨i, rfl⟩ := ha_surj b hb
    obtain ⟨j, rfl⟩ := ha_surj c hc
    exact ⟨(i, j), hbc⟩
  let i : Fin n → Fin n := fun k ↦ (Classical.choose (hrep k)).1
  let j : Fin n → Fin n := fun k ↦ (Classical.choose (hrep k)).2
  have hij : ∀ k : Fin n, a (i k) + a (j k) = a k := fun k ↦ Classical.choose_spec (hrep k)
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun k l ↦
    (if l = i k then 1 else 0) + (if l = j k then 1 else 0) - (if l = k then 1 else 0)
  have hM : IsRowSumOneDiagGeNegOne M := by
    rw [isRowSumOneDiagGeNegOne_iff]
    refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_, fun k ↦ ?_⟩
    · dsimp [M]
      split_ifs <;> omega
    · dsimp [M]
      have hlk : l ≠ k := hkl.symm
      simp only [hlk, ↓reduceIte]
      split_ifs <;> omega
    · dsimp [M]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      omega
  have horth : ∀ k : Fin n, ∑ l : Fin n, M k l • a l = 0 := by
    intro k
    have hterm : ∀ l : Fin n, M k l • a l =
        (if l = i k then a l else 0) + (if l = j k then a l else 0) -
          (if l = k then a l else 0) := by
      intro l
      dsimp [M]
      rw [sub_zsmul, add_zsmul]
      simp only [ite_smul, one_zsmul, zero_zsmul]
      rw [sub_eq_add_neg]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hij k, sub_self]
  obtain ⟨I, -, hI01, l₀, hl₀⟩ := hM.exists_nonempty_finset_sum_zeroOne hn
  let J : Finset (Fin n) := Finset.univ.filter fun l ↦ ∑ k ∈ I, M k l = 1
  have hJne : J.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hl₀⟩⟩
  have hJsum : ∑ l ∈ J, a l = 0 := by
    have hcoeff : ∀ l : Fin n, (if l ∈ J then a l else 0) = (∑ k ∈ I, M k l) • a l := by
      intro l
      rcases hI01 l with h0 | h1
      · have hnot : l ∉ J := by simp [J, h0]
        simp [hnot, h0]
      · have hmem : l ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ l, h1⟩
        simp [hmem, h1]
    calc
      ∑ l ∈ J, a l = ∑ l : Fin n, (if l ∈ J then a l else 0) := by
        rw [← Finset.sum_filter]
        simp [J]
      _ = ∑ l : Fin n, (∑ k ∈ I, M k l) • a l :=
        Finset.sum_congr rfl fun l _ ↦ hcoeff l
      _ = ∑ l : Fin n, ∑ k ∈ I, M k l • a l :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_smul
      _ = ∑ k ∈ I, ∑ l : Fin n, M k l • a l := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ horth k
  refine ⟨J.image a, hJne.image a, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨l, _, rfl⟩ := hx
    exact ha_mem l
  · rw [Finset.sum_image fun x _ y _ hxy ↦ ha_inj hxy]
    exact hJsum

/-- Every finite, nonempty sum-full subset `A` of an additive abelian group fails to be
zero-sum-free. -/
theorem not_isZeroSumFree_of_isSumFull {G : Type*} [AddCommGroup G]
    {A : Set G} (hAfin : A.Finite) (hAne : A.Nonempty) (hAsum : IsSumFull A) :
    ¬ IsZeroSumFree A :=
  not_isZeroSumFree_iff.mpr (exists_nonempty_zeroSum_subset_of_isSumFull hAfin hAne hAsum)

/-- Every finite, nonempty mul-full subset `A` of a multiplicative abelian group fails to be
one-product-free. -/
theorem not_isOneProdFree_of_isMulFull {G : Type*} [CommGroup G]
    {A : Set G} (hAfin : A.Finite) (hAne : A.Nonempty) (hAmul : IsMulFull A) :
    ¬ IsOneProdFree A := by
  classical
  have hBfin : (Additive.ofMul '' A).Finite := hAfin.image Additive.ofMul
  have hBne : (Additive.ofMul '' A).Nonempty := hAne.image Additive.ofMul
  have hBsum : IsSumFull (Additive.ofMul '' A) := by
    rw [isSumFull_iff]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, c, hc, hbc⟩ := isMulFull_iff.mp hAmul ha
    exact ⟨Additive.ofMul b, Set.mem_image_of_mem _ hb,
      Additive.ofMul c, Set.mem_image_of_mem _ hc, by rw [← ofMul_mul, hbc]⟩
  obtain ⟨S, hSne, hSB, hsum⟩ :=
    exists_nonempty_zeroSum_subset_of_isSumFull hBfin hBne hBsum
  rw [not_isOneProdFree_iff]
  refine ⟨S.image Additive.toMul, hSne.image _, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨y, hyS, rfl⟩ := hx
    obtain ⟨a, haA, rfl⟩ := hSB hyS
    simpa using haA
  · rw [Finset.prod_image fun x _ y _ hxy ↦ Additive.toMul.injective hxy]
    apply Additive.ofMul.injective
    simpa [ofMul_prod] using hsum

/-- Every finite, nonempty mul-full subset `A` of a multiplicative abelian group contains a
nonempty finite subset whose elements multiply to `1`. -/
theorem exists_nonempty_oneProd_subset_of_isMulFull {G : Type*} [CommGroup G]
    {A : Set G} (hAfin : A.Finite) (hAne : A.Nonempty) (hAmul : IsMulFull A) :
    ∃ S : Finset G, S.Nonempty ∧ (S : Set G) ⊆ A ∧ ∏ x ∈ S, x = 1 :=
  not_isOneProdFree_iff.mp (not_isOneProdFree_of_isMulFull hAfin hAne hAmul)

/-- Every nonempty finite set `A` in an additive abelian group whose coerced set is sum-full
fails to be zero-sum-free. -/
theorem finset_not_isZeroSumFree_of_isSumFull {G : Type*} [AddCommGroup G]
    {A : Finset G} (hAne : A.Nonempty) (hAsum : IsSumFull (A : Set G)) :
    ¬ IsZeroSumFree (A : Set G) :=
  not_isZeroSumFree_of_isSumFull A.finite_toSet hAne hAsum

/-! ### 2. Direct proof for elementary abelian 2-groups -/

/-- Every nonempty sum-full subset `A` (not necessarily finite) of an additive abelian group of
exponent dividing `2` fails to be zero-sum-free. -/
theorem not_isZeroSumFree_of_isSumFull_elemAbelianTwo {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, (2 : ℕ) • x = 0) {A : Set G} (hAne : A.Nonempty) (hAsum : IsSumFull A) :
    ¬ IsZeroSumFree A := by
  classical
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb, c, hc, hbc⟩ := isSumFull_iff.mp hAsum ha
  rw [not_isZeroSumFree_iff]
  by_cases hbc_eq : b = c
  · refine ⟨{a}, Finset.singleton_nonempty a, ?_, ?_⟩
    · simpa using ha
    · rw [Finset.sum_singleton, ← hbc, hbc_eq, ← two_nsmul, h2 c]
  · by_cases hab : a = b
    · have hc0 : c = 0 := by
        have h' : a + c = a + 0 := by simpa [hab] using hbc
        exact add_left_cancel h'
      refine ⟨{c}, Finset.singleton_nonempty c, ?_, ?_⟩
      · simpa using hc
      · simp [hc0]
    · by_cases hac : a = c
      · have hb0 : b = 0 := by
          have h' : b + a = 0 + a := by simpa [hac] using hbc
          exact add_right_cancel h'
        refine ⟨{b}, Finset.singleton_nonempty b, ?_, ?_⟩
        · simpa using hb
        · simp [hb0]
      · refine ⟨{a, b, c}, Finset.insert_nonempty a {b, c}, ?_, ?_⟩
        · intro x hx
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc_eq]),
            Finset.sum_singleton, hbc, ← two_nsmul, h2 a]

/-- Every nonempty sum-full subset `A` (not necessarily finite) of a `ZMod 2`-module fails to
be zero-sum-free. -/
theorem not_isZeroSumFree_of_isSumFull_zmod_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {A : Set V} (hAne : A.Nonempty) (hAsum : IsSumFull A) :
    ¬ IsZeroSumFree A := by
  refine not_isZeroSumFree_of_isSumFull_elemAbelianTwo (fun x ↦ ?_) hAne hAsum
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 2 x]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_smul]

/-! ### 3. Extensions to finite sequences and multisets -/

/-- Every nonempty finite sequence `g : Fin n → G` in an additive abelian group whose range is
sum-full fails to be zero-sum-free. -/
theorem not_isZeroSumFree_of_isSumFull_range {G : Type*} [AddCommGroup G]
    {n : ℕ} (hn : 0 < n) {g : Fin n → G} (hg : IsSumFull (Set.range g)) :
    ¬ AddCommMonoid.IsZeroSumFree g := by
  classical
  obtain ⟨S, hSne, hSsub, hSsum⟩ := exists_nonempty_zeroSum_subset_of_isSumFull
    (Set.finite_range g) ⟨g ⟨0, hn⟩, Set.mem_range_self (⟨0, hn⟩ : Fin n)⟩ hg
  let f : G → Fin n := fun x ↦
    if hx : x ∈ S then Classical.choose (hSsub hx) else ⟨0, hn⟩
  have hf_eq : ∀ x ∈ S, g (f x) = x := fun x hx ↦ by
    dsimp [f]
    split_ifs
    exact Classical.choose_spec (hSsub hx)
  have hf_inj : Set.InjOn f S := by
    intro x hx y hy hxy
    rw [← hf_eq x hx, hxy, hf_eq y hy]
  rw [AddCommMonoid.not_isZeroSumFree_iff]
  refine ⟨S.image f, hSne.image f, ?_⟩
  rw [Finset.sum_image hf_inj]
  calc
    ∑ x ∈ S, g (f x) = ∑ x ∈ S, x := Finset.sum_congr rfl fun x hx ↦ hf_eq x hx
    _ = 0 := hSsum

/-- Every nonempty finite sequence `g : Fin n → G` in a multiplicative abelian group whose range
is mul-full fails to be one-product-free. -/
theorem not_isOneProdFree_of_isMulFull_range {G : Type*} [CommGroup G]
    {n : ℕ} (hn : 0 < n) {g : Fin n → G} (hg : IsMulFull (Set.range g)) :
    ¬ CommMonoid.IsOneProdFree g := by
  have hg' : IsSumFull (Set.range fun i ↦ Additive.ofMul (g i)) := by
    rw [isSumFull_range_iff]
    intro i
    obtain ⟨j, k, hjk⟩ := isMulFull_range_iff.mp hg i
    exact ⟨j, k, by rw [← ofMul_mul, hjk]⟩
  rw [← CommMonoid.isZeroSumFree_ofMul_comp_iff]
  exact not_isZeroSumFree_of_isSumFull_range hn hg'

/-- Every nonzero sum-full multiset `M` in an additive abelian group fails to be
zero-sum-free. -/
theorem multiset_not_isZeroSumFree_of_isSumFull {G : Type*} [AddCommGroup G]
    {M : Multiset G} (hMne : M ≠ 0) (hMsum : MultisetIsSumFull M) : ¬ M.IsZeroSumFree := by
  classical
  have hset : {x | x ∈ M} = ((M.toFinset : Finset G) : Set G) := by
    ext x
    simp
  have hfin : ({x | x ∈ M} : Set G).Finite := hset ▸ M.toFinset.finite_toSet
  have hne : ({x | x ∈ M} : Set G).Nonempty := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hMne
    exact ⟨x, hx⟩
  have hsum : IsSumFull ({x | x ∈ M} : Set G) := multisetIsSumFull_iff_set.mp hMsum
  intro hfree
  exact not_isZeroSumFree_of_isSumFull hfin hne hsum
    (isZeroSumFree_support_of_multiset_isZeroSumFree hfree)

/-- Every nonzero mul-full multiset `M` in a multiplicative abelian group fails to be
one-product-free (`Multiset.IsProdOneFree`). -/
theorem multiset_not_isOneProdFree_of_isMulFull {G : Type*} [CommGroup G]
    {M : Multiset G} (hMne : M ≠ 0) (hMsum : MultisetIsMulFull M) : ¬ M.IsProdOneFree := by
  classical
  have hset : {x | x ∈ M} = ((M.toFinset : Finset G) : Set G) := by
    ext x
    simp
  have hfin : ({x | x ∈ M} : Set G).Finite := hset ▸ M.toFinset.finite_toSet
  have hne : ({x | x ∈ M} : Set G).Nonempty := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hMne
    exact ⟨x, hx⟩
  have hmul : IsMulFull ({x | x ∈ M} : Set G) := multisetIsMulFull_iff_set.mp hMsum
  intro hfree
  exact not_isOneProdFree_of_isMulFull hfin hne hmul
    (isOneProdFree_support_of_multiset_isProdOneFree hfree)

/-! ### 4. Joint intended-domain non-vacuity witnesses -/

/-- Finite torsion non-vacuity witness in `ZMod 5`: `A = {1, 2, 3, 4}` is nonempty and sum-full,
admits the nonempty zero-sum subset `{1, 4} ⊆ A`, and fails to be zero-sum-free. -/
theorem isSumFull_zmod_five_witness :
    let A : Finset (ZMod 5) := {1, 2, 3, 4}
    let S : Finset (ZMod 5) := {1, 4}
    A.Nonempty ∧ IsSumFull (A : Set (ZMod 5)) ∧
      S.Nonempty ∧ (S : Set (ZMod 5)) ⊆ A ∧ ∑ x ∈ S, x = 0 ∧
      ¬ IsZeroSumFree (A : Set (ZMod 5)) := by
  intro A S
  have hAne : A.Nonempty := by decide
  have hAsum : IsSumFull (A : Set (ZMod 5)) := by
    rw [isSumFull_coe_finset_iff]
    decide
  have hSne : S.Nonempty := by decide
  have hSA : (S : Set (ZMod 5)) ⊆ A := by
    rw [Finset.coe_subset]
    decide
  have hSsum : ∑ x ∈ S, x = 0 := by decide
  exact ⟨hAne, hAsum, hSne, hSA, hSsum, finset_not_isZeroSumFree_of_isSumFull hAne hAsum⟩

/-- Infinite elementary abelian `2`-group non-vacuity witness in `ℕ →₀ ZMod 2`: the set
`A = {x | x ≠ 0}` is infinite, nonempty, sum-full, and not zero-sum-free. -/
theorem isSumFull_finsupp_zmod_two_witness :
    let A : Set (ℕ →₀ ZMod 2) := {x | x ≠ 0}
    A.Infinite ∧ A.Nonempty ∧ IsSumFull A ∧ ¬ IsZeroSumFree A := by
  intro A
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  let y₁ : ℕ →₀ ZMod 2 := Finsupp.single 0 1
  let y₂ : ℕ →₀ ZMod 2 := Finsupp.single 1 1
  have hy₁_ne : y₁ ≠ 0 := Finsupp.single_ne_zero.mpr h1
  have hy₂_ne : y₂ ≠ 0 := Finsupp.single_ne_zero.mpr h1
  have hy₁₂ : y₁ ≠ y₂ := by
    intro heq
    have h0 := DFunLike.congr_fun heq 0
    simp [y₁, y₂] at h0
  have h2_self : ∀ z : ℕ →₀ ZMod 2, z + z = 0 := by
    intro z
    rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2) 2 z,
      show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_smul]
  have hAinf : A.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ Finsupp.single n (1 : ZMod 2))
      (Finsupp.single_left_injective h1) fun n ↦ ?_
    exact Finsupp.single_ne_zero.mpr h1
  have hAne : A.Nonempty := ⟨y₁, hy₁_ne⟩
  have hAsum : IsSumFull A := by
    rw [isSumFull_iff]
    intro x _
    by_cases hxy₁ : x = y₁
    · refine ⟨x + y₂, ?_, y₂, hy₂_ne, ?_⟩
      · intro h0
        have hxy : x = y₂ := by
          calc
            x = x + (y₂ + y₂) := by rw [h2_self y₂, add_zero]
            _ = (x + y₂) + y₂ := (add_assoc x y₂ y₂).symm
            _ = y₂ := by rw [h0, zero_add]
        exact hy₁₂ (hxy₁.symm.trans hxy)
      · rw [add_assoc, h2_self y₂, add_zero]
    · refine ⟨x + y₁, ?_, y₁, hy₁_ne, ?_⟩
      · intro h0
        have hxy : x = y₁ := by
          calc
            x = x + (y₁ + y₁) := by rw [h2_self y₁, add_zero]
            _ = (x + y₁) + y₁ := (add_assoc x y₁ y₁).symm
            _ = y₁ := by rw [h0, zero_add]
        exact hxy₁ hxy
      · rw [add_assoc, h2_self y₁, add_zero]
  exact ⟨hAinf, hAne, hAsum, not_isZeroSumFree_of_isSumFull_zmod_two hAne hAsum⟩

/-- Finite sequence with repeated entries non-vacuity witness: `g = ![-2, -1, 1, 1, 2]` in `ℤ`
repeats the value `1` (`g 2 = 1`, `g 3 = 1`), has sum-full range, and fails to be
zero-sum-free. -/
theorem seq_isSumFull_not_isZeroSumFree_repeat_witness :
    let g : Fin 5 → ℤ := ![-2, -1, 1, 1, 2]
    g 2 = 1 ∧ g 3 = 1 ∧ (2 : Fin 5) ≠ 3 ∧
      IsSumFull (Set.range g) ∧ ¬ AddCommMonoid.IsZeroSumFree g := by
  intro g
  have hfull : IsSumFull (Set.range g) := by
    rw [isSumFull_range_iff]
    decide
  exact ⟨by decide, by decide, by decide, hfull,
    not_isZeroSumFree_of_isSumFull_range (by decide) hfull⟩

/-- Multiset with repeated element non-vacuity witness: `M = {-2, -1, 1, 1, 2}` in `ℤ` is
nonzero, contains `1` with multiplicity `2`, is sum-full, and fails to be zero-sum-free. -/
theorem multiset_isSumFull_not_isZeroSumFree_repeat_witness :
    let M : Multiset ℤ := {-2, -1, 1, 1, 2}
    M ≠ 0 ∧ M.count 1 = 2 ∧ MultisetIsSumFull M ∧ ¬ M.IsZeroSumFree := by
  intro M
  have hne : M ≠ 0 := by decide
  have hcnt : M.count 1 = 2 := by decide
  have hfull : MultisetIsSumFull M := by
    rw [multisetIsSumFull_iff_set]
    have hset : {x | x ∈ M} = (({-2, -1, 1, 2} : Finset ℤ) : Set ℤ) := by
      ext x
      simp only [M, Set.mem_ofPred_eq, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset, isSumFull_coe_finset_iff]
    decide
  exact ⟨hne, hcnt, hfull, multiset_not_isZeroSumFree_of_isSumFull hne hfull⟩

end Papers.arxiv_2101_02586

end
