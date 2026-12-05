module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Burton, "Entropy, Derivation
   Operators and Huffman Trees", arXiv:2107.11208 (v1), https://arxiv.org/abs/2107.11208.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11208.Defs
public import Mathlib.Data.Finsupp.Multiset

/-!
# Section 2: Multisets Categorify Probabilities

This module formalizes Section 2 ("Multisets categorify probabilities") of Simon Burton,
*Entropy, Derivation Operators and Huffman Trees* (`arXiv:2107.11208v1`).

## Main definitions

* `Papers.arxiv_2107_11208.MultisetOver`: formal $\mathbb{N}$-linear combinations
  $\mathbb{N}[A]$, represented canonically by `A →₀ ℕ`.
* `Papers.arxiv_2107_11208.multisetNorm`: the norm $|X| = \sum_{a \in A} n_a \in \mathbb{N}$
  of a multiset $X \in \mathbb{N}[A]$.
* `Papers.arxiv_2107_11208.multisetProd`: the product $X \times Y \in \mathbb{N}[A \times B]$
  of two multisets.
* `Papers.arxiv_2107_11208.IsMonomial`: predicate that a multiset has a single non-zero
  component $n_a \cdot a$ ($n_a > 0$).
* `Papers.arxiv_2107_11208.multisetInter` and `AreDisjoint`: intersection
  $(X \cap Y)_a = n_a m_a$ and disjointness $X \cap Y = 0$.
* `Papers.arxiv_2107_11208.multisetEntropy` and `multisetEntropySigned`: extension of the
  un-normalized entropy $w(X) := w(\{n_a\})$ to multisets.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11208

/-! ## Section 2: Multisets categorify probabilities -/

/-- A multiset over $A$ in the sense of Section 2 is a formal $\mathbb{N}$-linear combination
of elements of $A$, represented canonically by `A →₀ ℕ` ($\mathbb{N}[A]$).
Source: `entropy.tex`, lines 149–161. -/
abbrev MultisetOver (A : Type*) : Type _ :=
  A →₀ ℕ

/-- The norm $|X| = \sum_{a \in A} n_a \in \mathbb{N}$ of a multiset $X \in \mathbb{N}[A]$.
Source: `entropy.tex`, lines 162–166. -/
def multisetNorm {A : Type*} (X : A →₀ ℕ) : ℕ :=
  ∑ a ∈ X.support, X a

lemma multisetNorm_def {A : Type*} (X : A →₀ ℕ) :
    multisetNorm X = ∑ a ∈ X.support, X a := by rfl

@[simp]
lemma multisetNorm_zero (A : Type*) : multisetNorm (0 : A →₀ ℕ) = 0 := by
  simp [multisetNorm]

lemma multisetNorm_eq_sum_of_subset {A : Type*} (X : A →₀ ℕ) {s : Finset A}
    (hs : X.support ⊆ s) :
    multisetNorm X = ∑ a ∈ s, X a := by
  rw [multisetNorm]
  exact Finset.sum_subset hs (fun a _ ha => Finsupp.notMem_support_iff.mp ha)

@[simp]
lemma multisetNorm_single {A : Type*} (a : A) (n : ℕ) :
    multisetNorm (Finsupp.single a n) = n := by
  classical
  rw [multisetNorm_eq_sum_of_subset (Finsupp.single a n) Finsupp.support_single_subset]
  simp

@[simp]
lemma multisetNorm_eq_zero_iff {A : Type*} {X : A →₀ ℕ} :
    multisetNorm X = 0 ↔ X = 0 := by
  rw [multisetNorm, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext a
    by_cases ha : a ∈ X.support
    · exact h a ha
    · exact Finsupp.notMem_support_iff.mp ha
  · rintro rfl a ha
    simp at ha

lemma multisetNorm_pos_iff {A : Type*} {X : A →₀ ℕ} :
    0 < multisetNorm X ↔ X ≠ 0 :=
  Nat.pos_iff_ne_zero.trans multisetNorm_eq_zero_iff.not

@[simp]
theorem multisetNorm_add {A : Type*} (X Y : A →₀ ℕ) :
    multisetNorm (X + Y) = multisetNorm X + multisetNorm Y := by
  classical
  rw [multisetNorm_eq_sum_of_subset (X + Y) Finsupp.support_add,
    multisetNorm_eq_sum_of_subset X Finset.subset_union_left,
    multisetNorm_eq_sum_of_subset Y Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  rfl

@[simp]
theorem multisetNorm_smul {A : Type*} (k : ℕ) (X : A →₀ ℕ) :
    multisetNorm (k • X) = k * multisetNorm X := by
  rw [multisetNorm_eq_sum_of_subset (k • X) Finsupp.support_smul, multisetNorm, Finset.mul_sum]
  rfl

/-- The product $X \times Y \in \mathbb{N}[A \times B]$ of two multisets $X \in \mathbb{N}[A]$
and $Y \in \mathbb{N}[B]$, defined by $(X \times Y)_{(a,b)} = n_a m_b$.
Source: `entropy.tex`, lines 177–182. -/
noncomputable def multisetProd {A B : Type*} (X : A →₀ ℕ) (Y : B →₀ ℕ) : (A × B) →₀ ℕ := by
  classical
  exact Finsupp.onFinset (X.support ×ˢ Y.support) (fun p => X p.1 * Y p.2) (by
    intro p hp
    rw [Finset.mem_product]
    exact ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hp),
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hp)⟩)

@[simp]
lemma multisetProd_apply {A B : Type*} (X : A →₀ ℕ) (Y : B →₀ ℕ) (p : A × B) :
    multisetProd X Y p = X p.1 * Y p.2 := by rfl

@[simp]
lemma support_multisetProd {A B : Type*} (X : A →₀ ℕ) (Y : B →₀ ℕ) :
    (multisetProd X Y).support = X.support ×ˢ Y.support := by
  ext p
  simp [Finsupp.mem_support_iff]

@[simp]
lemma multisetProd_zero_left {A B : Type*} (Y : B →₀ ℕ) :
    multisetProd (0 : A →₀ ℕ) Y = 0 := by
  ext p; simp

@[simp]
lemma multisetProd_zero_right {A B : Type*} (X : A →₀ ℕ) :
    multisetProd X (0 : B →₀ ℕ) = 0 := by
  ext p; simp

theorem multisetProd_add_left {A B : Type*} (X₁ X₂ : A →₀ ℕ) (Y : B →₀ ℕ) :
    multisetProd (X₁ + X₂) Y = multisetProd X₁ Y + multisetProd X₂ Y := by
  ext p
  simp [add_mul]

theorem multisetProd_add_right {A B : Type*} (X : A →₀ ℕ) (Y₁ Y₂ : B →₀ ℕ) :
    multisetProd X (Y₁ + Y₂) = multisetProd X Y₁ + multisetProd X Y₂ := by
  ext p
  simp [mul_add]

theorem multisetProd_smul_left {A B : Type*} (k : ℕ) (X : A →₀ ℕ) (Y : B →₀ ℕ) :
    multisetProd (k • X) Y = k • multisetProd X Y := by
  ext p
  simp [mul_assoc]

theorem multisetProd_smul_right {A B : Type*} (k : ℕ) (X : A →₀ ℕ) (Y : B →₀ ℕ) :
    multisetProd X (k • Y) = k • multisetProd X Y := by
  ext p
  simp [mul_left_comm]

@[simp]
theorem multisetProd_single_single {A B : Type*} (a : A) (m : ℕ) (b : B) (n : ℕ) :
    multisetProd (Finsupp.single a m) (Finsupp.single b n) = Finsupp.single (a, b) (m * n) := by
  classical
  ext ⟨a', b'⟩
  by_cases ha : a = a' <;> by_cases hb : b = b'
  · subst ha; subst hb; simp
  · simp [ha, hb]
  · simp [ha]
  · simp [ha]

@[simp]
theorem multisetNorm_multisetProd {A B : Type*} (X : A →₀ ℕ) (Y : B →₀ ℕ) :
    multisetNorm (multisetProd X Y) = multisetNorm X * multisetNorm Y := by
  classical
  rw [multisetNorm, support_multisetProd, multisetNorm, multisetNorm,
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  rfl

/-- A monomial is a multiset with just one non-zero component, i.e., $n \cdot a \in \mathbb{N}[A]$
with $n > 0$ and $a \in A$.
Source: `entropy.tex`, lines 183–185. -/
def IsMonomial {A : Type*} (X : A →₀ ℕ) : Prop :=
  X.support.card = 1

lemma isMonomial_def {A : Type*} (X : A →₀ ℕ) :
    IsMonomial X = (X.support.card = 1) := by rfl

lemma isMonomial_iff_card_support {A : Type*} {X : A →₀ ℕ} :
    IsMonomial X ↔ X.support.card = 1 := by rfl

theorem isMonomial_iff_exists_single {A : Type*} {X : A →₀ ℕ} :
    IsMonomial X ↔ ∃ (a : A) (n : ℕ), 0 < n ∧ X = Finsupp.single a n := by
  classical
  rw [IsMonomial, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have hmem : a ∈ X.support := by rw [ha]; exact Finset.mem_singleton_self a
    refine ⟨a, X a, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem), ?_⟩
    ext b
    by_cases hb : b = a
    · subst hb; simp
    · have hnot : b ∉ X.support := by rw [ha]; simp [hb]
      rw [Finsupp.notMem_support_iff.mp hnot]
      simp [Ne.symm hb]
  · rintro ⟨a, n, hn, rfl⟩
    refine ⟨a, Finset.Subset.antisymm Finsupp.support_single_subset ?_⟩
    rw [Finset.singleton_subset_iff, Finsupp.mem_support_iff]
    simp [hn.ne']

@[simp]
lemma isMonomial_single {A : Type*} (a : A) {n : ℕ} (hn : 0 < n) :
    IsMonomial (Finsupp.single a n) :=
  isMonomial_iff_exists_single.mpr ⟨a, n, hn, rfl⟩

lemma IsMonomial.ne_zero {A : Type*} {X : A →₀ ℕ} (hX : IsMonomial X) : X ≠ 0 := by
  rcases isMonomial_iff_exists_single.mp hX with ⟨a, n, hn, rfl⟩
  exact Finsupp.single_ne_zero.mpr hn.ne'

lemma IsMonomial.multisetProd {A B : Type*} {X : A →₀ ℕ} {Y : B →₀ ℕ}
    (hX : IsMonomial X) (hY : IsMonomial Y) :
    IsMonomial (multisetProd X Y) := by
  rcases isMonomial_iff_exists_single.mp hX with ⟨a, m, hm, rfl⟩
  rcases isMonomial_iff_exists_single.mp hY with ⟨b, n, hn, rfl⟩
  rw [multisetProd_single_single]
  exact isMonomial_single (a, b) (Nat.mul_pos hm hn)

/-- The intersection $X \cap Y \in \mathbb{N}[A]$ of two multisets $X, Y \in \mathbb{N}[A]$,
defined componentwise by $(X \cap Y)_a = n_a m_a$.
Source: `entropy.tex`, lines 186–189. -/
noncomputable def multisetInter {A : Type*} (X Y : A →₀ ℕ) : A →₀ ℕ :=
  Finsupp.zipWith (· * ·) (by simp) X Y

@[simp]
lemma multisetInter_apply {A : Type*} (X Y : A →₀ ℕ) (a : A) :
    multisetInter X Y a = X a * Y a := by rfl

lemma multisetInter_comm {A : Type*} (X Y : A →₀ ℕ) :
    multisetInter X Y = multisetInter Y X := by
  ext a; simp [mul_comm]

/-- Two multisets $X$ and $Y$ are disjoint when $X \cap Y = 0$.
Source: `entropy.tex`, line 190. -/
def AreDisjoint {A : Type*} (X Y : A →₀ ℕ) : Prop :=
  multisetInter X Y = 0

lemma areDisjoint_def {A : Type*} (X Y : A →₀ ℕ) :
    AreDisjoint X Y = (multisetInter X Y = 0) := by rfl

@[simp]
theorem areDisjoint_iff_disjoint_support {A : Type*} {X Y : A →₀ ℕ} :
    AreDisjoint X Y ↔ Disjoint X.support Y.support := by
  rw [AreDisjoint, Finsupp.ext_iff, Finset.disjoint_iff_ne]
  constructor
  · intro h a ha b hb hab
    subst hab
    have hmul : X a * Y a = 0 := h a
    rcases mul_eq_zero.mp hmul with hX | hY
    · exact Finsupp.mem_support_iff.mp ha hX
    · exact Finsupp.mem_support_iff.mp hb hY
  · intro h a
    change X a * Y a = 0
    by_cases hX : X a = 0
    · simp [hX]
    by_cases hY : Y a = 0
    · simp [hY]
    exfalso
    exact h a (Finsupp.mem_support_iff.mpr hX) a (Finsupp.mem_support_iff.mpr hY) rfl

theorem AreDisjoint.symm {A : Type*} {X Y : A →₀ ℕ} (h : AreDisjoint X Y) :
    AreDisjoint Y X :=
  areDisjoint_iff_disjoint_support.mpr (areDisjoint_iff_disjoint_support.mp h).symm

lemma areDisjoint_zero_left {A : Type*} (Y : A →₀ ℕ) : AreDisjoint 0 Y := by
  simp

lemma areDisjoint_zero_right {A : Type*} (X : A →₀ ℕ) : AreDisjoint X 0 := by
  simp

lemma AreDisjoint.smul_left {A : Type*} (k : ℕ) {X Y : A →₀ ℕ} (h : AreDisjoint X Y) :
    AreDisjoint (k • X) Y := by
  rw [areDisjoint_iff_disjoint_support] at h ⊢
  exact Disjoint.mono_left Finsupp.support_smul h

lemma AreDisjoint.smul_right {A : Type*} (k : ℕ) {X Y : A →₀ ℕ} (h : AreDisjoint X Y) :
    AreDisjoint X (k • Y) :=
  (h.symm.smul_left k).symm

lemma AreDisjoint.multisetProd_right {A B : Type*} (X : A →₀ ℕ) {Y Z : B →₀ ℕ}
    (hYZ : AreDisjoint Y Z) :
    AreDisjoint (multisetProd X Y) (multisetProd X Z) := by
  classical
  rw [areDisjoint_iff_disjoint_support] at hYZ ⊢
  rw [support_multisetProd, support_multisetProd, Finset.disjoint_left]
  intro p hpY hpZ
  rw [Finset.mem_product] at hpY hpZ
  exact Finset.disjoint_left.mp hYZ hpY.2 hpZ.2

lemma AreDisjoint.multisetProd_left {A B : Type*} {X Y : A →₀ ℕ} (Z : B →₀ ℕ)
    (hXY : AreDisjoint X Y) :
    AreDisjoint (multisetProd X Z) (multisetProd Y Z) := by
  classical
  rw [areDisjoint_iff_disjoint_support] at hXY ⊢
  rw [support_multisetProd, support_multisetProd, Finset.disjoint_left]
  intro p hpX hpY
  rw [Finset.mem_product] at hpX hpY
  exact Finset.disjoint_left.mp hXY hpX.1 hpY.1

/-- Canonical embedding of a multiset $X \in \mathbb{N}[A]$ as an un-normalized real
distribution.
Source: `entropy.tex`, lines 147–156 and 192–198. -/
noncomputable def toRealDist {A : Type*} (X : A →₀ ℕ) : A →₀ ℝ :=
  X.mapRange (Nat.cast : ℕ → ℝ) Nat.cast_zero

@[simp]
lemma toRealDist_apply {A : Type*} (X : A →₀ ℕ) (a : A) :
    toRealDist X a = (X a : ℝ) := by rfl

@[simp]
lemma support_toRealDist {A : Type*} (X : A →₀ ℕ) :
    (toRealDist X).support = X.support := by
  ext a
  simp [Finsupp.mem_support_iff]

lemma isUnnormProb_toRealDist {A : Type*} (X : A →₀ ℕ) :
    IsUnnormProb (toRealDist X) :=
  isUnnormProb_iff.mpr (fun a => Nat.cast_nonneg (X a))

@[simp]
lemma distNorm_toRealDist {A : Type*} (X : A →₀ ℕ) :
    distNorm (toRealDist X) = (multisetNorm X : ℝ) := by
  simp [distNorm_def, multisetNorm]

@[simp]
lemma toRealDist_zero (A : Type*) : toRealDist (0 : A →₀ ℕ) = 0 := by
  ext a; simp

@[simp]
lemma toRealDist_add {A : Type*} (X Y : A →₀ ℕ) :
    toRealDist (X + Y) = toRealDist X + toRealDist Y := by
  ext a; simp

@[simp]
lemma toRealDist_smul {A : Type*} (k : ℕ) (X : A →₀ ℕ) :
    toRealDist (k • X) = (k : ℝ) • toRealDist X := by
  ext a; simp

@[simp]
lemma toRealDist_multisetProd {A B : Type*} (X : A →₀ ℕ) (Y : B →₀ ℕ) :
    toRealDist (multisetProd X Y) = distProd (toRealDist X) (toRealDist Y) := by
  ext p; simp

/-- The un-normalized entropy $w(X) := w(\{n_a\})$ of a multiset $X = \sum_{a \in A} n_a \cdot a$
(using the positive base-$2$ entropy matching Theorem 11, Theorem 16, and Section 5).
Source: `entropy.tex`, lines 192–198. -/
noncomputable def multisetEntropy {A : Type*} (X : A →₀ ℕ) : ℝ :=
  unnormEntropy (toRealDist X)

lemma multisetEntropy_def {A : Type*} (X : A →₀ ℕ) :
    multisetEntropy X = unnormEntropy (toRealDist X) := by rfl

/-- The signed un-normalized base-$2$ entropy of a multiset $X$, using the negative sign from
Section 1 lines 107–108.
Source: `entropy.tex`, lines 107–108 and 192–198. -/
noncomputable def multisetEntropySigned {A : Type*} (X : A →₀ ℕ) : ℝ :=
  unnormEntropySigned 2 (toRealDist X)

lemma multisetEntropySigned_def {A : Type*} (X : A →₀ ℕ) :
    multisetEntropySigned X = unnormEntropySigned 2 (toRealDist X) := by rfl

lemma multisetEntropy_eq_neg_signed {A : Type*} (X : A →₀ ℕ) :
    multisetEntropy X = -multisetEntropySigned X := by
  rw [multisetEntropy_def, unnormEntropy_def, multisetEntropySigned_def]
  exact unnormEntropyBase_eq_neg_signed 2 (toRealDist X)

lemma multisetEntropy_eq {A : Type*} (X : A →₀ ℕ) :
    multisetEntropy X =
      mulLogBase 2 (multisetNorm X : ℝ) - ∑ a ∈ X.support, mulLogBase 2 (X a : ℝ) := by
  simp [multisetEntropy, unnormEntropy_def, unnormEntropyBase_def]

@[simp]
lemma multisetEntropy_zero (A : Type*) : multisetEntropy (0 : A →₀ ℕ) = 0 := by
  simp [multisetEntropy]

@[simp]
lemma multisetEntropy_single {A : Type*} (a : A) (n : ℕ) :
    multisetEntropy (Finsupp.single a n) = 0 := by
  classical
  have h : toRealDist (Finsupp.single a n) = Finsupp.single a (n : ℝ) := by
    ext b
    by_cases hb : b = a
    · subst hb; simp
    · simp [Ne.symm hb]
  rw [multisetEntropy, h, unnormEntropy_single]

lemma IsMonomial.multisetEntropy_eq_zero {A : Type*} {X : A →₀ ℕ} (hX : IsMonomial X) :
    multisetEntropy X = 0 := by
  rcases isMonomial_iff_exists_single.mp hX with ⟨a, n, _, rfl⟩
  exact multisetEntropy_single a n

theorem multisetEntropy_smul {A : Type*} (k : ℕ) (X : A →₀ ℕ) :
    multisetEntropy (k • X) = (k : ℝ) * multisetEntropy X := by
  rw [multisetEntropy, multisetEntropy, toRealDist_smul, unnormEntropy_def, unnormEntropy_def,
    unnormEntropyBase_smul 2 (Nat.cast_nonneg k) (isUnnormProb_toRealDist X)]

theorem multisetEntropy_multisetProd {A B : Type*} (X : A →₀ ℕ) (Y : B →₀ ℕ) :
    multisetEntropy (multisetProd X Y) =
      (multisetNorm X : ℝ) * multisetEntropy Y + multisetEntropy X * (multisetNorm Y : ℝ) := by
  rw [multisetEntropy, multisetEntropy, multisetEntropy, toRealDist_multisetProd,
    unnormEntropy_def, unnormEntropy_def, unnormEntropy_def,
    unnormEntropyBase_distProd 2 (isUnnormProb_toRealDist X) (isUnnormProb_toRealDist Y),
    distNorm_toRealDist, distNorm_toRealDist]

theorem multisetEntropy_add_of_disjoint {A : Type*} {X Y : A →₀ ℕ}
    (hXY : AreDisjoint X Y) :
    multisetEntropy (X + Y) =
      (mulLogBase 2 ((multisetNorm X : ℝ) + (multisetNorm Y : ℝ)) -
        (mulLogBase 2 (multisetNorm X : ℝ) + mulLogBase 2 (multisetNorm Y : ℝ))) +
      (multisetEntropy X + multisetEntropy Y) := by
  have hdisj : Disjoint (toRealDist X).support (toRealDist Y).support := by
    rw [support_toRealDist, support_toRealDist]
    exact areDisjoint_iff_disjoint_support.mp hXY
  have h := unnormEntropyBase_add_of_disjoint 2 hdisj
  simpa [multisetEntropy, unnormEntropy_def] using h

end Papers.arxiv_2107_11208
