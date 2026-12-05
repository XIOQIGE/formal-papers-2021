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

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finsupp.Basic

/-!
# Section 1: Un-normalized Probability Distributions and Entropy

This module formalizes Section 1 ("Entropy is...") of Simon Burton, *Entropy, Derivation
Operators and Huffman Trees* (`arXiv:2107.11208v1`).

## Main definitions

* `Papers.arxiv_2107_11208.logBase` and `mulLogBase`: base-$q$ logarithm $\log_q(a)$ and
  $f_q(a) = a \log_q a$ with $0 \log_q 0 = 0$.
* `Papers.arxiv_2107_11208.IsUnnormProb`: predicate that a finitely supported real vector
  `x : A →₀ ℝ` has non-negative components.
* `Papers.arxiv_2107_11208.distNorm`: the norm $|x| = \sum_a x_a$ of `x : A →₀ ℝ`.
* `Papers.arxiv_2107_11208.distProd`: the tensor/Kronecker product $xy \in \mathbb{R}[A \times B]$
  of two un-normalized distributions.
* `Papers.arxiv_2107_11208.unnormEntropySigned`: the negative un-normalized base-$q$ entropy
  $\sum_i x_i \log_q x_i - (\sum_i x_i) \log_q (\sum_i x_i)$ written in Section 1.
* `Papers.arxiv_2107_11208.unnormEntropyBase` and `unnormEntropy`: the non-negative
  un-normalized base-$q$ (and base-$2$) entropy
  $(\sum_i x_i) \log_q (\sum_i x_i) - \sum_i x_i \log_q x_i$ used in Theorem 11, Theorem 16,
  and Section 5.

## Main results

* `Papers.arxiv_2107_11208.unnormEntropyBase_flattenDist` and
  `unnormEntropySigned_flattenDist`: Equation (1) (grouping / recursivity).
* `Papers.arxiv_2107_11208.unnormEntropyBase_smul` and `unnormEntropySigned_smul`:
  Equation (2) (1-homogeneity).
* `Papers.arxiv_2107_11208.unnormEntropyBase_distProd` and `unnormEntropySigned_distProd`:
  Equation (3) (derivation property $w(xy) = |x| w(y) + w(x) |y|$).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11208

/-! ## Section 1: Un-normalized probability distributions and derivation property -/

/-- Base-$q$ logarithm $\log_q(a) = \ln(a) / \ln(q)$, matching `Real.logb`.
Source: `entropy.tex`, lines 107–111. -/
noncomputable def logBase (q a : ℝ) : ℝ :=
  Real.logb q a

lemma logBase_def (q a : ℝ) : logBase q a = Real.logb q a := by rfl

@[simp]
lemma logBase_zero (q : ℝ) : logBase q 0 = 0 := by
  simp [logBase]

@[simp]
lemma logBase_one (q : ℝ) : logBase q 1 = 0 := by
  simp [logBase]

/-- The function $f_q(a) = a \log_q a$ with $f_q(0) = 0$.
Source: `entropy.tex`, lines 107–110 and 134–135. -/
noncomputable def mulLogBase (q a : ℝ) : ℝ :=
  a * logBase q a

lemma mulLogBase_def (q a : ℝ) : mulLogBase q a = a * logBase q a := by rfl

@[simp]
lemma mulLogBase_zero (q : ℝ) : mulLogBase q 0 = 0 := by
  simp [mulLogBase]

@[simp]
lemma mulLogBase_one (q : ℝ) : mulLogBase q 1 = 0 := by
  simp [mulLogBase]

/-- The Leibniz derivation identity $f(ab) = f(a)b + a f(b)$ for $f(a) = a \log_q a$ on
$a, b \ge 0$.
Source: `entropy.tex`, lines 134–135. -/
theorem mulLogBase_mul (q : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mulLogBase q (a * b) = mulLogBase q a * b + a * mulLogBase q b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp
  simp only [mulLogBase, logBase, Real.logb]
  rw [Real.log_mul ha'.ne' hb'.ne']
  ring

/-- An un-normalized probability distribution over $A$ is a finitely supported real vector with
non-negative entries.
Source: `entropy.tex`, lines 80–84. -/
def IsUnnormProb {A : Type*} (x : A →₀ ℝ) : Prop :=
  ∀ a : A, 0 ≤ x a

lemma isUnnormProb_def {A : Type*} (x : A →₀ ℝ) :
    IsUnnormProb x = (∀ a : A, 0 ≤ x a) := by rfl

@[simp]
lemma isUnnormProb_iff {A : Type*} {x : A →₀ ℝ} :
    IsUnnormProb x ↔ ∀ a : A, 0 ≤ x a := by rfl

lemma isUnnormProb_zero (A : Type*) : IsUnnormProb (0 : A →₀ ℝ) :=
  fun _ => le_refl 0

lemma IsUnnormProb.add {A : Type*} {x y : A →₀ ℝ} (hx : IsUnnormProb x) (hy : IsUnnormProb y) :
    IsUnnormProb (x + y) :=
  fun a => add_nonneg (hx a) (hy a)

lemma IsUnnormProb.smul {A : Type*} {c : ℝ} {x : A →₀ ℝ} (hc : 0 ≤ c) (hx : IsUnnormProb x) :
    IsUnnormProb (c • x) :=
  fun a => mul_nonneg hc (hx a)

/-- The norm $|x| = \sum_i x_i$ of an un-normalized probability distribution $x$.
Source: `entropy.tex`, lines 85–89. -/
noncomputable def distNorm {A : Type*} (x : A →₀ ℝ) : ℝ :=
  ∑ a ∈ x.support, x a

lemma distNorm_def {A : Type*} (x : A →₀ ℝ) :
    distNorm x = ∑ a ∈ x.support, x a := by rfl

@[simp]
lemma distNorm_zero (A : Type*) : distNorm (0 : A →₀ ℝ) = 0 := by
  simp [distNorm]

lemma distNorm_eq_sum_of_subset {A : Type*} (x : A →₀ ℝ) {s : Finset A} (hs : x.support ⊆ s) :
    distNorm x = ∑ a ∈ s, x a := by
  rw [distNorm]
  exact Finset.sum_subset hs (fun a _ ha => Finsupp.notMem_support_iff.mp ha)

@[simp]
lemma distNorm_single {A : Type*} (a : A) (v : ℝ) :
    distNorm (Finsupp.single a v) = v := by
  classical
  rw [distNorm_eq_sum_of_subset (Finsupp.single a v) Finsupp.support_single_subset]
  simp

lemma distNorm_nonneg {A : Type*} {x : A →₀ ℝ} (hx : IsUnnormProb x) :
    0 ≤ distNorm x :=
  Finset.sum_nonneg (fun a _ => hx a)

lemma distNorm_add {A : Type*} (x y : A →₀ ℝ) :
    distNorm (x + y) = distNorm x + distNorm y := by
  classical
  rw [distNorm_eq_sum_of_subset (x + y) Finsupp.support_add,
    distNorm_eq_sum_of_subset x Finset.subset_union_left,
    distNorm_eq_sum_of_subset y Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  rfl

lemma distNorm_smul {A : Type*} (c : ℝ) (x : A →₀ ℝ) :
    distNorm (c • x) = c * distNorm x := by
  rw [distNorm_eq_sum_of_subset (c • x) Finsupp.support_smul, distNorm, Finset.mul_sum]
  rfl

/-- The product $xy$ of two un-normalized probability distributions $x$ and $y$, defined on
$A \times B$ by $(xy)_{a,b} = x_a y_b$.
Source: `entropy.tex`, lines 123–129. -/
noncomputable def distProd {A B : Type*} (x : A →₀ ℝ) (y : B →₀ ℝ) : (A × B) →₀ ℝ := by
  classical
  exact Finsupp.onFinset (x.support ×ˢ y.support) (fun p => x p.1 * y p.2) (by
    intro p hp
    rw [Finset.mem_product]
    exact ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hp),
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hp)⟩)

@[simp]
lemma distProd_apply {A B : Type*} (x : A →₀ ℝ) (y : B →₀ ℝ) (p : A × B) :
    distProd x y p = x p.1 * y p.2 := by rfl

lemma support_distProd_subset {A B : Type*} (x : A →₀ ℝ) (y : B →₀ ℝ) :
    (distProd x y).support ⊆ x.support ×ˢ y.support := by
  intro p hp
  rw [Finsupp.mem_support_iff, distProd_apply] at hp
  rw [Finset.mem_product, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  exact ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩

lemma IsUnnormProb.distProd {A B : Type*} {x : A →₀ ℝ} {y : B →₀ ℝ}
    (hx : IsUnnormProb x) (hy : IsUnnormProb y) :
    IsUnnormProb (distProd x y) :=
  fun p => mul_nonneg (hx p.1) (hy p.2)

@[simp]
theorem distNorm_distProd {A B : Type*} (x : A →₀ ℝ) (y : B →₀ ℝ) :
    distNorm (distProd x y) = distNorm x * distNorm y := by
  rw [distNorm_eq_sum_of_subset (distProd x y) (support_distProd_subset x y),
    distNorm, distNorm, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  rfl

/-- The signed un-normalized base-$q$ entropy written in Section 1:
$w_{\mathrm{signed}, q}(x) = \sum_i x_i \log_q x_i - (\sum_i x_i) \log_q (\sum_i x_i)$.
Source: `entropy.tex`, lines 107–109. -/
noncomputable def unnormEntropySigned {A : Type*} (q : ℝ) (x : A →₀ ℝ) : ℝ :=
  (∑ a ∈ x.support, mulLogBase q (x a)) - mulLogBase q (distNorm x)

lemma unnormEntropySigned_def {A : Type*} (q : ℝ) (x : A →₀ ℝ) :
    unnormEntropySigned q x =
      (∑ a ∈ x.support, mulLogBase q (x a)) - mulLogBase q (distNorm x) := by rfl

/-- The non-negative un-normalized base-$q$ entropy
$w_q(x) = (\sum_i x_i) \log_q (\sum_i x_i) - \sum_i x_i \log_q x_i = -w_{\mathrm{signed}, q}(x)$,
which matches the positive sign convention of Theorem 11, Theorem 16, and Section 5.
Source: `entropy.tex`, lines 107–121, 424, 539, 597. -/
noncomputable def unnormEntropyBase {A : Type*} (q : ℝ) (x : A →₀ ℝ) : ℝ :=
  mulLogBase q (distNorm x) - ∑ a ∈ x.support, mulLogBase q (x a)

lemma unnormEntropyBase_def {A : Type*} (q : ℝ) (x : A →₀ ℝ) :
    unnormEntropyBase q x =
      mulLogBase q (distNorm x) - ∑ a ∈ x.support, mulLogBase q (x a) := by rfl

/-- The base-$2$ un-normalized entropy $w(x) = |x| \log_2 |x| - \sum_i x_i \log_2 x_i$.
Source: `entropy.tex`, lines 107–111, 194–198, 424, 539. -/
noncomputable def unnormEntropy {A : Type*} (x : A →₀ ℝ) : ℝ :=
  unnormEntropyBase 2 x

lemma unnormEntropy_def {A : Type*} (x : A →₀ ℝ) :
    unnormEntropy x = unnormEntropyBase 2 x := by rfl

lemma unnormEntropyBase_eq_neg_signed {A : Type*} (q : ℝ) (x : A →₀ ℝ) :
    unnormEntropyBase q x = -unnormEntropySigned q x := by
  simp [unnormEntropyBase, unnormEntropySigned]

@[simp]
lemma unnormEntropySigned_zero {A : Type*} (q : ℝ) :
    unnormEntropySigned q (0 : A →₀ ℝ) = 0 := by
  simp [unnormEntropySigned]

@[simp]
lemma unnormEntropyBase_zero {A : Type*} (q : ℝ) :
    unnormEntropyBase q (0 : A →₀ ℝ) = 0 := by
  simp [unnormEntropyBase]

@[simp]
lemma unnormEntropy_zero (A : Type*) :
    unnormEntropy (0 : A →₀ ℝ) = 0 := by
  simp [unnormEntropy]

lemma sum_mulLogBase_eq_of_subset {A : Type*} (q : ℝ) (x : A →₀ ℝ) {s : Finset A}
    (hs : x.support ⊆ s) :
    ∑ a ∈ x.support, mulLogBase q (x a) = ∑ a ∈ s, mulLogBase q (x a) := by
  refine Finset.sum_subset hs (fun a _ ha => ?_)
  rw [Finsupp.notMem_support_iff.mp ha, mulLogBase_zero]

@[simp]
lemma unnormEntropyBase_single {A : Type*} (q : ℝ) (a : A) (v : ℝ) :
    unnormEntropyBase q (Finsupp.single a v) = 0 := by
  classical
  rw [unnormEntropyBase,
    sum_mulLogBase_eq_of_subset q (Finsupp.single a v) Finsupp.support_single_subset]
  simp

@[simp]
lemma unnormEntropy_single {A : Type*} (a : A) (v : ℝ) :
    unnormEntropy (Finsupp.single a v) = 0 :=
  unnormEntropyBase_single 2 a v

/-- When $\sum_i x_i = 1$, $-w_{\mathrm{signed}, q}(x) = -\sum_i x_i \log_q x_i = h_q(x)$.
Source: `entropy.tex`, lines 116–121. -/
theorem neg_unnormEntropySigned_of_distNorm_eq_one {A : Type*} (q : ℝ) {x : A →₀ ℝ}
    (h1 : distNorm x = 1) :
    -unnormEntropySigned q x = -∑ a ∈ x.support, x a * logBase q (x a) := by
  simp [unnormEntropySigned, h1, mulLogBase]

/-- Equation (2) (1-homogeneity): $w(c x_1, \dots, c x_n) = c w(x_1, \dots, x_n)$ for
$c \ge 0$ and $x_i \ge 0$.
Source: `entropy.tex`, lines 101–104 (Eq. 2). -/
theorem unnormEntropyBase_smul {A : Type*} (q : ℝ) {c : ℝ} (hc : 0 ≤ c) {x : A →₀ ℝ}
    (hx : IsUnnormProb x) :
    unnormEntropyBase q (c • x) = c * unnormEntropyBase q x := by
  rw [unnormEntropyBase, distNorm_smul,
    sum_mulLogBase_eq_of_subset q (c • x) Finsupp.support_smul,
    mulLogBase_mul q hc (distNorm_nonneg hx)]
  have hsum : ∑ a ∈ x.support, mulLogBase q (c * x a) =
      mulLogBase q c * distNorm x + c * ∑ a ∈ x.support, mulLogBase q (x a) := by
    trans ∑ a ∈ x.support, (mulLogBase q c * x a + c * mulLogBase q (x a))
    · refine Finset.sum_congr rfl (fun a _ => mulLogBase_mul q hc (hx a))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, distNorm]
  change mulLogBase q c * distNorm x + c * mulLogBase q (distNorm x) -
      ∑ a ∈ x.support, mulLogBase q (c * x a) = c * unnormEntropyBase q x
  rw [hsum, unnormEntropyBase]
  ring

/-- Equation (2) for the signed Section 1 formula `unnormEntropySigned`.
Source: `entropy.tex`, lines 101–104 (Eq. 2). -/
theorem unnormEntropySigned_smul {A : Type*} (q : ℝ) {c : ℝ} (hc : 0 ≤ c) {x : A →₀ ℝ}
    (hx : IsUnnormProb x) :
    unnormEntropySigned q (c • x) = c * unnormEntropySigned q x := by
  have h := unnormEntropyBase_smul q hc hx
  rw [unnormEntropyBase_eq_neg_signed, unnormEntropyBase_eq_neg_signed] at h
  linarith

/-- Disjoint-support grouping step for Equation (1): for distributions $x, y$ with disjoint
supports, $w(x + y) = w(|x|, |y|) + w(x) + w(y)$.
Source: `entropy.tex`, lines 93–99 (Eq. 1). -/
theorem unnormEntropyBase_add_of_disjoint {A : Type*} (q : ℝ) {x y : A →₀ ℝ}
    (hxy : Disjoint x.support y.support) :
    unnormEntropyBase q (x + y) =
      (mulLogBase q (distNorm x + distNorm y) -
        (mulLogBase q (distNorm x) + mulLogBase q (distNorm y))) +
      (unnormEntropyBase q x + unnormEntropyBase q y) := by
  classical
  rw [unnormEntropyBase, distNorm_add,
    sum_mulLogBase_eq_of_subset q (x + y) Finsupp.support_add,
    Finset.sum_union hxy]
  have hx : ∑ a ∈ x.support, mulLogBase q (x a + y a) =
      ∑ a ∈ x.support, mulLogBase q (x a) := by
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have hya : y a = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hxy ha)
    simp [hya]
  have hy : ∑ a ∈ y.support, mulLogBase q (x a + y a) =
      ∑ a ∈ y.support, mulLogBase q (y a) := by
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have hxa : x a = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hxy ha)
    simp [hxa]
  change mulLogBase q (distNorm x + distNorm y) -
      (∑ a ∈ x.support, mulLogBase q (x a + y a) +
        ∑ a ∈ y.support, mulLogBase q (x a + y a)) = _
  rw [hx, hy, unnormEntropyBase, unnormEntropyBase]
  ring

private def pairLeftEmb {I J : Type*} (i : I) : J ↪ I × J :=
  ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Block-flattening distribution $(x_{11}, \dots, x_{n k_n})$ on $I \times J$ for a family
of distributions $x_i : J \to_0 \mathbb{R}$ indexed by a finite set $s \subseteq I$.
Source: `entropy.tex`, lines 93–99 (Eq. 1). -/
noncomputable def flattenDist {I J : Type*} (s : Finset I) (x : I → (J →₀ ℝ)) :
    (I × J) →₀ ℝ := by
  classical
  exact Finsupp.onFinset (s.biUnion fun i => (x i).support.map (pairLeftEmb i))
    (fun p => if p.1 ∈ s then x p.1 p.2 else 0)
    (by
      intro p hp
      split_ifs at hp with hps
      · rw [Finset.mem_biUnion]
        exact ⟨p.1, hps, Finset.mem_map.mpr ⟨p.2, Finsupp.mem_support_iff.mpr hp, rfl⟩⟩
      · exact False.elim (hp rfl))

/-- Coarse-grained distribution $(\sum_{j=1}^{k_1} x_{1j}, \dots, \sum_{j=1}^{k_n} x_{nj})$
recording the norm of each block $x_i$ for $i \in s$.
Source: `entropy.tex`, lines 96–97 (Eq. 1). -/
noncomputable def blockNormDist {I J : Type*} (s : Finset I) (x : I → (J →₀ ℝ)) :
    I →₀ ℝ := by
  classical
  exact Finsupp.onFinset s
    (fun i => if i ∈ s then distNorm (x i) else 0)
    (by
      intro i hi
      split_ifs at hi with his
      · exact his
      · exact False.elim (hi rfl))

/-- Equation (1) (recursivity / grouping property):
$w(x_{11}, \dots, x_{n k_n}) = w(\sum_j x_{1j}, \dots, \sum_j x_{nj})
  + \sum_{i=1}^n w(x_{i1}, \dots, x_{i k_i})$.
Source: `entropy.tex`, lines 93–99 (Eq. 1). -/
theorem unnormEntropyBase_flattenDist {I J : Type*} (q : ℝ) (s : Finset I)
    (x : I → (J →₀ ℝ)) :
    unnormEntropyBase q (flattenDist s x) =
      unnormEntropyBase q (blockNormDist s x) +
        ∑ i ∈ s, unnormEntropyBase q (x i) := by
  classical
  let U : Finset (I × J) := s.biUnion fun i => (x i).support.map (pairLeftEmb i)
  have hsubFlat : (flattenDist s x).support ⊆ U := by
    intro p hp
    rw [Finsupp.mem_support_iff] at hp
    change (if p.1 ∈ s then x p.1 p.2 else 0) ≠ 0 at hp
    split_ifs at hp with hps
    · rw [Finset.mem_biUnion]
      exact ⟨p.1, hps, Finset.mem_map.mpr ⟨p.2, Finsupp.mem_support_iff.mpr hp, rfl⟩⟩
    · exact False.elim (hp rfl)
  have hsubBlock : (blockNormDist s x).support ⊆ s := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    change (if i ∈ s then distNorm (x i) else 0) ≠ 0 at hi
    split_ifs at hi with his
    · exact his
    · exact False.elim (hi rfl)
  have hDisj : (s : Set I).PairwiseDisjoint (fun i => (x i).support.map (pairLeftEmb i)) := by
    intro i₁ _ i₂ _ hne
    change Disjoint ((x i₁).support.map (pairLeftEmb i₁)) ((x i₂).support.map (pairLeftEmb i₂))
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rcases Finset.mem_map.mp ha₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_map.mp ha₂ with ⟨j₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  have hNormFlat : distNorm (flattenDist s x) = ∑ i ∈ s, distNorm (x i) := by
    rw [distNorm_eq_sum_of_subset _ hsubFlat, Finset.sum_biUnion hDisj]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change (if i ∈ s then x i j else 0) = x i j
    simp [hi]
  have hNormBlock : distNorm (blockNormDist s x) = ∑ i ∈ s, distNorm (x i) := by
    rw [distNorm_eq_sum_of_subset _ hsubBlock]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    change (if i ∈ s then distNorm (x i) else 0) = distNorm (x i)
    simp [hi]
  have hSumFlat : ∑ p ∈ (flattenDist s x).support, mulLogBase q (flattenDist s x p) =
      ∑ i ∈ s, ∑ j ∈ (x i).support, mulLogBase q (x i j) := by
    rw [sum_mulLogBase_eq_of_subset q _ hsubFlat, Finset.sum_biUnion hDisj]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change mulLogBase q (if i ∈ s then x i j else 0) = mulLogBase q (x i j)
    simp [hi]
  have hSumBlock : ∑ i ∈ (blockNormDist s x).support, mulLogBase q (blockNormDist s x i) =
      ∑ i ∈ s, mulLogBase q (distNorm (x i)) := by
    rw [sum_mulLogBase_eq_of_subset q _ hsubBlock]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    change mulLogBase q (if i ∈ s then distNorm (x i) else 0) = mulLogBase q (distNorm (x i))
    simp [hi]
  simp only [unnormEntropyBase, hNormFlat, hNormBlock, hSumFlat, hSumBlock, Finset.sum_sub_distrib]
  ring

/-- Equation (1) for the signed Section 1 formula `unnormEntropySigned`.
Source: `entropy.tex`, lines 93–99 (Eq. 1). -/
theorem unnormEntropySigned_flattenDist {I J : Type*} (q : ℝ) (s : Finset I)
    (x : I → (J →₀ ℝ)) :
    unnormEntropySigned q (flattenDist s x) =
      unnormEntropySigned q (blockNormDist s x) +
        ∑ i ∈ s, unnormEntropySigned q (x i) := by
  have h := unnormEntropyBase_flattenDist q s x
  have hsum : ∑ i ∈ s, unnormEntropyBase q (x i) = -∑ i ∈ s, unnormEntropySigned q (x i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => unnormEntropyBase_eq_neg_signed q (x i))
  rw [unnormEntropyBase_eq_neg_signed, unnormEntropyBase_eq_neg_signed, hsum] at h
  linarith

/-- Equation (3) (derivation property of un-normalized entropy):
$w(xy) = |x| w(y) + w(x) |y|$ for un-normalized distributions $x$ and $y$.
Source: `entropy.tex`, lines 130–136 (Eq. 3). -/
theorem unnormEntropyBase_distProd {A B : Type*} (q : ℝ) {x : A →₀ ℝ} {y : B →₀ ℝ}
    (hx : IsUnnormProb x) (hy : IsUnnormProb y) :
    unnormEntropyBase q (distProd x y) =
      distNorm x * unnormEntropyBase q y + unnormEntropyBase q x * distNorm y := by
  rw [unnormEntropyBase, distNorm_distProd,
    mulLogBase_mul q (distNorm_nonneg hx) (distNorm_nonneg hy),
    sum_mulLogBase_eq_of_subset q (distProd x y) (support_distProd_subset x y),
    Finset.sum_product]
  have hprod : ∑ a ∈ x.support, ∑ b ∈ y.support, mulLogBase q (x a * y b) =
      (∑ a ∈ x.support, mulLogBase q (x a)) * distNorm y +
      distNorm x * (∑ b ∈ y.support, mulLogBase q (y b)) := by
    trans ∑ a ∈ x.support,
        (mulLogBase q (x a) * distNorm y + x a * ∑ b ∈ y.support, mulLogBase q (y b))
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      trans ∑ b ∈ y.support, (mulLogBase q (x a) * y b + x a * mulLogBase q (y b))
      · refine Finset.sum_congr rfl (fun b _ => mulLogBase_mul q (hx a) (hy b))
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, distNorm]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      simp only [distNorm]
  change (mulLogBase q (distNorm x) * distNorm y + distNorm x * mulLogBase q (distNorm y)) -
      ∑ a ∈ x.support, ∑ b ∈ y.support, mulLogBase q (x a * y b) = _
  rw [hprod, unnormEntropyBase, unnormEntropyBase]
  ring

/-- Equation (3) for the signed Section 1 formula `unnormEntropySigned`:
$w_{\mathrm{signed}}(xy) = |x| w_{\mathrm{signed}}(y) + w_{\mathrm{signed}}(x) |y|$.
Source: `entropy.tex`, lines 130–136 (Eq. 3). -/
theorem unnormEntropySigned_distProd {A B : Type*} (q : ℝ) {x : A →₀ ℝ} {y : B →₀ ℝ}
    (hx : IsUnnormProb x) (hy : IsUnnormProb y) :
    unnormEntropySigned q (distProd x y) =
      distNorm x * unnormEntropySigned q y + unnormEntropySigned q x * distNorm y := by
  have h := unnormEntropyBase_distProd q hx hy
  rw [unnormEntropyBase_eq_neg_signed, unnormEntropyBase_eq_neg_signed,
    unnormEntropyBase_eq_neg_signed] at h
  linarith

end Papers.arxiv_2107_11208
