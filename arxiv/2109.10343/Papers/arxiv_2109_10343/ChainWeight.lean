module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Kumar Mukherjee and Sanjay Mukherjee,
   "Generalized Larcombe-Fenessey invariants of matrix powers", arXiv:2109.10343,
   https://arxiv.org/abs/2109.10343 (DOI 10.1080/03081087.2022.2036087). Original paper copyright
   (c) 2021 Sajal Kumar Mukherjee and Sanjay Mukherjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2109_10343.SimplicialChainDefs

/-!
# Chain Weights, Sign-Invariance, and Weighted Simplex Sequences

Formalization of simplicial chain weights, sign-invariance under linear combinations, and weighted
simplex sequences on abstract simplicial complexes over commutative semirings and integral domains.

## Main declarations

* `Papers.arxiv_2109_10343.chainWeight`: the multiplicative weight `W(c)` of an integral
  `q`-chain with respect to a weight function on `SignedCell K q`.
* `Papers.arxiv_2109_10343.chainWeight_sum_smul_mul_eq`,
  `Papers.arxiv_2109_10343.chainWeight_sum_smul_eq_neg`,
  `Papers.arxiv_2109_10343.chainWeight_eq_neg_of_mem_span`: the cross-multiplication identity and
  sign-invariance of `chainWeight` under `ℤ`-linear combinations and submodule spans.
* `Papers.arxiv_2109_10343.negSeq`, `Papers.arxiv_2109_10343.seqToChain`,
  `Papers.arxiv_2109_10343.seqChainWeight`,
  `Papers.arxiv_2109_10343.chainWeight_mul_seqChainWeight_neg`,
  `Papers.arxiv_2109_10343.seqChainWeight_eq_neg`,
  `Papers.arxiv_2109_10343.seqChainWeight_eq_neg_of_seqToChain_eq_zero`: weighted simplex
  sequences, their associated chains and sequence weights, and invariance of `seqChainWeight` under
  sequence negation when the underlying chain is weight-symmetric or zero.

## Source correspondence

* `main.tex` (`arXiv:2109.10343`):
  - Section 3 (lines 128–160), `\label{eq:3.2}`, `\label{eq:3.3}`: `chainWeight`,
    `chainWeight_sum_smul_mul_eq`, `chainWeight_sum_smul_eq_neg`, `chainWeight_eq_neg_of_mem_span`,
    `negSeq`, `seqToChain`, `seqChainWeight`, `chainWeight_mul_seqChainWeight_neg`,
    `seqChainWeight_eq_neg`, `seqChainWeight_eq_neg_of_seqToChain_eq_zero`.
-/

namespace Papers.arxiv_2109_10343

open AbstractSimplicialComplex TauCeti

public section

/-! ### Chain weight -/

section ChainWeight

variable {ι R : Type*} {K : AbstractSimplicialComplex ι} {q : ℕ}

section CommSemiring

variable [CommSemiring R]

/-- The weight `W(c)` of an integral `q`-chain `c` relative to a weight function `f` on signed
`q`-cells: the product over `σ ∈ c.support` of `f ⟨σ, sgn (c σ)⟩ ^ |c σ|`. -/
noncomputable def chainWeight (f : SignedCell K q → R)
    (c : OrderedSimplicialChain K ℤ q) : R :=
  ∏ σ ∈ c.support, f ⟨σ, if 0 < c σ then 1 else -1⟩ ^ (c σ).natAbs

/-- Definitional formula for `chainWeight`. -/
theorem chainWeight_def (f : SignedCell K q → R) (c : OrderedSimplicialChain K ℤ q) :
    chainWeight f c =
      ∏ σ ∈ c.support, f ⟨σ, if 0 < c σ then 1 else -1⟩ ^ (c σ).natAbs := by
  rfl

/-- The weight of the zero `q`-chain is `1`. -/
@[simp, grind =]
theorem chainWeight_zero (f : SignedCell K q → R) :
    chainWeight f (0 : OrderedSimplicialChain K ℤ q) = 1 := by
  simp [chainWeight]

/-- Expansion of `chainWeight f c` over any finite set `S` containing `c.support` into positive and
negative orientation powers. -/
theorem chainWeight_eq_prod_pos_neg (f : SignedCell K q → R)
    {c : OrderedSimplicialChain K ℤ q} {S : Finset (RealizationCell K q)}
    (hS : c.support ⊆ S) :
    chainWeight f c =
      ∏ σ ∈ S, f ⟨σ, 1⟩ ^ (c σ).toNat * f ⟨σ, -1⟩ ^ (-c σ).toNat := by
  classical
  rw [chainWeight_def]
  have hsub :
      ∏ σ ∈ S, f ⟨σ, 1⟩ ^ (c σ).toNat * f ⟨σ, -1⟩ ^ (-c σ).toNat =
        ∏ σ ∈ c.support, f ⟨σ, 1⟩ ^ (c σ).toNat * f ⟨σ, -1⟩ ^ (-c σ).toNat := by
    refine (Finset.prod_subset hS fun σ _ hσsupp ↦ ?_).symm
    have hc0 : c σ = 0 := Finsupp.notMem_support_iff.mp hσsupp
    simp [hc0]
  rw [hsub]
  refine Finset.prod_congr rfl fun σ hσ ↦ ?_
  have hcne : c σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
  rcases lt_or_gt_of_ne hcne with hlt | hgt
  · have h1 : (c σ).toNat = 0 := Int.toNat_of_nonpos hlt.le
    have h2 : (-c σ).toNat = (c σ).natAbs := by omega
    simp [hlt.not_gt, h1, h2]
  · have h1 : (c σ).toNat = (c σ).natAbs := by omega
    have h2 : (-c σ).toNat = 0 := Int.toNat_of_nonpos (by omega)
    simp [hgt, h1, h2]

/-- Expansion of `chainWeight f (-c)` over any finite set `S` containing `c.support`. -/
theorem chainWeight_neg_eq_prod_pos_neg (f : SignedCell K q → R)
    {c : OrderedSimplicialChain K ℤ q} {S : Finset (RealizationCell K q)}
    (hS : c.support ⊆ S) :
    chainWeight f (-c) =
      ∏ σ ∈ S, f ⟨σ, 1⟩ ^ (-c σ).toNat * f ⟨σ, -1⟩ ^ (c σ).toNat := by
  have hS' : (-c).support ⊆ S := by simpa [Finsupp.support_neg] using hS
  simpa using chainWeight_eq_prod_pos_neg f (c := -c) hS'

/-- The weight of a nonnegatively weighted single cell `Finsupp.single σ a` (`0 ≤ a`) is
`f ⟨σ, 1⟩ ^ a.natAbs`. -/
theorem chainWeight_single_pos (f : SignedCell K q → R) (σ : RealizationCell K q)
    {a : ℤ} (ha : 0 ≤ a) :
    chainWeight f (Finsupp.single σ a) = f ⟨σ, 1⟩ ^ a.natAbs := by
  classical
  have hsupp : (Finsupp.single σ a).support ⊆ {σ} := Finsupp.support_single_subset
  rw [chainWeight_eq_prod_pos_neg f hsupp, Finset.prod_singleton, Finsupp.single_eq_same]
  have h1 : a.toNat = a.natAbs := by omega
  have h2 : (-a).toNat = 0 := Int.toNat_of_nonpos (by omega)
  simp [h1, h2]

/-- The weight of a nonpositively weighted single cell `Finsupp.single σ a` (`a ≤ 0`) is
`f ⟨σ, -1⟩ ^ a.natAbs`. -/
theorem chainWeight_single_neg (f : SignedCell K q → R) (σ : RealizationCell K q)
    {a : ℤ} (ha : a ≤ 0) :
    chainWeight f (Finsupp.single σ a) = f ⟨σ, -1⟩ ^ a.natAbs := by
  classical
  have hsupp : (Finsupp.single σ a).support ⊆ {σ} := Finsupp.support_single_subset
  rw [chainWeight_eq_prod_pos_neg f hsupp, Finset.prod_singleton, Finsupp.single_eq_same]
  have h1 : a.toNat = 0 := Int.toNat_of_nonpos ha
  have h2 : (-a).toNat = a.natAbs := by omega
  simp [h1, h2]

/-- The chain weight of a signed `q`-cell's chain `s.toChain` is `f s`. -/
@[simp, grind =]
theorem chainWeight_signedCell_toChain (f : SignedCell K q → R) (s : SignedCell K q) :
    chainWeight f s.toChain = f s := by
  rcases s with ⟨cell, sign⟩
  rw [SignedCell.toChain_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  rcases Int.units_eq_one_or sign with h | h
  · subst h
    rw [Units.val_one, chainWeight_single_pos f cell (by decide)]
    simp
  · subst h
    rw [Units.val_neg, Units.val_one, chainWeight_single_neg f cell (by decide)]
    simp

/-- The chain weight of `-s.toChain` is `f (-s)`. -/
theorem chainWeight_neg_signedCell_toChain (f : SignedCell K q → R) (s : SignedCell K q) :
    chainWeight f (-s.toChain) = f (-s) := by
  rw [← SignedCell.toChain_neg, chainWeight_signedCell_toChain]

/-- Scaling an integral chain by `a : ℤ` raises the unit-sign-scaled chain weight to the power
`a.natAbs`. -/
theorem chainWeight_smul_eq_pow (f : SignedCell K q → R) (a : ℤ)
    (c : OrderedSimplicialChain K ℤ q) :
    chainWeight f (a • c) =
      chainWeight f ((if 0 < a then (1 : ℤ) else -1) • c) ^ a.natAbs := by
  classical
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have ha_ne : a ≠ 0 := ha.ne
    have hsupp : (a • c).support = c.support := Finsupp.support_smul_eq ha_ne
    have hsupp' : ((-1 : ℤ) • c).support = c.support :=
      Finsupp.support_smul_eq (show (-1 : ℤ) ≠ 0 by decide)
    simp only [ha.not_gt, ↓reduceIte]
    rw [chainWeight_def, chainWeight_def, hsupp, hsupp', ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    have hsgn :
        (if 0 < (a • c) σ then (1 : ℤˣ) else -1) =
          if 0 < ((-1 : ℤ) • c) σ then 1 else -1 := by
      by_cases h1 : 0 < (a • c) σ <;> by_cases h2 : 0 < ((-1 : ℤ) • c) σ <;>
        simp only [h1, h2, ↓reduceIte]
      · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, neg_one_mul] at h1 h2
        exact absurd h1 (mul_nonpos_of_nonpos_of_nonneg ha.le (by omega)).not_gt
      · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, neg_one_mul] at h1 h2
        exact absurd (mul_pos_of_neg_of_neg ha (by omega)) h1
    have hpow : ((a • c) σ).natAbs = (((-1 : ℤ) • c) σ).natAbs * a.natAbs := by
      simp [Int.natAbs_mul, mul_comm]
    rw [hsgn, hpow, pow_mul]
  · rw [zero_smul, chainWeight_zero, Int.natAbs_zero, pow_zero]
  · have ha_ne : a ≠ 0 := ha.ne'
    have hsupp : (a • c).support = c.support := Finsupp.support_smul_eq ha_ne
    simp only [ha, ↓reduceIte, one_smul]
    rw [chainWeight_def, chainWeight_def, hsupp, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    have hsgn : (if 0 < (a • c) σ then (1 : ℤˣ) else -1) = if 0 < c σ then 1 else -1 := by
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp [mul_pos_iff_of_pos_left ha]
    have hpow : ((a • c) σ).natAbs = (c σ).natAbs * a.natAbs := by
      simp [Int.natAbs_mul, mul_comm]
    rw [hsgn, hpow, pow_mul]

/-- The chain weight is multiplicative across chains with disjoint supports. -/
theorem chainWeight_add_of_disjoint (f : SignedCell K q → R)
    {c₁ c₂ : OrderedSimplicialChain K ℤ q} (h : Disjoint c₁.support c₂.support) :
    chainWeight f (c₁ + c₂) = chainWeight f c₁ * chainWeight f c₂ := by
  classical
  have hsupp : (c₁ + c₂).support = c₁.support ∪ c₂.support := Finsupp.support_add_eq h
  rw [chainWeight_def, hsupp, Finset.prod_union h, chainWeight_def, chainWeight_def]
  congr 1
  · refine Finset.prod_congr rfl fun σ hσ ↦ ?_
    have h0 : c₂ σ = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hσ)
    simp [h0]
  · refine Finset.prod_congr rfl fun σ hσ ↦ ?_
    have h0 : c₁ σ = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp h hσ)
    simp [h0]

private lemma support_sum_subset {α ι' M : Type*} [DecidableEq ι'] [AddCommMonoid M]
    (I : Finset α) (g : α → ι' →₀ M) :
    (∑ i ∈ I, g i).support ⊆ I.biUnion fun i ↦ (g i).support := by
  intro x hx
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hx
  obtain ⟨i, hi, hix⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr hix⟩

/-- The chain weight of a finite sum of chains with pairwise disjoint supports equals the product
of their chain weights. -/
theorem chainWeight_sum_of_pairwise_disjoint {α : Type*} (f : SignedCell K q → R)
    {I : Finset α} {c : α → OrderedSimplicialChain K ℤ q}
    (hc : (I : Set α).PairwiseDisjoint fun i ↦ (c i).support) :
    chainWeight f (∑ i ∈ I, c i) = ∏ i ∈ I, chainWeight f (c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hdisj_elem : ∀ i ∈ I, Disjoint (c a).support (c i).support := fun i hi ↦
      hc (Finset.mem_insert_self a I) (Finset.mem_insert_of_mem hi) (fun heq ↦ ha (heq ▸ hi))
    have hdisj : Disjoint (c a).support (∑ i ∈ I, c i).support :=
      ((Finset.disjoint_biUnion_right _ _ _).mpr hdisj_elem).mono_right (support_sum_subset I c)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, chainWeight_add_of_disjoint f hdisj,
      ih (hc.subset (Finset.subset_insert a I))]

end CommSemiring

section IsDomain

/-- Over an integral domain, if `f` is nowhere zero on signed `q`-cells, then `chainWeight f c`
is nonzero for every `q`-chain `c`. -/
theorem chainWeight_ne_zero [CommRing R] [IsDomain R] {f : SignedCell K q → R}
    (hf : ∀ s, f s ≠ 0) (c : OrderedSimplicialChain K ℤ q) :
    chainWeight f c ≠ 0 := by
  rw [chainWeight_def]
  exact Finset.prod_ne_zero_iff.mpr fun σ _ ↦ pow_ne_zero _ (hf _)

end IsDomain

end ChainWeight

/-! ### Cross-multiplication identity and span invariance -/

section LinearCombinations

variable {ι R : Type*} {K : AbstractSimplicialComplex ι} {q : ℕ}

private lemma toNat_sub_neg_toNat (x : ℤ) : (x.toNat : ℤ) - ((-x).toNat : ℤ) = x := by
  omega

private lemma chainWeight_sum_mul_prod_neg [CommSemiring R] {α : Type*}
    (f : SignedCell K q → R) (I : Finset α)
    (d : α → OrderedSimplicialChain K ℤ q) :
    chainWeight f (∑ i ∈ I, d i) * ∏ i ∈ I, chainWeight f (-d i) =
      chainWeight f (-∑ i ∈ I, d i) * ∏ i ∈ I, chainWeight f (d i) := by
  classical
  let U : Finset (RealizationCell K q) := I.biUnion fun i ↦ (d i).support
  have hS : (∑ i ∈ I, d i).support ⊆ U := support_sum_subset I d
  have hd : ∀ i ∈ I, (d i).support ⊆ U := fun i hi ↦
    Finset.subset_biUnion_of_mem (fun i ↦ (d i).support) hi
  rw [chainWeight_eq_prod_pos_neg f hS, chainWeight_neg_eq_prod_pos_neg f hS]
  have hprod1 :
      ∏ i ∈ I, chainWeight f (-d i) =
        ∏ σ ∈ U, (f ⟨σ, 1⟩ ^ (∑ i ∈ I, (-d i σ).toNat) *
          f ⟨σ, -1⟩ ^ (∑ i ∈ I, (d i σ).toNat)) := by
    calc
      ∏ i ∈ I, chainWeight f (-d i)
          = ∏ i ∈ I, ∏ σ ∈ U, (f ⟨σ, 1⟩ ^ (-d i σ).toNat * f ⟨σ, -1⟩ ^ (d i σ).toNat) :=
            Finset.prod_congr rfl fun i hi ↦ chainWeight_neg_eq_prod_pos_neg f (hd i hi)
      _ = ∏ σ ∈ U, ∏ i ∈ I, (f ⟨σ, 1⟩ ^ (-d i σ).toNat * f ⟨σ, -1⟩ ^ (d i σ).toNat) :=
            Finset.prod_comm
      _ = ∏ σ ∈ U, ((∏ i ∈ I, f ⟨σ, 1⟩ ^ (-d i σ).toNat) *
            (∏ i ∈ I, f ⟨σ, -1⟩ ^ (d i σ).toNat)) :=
            Finset.prod_congr rfl fun σ _ ↦ Finset.prod_mul_distrib
      _ = ∏ σ ∈ U, (f ⟨σ, 1⟩ ^ (∑ i ∈ I, (-d i σ).toNat) *
            f ⟨σ, -1⟩ ^ (∑ i ∈ I, (d i σ).toNat)) := by
            refine Finset.prod_congr rfl fun σ _ ↦ ?_
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hprod2 :
      ∏ i ∈ I, chainWeight f (d i) =
        ∏ σ ∈ U, (f ⟨σ, 1⟩ ^ (∑ i ∈ I, (d i σ).toNat) *
          f ⟨σ, -1⟩ ^ (∑ i ∈ I, (-d i σ).toNat)) := by
    calc
      ∏ i ∈ I, chainWeight f (d i)
          = ∏ i ∈ I, ∏ σ ∈ U, (f ⟨σ, 1⟩ ^ (d i σ).toNat * f ⟨σ, -1⟩ ^ (-d i σ).toNat) :=
            Finset.prod_congr rfl fun i hi ↦ chainWeight_eq_prod_pos_neg f (hd i hi)
      _ = ∏ σ ∈ U, ∏ i ∈ I, (f ⟨σ, 1⟩ ^ (d i σ).toNat * f ⟨σ, -1⟩ ^ (-d i σ).toNat) :=
            Finset.prod_comm
      _ = ∏ σ ∈ U, ((∏ i ∈ I, f ⟨σ, 1⟩ ^ (d i σ).toNat) *
            (∏ i ∈ I, f ⟨σ, -1⟩ ^ (-d i σ).toNat)) :=
            Finset.prod_congr rfl fun σ _ ↦ Finset.prod_mul_distrib
      _ = ∏ σ ∈ U, (f ⟨σ, 1⟩ ^ (∑ i ∈ I, (d i σ).toNat) *
            f ⟨σ, -1⟩ ^ (∑ i ∈ I, (-d i σ).toNat)) := by
            refine Finset.prod_congr rfl fun σ _ ↦ ?_
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  rw [hprod1, hprod2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  have hexp :
      ((∑ i ∈ I, d i) σ).toNat + ∑ i ∈ I, (-d i σ).toNat =
        (-(∑ i ∈ I, d i) σ).toNat + ∑ i ∈ I, (d i σ).toNat := by
    apply Int.natCast_inj.mp
    simp only [Nat.cast_add, Nat.cast_sum]
    have hsum : (∑ i ∈ I, d i) σ = ∑ i ∈ I, d i σ := Finsupp.finsetSum_apply I d σ
    have h1 := toNat_sub_neg_toNat ((∑ i ∈ I, d i) σ)
    have h2 : ∑ i ∈ I, (((d i σ).toNat : ℤ) - ((-d i σ).toNat : ℤ)) =
        ∑ i ∈ I, d i σ := Finset.sum_congr rfl fun i _ ↦ toNat_sub_neg_toNat (d i σ)
    rw [Finset.sum_sub_distrib] at h2
    have h3 : (((∑ i ∈ I, d i) σ).toNat : ℤ) - ((-(∑ i ∈ I, d i) σ).toNat : ℤ) =
        ∑ i ∈ I, ((d i σ).toNat : ℤ) - ∑ i ∈ I, ((-d i σ).toNat : ℤ) :=
      h1.trans (hsum.trans h2.symm)
    calc
      (((∑ i ∈ I, d i) σ).toNat : ℤ) + ∑ i ∈ I, ((-d i σ).toNat : ℤ)
          = ((((∑ i ∈ I, d i) σ).toNat : ℤ) - ((-(∑ i ∈ I, d i) σ).toNat : ℤ)) +
              ((-(∑ i ∈ I, d i) σ).toNat : ℤ) + ∑ i ∈ I, ((-d i σ).toNat : ℤ) := by ring
      _ = (∑ i ∈ I, ((d i σ).toNat : ℤ) - ∑ i ∈ I, ((-d i σ).toNat : ℤ)) +
            ((-(∑ i ∈ I, d i) σ).toNat : ℤ) + ∑ i ∈ I, ((-d i σ).toNat : ℤ) := by rw [h3]
      _ = ((-(∑ i ∈ I, d i) σ).toNat : ℤ) + ∑ i ∈ I, ((d i σ).toNat : ℤ) := by ring
  have hmul :
      (f ⟨σ, 1⟩ ^ ((∑ i ∈ I, d i) σ).toNat * f ⟨σ, -1⟩ ^ (-(∑ i ∈ I, d i) σ).toNat) *
        (f ⟨σ, 1⟩ ^ (∑ i ∈ I, (-d i σ).toNat) * f ⟨σ, -1⟩ ^ (∑ i ∈ I, (d i σ).toNat)) =
      f ⟨σ, 1⟩ ^ (((∑ i ∈ I, d i) σ).toNat + ∑ i ∈ I, (-d i σ).toNat) *
        f ⟨σ, -1⟩ ^ ((-(∑ i ∈ I, d i) σ).toNat + ∑ i ∈ I, (d i σ).toNat) := by
    rw [pow_add, pow_add]
    ring
  have hmul' :
      (f ⟨σ, 1⟩ ^ (-(∑ i ∈ I, d i) σ).toNat * f ⟨σ, -1⟩ ^ ((∑ i ∈ I, d i) σ).toNat) *
        (f ⟨σ, 1⟩ ^ (∑ i ∈ I, (d i σ).toNat) * f ⟨σ, -1⟩ ^ (∑ i ∈ I, (-d i σ).toNat)) =
      f ⟨σ, 1⟩ ^ ((-(∑ i ∈ I, d i) σ).toNat + ∑ i ∈ I, (d i σ).toNat) *
        f ⟨σ, -1⟩ ^ (((∑ i ∈ I, d i) σ).toNat + ∑ i ∈ I, (-d i σ).toNat) := by
    rw [pow_add, pow_add]
    ring
  rw [hmul, hmul', hexp]

private lemma chainWeight_neg_smul_eq_pow [CommSemiring R] (f : SignedCell K q → R) (a : ℤ)
    (c : OrderedSimplicialChain K ℤ q) :
    chainWeight f (-((if 0 < a then (1 : ℤ) else -1) • c)) ^ a.natAbs =
      chainWeight f (-(a • c)) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [← neg_smul, ← neg_smul, chainWeight_smul_eq_pow f (-a) c]
    simp [ha, ha.not_gt]
  · simp
  · rw [← neg_smul, ← neg_smul, chainWeight_smul_eq_pow f (-a) c]
    simp [ha, ha.le.not_gt]

/-- Cross-multiplication identity for the chain weight of an arbitrary `ℤ`-linear combination of
`q`-chains over any commutative semiring. -/
theorem chainWeight_sum_smul_mul_eq [CommSemiring R] {α : Type*} (f : SignedCell K q → R)
    (I : Finset α) (s : α → ℤ) (c : α → OrderedSimplicialChain K ℤ q) :
    chainWeight f (∑ i ∈ I, s i • c i) *
        ∏ i ∈ I, chainWeight f (-((if 0 < s i then (1 : ℤ) else -1) • c i)) ^ (s i).natAbs =
      chainWeight f (-(∑ i ∈ I, s i • c i)) *
        ∏ i ∈ I, chainWeight f ((if 0 < s i then (1 : ℤ) else -1) • c i) ^ (s i).natAbs := by
  have h1 :
      ∏ i ∈ I, chainWeight f (-((if 0 < s i then (1 : ℤ) else -1) • c i)) ^ (s i).natAbs =
        ∏ i ∈ I, chainWeight f (-(s i • c i)) :=
    Finset.prod_congr rfl fun i _ ↦ chainWeight_neg_smul_eq_pow f (s i) (c i)
  have h2 :
      ∏ i ∈ I, chainWeight f ((if 0 < s i then (1 : ℤ) else -1) • c i) ^ (s i).natAbs =
        ∏ i ∈ I, chainWeight f (s i • c i) :=
    Finset.prod_congr rfl fun i _ ↦ (chainWeight_smul_eq_pow f (s i) (c i)).symm
  rw [h1, h2]
  exact chainWeight_sum_mul_prod_neg f I fun i ↦ s i • c i

/-- Any `ℤ`-linear combination of weight-symmetric `q`-chains over an integral domain with
nowhere-zero weights is itself weight-symmetric. -/
theorem chainWeight_sum_smul_eq_neg [CommRing R] [IsDomain R] {α : Type*}
    {f : SignedCell K q → R} (hf : ∀ σ, f σ ≠ 0) {I : Finset α} (s : α → ℤ)
    {c : α → OrderedSimplicialChain K ℤ q}
    (hc : ∀ i ∈ I, chainWeight f (c i) = chainWeight f (-c i)) :
    chainWeight f (∑ i ∈ I, s i • c i) = chainWeight f (-(∑ i ∈ I, s i • c i)) := by
  have heq := chainWeight_sum_smul_mul_eq f I s c
  have hprod :
      ∏ i ∈ I, chainWeight f (-((if 0 < s i then (1 : ℤ) else -1) • c i)) ^ (s i).natAbs =
        ∏ i ∈ I, chainWeight f ((if 0 < s i then (1 : ℤ) else -1) • c i) ^ (s i).natAbs := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    congr 1
    split_ifs with hs
    · simp [hc i hi]
    · simp [hc i hi]
  have hne :
      ∏ i ∈ I, chainWeight f ((if 0 < s i then (1 : ℤ) else -1) • c i) ^ (s i).natAbs ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (chainWeight_ne_zero hf _)
  rw [hprod] at heq
  exact mul_right_cancel₀ hne heq

/-- Every `q`-chain in the `ℤ`-span of a set of weight-symmetric `q`-chains is itself
weight-symmetric, provided `f` is nowhere zero over an integral domain `R`. -/
theorem chainWeight_eq_neg_of_mem_span [CommRing R] [IsDomain R] {f : SignedCell K q → R}
    (hf : ∀ σ, f σ ≠ 0) {T : Set (OrderedSimplicialChain K ℤ q)}
    (hT : ∀ c ∈ T, chainWeight f c = chainWeight f (-c))
    {S : OrderedSimplicialChain K ℤ q} (hS : S ∈ Submodule.span ℤ T) :
    chainWeight f S = chainWeight f (-S) := by
  obtain ⟨g, hgT, rfl⟩ := Submodule.mem_span_set.mp hS
  rw [Finsupp.sum]
  exact chainWeight_sum_smul_eq_neg hf (fun c ↦ g c) fun c hc ↦ hT c (hgT hc)

end LinearCombinations

/-! ### Weighted simplex sequences -/

section Sequences

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {q : ℕ}

/-- Negate the integer multiplicities of a weighted sequence of signed `q`-cells. -/
def negSeq (Γ : List (ℤ × SignedCell K q)) : List (ℤ × SignedCell K q) :=
  Γ.map fun p ↦ (-p.1, p.2)

/-- Definitional formula for `negSeq`. -/
theorem negSeq_def (Γ : List (ℤ × SignedCell K q)) :
    negSeq Γ = Γ.map fun p ↦ (-p.1, p.2) := by
  rfl

/-- Negating the empty sequence yields the empty sequence. -/
@[simp]
theorem negSeq_nil : negSeq ([] : List (ℤ × SignedCell K q)) = [] := by
  rfl

/-- Negating a non-empty sequence negates the head multiplicity and recurses on the tail. -/
@[simp]
theorem negSeq_cons (p : ℤ × SignedCell K q) (Γ : List (ℤ × SignedCell K q)) :
    negSeq (p :: Γ) = (-p.1, p.2) :: negSeq Γ := by
  rfl

/-- Negating a concatenation of sequences concatenates their negations. -/
@[simp]
theorem negSeq_append (Γ₁ Γ₂ : List (ℤ × SignedCell K q)) :
    negSeq (Γ₁ ++ Γ₂) = negSeq Γ₁ ++ negSeq Γ₂ := by
  simp [negSeq_def]

/-- Negating a weighted sequence twice recovers the original sequence. -/
@[simp]
theorem negSeq_negSeq (Γ : List (ℤ × SignedCell K q)) : negSeq (negSeq Γ) = Γ := by
  simp [negSeq_def, Function.comp_def]

/-- The ordered integral `q`-chain obtained by summing a weighted sequence of signed `q`-cells. -/
noncomputable def seqToChain (Γ : List (ℤ × SignedCell K q)) :
    OrderedSimplicialChain K ℤ q :=
  (Γ.map fun p ↦ p.1 • p.2.toChain).sum

/-- Definitional formula for `seqToChain`. -/
theorem seqToChain_def (Γ : List (ℤ × SignedCell K q)) :
    seqToChain Γ = (Γ.map fun p ↦ p.1 • p.2.toChain).sum := by
  rfl

/-- The ordered chain of the empty sequence is `0`. -/
@[simp]
theorem seqToChain_nil : seqToChain ([] : List (ℤ × SignedCell K q)) = 0 := by
  rfl

/-- The ordered chain of `p :: Γ` adds `p.1 • p.2.toChain` to `seqToChain Γ`. -/
@[simp]
theorem seqToChain_cons (p : ℤ × SignedCell K q) (Γ : List (ℤ × SignedCell K q)) :
    seqToChain (p :: Γ) = p.1 • p.2.toChain + seqToChain Γ := by
  rfl

/-- `seqToChain` distributes over list concatenation. -/
@[simp]
theorem seqToChain_append (Γ₁ Γ₂ : List (ℤ × SignedCell K q)) :
    seqToChain (Γ₁ ++ Γ₂) = seqToChain Γ₁ + seqToChain Γ₂ := by
  simp [seqToChain_def]

/-- Negating a weighted sequence negates its associated ordered chain. -/
@[simp]
theorem seqToChain_negSeq (Γ : List (ℤ × SignedCell K q)) :
    seqToChain (negSeq Γ) = -seqToChain Γ := by
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    rw [negSeq_cons, seqToChain_cons, seqToChain_cons, ih, neg_smul, neg_add]

section SeqWeight

variable {R : Type*}

/-- The sequence chain weight `W(Γ)` of a weighted sequence of signed `q`-cells relative to `f`. -/
noncomputable def seqChainWeight [CommSemiring R] (f : SignedCell K q → R)
    (Γ : List (ℤ × SignedCell K q)) : R :=
  (Γ.map fun p ↦ chainWeight f ((if 0 < p.1 then (1 : ℤ) else -1) • p.2.toChain) ^
    p.1.natAbs).prod

/-- Definitional formula for `seqChainWeight`. -/
theorem seqChainWeight_def [CommSemiring R] (f : SignedCell K q → R)
    (Γ : List (ℤ × SignedCell K q)) :
    seqChainWeight f Γ =
      (Γ.map fun p ↦ chainWeight f ((if 0 < p.1 then (1 : ℤ) else -1) • p.2.toChain) ^
        p.1.natAbs).prod := by
  rfl

/-- The sequence weight of the empty sequence is `1`. -/
@[simp]
theorem seqChainWeight_nil [CommSemiring R] (f : SignedCell K q → R) :
    seqChainWeight f ([] : List (ℤ × SignedCell K q)) = 1 := by
  rfl

/-- The sequence weight of `p :: Γ` multiplies the head term weight by `seqChainWeight f Γ`. -/
@[simp]
theorem seqChainWeight_cons [CommSemiring R] (f : SignedCell K q → R)
    (p : ℤ × SignedCell K q) (Γ : List (ℤ × SignedCell K q)) :
    seqChainWeight f (p :: Γ) =
      chainWeight f ((if 0 < p.1 then (1 : ℤ) else -1) • p.2.toChain) ^ p.1.natAbs *
        seqChainWeight f Γ := by
  rfl

/-- `seqChainWeight` is multiplicative under list concatenation. -/
@[simp]
theorem seqChainWeight_append [CommSemiring R] (f : SignedCell K q → R)
    (Γ₁ Γ₂ : List (ℤ × SignedCell K q)) :
    seqChainWeight f (Γ₁ ++ Γ₂) = seqChainWeight f Γ₁ * seqChainWeight f Γ₂ := by
  simp [seqChainWeight_def]

/-- The sequence weight of a list of unit-multiplicity signed `q`-cells equals the product of `f`
along the list. -/
theorem seqChainWeight_map_one [CommSemiring R] (f : SignedCell K q → R)
    (l : List (SignedCell K q)) :
    seqChainWeight f (l.map fun s ↦ ((1 : ℤ), s)) = (l.map f).prod := by
  simp [seqChainWeight_def, Function.comp_def]

/-- The sequence weight of the negation of a list of unit-multiplicity signed `q`-cells equals
the product of `f (-s)` along the list. -/
theorem seqChainWeight_negSeq_map_one [CommSemiring R] (f : SignedCell K q → R)
    (l : List (SignedCell K q)) :
    seqChainWeight f (negSeq (l.map fun s ↦ ((1 : ℤ), s))) = (l.map fun s ↦ f (-s)).prod := by
  simp [negSeq_def, seqChainWeight_def, Function.comp_def, ← SignedCell.toChain_neg]

private lemma seqToChain_eq_sum_fin (Γ : List (ℤ × SignedCell K q)) :
    seqToChain Γ = ∑ i : Fin Γ.length, Γ[i].1 • Γ[i].2.toChain := by
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    rw [seqToChain_cons, ih]
    simp [Fin.sum_univ_succ]

private lemma seqChainWeight_eq_prod_fin [CommSemiring R] (f : SignedCell K q → R)
    (Γ : List (ℤ × SignedCell K q)) :
    seqChainWeight f Γ = ∏ i : Fin Γ.length, chainWeight f (Γ[i].1 • Γ[i].2.toChain) := by
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    rw [seqChainWeight_cons, ih, ← chainWeight_smul_eq_pow]
    simp [Fin.prod_univ_succ]

private lemma seqChainWeight_negSeq_eq_prod_fin [CommSemiring R] (f : SignedCell K q → R)
    (Γ : List (ℤ × SignedCell K q)) :
    seqChainWeight f (negSeq Γ) =
      ∏ i : Fin Γ.length, chainWeight f (-(Γ[i].1 • Γ[i].2.toChain)) := by
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    rw [negSeq_cons, seqChainWeight_cons, ih]
    have hhead :
        chainWeight f ((if 0 < -p.1 then (1 : ℤ) else -1) • p.2.toChain) ^ (-p.1).natAbs =
          chainWeight f (-(p.1 • p.2.toChain)) := by
      rw [← chainWeight_smul_eq_pow, neg_smul]
    rw [hhead]
    simp [Fin.prod_univ_succ]

/-- Cross-multiplication identity connecting the chain weight of `seqToChain Γ` and the sequence
weights of `Γ` and `negSeq Γ` over any commutative semiring. -/
theorem chainWeight_mul_seqChainWeight_neg [CommSemiring R] (f : SignedCell K q → R)
    (Γ : List (ℤ × SignedCell K q)) :
    chainWeight f (seqToChain Γ) * seqChainWeight f (negSeq Γ) =
      chainWeight f (-seqToChain Γ) * seqChainWeight f Γ := by
  rw [seqToChain_eq_sum_fin, seqChainWeight_negSeq_eq_prod_fin, seqChainWeight_eq_prod_fin]
  exact chainWeight_sum_mul_prod_neg f Finset.univ fun i : Fin Γ.length ↦ Γ[i].1 • Γ[i].2.toChain

/-- If `f` is nowhere zero over an integral domain `R` and `seqToChain Γ` is weight-symmetric,
then `seqChainWeight f Γ = seqChainWeight f (negSeq Γ)`. -/
theorem seqChainWeight_eq_neg [CommRing R] [IsDomain R] {f : SignedCell K q → R}
    (hf : ∀ σ, f σ ≠ 0) {Γ : List (ℤ × SignedCell K q)}
    (hg : chainWeight f (seqToChain Γ) = chainWeight f (-seqToChain Γ)) :
    seqChainWeight f Γ = seqChainWeight f (negSeq Γ) := by
  have heq := chainWeight_mul_seqChainWeight_neg f Γ
  rw [hg] at heq
  exact (mul_left_cancel₀ (chainWeight_ne_zero hf (-seqToChain Γ)) heq).symm

/-- If the underlying chain `seqToChain Γ` vanishes, then `seqChainWeight f Γ = seqChainWeight f
(negSeq Γ)` over any commutative semiring without non-vanishing or domain assumptions. -/
theorem seqChainWeight_eq_neg_of_seqToChain_eq_zero [CommSemiring R] (f : SignedCell K q → R)
    {Γ : List (ℤ × SignedCell K q)} (h0 : seqToChain Γ = 0) :
    seqChainWeight f Γ = seqChainWeight f (negSeq Γ) := by
  have heq := chainWeight_mul_seqChainWeight_neg f Γ
  simp [h0] at heq
  exact heq.symm

end SeqWeight

end Sequences

end

end Papers.arxiv_2109_10343
