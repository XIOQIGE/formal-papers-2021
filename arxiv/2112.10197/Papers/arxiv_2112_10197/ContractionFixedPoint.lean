module

/- Source paper attribution (adapted work):
   Adapted from: Gábor Marcell Molnár and Zsolt Páles,
   "On convex and concave sequences and their applications",
   arXiv:2112.10197 (v1), https://arxiv.org/abs/2112.10197.
   Copyright (c) 2021 Gábor Marcell Molnár and Zsolt Páles, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2112_10197.QConvexSeq

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Weighted Contraction Mapping and Fixed-Point Application of `q`-Concave Sequences

This module formalizes the fixed-point application of `q`-concave sequences to a nonlinear
approximate-convexity self-map on `ℝ^n` in Molnár and Páles (`arXiv:2112.10197v1`, Section 5).
Given a positive weight sequence `p` on `{1, …, n}`, we equip `ℝ^n` with the weighted supremum norm
`‖a‖_p = max_{1 ≤ i ≤ n} p_i⁻¹ |a_i|`, establish the Chebyshev Lipschitz modulus of the nonlinear
operator `𝓣_γ` on `(ℝ^n, ‖·‖_p)`, deduce contractivity when the zero-extended weight sequence is
strictly concave, and instantiate the parabolic weight `p_i = i(n + 1 - i)` to prove existence and
uniqueness of a fixed point of `𝓣_γ` via the Banach Fixed Point Theorem.

## Main declarations

* Zero-extension and nonlinear self-map `𝓣_γ`:
  * `zeroExtendSeq`, `zeroExtendSeq_def`, `zeroExtendSeq_zero`,
    `zeroExtendSeq_nat_add_one`, `zeroExtendSeq_of_mem_Icc`:
    extension of `a : Set.Icc (1 : ℤ) n → ℝ` to `Set.Icc (0 : ℤ) (n + 1)` by `0` at `0` and
    `n + 1`.
  * `approxConvexMap`, `approxConvexMap_def`, `approxConvexMap_apply`:
    the nonlinear operator
    `(𝓣_γ a)_i = min_{1 ≤ j ≤ min(i, n + 1 - i)} ((a_{i-j} + a_{i+j}) / 2 + γ_j)`.
  * `finIntervalSeqLinearEquiv`, `approxConvexFinMap`,
    `finIntervalSeqLinearEquiv_approxConvexFinMap`:
    `Fin n → ℝ` counterpart of `𝓣_γ` and linear equivalence with `Set.Icc (1 : ℤ) n → ℝ`.
* Weighted supremum norm and Banach space `(ℝ^n, ‖·‖_p)`:
  * `weightedSupNorm`, `weightedSupNorm_def`, `weightedSupNorm_eq_sup'`,
    `abs_apply_le_mul_weightedSupNorm`, `abs_zeroExtendSeq_le_mul_weightedSupNorm`:
    weighted supremum norm `max_{1 ≤ i ≤ n} p_i⁻¹ |a_i|` and componentwise bounds.
  * `WeightedSupSpace`, `WeightedSupSpace.toSeq`, `WeightedSupSpace.ofSeq`,
    `WeightedSupSpace.linearEquiv`, `WeightedSupSpace.norm_eq_weightedSupNorm`,
    `approxConvexWeightedMap`:
    complete finite-dimensional real normed space `(ℝ^n, ‖·‖_p)` and wrapped self-map.
  * `abs_finset_inf'_sub_le_sup'`: `1`-Lipschitz property of finite minimum with respect to
    the supremum norm.
* Chebyshev Lipschitz modulus and contraction criterion:
  * `maxZeroExtendRatio`, `chebyshevLipschitzModulus`,
    `cos_pi_div_le_maxZeroExtendRatio`, `maxZeroExtendRatio_nonneg`,
    `chebyshevLipschitzModulus_eq_sup'`:
    maximal zero-extended neighbor ratio `q` and Chebyshev Lipschitz constant `q*`.
  * `weightedSupNorm_approxConvexMap_sub_le`,
    `lipschitzWith_approxConvexWeightedMap`,
    `maxZeroExtendRatio_lt_one_of_isStrictlySeqConcave`,
    `contractingWith_approxConvexWeightedMap`:
    `q*`-Lipschitz bound and contraction property under strict concavity.
* Parabolic weight instantiation and unique fixed-point theorem:
  * `parabolicWeight`, `parabolicWeight_pos`,
    `isStrictlySeqConcave_zeroExtendSeq_parabolicWeight`,
    `isQConcave_zeroExtendSeq_parabolicWeight`,
    `maxZeroExtendRatio_parabolicWeight_le`, `parabolicWeight_modulus_lt_one`,
    `contractingWith_approxConvexWeightedMap_parabolicWeight`:
    explicit `((n - 1)(n + 3) / (n + 1)^2)`-concavity and contractivity for `p_i = i(n + 1 - i)`.
  * `existsUnique_fixedPt_approxConvexMap`,
    `existsUnique_fixedPt_approxConvexFinMap`:
    existence and uniqueness of a fixed point of `𝓣_γ` on `ℝ^n`.

## Source correspondence

Formalizes Section 5 of Molnár and Páles (`arXiv:2112.10197v1`, lines 964–1060):
* Zero-extension convention (line 968): `zeroExtendSeq`, `zeroExtendSeq_zero`,
  `zeroExtendSeq_nat_add_one`, `zeroExtendSeq_of_mem_Icc`.
* Definition of `𝓣_γ` (lines 969–974): `approxConvexMap`, `approxConvexFinMap`,
  `finIntervalSeqLinearEquiv`.
* Weighted supremum norm `‖·‖_p` and Banach space `(ℝ^n, ‖·‖_p)` (lines 976–980, 1022):
  `weightedSupNorm`, `WeightedSupSpace`,
  `abs_apply_le_mul_weightedSupNorm`, `abs_zeroExtendSeq_le_mul_weightedSupNorm`,
  `approxConvexWeightedMap`.
* Theorem 5.1 (`\label{T1}`, lines 982–1042):
  `abs_finset_inf'_sub_le_sup'`, `maxZeroExtendRatio`,
  `chebyshevLipschitzModulus`, `cos_pi_div_le_maxZeroExtendRatio`,
  `chebyshevLipschitzModulus_eq_sup'`, `weightedSupNorm_approxConvexMap_sub_le`,
  `lipschitzWith_approxConvexWeightedMap`,
  `maxZeroExtendRatio_lt_one_of_isStrictlySeqConcave`,
  `contractingWith_approxConvexWeightedMap`.
* Corollary 5.2 (`\label{CMain}`, lines 1044–1059): `parabolicWeight`,
  `parabolicWeight_pos`, `isStrictlySeqConcave_zeroExtendSeq_parabolicWeight`,
  `isQConcave_zeroExtendSeq_parabolicWeight`,
  `maxZeroExtendRatio_parabolicWeight_le`,
  `contractingWith_approxConvexWeightedMap_parabolicWeight`,
  `existsUnique_fixedPt_approxConvexMap`,
  `existsUnique_fixedPt_approxConvexFinMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_10197

/-! ### Zero-Extension Convention and Nonlinear Self-Map `𝓣_γ` -/

/-- Extends a sequence `a : Set.Icc (1 : ℤ) n → ℝ` to `Set.Icc (0 : ℤ) (n + 1)` by setting
`a_0 = 0` and `a_{n + 1} = 0`. -/
def zeroExtendSeq {n : ℕ} (a : Set.Icc (1 : ℤ) n → ℝ)
    (i : Set.Icc (0 : ℤ) ((n : ℤ) + 1)) : ℝ :=
  if h : i.1 ∈ Set.Icc (1 : ℤ) n then a ⟨i.1, h⟩ else 0

/-- Definitional unfolding of `zeroExtendSeq`. -/
theorem zeroExtendSeq_def {n : ℕ} (a : Set.Icc (1 : ℤ) n → ℝ)
    (i : Set.Icc (0 : ℤ) ((n : ℤ) + 1)) :
    zeroExtendSeq a i = if h : i.1 ∈ Set.Icc (1 : ℤ) n then a ⟨i.1, h⟩ else 0 :=
  rfl

@[simp, grind =]
theorem zeroExtendSeq_zero {n : ℕ} (a : Set.Icc (1 : ℤ) n → ℝ)
    (h0 : (0 : ℤ) ∈ Set.Icc (0 : ℤ) ((n : ℤ) + 1)) :
    zeroExtendSeq a ⟨0, h0⟩ = 0 := by
  simp [zeroExtendSeq_def]

@[simp, grind =]
theorem zeroExtendSeq_nat_add_one {n : ℕ} (a : Set.Icc (1 : ℤ) n → ℝ)
    (hn1 : (n : ℤ) + 1 ∈ Set.Icc (0 : ℤ) ((n : ℤ) + 1)) :
    zeroExtendSeq a ⟨(n : ℤ) + 1, hn1⟩ = 0 := by
  rw [zeroExtendSeq_def]
  split_ifs with hm
  · exfalso
    dsimp only at hm
    have := hm.2
    omega
  · rfl

@[simp, grind =]
theorem zeroExtendSeq_of_mem_Icc {n : ℕ} (a : Set.Icc (1 : ℤ) n → ℝ)
    {i : Set.Icc (0 : ℤ) ((n : ℤ) + 1)} (hi : i.1 ∈ Set.Icc (1 : ℤ) n) :
    zeroExtendSeq a i = a ⟨i.1, hi⟩ := by
  simp only [zeroExtendSeq_def, hi, ↓reduceDIte]

private lemma zeroExtendSeq_sub {n : ℕ} (a b : Set.Icc (1 : ℤ) n → ℝ)
    (i : Set.Icc (0 : ℤ) ((n : ℤ) + 1)) :
    zeroExtendSeq (a - b) i = zeroExtendSeq a i - zeroExtendSeq b i := by
  by_cases hi : i.1 ∈ Set.Icc (1 : ℤ) n
  · simp [hi]
  · simp [zeroExtendSeq_def, hi]

/-- The nonlinear approximate-convexity self-map `𝓣_γ` on `Set.Icc (1 : ℤ) n → ℝ`, given at each
`i ∈ {1, …, n}` by
`min_{1 ≤ j ≤ min(i, n + 1 - i)} ((ã_{i - j} + ã_{i + j}) / 2 + γ_j)`
where `ã = zeroExtendSeq a`. -/
noncomputable def approxConvexMap {n : ℕ} (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ)
    (a : Set.Icc (1 : ℤ) n → ℝ) (i : Set.Icc (1 : ℤ) n) : ℝ :=
  (Finset.Icc (1 : ℤ) (min i.1 ((n : ℤ) + 1 - i.1))).attach.inf'
    (Finset.attach_nonempty_iff.mpr
      (Finset.nonempty_Icc.mpr (le_min i.2.1 (by have := i.2.2; omega))))
    (fun j ↦
      (zeroExtendSeq a ⟨i.1 - j.1,
          Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp j.2).2; omega,
            by have := i.2.2; have := (Finset.mem_Icc.mp j.2).1; omega⟩⟩ +
        zeroExtendSeq a ⟨i.1 + j.1,
          Set.mem_Icc.mpr ⟨by have := i.2.1; have := (Finset.mem_Icc.mp j.2).1; omega,
            by have := (Finset.mem_Icc.mp j.2).2; omega⟩⟩) / 2 +
        γ ⟨j.1, Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp j.2).1, by
          have := (Finset.mem_Icc.mp j.2).2
          omega⟩⟩)

/-- Definitional unfolding of `approxConvexMap`. -/
theorem approxConvexMap_def {n : ℕ} (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ)
    (a : Set.Icc (1 : ℤ) n → ℝ) (i : Set.Icc (1 : ℤ) n) :
    approxConvexMap γ a i =
      (Finset.Icc (1 : ℤ) (min i.1 ((n : ℤ) + 1 - i.1))).attach.inf'
        (Finset.attach_nonempty_iff.mpr
          (Finset.nonempty_Icc.mpr (le_min i.2.1 (by have := i.2.2; omega))))
        (fun j ↦
          (zeroExtendSeq a ⟨i.1 - j.1,
              Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp j.2).2; omega,
                by have := i.2.2; have := (Finset.mem_Icc.mp j.2).1; omega⟩⟩ +
            zeroExtendSeq a ⟨i.1 + j.1,
              Set.mem_Icc.mpr ⟨by have := i.2.1; have := (Finset.mem_Icc.mp j.2).1; omega,
                by have := (Finset.mem_Icc.mp j.2).2; omega⟩⟩) / 2 +
            γ ⟨j.1, Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp j.2).1, by
              have := (Finset.mem_Icc.mp j.2).2
              omega⟩⟩) :=
  rfl

@[simp, grind =]
theorem approxConvexMap_apply {n : ℕ} (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ)
    (a : Set.Icc (1 : ℤ) n → ℝ) (i : Set.Icc (1 : ℤ) n) :
    approxConvexMap γ a i =
      (Finset.Icc (1 : ℤ) (min i.1 ((n : ℤ) + 1 - i.1))).attach.inf'
        (Finset.attach_nonempty_iff.mpr
          (Finset.nonempty_Icc.mpr (le_min i.2.1 (by have := i.2.2; omega))))
        (fun j ↦
          (zeroExtendSeq a ⟨i.1 - j.1,
              Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp j.2).2; omega,
                by have := i.2.2; have := (Finset.mem_Icc.mp j.2).1; omega⟩⟩ +
            zeroExtendSeq a ⟨i.1 + j.1,
              Set.mem_Icc.mpr ⟨by have := i.2.1; have := (Finset.mem_Icc.mp j.2).1; omega,
                by have := (Finset.mem_Icc.mp j.2).2; omega⟩⟩) / 2 +
            γ ⟨j.1, Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp j.2).1, by
              have := (Finset.mem_Icc.mp j.2).2
              omega⟩⟩) :=
  rfl

/-- Canonical `ℝ`-linear isomorphism `(Fin n → ℝ) ≃ₗ[ℝ] (Set.Icc (1 : ℤ) n → ℝ)` induced by the
order-preserving index shift `i ↦ (i : ℤ) + 1`. -/
def finIntervalSeqLinearEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Set.Icc (1 : ℤ) n → ℝ) where
  toFun a j := a ⟨(j.1 - 1).toNat, by have := j.2.1; have := j.2.2; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun b i := b ⟨(i : ℤ) + 1, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  left_inv a := by
    ext i
    dsimp only
    congr 1
    ext
    dsimp only
    omega
  right_inv b := by
    ext j
    dsimp only
    congr 1
    ext
    dsimp only
    have := j.2.1
    omega

@[simp, grind =]
theorem finIntervalSeqLinearEquiv_apply (n : ℕ) (a : Fin n → ℝ) (j : Set.Icc (1 : ℤ) n) :
    finIntervalSeqLinearEquiv n a j =
      a ⟨(j.1 - 1).toNat, by have := j.2.1; have := j.2.2; omega⟩ :=
  rfl

@[simp, grind =]
theorem finIntervalSeqLinearEquiv_symm_apply (n : ℕ) (b : Set.Icc (1 : ℤ) n → ℝ) (i : Fin n) :
    (finIntervalSeqLinearEquiv n).symm b i =
      b ⟨(i : ℤ) + 1, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩ :=
  rfl

/-- The `Fin n → ℝ` counterpart of the nonlinear approximate-convexity self-map `𝓣_γ`, transported
across `finIntervalSeqLinearEquiv`. -/
noncomputable def approxConvexFinMap {n : ℕ} (γ : Fin ((n + 1) / 2) → ℝ)
    (a : Fin n → ℝ) : Fin n → ℝ :=
  (finIntervalSeqLinearEquiv n).symm
    (approxConvexMap (finIntervalSeqLinearEquiv ((n + 1) / 2) γ)
      (finIntervalSeqLinearEquiv n a))

/-- Definitional unfolding of `approxConvexFinMap`. -/
theorem approxConvexFinMap_def {n : ℕ} (γ : Fin ((n + 1) / 2) → ℝ) (a : Fin n → ℝ) :
    approxConvexFinMap γ a =
      (finIntervalSeqLinearEquiv n).symm
        (approxConvexMap (finIntervalSeqLinearEquiv ((n + 1) / 2) γ)
          (finIntervalSeqLinearEquiv n a)) :=
  rfl

@[simp, grind =]
theorem finIntervalSeqLinearEquiv_approxConvexFinMap {n : ℕ} (γ : Fin ((n + 1) / 2) → ℝ)
    (a : Fin n → ℝ) :
    finIntervalSeqLinearEquiv n (approxConvexFinMap γ a) =
      approxConvexMap (finIntervalSeqLinearEquiv ((n + 1) / 2) γ)
        (finIntervalSeqLinearEquiv n a) :=
  (finIntervalSeqLinearEquiv n).apply_symm_apply _

/-- Equivariance of `approxConvexFinMap` with `(Convex.finIntervalSeqLinearEquiv n).symm`. -/
@[grind =]
theorem approxConvexFinMap_symm {n : ℕ} (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ)
    (a : Set.Icc (1 : ℤ) n → ℝ) :
    approxConvexFinMap ((finIntervalSeqLinearEquiv ((n + 1) / 2)).symm γ)
        ((finIntervalSeqLinearEquiv n).symm a) =
      (finIntervalSeqLinearEquiv n).symm (approxConvexMap γ a) := by
  simp [approxConvexFinMap_def]

/-! ### `1`-Lipschitz Property of Finite Minimum and Weighted Supremum Banach Space -/

private lemma finset_inf'_sub_le_sup'_abs {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) :
    s.inf' hs x - s.inf' hs y ≤ s.sup' hs (fun i ↦ |x i - y i|) := by
  rw [sub_le_iff_le_add]
  have hle : s.inf' hs x - s.sup' hs (fun i ↦ |x i - y i|) ≤ s.inf' hs y := by
    refine (Finset.le_inf'_iff _ _).mpr fun i hi ↦ ?_
    have hxi : s.inf' hs x ≤ x i := Finset.inf'_le x hi
    have hsup : |x i - y i| ≤ s.sup' hs (fun j ↦ |x j - y j|) :=
      Finset.le_sup' (fun j ↦ |x j - y j|) hi
    have habs : x i - y i ≤ |x i - y i| := le_abs_self (x i - y i)
    linarith
  linarith

/-- The minimum over a finite nonempty index set `s` is `1`-Lipschitz with respect to the
supremum norm: `|min_{i ∈ s} x_i - min_{i ∈ s} y_i| ≤ max_{i ∈ s} |x_i - y_i|`. -/
theorem abs_finset_inf'_sub_le_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) :
    |s.inf' hs x - s.inf' hs y| ≤ s.sup' hs (fun i ↦ |x i - y i|) := by
  rw [abs_sub_le_iff]
  refine ⟨finset_inf'_sub_le_sup'_abs hs x y, ?_⟩
  refine (finset_inf'_sub_le_sup'_abs hs y x).trans_eq ?_
  exact Finset.sup'_congr hs rfl fun i _ ↦ abs_sub_comm (y i) (x i)

/-- The `p`-weighted supremum norm `‖a‖_p = max_{1 ≤ i ≤ n} p_i⁻¹ |a_i|` on
`Set.Icc (1 : ℤ) n → ℝ` (equal to `0` when `n = 0`). -/
noncomputable def weightedSupNorm {n : ℕ} (p a : Set.Icc (1 : ℤ) n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Set.Icc (1 : ℤ) n)).Nonempty then
    Finset.univ.sup' h (fun i ↦ (p i)⁻¹ * |a i|)
  else 0

/-- Definitional unfolding of `weightedSupNorm`. -/
theorem weightedSupNorm_def {n : ℕ} (p a : Set.Icc (1 : ℤ) n → ℝ) :
    weightedSupNorm p a =
      if h : (Finset.univ : Finset (Set.Icc (1 : ℤ) n)).Nonempty then
        Finset.univ.sup' h (fun i ↦ (p i)⁻¹ * |a i|)
      else 0 :=
  rfl

/-- For `1 ≤ n`, `weightedSupNorm p a` equals the supremum of `p_i⁻¹ |a_i|` over `1 ≤ i ≤ n`. -/
theorem weightedSupNorm_eq_sup' {n : ℕ} (hn : 1 ≤ n) (p a : Set.Icc (1 : ℤ) n → ℝ) :
    weightedSupNorm p a =
      (Finset.univ : Finset (Set.Icc (1 : ℤ) n)).sup'
        (Finset.univ_nonempty_iff.mpr
          ⟨⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hn⟩⟩⟩)
        (fun i ↦ (p i)⁻¹ * |a i|) := by
  have hne : (Finset.univ : Finset (Set.Icc (1 : ℤ) n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hn⟩⟩⟩
  simp only [weightedSupNorm_def, hne, ↓reduceDIte]

/-- For a positive weight sequence `p`, `weightedSupNorm p a` is nonnegative. -/
theorem weightedSupNorm_nonneg {n : ℕ} {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i)
    (a : Set.Icc (1 : ℤ) n → ℝ) :
    0 ≤ weightedSupNorm p a := by
  rw [weightedSupNorm_def]
  split_ifs with hne
  · obtain ⟨i, hi⟩ := hne
    exact le_trans (mul_nonneg (inv_nonneg.mpr (hp i).le) (abs_nonneg (a i)))
      (Finset.le_sup' (fun j ↦ (p j)⁻¹ * |a j|) hi)
  · exact le_rfl

/-- Componentwise upper bound `|a_i| ≤ p_i ‖a‖_p` whenever `0 < p_i`. -/
theorem abs_apply_le_mul_weightedSupNorm {n : ℕ} {p : Set.Icc (1 : ℤ) n → ℝ}
    (a : Set.Icc (1 : ℤ) n → ℝ) {i : Set.Icc (1 : ℤ) n} (hpi : 0 < p i) :
    |a i| ≤ p i * weightedSupNorm p a := by
  have hne : (Finset.univ : Finset (Set.Icc (1 : ℤ) n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨i⟩
  simp only [weightedSupNorm_def, hne, ↓reduceDIte]
  have hle : (p i)⁻¹ * |a i| ≤ Finset.univ.sup' hne (fun j ↦ (p j)⁻¹ * |a j|) :=
    Finset.le_sup' (fun j ↦ (p j)⁻¹ * |a j|) (Finset.mem_univ i)
  calc
    |a i| = p i * ((p i)⁻¹ * |a i|) := (mul_inv_cancel_left₀ hpi.ne' |a i|).symm
    _ ≤ p i * Finset.univ.sup' hne (fun j ↦ (p j)⁻¹ * |a j|) :=
        mul_le_mul_of_nonneg_left hle hpi.le

/-- Extended componentwise upper bound `|ã_i| ≤ p̃_i ‖a‖_p` on `{0, …, n + 1}` for any positive
weight sequence `p` on `{1, …, n}`. -/
theorem abs_zeroExtendSeq_le_mul_weightedSupNorm {n : ℕ} {p : Set.Icc (1 : ℤ) n → ℝ}
    (hp : ∀ j, 0 < p j) (a : Set.Icc (1 : ℤ) n → ℝ)
    (i : Set.Icc (0 : ℤ) ((n : ℤ) + 1)) :
    |zeroExtendSeq a i| ≤ zeroExtendSeq p i * weightedSupNorm p a := by
  by_cases hi : i.1 ∈ Set.Icc (1 : ℤ) n
  · simp only [zeroExtendSeq_of_mem_Icc _ hi]
    exact abs_apply_le_mul_weightedSupNorm a (hp ⟨i.1, hi⟩)
  · simp [zeroExtendSeq_def, hi]

/-- Type synonym for `Set.Icc (1 : ℤ) n → ℝ` equipped with the weighted supremum norm `‖·‖_p`
associated to a positive sequence `p`. -/
def WeightedSupSpace {n : ℕ} (p : Set.Icc (1 : ℤ) n → ℝ) : (∀ i, 0 < p i) → Type :=
  fun _ ↦ Set.Icc (1 : ℤ) n → ℝ

namespace WeightedSupSpace

section Basic

variable {n : ℕ} {p : Set.Icc (1 : ℤ) n → ℝ} {hp : ∀ i, 0 < p i}

/-- Equivalence unwrapping an element of `WeightedSupSpace p hp` to its underlying sequence
`Set.Icc (1 : ℤ) n → ℝ`. -/
def toSeq : WeightedSupSpace p hp ≃ (Set.Icc (1 : ℤ) n → ℝ) :=
  Equiv.refl _

/-- Equivalence wrapping a sequence `Set.Icc (1 : ℤ) n → ℝ` into `WeightedSupSpace p hp`. -/
def ofSeq : (Set.Icc (1 : ℤ) n → ℝ) ≃ WeightedSupSpace p hp :=
  Equiv.refl _

@[simp, grind =]
theorem toSeq_symm : (toSeq (p := p) (hp := hp)).symm = ofSeq := rfl

@[simp, grind =]
theorem ofSeq_symm : (ofSeq (p := p) (hp := hp)).symm = toSeq := rfl

@[simp, grind =]
theorem toSeq_ofSeq (a : Set.Icc (1 : ℤ) n → ℝ) :
    toSeq (ofSeq (p := p) (hp := hp) a) = a := rfl

@[simp, grind =]
theorem ofSeq_toSeq (x : WeightedSupSpace p hp) : ofSeq (toSeq x) = x := rfl

@[ext]
theorem ext {x y : WeightedSupSpace p hp} (h : toSeq x = toSeq y) : x = y := toSeq.injective h

/-- Additive commutative group structure on `WeightedSupSpace p hp` transported from
`Set.Icc (1 : ℤ) n → ℝ`. -/
instance instAddCommGroup : AddCommGroup (WeightedSupSpace p hp) := toSeq.addCommGroup

/-- Real vector space structure on `WeightedSupSpace p hp` transported from
`Set.Icc (1 : ℤ) n → ℝ`. -/
instance instModule : Module ℝ (WeightedSupSpace p hp) := toSeq.addEquiv.module ℝ

/-- Canonical `ℝ`-linear equivalence `WeightedSupSpace p hp ≃ₗ[ℝ] (Set.Icc (1 : ℤ) n → ℝ)`. -/
def linearEquiv (p : Set.Icc (1 : ℤ) n → ℝ) (hp : ∀ i, 0 < p i) :
    WeightedSupSpace p hp ≃ₗ[ℝ] (Set.Icc (1 : ℤ) n → ℝ) :=
  toSeq.addEquiv.linearEquiv ℝ

@[simp, grind =]
theorem linearEquiv_apply (p : Set.Icc (1 : ℤ) n → ℝ) (hp : ∀ i, 0 < p i)
    (x : WeightedSupSpace p hp) : linearEquiv p hp x = toSeq x := rfl

@[simp, grind =]
theorem linearEquiv_symm_apply (p : Set.Icc (1 : ℤ) n → ℝ) (hp : ∀ i, 0 < p i)
    (a : Set.Icc (1 : ℤ) n → ℝ) : (linearEquiv p hp).symm a = ofSeq a := rfl

@[simp, grind =]
theorem toSeq_zero : toSeq (0 : WeightedSupSpace p hp) = 0 := rfl

@[simp, grind =]
theorem toSeq_add (x y : WeightedSupSpace p hp) : toSeq (x + y) = toSeq x + toSeq y := rfl

@[simp, grind =]
theorem toSeq_neg (x : WeightedSupSpace p hp) : toSeq (-x) = -toSeq x := rfl

@[simp, grind =]
theorem toSeq_sub (x y : WeightedSupSpace p hp) : toSeq (x - y) = toSeq x - toSeq y := rfl

@[simp, grind =]
theorem toSeq_smul (c : ℝ) (x : WeightedSupSpace p hp) : toSeq (c • x) = c • toSeq x := rfl

@[simp, grind =]
theorem ofSeq_zero : ofSeq (p := p) (hp := hp) 0 = 0 := rfl

@[simp, grind =]
theorem ofSeq_add (a b : Set.Icc (1 : ℤ) n → ℝ) :
    ofSeq (p := p) (hp := hp) (a + b) = ofSeq a + ofSeq b := rfl

@[simp, grind =]
theorem ofSeq_neg (a : Set.Icc (1 : ℤ) n → ℝ) :
    ofSeq (p := p) (hp := hp) (-a) = -ofSeq a := rfl

@[simp, grind =]
theorem ofSeq_sub (a b : Set.Icc (1 : ℤ) n → ℝ) :
    ofSeq (p := p) (hp := hp) (a - b) = ofSeq a - ofSeq b := rfl

@[simp, grind =]
theorem ofSeq_smul (c : ℝ) (a : Set.Icc (1 : ℤ) n → ℝ) :
    ofSeq (p := p) (hp := hp) (c • a) = c • ofSeq a := rfl

/-- Coordinatewise rescaling `ℝ`-linear isomorphism `x ↦ (i ↦ p_i⁻¹ x_i)` from
`WeightedSupSpace p hp` onto `(Set.Icc (1 : ℤ) n → ℝ)`. -/
noncomputable def scaleLinearEquiv (p : Set.Icc (1 : ℤ) n → ℝ) (hp : ∀ i, 0 < p i) :
    WeightedSupSpace p hp ≃ₗ[ℝ] (Set.Icc (1 : ℤ) n → ℝ) :=
  (linearEquiv p hp).trans
    { toFun := fun a i ↦ (p i)⁻¹ * a i
      map_add' := fun a b ↦ by ext i; simp [mul_add]
      map_smul' := fun c a ↦ by ext i; simp [mul_left_comm]
      invFun := fun b i ↦ p i * b i
      left_inv := fun a ↦ by ext i; dsimp only; exact mul_inv_cancel_left₀ (hp i).ne' (a i)
      right_inv := fun b ↦ by ext i; dsimp only; exact inv_mul_cancel_left₀ (hp i).ne' (b i) }

@[simp, grind =]
theorem scaleLinearEquiv_apply (p : Set.Icc (1 : ℤ) n → ℝ) (hp : ∀ i, 0 < p i)
    (x : WeightedSupSpace p hp) (i : Set.Icc (1 : ℤ) n) :
    scaleLinearEquiv p hp x i = (p i)⁻¹ * toSeq x i :=
  rfl

@[simp, grind =]
theorem scaleLinearEquiv_symm_apply (p : Set.Icc (1 : ℤ) n → ℝ) (hp : ∀ i, 0 < p i)
    (b : Set.Icc (1 : ℤ) n → ℝ) (i : Set.Icc (1 : ℤ) n) :
    toSeq ((scaleLinearEquiv p hp).symm b) i = p i * b i :=
  rfl

/-- Normed additive commutative group structure on `WeightedSupSpace p hp` induced from the
standard `Pi` supremum norm via `x ↦ (i ↦ p_i⁻¹ x_i)`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedSupSpace p hp) :=
  NormedAddCommGroup.induced (WeightedSupSpace p hp) (Set.Icc (1 : ℤ) n → ℝ)
    (scaleLinearEquiv p hp).toLinearMap (scaleLinearEquiv p hp).injective

/-- Real normed vector space structure on `WeightedSupSpace p hp`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (WeightedSupSpace p hp) :=
  NormedSpace.induced ℝ (WeightedSupSpace p hp) (Set.Icc (1 : ℤ) n → ℝ)
    (scaleLinearEquiv p hp).toLinearMap

/-- The norm on `WeightedSupSpace p hp` coincides with `weightedSupNorm p (toSeq x)`. -/
@[simp, grind =]
theorem norm_eq_weightedSupNorm (x : WeightedSupSpace p hp) :
    ‖x‖ = weightedSupNorm p (toSeq x) := by
  change ‖scaleLinearEquiv p hp x‖ = weightedSupNorm p (toSeq x)
  have hterm : ∀ i : Set.Icc (1 : ℤ) n,
      ‖scaleLinearEquiv p hp x i‖ = (p i)⁻¹ * |toSeq x i| := fun i ↦ by
    rw [Real.norm_eq_abs, scaleLinearEquiv_apply, abs_mul, abs_of_pos (inv_pos.mpr (hp i))]
  rw [weightedSupNorm_def]
  split_ifs with hne
  · apply le_antisymm
    · have ⟨i₀, hi₀⟩ := hne
      have hsup_nonneg : 0 ≤ Finset.univ.sup' hne (fun i ↦ (p i)⁻¹ * |toSeq x i|) :=
        le_trans (mul_nonneg (inv_nonneg.mpr (hp i₀).le) (abs_nonneg _))
          (Finset.le_sup' (fun i ↦ (p i)⁻¹ * |toSeq x i|) hi₀)
      rw [pi_norm_le_iff_of_nonneg hsup_nonneg]
      intro i
      rw [hterm i]
      exact Finset.le_sup' (fun j ↦ (p j)⁻¹ * |toSeq x j|) (Finset.mem_univ i)
    · refine (Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_
      rw [← hterm i]
      exact norm_le_pi_norm (scaleLinearEquiv p hp x) i
  · rw [Pi.norm_def]
    have hempty : (Finset.univ : Finset (Set.Icc (1 : ℤ) n)) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

/-- The metric distance on `WeightedSupSpace p hp` equals
`weightedSupNorm p (toSeq x - toSeq y)`. -/
theorem dist_eq_weightedSupNorm (x y : WeightedSupSpace p hp) :
    dist x y = weightedSupNorm p (toSeq x - toSeq y) := by
  rw [dist_eq_norm, norm_eq_weightedSupNorm, toSeq_sub]

/-- Finite-dimensionality of `WeightedSupSpace p hp` over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (WeightedSupSpace p hp) :=
  Module.Finite.equiv (linearEquiv p hp).symm

/-- `WeightedSupSpace p hp` has real dimension `n`. -/
theorem finrank_eq (p : Set.Icc (1 : ℤ) n → ℝ) (hp : ∀ i, 0 < p i) :
    Module.finrank ℝ (WeightedSupSpace p hp) = n := by
  rw [(linearEquiv p hp).finrank_eq, (finIntervalSeqLinearEquiv n).symm.finrank_eq,
    Module.finrank_fin_fun]

/-- Completeness of `(ℝ^n, ‖·‖_p)`: `WeightedSupSpace p hp` is a Banach space. -/
noncomputable instance instCompleteSpace : CompleteSpace (WeightedSupSpace p hp) :=
  completeSpace_congr
    ({ (scaleLinearEquiv p hp).toEquiv with
       uniformContinuous_toFun := uniformContinuous_iff_le_comap.mpr le_rfl
       uniformContinuous_invFun := uniformContinuous_comap'
         (uniformContinuous_id.congr fun b ↦ Prod.ext
           ((scaleLinearEquiv p hp).apply_symm_apply b.1).symm
           ((scaleLinearEquiv p hp).apply_symm_apply b.2).symm) } :
      WeightedSupSpace p hp ≃ᵤ (Set.Icc (1 : ℤ) n → ℝ)).isUniformEmbedding |>.mpr inferInstance

end Basic

end WeightedSupSpace

/-- The nonlinear approximate-convexity self-map `𝓣_γ` viewed as an operator on the weighted
Banach space `WeightedSupSpace p hp`. -/
noncomputable def approxConvexWeightedMap {n : ℕ} (p : Set.Icc (1 : ℤ) n → ℝ)
    (hp : ∀ i, 0 < p i) (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ) :
    WeightedSupSpace p hp → WeightedSupSpace p hp :=
  fun x ↦ WeightedSupSpace.ofSeq (approxConvexMap γ (WeightedSupSpace.toSeq x))

/-- Definitional unfolding of `approxConvexWeightedMap`. -/
theorem approxConvexWeightedMap_def {n : ℕ} (p : Set.Icc (1 : ℤ) n → ℝ)
    (hp : ∀ i, 0 < p i) (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ)
    (x : WeightedSupSpace p hp) :
    approxConvexWeightedMap p hp γ x =
      WeightedSupSpace.ofSeq (approxConvexMap γ (WeightedSupSpace.toSeq x)) :=
  rfl

@[simp, grind =]
theorem toSeq_approxConvexWeightedMap {n : ℕ} (p : Set.Icc (1 : ℤ) n → ℝ)
    (hp : ∀ i, 0 < p i) (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ)
    (x : WeightedSupSpace p hp) :
    WeightedSupSpace.toSeq (approxConvexWeightedMap p hp γ x) =
      approxConvexMap γ (WeightedSupSpace.toSeq x) :=
  rfl

@[simp, grind =]
theorem approxConvexWeightedMap_ofSeq {n : ℕ} (p : Set.Icc (1 : ℤ) n → ℝ)
    (hp : ∀ i, 0 < p i) (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ)
    (a : Set.Icc (1 : ℤ) n → ℝ) :
    approxConvexWeightedMap p hp γ (WeightedSupSpace.ofSeq a) =
      WeightedSupSpace.ofSeq (approxConvexMap γ a) :=
  rfl

/-! ### Chebyshev Lipschitz Modulus and Contraction Criterion -/

/-- The maximal zero-extended neighbor average ratio
`q := max_{1 ≤ i ≤ n} (p̃_{i - 1} + p̃_{i + 1}) / (2 p_i)` associated to a sequence `p` on
`{1, …, n}` (`1 ≤ n`), where `p̃ = zeroExtendSeq p`. -/
noncomputable def maxZeroExtendRatio {n : ℕ} (hn : 1 ≤ n) (p : Set.Icc (1 : ℤ) n → ℝ) : ℝ :=
  (Finset.univ : Finset (Set.Icc (1 : ℤ) n)).sup'
    (Finset.univ_nonempty_iff.mpr
      ⟨⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hn⟩⟩⟩)
    (fun i ↦
      (zeroExtendSeq p ⟨i.1 - 1, Set.mem_Icc.mpr ⟨by have := i.2.1; omega,
          by have := i.2.2; omega⟩⟩ +
        zeroExtendSeq p ⟨i.1 + 1, Set.mem_Icc.mpr ⟨by have := i.2.1; omega,
          by have := i.2.2; omega⟩⟩) /
        (2 * p i))

/-- Definitional unfolding of `maxZeroExtendRatio`. -/
theorem maxZeroExtendRatio_def {n : ℕ} (hn : 1 ≤ n) (p : Set.Icc (1 : ℤ) n → ℝ) :
    maxZeroExtendRatio hn p =
      (Finset.univ : Finset (Set.Icc (1 : ℤ) n)).sup'
        (Finset.univ_nonempty_iff.mpr
          ⟨⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hn⟩⟩⟩)
        (fun i ↦
          (zeroExtendSeq p ⟨i.1 - 1, Set.mem_Icc.mpr ⟨by have := i.2.1; omega,
              by have := i.2.2; omega⟩⟩ +
            zeroExtendSeq p ⟨i.1 + 1, Set.mem_Icc.mpr ⟨by have := i.2.1; omega,
              by have := i.2.2; omega⟩⟩) /
            (2 * p i)) :=
  rfl

/-- For `1 ≤ n` and a positive sequence `p` on `{1, …, n}`, `maxZeroExtendRatio hn p ≤ q` holds if
and only if `zeroExtendSeq p` is `q`-concave on `{0, …, n + 1}`. -/
theorem maxZeroExtendRatio_le_iff_isQConcave {n : ℕ} (hn : 1 ≤ n)
    {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    maxZeroExtendRatio hn p ≤ q ↔ IsQConcave q (zeroExtendSeq p) := by
  rw [maxZeroExtendRatio_def, isQConcave_def]
  constructor
  · intro h i hi
    have hi' : i ∈ Set.Icc (1 : ℤ) n := Set.mem_Icc.mpr ⟨by have := hi.1; omega,
      by have := hi.2; omega⟩
    have hle := (Finset.sup'_le_iff _ _).mp h ⟨i, hi'⟩ (Finset.mem_univ _)
    have hpos : 0 < 2 * p ⟨i, hi'⟩ := mul_pos two_pos (hp ⟨i, hi'⟩)
    have hmul := (div_le_iff₀ hpos).mp hle
    have hmid : zeroExtendSeq p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ =
        p ⟨i, hi'⟩ := zeroExtendSeq_of_mem_Icc p hi'
    rw [hmid]
    linarith
  · intro h
    refine (Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_
    have hi : i.1 ∈ Set.Icc ((0 : ℤ) + 1) (((n : ℤ) + 1) - 1) :=
      Set.mem_Icc.mpr ⟨by have := i.2.1; omega, by have := i.2.2; omega⟩
    have hrec := h i.1 hi
    have hmid : zeroExtendSeq p ⟨i.1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ = p i :=
      zeroExtendSeq_of_mem_Icc p i.2
    rw [hmid] at hrec
    exact (div_le_iff₀ (mul_pos two_pos (hp i))).mpr (by linarith)

/-- For `1 ≤ n` and a positive sequence `p` on `{1, …, n}`, `zeroExtendSeq p` is `q`-concave with
`q = maxZeroExtendRatio hn p`. -/
theorem isQConcave_zeroExtendSeq_maxZeroExtendRatio {n : ℕ} (hn : 1 ≤ n)
    {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i) :
    IsQConcave (maxZeroExtendRatio hn p) (zeroExtendSeq p) :=
  (maxZeroExtendRatio_le_iff_isQConcave hn hp _).mp le_rfl

private lemma sum_Icc_one_nat_eq_sum_Icc_zero_sub_one (n : ℕ) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) n, f (i - 1) = ∑ k ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1), f k := by
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

private lemma sum_Icc_zero_nat_eq_of_zero_left {n : ℕ} {g : ℤ → ℝ} (hg0 : g 0 = 0) :
    ∑ k ∈ Finset.Icc (0 : ℤ) n, g k = ∑ k ∈ Finset.Icc (1 : ℤ) n, g k := by
  have hIcc : Finset.Icc (0 : ℤ) n = insert (0 : ℤ) (Finset.Icc (1 : ℤ) n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert, hg0, zero_add]
  simp only [Finset.mem_Icc]
  omega

private lemma sum_Icc_zero_nat_eq_of_zero_right {n : ℕ} {g : ℤ → ℝ} (hgn : g n = 0) :
    ∑ k ∈ Finset.Icc (0 : ℤ) n, g k = ∑ k ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1), g k := by
  have hIcc : Finset.Icc (0 : ℤ) n = insert (n : ℤ) (Finset.Icc (0 : ℤ) ((n : ℤ) - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert, hgn, zero_add]
  simp only [Finset.mem_Icc]
  omega

private lemma cos_pi_div_le_of_isQConcave_zeroExtendSeq {n : ℕ} (hn : 1 ≤ n)
    {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i) {q : ℝ}
    (hq : IsQConcave q (zeroExtendSeq p)) :
    Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ q := by
  let θ : ℝ := Real.pi / ((n : ℝ) + 1)
  let s : ℤ → ℝ := fun k ↦ Real.sin ((k : ℝ) * θ)
  let P : ℤ → ℝ := fun k ↦ if hk : k ∈ Set.Icc (1 : ℤ) n then p ⟨k, hk⟩ else 0
  have hP0 : P 0 = 0 := by simp [P]
  have hPn1 : P ((n : ℤ) + 1) = 0 := by
    dsimp [P]
    split_ifs with hm
    · exfalso; have := hm.2; omega
    · rfl
  have hs0 : s 0 = 0 := by simp [s]
  have hsn1 : s ((n : ℤ) + 1) = 0 := by
    dsimp [s, θ]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, mul_div_cancel₀ _ hne, Real.sin_pi]
  have hs_pos : ∀ k ∈ Finset.Icc (1 : ℤ) n, 0 < s k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    dsimp [s, θ]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hk_pos (div_pos Real.pi_pos hden)
    · rw [← mul_div_assoc, div_lt_iff₀ hden]
      nlinarith [Real.pi_pos]
  have hrec_P : ∀ i ∈ Finset.Icc (1 : ℤ) n,
      (P (i - 1) + P (i + 1)) * s i ≤ 2 * q * P i * s i := by
    intro i hi
    have hsi : 0 < s i := hs_pos i hi
    have hi' : i ∈ Set.Icc (1 : ℤ) n := Finset.mem_Icc.mp hi
    have hi_int : i ∈ Set.Icc ((0 : ℤ) + 1) (((n : ℤ) + 1) - 1) :=
      Set.mem_Icc.mpr ⟨by have := hi'.1; omega, by have := hi'.2; omega⟩
    have hconc := (isQConcave_def q (zeroExtendSeq p)).mp hq i hi_int
    have h1 : zeroExtendSeq p ⟨i - 1, ⟨by have := hi_int.1; omega, by have := hi_int.2; omega⟩⟩ =
        P (i - 1) := rfl
    have h2 : zeroExtendSeq p ⟨i + 1, ⟨by have := hi_int.1; omega, by have := hi_int.2; omega⟩⟩ =
        P (i + 1) := rfl
    have h3 : zeroExtendSeq p ⟨i, ⟨by have := hi_int.1; omega, by have := hi_int.2; omega⟩⟩ =
        P i := rfl
    rw [h1, h2, h3] at hconc
    exact mul_le_mul_of_nonneg_right hconc hsi.le
  have hsum_ineq : ∑ i ∈ Finset.Icc (1 : ℤ) n, (P (i - 1) + P (i + 1)) * s i ≤
      ∑ i ∈ Finset.Icc (1 : ℤ) n, 2 * q * P i * s i :=
    Finset.sum_le_sum hrec_P
  have hshift1 : ∑ i ∈ Finset.Icc (1 : ℤ) n, P (i - 1) * s i =
      ∑ k ∈ Finset.Icc (1 : ℤ) n, P k * s (k + 1) := by
    have hbij := sum_Icc_one_nat_eq_sum_Icc_zero_sub_one n (fun k ↦ P k * s (k + 1))
    simp only [sub_add_cancel] at hbij
    rw [hbij, ← sum_Icc_zero_nat_eq_of_zero_right (by rw [hsn1, mul_zero]),
      sum_Icc_zero_nat_eq_of_zero_left (by rw [hP0, zero_mul])]
  have hshift2 : ∑ i ∈ Finset.Icc (1 : ℤ) n, P (i + 1) * s i =
      ∑ k ∈ Finset.Icc (1 : ℤ) n, P k * s (k - 1) := by
    have hbij := sum_Icc_one_nat_eq_sum_Icc_zero_sub_one n (fun k ↦ P (k + 1) * s k)
    simp only [sub_add_cancel] at hbij
    rw [← sum_Icc_zero_nat_eq_of_zero_left (by rw [hs0, mul_zero]),
      sum_Icc_zero_nat_eq_of_zero_right (by rw [hPn1, zero_mul]), ← hbij]
  have htrig : ∀ k : ℤ, s (k - 1) + s (k + 1) = 2 * Real.cos θ * s k := fun k ↦ by
    dsimp [s]
    rw [Int.cast_sub, Int.cast_add, Int.cast_one, sub_mul, add_mul, one_mul,
      Real.sin_sub, Real.sin_add]
    ring
  have hlhs : ∑ i ∈ Finset.Icc (1 : ℤ) n, (P (i - 1) + P (i + 1)) * s i =
      2 * Real.cos θ * ∑ k ∈ Finset.Icc (1 : ℤ) n, P k * s k := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, hshift1, hshift2, ← Finset.sum_add_distrib]
    calc
      ∑ k ∈ Finset.Icc (1 : ℤ) n, (P k * s (k + 1) + P k * s (k - 1))
        = ∑ k ∈ Finset.Icc (1 : ℤ) n, P k * (s (k - 1) + s (k + 1)) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.Icc (1 : ℤ) n, 2 * Real.cos θ * (P k * s k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [htrig k]; ring
      _ = 2 * Real.cos θ * ∑ k ∈ Finset.Icc (1 : ℤ) n, P k * s k :=
          (Finset.mul_sum _ _ _).symm
  have hrhs : ∑ i ∈ Finset.Icc (1 : ℤ) n, 2 * q * P i * s i =
      2 * q * ∑ k ∈ Finset.Icc (1 : ℤ) n, P k * s k := by
    simp_rw [mul_assoc (2 * q)]
    exact (Finset.mul_sum _ _ _).symm
  rw [hlhs, hrhs] at hsum_ineq
  have hS_pos : 0 < ∑ k ∈ Finset.Icc (1 : ℤ) n, P k * s k := by
    refine Finset.sum_pos (fun k hk ↦ ?_)
      (Finset.nonempty_Icc.mpr (by exact_mod_cast hn))
    have hk' : k ∈ Set.Icc (1 : ℤ) n := Finset.mem_Icc.mp hk
    have hPk : P k = p ⟨k, hk'⟩ := by simp only [P, hk', ↓reduceDIte]
    rw [hPk]
    exact mul_pos (hp ⟨k, hk'⟩) (hs_pos k hk)
  nlinarith

/-- For any `1 ≤ n` and positive sequence `p` on `{1, …, n}`, the maximal zero-extended neighbor
ratio satisfies `cos(π / (n + 1)) ≤ maxZeroExtendRatio hn p`. -/
theorem cos_pi_div_le_maxZeroExtendRatio {n : ℕ} (hn : 1 ≤ n)
    {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i) :
    Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ maxZeroExtendRatio hn p :=
  cos_pi_div_le_of_isQConcave_zeroExtendSeq hn hp
    (isQConcave_zeroExtendSeq_maxZeroExtendRatio hn hp)

private lemma cos_pi_div_nat_add_one_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv_nonneg : 0 ≤ Real.pi / ((n : ℝ) + 1) := div_nonneg Real.pi_pos.le (by positivity)
  apply Real.cos_nonneg_of_mem_Icc
  refine ⟨by linarith [Real.pi_pos], ?_⟩
  rw [div_le_div_iff₀ (by positivity) two_pos]
  nlinarith [Real.pi_pos]

/-- For `1 ≤ n` and a positive sequence `p` on `{1, …, n}`, `0 ≤ maxZeroExtendRatio hn p`. -/
theorem maxZeroExtendRatio_nonneg {n : ℕ} (hn : 1 ≤ n)
    {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i) :
    0 ≤ maxZeroExtendRatio hn p :=
  (cos_pi_div_nat_add_one_nonneg hn).trans (cos_pi_div_le_maxZeroExtendRatio hn hp)

/-- The Chebyshev Lipschitz modulus `q*` associated to `n : ℕ` and `q : ℝ`: `q` if `q ≤ 1`, and
`T_{⌊(n + 1) / 2⌋}(q)` if `1 < q`. -/
noncomputable def chebyshevLipschitzModulus (n : ℕ) (q : ℝ) : ℝ :=
  if q ≤ 1 then q else (Polynomial.Chebyshev.T ℝ ((n + 1) / 2 : ℕ)).eval q

/-- Definitional unfolding of `chebyshevLipschitzModulus`. -/
theorem chebyshevLipschitzModulus_def (n : ℕ) (q : ℝ) :
    chebyshevLipschitzModulus n q =
      if q ≤ 1 then q else (Polynomial.Chebyshev.T ℝ ((n + 1) / 2 : ℕ)).eval q :=
  rfl

@[simp, grind =]
theorem chebyshevLipschitzModulus_of_le_one (n : ℕ) {q : ℝ} (hq : q ≤ 1) :
    chebyshevLipschitzModulus n q = q := by
  simp only [chebyshevLipschitzModulus_def, hq, ↓reduceIte]

@[simp, grind =]
theorem chebyshevLipschitzModulus_of_one_lt (n : ℕ) {q : ℝ} (hq : 1 < q) :
    chebyshevLipschitzModulus n q = (Polynomial.Chebyshev.T ℝ ((n + 1) / 2 : ℕ)).eval q := by
  simp only [chebyshevLipschitzModulus_def, not_le.mpr hq, ↓reduceIte]

/-- For `1 ≤ n` and `cos(π / (n + 1)) ≤ q`, `chebyshevLipschitzModulus n q` equals
`max_{1 ≤ j ≤ ⌊(n + 1) / 2⌋} T_j(q)`. -/
theorem chebyshevLipschitzModulus_eq_sup' {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq : Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ q) :
    chebyshevLipschitzModulus n q =
      (Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ)).sup'
        (Finset.nonempty_Icc.mpr (by omega))
        (fun j ↦ (Polynomial.Chebyshev.T ℝ j).eval q) := by
  let s : Finset ℤ := Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ)
  have h1_mem : (1 : ℤ) ∈ s := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have hm_mem : (((n + 1) / 2 : ℕ) : ℤ) ∈ s := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · rw [chebyshevLipschitzModulus_of_le_one n hq_lt.le]
    apply le_antisymm
    · have heval1 : (Polynomial.Chebyshev.T ℝ 1).eval q = q := by simp
      nth_rw 1 [← heval1]
      exact Finset.le_sup' (fun j ↦ (Polynomial.Chebyshev.T ℝ j).eval q) h1_mem
    · refine (Finset.sup'_le_iff _ _).mpr fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      lift j to ℕ using (by omega)
      have hj1 : 1 ≤ j := by exact_mod_cast hj.1
      have hj2 : j ≤ (n + 1) / 2 := by exact_mod_cast hj.2
      have hq0 : 0 ≤ q := (cos_pi_div_nat_add_one_nonneg hn).trans hq
      have htau : n + 1 ≤ chebyshevTau q := by
        refine le_chebyshevTau_of_cos_pi_div_le (by omega) ?_ hq_lt
        simpa [Nat.cast_add, Nat.cast_one] using hq
      have hanti := (strictAntiOn_eval_T_Icc_chebyshevTau hq0 hq_lt).antitoneOn
      have hle := hanti (Set.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
        (Set.mem_Icc.mpr ⟨hj1, by omega⟩) hj1
      simpa using hle
  · rw [chebyshevLipschitzModulus_of_le_one n le_rfl]
    apply le_antisymm
    · have heval1 : (Polynomial.Chebyshev.T ℝ 1).eval (1 : ℝ) = 1 := by simp
      nth_rw 1 [← heval1]
      exact Finset.le_sup' (fun j ↦ (Polynomial.Chebyshev.T ℝ j).eval (1 : ℝ)) h1_mem
    · refine (Finset.sup'_le_iff _ _).mpr fun j _ ↦ ?_
      simp
  · rw [chebyshevLipschitzModulus_of_one_lt n hq_gt]
    apply le_antisymm
    · exact Finset.le_sup' (fun j ↦ (Polynomial.Chebyshev.T ℝ j).eval q) hm_mem
    · refine (Finset.sup'_le_iff _ _).mpr fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      lift j to ℕ using (by omega)
      have hj2 : j ≤ (n + 1) / 2 := by exact_mod_cast hj.2
      exact (strictMono_eval_T_of_one_lt hq_gt).monotone hj2

/-- For `1 ≤ n`, `cos(π / (n + 1)) ≤ q`, and `j ∈ {1, …, ⌊(n + 1) / 2⌋}`, we have
`T_j(q) ≤ chebyshevLipschitzModulus n q`. -/
theorem eval_T_le_chebyshevLipschitzModulus {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq : Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ q) {j : ℤ}
    (hj : j ∈ Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ)) :
    (Polynomial.Chebyshev.T ℝ j).eval q ≤ chebyshevLipschitzModulus n q := by
  rw [chebyshevLipschitzModulus_eq_sup' hn hq]
  exact Finset.le_sup' (fun k ↦ (Polynomial.Chebyshev.T ℝ k).eval q) (Finset.mem_Icc.mpr hj)

/-- For `1 ≤ n` and `cos(π / (n + 1)) ≤ q`, `0 ≤ chebyshevLipschitzModulus n q`. -/
theorem chebyshevLipschitzModulus_nonneg {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq : Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ q) :
    0 ≤ chebyshevLipschitzModulus n q := by
  have h1 : (1 : ℤ) ∈ Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) := Set.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have hle := eval_T_le_chebyshevLipschitzModulus hn hq h1
  have heval1 : (Polynomial.Chebyshev.T ℝ 1).eval q = q := by simp
  rw [heval1] at hle
  exact ((cos_pi_div_nat_add_one_nonneg hn).trans hq).trans hle

/-- For `1 ≤ n` and any positive sequence `p` on `{1, …, n}`,
`0 ≤ chebyshevLipschitzModulus n (maxZeroExtendRatio hn p)`. -/
theorem chebyshevLipschitzModulus_maxZeroExtendRatio_nonneg {n : ℕ} (hn : 1 ≤ n)
    {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i) :
    0 ≤ chebyshevLipschitzModulus n (maxZeroExtendRatio hn p) :=
  chebyshevLipschitzModulus_nonneg hn (cos_pi_div_le_maxZeroExtendRatio hn hp)

private lemma cos_pi_div_lt_of_le_nat {n : ℕ} {j : ℤ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    Real.cos (Real.pi / (j : ℝ)) < Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hjn_r : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
  apply Real.strictAntiOn_cos
  · exact Set.mem_Icc.mpr ⟨div_nonneg Real.pi_pos.le (by positivity),
      div_le_self Real.pi_pos.le (by linarith)⟩
  · exact Set.mem_Icc.mpr ⟨div_nonneg Real.pi_pos.le (by linarith),
      div_le_self Real.pi_pos.le hj1_r⟩
  · exact div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)

/-- Weighted supremum norm Lipschitz estimate for `approxConvexMap γ`: for `1 ≤ n` and any positive
sequence `p` on `{1, …, n}`, `‖𝓣_γ(a) - 𝓣_γ(b)‖_p ≤ q* ‖a - b‖_p` where
`q* = chebyshevLipschitzModulus n (maxZeroExtendRatio hn p)`. -/
theorem weightedSupNorm_approxConvexMap_sub_le {n : ℕ} (hn : 1 ≤ n)
    {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i)
    (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ)
    (a b : Set.Icc (1 : ℤ) n → ℝ) :
    weightedSupNorm p (approxConvexMap γ a - approxConvexMap γ b) ≤
      chebyshevLipschitzModulus n (maxZeroExtendRatio hn p) * weightedSupNorm p (a - b) := by
  set q : ℝ := maxZeroExtendRatio hn p
  set qstar : ℝ := chebyshevLipschitzModulus n q
  have hq_cos : Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ q :=
    cos_pi_div_le_maxZeroExtendRatio hn hp
  have hq_conc : IsQConcave q (zeroExtendSeq p) :=
    isQConcave_zeroExtendSeq_maxZeroExtendRatio hn hp
  have hnorm_nonneg : 0 ≤ weightedSupNorm p (a - b) := weightedSupNorm_nonneg hp (a - b)
  rw [weightedSupNorm_eq_sup' hn]
  refine (Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_
  let s := (Finset.Icc (1 : ℤ) (min i.1 ((n : ℤ) + 1 - i.1))).attach
  let hs : s.Nonempty :=
    Finset.attach_nonempty_iff.mpr
      (Finset.nonempty_Icc.mpr (le_min i.2.1 (by have := i.2.2; omega)))
  let term (c : Set.Icc (1 : ℤ) n → ℝ)
      (j : {j // j ∈ Finset.Icc (1 : ℤ) (min i.1 ((n : ℤ) + 1 - i.1))}) : ℝ :=
    (zeroExtendSeq c ⟨i.1 - j.1,
        Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp j.2).2; omega,
          by have := i.2.2; have := (Finset.mem_Icc.mp j.2).1; omega⟩⟩ +
      zeroExtendSeq c ⟨i.1 + j.1,
        Set.mem_Icc.mpr ⟨by have := i.2.1; have := (Finset.mem_Icc.mp j.2).1; omega,
          by have := (Finset.mem_Icc.mp j.2).2; omega⟩⟩) / 2 +
      γ ⟨j.1, Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp j.2).1,
        by have := (Finset.mem_Icc.mp j.2).2; omega⟩⟩
  let fa := term a
  let fb := term b
  have hpi_pos : 0 < p i := hp i
  have hinf_lip : |approxConvexMap γ a i - approxConvexMap γ b i| ≤
      s.sup' hs (fun j ↦ |fa j - fb j|) :=
    abs_finset_inf'_sub_le_sup' hs fa fb
  have hsup_bound : s.sup' hs (fun j ↦ |fa j - fb j|) ≤
      p i * (qstar * weightedSupNorm p (a - b)) := by
    refine (Finset.sup'_le_iff _ _).mpr fun j _ ↦ ?_
    have hj_mem := Finset.mem_Icc.mp j.2
    let imj : Set.Icc (0 : ℤ) ((n : ℤ) + 1) :=
      ⟨i.1 - j.1, Set.mem_Icc.mpr ⟨by have := hj_mem.2; omega,
        by have := i.2.2; have := hj_mem.1; omega⟩⟩
    let ipj : Set.Icc (0 : ℤ) ((n : ℤ) + 1) :=
      ⟨i.1 + j.1, Set.mem_Icc.mpr ⟨by have := i.2.1; have := hj_mem.1; omega,
        by have := hj_mem.2; omega⟩⟩
    have hdiff : fa j - fb j =
        (zeroExtendSeq (a - b) imj + zeroExtendSeq (a - b) ipj) / 2 := by
      dsimp [fa, fb, imj, ipj]
      rw [zeroExtendSeq_sub, zeroExtendSeq_sub]
      ring
    have habs_le : |fa j - fb j| ≤
        ((zeroExtendSeq p imj + zeroExtendSeq p ipj) / 2) * weightedSupNorm p (a - b) := by
      rw [hdiff, abs_div, Nat.abs_ofNat]
      have htri := abs_add_le (zeroExtendSeq (a - b) imj) (zeroExtendSeq (a - b) ipj)
      have hb1 := abs_zeroExtendSeq_le_mul_weightedSupNorm hp (a - b) imj
      have hb2 := abs_zeroExtendSeq_le_mul_weightedSupNorm hp (a - b) ipj
      linarith
    have hcos_lt : Real.cos (Real.pi / (j.1 : ℝ)) < q :=
      (cos_pi_div_lt_of_le_nat hj_mem.1
        (by have := i.2.2; have := hj_mem.2; omega)).trans_le hq_cos
    have hcheb := hq_conc.sub_add_add_le_two_mul_eval_T
      (i := i.1) (Set.mem_Icc.mpr ⟨by have := i.2.1; omega, by have := i.2.2; omega⟩)
      (j := j.1) (Set.mem_Icc.mpr ⟨hj_mem.1, by have := hj_mem.2; omega⟩) hcos_lt
    have hpi_ext : zeroExtendSeq p ⟨i.1, ⟨by have := i.2.1; omega, by have := i.2.2; omega⟩⟩ =
        p i := zeroExtendSeq_of_mem_Icc p i.2
    rw [hpi_ext] at hcheb
    have hT_le : (Polynomial.Chebyshev.T ℝ j.1).eval q ≤ qstar :=
      eval_T_le_chebyshevLipschitzModulus hn hq_cos
        (Set.mem_Icc.mpr ⟨hj_mem.1, by have := hj_mem.2; omega⟩)
    have hp_sum_le : (zeroExtendSeq p imj + zeroExtendSeq p ipj) / 2 ≤ p i * qstar := by
      have h1 : (zeroExtendSeq p imj + zeroExtendSeq p ipj) / 2 ≤
          p i * (Polynomial.Chebyshev.T ℝ j.1).eval q := by
        dsimp [imj, ipj]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hT_le hpi_pos.le)
    calc
      |fa j - fb j| ≤ ((zeroExtendSeq p imj + zeroExtendSeq p ipj) / 2) *
          weightedSupNorm p (a - b) := habs_le
      _ ≤ (p i * qstar) * weightedSupNorm p (a - b) :=
          mul_le_mul_of_nonneg_right hp_sum_le hnorm_nonneg
      _ = p i * (qstar * weightedSupNorm p (a - b)) := mul_assoc _ _ _
  have hcomb : |approxConvexMap γ a i - approxConvexMap γ b i| ≤
      p i * (qstar * weightedSupNorm p (a - b)) :=
    hinf_lip.trans hsup_bound
  calc
    (p i)⁻¹ * |approxConvexMap γ a i - approxConvexMap γ b i|
      ≤ (p i)⁻¹ * (p i * (qstar * weightedSupNorm p (a - b))) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hpi_pos.le)
    _ = qstar * weightedSupNorm p (a - b) := inv_mul_cancel_left₀ hpi_pos.ne' _

/-- For `1 ≤ n`, any positive sequence `p` on `{1, …, n}`, and any `γ`, the operator
`approxConvexWeightedMap p hp γ` is `q*`-Lipschitz on `(ℝ^n, ‖·‖_p)`, where
`q* = chebyshevLipschitzModulus n (maxZeroExtendRatio hn p)`. -/
theorem lipschitzWith_approxConvexWeightedMap {n : ℕ} (hn : 1 ≤ n)
    {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i)
    (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ) :
    LipschitzWith (Real.toNNReal (chebyshevLipschitzModulus n (maxZeroExtendRatio hn p)))
      (approxConvexWeightedMap p hp γ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (chebyshevLipschitzModulus_maxZeroExtendRatio_nonneg hn hp),
    WeightedSupSpace.dist_eq_weightedSupNorm, WeightedSupSpace.dist_eq_weightedSupNorm,
    toSeq_approxConvexWeightedMap, toSeq_approxConvexWeightedMap]
  exact weightedSupNorm_approxConvexMap_sub_le hn hp γ (WeightedSupSpace.toSeq x)
    (WeightedSupSpace.toSeq y)

/-- If the zero-extended positive sequence `zeroExtendSeq p` is strictly concave on
`{0, …, n + 1}` (`1 ≤ n`), then `maxZeroExtendRatio hn p < 1`. -/
theorem maxZeroExtendRatio_lt_one_of_isStrictlySeqConcave {n : ℕ} (hn : 1 ≤ n)
    {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i)
    (hconc : IsStrictlySeqConcave (zeroExtendSeq p)) :
    maxZeroExtendRatio hn p < 1 := by
  rw [maxZeroExtendRatio_def]
  refine (Finset.sup'_lt_iff _).mpr fun i _ ↦ ?_
  have hi : i.1 ∈ Set.Icc ((0 : ℤ) + 1) (((n : ℤ) + 1) - 1) :=
    Set.mem_Icc.mpr ⟨by have := i.2.1; omega, by have := i.2.2; omega⟩
  have hlt := (isStrictlySeqConcave_def (zeroExtendSeq p)).mp hconc i.1 hi
  have hmid : zeroExtendSeq p ⟨i.1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ = p i :=
    zeroExtendSeq_of_mem_Icc p i.2
  rw [hmid] at hlt
  exact (div_lt_one (mul_pos two_pos (hp i))).mpr hlt

/-- If `1 ≤ n` and the zero-extended positive sequence `zeroExtendSeq p` is strictly concave on
`{0, …, n + 1}`, then `approxConvexWeightedMap p hp γ` is a `q`-contraction on
`WeightedSupSpace p hp` with contraction factor `q = maxZeroExtendRatio hn p < 1`. -/
theorem contractingWith_approxConvexWeightedMap {n : ℕ} (hn : 1 ≤ n)
    {p : Set.Icc (1 : ℤ) n → ℝ} (hp : ∀ i, 0 < p i)
    (hconc : IsStrictlySeqConcave (zeroExtendSeq p))
    (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ) :
    ContractingWith ⟨maxZeroExtendRatio hn p, maxZeroExtendRatio_nonneg hn hp⟩
      (approxConvexWeightedMap p hp γ) := by
  have hq_lt : maxZeroExtendRatio hn p < 1 :=
    maxZeroExtendRatio_lt_one_of_isStrictlySeqConcave hn hp hconc
  refine ⟨Subtype.mk_lt_mk.mpr hq_lt, ?_⟩
  have hlip := lipschitzWith_approxConvexWeightedMap hn hp γ
  have hmod : Real.toNNReal (chebyshevLipschitzModulus n (maxZeroExtendRatio hn p)) =
      ⟨maxZeroExtendRatio hn p, maxZeroExtendRatio_nonneg hn hp⟩ := by
    rw [chebyshevLipschitzModulus_of_le_one n hq_lt.le]
    exact Subtype.ext (Real.coe_toNNReal _ (maxZeroExtendRatio_nonneg hn hp))
  rwa [hmod] at hlip

/-! ### Parabolic Weight Instantiation and Banach Fixed-Point Theorem -/

/-- The parabolic weight sequence `p_i = i(n + 1 - i)` on `{1, …, n}`. -/
def parabolicWeight (n : ℕ) (i : Set.Icc (1 : ℤ) n) : ℝ :=
  (i.1 : ℝ) * ((n : ℝ) + 1 - i.1)

/-- Definitional unfolding of `parabolicWeight`. -/
theorem parabolicWeight_def (n : ℕ) (i : Set.Icc (1 : ℤ) n) :
    parabolicWeight n i = (i.1 : ℝ) * ((n : ℝ) + 1 - i.1) :=
  rfl

@[simp, grind =]
theorem parabolicWeight_apply (n : ℕ) (i : Set.Icc (1 : ℤ) n) :
    parabolicWeight n i = (i.1 : ℝ) * ((n : ℝ) + 1 - i.1) :=
  rfl

/-- Every entry of `parabolicWeight n` on `{1, …, n}` is strictly positive. -/
theorem parabolicWeight_pos (n : ℕ) (i : Set.Icc (1 : ℤ) n) :
    0 < parabolicWeight n i := by
  rw [parabolicWeight_apply]
  have hi1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast i.2.1
  have hi2 : (i.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.2.2
  exact mul_pos (by linarith) (by linarith)

private lemma zeroExtendSeq_parabolicWeight_eq (n : ℕ)
    (k : Set.Icc (0 : ℤ) ((n : ℤ) + 1)) :
    zeroExtendSeq (parabolicWeight n) k = (k.1 : ℝ) * ((n : ℝ) + 1 - k.1) := by
  by_cases hk : k.1 ∈ Set.Icc (1 : ℤ) n
  · simp [hk]
  · simp only [zeroExtendSeq_def, hk, ↓reduceDIte]
    simp only [Set.mem_Icc, not_and_or] at hk
    have h01 : k.1 = 0 ∨ k.1 = (n : ℤ) + 1 := by
      have := k.2.1
      have := k.2.2
      omega
    rcases h01 with h0 | hn1
    · rw [h0]; simp
    · rw [hn1]; push_cast; ring

/-- The zero-extended parabolic weight sequence `zeroExtendSeq (parabolicWeight n)` is strictly
concave on `{0, …, n + 1}`. -/
theorem isStrictlySeqConcave_zeroExtendSeq_parabolicWeight (n : ℕ) :
    IsStrictlySeqConcave (zeroExtendSeq (parabolicWeight n)) := by
  rw [isStrictlySeqConcave_def]
  intro i hi
  rw [zeroExtendSeq_parabolicWeight_eq, zeroExtendSeq_parabolicWeight_eq,
    zeroExtendSeq_parabolicWeight_eq]
  dsimp only
  push_cast
  linarith [show ((i : ℝ) - 1) * ((n : ℝ) + 1 - ((i : ℝ) - 1)) +
      ((i : ℝ) + 1) * ((n : ℝ) + 1 - ((i : ℝ) + 1)) =
      2 * ((i : ℝ) * ((n : ℝ) + 1 - (i : ℝ))) - 2 by ring]

/-- The zero-extended parabolic weight sequence `zeroExtendSeq (parabolicWeight n)` is `q`-concave
on `{0, …, n + 1}` with `q = ((n - 1)(n + 3)) / (n + 1)^2`. -/
theorem isQConcave_zeroExtendSeq_parabolicWeight (n : ℕ) :
    IsQConcave (((n : ℝ) - 1) * ((n : ℝ) + 3) / ((n : ℝ) + 1) ^ 2)
      (zeroExtendSeq (parabolicWeight n)) := by
  rw [isQConcave_def]
  intro i hi
  rw [zeroExtendSeq_parabolicWeight_eq, zeroExtendSeq_parabolicWeight_eq,
    zeroExtendSeq_parabolicWeight_eq]
  dsimp only
  push_cast
  have hden : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  have hsq : 0 ≤ 2 * (2 * (i : ℝ) - ((n : ℝ) + 1)) ^ 2 / ((n : ℝ) + 1) ^ 2 := by positivity
  have hid : 2 * (((n : ℝ) - 1) * ((n : ℝ) + 3) / ((n : ℝ) + 1) ^ 2) *
        ((i : ℝ) * ((n : ℝ) + 1 - (i : ℝ))) -
      (((i : ℝ) - 1) * ((n : ℝ) + 1 - ((i : ℝ) - 1)) +
        ((i : ℝ) + 1) * ((n : ℝ) + 1 - ((i : ℝ) + 1))) =
      2 * (2 * (i : ℝ) - ((n : ℝ) + 1)) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
    field_simp [hden.ne']
    ring
  linarith

/-- For `1 ≤ n`, the maximal zero-extended neighbor ratio of `parabolicWeight n` satisfies
`maxZeroExtendRatio hn (parabolicWeight n) ≤ ((n - 1)(n + 3)) / (n + 1)^2`. -/
theorem maxZeroExtendRatio_parabolicWeight_le {n : ℕ} (hn : 1 ≤ n) :
    maxZeroExtendRatio hn (parabolicWeight n) ≤
      ((n : ℝ) - 1) * ((n : ℝ) + 3) / ((n : ℝ) + 1) ^ 2 :=
  (maxZeroExtendRatio_le_iff_isQConcave hn (parabolicWeight_pos n) _).mpr
    (isQConcave_zeroExtendSeq_parabolicWeight n)

/-- For every `n : ℕ`, the parabolic `q`-concavity modulus satisfies
`((n - 1)(n + 3)) / (n + 1)^2 < 1`. -/
theorem parabolicWeight_modulus_lt_one (n : ℕ) :
    ((n : ℝ) - 1) * ((n : ℝ) + 3) / ((n : ℝ) + 1) ^ 2 < 1 := by
  rw [div_lt_one (by positivity)]
  linarith [show ((n : ℝ) + 1) ^ 2 - ((n : ℝ) - 1) * ((n : ℝ) + 3) = 4 by ring]

/-- On the parabolic-weighted Banach space
`WeightedSupSpace (parabolicWeight n) (parabolicWeight_pos n)` (`1 ≤ n`),
`approxConvexWeightedMap` is a `q`-contraction with explicit contraction factor
`q = ((n - 1)(n + 3)) / (n + 1)^2 < 1`. -/
theorem contractingWith_approxConvexWeightedMap_parabolicWeight {n : ℕ} (hn : 1 ≤ n)
    (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ) :
    ContractingWith
      ⟨((n : ℝ) - 1) * ((n : ℝ) + 3) / ((n : ℝ) + 1) ^ 2, by
        have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)⟩
      (approxConvexWeightedMap (parabolicWeight n) (parabolicWeight_pos n) γ) := by
  have hc := contractingWith_approxConvexWeightedMap hn (parabolicWeight_pos n)
    (isStrictlySeqConcave_zeroExtendSeq_parabolicWeight n) γ
  refine ⟨Subtype.mk_lt_mk.mpr (parabolicWeight_modulus_lt_one n), ?_⟩
  exact hc.2.weaken (Subtype.mk_le_mk.mpr (maxZeroExtendRatio_parabolicWeight_le hn))

/-- For every `n : ℕ` and every parameter vector `γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ`, the
nonlinear self-map `approxConvexMap γ` admits a unique fixed point in
`Set.Icc (1 : ℤ) n → ℝ`. -/
theorem existsUnique_fixedPt_approxConvexMap {n : ℕ}
    (γ : Set.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) → ℝ) :
    ∃! a : Set.Icc (1 : ℤ) n → ℝ, approxConvexMap γ a = a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Set.Icc (1 : ℤ) (0 : ℕ)) := ⟨fun i ↦ by have := i.2.1; have := i.2.2; omega⟩
    exact ⟨0, Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  · let f := approxConvexWeightedMap (parabolicWeight n) (parabolicWeight_pos n) γ
    have hc := contractingWith_approxConvexWeightedMap_parabolicWeight hn γ
    let x₀ := ContractingWith.fixedPoint f hc
    refine ⟨WeightedSupSpace.toSeq x₀, ?_, fun b hb ↦ ?_⟩
    · have hfix : f x₀ = x₀ := hc.fixedPoint_isFixedPt
      simpa [f] using congr_arg WeightedSupSpace.toSeq hfix
    · have hb_fix : Function.IsFixedPt f (WeightedSupSpace.ofSeq b) := by
        change approxConvexWeightedMap (parabolicWeight n) (parabolicWeight_pos n) γ
          (WeightedSupSpace.ofSeq b) = WeightedSupSpace.ofSeq b
        rw [approxConvexWeightedMap_ofSeq, hb]
      exact congr_arg WeightedSupSpace.toSeq (hc.fixedPoint_unique hb_fix)

/-- For every `n : ℕ` and every parameter vector `γ : Fin ((n + 1) / 2) → ℝ`, the `Fin n → ℝ`
counterpart `approxConvexFinMap γ` admits a unique fixed point in `Fin n → ℝ`. -/
theorem existsUnique_fixedPt_approxConvexFinMap {n : ℕ}
    (γ : Fin ((n + 1) / 2) → ℝ) :
    ∃! a : Fin n → ℝ, approxConvexFinMap γ a = a := by
  obtain ⟨a₀, ha₀, huniq⟩ :=
    existsUnique_fixedPt_approxConvexMap (finIntervalSeqLinearEquiv ((n + 1) / 2) γ)
  refine ⟨(finIntervalSeqLinearEquiv n).symm a₀, ?_, fun b hb ↦ ?_⟩
  · apply (finIntervalSeqLinearEquiv n).injective
    rw [finIntervalSeqLinearEquiv_approxConvexFinMap,
      (finIntervalSeqLinearEquiv n).apply_symm_apply, ha₀]
  · have hb' : approxConvexMap (finIntervalSeqLinearEquiv ((n + 1) / 2) γ)
        (finIntervalSeqLinearEquiv n b) = finIntervalSeqLinearEquiv n b := by
      rw [← finIntervalSeqLinearEquiv_approxConvexFinMap, hb]
    exact (finIntervalSeqLinearEquiv n).eq_symm_apply.mpr (huniq _ hb')

end Papers.arxiv_2112_10197
