module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel V. Khrapov, "Disorder solutions for
   the free energy of the Ising-like models", arXiv:2103.08425 (v1),
   https://arxiv.org/abs/2103.08425. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08425.LatticeModel

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# General Disorder Solution Method (Arbitrary Bounded Support & Free-Energy Limits)

This module formalizes Sections 2.2 of `arXiv:2103.08425v1`:
1. The Walsh--Hadamard difference matrix $G$ and its explicit inverse $G^{-1}$ on nonempty
   subsets of $\Omega'$ and non-all-true spin tuples.
2. The reduced eigenvector ansatz $w$ depending only on $\Phi(\Omega)$, its lift $V$ to
   $\mathrm{Fin}\,i_{\max} \to \mathrm{Bool}$, the reduced system, explicit $\lambda_{\max}$,
   explicit derived couplings $K_{\Omega'}$, equivalence + Perron--Frobenius free energy, and the
   growing-lattice uniform thermodynamic limit.

## Main declarations

- `Papers.arxiv_2103_08425.NonAllTrueBool`, `Papers.arxiv_2103_08425.NonemptySubset`: index
  types for non-all-$+1$ spin configurations on $\Omega'$ and nonempty $S \subseteq \Omega'$.
- `Papers.arxiv_2103_08425.hadamardDiffMatrix`, `Papers.arxiv_2103_08425.hadamardDiffInv`,
  `Papers.arxiv_2103_08425.hadamardDiffMatrix_mulVec_eq_iff`: $G$, $G^{-1}$, two-sided inverse
  identities, and the solved linear system $G K_{\Omega'} = A \iff K_{\Omega'} = G^{-1} A$.
- `Papers.arxiv_2103_08425.reducedProfileVec`, `Papers.arxiv_2103_08425.liftedEigenvector`,
  `Papers.arxiv_2103_08425.rhsVec`, `Papers.arxiv_2103_08425.disorderDerivedCoupling`,
  `Papers.arxiv_2103_08425.combinedCoupling`, `Papers.arxiv_2103_08425.disorderLambdaMax`:
  explicit disorder ansatz and parameter map.
- `Papers.arxiv_2103_08425.transferMatrix_mulVec_liftedEigenvector`,
  `Papers.arxiv_2103_08425.perronRoot_transferMatrix_disorder`,
  `Papers.arxiv_2103_08425.tendsto_freeEnergy_disorder`,
  `Papers.arxiv_2103_08425.helicalPartition_bounds_of_localEnergy_le`,
  `Papers.arxiv_2103_08425.tendsto_freeEnergy_growingLattice`,
  `Papers.arxiv_2103_08425.disorderCoupling_unique_of_eigenvector`: main disorder theorems and
  converse uniqueness.

## Source correspondence

In `main.tex` (`arXiv:2103.08425v1`):
- ``, ``, ``: `hadamardDiffMatrix`, `hadamardDiffInv`,
  `hadamardDiffInv_mul_hadamardDiffMatrix`, `hadamardDiffMatrix_mul_hadamardDiffInv`,
  `hadamardDiffMatrix_mulVec_eq_iff`.
- ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``, ``:
  `liftedEigenvector`, `reducedProfileVec`, `rhsVec`, `rhsVec_all_true`,
  `disorderDerivedCoupling`, `combinedCoupling`, `disorderLambdaMax`,
  `transferMatrix_mulVec_liftedEigenvector`, `perronRoot_transferMatrix_disorder`,
  `tendsto_freeEnergy_disorder`, `tendsto_freeEnergy_growingLattice`,
  `disorderCoupling_unique_of_eigenvector`.

## Formalization Notes

None for this module; the degenerate case $r = 0$ ($\Omega = \{0\}$) is handled in
`LatticeModel` via the $1 \times 1$ transfer matrix, while this section operates under $1 \le r$.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Walsh--Hadamard difference matrix $G$ and inverse $G^{-1}$
(``, ``) -/

section HadamardSystem

/-- Non-all-$+1$ (`fun _ ↦ true`) spin tuples on $\Omega' \simeq \mathrm{Fin}\,r$. -/
abbrev NonAllTrueBool (r : ℕ) : Type := { σ : Fin r → Bool // σ ≠ fun _ ↦ true }

/-- Nonempty interaction subsets $S \subseteq \Omega' \simeq \mathrm{Fin}\,r$. -/
abbrev NonemptySubset (r : ℕ) : Type := { S : Finset (Fin r) // S.Nonempty }

lemma isingSpinProd_all_true {V : Type*} (S : Finset V) :
    isingSpinProd S (fun _ ↦ true) = 1 := by
  rw [isingSpinProd_def]
  exact Finset.prod_eq_one fun _ _ ↦ isingSpin_true

private lemma sum_isingSpinProd_subset_eq_ite {n : ℕ} (S T : Finset (Fin n)) :
    ∑ σ : Fin n → Bool, isingSpinProd S σ * isingSpinProd T σ =
      if S = T then (2 : ℝ) ^ n else 0 := by
  have hmul : ∀ σ : Fin n → Bool,
      isingSpinProd S σ * isingSpinProd T σ = isingSpinProd (symmDiff S T) σ :=
    fun σ ↦ isingSpinProd_mul S T σ
  simp_rw [hmul]
  split_ifs with hST
  · subst hST
    rw [symmDiff_self]
    have hbot : (⊥ : Finset (Fin n)) = ∅ := rfl
    rw [hbot]
    simp
  · have hne : (symmDiff S T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact hST (symmDiff_eq_empty.mp h0)
    obtain ⟨k, hk⟩ := hne
    let τ : (Fin n → Bool) → (Fin n → Bool) := fun σ j ↦ if j = k then !(σ j) else σ j
    have hτ_inv : Function.Involutive τ := fun σ ↦ by
      ext j; dsimp [τ]; split_ifs <;> simp
    have hτ_neg : ∀ σ : Fin n → Bool,
        isingSpinProd (symmDiff S T) (τ σ) = -isingSpinProd (symmDiff S T) σ := by
      intro σ
      have hflip : τ σ = fun j ↦ if j = k then !(σ j) else σ j := rfl
      rw [hflip, isingSpinProd_def, isingSpinProd_def]
      have hprod : ∏ i ∈ symmDiff S T, isingSpin (if i = k then !(σ i) else σ i) =
          ∏ i ∈ symmDiff S T,
            (if i = k then (-1 : ℝ) else 1) * isingSpin (σ i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        split_ifs
        · rw [isingSpin_not]; ring
        · ring
      rw [hprod, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      rw [ite_eq_left hk]
      ring
    have hsum_neg :
        ∑ σ : Fin n → Bool, isingSpinProd (symmDiff S T) (τ σ) =
          -∑ σ : Fin n → Bool, isingSpinProd (symmDiff S T) σ := by
      simp_rw [hτ_neg, Finset.sum_neg_distrib]
    have hsum_eq :
        ∑ σ : Fin n → Bool, isingSpinProd (symmDiff S T) (τ σ) =
          ∑ σ : Fin n → Bool, isingSpinProd (symmDiff S T) σ :=
      Fintype.sum_equiv hτ_inv.toPerm _ _ fun _ ↦ rfl
    linarith

private lemma sum_isingSpinProd_config_eq_ite {n : ℕ} (σ τ : Fin n → Bool) :
    ∑ S : Finset (Fin n), isingSpinProd S σ * isingSpinProd S τ =
      if σ = τ then (2 : ℝ) ^ n else 0 := by
  have hprod : ∀ S : Finset (Fin n),
      isingSpinProd S σ * isingSpinProd S τ = ∏ i ∈ S, isingSpin (σ i) * isingSpin (τ i) := by
    intro S
    rw [isingSpinProd_def, isingSpinProd_def, Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hpow : ∑ S : Finset (Fin n), ∏ i ∈ S, isingSpin (σ i) * isingSpin (τ i) =
      ∏ i : Fin n, (1 + isingSpin (σ i) * isingSpin (τ i)) := by
    have h := (Fintype.prod_add (fun i : Fin n ↦ isingSpin (σ i) * isingSpin (τ i))
      (fun _ : Fin n ↦ (1 : ℝ))).symm
    have h1 : (∑ S : Finset (Fin n),
        (∏ i ∈ S, isingSpin (σ i) * isingSpin (τ i)) * ∏ _i ∈ Sᶜ, (1 : ℝ)) =
        ∑ S : Finset (Fin n), ∏ i ∈ S, isingSpin (σ i) * isingSpin (τ i) := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.prod_const_one, mul_one]
    have h2 : ∏ i : Fin n, (isingSpin (σ i) * isingSpin (τ i) + 1) =
        ∏ i : Fin n, (1 + isingSpin (σ i) * isingSpin (τ i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ add_comm _ _
    exact h1.symm.trans (h.trans h2)
  rw [hpow]
  split_ifs with heq
  · subst heq
    have hfac : ∀ i : Fin n, 1 + isingSpin (σ i) * isingSpin (σ i) = (2 : ℝ) := fun i ↦ by
      rw [← sq, isingSpin_sq]; norm_num
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hne : ∃ k : Fin n, σ k ≠ τ k := by
      by_contra h
      push Not at h
      exact heq (funext h)
    obtain ⟨k, hk⟩ := hne
    refine Finset.prod_eq_zero (mem_univ k) ?_
    cases h1 : σ k <;> cases h2 : τ k <;> simp [h1, h2] at hk ⊢

/-- Difference matrix $G$ of size $(2^r - 1) \times (2^r - 1)$ (``):
$G(\sigma; S) = 1 - \prod_{j \in S} \sigma_j$. -/
def hadamardDiffMatrix (r : ℕ) : Matrix (NonAllTrueBool r) (NonemptySubset r) ℝ :=
  Matrix.of fun σ S ↦ 1 - isingSpinProd S.1 σ.1

lemma hadamardDiffMatrix_def (r : ℕ) :
    hadamardDiffMatrix r = Matrix.of fun σ S ↦ 1 - isingSpinProd S.1 σ.1 := by
  rw [hadamardDiffMatrix]

@[simp]
lemma hadamardDiffMatrix_apply (r : ℕ) (σ : NonAllTrueBool r) (S : NonemptySubset r) :
    hadamardDiffMatrix r σ S = 1 - isingSpinProd S.1 σ.1 := by
  rw [hadamardDiffMatrix_def, Matrix.of_apply]

/-- Explicit inverse matrix $G^{-1}$ (``):
$G^{-1}(S; \sigma) = - 2^{-r} \prod_{j \in S} \sigma_j$. -/
noncomputable def hadamardDiffInv (r : ℕ) : Matrix (NonemptySubset r) (NonAllTrueBool r) ℝ :=
  Matrix.of fun S σ ↦ -isingSpinProd S.1 σ.1 / (2 : ℝ) ^ r

lemma hadamardDiffInv_def (r : ℕ) :
    hadamardDiffInv r = Matrix.of fun S σ ↦ -isingSpinProd S.1 σ.1 / (2 : ℝ) ^ r := by
  rw [hadamardDiffInv]

@[simp]
lemma hadamardDiffInv_apply (r : ℕ) (S : NonemptySubset r) (σ : NonAllTrueBool r) :
    hadamardDiffInv r S σ = -isingSpinProd S.1 σ.1 / (2 : ℝ) ^ r := by
  rw [hadamardDiffInv_def, Matrix.of_apply]

/-- Left inverse identity $G^{-1} G = I$ (``, ``). -/
theorem hadamardDiffInv_mul_hadamardDiffMatrix (r : ℕ) :
    hadamardDiffInv r * hadamardDiffMatrix r = 1 := by
  ext S T
  rw [Matrix.mul_apply, Matrix.one_apply]
  let allTrue : Fin r → Bool := fun _ ↦ true
  have hsum_full :
      ∑ σ : Fin r → Bool, isingSpinProd S.1 σ * (1 - isingSpinProd T.1 σ) =
        ∑ σ : NonAllTrueBool r, isingSpinProd S.1 σ.1 * (1 - isingSpinProd T.1 σ.1) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun σ : Fin r → Bool ↦ σ ≠ allTrue)
      (fun σ ↦ isingSpinProd S.1 σ * (1 - isingSpinProd T.1 σ))]
    have htrue :
        (∑ σ : { σ : Fin r → Bool // ¬ (σ ≠ allTrue) },
          isingSpinProd S.1 σ.1 * (1 - isingSpinProd T.1 σ.1)) = 0 := by
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hσ : σ.1 = allTrue := not_not.mp σ.2
      rw [hσ, isingSpinProd_all_true T.1, sub_self, mul_zero]
    rw [htrue, add_zero]
  have horth :
      ∑ σ : Fin r → Bool, isingSpinProd S.1 σ * (1 - isingSpinProd T.1 σ) =
        -(if S.1 = T.1 then (2 : ℝ) ^ r else 0) := by
    have hsplit :
        ∑ σ : Fin r → Bool, isingSpinProd S.1 σ * (1 - isingSpinProd T.1 σ) =
          (∑ σ : Fin r → Bool, isingSpinProd S.1 σ * isingSpinProd ∅ σ) -
          (∑ σ : Fin r → Bool, isingSpinProd S.1 σ * isingSpinProd T.1 σ) := by
      simp only [isingSpinProd_empty, mul_one, mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, sum_isingSpinProd_subset_eq_ite S.1 ∅, sum_isingSpinProd_subset_eq_ite S.1 T.1]
    have hSne : S.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp S.2
    rw [ite_eq_right (fun h ↦ absurd h hSne), zero_sub]
  have hmul_eq :
      (∑ σ : NonAllTrueBool r, hadamardDiffInv r S σ * hadamardDiffMatrix r σ T) =
        -(∑ σ : NonAllTrueBool r, isingSpinProd S.1 σ.1 * (1 - isingSpinProd T.1 σ.1)) /
          (2 : ℝ) ^ r := by
    simp only [hadamardDiffInv_apply, hadamardDiffMatrix_apply]
    have hterm : ∀ σ : NonAllTrueBool r,
        -isingSpinProd S.1 σ.1 / (2 : ℝ) ^ r * (1 - isingSpinProd T.1 σ.1) =
          -(isingSpinProd S.1 σ.1 * (1 - isingSpinProd T.1 σ.1)) / (2 : ℝ) ^ r :=
      fun σ ↦ by ring
    simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hmul_eq, ← hsum_full, horth]
  have hpow_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
  by_cases hST : S = T
  · subst hST
    simp [hpow_ne]
  · have hST1 : S.1 ≠ T.1 := fun h ↦ hST (Subtype.ext h)
    simp [hST, hST1]

/-- Right inverse identity $G G^{-1} = I$ (``, ``). -/
theorem hadamardDiffMatrix_mul_hadamardDiffInv (r : ℕ) :
    hadamardDiffMatrix r * hadamardDiffInv r = 1 := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.one_apply]
  let allTrue : Fin r → Bool := fun _ ↦ true
  have hsum_full :
      ∑ S : Finset (Fin r), (1 - isingSpinProd S σ.1) * isingSpinProd S τ.1 =
        ∑ S : NonemptySubset r, (1 - isingSpinProd S.1 σ.1) * isingSpinProd S.1 τ.1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun S : Finset (Fin r) ↦ S.Nonempty)
      (fun S ↦ (1 - isingSpinProd S σ.1) * isingSpinProd S τ.1)]
    have hempty :
        (∑ S : { S : Finset (Fin r) // ¬ S.Nonempty },
          (1 - isingSpinProd S.1 σ.1) * isingSpinProd S.1 τ.1) = 0 := by
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      have hS : S.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp S.2
      rw [hS, isingSpinProd_empty, sub_self, zero_mul]
    rw [hempty, add_zero]
  have horth :
      ∑ S : Finset (Fin r), (1 - isingSpinProd S σ.1) * isingSpinProd S τ.1 =
        -(if σ.1 = τ.1 then (2 : ℝ) ^ r else 0) := by
    have hsplit :
        ∑ S : Finset (Fin r), (1 - isingSpinProd S σ.1) * isingSpinProd S τ.1 =
          (∑ S : Finset (Fin r), isingSpinProd S allTrue * isingSpinProd S τ.1) -
          (∑ S : Finset (Fin r), isingSpinProd S σ.1 * isingSpinProd S τ.1) := by
      have h1 : ∀ S : Finset (Fin r), isingSpinProd S allTrue = 1 :=
        fun S ↦ isingSpinProd_all_true S
      simp_rw [h1, one_mul, sub_mul, Finset.sum_sub_distrib, one_mul]
    rw [hsplit, sum_isingSpinProd_config_eq_ite allTrue τ.1,
      sum_isingSpinProd_config_eq_ite σ.1 τ.1]
    have hne : allTrue ≠ τ.1 := Ne.symm τ.2
    rw [ite_eq_right (fun h ↦ absurd h hne), zero_sub]
  have hmul_eq :
      (∑ S : NonemptySubset r, hadamardDiffMatrix r σ S * hadamardDiffInv r S τ) =
        -(∑ S : NonemptySubset r, (1 - isingSpinProd S.1 σ.1) * isingSpinProd S.1 τ.1) /
          (2 : ℝ) ^ r := by
    simp only [hadamardDiffMatrix_apply, hadamardDiffInv_apply]
    have hterm : ∀ S : NonemptySubset r,
        (1 - isingSpinProd S.1 σ.1) * (-isingSpinProd S.1 τ.1 / (2 : ℝ) ^ r) =
          -((1 - isingSpinProd S.1 σ.1) * isingSpinProd S.1 τ.1) / (2 : ℝ) ^ r :=
      fun S ↦ by ring
    simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hmul_eq, ← hsum_full, horth]
  have hpow_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
  by_cases hστ : σ = τ
  · subst hστ
    simp [hpow_ne]
  · have hστ1 : σ.1 ≠ τ.1 := fun h ↦ hστ (Subtype.ext h)
    simp [hστ, hστ1]

/-- Equivalence between $G x = b$ and $x = G^{-1} b$ (``, ``). -/
theorem hadamardDiffMatrix_mulVec_eq_iff (r : ℕ)
    (x : NonemptySubset r → ℝ) (b : NonAllTrueBool r → ℝ) :
    hadamardDiffMatrix r *ᵥ x = b ↔ x = hadamardDiffInv r *ᵥ b := by
  constructor
  · intro h
    calc x = (1 : Matrix (NonemptySubset r) (NonemptySubset r) ℝ) *ᵥ x := (one_mulVec x).symm
      _ = (hadamardDiffInv r * hadamardDiffMatrix r) *ᵥ x := by
          rw [hadamardDiffInv_mul_hadamardDiffMatrix r]
      _ = hadamardDiffInv r *ᵥ (hadamardDiffMatrix r *ᵥ x) := (mulVec_mulVec _ _ _).symm
      _ = hadamardDiffInv r *ᵥ b := by rw [h]
  · intro h
    subst h
    calc hadamardDiffMatrix r *ᵥ (hadamardDiffInv r *ᵥ b)
        = (hadamardDiffMatrix r * hadamardDiffInv r) *ᵥ b := mulVec_mulVec _ _ _
      _ = (1 : Matrix (NonAllTrueBool r) (NonAllTrueBool r) ℝ) *ᵥ b := by
          rw [hadamardDiffMatrix_mul_hadamardDiffInv r]
      _ = b := one_mulVec b

end HadamardSystem

/-! ### 2. Disorder ansatz $w$, lifted vector $V$, and exact free-energy theorems -/

section GeneralDisorder

/-- Reduced eigenvector ansatz $w_{(\sigma_{\omega^0},\dots,\sigma_{\omega^{r-1}})} =
W_{(\sigma_{\phi^1},\dots,\sigma_{\phi^m})}$ (``). -/
def reducedProfileVec {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (σ : Fin r → Bool) : ℝ :=
  W (fun φ ↦ σ φ.1)

lemma reducedProfileVec_def {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (σ : Fin r → Bool) :
    reducedProfileVec ω W σ = W (fun φ ↦ σ φ.1) := by
  rw [reducedProfileVec]

/-- Shifted reduced eigenvector $w_{(\sigma_{\omega^1},\dots,\sigma_{\omega^r})}$ appearing inside
the sum of (``, ``). -/
def shiftedProfileVec {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (σ_next : Fin r → Bool) : ℝ :=
  reducedProfileVec ω W σ_next

lemma shiftedProfileVec_def {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (σ_next : Fin r → Bool) :
    shiftedProfileVec ω W σ_next = W (fun φ ↦ σ_next φ.1) := by
  rw [shiftedProfileVec, reducedProfileVec_def]

/-- Lifted Perron--Frobenius eigenvector $V_{(\sigma_{\tau^0},\dots,\sigma_{\tau^{i_{\max}-1}})}$
depending only on coordinates $\phi \in \Phi(\Omega)$ (``). -/
def liftedEigenvector {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (p : Fin ω.iMax → Bool) : ℝ :=
  W (fun φ ↦ p ⟨ω.pos φ.1.castSucc, ω.pos_lt_iMax φ.1⟩)

lemma liftedEigenvector_def {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (p : Fin ω.iMax → Bool) :
    liftedEigenvector ω W p = W (fun φ ↦ p ⟨ω.pos φ.1.castSucc, ω.pos_lt_iMax φ.1⟩) := by
  rw [liftedEigenvector]

theorem liftedEigenvector_pos {r : ℕ} (ω : Support r) {W : (ω.phiSubtype → Bool) → ℝ}
    (hW : ∀ τ, 0 < W τ) (p : Fin ω.iMax → Bool) :
    0 < liftedEigenvector ω W p := by
  rw [liftedEigenvector_def]
  exact hW _

lemma liftedEigenvector_eq_reducedProfileVec {r : ℕ} (ω : Support r)
    (W : (ω.phiSubtype → Bool) → ℝ) (p : Fin ω.iMax → Bool) :
    liftedEigenvector ω W p =
      reducedProfileVec ω W (fun k : Fin r ↦ p ⟨ω.pos k.castSucc, ω.pos_lt_iMax k⟩) := by
  rw [liftedEigenvector_def, reducedProfileVec_def]

/-- Empty-shift constant eigenvector property (``): when
$\Phi(\Omega) = \varnothing$, both `reducedProfileVec ω W` and `liftedEigenvector ω W` are
identically equal to a single constant $W_0$. -/
theorem disorder_const_of_phiSet_empty {r : ℕ} (ω : Support r) (hphi : ω.phiSet = ∅)
    (W : (ω.phiSubtype → Bool) → ℝ) :
    ∃ W₀ : ℝ, (∀ σ : Fin r → Bool, reducedProfileVec ω W σ = W₀) ∧
      (∀ p : Fin ω.iMax → Bool, liftedEigenvector ω W p = W₀) := by
  have hempty : IsEmpty ω.phiSubtype :=
    ⟨fun φ ↦ Finset.notMem_empty φ.1 (hphi ▸ φ.2)⟩
  refine ⟨W isEmptyElim, fun σ ↦ ?_, fun p ↦ ?_⟩
  · rw [reducedProfileVec_def]; exact congrArg W (Subsingleton.elim _ _)
  · rw [liftedEigenvector_def]; exact congrArg W (Subsingleton.elim _ _)

/-- Key shift compatibility identity (``): for an $(i_{\max}+1)$-spin
window $u = \mathrm{joinWindow}(p, q)$ extending $p$ and $q$, $V(q)$ equals
$w_{(\sigma_{\omega^1},\dots,\sigma_{\omega^r})}$ evaluated on $u$. -/
theorem liftedEigenvector_shift_eq_reducedProfileVec {r : ℕ} (ω : Support r)
    (hM : 0 < ω.iMax) (W : (ω.phiSubtype → Bool) → ℝ) (p q : Fin ω.iMax → Bool) :
    liftedEigenvector ω W q =
      reducedProfileVec ω W
        (fun k : Fin r ↦
          joinWindow hM p q ⟨ω.pos k.succ, Nat.lt_succ_of_le (ω.pos_le_iMax k.succ)⟩) := by
  rw [liftedEigenvector_def, reducedProfileVec_def]
  refine congrArg W ?_
  ext φ
  have hphi : ω.pos φ.1.succ = ω.pos φ.1.castSucc + 1 := (ω.mem_phiSet_iff φ.1).mp φ.2
  have hlt : ω.pos φ.1.castSucc < ω.iMax := ω.pos_lt_iMax φ.1
  let k0 : Fin ω.iMax := ⟨ω.pos φ.1.castSucc, hlt⟩
  have hidx : (⟨ω.pos φ.1.succ, Nat.lt_succ_of_le (ω.pos_le_iMax φ.1.succ)⟩ :
      Fin (ω.iMax + 1)) = k0.succ := by
    ext
    simp [k0, hphi]
  rw [hidx, joinWindow_succ]

/-- Free coupling contribution for interactions containing $\omega^r$:
$\sum_{T \subseteq \Omega'} K_{T \cup \{\omega^r\}} \bigl(\prod_{j \in T} \sigma_j\bigr)
\sigma_{\omega^r}$. -/
def freeBoundaryEnergy {r : ℕ} (K_free : Finset (Fin r) → ℝ)
    (σ : Fin r → Bool) (σr : Bool) : ℝ :=
  ∑ T : Finset (Fin r), K_free T * isingSpinProd T σ * isingSpin σr

lemma freeBoundaryEnergy_def {r : ℕ} (K_free : Finset (Fin r) → ℝ)
    (σ : Fin r → Bool) (σr : Bool) :
    freeBoundaryEnergy K_free σ σr =
      ∑ T : Finset (Fin r), K_free T * isingSpinProd T σ * isingSpin σr := by
  rw [freeBoundaryEnergy]

/-- Combine derived couplings `K_sub` on nonempty subsets $S \subseteq \Omega'$ with free
couplings `K_free` on $T \cup \{\omega^r\}$ ($T \subseteq \Omega'$) into a single coupling
function on `Finset (Fin (r + 1))`. -/
noncomputable def combinedCoupling {r : ℕ} (K_free : Finset (Fin r) → ℝ)
    (K_sub : NonemptySubset r → ℝ) (S : Finset (Fin (r + 1))) : ℝ :=
  if hlast : Fin.last r ∈ S then
    K_free ((S.erase (Fin.last r)).preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn)
  else if hne : S.Nonempty then
    K_sub ⟨S.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn,
      by
        obtain ⟨x, hx⟩ := hne
        have hx_ne : x ≠ Fin.last r := fun h ↦ hlast (h ▸ hx)
        have hlt : x.1 < r := lt_of_le_of_ne (Fin.is_le x) (Fin.val_ne_of_ne hx_ne)
        exact ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (by
          have heq : Fin.castSuccEmb ⟨x.1, hlt⟩ = x := Fin.ext rfl
          rwa [heq])⟩⟩
  else 0

lemma combinedCoupling_def {r : ℕ} (K_free : Finset (Fin r) → ℝ)
    (K_sub : NonemptySubset r → ℝ) (S : Finset (Fin (r + 1))) :
    combinedCoupling K_free K_sub S =
      if hlast : Fin.last r ∈ S then
        K_free ((S.erase (Fin.last r)).preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn)
      else if hne : S.Nonempty then
        K_sub ⟨S.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn,
          by
            obtain ⟨x, hx⟩ := hne
            have hx_ne : x ≠ Fin.last r := fun h ↦ hlast (h ▸ hx)
            have hlt : x.1 < r := lt_of_le_of_ne (Fin.is_le x) (Fin.val_ne_of_ne hx_ne)
            exact ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (by
              have heq : Fin.castSuccEmb ⟨x.1, hlt⟩ = x := Fin.ext rfl
              rwa [heq])⟩⟩
      else 0 := by
  rw [combinedCoupling]

/-- Evaluate `combinedCoupling` on a subset containing `Fin.last r`. -/
@[simp]
lemma combinedCoupling_insert_last {r : ℕ} (K_free : Finset (Fin r) → ℝ)
    (K_sub : NonemptySubset r → ℝ) (T : Finset (Fin r)) :
    combinedCoupling K_free K_sub (insert (Fin.last r) (T.map Fin.castSuccEmb)) =
      K_free T := by
  rw [combinedCoupling_def]
  have hmem : Fin.last r ∈ insert (Fin.last r) (T.map Fin.castSuccEmb) :=
    mem_insert_self _ _
  rw [dite_eq_left hmem]
  congr 1
  ext x
  simp only [Finset.mem_preimage, Finset.mem_erase, ne_eq, Finset.mem_insert, Finset.mem_map,
    Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨hx_ne, heq | ⟨y, hy, hyx⟩⟩
    · exfalso
      have hval := congrArg Fin.val heq
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      exact x.isLt.ne hval
    · have : y = x := Fin.castSucc_inj.mp hyx
      rwa [← this]
  · intro hx
    have hne : Fin.castSucc x ≠ Fin.last r := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      exact x.isLt.ne hval
    exact ⟨hne, Or.inr ⟨x, hx, rfl⟩⟩

/-- Evaluate `combinedCoupling` on a nonempty subset embedded from $\Omega'$. -/
@[simp]
lemma combinedCoupling_map_castSucc {r : ℕ} (K_free : Finset (Fin r) → ℝ)
    (K_sub : NonemptySubset r → ℝ) (S : NonemptySubset r) :
    combinedCoupling K_free K_sub (S.1.map Fin.castSuccEmb) = K_sub S := by
  rw [combinedCoupling_def]
  have hnot : Fin.last r ∉ S.1.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
    rintro ⟨x, _, h⟩
    exact x.isLt.ne h
  have hne : (S.1.map Fin.castSuccEmb).Nonempty := Finset.Nonempty.map S.2 (f := Fin.castSuccEmb)
  rw [dite_eq_right hnot, dite_eq_left hne]
  congr 1
  ext x
  simp only [Finset.mem_preimage, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
    exists_eq_right]

private lemma localEnergy_split {r : ℕ} (ω : Support r) (K : Finset (Fin (r + 1)) → ℝ)
    (w : Fin (ω.iMax + 1) → Bool) :
    localEnergy ω K w =
      (∑ S : NonemptySubset r,
        K (S.1.map Fin.castSuccEmb) *
          isingSpinProd S.1 (fun k : Fin r ↦
            w ⟨ω.pos k.castSucc, Nat.lt_succ_of_le (ω.pos_le_iMax k.castSucc)⟩)) +
      (∑ T : Finset (Fin r),
        K (insert (Fin.last r) (T.map Fin.castSuccEmb)) *
          isingSpinProd T (fun k : Fin r ↦
            w ⟨ω.pos k.castSucc, Nat.lt_succ_of_le (ω.pos_le_iMax k.castSucc)⟩) *
          isingSpin (w ⟨ω.pos (Fin.last r), Nat.lt_succ_of_le (ω.pos_le_iMax (Fin.last r))⟩)) := by
  let σ : Fin r → Bool := fun k ↦
    w ⟨ω.pos k.castSucc, Nat.lt_succ_of_le (ω.pos_le_iMax k.castSucc)⟩
  let σr : Bool := w ⟨ω.pos (Fin.last r), Nat.lt_succ_of_le (ω.pos_le_iMax (Fin.last r))⟩
  let A_filt := univ.filter (fun S : Finset (Fin (r + 1)) ↦ S.Nonempty)
  let A_no_last := A_filt.filter (fun S : Finset (Fin (r + 1)) ↦ Fin.last r ∉ S)
  let A_with_last := A_filt.filter (fun S : Finset (Fin (r + 1)) ↦ Fin.last r ∈ S)
  have hpart : A_filt = A_no_last ∪ A_with_last := by
    ext S
    simp only [A_filt, A_no_last, A_with_last, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hdisj : Disjoint A_no_last A_with_last := by
    rw [disjoint_left]
    intro S h1 h2
    simp only [A_no_last, A_with_last, mem_filter] at h1 h2
    exact h1.2 h2.2
  rw [localEnergy_def]
  change ∑ S ∈ A_filt,
      K S * ∏ j ∈ S, isingSpin (w ⟨ω.pos j, Nat.lt_succ_of_le (ω.pos_le_iMax j)⟩) = _
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine (Finset.sum_bij (fun S _ ↦ S.1.map Fin.castSuccEmb) ?_ ?_ ?_ ?_).symm
    · intro S _
      simp only [A_no_last, A_filt, mem_filter, mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      refine ⟨Finset.Nonempty.map S.2 (f := Fin.castSuccEmb), ?_⟩
      rintro ⟨x, _, hx⟩
      exact x.isLt.ne hx
    · intro S₁ _ S₂ _ heq
      ext x
      have hmem : Fin.castSucc x ∈ S₁.1.map Fin.castSuccEmb ↔
          Fin.castSucc x ∈ S₂.1.map Fin.castSuccEmb := by
        rw [heq]
      simpa using hmem
    · intro S hS
      simp only [A_no_last, A_filt, mem_filter, mem_univ, true_and] at hS
      let T : Finset (Fin r) := S.preimage Fin.castSucc fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h
      have hTne : T.Nonempty := by
        obtain ⟨x, hx⟩ := hS.1
        have hx_ne : x ≠ Fin.last r := fun h ↦ hS.2 (h ▸ hx)
        have hlt : x.1 < r := lt_of_le_of_ne (Fin.is_le x) (Fin.val_ne_of_ne hx_ne)
        exact ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (by
          have heq : Fin.castSucc ⟨x.1, hlt⟩ = x := Fin.ext rfl
          rwa [heq])⟩
      refine ⟨⟨T, hTne⟩, mem_univ _, ?_⟩
      ext x
      simp only [T, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact Finset.mem_preimage.mp hy
      · intro hx
        have hx_ne : x ≠ Fin.last r := fun h ↦ hS.2 (h ▸ hx)
        have hlt : x.1 < r := lt_of_le_of_ne (Fin.is_le x) (Fin.val_ne_of_ne hx_ne)
        have heq : Fin.castSucc ⟨x.1, hlt⟩ = x := Fin.ext rfl
        exact ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (heq.symm ▸ hx), heq⟩
    · intro S _
      congr 1
      rw [isingSpinProd_def, Finset.prod_map]
      rfl
  · refine (Finset.sum_bij (fun T _ ↦ insert (Fin.last r) (T.map Fin.castSuccEmb))
        ?_ ?_ ?_ ?_).symm
    · intro T _
      simp only [A_with_last, A_filt, mem_filter, mem_univ, mem_insert, true_or,
        Finset.insert_nonempty, and_self]
    · intro T₁ _ T₂ _ heq
      ext x
      have hx_ne : Fin.castSucc x ≠ Fin.last r := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      have hmem : Fin.castSucc x ∈ insert (Fin.last r) (T₁.map Fin.castSuccEmb) ↔
          Fin.castSucc x ∈ insert (Fin.last r) (T₂.map Fin.castSuccEmb) := by
        rw [heq]
      simpa [hx_ne] using hmem
    · intro S hS
      simp only [A_with_last, A_filt, mem_filter, mem_univ, true_and] at hS
      let T : Finset (Fin r) :=
        (S.erase (Fin.last r)).preimage Fin.castSucc fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h
      refine ⟨T, mem_univ _, ?_⟩
      ext x
      simp only [T, mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact hS.2
        · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp hy)).2
      · intro hx
        by_cases hlast : x = Fin.last r
        · exact Or.inl hlast
        · right
          have hlt : x.1 < r := lt_of_le_of_ne (Fin.is_le x) (Fin.val_ne_of_ne hlast)
          have heq : Fin.castSucc ⟨x.1, hlt⟩ = x := Fin.ext rfl
          refine ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ?_), heq⟩
          exact ⟨hlast, heq.symm ▸ hx⟩
    · intro T _
      have hnot : Fin.last r ∉ T.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last]
        rintro ⟨x, _, h⟩
        exact x.isLt.ne h
      rw [Finset.prod_insert hnot, Finset.prod_map, isingSpinProd_def]
      have hprod_eq : (∏ x ∈ T, isingSpin (w ⟨ω.pos (Fin.castSuccEmb x),
          Nat.lt_succ_of_le (ω.pos_le_iMax (Fin.castSuccEmb x))⟩)) =
          ∏ i ∈ T, isingSpin (σ i) := rfl
      rw [hprod_eq]
      dsimp only [σ, σr]
      ring

private def evalCouplingSum {r : ℕ} (K_sub : NonemptySubset r → ℝ) (σ : Fin r → Bool) : ℝ :=
  ∑ S : NonemptySubset r, K_sub S * isingSpinProd S.1 σ

/-- Right-hand side vector $A_{\sigma_{\omega^0},\dots,\sigma_{\omega^{r-1}}}$ of the solved linear
system (``, ``). Here `σ_r` ranges over `Bool`, summing the
two boundary spin choices $+1$ (`true`) and $-1$ (`false`). -/
noncomputable def rhsVec {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (K_free : Finset (Fin r) → ℝ) (σ : Fin r → Bool) : ℝ :=
  Real.log (∑ σr : Bool,
    Real.exp (freeBoundaryEnergy K_free σ σr) *
      shiftedProfileVec ω W (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr)) -
  Real.log (∑ σr : Bool,
    Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) *
      shiftedProfileVec ω W (fun k : Fin r ↦ if _ : k.1 + 1 < r then true else σr)) +
  Real.log (reducedProfileVec ω W (fun _ ↦ true)) -
  Real.log (reducedProfileVec ω W σ)

lemma rhsVec_def {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (K_free : Finset (Fin r) → ℝ) (σ : Fin r → Bool) :
    rhsVec ω W K_free σ =
      Real.log (∑ σr : Bool,
        Real.exp (freeBoundaryEnergy K_free σ σr) *
          shiftedProfileVec ω W
            (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr)) -
      Real.log (∑ σr : Bool,
        Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) *
          shiftedProfileVec ω W (fun k : Fin r ↦ if _ : k.1 + 1 < r then true else σr)) +
      Real.log (reducedProfileVec ω W (fun _ ↦ true)) -
      Real.log (reducedProfileVec ω W σ) := by
  rw [rhsVec]

/-- Zero identity at the all-$+1$ spin configuration (``). -/
@[simp]
theorem rhsVec_all_true {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (K_free : Finset (Fin r) → ℝ) :
    rhsVec ω W K_free (fun _ ↦ true) = 0 := by
  rw [rhsVec_def]
  ring

/-- Explicit disorder solution formula for the couplings $K_S$ not containing $\omega^r$
(``). -/
noncomputable def disorderDerivedCoupling {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (K_free : Finset (Fin r) → ℝ) : NonemptySubset r → ℝ :=
  hadamardDiffInv r *ᵥ fun σ : NonAllTrueBool r ↦ rhsVec ω W K_free σ.1

lemma disorderDerivedCoupling_def {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (K_free : Finset (Fin r) → ℝ) (S : NonemptySubset r) :
    disorderDerivedCoupling ω W K_free S =
      -(∑ σ : NonAllTrueBool r, isingSpinProd S.1 σ.1 * rhsVec ω W K_free σ.1) /
        (2 : ℝ) ^ r := by
  rw [disorderDerivedCoupling, Matrix.mulVec, dotProduct]
  simp only [hadamardDiffInv_apply]
  have hterm : ∀ σ : NonAllTrueBool r,
      -isingSpinProd S.1 σ.1 / (2 : ℝ) ^ r * rhsVec ω W K_free σ.1 =
        -(isingSpinProd S.1 σ.1 * rhsVec ω W K_free σ.1) / (2 : ℝ) ^ r :=
    fun σ ↦ by ring
  simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- Explicit disorder largest eigenvalue $\lambda_{\max}$ (``). -/
noncomputable def disorderLambdaMax {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (K_free : Finset (Fin r) → ℝ) : ℝ :=
  Real.exp (∑ S : NonemptySubset r, disorderDerivedCoupling ω W K_free S) *
    (∑ σr : Bool,
      Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) *
        shiftedProfileVec ω W (fun k : Fin r ↦ if _ : k.1 + 1 < r then true else σr)) /
    reducedProfileVec ω W (fun _ ↦ true)

lemma disorderLambdaMax_def {r : ℕ} (ω : Support r) (W : (ω.phiSubtype → Bool) → ℝ)
    (K_free : Finset (Fin r) → ℝ) :
    disorderLambdaMax ω W K_free =
      Real.exp (∑ S : NonemptySubset r, disorderDerivedCoupling ω W K_free S) *
        (∑ σr : Bool,
          Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) *
            shiftedProfileVec ω W (fun k : Fin r ↦ if _ : k.1 + 1 < r then true else σr)) /
        reducedProfileVec ω W (fun _ ↦ true) := by
  rw [disorderLambdaMax]

theorem disorderLambdaMax_pos {r : ℕ} (ω : Support r) {W : (ω.phiSubtype → Bool) → ℝ}
    (hW : ∀ τ, 0 < W τ) (K_free : Finset (Fin r) → ℝ) :
    0 < disorderLambdaMax ω W K_free := by
  rw [disorderLambdaMax_def]
  refine div_pos (mul_pos (Real.exp_pos _) ?_) ?_
  · refine Finset.sum_pos (fun σr _ ↦ mul_pos (Real.exp_pos _) ?_) Finset.univ_nonempty
    rw [shiftedProfileVec_def]
    exact hW _
  · rw [reducedProfileVec_def]
    exact hW _

private lemma shift_next_eval {r : ℕ} (ω : Support r) (_hr : 1 ≤ r)
    (p : Fin ω.iMax → Bool) (σr : Bool) :
    ∀ φ : ω.phiSubtype,
      (fun j : Fin ω.iMax ↦
        if h : j.1 + 1 < ω.iMax then p ⟨j.1 + 1, h⟩ else σr)
          ⟨ω.pos φ.1.castSucc, ω.pos_lt_iMax φ.1⟩ =
        if hk : φ.1.1 + 1 < r then
          p ⟨ω.pos ⟨φ.1.1 + 1, by omega⟩, ω.pos_lt_iMax ⟨φ.1.1 + 1, hk⟩⟩
        else σr := by
  intro φ
  have hphi : ω.pos φ.1.succ = ω.pos φ.1.castSucc + 1 := (ω.mem_phiSet_iff φ.1).mp φ.2
  by_cases hk : φ.1.1 + 1 < r
  · have hpos_succ : ω.pos ⟨φ.1.1 + 1, by omega⟩ = ω.pos φ.1.castSucc + 1 := by
      have heq : (⟨φ.1.1 + 1, by omega⟩ : Fin (r + 1)) = φ.1.succ := by
        ext; simp
      rw [heq, hphi]
    have hlt_iMax : ω.pos φ.1.castSucc + 1 < ω.iMax := by
      rw [← hpos_succ]
      exact ω.pos_lt_iMax ⟨φ.1.1 + 1, hk⟩
    dsimp only
    rw [dite_eq_left hlt_iMax, dite_eq_left hk]
    congr 1; ext; exact hpos_succ.symm
  · have hr_last : φ.1.1 + 1 = r := by omega
    have hsucc_last : φ.1.succ = Fin.last r := by
      ext; simp [hr_last]
    have hpos_iMax : ω.pos φ.1.castSucc + 1 = ω.iMax := by
      rw [← hphi, hsucc_last, ω.pos_last]
    have hnot_lt : ¬ (ω.pos φ.1.castSucc + 1 < ω.iMax) := by omega
    dsimp only
    rw [dite_eq_right hnot_lt, dite_eq_right hk]

/-- Core row-evaluation identity: for any boundary spin assignment $p \in \mathrm{Bool}^{i_{\max}}$,
the matrix-vector entry `(transferMatrix ω K *ᵥ liftedEigenvector ω W) p` collapses to the 2-term
sum over $\sigma_{\omega^r} \in \mathrm{Bool}$ evaluated on $\sigma = p|_{\Omega'}$. -/
private lemma transferMatrix_mulVec_liftedEigenvector_apply {r : ℕ} (hr : 1 ≤ r) (ω : Support r)
    (W : (ω.phiSubtype → Bool) → ℝ) (K : Finset (Fin (r + 1)) → ℝ)
    (p : Fin ω.iMax → Bool) :
    let K_free : Finset (Fin r) → ℝ := fun T ↦ K (insert (Fin.last r) (T.map Fin.castSuccEmb))
    let K_sub : NonemptySubset r → ℝ := fun S ↦ K (S.1.map Fin.castSuccEmb)
    let σ : Fin r → Bool := fun k ↦ p ⟨ω.pos k.castSucc, ω.pos_lt_iMax k⟩
    (transferMatrix ω K *ᵥ liftedEigenvector ω W) p =
      Real.exp (evalCouplingSum K_sub σ) *
        (∑ σr : Bool,
          Real.exp (freeBoundaryEnergy K_free σ σr) *
            shiftedProfileVec ω W
              (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr)) := by
  intro K_free K_sub σ
  have hM := ω.iMax_pos_of_one_le hr
  rw [Matrix.mulVec, dotProduct]
  let q_of : Bool → (Fin ω.iMax → Bool) := fun σr j ↦
    if h : j.1 + 1 < ω.iMax then p ⟨j.1 + 1, h⟩ else σr
  have hq_inj : Function.Injective q_of := by
    intro b₁ b₂ heq
    have hval := congrFun heq ⟨ω.iMax - 1, Nat.sub_lt hM Nat.one_pos⟩
    dsimp [q_of] at hval
    have hnot : ¬ (ω.iMax - 1 + 1 < ω.iMax) := by omega
    rwa [dite_eq_right hnot, dite_eq_right hnot] at hval
  have h_nz_iff : ∀ q : Fin ω.iMax → Bool,
      (transferMatrix ω K p q ≠ 0) ↔ ∃ σr : Bool, q_of σr = q := by
    intro q
    rw [transferMatrix_apply_of_pos ω hM]
    constructor
    · intro hne
      have hov : ∀ k : Fin (ω.iMax - 1), p ⟨k.1 + 1, by omega⟩ = q ⟨k.1, by omega⟩ := by
        by_contra hnot
        rw [ite_eq_right (fun hc ↦ absurd hc hnot)] at hne
        exact hne rfl
      refine ⟨q ⟨ω.iMax - 1, Nat.sub_lt hM Nat.one_pos⟩, ?_⟩
      ext j
      by_cases hj : j.1 + 1 < ω.iMax
      · dsimp [q_of]
        rw [dite_eq_left hj]
        exact hov ⟨j.1, by omega⟩
      · dsimp [q_of]
        rw [dite_eq_right hj]
        have hj_eq : j = ⟨ω.iMax - 1, Nat.sub_lt hM Nat.one_pos⟩ := by
          ext; dsimp; omega
        rw [hj_eq]
    · rintro ⟨σr, rfl⟩
      have hov : ∀ k : Fin (ω.iMax - 1), p ⟨k.1 + 1, by omega⟩ = q_of σr ⟨k.1, by omega⟩ := by
        intro k
        dsimp [q_of]
        rw [dite_eq_left (by omega : k.1 + 1 < ω.iMax)]
      rw [ite_eq_left hov]
      exact Real.exp_ne_zero _
  have h_sum_two :
      (∑ q : Fin ω.iMax → Bool, transferMatrix ω K p q * liftedEigenvector ω W q) =
        ∑ σr : Bool, transferMatrix ω K p (q_of σr) * liftedEigenvector ω W (q_of σr) := by
    have hfilt :
        (∑ q : Fin ω.iMax → Bool, transferMatrix ω K p q * liftedEigenvector ω W q) =
          ∑ q ∈ univ.filter (fun q : Fin ω.iMax → Bool ↦ ∃ σr : Bool, q_of σr = q),
            transferMatrix ω K p q * liftedEigenvector ω W q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with h
      · rfl
      · have h0 : transferMatrix ω K p q = 0 := by
          by_contra hne
          exact h ((h_nz_iff q).mp hne)
        rw [h0, zero_mul]
    rw [hfilt]
    refine (Finset.sum_bij (fun σr _ ↦ q_of σr) ?_ ?_ ?_ ?_).symm
    · intro σr _
      exact mem_filter.mpr ⟨mem_univ _, σr, rfl⟩
    · intro b₁ _ b₂ _ heq; exact hq_inj heq
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨σr, hσr⟩ := hq.2
      exact ⟨σr, Finset.mem_univ _, hσr⟩
    · intro _ _; rfl
  rw [h_sum_two]
  have hterm : ∀ σr : Bool,
      transferMatrix ω K p (q_of σr) * liftedEigenvector ω W (q_of σr) =
        Real.exp (evalCouplingSum K_sub σ) *
          (Real.exp (freeBoundaryEnergy K_free σ σr) *
            shiftedProfileVec ω W
              (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr)) := by
    intro σr
    have hov : ∀ k : Fin (ω.iMax - 1), p ⟨k.1 + 1, by omega⟩ = q_of σr ⟨k.1, by omega⟩ := by
      intro k
      dsimp [q_of]
      rw [dite_eq_left (by omega : k.1 + 1 < ω.iMax)]
    rw [transferMatrix_apply_of_pos ω hM, ite_eq_left hov,
      localEnergy_split ω K (joinWindow hM p (q_of σr))]
    have hwin_eq : (fun k : Fin r ↦ joinWindow hM p (q_of σr)
        ⟨ω.pos k.castSucc, Nat.lt_succ_of_le (ω.pos_le_iMax k.castSucc)⟩) = σ := by
      ext k
      exact joinWindow_castSucc hM p (q_of σr) hov ⟨ω.pos k.castSucc, ω.pos_lt_iMax k⟩
    have hq_last : joinWindow hM p (q_of σr)
        ⟨ω.pos (Fin.last r), Nat.lt_succ_of_le (ω.pos_le_iMax (Fin.last r))⟩ = σr := by
      have hidx : (⟨ω.pos (Fin.last r), Nat.lt_succ_of_le (ω.pos_le_iMax (Fin.last r))⟩ :
          Fin (ω.iMax + 1)) = Fin.last ω.iMax := by
        ext; simp [ω.pos_last]
      rw [hidx, joinWindow_last]
      dsimp [q_of]
      have hnot : ¬ (ω.iMax - 1 + 1 < ω.iMax) := by omega
      rw [dite_eq_right hnot]
    have hvec : liftedEigenvector ω W (q_of σr) =
        shiftedProfileVec ω W
          (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr) := by
      rw [liftedEigenvector_def, shiftedProfileVec_def]
      refine congrArg W ?_
      ext φ
      exact shift_next_eval ω hr p σr φ
    simp_rw [hwin_eq, hq_last]
    rw [hvec, Real.exp_add, mul_assoc]
    rfl
  simp_rw [hterm, ← Finset.mul_sum]

private lemma reduced_system_identity {r : ℕ} (ω : Support r) {W : (ω.phiSubtype → Bool) → ℝ}
    (hW : ∀ τ, 0 < W τ) (K_free : Finset (Fin r) → ℝ) (σ : Fin r → Bool) :
    Real.exp (evalCouplingSum (disorderDerivedCoupling ω W K_free) σ) *
      (∑ σr : Bool,
        Real.exp (freeBoundaryEnergy K_free σ σr) *
          shiftedProfileVec ω W
            (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr)) =
      disorderLambdaMax ω W K_free * reducedProfileVec ω W σ := by
  let K_sub := disorderDerivedCoupling ω W K_free
  have hG : hadamardDiffMatrix r *ᵥ K_sub = fun τ : NonAllTrueBool r ↦ rhsVec ω W K_free τ.1 :=
    (hadamardDiffMatrix_mulVec_eq_iff r K_sub _).mpr rfl
  have hsum_all_true :
      evalCouplingSum K_sub (fun _ ↦ true) = ∑ S : NonemptySubset r, K_sub S := by
    simp only [evalCouplingSum, isingSpinProd_all_true, mul_one]
  have hdiff :
      evalCouplingSum K_sub (fun _ ↦ true) - evalCouplingSum K_sub σ =
        rhsVec ω W K_free σ := by
    by_cases hall : σ = fun _ ↦ true
    · subst hall
      simp [rhsVec_all_true]
    · have hrow := congrFun hG ⟨σ, hall⟩
      rw [Matrix.mulVec, dotProduct] at hrow
      have hsub_eq : (∑ x : NonemptySubset r, hadamardDiffMatrix r ⟨σ, hall⟩ x * K_sub x) =
          evalCouplingSum K_sub (fun _ ↦ true) - evalCouplingSum K_sub σ := by
        simp only [hadamardDiffMatrix_apply, evalCouplingSum, isingSpinProd_all_true, mul_one,
          one_sub_mul, Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun S _ ↦ by ring
      exact hsub_eq.symm.trans hrow
  have hS1 :
      0 < ∑ σr : Bool,
        Real.exp (freeBoundaryEnergy K_free σ σr) *
          shiftedProfileVec ω W
            (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr) := by
    refine Finset.sum_pos (fun σr _ ↦ mul_pos (Real.exp_pos _) ?_) Finset.univ_nonempty
    rw [shiftedProfileVec_def]; exact hW _
  have hS2 :
      0 < ∑ σr : Bool,
        Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) *
          shiftedProfileVec ω W (fun k : Fin r ↦ if _ : k.1 + 1 < r then true else σr) := by
    refine Finset.sum_pos (fun σr _ ↦ mul_pos (Real.exp_pos _) ?_) Finset.univ_nonempty
    rw [shiftedProfileVec_def]; exact hW _
  have hW0 : 0 < reducedProfileVec ω W (fun _ ↦ true) := by rw [reducedProfileVec_def]; exact hW _
  have hWσ : 0 < reducedProfileVec ω W σ := by rw [reducedProfileVec_def]; exact hW _
  have hexp := congrArg Real.exp hdiff
  rw [Real.exp_sub, rhsVec_def, Real.exp_sub, Real.exp_add, Real.exp_sub,
    Real.exp_log hS1, Real.exp_log hS2, Real.exp_log hW0, Real.exp_log hWσ] at hexp
  have h1 :
      Real.exp (evalCouplingSum K_sub σ) *
        (∑ σr : Bool,
          Real.exp (freeBoundaryEnergy K_free σ σr) *
            shiftedProfileVec ω W
              (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr)) =
        Real.exp (evalCouplingSum K_sub (fun _ ↦ true)) *
          (∑ σr : Bool,
            Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) *
              shiftedProfileVec ω W (fun k : Fin r ↦ if _ : k.1 + 1 < r then true else σr)) /
          reducedProfileVec ω W (fun _ ↦ true) * reducedProfileVec ω W σ := by
    have hmul_pos : Real.exp (evalCouplingSum K_sub σ) ≠ 0 := Real.exp_ne_zero _
    have hs2_ne : (∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) *
        shiftedProfileVec ω W (fun k : Fin r ↦ if _ : k.1 + 1 < r then true else σr)) ≠ 0 :=
      hS2.ne'
    have hw0_ne : reducedProfileVec ω W (fun _ ↦ true) ≠ 0 := hW0.ne'
    have hwσ_ne : reducedProfileVec ω W σ ≠ 0 := hWσ.ne'
    field_simp [hmul_pos, hs2_ne, hw0_ne, hwσ_ne] at hexp ⊢
    linarith
  rw [h1, hsum_all_true, disorderLambdaMax_def]

/-- Main eigenvector theorem (``, ``, ``):
under the disorder parameters `disorderDerivedCoupling ω W K_free`, `liftedEigenvector ω W` is a
strictly positive right eigenvector of `transferMatrix ω K` with eigenvalue
`disorderLambdaMax ω W K_free`. -/
theorem transferMatrix_mulVec_liftedEigenvector {r : ℕ} (hr : 1 ≤ r) (ω : Support r)
    {W : (ω.phiSubtype → Bool) → ℝ} (hW : ∀ τ, 0 < W τ) (K_free : Finset (Fin r) → ℝ) :
    transferMatrix ω (combinedCoupling K_free (disorderDerivedCoupling ω W K_free)) *ᵥ
        liftedEigenvector ω W =
      disorderLambdaMax ω W K_free • liftedEigenvector ω W := by
  let K_sub := disorderDerivedCoupling ω W K_free
  let K := combinedCoupling K_free K_sub
  ext p
  rw [transferMatrix_mulVec_liftedEigenvector_apply hr ω W K p]
  have hsub_eq : (fun S : NonemptySubset r ↦ K (S.1.map Fin.castSuccEmb)) = K_sub := by
    ext S; exact combinedCoupling_map_castSucc K_free K_sub S
  have hfree_eq : (fun T : Finset (Fin r) ↦ K (insert (Fin.last r) (T.map Fin.castSuccEmb))) =
      K_free := by
    ext T; exact combinedCoupling_insert_last K_free K_sub T
  rw [hsub_eq, hfree_eq, reduced_system_identity ω hW K_free
    (fun k : Fin r ↦ p ⟨ω.pos k.castSucc, ω.pos_lt_iMax k⟩),
    ← liftedEigenvector_eq_reducedProfileVec ω W p, Pi.smul_apply, smul_eq_mul]

/-- Exact Perron--Frobenius eigenvalue theorem: under the disorder parameters, the Perron root of
`transferMatrix` equals `disorderLambdaMax ω W K_free`. -/
theorem perronRoot_transferMatrix_disorder {r : ℕ} (hr : 1 ≤ r) (ω : Support r)
    {W : (ω.phiSubtype → Bool) → ℝ} (hW : ∀ τ, 0 < W τ) (K_free : Finset (Fin r) → ℝ) :
    (transferMatrix ω (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))).perronRoot =
      disorderLambdaMax ω W K_free :=
  perronRoot_eq_of_isIrreducible_mulVec (isIrreducible_transferMatrix ω _)
    (disorderLambdaMax_pos ω hW K_free).le
    (liftedEigenvector_pos ω hW)
    (transferMatrix_mulVec_liftedEigenvector hr ω hW K_free)

/-- Exact disorder free energy theorem (``):
$\lim_{L \to \infty} L^{-1} \ln Z_L = \ln \lambda_{\max}$. -/
theorem tendsto_freeEnergy_disorder {r : ℕ} (hr : 1 ≤ r) (ω : Support r)
    {W : (ω.phiSubtype → Bool) → ℝ} (hW : ∀ τ, 0 < W τ) (K_free : Finset (Fin r) → ℝ) :
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ r ω
            (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))))
      atTop (𝓝 (Real.log (disorderLambdaMax ω W K_free))) := by
  have h := tendsto_inv_mul_log_helicalPartition ω
    (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))
  rwa [perronRoot_transferMatrix_disorder hr ω hW K_free] at h

private lemma mulVec_pow_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {v : ι → ℝ} {r : ℝ} (hv : A *ᵥ v = r • v) :
    ∀ n : ℕ, (A ^ n) *ᵥ v = r ^ n • v
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, mulVec_pow_eq_smul A hv n, smul_smul,
        pow_succ']

private lemma pow_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ n : ℕ, ∀ i j, 0 ≤ (A ^ n) i j
  | 0, i, j => by
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | n + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA n i k) (hA k j)

/-- Exact finite-volume trace bounds for a transfer matrix admitting a positive disorder
eigenvector $V$ with eigenvalue $\lambda_{\max}$: for all $L > i_{\max} \ge 1$ and any uniform bound
$|\mathrm{localEnergy}(\omega, K, w)| \le C$,
$(W_{\min}/W_{\max}) e^{-i_{\max} C} \lambda_{\max}^{L - i_{\max}} \le Z_L \le 2^{i_{\max}}
\lambda_{\max}^L$. -/
theorem helicalPartition_bounds_of_localEnergy_le {r : ℕ} (hr : 1 ≤ r) (ω : Support r)
    {W : (ω.phiSubtype → Bool) → ℝ} {Wmin Wmax C : ℝ}
    (hWmin : 0 < Wmin) (hW_lo : ∀ τ, Wmin ≤ W τ) (hW_hi : ∀ τ, W τ ≤ Wmax)
    (K_free : Finset (Fin r) → ℝ)
    (hC : ∀ w : Fin (ω.iMax + 1) → Bool,
      |localEnergy ω (combinedCoupling K_free (disorderDerivedCoupling ω W K_free)) w| ≤ C)
    (L_tot : ℕ) [NeZero L_tot] (hL : ω.iMax < L_tot) :
    (Wmin / Wmax) * Real.exp (-((ω.iMax : ℝ) * C)) *
        disorderLambdaMax ω W K_free ^ (L_tot - ω.iMax) ≤
      helicalPartition L_tot ω (combinedCoupling K_free (disorderDerivedCoupling ω W K_free)) ∧
    helicalPartition L_tot ω (combinedCoupling K_free (disorderDerivedCoupling ω W K_free)) ≤
      (2 : ℝ) ^ ω.iMax * disorderLambdaMax ω W K_free ^ L_tot := by
  have hM : 0 < ω.iMax := ω.iMax_pos_of_one_le hr
  have hW : ∀ τ, 0 < W τ := fun τ ↦ lt_of_lt_of_le hWmin (hW_lo τ)
  let K := combinedCoupling K_free (disorderDerivedCoupling ω W K_free)
  let A := transferMatrix ω K
  let v := liftedEigenvector ω W
  let lam := disorderLambdaMax ω W K_free
  have hAv : A *ᵥ v = lam • v := transferMatrix_mulVec_liftedEigenvector hr ω hW K_free
  have hlam_pos : 0 < lam := disorderLambdaMax_pos ω hW K_free
  have hv_pos : ∀ p, 0 < v p := liftedEigenvector_pos ω hW
  have hv_lo : ∀ p, Wmin ≤ v p := fun p ↦ hW_lo _
  have hv_hi : ∀ p, v p ≤ Wmax := fun p ↦ hW_hi _
  have hWmax_pos : 0 < Wmax := lt_of_lt_of_le (hv_pos (fun _ ↦ true)) (hv_hi (fun _ ↦ true))
  have hA_nn : ∀ p q, 0 ≤ A p q := transferMatrix_nonneg ω K
  have hApow_nn : ∀ n p q, 0 ≤ (A ^ n) p q := pow_nonneg_of_nonneg hA_nn
  rw [helicalPartition_eq_trace_pow_transferMatrix L_tot ω K]
  constructor
  · let m := L_tot - ω.iMax
    have hsplit : L_tot = m + ω.iMax := by omega
    have hAiMax_ge : ∀ q p : Fin ω.iMax → Bool,
        Real.exp (-((ω.iMax : ℝ) * C)) ≤ (A ^ ω.iMax) q p := by
      intro q p
      obtain ⟨k, hk⟩ : ∃ k : ℕ, ω.iMax = k + 1 := ⟨ω.iMax - 1, by omega⟩
      have hpow_eq : (A ^ ω.iMax) q p =
          ∑ w : Fin k → (Fin ω.iMax → Bool),
            ∏ t : Fin (k + 1),
              A (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) q w t)
                (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w p t) := by
        have h1 : A ^ ω.iMax = A ^ (k + 1) := by congr 1
        rw [h1, Matrix.pow_succ_apply_eq_sum_prod]
      rw [hpow_eq]
      let w₀ : Fin k → (Fin ω.iMax → Bool) := fun t j ↦
        if h : (t.1 + 1 + j.1) < ω.iMax then q ⟨t.1 + 1 + j.1, h⟩
        else p ⟨t.1 + 1 + j.1 - ω.iMax, by omega⟩
      have hterm_ge : Real.exp (-((ω.iMax : ℝ) * C)) ≤
          ∏ t : Fin (k + 1),
            A (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) q w₀ t)
              (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ p t) := by
        have hfac : ∀ t : Fin (k + 1),
            Real.exp (-C) ≤
              A (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) q w₀ t)
                (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ p t) := by
          intro t
          have hov : ∀ j : Fin (ω.iMax - 1),
              Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) q w₀ t ⟨j.1 + 1, by omega⟩ =
                Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ p t ⟨j.1, by omega⟩ := by
            intro j
            have hk_eq : k = ω.iMax - 1 := by omega
            have hj_lt : j.1 < k := by omega
            refine Fin.cases ?_ (fun t' ↦ ?_) t
            · simp only [Fin.cons_zero]
              rcases Nat.eq_zero_or_pos k with hk0 | hkpos
              · exfalso; omega
              · have h0 : (0 : Fin (k + 1)) = (⟨0, hkpos⟩ : Fin k).castSucc := by ext; rfl
                rw [h0, Fin.snoc_castSucc]
                have hlt : 1 + j.1 < ω.iMax := by omega
                have hw₀ : w₀ ⟨0, hkpos⟩ ⟨j.1, by omega⟩ = q ⟨1 + j.1, hlt⟩ := by
                  change (if h : (0 + 1 + j.1) < ω.iMax then q ⟨0 + 1 + j.1, h⟩
                    else p ⟨0 + 1 + j.1 - ω.iMax, by omega⟩) = q ⟨1 + j.1, hlt⟩
                  split_ifs with hcond
                  · congr 1
                  · exfalso; omega
                rw [hw₀]
                congr 1; ext; dsimp; exact Nat.add_comm j.1 1
            · simp only [Fin.cons_succ]
              rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt t'.isLt) with hlast | hlt
              · have hsnoc : Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ p t'.succ = p := by
                  have heq : t'.succ = Fin.last k := by ext; dsimp; omega
                  rw [heq, Fin.snoc_last]
                rw [hsnoc]
                have hge : ¬ (t'.1 + 1 + (j.1 + 1) < ω.iMax) := by omega
                simp only [w₀, dite_eq_right hge]
                congr 1; ext; dsimp; omega
              · have hsnoc : Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ p t'.succ =
                    w₀ ⟨t'.1 + 1, hlt⟩ := by
                  have heq : t'.succ = (⟨t'.1 + 1, hlt⟩ : Fin k).castSucc := by ext; simp
                  rw [heq, Fin.snoc_castSucc]
                rw [hsnoc]
                simp only [w₀]
                split_ifs
                · congr 1; ext; dsimp; omega
                · exfalso; omega
                · exfalso; omega
                · congr 1; ext; dsimp; omega
          change transferMatrix ω K _ _ ≥ _
          rw [transferMatrix_apply_of_pos ω hM, ite_eq_left hov]
          refine Real.exp_le_exp.mpr ?_
          have hbound := hC (joinWindow hM (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) q w₀ t)
            (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ p t))
          linarith [neg_abs_le (localEnergy ω K (joinWindow hM
            (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) q w₀ t)
            (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ p t)))]
        have hprod_ge :
            (∏ _t : Fin (k + 1), Real.exp (-C)) ≤
              ∏ t : Fin (k + 1),
                A (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) q w₀ t)
                  (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ p t) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun t _ ↦ hfac t
        have hprod_exp : (∏ _t : Fin (k + 1), Real.exp (-C)) = Real.exp (-((ω.iMax : ℝ) * C)) := by
          rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]
          congr 1
          have : (ω.iMax : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk
          rw [this]; ring
        exact hprod_exp ▸ hprod_ge
      have hterm_le : ∏ t : Fin (k + 1),
            A (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) q w₀ t)
              (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ p t) ≤
          ∑ w : Fin k → (Fin ω.iMax → Bool),
            ∏ t : Fin (k + 1),
              A (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) q w t)
                (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w p t) :=
        Finset.single_le_sum
          (f := fun w : Fin k → (Fin ω.iMax → Bool) ↦
            ∏ t : Fin (k + 1),
              A (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) q w t)
                (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w p t))
          (fun w _ ↦ Finset.prod_nonneg fun t _ ↦ hA_nn _ _) (mem_univ w₀)
      exact hterm_ge.trans hterm_le
    let p₀ : Fin ω.iMax → Bool := fun _ ↦ true
    have hdiag_le : (A ^ L_tot) p₀ p₀ ≤ (A ^ L_tot).trace :=
      Finset.single_le_sum (fun p _ ↦ hApow_nn L_tot p p) (mem_univ p₀)
    have hmul_row : (A ^ L_tot) p₀ p₀ =
        ∑ q : Fin ω.iMax → Bool, (A ^ m) p₀ q * (A ^ ω.iMax) q p₀ := by
      have hpow : A ^ L_tot = A ^ m * A ^ ω.iMax := by
        rw [← pow_add, ← hsplit]
      rw [hpow, Matrix.mul_apply]
    have hrow_ge :
        (∑ q : Fin ω.iMax → Bool, (A ^ m) p₀ q) * Real.exp (-((ω.iMax : ℝ) * C)) ≤
          (A ^ L_tot) p₀ p₀ := by
      rw [hmul_row, Finset.sum_mul]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hAiMax_ge q p₀) (hApow_nn m p₀ q)
    have hrow_v : (∑ q : Fin ω.iMax → Bool, (A ^ m) p₀ q) * Wmax ≥ lam ^ m * Wmin := by
      have hAmv : ∑ q : Fin ω.iMax → Bool, (A ^ m) p₀ q * v q = lam ^ m * v p₀ := by
        have := congrFun (mulVec_pow_eq_smul A hAv m) p₀
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
      have hle1 : ∑ q : Fin ω.iMax → Bool, (A ^ m) p₀ q * v q ≤
          ∑ q : Fin ω.iMax → Bool, (A ^ m) p₀ q * Wmax :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hv_hi q) (hApow_nn m p₀ q)
      rw [← Finset.sum_mul] at hle1
      have hle2 : lam ^ m * Wmin ≤ lam ^ m * v p₀ :=
        mul_le_mul_of_nonneg_left (hv_lo p₀) (pow_nonneg hlam_pos.le m)
      linarith
    have hsum_ge : (Wmin / Wmax) * lam ^ m ≤ ∑ q : Fin ω.iMax → Bool, (A ^ m) p₀ q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hWmax_pos]
      linarith
    have hcomb : (Wmin / Wmax) * Real.exp (-((ω.iMax : ℝ) * C)) * lam ^ m ≤ (A ^ L_tot) p₀ p₀ := by
      calc (Wmin / Wmax) * Real.exp (-((ω.iMax : ℝ) * C)) * lam ^ m
          = ((Wmin / Wmax) * lam ^ m) * Real.exp (-((ω.iMax : ℝ) * C)) := by ring
        _ ≤ (∑ q : Fin ω.iMax → Bool, (A ^ m) p₀ q) * Real.exp (-((ω.iMax : ℝ) * C)) :=
            mul_le_mul_of_nonneg_right hsum_ge (Real.exp_pos _).le
        _ ≤ (A ^ L_tot) p₀ p₀ := hrow_ge
    exact hcomb.trans hdiag_le
  · have hdiag_le : ∀ p : Fin ω.iMax → Bool, (A ^ L_tot) p p ≤ lam ^ L_tot := by
      intro p
      have hALv : ∑ q : Fin ω.iMax → Bool, (A ^ L_tot) p q * v q = lam ^ L_tot * v p := by
        have := congrFun (mulVec_pow_eq_smul A hAv L_tot) p
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
      have hle : (A ^ L_tot) p p * v p ≤ ∑ q : Fin ω.iMax → Bool, (A ^ L_tot) p q * v q :=
        Finset.single_le_sum (fun q _ ↦ mul_nonneg (hApow_nn L_tot p q) (hv_pos q).le) (mem_univ p)
      rw [hALv] at hle
      exact (mul_le_mul_iff_left₀ (hv_pos p)).mp hle
    change ∑ p : Fin ω.iMax → Bool, (A ^ L_tot) p p ≤ (2 : ℝ) ^ ω.iMax * lam ^ L_tot
    have hsum_le : ∑ p : Fin ω.iMax → Bool, (A ^ L_tot) p p ≤
        ∑ _p : Fin ω.iMax → Bool, lam ^ L_tot :=
      Finset.sum_le_sum fun p _ ↦ hdiag_le p
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] using hsum_le

/-- Growing-lattice thermodynamic limit (``, ``): for any
sequence of lattices with varying transverse sizes $L_1^{(n)}, \dots, L_{\nu-1}^{(n)}$, total
volume $L_n$, and supports $\omega_n$ of fixed rank $r \ge 1$ satisfying $i_{\max}^{(n)} < L_n$,
$i_{\max}^{(n)} / L_n \to 0$, uniform local energy bound $C$, and uniform positive eigenvector
bounds $0 < W_{\min} \le W_n \le W_{\max}$, if $\ln \lambda_{\max}^{(n)} \to \ell$ then the
finite-volume free energy per spin satisfies $L_n^{-1} \ln Z_{L_n} \to \ell$. -/
theorem tendsto_freeEnergy_growingLattice {r : ℕ} (hr : 1 ≤ r)
    (L_n : ℕ → ℕ) (hL_ne : ∀ n, NeZero (L_n n))
    (ω_n : ℕ → Support r) (W_n : ∀ n, ((ω_n n).phiSubtype → Bool) → ℝ)
    (K_free_n : ℕ → Finset (Fin r) → ℝ)
    {Wmin Wmax C l : ℝ} (hWmin : 0 < Wmin)
    (hW_lo : ∀ n τ, Wmin ≤ W_n n τ) (hW_hi : ∀ n τ, W_n n τ ≤ Wmax)
    (hC : ∀ n (w : Fin (ω_n n).iMax.succ → Bool),
      |localEnergy (ω_n n)
        (combinedCoupling (K_free_n n) (disorderDerivedCoupling (ω_n n) (W_n n) (K_free_n n))) w| ≤
        C)
    (hL_gt : ∀ᶠ n in atTop, (ω_n n).iMax < L_n n)
    (hratio : Tendsto (fun n ↦ ((ω_n n).iMax : ℝ) / (L_n n : ℝ)) atTop (𝓝 0))
    (hL_inf : Tendsto (fun n ↦ (L_n n : ℝ)) atTop atTop)
    (hlam : Tendsto (fun n ↦ Real.log (disorderLambdaMax (ω_n n) (W_n n) (K_free_n n)))
      atTop (𝓝 l)) :
    Tendsto (fun n ↦ (L_n n : ℝ)⁻¹ *
        Real.log (@helicalPartition (L_n n) (hL_ne n) r (ω_n n)
          (combinedCoupling (K_free_n n)
            (disorderDerivedCoupling (ω_n n) (W_n n) (K_free_n n)))))
      atTop (𝓝 l) := by
  have hW : ∀ n τ, 0 < W_n n τ := fun n τ ↦ lt_of_lt_of_le hWmin (hW_lo n τ)
  have hWmax_pos : 0 < Wmax := by
    have h0 : Wmin ≤ W_n 0 (fun _ ↦ true) := hW_lo 0 _
    have h1 : W_n 0 (fun _ ↦ true) ≤ Wmax := hW_hi 0 _
    linarith
  let lo_fn : ℕ → ℝ := fun n ↦
    (L_n n : ℝ)⁻¹ * Real.log (Wmin / Wmax) -
      ((ω_n n).iMax : ℝ) / (L_n n : ℝ) *
        (C + Real.log (disorderLambdaMax (ω_n n) (W_n n) (K_free_n n))) +
      Real.log (disorderLambdaMax (ω_n n) (W_n n) (K_free_n n))
  let hi_fn : ℕ → ℝ := fun n ↦
    ((ω_n n).iMax : ℝ) / (L_n n : ℝ) * Real.log 2 +
      Real.log (disorderLambdaMax (ω_n n) (W_n n) (K_free_n n))
  have hlo_lim : Tendsto lo_fn atTop (𝓝 l) := by
    have h1 : Tendsto (fun n ↦ (L_n n : ℝ)⁻¹ * Real.log (Wmin / Wmax)) atTop
        (𝓝 (0 * Real.log (Wmin / Wmax))) :=
      (tendsto_inv_atTop_zero.comp hL_inf).mul tendsto_const_nhds
    have h2 : Tendsto (fun n ↦ ((ω_n n).iMax : ℝ) / (L_n n : ℝ) *
        (C + Real.log (disorderLambdaMax (ω_n n) (W_n n) (K_free_n n))))
        atTop (𝓝 (0 * (C + l))) :=
      hratio.mul (tendsto_const_nhds.add hlam)
    simpa [lo_fn] using (h1.sub h2).add hlam
  have hhi_lim : Tendsto hi_fn atTop (𝓝 l) := by
    have h1 : Tendsto (fun n ↦ ((ω_n n).iMax : ℝ) / (L_n n : ℝ) * Real.log 2)
        atTop (𝓝 (0 * Real.log 2)) :=
      hratio.mul tendsto_const_nhds
    simpa [hi_fn] using h1.add hlam
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hL_gt] with n hn
    have hM := (ω_n n).iMax_pos_of_one_le hr
    have hLn_pos : (0 : ℝ) < L_n n := by
      have : 0 < L_n n := hM.trans hn
      exact_mod_cast this
    have hb := (@helicalPartition_bounds_of_localEnergy_le r hr (ω_n n) (W_n n) Wmin Wmax C hWmin
      (hW_lo n) (hW_hi n) (K_free_n n) (hC n) (L_n n) (hL_ne n) hn).1
    have hlam_pos : 0 < disorderLambdaMax (ω_n n) (W_n n) (K_free_n n) :=
      disorderLambdaMax_pos (ω_n n) (hW n) (K_free_n n)
    have hpos_lhs : 0 < (Wmin / Wmax) * Real.exp (-(((ω_n n).iMax : ℝ) * C)) *
        disorderLambdaMax (ω_n n) (W_n n) (K_free_n n) ^ (L_n n - (ω_n n).iMax) :=
      mul_pos (mul_pos (div_pos hWmin hWmax_pos) (Real.exp_pos _))
        (pow_pos hlam_pos _)
    have hlog := Real.log_le_log hpos_lhs hb
    rw [Real.log_mul (mul_pos (div_pos hWmin hWmax_pos) (Real.exp_pos _)).ne'
        (pow_pos hlam_pos _).ne',
      Real.log_mul (div_pos hWmin hWmax_pos).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow] at hlog
    have hsub : ((L_n n - (ω_n n).iMax : ℕ) : ℝ) = (L_n n : ℝ) - ((ω_n n).iMax : ℝ) := by
      exact Nat.cast_sub hn.le
    rw [hsub] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hLn_pos).le
    have hsimp : (L_n n : ℝ)⁻¹ * (Real.log (Wmin / Wmax) + -(((ω_n n).iMax : ℝ) * C) +
        ((L_n n : ℝ) - ((ω_n n).iMax : ℝ)) *
          Real.log (disorderLambdaMax (ω_n n) (W_n n) (K_free_n n))) = lo_fn n := by
      dsimp [lo_fn]
      field_simp [hLn_pos.ne']
      ring
    linarith
  · filter_upwards [hL_gt] with n hn
    have hM := (ω_n n).iMax_pos_of_one_le hr
    have hLn_pos : (0 : ℝ) < L_n n := by
      have : 0 < L_n n := hM.trans hn
      exact_mod_cast this
    have hb := (@helicalPartition_bounds_of_localEnergy_le r hr (ω_n n) (W_n n) Wmin Wmax C hWmin
      (hW_lo n) (hW_hi n) (K_free_n n) (hC n) (L_n n) (hL_ne n) hn).2
    have hZ_pos : 0 < @helicalPartition (L_n n) (hL_ne n) r (ω_n n)
        (combinedCoupling (K_free_n n)
          (disorderDerivedCoupling (ω_n n) (W_n n) (K_free_n n))) :=
      helicalPartition_pos _ _ _
    have hlam_pos : 0 < disorderLambdaMax (ω_n n) (W_n n) (K_free_n n) :=
      disorderLambdaMax_pos (ω_n n) (hW n) (K_free_n n)
    have hlog := Real.log_le_log hZ_pos hb
    rw [Real.log_mul (pow_pos two_pos _).ne' (pow_pos hlam_pos _).ne',
      Real.log_pow, Real.log_pow] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hLn_pos).le
    have hsimp : (L_n n : ℝ)⁻¹ * (((ω_n n).iMax : ℝ) * Real.log 2 +
        (L_n n : ℝ) * Real.log (disorderLambdaMax (ω_n n) (W_n n) (K_free_n n))) = hi_fn n := by
      dsimp [hi_fn]
      field_simp [hLn_pos.ne']
    linarith

/-- Converse uniqueness (``--``): for ANY coupling function $K$
admitting `liftedEigenvector ω W` as a right eigenvector with eigenvalue $\lambda$,
taking $K_{\mathrm{free}}(T) = K(T \cup \{\omega^r\})$ uniquely forces $\lambda = \lambda_{\max}$
and $K(S) = \mathrm{disorderDerivedCoupling}(\omega, W, K_{\mathrm{free}})(S)$ for every
nonempty $S \subseteq \Omega'$. -/
theorem disorderCoupling_unique_of_eigenvector {r : ℕ} (hr : 1 ≤ r) (ω : Support r)
    {W : (ω.phiSubtype → Bool) → ℝ} (hW : ∀ τ, 0 < W τ)
    (K : Finset (Fin (r + 1)) → ℝ) (lam : ℝ)
    (heig : transferMatrix ω K *ᵥ liftedEigenvector ω W = lam • liftedEigenvector ω W) :
    let K_free : Finset (Fin r) → ℝ :=
      fun T ↦ K (insert (Fin.last r) (T.map Fin.castSuccEmb))
    lam = disorderLambdaMax ω W K_free ∧
      ∀ S : NonemptySubset r,
        K (S.1.map Fin.castSuccEmb) = disorderDerivedCoupling ω W K_free S := by
  intro K_free
  classical
  let K_sub_actual : NonemptySubset r → ℝ := fun S ↦ K (S.1.map Fin.castSuccEmb)
  have h_row_eq : ∀ σ : Fin r → Bool,
      Real.exp (evalCouplingSum K_sub_actual σ) *
        (∑ σr : Bool,
          Real.exp (freeBoundaryEnergy K_free σ σr) *
            shiftedProfileVec ω W
              (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr)) =
        lam * reducedProfileVec ω W σ := by
    intro σ
    let p : Fin ω.iMax → Bool := fun j ↦
      if h : ∃ k : Fin r, ω.pos k.castSucc = j.1 then σ h.choose else true
    have hp_eval : ∀ k : Fin r, p ⟨ω.pos k.castSucc, ω.pos_lt_iMax k⟩ = σ k := by
      intro k
      dsimp [p]
      have hex : ∃ k' : Fin r,
          ω.pos k'.castSucc = (⟨ω.pos k.castSucc, ω.pos_lt_iMax k⟩ : Fin ω.iMax).1 := ⟨k, rfl⟩
      rw [dite_eq_left hex]
      congr 1
      have hpos := hex.choose_spec
      dsimp at hpos
      have hcs : hex.choose.castSucc = k.castSucc := ω.strictMono_pos.injective hpos
      exact Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val hcs)
    have heig_p := congrFun heig p
    rw [transferMatrix_mulVec_liftedEigenvector_apply hr ω W K p, Pi.smul_apply,
      smul_eq_mul] at heig_p
    have hp_fun : (fun k : Fin r ↦ p ⟨ω.pos k.castSucc, ω.pos_lt_iMax k⟩) = σ :=
      funext hp_eval
    have hv_eq : liftedEigenvector ω W p = reducedProfileVec ω W σ := by
      rw [liftedEigenvector_eq_reducedProfileVec, hp_fun]
    have h_lhs :
        Real.exp (evalCouplingSum K_sub_actual (fun k ↦ p ⟨ω.pos k.castSucc, ω.pos_lt_iMax k⟩)) *
          (∑ σr : Bool,
            Real.exp (freeBoundaryEnergy K_free
              (fun k ↦ p ⟨ω.pos k.castSucc, ω.pos_lt_iMax k⟩) σr) *
            shiftedProfileVec ω W
              (fun k : Fin r ↦
                if hk : k.1 + 1 < r then
                  (fun m ↦ p ⟨ω.pos m.castSucc, ω.pos_lt_iMax m⟩) ⟨k.1 + 1, hk⟩
                else σr)) =
          Real.exp (evalCouplingSum K_sub_actual σ) *
            (∑ σr : Bool,
              Real.exp (freeBoundaryEnergy K_free σ σr) *
                shiftedProfileVec ω W
                  (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr)) := by
      rw [hp_fun]
    exact h_lhs.symm.trans (heig_p.trans (by rw [hv_eq]))
  have hS_pos : ∀ σ : Fin r → Bool,
      0 < ∑ σr : Bool,
        Real.exp (freeBoundaryEnergy K_free σ σr) *
          shiftedProfileVec ω W
            (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr) := by
    intro σ
    refine Finset.sum_pos (fun σr _ ↦ mul_pos (Real.exp_pos _) ?_) Finset.univ_nonempty
    rw [shiftedProfileVec_def]; exact hW _
  have hlam_pos : 0 < lam := by
    have h0 := h_row_eq (fun _ ↦ true)
    have hW0 : 0 < reducedProfileVec ω W (fun _ ↦ true) := by rw [reducedProfileVec_def]; exact hW _
    have hprod_pos : 0 < Real.exp (evalCouplingSum K_sub_actual (fun _ ↦ true)) *
        ∑ σr : Bool,
          Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) *
            shiftedProfileVec ω W (fun k : Fin r ↦ if _ : k.1 + 1 < r then true else σr) :=
      mul_pos (Real.exp_pos _) (hS_pos (fun _ ↦ true))
    have : 0 < lam * reducedProfileVec ω W (fun _ ↦ true) := h0 ▸ hprod_pos
    exact (mul_pos_iff_of_pos_right hW0).mp this
  have hsys : hadamardDiffMatrix r *ᵥ K_sub_actual =
      fun σ : NonAllTrueBool r ↦ rhsVec ω W K_free σ.1 := by
    ext σ
    have hall := h_row_eq (fun _ ↦ true)
    have hσ := h_row_eq σ.1
    have hW0 : 0 < reducedProfileVec ω W (fun _ ↦ true) := by rw [reducedProfileVec_def]; exact hW _
    have hWσ : 0 < reducedProfileVec ω W σ.1 := by rw [reducedProfileVec_def]; exact hW _
    have hratio :
        Real.exp (evalCouplingSum K_sub_actual (fun _ ↦ true) -
          evalCouplingSum K_sub_actual σ.1) =
          Real.exp (rhsVec ω W K_free σ.1) := by
      rw [Real.exp_sub, rhsVec_def, Real.exp_sub, Real.exp_add, Real.exp_sub,
        Real.exp_log (hS_pos σ.1), Real.exp_log (hS_pos (fun _ ↦ true)),
        Real.exp_log hW0, Real.exp_log hWσ]
      have hdiv_all : Real.exp (evalCouplingSum K_sub_actual (fun _ ↦ true)) =
          lam * reducedProfileVec ω W (fun _ ↦ true) /
            (∑ σr : Bool,
              Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) *
                shiftedProfileVec ω W (fun k : Fin r ↦ if _ : k.1 + 1 < r then true else σr)) :=
        eq_div_of_mul_eq (hS_pos (fun _ ↦ true)).ne' hall
      have hdiv_σ : Real.exp (evalCouplingSum K_sub_actual σ.1) =
          lam * reducedProfileVec ω W σ.1 /
            (∑ σr : Bool,
              Real.exp (freeBoundaryEnergy K_free σ.1 σr) *
                shiftedProfileVec ω W
                  (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ.1 ⟨k.1 + 1, hk⟩ else σr)) :=
        eq_div_of_mul_eq (hS_pos σ.1).ne' hσ
      rw [hdiv_all, hdiv_σ]
      have h1 := (hS_pos (fun _ ↦ true)).ne'
      have h2 := (hS_pos σ.1).ne'
      have h3 := hW0.ne'
      have h4 := hWσ.ne'
      have h5 := hlam_pos.ne'
      field_simp [h1, h2, h3, h4, h5]
    have hlog := Real.exp_injective hratio
    rw [Matrix.mulVec, dotProduct]
    have hsub_eq : (∑ x : NonemptySubset r, hadamardDiffMatrix r σ x * K_sub_actual x) =
        evalCouplingSum K_sub_actual (fun _ ↦ true) - evalCouplingSum K_sub_actual σ.1 := by
      simp only [hadamardDiffMatrix_apply, evalCouplingSum, isingSpinProd_all_true, mul_one,
        one_sub_mul, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun S _ ↦ by ring
    exact hsub_eq.trans hlog
  have hK_eq : K_sub_actual = disorderDerivedCoupling ω W K_free :=
    (hadamardDiffMatrix_mulVec_eq_iff r K_sub_actual _).mp hsys
  have hlam_eq : lam = disorderLambdaMax ω W K_free := by
    have hall := h_row_eq (fun _ ↦ true)
    have hW0 : reducedProfileVec ω W (fun _ ↦ true) ≠ 0 := by
      rw [reducedProfileVec_def]; exact (hW _).ne'
    have hK_sum : evalCouplingSum K_sub_actual (fun _ ↦ true) =
        ∑ S : NonemptySubset r, disorderDerivedCoupling ω W K_free S := by
      rw [hK_eq]
      simp only [evalCouplingSum, isingSpinProd_all_true, mul_one]
    rw [hK_sum] at hall
    rw [disorderLambdaMax_def]
    exact eq_div_of_mul_eq hW0 hall.symm
  exact ⟨hlam_eq, fun S ↦ congrFun hK_eq S⟩

end GeneralDisorder

end Papers.arxiv_2103_08425

end
