module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Ryba,
   "Kronecker Comultiplication of Stable Characters and Restriction From S_{mn} to S_m x S_n",
   arXiv:2112.01456, https://arxiv.org/abs/2112.01456. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.KroneckerComul
public import PaperLib.Combinatorics.SymmetricFunction.LyndonPlethysm
public import PaperLib.Combinatorics.SymmetricFunction.Omega

import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Stable Characters $\tilde{s}_\lambda$ and Permutation Eigenvalue Power Sums

This module formalizes Proposition 3.1(1),(3) and the permutation-eigenvalue power-sum evaluation
from Sections 3–4 of Christopher Ryba, *Kronecker Comultiplication of Stable Characters and
Restriction From $S_{mn}$ to $S_m \times S_n$* (`arXiv:2112.01456`):

1. **Irreducible character basis $\tilde{s}_\lambda$ (Proposition 3.1(1),(3))**:
   `Papers.arxiv_2112_01456.stableCharCoeff` proves $\mathbb{Z}$-integrality of the expansion
   coefficients $(-1)^{|\lambda| - |\mu|} \langle s_{\lambda'}, s_{\mu'}[L] H \rangle \in
   \mathbb{Z}$, allowing `Papers.arxiv_2112_01456.stableCharSymm` to define $\tilde{s}_\lambda
   \in \Lambda_R$ over any commutative ring `R` (including `R = ℤ`), proving base-change
   equivariance (`symBaseChange_stableCharSymm`), degree $|\lambda|$ and leading term $s_\lambda$
   (`stableCharSymm_apply_self`, `stableCharSymm_apply_eq_zero_of_lt`), unrestricted summation
   (`stableCharSymm_eq_sum_range`), the genuine $\mathbb{Z}$-module (and general $R$-module)
   upper-unitriangular basis `stableCharSymmBasis`, and finite-degree span
   `exists_repr_stableCharSymm_of_le`.
2. **Permutation eigenvalues and power-sum evaluation**:
   `Papers.arxiv_2112_01456.cycleRoots` and `Papers.arxiv_2112_01456.permEigenvalues` encode
   the eigenvalues of $g \in S_n \subset GL_n(\mathbb{C})$, and
   `evalMultiset_permEigenvalues_stablePsum` identifies $p_r(E(g))$ with the fixed-point count
   $\#\{i \in \mathrm{Fin}\,n \mid g^r(i) = i\}$.

## Main declarations

- `Papers.arxiv_2112_01456.stableCharCoeff`,
  `Papers.arxiv_2112_01456.stableCharSymm`,
  `Papers.arxiv_2112_01456.symBaseChange_stableCharSymm`,
  `Papers.arxiv_2112_01456.stableCharSymm_apply_self`,
  `Papers.arxiv_2112_01456.stableCharSymm_apply_eq_zero_of_lt`,
  `Papers.arxiv_2112_01456.stableCharSymm_eq_sum_range`,
  `Papers.arxiv_2112_01456.stableCharSymmBasis`,
  `Papers.arxiv_2112_01456.exists_repr_stableCharSymm_of_le`: the integral irreducible
  character basis $\tilde{s}_\lambda$ over $\mathbb{Z}$ and arbitrary commutative rings $R$
  (Proposition 3.1(1),(3)).
- `Papers.arxiv_2112_01456.cycleRoots`, `Papers.arxiv_2112_01456.permEigenvalues`,
  `Papers.arxiv_2112_01456.card_permEigenvalues`,
  `Papers.arxiv_2112_01456.evalMultiset_permEigenvalues_stablePsum`: permutation eigenvalues and
  power-sum evaluation on $S_n$.

## Source correspondence

- Proposition 3.1 (`kron_comult.tex`, lines 350–365): `stableCharSymm`,
  `stableCharSymm_apply_eq_zero_of_lt`, `stableCharSymm_apply_self`,
  `stableCharSymm_eq_sum_range`, `stableCharSymmBasis`, `exists_repr_stableCharSymm_of_le`.
- Section 3 & Section 4 Permutation eigenvalues (`kron_comult.tex`, lines 349, 354, 417–420):
  `cycleRoots`, `permEigenvalues`, `card_permEigenvalues`,
  `evalMultiset_permEigenvalues_stablePsum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_01456

open DirectSum Finset MvPolynomial TauCeti TauCeti.SymmetricFunction
open YoungDiagram (ofPartition card_ofPartition)

private theorem directSum_finset_sum_apply {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → SymmetricFunction R) (m : ℕ) :
    (∑ x ∈ s, g x) m = ∑ x ∈ s, g x m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### 1. The irreducible character basis $\tilde{s}_\lambda$ over $\mathbb{Z}$ and rings -/

section IntegralCoeffs

private theorem exists_integral_lyndonSymm_baseChange (q : ℕ) :
    ∃ l : stableSymmetricSubmodule ℤ q,
      symBaseChange (Int.castRingHom ℚ) (DirectSum.of _ q l) =
        DirectSum.of _ q (lyndonSymm ℚ q) := by
  obtain ⟨l, hl⟩ := exists_integral_lyndonSymm (R := ℚ) q
  refine ⟨l, ?_⟩
  rw [symBaseChange_of]
  set w : stableSymmetricSubmodule ℚ q :=
    ∑ ν : q.Partition, Int.castRingHom ℚ ((stableSchurBasis ℤ q).repr l ν) • stableSchur ℚ ν
  congr 1
  refine (stableSymmetricProjEquiv ℚ le_rfl).injective (Subtype.ext ?_)
  have hw_spec : (stableSymmetricProjEquiv ℚ le_rfl w : MvPolynomial (Fin q) ℚ) =
      specialization ℚ q (symBaseChange (Int.castRingHom ℚ) (DirectSum.of _ q l)) := by
    rw [symBaseChange_of, specialization_of, stableSymmetricProjEquiv_apply]
  rw [hw_spec, specialization_symBaseChange, specialization_of]
  have hl_spec := congrArg
    (fun x : symmetricHomogeneousSubmodule (Fin q) ℚ q ↦ (x : MvPolynomial (Fin q) ℚ))
    (congrArg (stableSymmetricProjEquiv ℚ le_rfl) hl)
  rw [LinearEquiv.apply_symm_apply] at hl_spec
  exact hl_spec

private theorem completedTrunc_totalLyndon_eq_sum (A : Type*) [CommRing A] [Algebra ℚ A]
    (N : ℕ) :
    completedTrunc A N (totalLyndon A) =
      ∑ q ∈ Finset.range (N + 1), DirectSum.of _ q (lyndonSymm A q) := by
  classical
  refine DirectSum.ext fun m ↦ ?_
  rw [directSum_finset_sum_apply]
  by_cases hm : m ≤ N
  · rw [completedTrunc_apply_of_le _ hm, totalLyndon_coeff, Finset.sum_eq_single m
      (fun q _ hqm ↦ DirectSum.of_eq_of_ne _ _ _ hqm.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot),
      DirectSum.of_eq_same]
  · rw [completedTrunc_apply_of_lt _ (not_le.mp hm)]
    refine (Finset.sum_eq_zero fun q hq ↦ DirectSum.of_eq_of_ne _ _ _ ?_).symm
    have hq' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    omega

private theorem coeff_plethysmCompleted_totalLyndon_mul_totalH_eq
    (A : Type*) [CommRing A] [Algebra ℚ A] {d m : ℕ} (mu : m.Partition) :
    (plethysmCompleted A (DirectSum.of _ m (stableSchur A mu.conjugate))
        (totalLyndon A) * totalH A).coeff d =
      (plethysm A (DirectSum.of _ m (stableSchur A mu.conjugate))
        (completedTrunc A d (totalLyndon A)) *
        ∑ j ∈ Finset.range (d + 1), DirectSum.of _ j (stableHsymm A j)) d := by
  classical
  refine stableSymmetricSubmodule_ext fun r ↦ Subtype.ext ?_
  rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let P : SymmetricFunction A :=
    plethysm A (DirectSum.of _ m (stableSchur A mu.conjugate))
      (completedTrunc A d (totalLyndon A))
  let H : SymmetricFunction A :=
    ∑ j ∈ Finset.range (d + 1), DirectSum.of _ j (stableHsymm A j)
  have hmul_sum : P * H = ∑ a ∈ P.support, ∑ b ∈ Finset.range (d + 1),
      DirectSum.of (fun k ↦ stableSymmetricSubmodule A k) (a + b)
        (stableSymmetricMul A a b (P a) (stableHsymm A b)) := by
    conv_lhs => rw [← DirectSum.sum_support_of P]
    dsimp only [H]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact ext_specialization fun s ↦ by
      rw [map_mul, specialization_of, specialization_of, specialization_of,
        coe_stableSymmetricProj_stableSymmetricMul]
  have hrhs : (stableSymmetricProj A d r ((P * H) d) : MvPolynomial (Fin r) A) =
      ∑ a ∈ P.support ∪ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        if a + b = d then
          (stableSymmetricProj A a r (P a) : MvPolynomial (Fin r) A) *
            (stableSymmetricProj A b r (stableHsymm A b) : MvPolynomial (Fin r) A)
        else 0 := by
    rw [hmul_sum, directSum_finset_sum_apply, map_sum, Submodule.coe_sum,
      ← Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.range (d + 1)))]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [directSum_finset_sum_apply, map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a + b = d
      · rw [ite_eq_left hab]; subst hab
        rw [DirectSum.of_eq_same, coe_stableSymmetricProj_stableSymmetricMul]
      · rw [ite_eq_right hab, DirectSum.of_eq_of_ne (β := fun k ↦ stableSymmetricSubmodule A k)
          (a + b) d _ (Ne.symm hab), map_zero, Submodule.coe_zero]
    · intro a _ ha_not
      have ha0 : P a = 0 := DFinsupp.notMem_support_iff.mp ha_not
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs <;> simp [ha0]
  have hrhs' : (stableSymmetricProj A d r ((P * H) d) : MvPolynomial (Fin r) A) =
      ∑ a ∈ Finset.range (d + 1),
        (stableSymmetricProj A a r (P a) : MvPolynomial (Fin r) A) *
          (stableSymmetricProj A (d - a) r (stableHsymm A (d - a)) : MvPolynomial (Fin r) A) := by
    rw [hrhs, ← Finset.sum_subset (Finset.subset_union_right (s₁ := P.support))]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Finset.sum_eq_single (d - a)]
      · rw [ite_eq_left (Nat.add_sub_of_le had)]
      · intro b _ hbne; rw [ite_eq_right (fun h ↦ hbne (by omega))]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro a _ ha_not
      have had : d < a := by by_contra hle; exact ha_not (Finset.mem_range.mpr (by omega))
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (fun h ↦ by omega)
  rw [hrhs']
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [plethysmCompleted_coeff_eq_trunc _ (totalLyndon A) had, totalH_coeff]

private theorem exists_int_stableCharCoeff {d m : ℕ} (lam : d.Partition) (mu : m.Partition) :
    ∃ z : ℤ,
      (z : ℚ) =
        (-1 : ℚ) ^ (d - m) *
          hallInnerCompleted (DirectSum.of _ d (stableSchur ℚ lam.conjugate))
            (plethysmCompleted ℚ (DirectSum.of _ m (stableSchur ℚ mu.conjugate))
              (totalLyndon ℚ) * totalH ℚ) := by
  classical
  choose l hl using exists_integral_lyndonSymm_baseChange
  let L_int : SymmetricFunction ℤ :=
    ∑ q ∈ Finset.range (d + 1), DirectSum.of _ q (l q)
  have hL : symBaseChange (Int.castRingHom ℚ) L_int = completedTrunc ℚ d (totalLyndon ℚ) := by
    dsimp only [L_int]
    rw [map_sum, completedTrunc_totalLyndon_eq_sum]
    exact Finset.sum_congr rfl fun q _ ↦ hl q
  obtain ⟨P_int, hP⟩ := exists_integral_plethysm
    (DirectSum.of _ m (stableSchur ℤ mu.conjugate)) L_int
  let H_int : SymmetricFunction ℤ :=
    ∑ j ∈ Finset.range (d + 1), DirectSum.of _ j (stableHsymm ℤ j)
  have hH : symBaseChange (Int.castRingHom ℚ) H_int =
      ∑ j ∈ Finset.range (d + 1), DirectSum.of _ j (stableHsymm ℚ j) := by
    dsimp only [H_int]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ symBaseChange_of_stableHsymm _ j
  refine ⟨(-1 : ℤ) ^ (d - m) *
    hallInner ℤ (DirectSum.of _ d (stableSchur ℤ lam.conjugate)) (P_int * H_int), ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  change Int.castRingHom ℚ (hallInner ℤ (DirectSum.of _ d (stableSchur ℤ lam.conjugate))
    (P_int * H_int)) = _
  rw [← hallInner_symBaseChange (Int.castRingHom ℚ), symBaseChange_of_stableSchur, map_mul,
    hP, symBaseChange_of_stableSchur, hL, hH, hallInner_of_left,
    ← coeff_plethysmCompleted_totalLyndon_mul_totalH_eq ℚ mu, hallInnerCompleted_of]

private theorem hallInnerCompleted_totalLyndon_mul_totalH_algebraMap
    (R : Type*) [CommRing R] [Algebra ℚ R] {d m : ℕ} (lam : d.Partition) (mu : m.Partition) :
    hallInnerCompleted (DirectSum.of _ d (stableSchur R lam.conjugate))
        (plethysmCompleted R (DirectSum.of _ m (stableSchur R mu.conjugate)) (totalLyndon R) *
          totalH R) =
      algebraMap ℚ R (hallInnerCompleted (DirectSum.of _ d (stableSchur ℚ lam.conjugate))
        (plethysmCompleted ℚ (DirectSum.of _ m (stableSchur ℚ mu.conjugate)) (totalLyndon ℚ) *
          totalH ℚ)) := by
  have hL : symBaseChange (algebraMap ℚ R) (completedTrunc ℚ d (totalLyndon ℚ)) =
      completedTrunc R d (totalLyndon R) := by
    rw [completedTrunc_totalLyndon_eq_sum, completedTrunc_totalLyndon_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases eq_or_ne q 0 with rfl | hq
    · simp [lyndonSymm_zero, ← DirectSum.lof_eq_of]
    · rw [of_lyndonSymm hq, of_lyndonSymm hq, symBaseChange_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [symBaseChange_smul, map_intCast, map_pow, symBaseChange_of_stablePsum]
  have hH : symBaseChange (algebraMap ℚ R)
        (∑ j ∈ Finset.range (d + 1), DirectSum.of _ j (stableHsymm ℚ j)) =
      ∑ j ∈ Finset.range (d + 1), DirectSum.of _ j (stableHsymm R j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ symBaseChange_of_stableHsymm _ j
  rw [hallInnerCompleted_of, hallInnerCompleted_of,
    coeff_plethysmCompleted_totalLyndon_mul_totalH_eq R mu,
    coeff_plethysmCompleted_totalLyndon_mul_totalH_eq ℚ mu,
    ← hallInner_of_left, ← hallInner_of_left, ← hallInner_symBaseChange (algebraMap ℚ R),
    symBaseChange_of_stableSchur]
  congr 1
  rw [map_mul, symBaseChange_plethysm, symBaseChange_of_stableSchur, hL, hH]

section QAlgHelpers

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private theorem plethysmCompleted_totalLyndon_mul_totalH_coeff_self {d : ℕ} (mu : d.Partition) :
    (plethysmCompleted R (DirectSum.of _ d (stableSchur R mu.conjugate))
      (totalLyndon R) * totalH R).coeff d =
      stableSchur R mu.conjugate := by
  refine stableSymmetricSubmodule_ext fun n ↦ Subtype.ext ?_
  rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single d]
  · rw [Nat.sub_self, plethysmCompleted_of_coeff_self totalLyndon_coeff_zero
      totalLyndon_coeff_one, totalH_coeff, coe_stableSymmetricProj_stableHsymm,
      hsymm_zero, mul_one]
  · intro k hk hkd
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [plethysmCompleted_of_coeff_eq_zero_of_lt totalLyndon_coeff_zero
      (stableSchur R mu.conjugate) (by omega), map_zero, Submodule.coe_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

variable {R}

/-- Vanishing of $\langle s_{\lambda'}, s_{\mu'}[L] H \rangle$ when $|\lambda| < |\mu|$. -/
theorem hallInnerCompleted_plethysmCompleted_totalLyndon_mul_totalH_eq_zero_of_lt
    {d m : ℕ} (lam : d.Partition) (mu : m.Partition) (hdm : d < m) :
    hallInnerCompleted (DirectSum.of _ d (stableSchur R lam.conjugate))
      (plethysmCompleted R (DirectSum.of _ m (stableSchur R mu.conjugate)) (totalLyndon R) *
        totalH R) = 0 := by
  rw [hallInnerCompleted_of]
  have hcoeff :
      (plethysmCompleted R (DirectSum.of _ m (stableSchur R mu.conjugate))
        (totalLyndon R) * totalH R).coeff d = 0 := by
    refine stableSymmetricSubmodule_ext fun n ↦ Subtype.ext ?_
    rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_zero, Submodule.coe_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases p with ⟨i, j⟩
    have hij : i + j = d := mem_antidiagonal.mp hp
    rw [plethysmCompleted_of_coeff_eq_zero_of_lt totalLyndon_coeff_zero
      (stableSchur R mu.conjugate) (by omega), map_zero, Submodule.coe_zero, zero_mul]
  rw [hcoeff, map_zero]

end QAlgHelpers

/-- **Integral Schur-expansion coefficient of $\tilde{s}_\lambda$** (Proposition 3.1(3)):
$(-1)^{|\lambda| - |\mu|} \langle s_{\lambda'}, s_{\mu'}[L] H \rangle \in \mathbb{Z}$ for
$|\mu| \le |\lambda|$, and $0$ for $|\mu| > |\lambda|$. -/
noncomputable def stableCharCoeff {d m : ℕ} (lam : d.Partition)
    (mu : m.Partition) : ℤ :=
  if m ≤ d then Classical.choose (exists_int_stableCharCoeff lam mu) else 0

/-- Identification of `stableCharCoeff lam mu` with $(-1)^{|\lambda| - |\mu|}
\langle s_{\lambda'}, s_{\mu'}[L] H \rangle$ over any commutative $\mathbb{Q}$-algebra `R`. -/
theorem stableCharCoeff_eq_hallInnerCompleted (R : Type*) [CommRing R] [Algebra ℚ R]
    {d m : ℕ} (lam : d.Partition) (mu : m.Partition) :
    ((stableCharCoeff lam mu : ℤ) : R) =
      if m ≤ d then
        (-1 : R) ^ (d - m) *
          hallInnerCompleted (DirectSum.of _ d (stableSchur R lam.conjugate))
            (plethysmCompleted R (DirectSum.of _ m (stableSchur R mu.conjugate)) (totalLyndon R) *
              totalH R)
      else 0 := by
  by_cases hmd : m ≤ d
  · rw [ite_eq_left hmd, stableCharCoeff, ite_eq_left hmd]
    have hq : ((Classical.choose (exists_int_stableCharCoeff lam mu) : ℤ) : ℚ) =
        (-1 : ℚ) ^ (d - m) *
          hallInnerCompleted (DirectSum.of _ d (stableSchur ℚ lam.conjugate))
            (plethysmCompleted ℚ (DirectSum.of _ m (stableSchur ℚ mu.conjugate))
              (totalLyndon ℚ) * totalH ℚ) :=
      Classical.choose_spec (exists_int_stableCharCoeff lam mu)
    have hR := congrArg (algebraMap ℚ R) hq
    rw [map_intCast, map_mul, map_pow, map_neg, map_one,
      ← hallInnerCompleted_totalLyndon_mul_totalH_algebraMap R lam mu] at hR
    exact hR
  · rw [ite_eq_right hmd, stableCharCoeff, ite_eq_right hmd, Int.cast_zero]

/-- Vanishing of `stableCharCoeff lam mu` when $|\lambda| < |\mu|$. -/
theorem stableCharCoeff_eq_zero_of_lt {d m : ℕ} (lam : d.Partition) (mu : m.Partition)
    (hdm : d < m) : stableCharCoeff lam mu = 0 := by
  rw [stableCharCoeff, ite_eq_right (not_le.mpr hdm)]

/-- Diagonal specialization of `stableCharCoeff`: when $|\lambda| = |\mu|$,
`stableCharCoeff lam mu = if lam = mu then 1 else 0`. -/
@[simp] theorem stableCharCoeff_self_eq {d : ℕ} (lam mu : d.Partition) :
    stableCharCoeff lam mu = if lam = mu then 1 else 0 := by
  classical
  refine Int.cast_injective (α := ℚ) ?_
  rw [stableCharCoeff_eq_hallInnerCompleted ℚ, ite_eq_left le_rfl, Nat.sub_self, pow_zero,
    one_mul, hallInnerCompleted_of, plethysmCompleted_totalLyndon_mul_totalH_coeff_self,
    stableHallInner_stableSchur]
  by_cases h : lam = mu
  · subst h; simp
  · have hne : lam.conjugate ≠ mu.conjugate := fun heq ↦
      h (by simpa using congrArg Nat.Partition.conjugate heq)
    rw [ite_eq_right hne, ite_eq_right h, Int.cast_zero]

end IntegralCoeffs

section StableCharDef

variable (R : Type*) [CommRing R]

/-- **The irreducible character symmetric function** $\tilde{s}_\lambda \in \Lambda_R$
(Proposition 3.1(3)) over an arbitrary commutative ring $R$ (including $R = \mathbb{Z}$), defined
for $\lambda \vdash d$ by $\tilde{s}_\lambda = \sum_{m=0}^d \sum_{\mu \vdash m}
c_{\lambda, \mu} s_\mu$ where $c_{\lambda, \mu} = (-1)^{d - m}
\langle s_{\lambda'}, s_{\mu'}[L] H \rangle \in \mathbb{Z}$. -/
@[expose] noncomputable def stableCharSymm {d : ℕ} (lam : d.Partition) : SymmetricFunction R :=
  ∑ m ∈ Finset.range (d + 1), ∑ mu : m.Partition,
    ((stableCharCoeff lam mu : ℤ) : R) • DirectSum.of _ m (stableSchur R mu)

variable {R}

/-- Definitional expansion of `stableCharSymm`. -/
theorem stableCharSymm_def {d : ℕ} (lam : d.Partition) :
    stableCharSymm R lam =
      ∑ m ∈ Finset.range (d + 1), ∑ mu : m.Partition,
        ((stableCharCoeff lam mu : ℤ) : R) • DirectSum.of _ m (stableSchur R mu) := (rfl)

/-- $\tilde{s}_\lambda$ has degree at most $|\lambda|$: all components in degree $k > |\lambda|$
vanish (Proposition 3.1(1)). -/
theorem stableCharSymm_apply_eq_zero_of_lt {d : ℕ} (lam : d.Partition) {k : ℕ} (hk : d < k) :
    stableCharSymm R lam k = 0 := by
  classical
  rw [stableCharSymm, directSum_finset_sum_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [directSum_finset_sum_apply]
  refine Finset.sum_eq_zero fun mu _ ↦ ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]

/-- **Leading term of $\tilde{s}_\lambda$ (Proposition 3.1(1))**: the degree-$|\lambda|$ component
of $\tilde{s}_\lambda$ is the Schur function $s_\lambda$ over every commutative ring $R$. -/
theorem stableCharSymm_apply_self {d : ℕ} (lam : d.Partition) :
    stableCharSymm R lam d = stableSchur R lam := by
  classical
  rw [stableCharSymm, directSum_finset_sum_apply, Finset.sum_eq_single d]
  · rw [directSum_finset_sum_apply, Finset.sum_eq_single lam]
    · rw [DirectSum.smul_apply, DirectSum.of_eq_same, stableCharCoeff_self_eq,
        ite_eq_left rfl, Int.cast_one, one_smul]
    · intro mu _ hne
      rw [DirectSum.smul_apply, DirectSum.of_eq_same, stableCharCoeff_self_eq,
        ite_eq_right hne.symm, Int.cast_zero, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ lam) hnot
  · intro m _ hmd
    rw [directSum_finset_sum_apply]
    refine Finset.sum_eq_zero fun mu _ ↦ ?_
    rw [DirectSum.smul_apply,
      DirectSum.of_eq_of_ne (β := fun k ↦ stableSymmetricSubmodule R k)
        m d (stableSchur R mu) hmd.symm,
      smul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

/-- **Unrestricted sum formula for $\tilde{s}_\lambda$ (Proposition 3.1(3))**: summing up to any
cutoff $D \ge |\lambda|$ over a commutative $\mathbb{Q}$-algebra $R$ yields $\tilde{s}_\lambda$. -/
theorem stableCharSymm_eq_sum_range [Algebra ℚ R] {d D : ℕ} (lam : d.Partition) (hD : d ≤ D) :
    stableCharSymm R lam =
      ∑ m ∈ Finset.range (D + 1), ∑ mu : m.Partition,
        ((-1 : R) ^ (d - m) *
          hallInnerCompleted (DirectSum.of _ d (stableSchur R lam.conjugate))
            (plethysmCompleted R (DirectSum.of _ m (stableSchur R mu.conjugate)) (totalLyndon R) *
              totalH R)) •
          DirectSum.of _ m (stableSchur R mu) := by
  rw [stableCharSymm, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD))]
  · refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun mu _ ↦ ?_
    have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [stableCharCoeff_eq_hallInnerCompleted R, ite_eq_left hmd]
  · intro m hm hnot
    rw [Finset.mem_range] at hm hnot
    refine Finset.sum_eq_zero fun mu _ ↦ ?_
    rw [hallInnerCompleted_plethysmCompleted_totalLyndon_mul_totalH_eq_zero_of_lt lam mu (by omega),
      mul_zero, zero_smul]

/-- **Inner-product formula for $\tilde{s}_\lambda$**: for $\mu \vdash m$ over any commutative ring
$R$, $\langle \tilde{s}_\lambda, s_\mu \rangle = c_{\lambda, \mu}$ if $m \le |\lambda|$ and $0$
otherwise. -/
theorem hallInner_stableCharSymm_of_stableSchur {d m : ℕ} (lam : d.Partition) (mu : m.Partition) :
    hallInner R (stableCharSymm R lam) (DirectSum.of _ m (stableSchur R mu)) =
      if m ≤ d then ((stableCharCoeff lam mu : ℤ) : R) else 0 := by
  classical
  simp only [stableCharSymm, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  split_ifs with hmd
  · rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single mu]
      · rw [hallInner_of_same, stableHallInner_stableSchur, ite_eq_left rfl, mul_one]
      · intro nu _ hne
        rw [hallInner_of_same, stableHallInner_stableSchur, ite_eq_right hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ mu) hnot
    · intro k _ hkm
      refine Finset.sum_eq_zero fun nu _ ↦ ?_
      rw [hallInner_of_ne hkm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmd)) hnot
  · refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun nu _ ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hallInner_of_ne (by omega), mul_zero]

/-- **Rational inner-product formula for $\tilde{s}_\lambda$** (Proposition 3.1(3)): over any
commutative $\mathbb{Q}$-algebra $R$, $\langle \tilde{s}_\lambda, s_\mu \rangle =
(-1)^{|\lambda| - |\mu|} \langle s_{\lambda'}, s_{\mu'}[L] H \rangle$ when $m \le |\lambda|$
and $0$ otherwise. -/
theorem hallInner_stableCharSymm_of_stableSchur_eq_hallInnerCompleted [Algebra ℚ R]
    {d m : ℕ} (lam : d.Partition) (mu : m.Partition) :
    hallInner R (stableCharSymm R lam) (DirectSum.of _ m (stableSchur R mu)) =
      if m ≤ d then
        (-1 : R) ^ (d - m) *
          hallInnerCompleted (DirectSum.of _ d (stableSchur R lam.conjugate))
            (plethysmCompleted R (DirectSum.of _ m (stableSchur R mu.conjugate)) (totalLyndon R) *
              totalH R)
      else 0 := by
  rw [hallInner_stableCharSymm_of_stableSchur]
  by_cases hmd : m ≤ d
  · rw [ite_eq_left hmd, stableCharCoeff_eq_hallInnerCompleted R, ite_eq_left hmd]
  · rw [ite_eq_right hmd, ite_eq_right hmd]

private theorem finsupp_stableCharSymm_coeff_eq_zero_of_bound
    (l : (Σ d : ℕ, d.Partition) →₀ R) {D : ℕ}
    (hbound : ∀ p ∈ l.support, p.1 ≤ D)
    (hdeg : (∑ p ∈ l.support, l p • stableCharSymm R p.2) D = 0)
    (lam : D.Partition) : l ⟨D, lam⟩ = 0 := by
  classical
  let emb : D.Partition ↪ Σ d : ℕ, d.Partition := Function.Embedding.sigmaMk D
  let S : Finset (Σ d : ℕ, d.Partition) := l.support ∪ Finset.univ.map emb
  have hsum_S : (∑ p ∈ S, l p • stableCharSymm R p.2) D = 0 := by
    rw [← hdeg]
    refine congrArg (fun g : SymmetricFunction R ↦ g D)
      (Finset.sum_subset (f := fun p ↦ l p • stableCharSymm R p.2)
        (Finset.subset_union_left (s₁ := l.support) (s₂ := Finset.univ.map emb))
        fun p _ hp_not ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.mp hp_not, zero_smul]
  rw [directSum_finset_sum_apply] at hsum_S
  have hsum_D : ∑ mu : D.Partition, l ⟨D, mu⟩ • stableSchur R mu = 0 := by
    rw [← hsum_S]
    symm
    rw [← Finset.sum_subset (f := fun p ↦ (l p • stableCharSymm R p.2) D)
      (Finset.subset_union_right (s₁ := l.support) (s₂ := Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      change (l ⟨D, mu⟩ • stableCharSymm R mu) D = l ⟨D, mu⟩ • stableSchur R mu
      rw [DirectSum.smul_apply, stableCharSymm_apply_self]
    · intro p hpS hp_not
      rw [DirectSum.smul_apply]
      by_cases hlp : l p = 0
      · rw [hlp, zero_smul]
      · have hp_supp : p ∈ l.support := Finsupp.mem_support_iff.mpr hlp
        have hp_le : p.1 ≤ D := hbound p hp_supp
        have hp_ne : p.1 ≠ D := by
          intro hEq
          rcases p with ⟨m, mu⟩
          dsimp at hEq
          subst hEq
          exact hp_not (Finset.mem_map.mpr ⟨mu, Finset.mem_univ mu, rfl⟩)
        rw [stableCharSymm_apply_eq_zero_of_lt p.2 (by omega), smul_zero]
  have hcoef := DFunLike.congr_fun ((stableSchurBasis R D).repr.map_eq_zero_iff.mpr hsum_D) lam
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single lam] at hcoef
  · simpa [← stableSchurBasis_apply] using hcoef
  · intro mu _ hne'
    simp [← stableSchurBasis_apply, hne']
  · intro hnot; exact absurd (Finset.mem_univ lam) hnot

private theorem of_stableSchur_mem_span_stableCharSymm :
    ∀ (d : ℕ) (lam : d.Partition),
      DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) d (stableSchur R lam) ∈
        Submodule.span R (Set.range (fun p : Σ m : ℕ, m.Partition ↦ stableCharSymm R p.2)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lam
    have hschur_eq :
        DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) d (stableSchur R lam) =
          stableCharSymm R lam - ∑ m ∈ Finset.range d, ∑ mu : m.Partition,
            ((stableCharCoeff lam mu : ℤ) : R) •
              DirectSum.of _ m (stableSchur R mu) := by
      rw [stableCharSymm, Finset.sum_range_succ, add_sub_cancel_left, Finset.sum_eq_single lam]
      · rw [stableCharCoeff_self_eq, ite_eq_left rfl, Int.cast_one, one_smul]
      · intro mu _ hne
        rw [stableCharCoeff_self_eq, ite_eq_right hne.symm, Int.cast_zero, zero_smul]
      · intro hnot; exact absurd (Finset.mem_univ lam) hnot
    rw [hschur_eq]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨⟨d, lam⟩, rfl⟩) ?_
    refine Submodule.sum_mem _ fun m hm ↦ Submodule.sum_mem _ fun mu _ ↦
      Submodule.smul_mem _ _ ?_
    exact ih m (Finset.mem_range.mp hm) mu

variable (R)

/-- **Upper-unitriangular basis $\{\tilde{s}_\lambda\}$ of $\Lambda_R$** (Proposition 3.1) over an
arbitrary commutative ring $R$, in particular a $\mathbb{Z}$-module basis of $\Lambda_{\mathbb{Z}}$.
-/
noncomputable def stableCharSymmBasis :
    Module.Basis (Σ d : ℕ, d.Partition) R (SymmetricFunction R) := by
  classical
  have hli : LinearIndependent R (fun p : Σ d : ℕ, d.Partition ↦ stableCharSymm R p.2) := by
    rw [linearIndependent_iff]
    intro l hl
    by_contra hne
    have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    let D : ℕ := l.support.sup Sigma.fst
    have hdeg_zero : (Finsupp.linearCombination R
        (fun p : Σ d : ℕ, d.Partition ↦ stableCharSymm R p.2) l) D = 0 := by
      rw [hl, DirectSum.zero_apply]
    have hdeg_sum : (∑ p ∈ l.support, l p • stableCharSymm R p.2) D = 0 := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hdeg_zero
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image l.support Sigma.fst hsupp
    have hp₀_eq : p₀.1 = D := le_antisymm (Finset.le_sup hp₀_mem)
      (Finset.sup_le fun q hq ↦ hp₀_max q hq)
    rcases p₀ with ⟨m₀, lam₀⟩
    dsimp at hp₀_eq
    subst hp₀_eq
    exact Finsupp.mem_support_iff.mp hp₀_mem
      (finsupp_stableCharSymm_coeff_eq_zero_of_bound l (fun _ hq ↦ Finset.le_sup hq)
        hdeg_sum lam₀)
  have hspan : ⊤ ≤ Submodule.span R
      (Set.range (fun p : Σ d : ℕ, d.Partition ↦ stableCharSymm R p.2)) := by
    intro f _
    rw [← DirectSum.sum_support_of f]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    have hu : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) d (f d) =
        ∑ lam : d.Partition,
          (stableSchurBasis R d).repr (f d) lam • DirectSum.of _ d (stableSchur R lam) := by
      conv_lhs => rw [← (stableSchurBasis R d).sum_repr (f d), ← DirectSum.lof_eq_of R, map_sum]
      exact Finset.sum_congr rfl fun lam _ ↦ by
        rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]
    rw [hu]
    refine Submodule.sum_mem _ fun lam _ ↦ Submodule.smul_mem _ _ ?_
    exact of_stableSchur_mem_span_stableCharSymm d lam
  exact Module.Basis.mk hli hspan

variable {R}

@[simp, grind =] theorem stableCharSymmBasis_apply (p : Σ d : ℕ, d.Partition) :
    stableCharSymmBasis R p = stableCharSymm R p.2 := by
  simp [stableCharSymmBasis]

/-- Every symmetric function of degree at most $D$ lies in the $R$-span of
$\{\tilde{s}_\lambda : |\lambda| \le D\}$ over any commutative ring $R$ (Section 3, line 365). -/
theorem exists_repr_stableCharSymm_of_le {D : ℕ} {f : SymmetricFunction R}
    (hf : ∀ k, D < k → f k = 0) :
    ∃ c : ∀ m : ℕ, m.Partition → R,
      f = ∑ m ∈ Finset.range (D + 1), ∑ mu : m.Partition,
        c m mu • stableCharSymm R mu := by
  classical
  let l := (stableCharSymmBasis R).repr f
  have hrepr : ∑ p ∈ l.support, l p • stableCharSymm R p.2 = f := by
    have h1 := (stableCharSymmBasis R).linearCombination_repr f
    rw [Finsupp.linearCombination_apply] at h1
    simpa only [l, Finsupp.sum, stableCharSymmBasis_apply] using h1
  have hvan : ∀ p ∈ l.support, p.1 ≤ D := by
    by_contra hnot
    push Not at hnot
    obtain ⟨p, hp_mem, hp_gt⟩ := hnot
    have hsupp : l.support.Nonempty := ⟨p, hp_mem⟩
    let M : ℕ := l.support.sup Sigma.fst
    have hDM : D < M := lt_of_lt_of_le hp_gt (Finset.le_sup hp_mem)
    have hdeg : (∑ q ∈ l.support, l q • stableCharSymm R q.2) M = 0 := by
      rw [hrepr, hf M hDM]
    obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := Finset.exists_max_image l.support Sigma.fst hsupp
    have hq₀_eq : q₀.1 = M := le_antisymm (Finset.le_sup hq₀_mem)
      (Finset.sup_le fun r hr ↦ hq₀_max r hr)
    rcases q₀ with ⟨m₀, lam₀⟩
    dsimp at hq₀_eq
    subst hq₀_eq
    exact Finsupp.mem_support_iff.mp hq₀_mem
      (finsupp_stableCharSymm_coeff_eq_zero_of_bound l (fun _ hq ↦ Finset.le_sup hq)
        hdeg lam₀)
  refine ⟨fun m mu ↦ l ⟨m, mu⟩, ?_⟩
  rw [← hrepr, Finset.sum_subset (s₁ := l.support)
    (s₂ := (Finset.range (D + 1)).sigma fun m ↦ Finset.univ)]
  · exact Finset.sum_sigma (Finset.range (D + 1)) (fun _ ↦ Finset.univ)
      (fun p ↦ l p • stableCharSymm R p.2)
  · intro p hp_supp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hvan p hp_supp)),
      Finset.mem_univ _⟩
  · intro p _ hp_not
    rw [Finsupp.notMem_support_iff.mp hp_not, zero_smul]

end StableCharDef

/-- Base-change equivariance of $\tilde{s}_\lambda$: for any $\varphi : R \to+* S$,
$\varphi_*(\tilde{s}_\lambda^{(R)}) = \tilde{s}_\lambda^{(S)}$. -/
@[simp] theorem symBaseChange_stableCharSymm {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {d : ℕ} (lam : d.Partition) :
    symBaseChange φ (stableCharSymm R lam) = stableCharSymm S lam := by
  simp only [stableCharSymm_def, map_sum, symBaseChange_smul, symBaseChange_of_stableSchur,
    map_intCast]

/-! ### 2. Permutation eigenvalues and power-sum evaluation -/

section EigenvalueEvaluation

/-- The multiset of complex $c$-th roots of unity (roots of $X^c - 1 \in \mathbb{C}[X]$ for
$c \ge 1$, and $0$ for $c = 0$). -/
@[expose] noncomputable def cycleRoots (c : ℕ) : Multiset ℂ :=
  if c = 0 then 0 else (Polynomial.X ^ c - 1 : Polynomial ℂ).roots

/-- The multiset of complex eigenvalues of $g \in S_n \subset GL_n(\mathbb{C})$, obtained by taking
the union of the $c$-th roots of unity over all cycle lengths $c$ in `g.partition`. -/
@[expose] noncomputable def permEigenvalues {n : ℕ} (g : Equiv.Perm (Fin n)) : Multiset ℂ :=
  g.partition.parts.bind cycleRoots

@[simp] theorem cycleRoots_zero : cycleRoots 0 = 0 := ite_eq_left rfl

theorem cycleRoots_of_ne_zero {c : ℕ} (hc : c ≠ 0) :
    cycleRoots c = (Polynomial.X ^ c - 1 : Polynomial ℂ).roots := ite_eq_right hc

private theorem monic_X_pow_sub_one (c : ℕ) (hc : 1 ≤ c) :
    (Polynomial.X ^ c - 1 : Polynomial ℂ).Monic := by
  have hdeg : (1 : Polynomial ℂ).degree < (Polynomial.X ^ c : Polynomial ℂ).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hc
  exact (Polynomial.monic_X_pow c).sub_of_left hdeg

/-- `cycleRoots c` has cardinality `c` for every `c : ℕ`. -/
@[simp] theorem card_cycleRoots (c : ℕ) : (cycleRoots c).card = c := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have hsp := IsAlgClosed.splits (Polynomial.X ^ c - Polynomial.C 1 : Polynomial ℂ)
    rw [cycleRoots_of_ne_zero hc0, ← Polynomial.C_1, ← hsp.natDegree_eq_card_roots,
      Polynomial.natDegree_X_pow_sub_C]

/-- `permEigenvalues g` has cardinality `n` for every $g \in S_n$. -/
@[simp] theorem card_permEigenvalues {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (permEigenvalues g).card = n := by
  have hmap : Multiset.map (Multiset.card ∘ cycleRoots) g.partition.parts =
      Multiset.map id g.partition.parts :=
    Multiset.map_congr rfl fun c _ ↦ card_cycleRoots c
  rw [permEigenvalues, Multiset.card_bind, hmap, Multiset.map_id, g.partition.parts_sum,
    Fintype.card_fin]

/-- Every element $\zeta \in \mathrm{cycleRoots}(c)$ satisfies $\zeta^c = 1$. -/
theorem pow_eq_one_of_mem_cycleRoots {c : ℕ} {ζ : ℂ} (hζ : ζ ∈ cycleRoots c) : ζ ^ c = 1 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp at hζ
  · rw [cycleRoots_of_ne_zero hc0, Polynomial.mem_roots
      (monic_X_pow_sub_one c (Nat.one_le_iff_ne_zero.mpr hc0)).ne_zero,
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero] at hζ
    exact hζ

/-- Elementary symmetric values of `cycleRoots c` vanish in degrees $1 \le k < c$. -/
theorem esymm_cycleRoots_eq_zero {c k : ℕ} (hk1 : 1 ≤ k) (hkc : k < c) :
    (cycleRoots c).esymm k = 0 := by
  have hc0 : c ≠ 0 := by omega
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
  have hmon := monic_X_pow_sub_one c hc1
  have hdeg : (Polynomial.X ^ c - 1 : Polynomial ℂ).natDegree = c := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hcard : (Polynomial.X ^ c - 1 : Polynomial ℂ).roots.card =
      (Polynomial.X ^ c - 1 : Polynomial ℂ).natDegree := by
    rw [← cycleRoots_of_ne_zero hc0, card_cycleRoots, hdeg]
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hcard (k := c - k) (by omega)
  rw [hmon.leadingCoeff, one_mul, hdeg, ← cycleRoots_of_ne_zero hc0,
    Nat.sub_sub_self (le_of_lt hkc)] at hvieta
  have hcoeff : (Polynomial.X ^ c - 1 : Polynomial ℂ).coeff (c - k) = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right (by omega),
      Polynomial.coeff_one, ite_eq_right (by omega), sub_zero]
  rw [hcoeff] at hvieta
  have hsign : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  exact (mul_eq_zero.mp hvieta.symm).resolve_left hsign

/-- Power sums of `cycleRoots c`: $\sum_{\zeta \in \mathrm{cycleRoots}(c)} \zeta^r = c$ if
$c \mid r$ and $0$ otherwise (for $r \ge 1$). -/
theorem evalMultiset_cycleRoots_stablePsum {c r : ℕ} (hr : r ≠ 0) :
    evalMultiset (cycleRoots c) (DirectSum.of _ r (stablePsum ℂ hr)) =
      if c ∣ r then (c : ℂ) else 0 := by
  classical
  rw [evalMultiset_of_stablePsum]
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [hr]
  · have hlt : ∀ m : ℕ, 1 ≤ m → m < c → ((cycleRoots c).map (· ^ m)).sum = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm1 hmc
        have hnewt := Multiset.mul_esymm_eq_sum (cycleRoots c) m
        rw [esymm_cycleRoots_eq_zero hm1 hmc, mul_zero] at hnewt
        have hsum_single : ∑ a ∈ Finset.antidiagonal m with a.1 < m,
            (-1 : ℂ) ^ a.1 * (cycleRoots c).esymm a.1 * ((cycleRoots c).map (· ^ a.2)).sum =
            ((cycleRoots c).map (· ^ m)).sum := by
          rw [Finset.sum_eq_single (0, m)]
          · simp
          · intro a ha ha0
            rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
            have ha1_pos : 1 ≤ a.1 := by
              by_contra h0
              have ha1_eq : a.1 = 0 := by omega
              exact ha0 (Prod.ext ha1_eq (by omega))
            rw [esymm_cycleRoots_eq_zero ha1_pos (by omega), mul_zero, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr
              ⟨Finset.mem_antidiagonal.mpr (zero_add m), by omega⟩) hnot
        rw [hsum_single] at hnewt
        exact (mul_eq_zero.mp hnewt.symm).resolve_left (pow_ne_zero (m + 1) (by norm_num))
    by_cases hdvd : c ∣ r
    · simp only [hdvd, ↓reduceIte]
      obtain ⟨q, rfl⟩ := hdvd
      have hpow1 : Multiset.map (· ^ (c * q)) (cycleRoots c) =
          Multiset.map (fun _ ↦ (1 : ℂ)) (cycleRoots c) :=
        Multiset.map_congr rfl fun ζ hζ ↦ by
          rw [pow_mul, pow_eq_one_of_mem_cycleRoots hζ, one_pow]
      rw [hpow1, Multiset.map_const', Multiset.sum_replicate, card_cycleRoots, nsmul_eq_mul,
        mul_one]
    · simp only [hdvd, ↓reduceIte]
      have hmod_pos : 1 ≤ r % c :=
        Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
      have hmod_lt : r % c < c := Nat.mod_lt r (Nat.pos_of_ne_zero hc0)
      have hpow_mod : Multiset.map (· ^ r) (cycleRoots c) =
          Multiset.map (· ^ (r % c)) (cycleRoots c) :=
        Multiset.map_congr rfl fun ζ hζ ↦ by
          conv_lhs => rw [← Nat.div_add_mod r c, pow_add, pow_mul,
            pow_eq_one_of_mem_cycleRoots hζ, one_pow, one_mul]
      rw [hpow_mod, hlt (r % c) hmod_pos hmod_lt]

private theorem orbit_card_dvd_iff_pow_apply_eq {α : Type*} [Finite α]
    (g : Equiv.Perm α) (x : α) {r : ℕ} (hr : r ≠ 0) :
    Nat.card (MulAction.orbit (Subgroup.zpowers g) x) ∣ r ↔ (g ^ r) x = x := by
  cases nonempty_fintype α
  classical
  have hpow_mul_fix : ∀ (m : ℕ), (g ^ m) x = x → ∀ (q : ℕ), (g ^ (m * q)) x = x := by
    intro m hm q
    induction q with
    | zero => simp
    | succ q ih => rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, hm, ih]
  have hzpow_mul_fix : ∀ (m : ℕ), (g ^ m) x = x → ∀ (q : ℤ), (g ^ ((m : ℤ) * q)) x = x := by
    intro m hm q
    rcases le_or_gt 0 q with hq | hq
    · lift q to ℕ using hq
      rw [← Nat.cast_mul, zpow_natCast]
      exact hpow_mul_fix m hm q
    · have hneg : 0 ≤ -q := by omega
      lift (-q) to ℕ using hneg with k hk
      have hpos : (g ^ ((m : ℤ) * (k : ℤ))) x = x := by
        rw [← Nat.cast_mul, zpow_natCast]
        exact hpow_mul_fix m hm k
      have h1 : (g ^ ((m : ℤ) * (k : ℤ))) ((g ^ ((m : ℤ) * q)) x) = x := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, hk]
        have hexp : (m : ℤ) * -q + (m : ℤ) * q = 0 := by ring
        rw [hexp, zpow_zero, Equiv.Perm.coe_one, id_eq]
      exact (g ^ ((m : ℤ) * (k : ℤ))).injective (h1.trans hpos.symm)
  have hcyc : ∀ y ∈ MulAction.orbit (Subgroup.zpowers g) x,
      ∃ k < Nat.card (MulAction.orbit (Subgroup.zpowers g) x), (g ^ k) x = y := by
    intro y hy
    rcases MulAction.mem_orbit_iff.mp hy with ⟨⟨z, hz⟩, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hz with ⟨m, rfl⟩
    let c := Nat.card (MulAction.orbit (Subgroup.zpowers g) x)
    have hc_pos : 0 < c := Nat.card_pos_iff.mpr
      ⟨⟨x, MulAction.mem_orbit_self x⟩, inferInstance⟩
    have hc_fix : (g ^ c) x = x := by
      have hinj : ¬ Function.Injective (fun j : Fin (c + 1) ↦
          (⟨(g ^ (j : ℕ)) x, MulAction.mem_orbit_iff.mpr
            ⟨⟨g ^ (j : ℕ), Subgroup.npow_mem_zpowers g j⟩, rfl⟩⟩ :
            MulAction.orbit (Subgroup.zpowers g) x)) := by
        intro hinj
        have hle := Fintype.card_le_of_injective _ hinj
        have hcard_c : Fintype.card (MulAction.orbit (Subgroup.zpowers g) x) = c :=
          Nat.card_eq_fintype_card.symm
        rw [Fintype.card_fin, hcard_c] at hle
        omega
      obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hinj
      have hval : (g ^ (i : ℕ)) x = (g ^ (j : ℕ)) x := congrArg Subtype.val hij_eq
      have hdiff_fix : ∀ (a b : Fin (c + 1)), (a : ℕ) < (b : ℕ) →
          (g ^ (a : ℕ)) x = (g ^ (b : ℕ)) x → (g ^ c) x = x := by
        intro a b hlt hab
        let p := (b : ℕ) - (a : ℕ)
        have hp_pos : 0 < p := by omega
        have hp_le : p ≤ c := by omega
        have hp_fix : (g ^ p) x = x := by
          have h1 : (g ^ (a : ℕ)) ((g ^ p) x) = (g ^ (a : ℕ)) x := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), hab]
          exact (g ^ (a : ℕ)).injective h1
        have hsub : (MulAction.orbit (Subgroup.zpowers g) x : Set α) ⊆
            (Finset.range p).image (fun k ↦ (g ^ k) x) := by
          intro w hw
          rcases MulAction.mem_orbit_iff.mp hw with ⟨⟨u, hu⟩, rfl⟩
          rcases Subgroup.mem_zpowers_iff.mp hu with ⟨n₀, rfl⟩
          have hrem_nonneg : 0 ≤ n₀ % (p : ℤ) :=
            Int.emod_nonneg n₀ (Int.natCast_ne_zero.mpr hp_pos.ne')
          have hrem_lt : n₀ % (p : ℤ) < (p : ℤ) :=
            Int.emod_lt_of_pos n₀ (Int.natCast_pos.mpr hp_pos)
          let rem : ℕ := (n₀ % (p : ℤ)).toNat
          have hrem_cast : (rem : ℤ) = n₀ % (p : ℤ) := Int.toNat_of_nonneg hrem_nonneg
          have hrem_lt_nat : rem < p := by
            have : (rem : ℤ) < (p : ℤ) := by rw [hrem_cast]; exact hrem_lt
            exact Int.ofNat_lt.mp this
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨rem, Finset.mem_range.mpr hrem_lt_nat, ?_⟩)
          have hdecomp : n₀ = (rem : ℤ) + (p : ℤ) * (n₀ / (p : ℤ)) := by
            rw [hrem_cast, Int.emod_add_mul_ediv]
          change (g ^ rem) x = (g ^ n₀) x
          symm
          rw [hdecomp, zpow_add, Equiv.Perm.mul_apply, hzpow_mul_fix p hp_fix, zpow_natCast]
        have hcard_le : c ≤ p := by
          have h1 := Set.ncard_le_ncard hsub
          rw [Set.ncard_coe_finset] at h1
          exact le_trans h1 (le_trans Finset.card_image_le (by simp))
        have hpc : p = c := le_antisymm hp_le hcard_le
        exact hpc ▸ hp_fix
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
      · exact hdiff_fix i j hlt hval
      · exact absurd (Fin.ext heq) hij_ne
      · exact hdiff_fix j i hgt hval.symm
    have hrem_nonneg : 0 ≤ m % (c : ℤ) :=
      Int.emod_nonneg m (Int.natCast_ne_zero.mpr hc_pos.ne')
    have hrem_lt : m % (c : ℤ) < (c : ℤ) :=
      Int.emod_lt_of_pos m (Int.natCast_pos.mpr hc_pos)
    let rem : ℕ := (m % (c : ℤ)).toNat
    have hrem_cast : (rem : ℤ) = m % (c : ℤ) := Int.toNat_of_nonneg hrem_nonneg
    have hrem_lt_nat : rem < c := by
      have : (rem : ℤ) < (c : ℤ) := by rw [hrem_cast]; exact hrem_lt
      exact Int.ofNat_lt.mp this
    refine ⟨rem, hrem_lt_nat, ?_⟩
    have hdecomp : m = (rem : ℤ) + (c : ℤ) * (m / (c : ℤ)) := by
      rw [hrem_cast, Int.emod_add_mul_ediv]
    change (g ^ rem) x = (g ^ m) x
    symm
    rw [hdecomp, zpow_add, Equiv.Perm.mul_apply, hzpow_mul_fix c hc_fix, zpow_natCast]
  have hc_fix : (g ^ Nat.card (MulAction.orbit (Subgroup.zpowers g) x)) x = x := by
    obtain ⟨k, hkc, hk_eq⟩ := hcyc ((g ^ Nat.card (MulAction.orbit (Subgroup.zpowers g) x)) x)
      (MulAction.mem_orbit_iff.mpr
        ⟨⟨g ^ Nat.card (MulAction.orbit (Subgroup.zpowers g) x),
          Subgroup.npow_mem_zpowers g _⟩, rfl⟩)
    let c := Nat.card (MulAction.orbit (Subgroup.zpowers g) x)
    have hstep : (g ^ (c - k)) x = x := by
      have h1 : (g ^ k) ((g ^ (c - k)) x) = (g ^ k) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hkc), hk_eq]
      exact (g ^ k).injective h1
    have hsub : (MulAction.orbit (Subgroup.zpowers g) x : Set α) ⊆
        (Finset.range (c - k)).image (fun j ↦ (g ^ j) x) := by
      intro w hw
      obtain ⟨m, _, rfl⟩ := hcyc w hw
      have hck_pos : 0 < c - k := by omega
      have hdiv : m = m % (c - k) + (c - k) * (m / (c - k)) :=
        (Nat.mod_add_div m (c - k)).symm
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨m % (c - k), Finset.mem_range.mpr (Nat.mod_lt m hck_pos), ?_⟩)
      conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hpow_mul_fix (c - k) hstep]
    have hle : c ≤ c - k := by
      have h1 := Set.ncard_le_ncard hsub
      rw [Set.ncard_coe_finset] at h1
      exact le_trans h1 (le_trans Finset.card_image_le (by simp))
    have hk0 : k = 0 := by omega
    subst hk0
    simpa using hk_eq.symm
  constructor
  · rintro ⟨q, rfl⟩
    exact hpow_mul_fix _ hc_fix q
  · intro hgr
    let c := Nat.card (MulAction.orbit (Subgroup.zpowers g) x)
    have hc_pos : 0 < c := Nat.card_pos_iff.mpr
      ⟨⟨x, MulAction.mem_orbit_self x⟩, inferInstance⟩
    by_contra hndvd
    have hrem_pos : 0 < r % c := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem_lt : r % c < c := Nat.mod_lt r hc_pos
    have hrem_fix : (g ^ (r % c)) x = x := by
      have h1 : (g ^ (c * (r / c))) ((g ^ (r % c)) x) = x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.div_add_mod, hgr]
      exact (g ^ (c * (r / c))).injective (h1.trans (hpow_mul_fix c hc_fix (r / c)).symm)
    have hsub : (MulAction.orbit (Subgroup.zpowers g) x : Set α) ⊆
        (Finset.range (r % c)).image (fun j ↦ (g ^ j) x) := by
      intro w hw
      obtain ⟨m, _, rfl⟩ := hcyc w hw
      have hdiv : m = m % (r % c) + (r % c) * (m / (r % c)) :=
        (Nat.mod_add_div m (r % c)).symm
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨m % (r % c), Finset.mem_range.mpr (Nat.mod_lt m hrem_pos), ?_⟩)
      conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hpow_mul_fix (r % c) hrem_fix]
    have hle : c ≤ r % c := by
      have h1 := Set.ncard_le_ncard hsub
      rw [Set.ncard_coe_finset] at h1
      exact le_trans h1 (le_trans Finset.card_image_le (by simp))
    omega

/-- **Power sums of permutation eigenvalues equal fixed-point counts**: for $g \in S_n$ and
$r \ge 1$, $p_r(E(g)) = \#\{x \in \mathrm{Fin}\,n \mid g^r(x) = x\}$. -/
theorem evalMultiset_permEigenvalues_stablePsum {n r : ℕ} (g : Equiv.Perm (Fin n)) (hr : r ≠ 0) :
    evalMultiset (permEigenvalues g) (DirectSum.of _ r (stablePsum ℂ hr)) =
      (Fintype.card {x : Fin n // (g ^ r) x = x} : ℂ) := by
  classical
  rw [permEigenvalues, evalMultiset_of_stablePsum, Multiset.map_bind, Multiset.sum_bind,
    Multiset.map_congr rfl fun c _ ↦ by
      simpa only [evalMultiset_of_stablePsum] using evalMultiset_cycleRoots_stablePsum hr]
  have hdec : (instDecidableEqFin n) = Classical.decEq (Fin n) := Subsingleton.elim _ _
  have hfull : g.partition.parts =
      @Equiv.Perm.fullCycleType _ _ (Classical.decEq (Fin n)) g := by
    rw [@Equiv.Perm.fullCycleType_def _ _ (Classical.decEq (Fin n)) g, ← hdec]
  rw [hfull, @Equiv.Perm.fullCycleType_eq_map_card_orbit _ _ (Classical.decEq (Fin n)) g,
    Multiset.map_map, Finset.sum_map_val]
  let mkOrb : Fin n → MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n) :=
    Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g) (Fin n))
  have hfib : (Fintype.card {x : Fin n // (g ^ r) x = x} : ℂ) =
      ∑ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n),
        (Fintype.card {x : Fin n // mkOrb x = ω ∧ (g ^ r) x = x} : ℂ) := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma]
    congr 1
    exact Fintype.card_eq.mpr ⟨(Equiv.subtypeEquivRight (fun _ ↦ Iff.rfl)).trans
      ((Equiv.sigmaFiberEquiv (fun x : {x : Fin n // (g ^ r) x = x} ↦ mkOrb x.1)).symm.trans
      (Equiv.sigmaCongrRight fun ω ↦
        { toFun (x : {y : {x : Fin n // (g ^ r) x = x} // mkOrb y.1 = ω}) :=
            ⟨x.1.1, x.2, x.1.2⟩
          invFun (x : {x : Fin n // mkOrb x = ω ∧ (g ^ r) x = x}) :=
            ⟨⟨x.1, x.2.2⟩, x.2.1⟩
          left_inv x := by ext; rfl
          right_inv x := by ext; rfl }))⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  dsimp only [Function.comp_apply]
  generalize hx₀_def : Quotient.out ω = x₀
  have hω : ω = mkOrb x₀ := by
    rw [← hx₀_def]
    exact (Quotient.out_eq ω).symm
  rw [hω]
  have hsame : ∀ y : Fin n, mkOrb y = mkOrb x₀ → ((g ^ r) y = y ↔ (g ^ r) x₀ = x₀) := by
    intro y hy
    rcases MulAction.mem_orbit_iff.mp (Quotient.exact hy) with ⟨⟨u, hu⟩, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
    change (g ^ r) ((g ^ k) x₀) = (g ^ k) x₀ ↔ (g ^ r) x₀ = x₀
    constructor
    · intro hfix
      have hcomm : (g ^ k) ((g ^ r) x₀) = (g ^ r) ((g ^ k) x₀) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
          ← zpow_add, add_comm]
      exact (g ^ k).injective (hcomm.trans hfix)
    · intro hfix
      have hcomm : (g ^ r) ((g ^ k) x₀) = (g ^ k) ((g ^ r) x₀) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
          ← zpow_add, add_comm]
      rw [hcomm, hfix]
  change (if Nat.card (MulAction.orbit (Subgroup.zpowers g) x₀) ∣ r then
      (Nat.card (MulAction.orbit (Subgroup.zpowers g) x₀) : ℂ) else 0) = _
  by_cases hfix₀ : (g ^ r) x₀ = x₀
  · rw [ite_eq_left_iff.mpr fun hnot ↦
      absurd ((orbit_card_dvd_iff_pow_apply_eq g x₀ hr).mpr hfix₀) hnot]
    congr 1
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun (y : MulAction.orbit (Subgroup.zpowers g) x₀) ↦
          ⟨y.1, Quotient.sound (MulAction.mem_orbit_iff.mp y.2),
            (hsame y.1 (Quotient.sound (MulAction.mem_orbit_iff.mp y.2))).mpr hfix₀⟩
        invFun := fun (y : {x : Fin n // mkOrb x = mkOrb x₀ ∧ (g ^ r) x = x}) ↦
          ⟨y.1, MulAction.mem_orbit_iff.mpr (Quotient.exact y.2.1)⟩
        left_inv := fun y ↦ by ext; rfl
        right_inv := fun y ↦ by ext; rfl }
  · rw [ite_eq_right (fun hdvd ↦ hfix₀ ((orbit_card_dvd_iff_pow_apply_eq g x₀ hr).mp hdvd))]
    have hempty : IsEmpty {x : Fin n // mkOrb x = mkOrb x₀ ∧ (g ^ r) x = x} :=
      ⟨fun y ↦ hfix₀ ((hsame y.1 y.2.1).mp y.2.2)⟩
    simp

end EigenvalueEvaluation

end Papers.arxiv_2112_01456
