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

public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import Papers.arxiv_2112_01456.RowPrependRimHook
public import Papers.arxiv_2112_01456.StableCharacters

import PaperLib.Combinatorics.SymmetricFunction.StablePieri
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
public import Papers.arxiv_2112_01456.PermEquivEvaluation

/-!
# Stable Character Eigenvalue Evaluation (Proposition 3.1(2))

Formalizes Proposition 3.1(2) from Section 3 of Christopher Ryba, *Kronecker Comultiplication of
Stable Characters and Restriction From $S_{mn}$ to $S_m \times S_n$* (`arXiv:2112.01456`):

- `evalMultiset_permEigenvalues_stableCharSymm`: for $\lambda \vdash d$ and $n \ge 2d$,
  $\tilde{s}_\lambda(E(g)) = \chi^{\lambda[n]}(g)$ for every $g \in S_n$.

## Source correspondence

- Proposition 3.1(2) (`kron_comult.tex`, line 354):
  `evalMultiset_permEigenvalues_stableCharSymm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_01456

open DirectSum Finset MvPolynomial TauCeti TauCeti.SymmetricFunction TensorProduct
open YoungDiagram (ofPartition card_ofPartition)

private noncomputable abbrev sfOf {R : Type*} [CommSemiring R] (k : ℕ)
    (u : stableSymmetricSubmodule R k) : SymmetricFunction R := DirectSum.of _ k u

private noncomputable abbrev sSchur (R : Type*) [CommRing R] {k : ℕ}
    (ν : k.Partition) : SymmetricFunction R := DirectSum.of _ k (stableSchur R ν)

private noncomputable abbrev sPsum {k : ℕ} (hk : k ≠ 0) : SymmetricFunction ℂ :=
  DirectSum.of _ k (stablePsum ℂ hk)

private theorem stableHsymm_eq_stableSchur_indiscrete (R : Type*) [CommSemiring R] (q : ℕ) :
    stableHsymm R q = stableSchur R (_root_.Nat.Partition.indiscrete q) :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stableSchur,
      schurPoly_indiscrete]

private theorem of_mul_of_stableSymmetric {R : Type*} [CommSemiring R] {a b : ℕ}
    (u : stableSymmetricSubmodule R a) (v : stableSymmetricSubmodule R b) :
    (sfOf a u * sfOf b v : SymmetricFunction R) = sfOf (a + b) (stableSymmetricMul R a b u v) :=
  SymmetricFunction.ext_specialization fun d ↦ by
    rw [map_mul, specialization_of, specialization_of, specialization_of,
      coe_stableSymmetricProj_stableSymmetricMul]

private theorem stableSchur_repr_eq_hallInner (R : Type*) [CommRing R]
    {m : ℕ} (w : stableSymmetricSubmodule R m) (ν : m.Partition) :
    (stableSchurBasis R m).repr w ν =
      hallInner R (DirectSum.of _ m w) (DirectSum.of _ m (stableSchur R ν)) := by
  conv_rhs => rw [← (stableSchurBasis R m).sum_repr w, ← DirectSum.lof_eq_of R, map_sum,
    map_sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single ν]
  · rw [map_smul, map_smul, LinearMap.smul_apply, stableSchurBasis_apply, DirectSum.lof_eq_of,
      hallInner_of_same, stableHallInner_stableSchur, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro ν' _ hne; rw [map_smul, map_smul, LinearMap.smul_apply, stableSchurBasis_apply,
      DirectSum.lof_eq_of, hallInner_of_same, stableHallInner_stableSchur, ite_eq_right hne,
      smul_eq_mul, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ ν) hnot

private theorem of_apply_eq_cast_submod {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (u : stableSymmetricSubmodule ℂ m₁) : (sfOf m₁ u) m₂ = hm ▸ u := by
  subst hm; rw [DirectSum.of_eq_same]

private theorem directSum_of_eq_of_heq {α : ℕ → Type*} [∀ i, AddCommMonoid (α i)]
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (x : α m₁) (y : α m₂) (hxy : HEq y x) :
    DirectSum.of α m₂ y = DirectSum.of α m₁ x := by
  subst hm; cases hxy; rfl

/-! ### 3. Irreducible character eigenvalue evaluation
$\tilde{s}_\lambda(E(g)) = \chi^{\lambda[n]}(g)$ -/

section StableCharEigenvalueEvaluation

private theorem completedSymmetricFunction_ext {F G : CompletedSymmetricFunction ℂ}
    (h : ∀ n, F.coeff n = G.coeff n) : F = G := by cases F; cases G; congr; exact funext h

private theorem completedSymmetricFunction_mul_coeff_eq
    {F₁ G₁ F₂ G₂ : CompletedSymmetricFunction ℂ} {n : ℕ}
    (h : ∀ p ∈ Finset.antidiagonal n, ∀ d,
      (stableSymmetricProj ℂ p.1 d (F₁.coeff p.1) : MvPolynomial (Fin d) ℂ) *
        stableSymmetricProj ℂ p.2 d (G₁.coeff p.2) =
      (stableSymmetricProj ℂ p.1 d (F₂.coeff p.1) : MvPolynomial (Fin d) ℂ) *
        stableSymmetricProj ℂ p.2 d (G₂.coeff p.2)) :
    (F₁ * G₁).coeff n = (F₂ * G₂).coeff n :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
      CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
    exact Finset.sum_congr rfl fun p hp ↦ h p hp d

private theorem completedSymmetricFunction_mul_coeff_eq_zero {F G : CompletedSymmetricFunction ℂ}
    {n : ℕ} (h : ∀ p ∈ Finset.antidiagonal n, F.coeff p.1 = 0 ∨ G.coeff p.2 = 0) :
    (F * G).coeff n = 0 := stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_zero, Submodule.coe_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_; rcases h p hp with h1 | h2
    · rw [h1, map_zero, Submodule.coe_zero, zero_mul]
    · rw [h2, map_zero, Submodule.coe_zero, mul_zero]

private theorem antipodeCompleted_plethysmCompleted (u : SymmetricFunction ℂ)
    (G : CompletedSymmetricFunction ℂ) :
    antipodeCompleted ℂ (plethysmCompleted ℂ u G) =
      plethysmCompleted ℂ u (antipodeCompleted ℂ G) := by
  have htrunc : ∀ (H : CompletedSymmetricFunction ℂ) (m : ℕ),
      antipodeAlgEquiv ℂ (completedTrunc ℂ m H) = completedTrunc ℂ m (antipodeCompleted ℂ H) :=
    fun H m ↦ DirectSum.ext fun k ↦ by
      rw [antipodeAlgEquiv_apply, degreeSignAlgEquiv_apply_degree, omega_apply_degree]
      by_cases hkm : k ≤ m
      · rw [completedTrunc_apply_of_le H hkm, completedTrunc_apply_of_le _ hkm,
          antipodeCompleted_coeff]
      · rw [completedTrunc_apply_of_lt H (not_le.mp hkm),
          completedTrunc_apply_of_lt _ (not_le.mp hkm), map_zero, smul_zero]
  exact completedSymmetricFunction_ext fun m ↦ by
    rw [antipodeCompleted_coeff, plethysmCompleted_coeff_eq_trunc u G le_rfl,
      plethysmCompleted_coeff_eq_trunc u (antipodeCompleted ℂ G) le_rfl, ← htrunc,
      ← antipodeAlgEquiv_plethysm, antipodeAlgEquiv_apply, degreeSignAlgEquiv_apply_degree,
      omega_apply_degree]

private noncomputable def p1Pow (r : ℕ) : SymmetricFunction ℂ :=
  (sfOf 1 (stablePsum ℂ one_ne_zero)) ^ r

private theorem p1Pow_apply_eq_zero_of_ne {r k : ℕ} (hkr : k ≠ r) : p1Pow r k = 0 := by
  classical induction r generalizing k with
  | zero => rw [p1Pow, pow_zero, ← of_stableSymmetricOne, DirectSum.of_eq_of_ne _ _ _ hkr]
  | succ r ih =>
    rw [p1Pow, pow_succ']; change (sfOf 1 (stablePsum ℂ one_ne_zero) * p1Pow r) k = 0
    rw [← DirectSum.sum_support_of (p1Pow r), Finset.mul_sum, DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain rfl : j = r := by_contra fun hne ↦ DFinsupp.mem_support_iff.mp hj (ih hne)
    rw [of_mul_of_stableSymmetric, DirectSum.of_eq_of_ne _ _ _ (by omega)]

private noncomputable def degDeriv (F : CompletedSymmetricFunction ℂ) :
    CompletedSymmetricFunction ℂ where coeff n := (n : ℂ) • F.coeff n

private theorem degDeriv_mul (F G : CompletedSymmetricFunction ℂ) :
    degDeriv (F * G) = degDeriv F * G + F * degDeriv G :=
  CompletedSymmetricFunction.ext_proj fun n d ↦ by
    rw [CompletedSymmetricFunction.add_coeff, map_add, Submodule.coe_add, degDeriv, map_smul,
      Submodule.coe_smul, CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
      CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
      CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, Finset.smul_sum]
    simp only [degDeriv, map_smul, Submodule.coe_smul, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; have hpn : (n : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) := by
      exact_mod_cast (Finset.mem_antidiagonal.mp hp).symm
    rw [hpn, add_smul]

private noncomputable def negLogH : CompletedSymmetricFunction ℂ where
  coeff n := if hn : n = 0 then 0 else (-(n : ℂ)⁻¹) • stablePsum ℂ hn

private noncomputable def negSumPsum : CompletedSymmetricFunction ℂ where
  coeff n := if hn : n = 0 then 0 else (-1 : ℂ) • stablePsum ℂ hn

private theorem degDeriv_antipodeCompleted_totalH :
    degDeriv (antipodeCompleted ℂ (totalH ℂ)) = negSumPsum * antipodeCompleted ℂ (totalH ℂ) := by
  refine CompletedSymmetricFunction.ext_proj fun n d ↦ ?_; rw [degDeriv]; dsimp only
  rw [map_smul, Submodule.coe_smul, antipodeCompleted_coeff, totalH_coeff,
    stableOmega_stableHsymm, map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableEsymm,
    CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
  have hcast : ((n : ℂ) • ((-1 : ℂ) ^ n • esymm (Fin d) ℂ n)) =
      (-1 : MvPolynomial (Fin d) ℂ) ^ n * ((n : MvPolynomial (Fin d) ℂ) * esymm (Fin d) ℂ n) := by
    rw [smul_smul, mul_comm (n : ℂ), mul_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_pow, map_neg, map_one, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]
  rw [hcast, MvPolynomial.mul_esymm_eq_sum (σ := Fin d) (R := ℂ) n]
  have hanti : ∀ k, (stableSymmetricProj ℂ k d
      ((antipodeCompleted ℂ (totalH ℂ)).coeff k) : MvPolynomial (Fin d) ℂ) =
      (-1 : MvPolynomial (Fin d) ℂ) ^ k * esymm (Fin d) ℂ k := fun k ↦ by
    rw [antipodeCompleted_coeff, totalH_coeff, stableOmega_stableHsymm, map_smul,
      Submodule.coe_smul, coe_stableSymmetricProj_stableEsymm, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
  have hneg : ∀ k, (stableSymmetricProj ℂ k d (negSumPsum.coeff k) : MvPolynomial (Fin d) ℂ) =
      if k = 0 then 0 else -psum (Fin d) ℂ k := fun k ↦ by
    rw [negSumPsum]; dsimp only; split_ifs with hk
    · simp
    · rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stablePsum, neg_one_smul]
  simp only [hanti, hneg]
  have hfilter : ∑ x ∈ antidiagonal n, (if x.1 = 0 then 0 else -psum (Fin d) ℂ x.1) *
        ((-1 : MvPolynomial (Fin d) ℂ) ^ x.2 * esymm (Fin d) ℂ x.2) =
      ∑ x ∈ antidiagonal n with x.1 ≠ 0,
        -psum (Fin d) ℂ x.1 * ((-1 : MvPolynomial (Fin d) ℂ) ^ x.2 * esymm (Fin d) ℂ x.2) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x.1 = 0 <;> simp [hx]
  rw [Finset.mul_sum, Finset.mul_sum, hfilter]
  refine Finset.sum_bij (fun (a : ℕ × ℕ) _ ↦ (a.2, a.1))
    (fun a ha ↦ by simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha ⊢; omega)
    (fun _ _ _ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
    (fun p hp ↦ ⟨(p.2, p.1), by
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢; exact ⟨by omega, by omega⟩,
      rfl⟩) fun a _ ↦ ?_
  have h1 : (-1 : MvPolynomial (Fin d) ℂ) ^ n * (-1 : MvPolynomial (Fin d) ℂ) ^ (n + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  calc (-1 : MvPolynomial (Fin d) ℂ) ^ n * ((-1 : MvPolynomial (Fin d) ℂ) ^ (n + 1) *
        ((-1 : MvPolynomial (Fin d) ℂ) ^ a.1 * esymm (Fin d) ℂ a.1 * psum (Fin d) ℂ a.2))
      = ((-1 : MvPolynomial (Fin d) ℂ) ^ n * (-1 : MvPolynomial (Fin d) ℂ) ^ (n + 1)) *
          ((-1 : MvPolynomial (Fin d) ℂ) ^ a.1 * esymm (Fin d) ℂ a.1 *
            psum (Fin d) ℂ a.2) := by ring
    _ = -psum (Fin d) ℂ a.2 * ((-1 : MvPolynomial (Fin d) ℂ) ^ a.1 * esymm (Fin d) ℂ a.1) := by
        rw [h1]; ring

private theorem pow_coeff_eq_zero_of_coeff_zero {A : CompletedSymmetricFunction ℂ}
    (hA0 : A.coeff 0 = 0) : ∀ {k n : ℕ}, n < k → (A ^ k).coeff n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, h => by
    rw [pow_succ']; refine completedSymmetricFunction_mul_coeff_eq_zero fun p hp ↦ ?_
    have := Finset.mem_antidiagonal.mp hp; rcases eq_or_ne p.1 0 with hp1 | hp1
    · exact Or.inl (hp1 ▸ hA0)
    · exact Or.inr (pow_coeff_eq_zero_of_coeff_zero hA0 (by omega))

private noncomputable def expSeries (A : CompletedSymmetricFunction ℂ) :
    CompletedSymmetricFunction ℂ where
  coeff n := (∑ k ∈ Finset.range (n + 1), (k.factorial : ℂ)⁻¹ • (A ^ k)).coeff n

private theorem expSeries_coeff_zero (A : CompletedSymmetricFunction ℂ) :
    (expSeries A).coeff 0 = stableSymmetricOne ℂ := by
  change (∑ k ∈ Finset.range 1, (k.factorial : ℂ)⁻¹ • (A ^ k)).coeff 0 = stableSymmetricOne ℂ
  simp [CompletedSymmetricFunction.one_coeff_zero]

private theorem expSeries_coeff_eq_sum_of_le {A : CompletedSymmetricFunction ℂ}
    (hA0 : A.coeff 0 = 0) {n M : ℕ} (hnM : n ≤ M) :
    (expSeries A).coeff n =
      (∑ k ∈ Finset.range (M + 1), (k.factorial : ℂ)⁻¹ • (A ^ k)).coeff n := by
  change (∑ k ∈ Finset.range (n + 1), (k.factorial : ℂ)⁻¹ • (A ^ k)).coeff n = _
  rw [CompletedSymmetricFunction.sum_coeff, CompletedSymmetricFunction.sum_coeff]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnM)) fun k hk hnot ↦ ?_
  have := Finset.mem_range.mp hk
  have hnk : n < k := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
  rw [CompletedSymmetricFunction.smul_coeff, pow_coeff_eq_zero_of_coeff_zero hA0 hnk, smul_zero]

private theorem degDeriv_pow_of_degDeriv {A B : CompletedSymmetricFunction ℂ}
    (hAB : degDeriv A = B) :
    ∀ k : ℕ, degDeriv (A ^ (k + 1)) = ((k + 1 : ℕ) : ℂ) • (B * A ^ k)
  | 0 => by rw [pow_one, pow_zero, mul_one, hAB, Nat.cast_one, one_smul]
  | k + 1 => by rw [pow_succ', degDeriv_mul, hAB, degDeriv_pow_of_degDeriv hAB k, mul_smul_comm,
      mul_left_comm A B, ← pow_succ']; push_cast; module

private theorem degDeriv_expSeries {A B : CompletedSymmetricFunction ℂ}
    (hA0 : A.coeff 0 = 0) (hB0 : B.coeff 0 = 0) (hAB : degDeriv A = B) :
    degDeriv (expSeries A) = B * expSeries A := by
  refine completedSymmetricFunction_ext fun n ↦ ?_; rcases eq_or_ne n 0 with rfl | hn0
  · simp [degDeriv, hB0, CompletedSymmetricFunction.mul_coeff_zero]
  · change (n : ℂ) • (expSeries A).coeff n = (B * expSeries A).coeff n
    rw [expSeries_coeff_eq_sum_of_le hA0 le_rfl, CompletedSymmetricFunction.sum_coeff,
      Finset.smul_sum, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      CompletedSymmetricFunction.smul_coeff, CompletedSymmetricFunction.one_coeff_of_ne_zero hn0,
      smul_zero, add_zero]
    have hterm : ∀ k ∈ Finset.range n,
        (n : ℂ) • (((k + 1).factorial : ℂ)⁻¹ • (A ^ (k + 1)).coeff n) =
          ((k.factorial : ℂ)⁻¹ • (B * A ^ k)).coeff n := fun k _ ↦ by
      have h1 : (n : ℂ) • (A ^ (k + 1)).coeff n = (degDeriv (A ^ (k + 1))).coeff n := rfl
      rw [smul_comm, h1, degDeriv_pow_of_degDeriv hAB k, CompletedSymmetricFunction.smul_coeff,
        CompletedSymmetricFunction.smul_coeff, Nat.factorial_succ, Nat.cast_mul, mul_inv,
        smul_smul]; congr 1
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k); field_simp
    rw [Finset.sum_congr rfl hterm, ← CompletedSymmetricFunction.sum_coeff,
      completedSymmetricFunction_mul_coeff_eq (G₂ := ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℂ)⁻¹ • A ^ k) (h := fun p hp _ ↦ by
          have := Finset.mem_antidiagonal.mp hp
          rw [expSeries_coeff_eq_sum_of_le hA0 (by omega : p.2 ≤ n)]),
      Finset.sum_range_succ, mul_add, Finset.mul_sum]
    simp_rw [mul_smul_comm]; rw [CompletedSymmetricFunction.add_coeff]; symm
    rw [add_eq_left, CompletedSymmetricFunction.smul_coeff, smul_eq_zero]; right
    refine completedSymmetricFunction_mul_coeff_eq_zero fun p hp ↦ ?_
    have := Finset.mem_antidiagonal.mp hp; rcases eq_or_ne p.1 0 with hp1 | hp1
    · exact Or.inl (hp1 ▸ hB0)
    · exact Or.inr (pow_coeff_eq_zero_of_coeff_zero hA0 (by omega))

private theorem eq_expSeries_of_degDeriv {A B F : CompletedSymmetricFunction ℂ}
    (hA0 : A.coeff 0 = 0) (hB0 : B.coeff 0 = 0) (hAB : degDeriv A = B)
    (hF0 : F.coeff 0 = stableSymmetricOne ℂ) (hFB : degDeriv F = B * F) :
    F = expSeries A := by
  refine completedSymmetricFunction_ext fun n ↦ ?_; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [hF0, expSeries_coeff_zero]
    · have hmul : (B * F).coeff n = (B * expSeries A).coeff n :=
        completedSymmetricFunction_mul_coeff_eq fun p hp _ ↦ by
          have := Finset.mem_antidiagonal.mp hp; rcases eq_or_ne p.1 0 with hp1 | hp1
          · rw [hp1, hB0, map_zero, Submodule.coe_zero, zero_mul, zero_mul]
          · rw [ih p.2 (by omega)]
      have heq : (n : ℂ) • F.coeff n = (n : ℂ) • (expSeries A).coeff n :=
        (congrArg (fun G : CompletedSymmetricFunction ℂ ↦ G.coeff n) hFB).trans
          (hmul.trans (congrArg (fun G : CompletedSymmetricFunction ℂ ↦ G.coeff n)
            (degDeriv_expSeries hA0 hB0 hAB)).symm)
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [← one_smul ℂ (F.coeff n), ← inv_mul_cancel₀ hnC, mul_smul, heq,
        ← mul_smul, inv_mul_cancel₀ hnC, one_smul]

private theorem directSum_eq_sum_range_of_lt {R : Type*} [CommSemiring R]
    (f : SymmetricFunction R) (M : ℕ) (hf : ∀ k, M < k → f k = 0) :
    f = ∑ m ∈ Finset.range (M + 1), sfOf m (f m) := by
  classical refine DirectSum.ext fun k ↦ ?_; rw [DirectSum.sum_apply]; by_cases hk : k ≤ M
  · symm; rw [Finset.sum_eq_single
      (f := fun m ↦ (DirectSum.of (fun j ↦ stableSymmetricSubmodule R j) m (f m)) k) k
      (fun m _ hmk ↦ DirectSum.of_eq_of_ne _ _ _ hmk.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot), DirectSum.of_eq_same]
  · rw [hf k (not_le.mp hk)]; exact (Finset.sum_eq_zero fun m hm ↦ DirectSum.of_eq_of_ne _ _ _
      (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)).symm

private theorem plethysmCompleted_completedTrunc_totalLyndon_coeff
    (H : CompletedSymmetricFunction ℂ) {k N : ℕ} (hkN : k ≤ N) :
    (plethysmCompleted ℂ (completedTrunc ℂ N H) (totalLyndon ℂ)).coeff k =
      (plethysmCompletedBoth ℂ H (totalLyndon ℂ) totalLyndon_coeff_zero).coeff k := by
  rw [directSum_eq_sum_range_of_lt (completedTrunc ℂ N H) N
      (fun m hm ↦ completedTrunc_apply_of_lt H hm),
    ← plethysmCompletedHom_apply, map_sum, CompletedSymmetricFunction.sum_coeff,
    plethysmCompletedBoth_coeff,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkN)) (fun m hm hnot ↦ by
      have hm1 := Finset.mem_range.mp hm
      have hkm : k < m := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
      rw [plethysmCompletedHom_apply,
        plethysmCompleted_of_coeff_eq_zero_of_lt totalLyndon_coeff_zero _ hkm])]
  exact Finset.sum_congr rfl fun m hm ↦ by
    have hmN : m ≤ N := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega
    rw [plethysmCompletedHom_apply, completedTrunc_apply_of_le H hmN]

private noncomputable def plethysmLyndonHom :
    CompletedSymmetricFunction ℂ →ₐ[ℂ] CompletedSymmetricFunction ℂ where
  toFun F := plethysmCompletedBoth ℂ F (totalLyndon ℂ) totalLyndon_coeff_zero
  map_one' := completedSymmetricFunction_ext fun N ↦ by
    rw [plethysmCompletedBoth_coeff]; rcases eq_or_ne N 0 with rfl | hN0
    · simp [CompletedSymmetricFunction.one_coeff_zero, of_stableSymmetricOne,
        plethysmCompleted_one_left]
    · rw [CompletedSymmetricFunction.one_coeff_of_ne_zero hN0]
      refine Finset.sum_eq_zero fun m _ ↦ ?_; rcases eq_or_ne m 0 with rfl | hm0
      · rw [CompletedSymmetricFunction.one_coeff_zero, of_stableSymmetricOne,
          plethysmCompleted_one_left, CompletedSymmetricFunction.one_coeff_of_ne_zero hN0]
      · rw [CompletedSymmetricFunction.one_coeff_of_ne_zero hm0, ← DirectSum.lof_eq_of ℂ,
          map_zero, ← plethysmCompletedHom_apply, map_zero, CompletedSymmetricFunction.zero_coeff]
  map_mul' F G := completedSymmetricFunction_ext fun N ↦ by
    set u := completedTrunc ℂ N F; set v := completedTrunc ℂ N G
    have huv_sum : u * v = ∑ m ∈ Finset.range (2 * N + 1), sfOf m ((u * v) m) :=
      directSum_eq_sum_range_of_lt (u * v) (2 * N) fun m hm ↦ by
        rw [directSum_eq_sum_range_of_lt u N fun k hk ↦ completedTrunc_apply_of_lt F hk,
          directSum_eq_sum_range_of_lt v N fun k hk ↦ completedTrunc_apply_of_lt G hk,
          Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [DirectSum.sum_apply]
        refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [DirectSum.sum_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [of_mul_of_stableSymmetric, DirectSum.of_eq_of_ne _ _ _ (by omega)]
    have hlhs : (plethysmCompleted ℂ (u * v) (totalLyndon ℂ)).coeff N =
        (plethysmCompletedBoth ℂ (F * G) (totalLyndon ℂ) totalLyndon_coeff_zero).coeff N := by
      rw [huv_sum, ← plethysmCompletedHom_apply, map_sum, CompletedSymmetricFunction.sum_coeff,
        plethysmCompletedBoth_coeff,
        ← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ 2 * N + 1)) (fun m hm hnot ↦ by
          have hm1 := Finset.mem_range.mp hm
          have hNm : N < m := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
          rw [plethysmCompletedHom_apply,
            plethysmCompleted_of_coeff_eq_zero_of_lt totalLyndon_coeff_zero _ hNm])]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [plethysmCompletedHom_apply,
        ← completedTrunc_mul_apply_of_le F G (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    rw [← hlhs, ← plethysmCompletedHom_apply, map_mul, plethysmCompletedHom_apply,
      plethysmCompletedHom_apply]
    refine completedSymmetricFunction_mul_coeff_eq fun p hp _ ↦ ?_
    have := Finset.mem_antidiagonal.mp hp
    rw [plethysmCompleted_completedTrunc_totalLyndon_coeff F (by omega),
      plethysmCompleted_completedTrunc_totalLyndon_coeff G (by omega)]
  map_zero' := completedSymmetricFunction_ext fun N ↦ by
    simp [plethysmCompletedBoth_coeff, ← DirectSum.lof_eq_of ℂ, ← plethysmCompletedHom_apply]
  map_add' F G := completedSymmetricFunction_ext fun N ↦ by
    simp [plethysmCompletedBoth_coeff, ← DirectSum.lof_eq_of ℂ, ← plethysmCompletedHom_apply,
      Finset.sum_add_distrib]
  commutes' r := completedSymmetricFunction_ext fun N ↦ by
    change (plethysmCompletedBoth ℂ (algebraMap ℂ (CompletedSymmetricFunction ℂ) r)
      (totalLyndon ℂ) totalLyndon_coeff_zero).coeff N = _
    rw [Algebra.algebraMap_eq_smul_one, plethysmCompletedBoth_coeff]
    rcases eq_or_ne N 0 with rfl | hN0
    · rw [Finset.range_one, Finset.sum_singleton, CompletedSymmetricFunction.smul_coeff,
        CompletedSymmetricFunction.one_coeff_zero, ← DirectSum.lof_eq_of ℂ, map_smul,
        DirectSum.lof_eq_of, of_stableSymmetricOne, ← plethysmCompletedHom_apply, map_smul,
        plethysmCompletedHom_apply, plethysmCompleted_one_left,
        CompletedSymmetricFunction.smul_coeff, CompletedSymmetricFunction.one_coeff_zero]
    · rw [CompletedSymmetricFunction.smul_coeff,
        CompletedSymmetricFunction.one_coeff_of_ne_zero hN0, smul_zero]
      refine Finset.sum_eq_zero fun m _ ↦ ?_; rcases eq_or_ne m 0 with rfl | hm0
      · rw [CompletedSymmetricFunction.smul_coeff, CompletedSymmetricFunction.one_coeff_zero,
          ← DirectSum.lof_eq_of ℂ, map_smul, DirectSum.lof_eq_of, of_stableSymmetricOne,
          ← plethysmCompletedHom_apply, map_smul, plethysmCompletedHom_apply,
          plethysmCompleted_one_left, CompletedSymmetricFunction.smul_coeff,
          CompletedSymmetricFunction.one_coeff_of_ne_zero hN0, smul_zero]
      · rw [CompletedSymmetricFunction.smul_coeff,
          CompletedSymmetricFunction.one_coeff_of_ne_zero hm0, smul_zero,
          ← DirectSum.lof_eq_of ℂ, map_zero, ← plethysmCompletedHom_apply, map_zero,
          CompletedSymmetricFunction.zero_coeff]

private noncomputable def negGeomP1 : CompletedSymmetricFunction ℂ where
  coeff N := if N = 0 then 0 else (-1 : ℂ) • (p1Pow N) N

private noncomputable def pPowInDeg (e N : ℕ) : stableSymmetricSubmodule ℂ N :=
  if he : e = 0 then 0 else ((sfOf e (stablePsum ℂ he)) ^ (N / e)) N

private theorem degDeriv_plethysmCompletedBoth_negLogH :
    degDeriv (plethysmCompletedBoth ℂ negLogH (totalLyndon ℂ) totalLyndon_coeff_zero) =
      negGeomP1 := by
  refine completedSymmetricFunction_ext fun N ↦ ?_
  change (N : ℂ) •
    (plethysmCompletedBoth ℂ negLogH (totalLyndon ℂ) totalLyndon_coeff_zero).coeff N =
    if N = 0 then 0 else (-1 : ℂ) • (p1Pow N) N
  rw [plethysmCompletedBoth_coeff]; rcases eq_or_ne N 0 with rfl | hN0
  · simp [negLogH]
  · rw [ite_eq_right hN0, Finset.smul_sum]
    have hterm : ∀ m ∈ Finset.range (N + 1),
        (N : ℂ) • (plethysmCompleted ℂ (DirectSum.of _ m (negLogH.coeff m))
          (totalLyndon ℂ)).coeff N = if m ≠ 0 ∧ m ∣ N then -(∑ d ∈ (N / m).divisors,
          (ArithmeticFunction.moebius d : ℂ) • pPowInDeg (m * d) N) else 0 := by
      intro m _; rcases eq_or_ne m 0 with rfl | hm0
      · simp [negLogH, ← plethysmCompletedHom_apply]
      · let k : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm0⟩
        rw [show negLogH.coeff m = (-(m : ℂ)⁻¹) • stablePsum ℂ k.ne_zero by
          rw [negLogH]; exact dite_eq_right hm0]
        change (N : ℂ) • (plethysmCompleted ℂ
          (DirectSum.of _ (k : ℕ) ((-(m : ℂ)⁻¹) • stablePsum ℂ k.ne_zero))
          (totalLyndon ℂ)).coeff N = _
        rw [← DirectSum.lof_eq_of ℂ, map_smul, DirectSum.lof_eq_of, ← plethysmCompletedHom_apply,
          map_smul, plethysmCompletedHom_apply, plethysmCompleted_of_stablePsum k (totalLyndon ℂ),
          CompletedSymmetricFunction.smul_coeff, adamsOpCompleted_coeff]
        by_cases hdiv : m ∣ N
        · rw [ite_eq_left ⟨hm0, hdiv⟩]; set q := N / (k : ℕ)
          have hq0 : q ≠ 0 := Nat.div_ne_zero_iff.mpr
            ⟨hm0, Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdiv⟩
          rw [totalLyndon_coeff, of_lyndonSymm hq0, map_smul, DirectSum.smul_apply, smul_smul,
            smul_smul, map_inv₀, map_natCast]
          have hsc : (N : ℂ) * -(m : ℂ)⁻¹ * (q : ℂ)⁻¹ = -1 := by
            have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
            have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
            have hNmq : (N : ℂ) = (m : ℂ) * (q : ℂ) := by
              exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
            rw [hNmq]; field_simp
          rw [hsc, neg_smul, one_smul, neg_inj, map_sum, DirectSum.sum_apply,
            ← Finset.sum_attach (N / m).divisors
              (fun d ↦ (ArithmeticFunction.moebius d : ℂ) • pPowInDeg (m * d) N)]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hd0 : (d : ℕ) ≠ 0 := (Nat.pos_of_mem_divisors d.2).ne'
          rw [map_smul, map_pow, adamsOp_of_stablePsum, DirectSum.smul_apply, pPowInDeg,
            dite_eq_right (mul_ne_zero hm0 hd0), Nat.div_div_eq_div_mul]; rfl
        · rw [ite_eq_right fun h ↦ hdiv h.2, adamsOp_of,
            DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hdiv ⟨N / (k : ℕ), by simpa [k] using h⟩),
            smul_zero, smul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, neg_smul, one_smul,
      Finset.sum_neg_distrib, neg_inj]
    let S := (N.divisors ×ˢ N.divisors).filter (fun p : ℕ × ℕ ↦ p.1 * p.2 ∣ N)
    have hS1 : (∑ m ∈ Finset.range (N + 1) with m ≠ 0 ∧ m ∣ N, ∑ d ∈ (N / m).divisors,
        (ArithmeticFunction.moebius d : ℂ) • pPowInDeg (m * d) N) =
        ∑ p ∈ S, (ArithmeticFunction.moebius p.2 : ℂ) • pPowInDeg (p.1 * p.2) N := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
        fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1]
      refine Finset.sum_bij (fun m _ ↦ m)
        (fun m hm ↦ Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hm).2.2, hN0⟩)
        (fun _ _ _ _ h ↦ h) (fun m hm ↦ ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0)
            (Nat.dvd_of_mem_divisors hm))),
          (Nat.pos_of_mem_divisors hm).ne', Nat.dvd_of_mem_divisors hm⟩, rfl⟩) fun m hm ↦ ?_
      have hm_div := Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hm).2.2, hN0⟩
      refine Finset.sum_bij (fun d _ ↦ (m, d))
        (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm_div,
          Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans
            (Nat.div_dvd_of_dvd (Finset.mem_filter.mp hm).2.2), hN0⟩⟩,
          Nat.mul_dvd_of_dvd_div (Finset.mem_filter.mp hm).2.2 (Nat.dvd_of_mem_divisors hd)⟩,
          rfl⟩)
        (fun _ _ _ _ h ↦ congrArg Prod.snd h)
        (fun p hp ↦ by
          obtain ⟨hpS, rfl⟩ := Finset.mem_filter.mp hp
          obtain ⟨hprod, hmd⟩ := Finset.mem_filter.mp hpS
          have hp1 := (Finset.mem_product.mp hprod).1
          exact ⟨p.2, Nat.mem_divisors.mpr ⟨Nat.dvd_div_of_mul_dvd hmd, Nat.div_ne_zero_iff.mpr
            ⟨(Nat.pos_of_mem_divisors hp1).ne',
              Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.dvd_of_mem_divisors hp1)⟩⟩, rfl⟩)
        fun _ _ ↦ rfl
    have hfib : ∀ e ∈ N.divisors, S.filter (fun p : ℕ × ℕ ↦ p.1 * p.2 = e) =
        e.divisorsAntidiagonal := fun e he ↦ by
      ext ⟨a, b⟩; simp only [S, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors,
        Nat.mem_divisorsAntidiagonal]
      exact ⟨fun ⟨_, hab⟩ ↦ ⟨hab, (Nat.pos_of_mem_divisors he).ne'⟩, fun ⟨hab, _⟩ ↦
        ⟨⟨⟨⟨(Dvd.intro b hab).trans (Nat.dvd_of_mem_divisors he), hN0⟩,
          ⟨(Dvd.intro a ((mul_comm b a).trans hab)).trans
            (Nat.dvd_of_mem_divisors he), hN0⟩⟩, hab ▸ Nat.dvd_of_mem_divisors he⟩, hab⟩⟩
    have hmoeb : ∀ {e : ℕ} (he : e ≠ 0),
        (∑ x ∈ e.divisorsAntidiagonal, (ArithmeticFunction.moebius x.2 : ℂ)) =
        if e = 1 then 1 else 0 := fun {e} he ↦ by
      have hzeta := congrArg (algebraMap ℤ ℂ)
        (congrArg (fun f : ArithmeticFunction ℤ ↦ f e) ArithmeticFunction.moebius_mul_coe_zeta)
      rw [ArithmeticFunction.coe_mul_zeta_apply] at hzeta
      simp only [map_sum, ArithmeticFunction.one_apply] at hzeta
      have hbij : (∑ x ∈ e.divisorsAntidiagonal, (ArithmeticFunction.moebius x.2 : ℂ)) =
          ∑ d ∈ e.divisors, (algebraMap ℤ ℂ) (ArithmeticFunction.moebius d) :=
        Finset.sum_bij (fun x _ ↦ x.2) (fun x hx ↦ Nat.mem_divisors.mpr
          ⟨⟨x.1, (Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans (mul_comm x.1 x.2)⟩, he⟩)
          (fun x₁ hx₁ x₂ hx₂ (h : x₁.2 = x₂.2) ↦ by
            have h1 := (Nat.mem_divisorsAntidiagonal.mp hx₁).1
            have h2 := (Nat.mem_divisorsAntidiagonal.mp hx₂).1
            have hx2_pos : 0 < x₂.2 := Nat.pos_of_ne_zero fun h0 ↦ he (by rw [← h2, h0, mul_zero])
            exact Prod.ext (Nat.eq_of_mul_eq_mul_right hx2_pos
              ((congrArg (x₁.1 * ·) h.symm).trans (h1.trans h2.symm))) h)
          (fun d hd ↦ ⟨(e / d, d), Nat.mem_divisorsAntidiagonal.mpr
            ⟨Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), he⟩, rfl⟩) fun _ _ ↦ rfl
      rw [hbij, hzeta]; split_ifs <;> simp
    rw [hS1, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 * p.2)
      fun p hp ↦ Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2, hN0⟩, Finset.sum_eq_single 1]
    · rw [hfib 1 (Nat.one_mem_divisors.mpr hN0), Nat.divisorsAntidiagonal_one,
        Finset.sum_singleton, mul_one, ArithmeticFunction.moebius_apply_one, Int.cast_one,
        one_smul, pPowInDeg, dite_eq_right one_ne_zero, Nat.div_one, p1Pow]
    · intro e he he1; rw [hfib e he,
        Finset.sum_congr rfl (fun x hx ↦ by rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]),
        ← Finset.sum_smul, hmoeb (Nat.pos_of_mem_divisors he).ne', ite_eq_right he1, zero_smul]
    · intro hnot; exact absurd (Nat.one_mem_divisors.mpr hN0) hnot

private noncomputable def lyndonAntiH : CompletedSymmetricFunction ℂ :=
  plethysmCompletedBoth ℂ (antipodeCompleted ℂ (totalH ℂ)) (totalLyndon ℂ) totalLyndon_coeff_zero

private theorem plethysmCompletedBoth_negLogH_coeff_zero :
    (plethysmCompletedBoth ℂ negLogH (totalLyndon ℂ) totalLyndon_coeff_zero).coeff 0 = 0 := by
  rw [plethysmCompletedBoth_coeff, Finset.range_one, Finset.sum_singleton,
    show negLogH.coeff 0 = 0 by simp [negLogH], ← DirectSum.lof_eq_of ℂ, map_zero,
    ← plethysmCompletedHom_apply, map_zero, CompletedSymmetricFunction.zero_coeff]

private theorem lyndonAntiH_eq_expSeries :
    lyndonAntiH =
      expSeries (plethysmCompletedBoth ℂ negLogH (totalLyndon ℂ) totalLyndon_coeff_zero) := by
  have hanti : antipodeCompleted ℂ (totalH ℂ) = expSeries negLogH :=
    eq_expSeries_of_degDeriv (by simp [negLogH]) (by simp [negSumPsum])
      (completedSymmetricFunction_ext fun n ↦ by
        rw [degDeriv, negLogH, negSumPsum]; dsimp only; split_ifs with hn
        · simp
        · rw [smul_smul, mul_neg, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)])
      (by rw [antipodeCompleted_coeff, totalH_coeff, stableHsymm_zero, pow_zero, one_smul,
        stableOmega_stableSymmetricOne]) degDeriv_antipodeCompleted_totalH
  refine completedSymmetricFunction_ext fun N ↦ ?_
  rw [lyndonAntiH, hanti, plethysmCompletedBoth_coeff]
  have hsum : (∑ m ∈ Finset.range (N + 1),
      (plethysmCompleted ℂ (DirectSum.of _ m ((expSeries negLogH).coeff m))
        (totalLyndon ℂ)).coeff N) = ∑ k ∈ Finset.range (N + 1), (k.factorial : ℂ)⁻¹ •
        (plethysmCompletedBoth ℂ (negLogH ^ k) (totalLyndon ℂ) totalLyndon_coeff_zero).coeff N := by
    simp_rw [plethysmCompletedBoth_coeff, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [expSeries_coeff_eq_sum_of_le (by simp [negLogH])
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), CompletedSymmetricFunction.sum_coeff,
      ← DirectSum.lof_eq_of ℂ, map_sum, ← plethysmCompletedHom_apply, map_sum,
      CompletedSymmetricFunction.sum_coeff]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [CompletedSymmetricFunction.smul_coeff, map_smul, DirectSum.lof_eq_of, map_smul,
        plethysmCompletedHom_apply, CompletedSymmetricFunction.smul_coeff]
  rw [hsum, expSeries_coeff_eq_sum_of_le plethysmCompletedBoth_negLogH_coeff_zero le_rfl,
    CompletedSymmetricFunction.sum_coeff]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show plethysmCompletedBoth ℂ (negLogH ^ k) (totalLyndon ℂ) totalLyndon_coeff_zero =
      (plethysmCompletedBoth ℂ negLogH (totalLyndon ℂ) totalLyndon_coeff_zero) ^ k from
      map_pow plethysmLyndonHom negLogH k, CompletedSymmetricFunction.smul_coeff]

private theorem degDeriv_lyndonAntiH : degDeriv lyndonAntiH = negGeomP1 * lyndonAntiH :=
  lyndonAntiH_eq_expSeries ▸ degDeriv_expSeries plethysmCompletedBoth_negLogH_coeff_zero
    (by simp [negGeomP1]) degDeriv_plethysmCompletedBoth_negLogH

private theorem lyndonAntiH_coeff_zero : lyndonAntiH.coeff 0 = stableSymmetricOne ℂ :=
  lyndonAntiH_eq_expSeries ▸ expSeries_coeff_zero _

private theorem lyndonAntiH_coeff_one :
    lyndonAntiH.coeff 1 = (-1 : ℂ) • stablePsum ℂ one_ne_zero := by
  have h1 := congrArg (fun F : CompletedSymmetricFunction ℂ ↦ F.coeff 1) degDeriv_lyndonAntiH
  change ((1 : ℕ) : ℂ) • lyndonAntiH.coeff 1 = (negGeomP1 * lyndonAntiH).coeff 1 at h1
  rw [Nat.cast_one, one_smul] at h1; rw [h1]
  refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_one]
  simp [negGeomP1, lyndonAntiH_coeff_zero, p1Pow]

private theorem lyndonAntiH_coeff_of_two_le : ∀ {N : ℕ}, 2 ≤ N → lyndonAntiH.coeff N = 0 := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN
    have hdeg := congrArg (fun F : CompletedSymmetricFunction ℂ ↦ F.coeff N) degDeriv_lyndonAntiH
    change (N : ℂ) • lyndonAntiH.coeff N = (negGeomP1 * lyndonAntiH).coeff N at hdeg
    have hmul0 : (negGeomP1 * lyndonAntiH).coeff N = 0 := by
      refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
      have hN_eq : N = (N - 1) + 1 := by omega
      rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_zero,
        Submodule.coe_zero, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_eq_single (N - 1)]
      · dsimp only; rw [show N - (N - 1) = 1 by omega, Nat.sub_self, negGeomP1]; dsimp only
        rw [ite_eq_right (by omega : N ≠ 0), ite_eq_right (by omega : N - 1 ≠ 0),
          lyndonAntiH_coeff_zero, lyndonAntiH_coeff_one,
          coe_stableSymmetricProj_stableSymmetricOne, mul_one]
        have hp1_rel : (p1Pow ((N - 1) + 1)) ((N - 1) + 1) = stableSymmetricMul ℂ (N - 1) 1
            ((p1Pow (N - 1)) (N - 1)) (stablePsum ℂ one_ne_zero) := by
          have h1 := congrArg (fun f : SymmetricFunction ℂ ↦ f ((N - 1) + 1))
            (show p1Pow ((N - 1) + 1) = p1Pow (N - 1) * sfOf 1 (stablePsum ℂ one_ne_zero) by
              rw [p1Pow, pow_succ]; rfl)
          rw [directSum_eq_sum_range_of_lt (p1Pow (N - 1)) (N - 1)
              (fun k hk ↦ p1Pow_apply_eq_zero_of_ne (by omega)),
            Finset.sum_mul, DirectSum.sum_apply, Finset.sum_eq_single (N - 1)] at h1
          · rw [of_mul_of_stableSymmetric, DirectSum.of_eq_same] at h1; exact h1
          · intro k _ hkne; rw [of_mul_of_stableSymmetric, DirectSum.of_eq_of_ne _ _ _ (by omega)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
        conv_lhs => rw [hN_eq]
        rw [hp1_rel, Nat.add_sub_cancel, map_smul, Submodule.coe_smul, map_smul,
          Submodule.coe_smul, map_smul, Submodule.coe_smul,
          coe_stableSymmetricProj_stableSymmetricMul, smul_mul_assoc, mul_smul_comm, smul_smul,
          neg_one_mul, neg_neg, one_smul, neg_one_smul, add_neg_cancel]
      · intro x hx hne; have := Finset.mem_range.mp hx; rcases eq_or_ne x 0 with rfl | hx0
        · simp [negGeomP1]
        · rw [ih (N - x) (by omega) (by omega), map_zero, Submodule.coe_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hmul0] at hdeg; have hnC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← one_smul ℂ (lyndonAntiH.coeff N), ← inv_mul_cancel₀ hnC, mul_smul, hdeg, smul_zero]

private noncomputable def subOneIdHom : SymmetricFunction ℂ →ₐ[ℂ] SymmetricFunction ℂ :=
  plethysmSub ((Algebra.ofId ℂ (SymmetricFunction ℂ)).comp (kroneckerCounit ℂ)) (AlgHom.id ℂ _)

private theorem plethysmCompleted_lyndonAntiH (f : SymmetricFunction ℂ) :
    plethysmCompleted ℂ f lyndonAntiH = ofSymmetricFunction ℂ (subOneIdHom f) := by
  refine DFunLike.congr_fun (algHom_ext_psum (f := plethysmCompletedHom ℂ lyndonAntiH)
    (g := (ofSymmetricFunction ℂ).comp subOneIdHom) fun k ↦ ?_) f
  rw [AlgHom.comp_apply, plethysmCompletedHom_apply, plethysmCompleted_of_stablePsum,
    subOneIdHom, plethysmSub_of_stablePsum, AlgHom.comp_apply, kroneckerCounit_of_stablePsum,
    map_one, AlgHom.id_apply, map_sub, map_one]
  refine completedSymmetricFunction_ext fun N ↦ ?_
  rw [adamsOpCompleted_coeff, CompletedSymmetricFunction.sub_coeff, ofSymmetricFunction_coeff ℂ,
    adamsOp_apply_degree]
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [ite_eq_left (dvd_zero _), Nat.zero_div, lyndonAntiH_coeff_zero,
      DirectSum.of_eq_same (β := fun i ↦ stableSymmetricSubmodule ℂ i), of_stableSymmetricOne,
      map_one, CompletedSymmetricFunction.one_coeff_zero,
      DirectSum.of_eq_of_ne _ _ _ k.ne_zero.symm, ← of_stableSymmetricOne,
      DirectSum.of_eq_same (β := fun i ↦ stableSymmetricSubmodule ℂ i), sub_zero]
  · rcases eq_or_ne N (k : ℕ) with rfl | hNk
    · have hk1 : DirectSum.of _ ((k : ℕ) * 1) (stablePsum ℂ (mul_ne_zero k.ne_zero one_ne_zero)) =
          DirectSum.of _ (k : ℕ) (stablePsum ℂ k.ne_zero) :=
        SymmetricFunction.ext_specialization fun d ↦ by
          rw [specialization_of, specialization_of, coe_stableSymmetricProj_stablePsum,
            coe_stableSymmetricProj_stablePsum, mul_one]
      rw [ite_eq_left dvd_rfl, Nat.div_self k.pos, lyndonAntiH_coeff_one,
        DirectSum.of_eq_same (β := fun i ↦ stableSymmetricSubmodule ℂ i),
        ← DirectSum.lof_eq_of ℂ, map_smul, DirectSum.lof_eq_of, map_smul,
        DirectSum.smul_apply, adamsOp_of_stablePsum, hk1,
        DirectSum.of_eq_same (β := fun i ↦ stableSymmetricSubmodule ℂ i),
        CompletedSymmetricFunction.one_coeff_of_ne_zero k.ne_zero, neg_smul, one_smul, zero_sub]
    · rw [CompletedSymmetricFunction.one_coeff_of_ne_zero hN0,
        DirectSum.of_eq_of_ne _ _ _ hNk, sub_zero]
      split_ifs with hdiv
      · have hq2 : 2 ≤ N / (k : ℕ) := by
          obtain ⟨q, rfl⟩ := hdiv; rw [Nat.mul_div_cancel_left q k.pos]; rcases q with _ | _ | q
          · exact absurd rfl hN0
          · exact absurd (mul_one _) hNk
          · omega
        rw [lyndonAntiH_coeff_of_two_le hq2,
          DirectSum.of_eq_same (β := fun i ↦ stableSymmetricSubmodule ℂ i),
          ← DirectSum.lof_eq_of ℂ, map_zero, map_zero, DirectSum.zero_apply]
      · rfl

private theorem plethysmCompletedBoth_antipodeTotalH_totalLyndon (u : SymmetricFunction ℂ) :
    plethysmCompletedBoth ℂ (plethysmCompleted ℂ u (antipodeCompleted ℂ (totalH ℂ)))
        (totalLyndon ℂ) totalLyndon_coeff_zero =
      plethysmCompleted ℂ u lyndonAntiH := by
  refine DFunLike.congr_fun (algHom_ext_psum
    (f := plethysmLyndonHom.comp (plethysmCompletedHom ℂ (antipodeCompleted ℂ (totalH ℂ))))
    (g := plethysmCompletedHom ℂ lyndonAntiH) fun k ↦ ?_) u
  refine completedSymmetricFunction_ext fun N ↦ ?_
  rw [AlgHom.comp_apply, plethysmCompletedHom_apply, plethysmCompletedHom_apply]
  change (plethysmCompletedBoth ℂ (plethysmCompleted ℂ (sPsum k.ne_zero)
    (antipodeCompleted ℂ (totalH ℂ))) (totalLyndon ℂ) totalLyndon_coeff_zero).coeff N =
    (plethysmCompleted ℂ (sPsum k.ne_zero) lyndonAntiH).coeff N
  rw [plethysmCompleted_of_stablePsum, plethysmCompleted_of_stablePsum, adamsOpCompleted_coeff,
    lyndonAntiH, ← plethysmCompleted_completedTrunc_totalLyndon_coeff _ le_rfl,
    ← plethysmCompleted_completedTrunc_totalLyndon_coeff _ le_rfl]
  set q := N / (k : ℕ)
  have htrunc_adams : completedTrunc ℂ N (adamsOpCompleted ℂ k (antipodeCompleted ℂ (totalH ℂ))) =
      adamsOp ℂ k (completedTrunc ℂ q (antipodeCompleted ℂ (totalH ℂ))) := by
    refine DirectSum.ext fun m ↦ ?_; rw [adamsOp_apply_degree]; by_cases hmN : m ≤ N
    · rw [completedTrunc_apply_of_le _ hmN, adamsOpCompleted_coeff]; split_ifs with hdiv
      · rw [completedTrunc_apply_of_le _ (Nat.div_le_div_right hmN)]
      · rw [adamsOp_of, DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hdiv ⟨m / (k : ℕ), h⟩)]
    · rw [completedTrunc_apply_of_lt _ (not_le.mp hmN)]; split_ifs with hdiv
      · obtain ⟨r, rfl⟩ := hdiv; rw [Nat.mul_div_cancel_left r k.pos, completedTrunc_apply_of_lt _
          (by have h1 : N < (k : ℕ) * r := not_le.mp hmN; by_contra hle; push Not at hle
              dsimp only [q] at hle; have := Nat.mul_le_mul_left (k : ℕ) hle
              have := Nat.mul_div_le N (k : ℕ); omega),
          ← DirectSum.lof_eq_of ℂ, map_zero, map_zero, DirectSum.zero_apply]
      · rfl
  rw [htrunc_adams, ← plethysm_of_stablePsum k,
    plethysmCompleted_coeff_eq_trunc _ _ le_rfl, plethysm_assoc, plethysm_of_stablePsum k,
    adamsOp_apply_degree]
  split_ifs with hdiv
  · dsimp only [q]
    rw [← plethysmCompleted_coeff_eq_trunc _ (totalLyndon ℂ) (Nat.div_le_self N (k : ℕ))]
  · rw [adamsOp_of, DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hdiv ⟨q, h⟩)]

private theorem shapePartition_eq_indiscrete_of_colLen_le_one {Y : YoungDiagram}
    (h : Y.colLen 0 ≤ 1) : shapePartition Y = _root_.Nat.Partition.indiscrete Y.card := by
  rcases eq_or_ne Y.card 0 with h0 | hne
  · have hsub : Subsingleton Y.card.Partition := by rw [h0]; infer_instance
    exact @Subsingleton.elim _ hsub _ _
  · have hcol1 : Y.colLen 0 = 1 := le_antisymm h (Nat.pos_of_ne_zero fun hc0 ↦ hne (by
      by_contra hcard; obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
      have hi : i < Y.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
      have := Y.colLen_anti 0 j (Nat.zero_le j); omega))
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (Y.length_rowLens.trans hcol1)
    have hsum : a = Y.card := by
      have := (shapePartition Y).parts_sum; rw [shapePartition_parts, ha] at this; simpa using this
    exact Nat.Partition.ext (by
      rw [shapePartition_parts, ha, hsum, _root_.Nat.Partition.indiscrete_parts hne]; rfl)

private theorem kroneckerCounit_of_stableSchur_shapePartition (Y : YoungDiagram) :
    kroneckerCounit ℂ (sfOf Y.card (stableSchur ℂ (shapePartition Y))) =
      if Y.colLen 0 ≤ 1 then 1 else 0 := by
  split_ifs with h
  · rw [shapePartition_eq_indiscrete_of_colLen_le_one h, ← stableHsymm_eq_stableSchur_indiscrete,
      kroneckerCounit_of_stableHsymm]
  · rw [kroneckerCounit_def, AlgHom.comp_apply, specialization_of,
      coe_stableSymmetricProj_stableSchur, schurPoly_eq_zero_of_card_lt (shapePartition Y) (by
        rw [Fintype.card_fin, shapePartition_parts, Multiset.coe_card,
          YoungDiagram.length_rowLens]; omega), map_zero]

private theorem sum_filter_eq_single_ite {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (a : α) (f : α → ℂ) (hf : ∀ b, b ≠ a → f b = 0) :
    (∑ b ∈ Finset.univ with P b, f b) = if P a then f a else 0 := by
  by_cases hPa : P a
  · rw [ite_eq_left hPa, Finset.sum_eq_single a (fun b _ hne ↦ hf b hne)
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hPa⟩) hnot)]
  · rw [ite_eq_right hPa]; refine Finset.sum_eq_zero fun b hb ↦ ?_
    obtain rfl | hne := eq_or_ne b a
    · exact absurd (Finset.mem_filter.mp hb).2 hPa
    · exact hf b hne

private theorem colLen_le_card (Y : YoungDiagram) (j : ℕ) : Y.colLen j ≤ Y.card := by
  rw [Y.colLen_eq_card]
  exact Finset.card_le_card fun c hc ↦ (Y.mem_cells c).mpr ((Y.mem_col_iff).mp hc).1

private noncomputable def topStripDiagram (s : ℕ) : YoungDiagram :=
  ofPartition (_root_.Nat.Partition.indiscrete s)

private theorem card_topStripDiagram (s : ℕ) : (topStripDiagram s).card = s := card_ofPartition _

private theorem colLen_zero_topStripDiagram_le_one (s : ℕ) : (topStripDiagram s).colLen 0 ≤ 1 :=
  YoungDiagram.colLen_ofPartition_indiscrete_le_one s

private theorem rowLen_zero_topStripDiagram (s : ℕ) : (topStripDiagram s).rowLen 0 = s := by
  rcases eq_or_ne s 0 with rfl | hs
  · have hle := rowLen_le_card (topStripDiagram 0) 0; rw [card_topStripDiagram] at hle; omega
  · rw [topStripDiagram, YoungDiagram.rowLen_ofPartition,
      _root_.Nat.Partition.indiscrete_parts hs, Multiset.sort_singleton]; rfl

private theorem topStripDiagram_mem_subdiagrams_of_le {Y : YoungDiagram} {s : ℕ}
    (hs : s ≤ Y.rowLen 0) : topStripDiagram s ∈ Y.subdiagrams := by
  rw [YoungDiagram.mem_subdiagrams]; rintro ⟨i, j⟩ hij
  have hi : i < (topStripDiagram s).colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.up_left_mem _ le_rfl (Nat.zero_le j) hij)
  have hcol := colLen_zero_topStripDiagram_le_one s
  have hi0 : i = 0 := by omega
  subst hi0
  have hj : j < (topStripDiagram s).rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hij
  rw [rowLen_zero_topStripDiagram] at hj
  exact YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hj hs)

private theorem eq_topStripDiagram_of_colLen_le_one {Y : YoungDiagram} (h : Y.colLen 0 ≤ 1) :
    Y = topStripDiagram Y.card := by
  rw [topStripDiagram, ← shapePartition_eq_indiscrete_of_colLen_le_one h,
    ofPartition_shapePartition]

private theorem sub_card_le_rowLen_zero_of_interlacedBy {n r : ℕ} (kap : n.Partition)
    (ν : r.Partition) (hint : (ofPartition kap).InterlacedBy (ofPartition ν)) :
    n - r ≤ (ofPartition kap).rowLen 0 := by
  have hle : dropTopRow (ofPartition kap) ≤ ofPartition ν := by
    rintro ⟨i, j⟩ hij; rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_dropTopRow] at hij
    exact YoungDiagram.mem_iff_lt_rowLen.mpr
      (lt_of_lt_of_le hij (YoungDiagram.interlacedBy_iff.mp hint i).1)
  have hcard : (dropTopRow (ofPartition kap)).card ≤ r := by
    simpa [card_ofPartition] using Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
  have hsum := card_dropTopRow_add_rowLen_zero (ofPartition kap); rw [card_ofPartition] at hsum
  omega

private theorem sum_subdiagrams_interlaced_verticalStrip {d n : ℕ} (hn : 2 * d ≤ n)
    (lam : d.Partition) (kap : n.Partition) (hlam : CanPrependRow (ofPartition lam) n) :
    (∑ mu ∈ (ofPartition kap).subdiagrams, if mu.colLen 0 ≤ 1 ∧ n - mu.card ≤ d then
        (-1 : ℂ) ^ (n - mu.card) * ∑ ν : (n - mu.card).Partition,
          if (ofPartition kap).InterlacedBy (ofPartition ν) ∧
              (ofPartition lam).IsVerticalStrip (ofPartition ν) then 1 else 0
      else 0) =
    if kap = prependRowPartition (ofPartition lam) n hlam then (-1 : ℂ) ^ d else 0 := by classical
  let ilVs {r : ℕ} (ν : r.Partition) : Prop :=
    (ofPartition kap).InterlacedBy (ofPartition ν) ∧
      (ofPartition lam).IsVerticalStrip (ofPartition ν)
  have hmu_to_r : (∑ mu ∈ (ofPartition kap).subdiagrams, if mu.colLen 0 ≤ 1 ∧ n - mu.card ≤ d then
      (-1 : ℂ) ^ (n - mu.card) * ∑ ν : (n - mu.card).Partition, if ilVs ν then 1 else 0 else 0) =
      ∑ r ∈ Finset.range (d + 1), (-1 : ℂ) ^ r * ∑ ν : r.Partition, if ilVs ν then 1 else 0 := by
    rw [← Finset.sum_filter]
    let B := (Finset.range (d + 1)).filter fun r ↦ n - r ≤ (ofPartition kap).rowLen 0
    have hB : (∑ r ∈ B, (-1 : ℂ) ^ r * ∑ ν : r.Partition, if ilVs ν then 1 else 0) =
        ∑ r ∈ Finset.range (d + 1), (-1 : ℂ) ^ r * ∑ ν : r.Partition, if ilVs ν then 1 else 0 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
      have hgt : (ofPartition kap).rowLen 0 < n - r := by
        by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hr, not_lt.mp hle⟩)
      have hzero : (∑ ν : r.Partition, if ilVs ν then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun ν _ ↦ ite_eq_right fun h ↦
          not_le.mpr hgt (sub_card_le_rowLen_zero_of_interlacedBy kap ν h.1)
      rw [hzero, mul_zero]
    rw [← hB]; refine Finset.sum_bij (fun mu _ ↦ n - mu.card)
      (fun mu hmu ↦ by
        obtain ⟨hsub, hcol, hrd⟩ := Finset.mem_filter.mp hmu
        have hmucard : mu.card ≤ n := card_ofPartition kap ▸ Finset.card_le_card
          (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hsub))
        have hle0 : mu.card ≤ (ofPartition kap).rowLen 0 := by
          have hsub0 := YoungDiagram.mem_subdiagrams.mp hsub
          rw [eq_topStripDiagram_of_colLen_le_one hcol] at hsub0; by_cases hc0 : mu.card = 0
          · omega
          · have hmem : (0, mu.card - 1) ∈ ofPartition kap := hsub0 (by
              rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_zero_topStripDiagram]
              exact Nat.sub_lt (Nat.pos_of_ne_zero hc0) one_pos)
            have hlt : mu.card - 1 < (ofPartition kap).rowLen 0 :=
              YoungDiagram.mem_iff_lt_rowLen.mp hmem
            omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrd),
          by rw [Nat.sub_sub_self hmucard]; exact hle0⟩)
      (fun mu₁ hmu₁ mu₂ hmu₂ heq ↦ by
        obtain ⟨hsub₁, hcol₁, _⟩ := Finset.mem_filter.mp hmu₁
        obtain ⟨hsub₂, hcol₂, _⟩ := Finset.mem_filter.mp hmu₂
        have hc₁ : mu₁.card ≤ n := card_ofPartition kap ▸ Finset.card_le_card
          (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hsub₁))
        have hc₂ : mu₂.card ≤ n := card_ofPartition kap ▸ Finset.card_le_card
          (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hsub₂))
        have hcard_eq : mu₁.card = mu₂.card := by omega
        rw [eq_topStripDiagram_of_colLen_le_one hcol₁,
          eq_topStripDiagram_of_colLen_le_one hcol₂, hcard_eq])
      (fun r hr ↦ by
        obtain ⟨hrd, hle0⟩ := Finset.mem_filter.mp hr
        have hrd' : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrd)
        refine ⟨topStripDiagram (n - r), Finset.mem_filter.mpr
          ⟨topStripDiagram_mem_subdiagrams_of_le hle0, colLen_zero_topStripDiagram_le_one _,
            by rw [card_topStripDiagram, Nat.sub_sub_self (by omega)]; exact hrd'⟩, ?_⟩
        rw [card_topStripDiagram, Nat.sub_sub_self (by omega)]) fun _ _ ↦ rfl
  rw [hmu_to_r]; let valid (x : Σ r : Finset.range (d + 1), r.1.Partition) : Prop := ilVs x.2
  have hsig : (∑ r ∈ Finset.range (d + 1), (-1 : ℂ) ^ r * ∑ ν : r.Partition,
      if ilVs ν then 1 else 0) = ∑ x ∈ Finset.univ with valid x, (-1 : ℂ) ^ (x.1 : ℕ) := by
    rw [← Finset.sum_attach (Finset.range (d + 1))]; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (Finset.range (d + 1)).attach
      (fun r ↦ (Finset.univ : Finset r.1.Partition))
      fun x ↦ (-1 : ℂ) ^ (x.1 : ℕ) * if valid x then 1 else 0]
    simp only [Finset.sum_filter, mul_ite, mul_one, mul_zero]; rfl
  rw [hsig]; by_cases hkap : kap = prependRowPartition (ofPartition lam) n hlam
  · rw [ite_eq_left hkap]
    let x₀ : Σ r : Finset.range (d + 1), r.1.Partition :=
      ⟨⟨d, Finset.mem_range.mpr (Nat.lt_succ_self d)⟩, lam⟩
    have hx₀ : valid x₀ := by
      refine ⟨YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_,
        YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ ⟨le_rfl, Nat.le_succ _⟩⟩
      rw [hkap, ofPartition_prependRowPartition, rowLen_succ_prependRow]; refine ⟨le_rfl, ?_⟩
      cases i with
      | zero =>
        change (ofPartition lam).rowLen 0 ≤ (prependRow (ofPartition lam) n hlam).rowLen 0
        rw [rowLen_zero_prependRow, card_ofPartition]
        have hle_lam : (ofPartition lam).rowLen 0 ≤ d := by
          simpa [card_ofPartition] using rowLen_le_card (ofPartition lam) 0
        omega
      | succ j =>
        rw [rowLen_succ_prependRow]; exact (ofPartition lam).rowLen_anti j _ (Nat.le_succ j)
    rw [Finset.sum_eq_single x₀]
    · intro x hx hne; obtain ⟨hint, hvs⟩ := (Finset.mem_filter.mp hx).2
      have hdiag : ofPartition x.2 = ofPartition lam :=
        YoungDiagram.rowLen_injective (funext fun i ↦ by
          have h1 := (YoungDiagram.interlacedBy_iff.mp hint i).1
          have h2 := (YoungDiagram.isVerticalStrip_iff.mp hvs i).1
          rw [hkap, ofPartition_prependRowPartition, rowLen_succ_prependRow] at h1; omega)
      have hr_eq : (x.1 : ℕ) = d := by
        simpa [card_ofPartition] using congrArg YoungDiagram.card hdiag
      exfalso; apply hne; rcases x with ⟨⟨r, hr⟩, ν⟩; dsimp at hr_eq; subst hr_eq
      have hν : ν = lam := YoungDiagram.ofPartition_injective hdiag; subst hν; rfl
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩) hnot
  · rw [ite_eq_right hkap]; by_cases hsub_lam : dropTopRow (ofPartition kap) ≤ ofPartition lam
    · have hne_drop : dropTopRow (ofPartition kap) ≠ ofPartition lam := fun heq ↦
        hkap (YoungDiagram.ofPartition_injective (by
          rw [ofPartition_prependRowPartition]
          have hprep : prependRow (ofPartition lam) n hlam = ofPartition kap := by
            refine Eq.trans (YoungDiagram.rowLen_injective (funext fun k ↦ ?_))
              (prependRow_dropTopRow (ofPartition kap))
            cases k with
            | zero => simp [rowLen_zero_prependRow, ← heq]
            | succ i => simp [rowLen_succ_prependRow, ← heq]
          exact hprep.symm))
      have hex_i : ∃ i ∈ Finset.range (d + 1),
          (ofPartition kap).rowLen (i + 1) < (ofPartition lam).rowLen i := by
        by_contra hall; push Not at hall; apply hne_drop
        refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_); rw [rowLen_dropTopRow]
        have hle1 : (ofPartition kap).rowLen (i + 1) ≤ (ofPartition lam).rowLen i := by
          by_cases h0 : (ofPartition kap).rowLen (i + 1) = 0
          · omega
          · have hmem : (i, (ofPartition kap).rowLen (i + 1) - 1) ∈ dropTopRow (ofPartition kap) :=
              by rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_dropTopRow]; omega
            have := YoungDiagram.mem_iff_lt_rowLen.mp (hsub_lam hmem); omega
        by_cases hid : i < d + 1
        · exact le_antisymm hle1 (hall i (Finset.mem_range.mpr hid))
        · have hcol : (ofPartition lam).colLen 0 ≤ i := by
            have := colLen_le_card (ofPartition lam) 0; rw [card_ofPartition] at this; omega
          rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hcol] at hle1 ⊢; omega
      let P := (Finset.range (d + 1)).filter fun i ↦
        (ofPartition kap).rowLen (i + 1) < (ofPartition lam).rowLen i
      have hP : P.Nonempty := by
        obtain ⟨i, hi, hlt⟩ := hex_i; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
      let c := P.sup' hP fun i ↦ (ofPartition lam).rowLen i
      have hc_pos : 1 ≤ c := by
        obtain ⟨i₁, hi₁⟩ := hP; have hlt := (Finset.mem_filter.mp hi₁).2
        have hle := Finset.le_sup' (fun i ↦ (ofPartition lam).rowLen i) hi₁; omega
      let Q := P.filter fun i ↦ (ofPartition lam).rowLen i = c
      have hQ : Q.Nonempty := by
        obtain ⟨i₁, hi₁, hEq⟩ := Finset.exists_mem_eq_sup' hP fun i ↦ (ofPartition lam).rowLen i
        exact ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, hEq.symm⟩⟩
      let i₀ := Q.min' hQ; have hi₀_Q : i₀ ∈ Q := Finset.min'_mem Q hQ
      have hi₀_P : i₀ ∈ P := (Finset.mem_filter.mp hi₀_Q).1
      have hi₀_d : i₀ < d + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_P).1
      have hi₀_kap : (ofPartition kap).rowLen (i₀ + 1) < c := by
        rw [← (Finset.mem_filter.mp hi₀_Q).2]; exact (Finset.mem_filter.mp hi₀_P).2
      have hi₀_lam : (ofPartition lam).rowLen i₀ = c := (Finset.mem_filter.mp hi₀_Q).2
      have hprev_kap : ∀ j < i₀, c ≤ (ofPartition kap).rowLen (j + 1) := fun j hj ↦ by
        have hlam_ge : c ≤ (ofPartition lam).rowLen j :=
          hi₀_lam ▸ (ofPartition lam).rowLen_anti j i₀ hj.le
        have hj_notP : j ∉ P := fun hjP ↦ by
          have hj_le_c := Finset.le_sup' (fun i ↦ (ofPartition lam).rowLen i) hjP
          exact not_lt.mpr (Finset.min'_le Q j
            (Finset.mem_filter.mpr ⟨hjP, le_antisymm hj_le_c hlam_ge⟩)) hj
        by_contra hlt; exact hj_notP (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), lt_of_lt_of_le (not_le.mp hlt) hlam_ge⟩)
      let toggleFun (x : Σ r : Finset.range (d + 1), r.1.Partition) :
          Fin (max (x.1.1 + 1) (i₀ + 1)) → ℕ := fun j ↦
        if (j : ℕ) = i₀ then if (ofPartition x.2).rowLen i₀ = c then c - 1 else c
        else (ofPartition x.2).rowLen j
      have toggleFun_anti : ∀ {x}, valid x → Antitone (toggleFun x) := fun {x} hx j₁ j₂ hj ↦ by
        have hval_x : (ofPartition x.2).rowLen i₀ = c ∨ (ofPartition x.2).rowLen i₀ = c - 1 := by
          have hvs := YoungDiagram.isVerticalStrip_iff.mp hx.2 i₀; rw [hi₀_lam] at hvs; omega
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact le_rfl
        · have hlt' : (j₁ : ℕ) < (j₂ : ℕ) := hlt; dsimp only [toggleFun]
          by_cases h1 : (j₁ : ℕ) = i₀
          · have h2 : (j₂ : ℕ) ≠ i₀ := by omega
            rw [ite_eq_left h1, ite_eq_right h2]
            have hnext := (YoungDiagram.interlacedBy_iff.mp hx.1 i₀).1
            have hanti := (ofPartition x.2).rowLen_anti (i₀ + 1) (j₂ : ℕ) (by omega)
            have hkap_i := (YoungDiagram.interlacedBy_iff.mp hx.1 (j₂ : ℕ)).2
            have hle_j2 : (ofPartition x.2).rowLen (j₂ : ℕ) ≤ (ofPartition kap).rowLen (i₀ + 1) :=
              hanti.trans (YoungDiagram.interlacedBy_iff.mp hx.1 (i₀ + 1)).2
            split_ifs <;> omega
          · rw [ite_eq_right h1]; by_cases h2 : (j₂ : ℕ) = i₀
            · rw [ite_eq_left h2]
              obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₀ ≠ 0)
              have hanti := (ofPartition x.2).rowLen_anti (j₁ : ℕ) j' (by omega)
              have hprev := (YoungDiagram.interlacedBy_iff.mp hx.1 j').1
              have hkap_ge := hprev_kap j' (by omega); split_ifs <;> omega
            · rw [ite_eq_right h2]
              exact (ofPartition x.2).rowLen_anti (j₁ : ℕ) (j₂ : ℕ) hlt'.le
      have rowLen_toggleFun : ∀ {x} (hx : valid x) (k : ℕ),
          (YoungDiagram.ofRowLensFin (toggleFun x) (toggleFun_anti hx)).rowLen k =
            if k = i₀ then if (ofPartition x.2).rowLen i₀ = c then c - 1 else c
            else (ofPartition x.2).rowLen k :=
        fun {x} hx k ↦ by
          by_cases hkM : k < max (x.1.1 + 1) (i₀ + 1)
          · simpa [toggleFun] using
              YoungDiagram.rowLen_ofRowLensFin (toggleFun x) (toggleFun_anti hx) ⟨k, hkM⟩
          · have hk_ne : k ≠ i₀ := by omega
            have hcol : (ofPartition x.2).colLen 0 ≤ k := by
              have := colLen_le_card (ofPartition x.2) 0; rw [card_ofPartition] at this; omega
            rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (toggleFun x) _ (not_lt.mp hkM),
              ite_eq_right hk_ne, YoungDiagram.rowLen_eq_zero_of_colLen_le hcol]
      let toggle (x : Σ r : Finset.range (d + 1), r.1.Partition) :
          Σ r : Finset.range (d + 1), r.1.Partition := if hx : valid x then
          let Y' := YoungDiagram.ofRowLensFin (toggleFun x) (toggleFun_anti hx)
          have hY'_sub : Y' ≤ ofPartition lam := fun cell hcell ↦ by
            rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_toggleFun hx] at hcell
            rw [YoungDiagram.mem_iff_lt_rowLen]
            have hvs_c := (YoungDiagram.isVerticalStrip_iff.mp hx.2 cell.1).1
            by_cases hki : cell.1 = i₀
            · rw [ite_eq_left hki] at hcell; rw [hki, hi₀_lam]; split_ifs at hcell <;> omega
            · rw [ite_eq_right hki] at hcell; omega
          have hr'_le : Y'.card ≤ d := by
            have hle := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hY'_sub)
            change Y'.card ≤ (ofPartition lam).card at hle; rwa [card_ofPartition] at hle
          ⟨⟨Y'.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hr'_le)⟩, shapePartition Y'⟩
        else x
      have htoggle_row : ∀ {x} (hx : valid x) (k : ℕ),
          (ofPartition (toggle x).2).rowLen k =
            if k = i₀ then if (ofPartition x.2).rowLen i₀ = c then c - 1 else c
            else (ofPartition x.2).rowLen k := fun {x} hx k ↦ by
        dsimp only [toggle]; rw [dite_eq_left hx, ofPartition_shapePartition, rowLen_toggleFun hx]
      have htoggle_spec : ∀ x ∈ Finset.univ.filter valid,
          ∃ (hmem : toggle x ∈ Finset.univ.filter valid), toggle x ≠ x ∧
            (-1 : ℂ) ^ ((toggle x).1 : ℕ) = -((-1 : ℂ) ^ (x.1 : ℕ)) ∧ toggle (toggle x) = x := by
        intro x hxS; have hx : valid x := (Finset.mem_filter.mp hxS).2
        have hval_i₀ : (ofPartition x.2).rowLen i₀ = c ∨ (ofPartition x.2).rowLen i₀ = c - 1 := by
          have hvs := YoungDiagram.isVerticalStrip_iff.mp hx.2 i₀; rw [hi₀_lam] at hvs; omega
        have htx_valid : valid (toggle x) := by
          refine ⟨YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_,
            YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ ?_⟩
          · rw [htoggle_row hx]
            have hkap_i := YoungDiagram.interlacedBy_iff.mp hx.1 i
            by_cases hi : i = i₀
            · subst hi; rw [ite_eq_left rfl]; refine ⟨by split_ifs <;> omega, ?_⟩
              rcases Nat.eq_zero_or_pos i₀ with hi₀0 | hi₀p
              · have hdrop : (dropTopRow (ofPartition kap)).card ≤ d := by
                  simpa [card_ofPartition] using
                    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hsub_lam)
                have hsum := card_dropTopRow_add_rowLen_zero (ofPartition kap)
                rw [card_ofPartition] at hsum; have hc_le_d : c ≤ d := by
                  rw [← hi₀_lam, hi₀0]; have := rowLen_le_card (ofPartition lam) 0
                  rw [card_ofPartition] at this; omega
                have hkap0 := hkap_i.2; rw [hi₀0] at hkap0 ⊢; split_ifs <;> omega
              · have hprev_k := hprev_kap (i₀ - 1) (Nat.sub_lt hi₀p one_pos)
                rw [Nat.sub_add_cancel (by omega : 1 ≤ i₀)] at hprev_k
                have hanti_kap := hkap_i.2; split_ifs <;> omega
            · rw [ite_eq_right hi]; exact hkap_i
          · rw [htoggle_row hx]; by_cases hi : i = i₀
            · subst hi; rw [ite_eq_left rfl]
              have hvs_i := YoungDiagram.isVerticalStrip_iff.mp hx.2 i₀
              rw [hi₀_lam] at hvs_i ⊢; split_ifs <;> omega
            · rw [ite_eq_right hi]; exact YoungDiagram.isVerticalStrip_iff.mp hx.2 i
        have hmem : toggle x ∈ Finset.univ.filter valid :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx_valid⟩
        have hne : toggle x ≠ x := fun heq ↦ by
          have h0 := congrArg
            (fun z : Σ r : Finset.range (d + 1), r.1.Partition ↦ (ofPartition z.2).rowLen i₀) heq
          rw [htoggle_row hx, ite_eq_left rfl] at h0
          split_ifs at h0 with hc
          · exact Nat.ne_of_lt (Nat.sub_lt hc_pos one_pos) (h0.trans hc)
          · exact hc h0.symm
        have hcard_rel : ((toggle x).1 : ℕ) + 1 = (x.1 : ℕ) ∨
            (x.1 : ℕ) + 1 = ((toggle x).1 : ℕ) := by
          let N := max (x.1.1 + 1) (max (((toggle x).1 : ℕ) + 1) (i₀ + 1))
          have hcol_x : (ofPartition x.2).colLen 0 ≤ N := by
            have := colLen_le_card (ofPartition x.2) 0; rw [card_ofPartition] at this; omega
          have hcol_tx : (ofPartition (toggle x).2).colLen 0 ≤ N := by
            have := colLen_le_card (ofPartition (toggle x).2) 0; rw [card_ofPartition] at this
            omega
          have hsum_x := YoungDiagram.card_eq_sum_range_rowLen (ofPartition x.2) hcol_x
          have hsum_tx := YoungDiagram.card_eq_sum_range_rowLen (ofPartition (toggle x).2) hcol_tx
          rw [card_ofPartition] at hsum_x hsum_tx
          have hi₀_N : i₀ ∈ Finset.range N := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hi₀_N] at hsum_x hsum_tx
          have herase : (∑ k ∈ (Finset.range N).erase i₀, (ofPartition (toggle x).2).rowLen k) =
              ∑ k ∈ (Finset.range N).erase i₀, (ofPartition x.2).rowLen k :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [htoggle_row hx, ite_eq_right (Finset.ne_of_mem_erase hk)]
          rw [htoggle_row hx, ite_eq_left rfl, herase] at hsum_tx
          split_ifs at hsum_tx with hc <;> omega
        have hsign : (-1 : ℂ) ^ ((toggle x).1 : ℕ) = -((-1 : ℂ) ^ (x.1 : ℕ)) := by
          rcases hcard_rel with h1 | h2
          · rw [← h1, pow_succ, mul_neg_one]; ring
          · rw [← h2, pow_succ, mul_neg_one]
        have hinv : toggle (toggle x) = x := by
          have hdiag2 : ofPartition (toggle (toggle x)).2 = ofPartition x.2 :=
            YoungDiagram.rowLen_injective (funext fun k ↦ by
              by_cases hk : k = i₀
              · subst hk; simp only [htoggle_row htx_valid, htoggle_row hx, ↓reduceIte]
                have hlt_c := Nat.ne_of_lt (Nat.sub_lt hc_pos one_pos)
                rcases hval_i₀ with hEq | hEq
                · rw [hEq, ite_eq_left rfl, ite_eq_right hlt_c]
                · rw [hEq, ite_eq_right hlt_c, ite_eq_left rfl]
              · simp only [htoggle_row htx_valid, htoggle_row hx, ite_eq_right hk])
          have hr2 : ((toggle (toggle x)).1 : ℕ) = (x.1 : ℕ) := by
            simpa [card_ofPartition] using congrArg YoungDiagram.card hdiag2
          rcases hy : toggle (toggle x) with ⟨⟨r₂, hr₂⟩, ν₂⟩
          rcases x with ⟨⟨r₁, hr₁⟩, ν₁⟩; rw [hy] at hr2 hdiag2; dsimp at hr2; subst hr2
          have hν2 : ν₂ = ν₁ := YoungDiagram.ofPartition_injective hdiag2; subst hν2; rfl
        exact ⟨hmem, hne, hsign, hinv⟩
      exact Finset.sum_involution (fun x _ ↦ toggle x)
        (fun x hx ↦ by obtain ⟨_, _, hsign, _⟩ := htoggle_spec x hx; rw [hsign, add_neg_cancel])
        (fun x hx _ ↦ (htoggle_spec x hx).2.1) (fun x hx ↦ (htoggle_spec x hx).1)
        fun x hx ↦ (htoggle_spec x hx).2.2.2
    · refine Finset.sum_eq_zero fun x hx ↦ ?_; exfalso; apply hsub_lam
      obtain ⟨hint, hvs⟩ := (Finset.mem_filter.mp hx).2; rintro ⟨i, j⟩ hij
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_dropTopRow] at hij
      rw [YoungDiagram.mem_iff_lt_rowLen]; have h1 := (YoungDiagram.interlacedBy_iff.mp hint i).1
      have h2 := (YoungDiagram.isVerticalStrip_iff.mp hvs i).1; omega

private theorem hallInnerCompleted_stableSchur_subOneIdHom {d n : ℕ} (hn : 2 * d ≤ n)
    (lam : d.Partition) (kap : n.Partition)
    (hlam : CanPrependRow (ofPartition lam) n :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega)) :
    hallInnerCompleted (sSchur ℂ lam.conjugate)
        (ofSymmetricFunction ℂ (subOneIdHom (sSchur ℂ kap)) * totalH ℂ) =
      if kap = prependRowPartition (ofPartition lam) n hlam then (-1 : ℂ) ^ d else 0 := by
  have hsub : subOneIdHom (sSchur ℂ kap) = ∑ mu ∈ (ofPartition kap).subdiagrams,
      if mu.colLen 0 ≤ 1 then antipodeAlgEquiv ℂ
        (sfOf ((ofPartition kap).card - mu.card) (stableSkewSchur ℂ mu (ofPartition kap)))
      else 0 := by
    rw [subOneIdHom, plethysmSub_def, plethysmAdd_of_stableSchur]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [AlgHom.comp_apply, kroneckerCounit_of_stableSchur_shapePartition]; split_ifs with h <;> simp
  have hterm : ∀ mu ∈ (ofPartition kap).subdiagrams, hallInnerCompleted (sSchur ℂ lam.conjugate)
        (ofSymmetricFunction ℂ (if mu.colLen 0 ≤ 1 then antipodeAlgEquiv ℂ
          (sfOf ((ofPartition kap).card - mu.card) (stableSkewSchur ℂ mu (ofPartition kap)))
          else 0) * totalH ℂ) =
      if mu.colLen 0 ≤ 1 ∧ n - mu.card ≤ d then (-1 : ℂ) ^ (n - mu.card) *
        ∑ ν : (n - mu.card).Partition, if (ofPartition kap).InterlacedBy (ofPartition ν) ∧
          (ofPartition lam).IsVerticalStrip (ofPartition ν) then 1 else 0 else 0 := by
    intro mu hmu; by_cases hcol : mu.colLen 0 ≤ 1
    · rw [ite_eq_left hcol]
      have hmucard : mu.card ≤ n := card_ofPartition kap ▸ Finset.card_le_card
        (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hmu))
      set r := n - mu.card
      have hr_eq : (ofPartition kap).card - mu.card = r := by rw [card_ofPartition]
      set w : stableSymmetricSubmodule ℂ r := hr_eq ▸ stableSkewSchur ℂ mu (ofPartition kap)
      have hof_eq : sfOf ((ofPartition kap).card - mu.card)
          (stableSkewSchur ℂ mu (ofPartition kap)) = sfOf r w := by
        refine DirectSum.ext fun k ↦ ?_; rcases eq_or_ne k r with rfl | hkr
        · rw [of_apply_eq_cast_submod hr_eq, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ hkr]
      rw [hof_eq, antipodeAlgEquiv_of, ← DirectSum.lof_eq_of ℂ, map_smul, DirectSum.lof_eq_of,
        smul_mul_assoc, hallInnerCompleted_smul_right, hallInnerCompleted_of]
      by_cases hrd : r ≤ d
      · rw [ite_eq_left ⟨hcol, hrd⟩]; congr 1
        have hd_eq : r + (d - r) = d := Nat.add_sub_of_le hrd
        have hcoeff_d : (ofSymmetricFunction ℂ (DirectSum.of _ r (stableOmega ℂ r w)) *
            totalH ℂ).coeff (r + (d - r)) =
            stableSymmetricMul ℂ r (d - r) (stableOmega ℂ r w) (stableHsymm ℂ (d - r)) := by
          refine stableSymmetricSubmodule_ext fun m ↦ Subtype.ext ?_
          rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
            coe_stableSymmetricProj_stableSymmetricMul, Finset.sum_eq_single (r, d - r)]
          · rw [ofSymmetricFunction_coeff ℂ, DirectSum.of_eq_same, totalH_coeff]
          · intro p hp hpne; have := Finset.mem_antidiagonal.mp hp
            rcases ne_or_eq p.1 r with h1 | hp1
            · rw [ofSymmetricFunction_coeff ℂ, DirectSum.of_eq_of_ne _ _ _ h1, map_zero,
                Submodule.coe_zero, zero_mul]
            · exact absurd (Prod.ext hp1 (by omega)) hpne
          · intro hnot
            exact absurd (Finset.mem_antidiagonal.mpr (rfl : r + (d - r) = r + (d - r))) hnot
        have hof_coeff_d : DirectSum.of _ d
            ((ofSymmetricFunction ℂ (DirectSum.of _ r (stableOmega ℂ r w)) *
              totalH ℂ).coeff d) =
            sfOf (r + (d - r)) (stableSymmetricMul ℂ r (d - r)
              (stableOmega ℂ r w) (stableHsymm ℂ (d - r))) :=
          directSum_of_eq_of_heq hd_eq _ _
            (by rw [← hd_eq, Nat.add_sub_cancel_left]; exact heq_of_eq hcoeff_d)
        rw [← hallInner_of_same]
        rw [hof_coeff_d, ← of_mul_of_stableSymmetric, ← SymmetricFunction.hallInner_omega,
          map_mul, omega_of_stableSchur, Nat.Partition.conjugate_conjugate,
          SymmetricFunction.omega_of, stableOmega_stableOmega, omega_of_stableHsymm]
        have hw_exp : sfOf r w = ∑ ν : r.Partition,
            (if (ofPartition kap).InterlacedBy (ofPartition ν) then (1 : ℂ) else 0) •
              sSchur ℂ ν := by
          conv_lhs =>
            rw [← (stableSchurBasis ℂ r).sum_repr w]; dsimp only [sfOf]
            rw [← DirectSum.lof_eq_of ℂ, map_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]; congr 1
          have hkap_eq : sfOf (ofPartition kap).card
              (stableSchur ℂ (shapePartition (ofPartition kap))) = sSchur ℂ kap :=
            SymmetricFunction.ext_specialization fun s ↦ by
              rw [specialization_of, specialization_of, coe_stableSymmetricProj_stableSchur,
                coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition,
                schurPoly_eq_rename, rename_diagramSchurPoly]
          dsimp only [sfOf] at hof_eq hkap_eq
          rw [stableSchur_repr_eq_hallInner ℂ w ν, ← hof_eq,
            hallInner_of_stableSkewSchur_left (YoungDiagram.mem_subdiagrams.mp hmu), hkap_eq,
            shapePartition_eq_indiscrete_of_colLen_le_one hcol,
            ← stableHsymm_eq_stableSchur_indiscrete, of_stableHsymm_mul_of_stableSchur, map_sum]
          have hsum_kap : ∀ {m : ℕ} (hm : m = n),
              (∑ kap' ∈ (Finset.univ : Finset m.Partition) with
                  (ofPartition kap').InterlacedBy (ofPartition ν),
                hallInner ℂ (sSchur ℂ kap) (sSchur ℂ kap')) =
              if (ofPartition kap).InterlacedBy (ofPartition ν) then 1 else 0 := by
            intro m hm; subst hm; rw [sum_filter_eq_single_ite _ kap _ fun kap' hne ↦ by
              rw [hallInner_of_same, stableHallInner_stableSchur, ite_eq_right hne.symm]]
            by_cases hint : (ofPartition kap).InterlacedBy (ofPartition ν)
            · rw [ite_eq_left hint, ite_eq_left hint, hallInner_of_same,
                stableHallInner_stableSchur, ite_eq_left rfl]
            · rw [ite_eq_right hint, ite_eq_right hint]
          exact hsum_kap (by omega)
        dsimp only [sfOf] at hw_exp
        rw [hw_exp, Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [smul_mul_assoc, map_smul, smul_eq_mul,
          show (sSchur ℂ ν * sfOf (d - r) (stableEsymm ℂ (d - r)) : SymmetricFunction ℂ) =
            sfOf (d - r) (stableEsymm ℂ (d - r)) * sSchur ℂ ν from mul_comm _ _,
          of_stableEsymm_mul_of_stableSchur, map_sum]
        have hsum_lam : ∀ {m : ℕ} (hm : m = d),
            (∑ lam' ∈ (Finset.univ : Finset m.Partition) with
                (ofPartition lam').IsVerticalStrip (ofPartition ν),
              hallInner ℂ (sSchur ℂ lam) (sSchur ℂ lam')) =
            if (ofPartition lam).IsVerticalStrip (ofPartition ν) then 1 else 0 := by
          intro m hm; subst hm; rw [sum_filter_eq_single_ite _ lam _ fun lam' hne ↦ by
            rw [hallInner_of_same, stableHallInner_stableSchur, ite_eq_right hne.symm]]
          by_cases hvs : (ofPartition lam).IsVerticalStrip (ofPartition ν)
          · rw [ite_eq_left hvs, ite_eq_left hvs, hallInner_of_same,
              stableHallInner_stableSchur, ite_eq_left rfl]
          · rw [ite_eq_right hvs, ite_eq_right hvs]
        rw [hsum_lam (Nat.add_sub_of_le hrd)]
        by_cases hint : (ofPartition kap).InterlacedBy (ofPartition ν)
        · rw [ite_eq_left hint, one_mul]
          by_cases hvs : (ofPartition lam).IsVerticalStrip (ofPartition ν)
          · rw [ite_eq_left hvs, ite_eq_left ⟨hint, hvs⟩]
          · rw [ite_eq_right hvs, ite_eq_right fun h ↦ hvs h.2]
        · rw [ite_eq_right hint, zero_mul, ite_eq_right fun h ↦ hint h.1]
      · rw [ite_eq_right fun h ↦ hrd h.2]
        have hcoeff0 : (ofSymmetricFunction ℂ (DirectSum.of _ r (stableOmega ℂ r w)) *
            totalH ℂ).coeff d = 0 := by
          refine stableSymmetricSubmodule_ext fun m ↦ Subtype.ext ?_
          rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff, map_zero,
            Submodule.coe_zero]
          refine Finset.sum_eq_zero fun p hp ↦ ?_; have := Finset.mem_antidiagonal.mp hp
          rw [ofSymmetricFunction_coeff ℂ, DirectSum.of_eq_of_ne _ _ _ (by omega), map_zero,
            Submodule.coe_zero, zero_mul]
        rw [hcoeff0, map_zero, mul_zero]
    · rw [ite_eq_right hcol, ite_eq_right fun h ↦ hcol h.1, map_zero,
        zero_mul, hallInnerCompleted_zero_right]
  rw [hsub, map_sum, Finset.sum_mul, hallInnerCompleted_sum_right, Finset.sum_congr rfl hterm]
  exact sum_subdiagrams_interlaced_verticalStrip hn lam kap hlam

/-- **Proposition 3.1(2)** (`kron_comult.tex` line 354): for any partition $\lambda \vdash d$,
$n \ge 2d$, and $g \in S_n$, evaluating the irreducible character symmetric function
$\tilde{s}_\lambda$ at the eigenvalues of $g$ equals $\chi^{\lambda[n]}(g)$. -/
theorem evalMultiset_permEigenvalues_stableCharSymm {d n : ℕ} (lam : d.Partition)
    (hn : 2 * d ≤ n) (g : Equiv.Perm (Fin n))
    (hlam : CanPrependRow (ofPartition lam) n :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega)) :
    evalMultiset (permEigenvalues g) (stableCharSymm ℂ lam) =
      (spechtChar (prependRowPartition (ofPartition lam) n hlam) g : ℂ) := by
  rw [stableCharSymm_eq_sum_range lam le_rfl, map_sum]
  have hsum_kap : (∑ m ∈ Finset.range (d + 1), evalMultiset (permEigenvalues g)
      (∑ mu : m.Partition, ((-1 : ℂ) ^ (d - m) * hallInnerCompleted (sSchur ℂ lam.conjugate)
        (plethysmCompleted ℂ (sSchur ℂ mu.conjugate) (totalLyndon ℂ) * totalH ℂ)) •
        sSchur ℂ mu)) = ∑ kap : n.Partition, ((-1 : ℂ) ^ d * hallInnerCompleted
      (sSchur ℂ lam.conjugate) (ofSymmetricFunction ℂ (subOneIdHom (sSchur ℂ kap)) * totalH ℂ)) *
      (spechtChar kap g : ℂ) := by
    simp only [map_sum, map_smul, smul_eq_mul, evalMultiset_permEigenvalues_stableSchur,
      Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul]; refine Finset.sum_congr rfl fun kap _ ↦ ?_; congr 1
    have htrunc_eq : completedTrunc ℂ d
        (plethysmCompleted ℂ (sSchur ℂ kap) (antipodeCompleted ℂ (totalH ℂ))) =
        ∑ m ∈ Finset.range (d + 1), ∑ mu : m.Partition, ((-1 : ℂ) ^ m *
          hallInnerCompleted (sSchur ℂ mu) (plethysmCompleted ℂ (sSchur ℂ kap) (totalH ℂ))) •
          sSchur ℂ mu.conjugate := by
      refine DirectSum.ext fun m ↦ ?_; simp_rw [DirectSum.sum_apply]; by_cases hmd : m ≤ d
      · rw [completedTrunc_apply_of_le _ hmd, Finset.sum_eq_single m
          (fun m' _ hm' ↦ Finset.sum_eq_zero fun mu _ ↦ by
            rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ hm'.symm, smul_zero])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmd)) hnot)]
        set z := (plethysmCompleted ℂ (sSchur ℂ kap) (antipodeCompleted ℂ (totalH ℂ))).coeff m
        let conjPerm : Equiv.Perm m.Partition :=
          { toFun := Nat.Partition.conjugate, invFun := Nat.Partition.conjugate,
            left_inv := Nat.Partition.conjugate_conjugate,
            right_inv := Nat.Partition.conjugate_conjugate }
        conv_lhs => rw [← (stableSchurBasis ℂ m).sum_repr z, ← Equiv.sum_comp conjPerm]
        simp only [DirectSum.smul_apply, DirectSum.of_eq_same, stableSchurBasis_apply]
        refine Finset.sum_congr rfl fun mu _ ↦ congrArg (· • stableSchur ℂ mu.conjugate) ?_
        change ((stableSchurBasis ℂ m).repr z) mu.conjugate = (-1 : ℂ) ^ m *
          hallInnerCompleted (DirectSum.of _ m (stableSchur ℂ mu))
            (plethysmCompleted ℂ (sSchur ℂ kap) (totalH ℂ))
        rw [stableSchur_repr_eq_hallInner ℂ z mu.conjugate, SymmetricFunction.hallInner_comm,
          hallInner_of_same, ← hallInnerCompleted_of,
          ← antipodeCompleted_plethysmCompleted,
          ← hallInnerCompleted_antipode, antipodeAlgEquiv_of, stableOmega_stableSchur,
          Nat.Partition.conjugate_conjugate, hallInnerCompleted_smul_left,
          antipodeCompleted_antipodeCompleted]
      · rw [completedTrunc_apply_of_lt _ (not_le.mp hmd)]
        exact (Finset.sum_eq_zero fun m' hm' ↦ Finset.sum_eq_zero fun mu _ ↦ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')
          rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]).symm
    have hcoeff_d : (plethysmCompletedBoth ℂ (plethysmCompleted ℂ (sSchur ℂ kap)
          (antipodeCompleted ℂ (totalH ℂ))) (totalLyndon ℂ) totalLyndon_coeff_zero *
        totalH ℂ).coeff d = (plethysmCompleted ℂ (completedTrunc ℂ d
          (plethysmCompleted ℂ (sSchur ℂ kap) (antipodeCompleted ℂ (totalH ℂ))))
        (totalLyndon ℂ) * totalH ℂ).coeff d :=
      completedSymmetricFunction_mul_coeff_eq fun p hp _ ↦ by
        have := Finset.mem_antidiagonal.mp hp
        rw [plethysmCompleted_completedTrunc_totalLyndon_coeff _ (by omega)]
    rw [← plethysmCompleted_lyndonAntiH, ← plethysmCompletedBoth_antipodeTotalH_totalLyndon,
      hallInnerCompleted_of, hcoeff_d, htrunc_eq]
    simp only [← plethysmCompletedHom_apply, map_sum, map_smul, Finset.sum_mul,
      CompletedSymmetricFunction.sum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [smul_mul_assoc, CompletedSymmetricFunction.smul_coeff, map_smul, smul_eq_mul,
      hallInnerCompleted_of, plethysmCompletedHom_apply,
      show (-1 : ℂ) ^ (d - m) = (-1 : ℂ) ^ d * (-1 : ℂ) ^ m by
        rw [← pow_add, show d + m = (d - m) + 2 * m by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, mul_one]]
    ring
  rw [hsum_kap, Finset.sum_eq_single (prependRowPartition (ofPartition lam) n hlam)]
  · rw [hallInnerCompleted_stableSchur_subOneIdHom hn lam _ hlam, ite_eq_left rfl,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro kap _ hne; rw [hallInnerCompleted_stableSchur_subOneIdHom hn lam kap hlam,
      ite_eq_right hne, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

end StableCharEigenvalueEvaluation


end Papers.arxiv_2112_01456
