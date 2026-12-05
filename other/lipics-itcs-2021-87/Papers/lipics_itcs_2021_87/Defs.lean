module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neta Dafni, Yuval Filmus, Noam Lifshitz,
   Nathan Lindzey, and Marc Vinyals, "Complexity Measures on the Symmetric Group and Beyond",
   lipics-itcs-2021-87, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.87. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Measures on the Symmetric Group

This file defines the nine complexity measures on the symmetric group `S_n = Equiv.Perm (Fin n)`
studied in "Complexity Measures on the Symmetric Group and Beyond":

1. Degree `permDegree` (`deg`), together with its equivalence to the junta span and to
   low-degree polynomials in the permutation matrix indicators;
2. Approximate degree `permApproxDegree` (`adeg_ε`);
3. Decision tree complexity `permDecisionTreeComplexity` (`D`), with both row queries `π(i)`
   and column queries `π⁻¹(j)`;
4. Certificate complexity `permCertificateComplexity` (`C`);
5. Unambiguous certificate complexity `permUnambiguousCertificateComplexity` (`UC`);
6. Sensitivity `permSensitivity` (`s`), defined via maximal pairwise disjoint families of
   sensitive transpositions;
7. Block sensitivity `permBlockSensitivity` (`bs`), defined via maximal pairwise disjoint
   families of sensitive blocks;
8. Fractional block sensitivity `permFractionalBlockSensitivity` (`fbs`);
9. Quantum query complexity `permQuantumQueryComplexity` (`Q_ε`), using reversible unitary
   oracles answering row and column queries on `S_n`.
-/

public section

namespace Papers.lipics_itcs_2021_87

open Finset

/-! ## Degree and low-degree functions on `S_n` -/

/-- The indicator monomial of a set `S` of row-column pairs on `Equiv.Perm (Fin n)`:
evaluates to `1` if `π i = j` for every `(i, j) ∈ S`, and `0` otherwise. -/
@[expose] def permMonomial (R : Type*) [CommRing R] {n : ℕ}
    (S : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : R :=
  if ∀ p ∈ S, π p.1 = p.2 then 1 else 0

/-- Evaluation formula for `permMonomial`. -/
theorem permMonomial_apply (R : Type*) [CommRing R] {n : ℕ}
    (S : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    permMonomial R S π = if ∀ p ∈ S, π p.1 = p.2 then 1 else 0 := rfl

/-- The `R`-submodule of functions on `Equiv.Perm (Fin n)` of degree at most `d`,
defined as the linear span of indicator monomials `permMonomial R S` with `|S| ≤ d`. -/
@[expose] def permLowDegree (R : Type*) [CommRing R] (n d : ℕ) :
    Submodule R (Equiv.Perm (Fin n) → R) :=
  Submodule.span R (permMonomial R '' {S : Finset (Fin n × Fin n) | S.card ≤ d})

/-- Span characterization of `permLowDegree`. -/
theorem permLowDegree_eq_span (R : Type*) [CommRing R] (n d : ℕ) :
    permLowDegree R n d =
      Submodule.span R (permMonomial R '' {S : Finset (Fin n × Fin n) | S.card ≤ d}) := rfl

/-- The permutation matrix indicator `X_{i,j}(π) = 1[π(i) = j]` in a commutative ring `R`. -/
@[expose] def permMatrix (R : Type*) [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : R :=
  if π p.1 = p.2 then 1 else 0

/-- Evaluation formula for `permMatrix`. -/
theorem permMatrix_apply (R : Type*) [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    permMatrix R π p = if π p.1 = p.2 then 1 else 0 := rfl

/-- A function `g : Equiv.Perm (Fin n) → R` is a `d`-junta if it depends only on the values
of `π` on a set `I` of at most `d` indices. -/
@[expose] def IsPermJunta {R : Type*} {n : ℕ} (d : ℕ) (g : Equiv.Perm (Fin n) → R) : Prop :=
  ∃ I : Finset (Fin n), I.card ≤ d ∧ ∀ π σ, (∀ i ∈ I, π i = σ i) → g π = g σ

/-- The `R`-submodule spanned by `d`-juntas on `Equiv.Perm (Fin n)`. -/
@[expose] def permJuntaSpan (R : Type*) [CommRing R] (n d : ℕ) :
    Submodule R (Equiv.Perm (Fin n) → R) :=
  Submodule.span R {g : Equiv.Perm (Fin n) → R | IsPermJunta d g}

/-- Evaluating a multivariate polynomial in the `n²` matrix variables at permutation matrices. -/
@[expose] def evalPermPoly (R : Type*) [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n × Fin n) R) (π : Equiv.Perm (Fin n)) : R :=
  MvPolynomial.eval (permMatrix R π) P

/-- The `R`-submodule of functions on `Equiv.Perm (Fin n)` represented by multivariate
polynomials of total degree at most `d` in the permutation matrix indicators. -/
@[expose] def permPolyLowDegree (R : Type*) [CommRing R] (n d : ℕ) :
    Submodule R (Equiv.Perm (Fin n) → R) :=
  Submodule.span R (evalPermPoly R '' {P : MvPolynomial (Fin n × Fin n) R | P.totalDegree ≤ d})

section LowDegreeBasics

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The empty monomial is the constant function `1`. -/
@[simp] theorem permMonomial_empty :
    permMonomial R (∅ : Finset (Fin n × Fin n)) = 1 := by
  funext π
  simp [permMonomial]

/-- A singleton monomial is the corresponding permutation matrix indicator. -/
theorem permMonomial_singleton (p : Fin n × Fin n) :
    permMonomial R {p} = fun π ↦ permMatrix R π p := by
  funext π
  simp [permMonomial, permMatrix]

/-- The product of two indicator monomials is the monomial of their union. -/
theorem permMonomial_mul (S T : Finset (Fin n × Fin n)) :
    permMonomial R S * permMonomial R T = permMonomial R (S ∪ T) := by
  funext π
  simp only [Pi.mul_apply, permMonomial]
  have hiff : (∀ p ∈ S ∪ T, π p.1 = p.2) ↔
      (∀ p ∈ S, π p.1 = p.2) ∧ (∀ p ∈ T, π p.1 = p.2) :=
    ⟨fun h ↦ ⟨fun p hp ↦ h p (mem_union_left T hp), fun p hp ↦ h p (mem_union_right S hp)⟩,
      fun ⟨h1, h2⟩ p hp ↦ (mem_union.mp hp).elim (h1 p) (h2 p)⟩
  by_cases h1 : ∀ p ∈ S, π p.1 = p.2
  · by_cases h2 : ∀ p ∈ T, π p.1 = p.2
    · simp only [hiff, eq_true h1, eq_true h2, and_self, ↓reduceIte, mul_one]
    · simp only [hiff, eq_true h1, eq_false h2, and_false, ↓reduceIte, mul_zero]
  · simp only [hiff, eq_false h1, false_and, ↓reduceIte, zero_mul]

/-- Any monomial of size at most `d` lies in `permLowDegree R n d`. -/
theorem permMonomial_mem_permLowDegree {S : Finset (Fin n × Fin n)} {d : ℕ} (hS : S.card ≤ d) :
    permMonomial R S ∈ permLowDegree R n d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- `permLowDegree` is monotone in the degree bound. -/
theorem permLowDegree_mono {d e : ℕ} (hde : d ≤ e) :
    permLowDegree R n d ≤ permLowDegree R n e :=
  Submodule.span_mono (Set.image_mono fun _ hS ↦ hS.trans hde)

/-- The constant function `1` has degree at most `d` for any `d`. -/
theorem one_mem_permLowDegree (d : ℕ) :
    (1 : Equiv.Perm (Fin n) → R) ∈ permLowDegree R n d :=
  permMonomial_empty (R := R) (n := n) ▸ permMonomial_mem_permLowDegree (Nat.zero_le d)

/-- Every constant function has degree at most `d` for any `d`. -/
theorem const_mem_permLowDegree (d : ℕ) (c : R) :
    (fun _ : Equiv.Perm (Fin n) ↦ c) ∈ permLowDegree R n d := by
  convert Submodule.smul_mem (permLowDegree R n d) c (one_mem_permLowDegree (R := R) d) using 1
  funext π
  simp

/-- The permutation matrix indicator `π ↦ permMatrix R π p` has degree at most `1`. -/
theorem permMatrix_mem_permLowDegree (p : Fin n × Fin n) :
    (fun π : Equiv.Perm (Fin n) ↦ permMatrix R π p) ∈ permLowDegree R n 1 := by
  rw [← permMonomial_singleton]
  exact permMonomial_mem_permLowDegree (by simp)

/-- Products of low-degree functions have degree bounded by the sum of their degrees. -/
theorem mul_mem_permLowDegree {f g : Equiv.Perm (Fin n) → R} {d e : ℕ}
    (hf : f ∈ permLowDegree R n d) (hg : g ∈ permLowDegree R n e) :
    f * g ∈ permLowDegree R n (d + e) := by
  induction hf using Submodule.span_induction with
  | mem f₀ hf₀ =>
    obtain ⟨S, hS, rfl⟩ := hf₀
    induction hg using Submodule.span_induction with
    | mem g₀ hg₀ =>
      obtain ⟨T, hT, rfl⟩ := hg₀
      rw [permMonomial_mul]
      exact permMonomial_mem_permLowDegree
        ((Finset.card_union_le S T).trans (Nat.add_le_add hS hT))
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c g₁ _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c ih
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c f₁ _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c ih

/-- A finite product of functions of degree at most `1` has degree at most the cardinality of
the index set. -/
theorem prod_mem_permLowDegree {ι : Type*} (s : Finset ι)
    {f : ι → Equiv.Perm (Fin n) → R} (hf : ∀ i ∈ s, f i ∈ permLowDegree R n 1) :
    (∏ i ∈ s, f i) ∈ permLowDegree R n s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_permLowDegree (R := R) (n := n) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm]
    exact mul_mem_permLowDegree (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Composing a monomial with right multiplication by `σ` yields another monomial of the same
cardinality. -/
theorem permMonomial_comp_mul_right (S : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    (fun π ↦ permMonomial R S (π * σ)) =
      permMonomial R (S.image fun p ↦ (σ p.1, p.2)) := by
  funext π
  simp only [permMonomial, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Equiv.Perm.mul_apply]
  rfl

/-- `permLowDegree` is invariant under right multiplication by any permutation `σ`. -/
theorem comp_mul_right_mem_permLowDegree {f : Equiv.Perm (Fin n) → R} {d : ℕ}
    (hf : f ∈ permLowDegree R n d) (σ : Equiv.Perm (Fin n)) :
    (fun π ↦ f (π * σ)) ∈ permLowDegree R n d := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    rw [permMonomial_comp_mul_right]
    exact permMonomial_mem_permLowDegree (Finset.card_image_le.trans hS)
  | zero => exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c g₁ _ ih => exact Submodule.smul_mem _ c ih

/-- Composing a monomial with left multiplication by `σ` yields another monomial of the same
cardinality. -/
theorem permMonomial_comp_mul_left (S : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    (fun π ↦ permMonomial R S (σ * π)) =
      permMonomial R (S.image fun p ↦ (p.1, σ.symm p.2)) := by
  funext π
  simp only [permMonomial, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Equiv.Perm.mul_apply]
  refine if_congr ?_ rfl rfl
  constructor <;> intro h p hp
  · rw [← h p hp, Equiv.symm_apply_apply]
  · rw [h p hp, Equiv.apply_symm_apply]

/-- `permLowDegree` is invariant under left multiplication by any permutation `σ`. -/
theorem comp_mul_left_mem_permLowDegree {f : Equiv.Perm (Fin n) → R} {d : ℕ}
    (hf : f ∈ permLowDegree R n d) (σ : Equiv.Perm (Fin n)) :
    (fun π ↦ f (σ * π)) ∈ permLowDegree R n d := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    rw [permMonomial_comp_mul_left]
    exact permMonomial_mem_permLowDegree (Finset.card_image_le.trans hS)
  | zero => exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c g₁ _ ih => exact Submodule.smul_mem _ c ih

/-- Every function on `Equiv.Perm (Fin n)` has degree at most `n - 1`. -/
theorem mem_permLowDegree_sub_one (f : Equiv.Perm (Fin n) → R) :
    f ∈ permLowDegree R n (n - 1) := by
  classical
  cases n with
  | zero =>
    have hconst : f = fun _ ↦ f 1 := by
      funext π
      exact congrArg f (Subsingleton.elim π 1)
    rw [hconst]
    exact const_mem_permLowDegree 0 (f 1)
  | succ m =>
    have hdecomp : f = ∑ σ : Equiv.Perm (Fin (m + 1)),
        f σ • permMonomial R ((Finset.univ.erase (0 : Fin (m + 1))).image fun i ↦ (i, σ i)) := by
      funext π
      rw [Finset.sum_apply, Finset.sum_eq_single π]
      · simp [permMonomial]
      · intro σ _ hσ
        simp only [Pi.smul_apply, smul_eq_mul, permMonomial, mem_image, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
        have hnot : ¬∀ i ∈ Finset.univ.erase (0 : Fin (m + 1)), π i = σ i := by
          intro hall
          apply hσ
          refine Equiv.ext fun i ↦ ?_
          by_cases hi : i = 0
          · subst hi
            by_contra hne
            obtain ⟨j, hj⟩ := σ.surjective (π 0)
            have hj0 : j ≠ 0 := fun h0 ↦ hne (by rw [← hj, h0])
            have hπj : π j = σ j := hall j (mem_erase.mpr ⟨hj0, mem_univ j⟩)
            exact hj0 (π.injective (hπj.trans hj))
          · exact (hall i (mem_erase.mpr ⟨hi, mem_univ i⟩)).symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
      · intro h; exact absurd (mem_univ π) h
    rw [hdecomp]
    refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ (f σ) ?_
    refine permMonomial_mem_permLowDegree ?_
    refine Finset.card_image_le.trans ?_
    simp

/-- Every `d`-junta lies in `permLowDegree R n d`. -/
theorem mem_permLowDegree_of_isPermJunta {d : ℕ} {g : Equiv.Perm (Fin n) → R}
    (hg : IsPermJunta d g) : g ∈ permLowDegree R n d := by
  classical
  obtain ⟨I, hI, hdep⟩ := hg
  have hdecomp : g = ∑ τ : I → Fin n,
      (if h : ∃ π : Equiv.Perm (Fin n), ∀ i : I, π i.1 = τ i
        then g h.choose
        else 0) • permMonomial R (I.attach.image fun i ↦ (i.1, τ i)) := by
    funext π
    rw [Finset.sum_apply]
    let τ₀ : I → Fin n := fun i ↦ π i.1
    rw [Finset.sum_eq_single τ₀]
    · have hex : ∃ σ : Equiv.Perm (Fin n), ∀ i : I, σ i.1 = τ₀ i := ⟨π, fun _ ↦ rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul, hex, ↓reduceDIte, permMonomial, mem_image,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have hcond : ∀ i ∈ I.attach, π i.1 = τ₀ i := fun _ _ ↦ rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), mul_one]
      exact (hdep hex.choose π fun i hi ↦ hex.choose_spec ⟨i, hi⟩).symm
    · intro τ _ hτ
      simp only [Pi.smul_apply, smul_eq_mul, permMonomial, mem_image, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
      have hnot : ¬∀ i ∈ I.attach, π i.1 = τ i := by
        intro hall
        apply hτ
        funext i
        exact (hall i (mem_attach I i)).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
    · intro h; exact absurd (mem_univ τ₀) h
  rw [hdecomp]
  refine Submodule.sum_mem _ fun τ _ ↦ Submodule.smul_mem _ _ ?_
  refine permMonomial_mem_permLowDegree ?_
  exact Finset.card_image_le.trans (by simpa using hI)

/-- Equivalence of degree definitions (1): the span of size-`≤ d` indicator monomials equals
the span of `d`-juntas on `Equiv.Perm (Fin n)`. -/
theorem permLowDegree_eq_permJuntaSpan (d : ℕ) :
    permLowDegree R n d = permJuntaSpan R n d := by
  apply le_antisymm
  · rw [permLowDegree, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨S.image Prod.fst, Finset.card_image_le.trans hS, fun π σ hπσ ↦ ?_⟩
    simp only [permMonomial]
    refine if_congr ?_ rfl rfl
    exact forall₂_congr fun p hp ↦ by rw [hπσ p.1 (mem_image_of_mem Prod.fst hp)]
  · rw [permJuntaSpan, Submodule.span_le]
    rintro g hg
    exact mem_permLowDegree_of_isPermJunta hg

/-- Every multivariate polynomial of total degree at most `d` evaluates on permutation matrices
to a function in `permLowDegree R n d`. -/
theorem evalPermPoly_mem_permLowDegree {P : MvPolynomial (Fin n × Fin n) R} {d : ℕ}
    (hP : P.totalDegree ≤ d) : evalPermPoly R P ∈ permLowDegree R n d := by
  classical
  have hsum : evalPermPoly R P =
      ∑ s ∈ P.support, P.coeff s • permMonomial R s.support := by
    funext π
    simp only [evalPermPoly, MvPolynomial.eval_eq', Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, permMonomial]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ s.support) fun p _ hp ↦ by
      have h0 : s p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [h0, pow_zero]]
    have hpow : ∏ p ∈ s.support, permMatrix R π p ^ s p =
        ∏ p ∈ s.support, if π p.1 = p.2 then (1 : R) else 0 := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpos : s p ≠ 0 := Finsupp.mem_support_iff.mp hp
      simp only [permMatrix]
      split_ifs <;> simp [hpos]
    rw [hpow, Finset.prod_boole]
    convert rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ (P.coeff s) ?_
  have hcard : s.support.card ≤ d := by
    have hle1 : s.support.card ≤ s.sum fun _ e ↦ e := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun p hp ↦
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    exact hle1.trans ((MvPolynomial.le_totalDegree hs).trans hP)
  exact permMonomial_mem_permLowDegree hcard

/-- Equivalence of degree definitions (2): the span of size-`≤ d` indicator monomials equals
the space of evaluations of multivariate polynomials of total degree at most `d` in the
permutation matrix indicators. -/
theorem permLowDegree_eq_permPolyLowDegree (d : ℕ) :
    permLowDegree R n d = permPolyLowDegree R n d := by
  classical
  apply le_antisymm
  · rw [permLowDegree, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    let P : MvPolynomial (Fin n × Fin n) R := ∏ p ∈ S, MvPolynomial.X p
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_finsetProd S _).trans ?_
      have h1 : ∀ p ∈ S,
          (MvPolynomial.X p : MvPolynomial (Fin n × Fin n) R).totalDegree ≤ 1 := fun p _ ↦
        (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      exact (Finset.sum_le_sum h1).trans (by simpa using hS)
    · funext π
      simp only [P, evalPermPoly, map_prod, MvPolynomial.eval_X, permMatrix, permMonomial]
      rw [Finset.prod_boole]
      convert rfl
  · rw [permPolyLowDegree, Submodule.span_le]
    rintro _ ⟨P, hP, rfl⟩
    exact evalPermPoly_mem_permLowDegree hP

end LowDegreeBasics

/-- Real and imaginary parts of a complex function in `permLowDegree ℂ n d` lie in
`permLowDegree ℝ n d`. -/
theorem re_im_mem_permLowDegree {n d : ℕ} {f : Equiv.Perm (Fin n) → ℂ}
    (hf : f ∈ permLowDegree ℂ n d) :
    (fun π ↦ (f π).re) ∈ permLowDegree ℝ n d ∧
      (fun π ↦ (f π).im) ∈ permLowDegree ℝ n d := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have hre : (fun π ↦ (permMonomial ℂ S π).re) = permMonomial ℝ S := by
      funext π; simp only [permMonomial]; split_ifs <;> simp
    have him : (fun π ↦ (permMonomial ℂ S π).im) = fun _ ↦ (0 : ℝ) := by
      funext π; simp only [permMonomial]; split_ifs <;> simp
    rw [hre, him]
    exact ⟨permMonomial_mem_permLowDegree hS, const_mem_permLowDegree d 0⟩
  | zero => exact ⟨const_mem_permLowDegree d 0, const_mem_permLowDegree d 0⟩
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    exact ⟨Submodule.add_mem _ ih₁.1 ih₂.1, Submodule.add_mem _ ih₁.2 ih₂.2⟩
  | smul c g _ ih =>
    have h1 : (fun π ↦ ((c • g) π).re) =
        c.re • (fun π ↦ (g π).re) - c.im • (fun π ↦ (g π).im) := by
      funext π; simp [Complex.mul_re]
    have h2 : (fun π ↦ ((c • g) π).im) =
        c.re • (fun π ↦ (g π).im) + c.im • (fun π ↦ (g π).re) := by
      funext π; simp [Complex.mul_im]
    rw [h1, h2]
    exact ⟨Submodule.sub_mem _ (Submodule.smul_mem _ c.re ih.1) (Submodule.smul_mem _ c.im ih.2),
      Submodule.add_mem _ (Submodule.smul_mem _ c.re ih.2) (Submodule.smul_mem _ c.im ih.1)⟩

/-- Measure 1: The degree `deg(f)` of a Boolean function `f : Equiv.Perm (Fin n) → Bool`. -/
@[expose] noncomputable def permDegree {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  sInf {d | (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) ∈ permLowDegree ℝ n d}

/-- `f` lies in `permLowDegree ℝ n (permDegree f)`. -/
theorem bitVal_mem_permLowDegree_permDegree {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) ∈ permLowDegree ℝ n (permDegree f) :=
  Nat.sInf_mem (s := {d | (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) ∈ permLowDegree ℝ n d})
    ⟨n - 1, mem_permLowDegree_sub_one _⟩

/-- `permDegree f ≤ d` iff `bitVal ℝ ∘ f ∈ permLowDegree ℝ n d`. -/
theorem permDegree_le_iff {n d : ℕ} {f : Equiv.Perm (Fin n) → Bool} :
    permDegree f ≤ d ↔ (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) ∈ permLowDegree ℝ n d :=
  ⟨fun h ↦ permLowDegree_mono h (bitVal_mem_permLowDegree_permDegree f), fun h ↦ Nat.sInf_le h⟩

/-- Every Boolean function on `S_n` has degree at most `n - 1`. -/
theorem permDegree_le_sub_one {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    permDegree f ≤ n - 1 :=
  permDegree_le_iff.mpr (mem_permLowDegree_sub_one _)

/-- Measure 2: The `ε`-approximate degree `adeg_ε(f)` of a Boolean function on `S_n`. -/
@[expose] noncomputable def permApproxDegree {n : ℕ} (ε : ℝ)
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  sInf {d | ∃ p ∈ permLowDegree ℝ n d,
    ∀ π, |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε}

/-- Existence of a real low-degree approximant attaining `permApproxDegree ε f` for `ε ≥ 0`. -/
theorem exists_mem_permLowDegree_permApproxDegree {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (f : Equiv.Perm (Fin n) → Bool) :
    ∃ p ∈ permLowDegree ℝ n (permApproxDegree ε f),
      ∀ π, |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε :=
  Nat.sInf_mem
    (s := {d | ∃ p ∈ permLowDegree ℝ n d, ∀ π, |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε})
    ⟨permDegree f, fun π ↦ Cslib.BitString.bitVal ℝ (f π),
      bitVal_mem_permLowDegree_permDegree f, fun π ↦ by simpa using hε⟩

/-- `permApproxDegree ε f ≤ d` whenever some `p ∈ permLowDegree ℝ n d` approximates `f`
within `ε`. -/
theorem permApproxDegree_le_of_exists {n d : ℕ} {ε : ℝ} {f : Equiv.Perm (Fin n) → Bool}
    {p : Equiv.Perm (Fin n) → ℝ} (hp : p ∈ permLowDegree ℝ n d)
    (hpf : ∀ π, |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε) :
    permApproxDegree ε f ≤ d :=
  Nat.sInf_le ⟨p, hp, hpf⟩

/-! ## Decision tree complexity on `S_n` -/

/-- A deterministic decision tree on `Equiv.Perm (Fin n)` with both row queries `π(i) = ?`
and column queries `π⁻¹(j) = ?`. -/
inductive PermDecisionTree (n : ℕ) (β : Type*) where
  /-- A leaf outputting a constant value. -/
  | leaf (val : β) : PermDecisionTree n β
  /-- A row query branching on the value of `π(i)`. -/
  | queryRow (i : Fin n) (children : Fin n → PermDecisionTree n β) : PermDecisionTree n β
  /-- A column query branching on the value of `π⁻¹(j)`. -/
  | queryCol (j : Fin n) (children : Fin n → PermDecisionTree n β) : PermDecisionTree n β

/-- Evaluation of a `PermDecisionTree` on a permutation `π`. -/
@[expose] def PermDecisionTree.eval {n : ℕ} {β : Type*} :
    PermDecisionTree n β → Equiv.Perm (Fin n) → β
  | .leaf b, _ => b
  | .queryRow i c, π => (c (π i)).eval π
  | .queryCol j c, π => (c (π.symm j)).eval π

/-- Evaluation of a leaf node. -/
@[simp] theorem PermDecisionTree.eval_leaf {n : ℕ} {β : Type*} (b : β)
    (π : Equiv.Perm (Fin n)) :
    (PermDecisionTree.leaf b).eval π = b := rfl

/-- Evaluation of a row-query node. -/
@[simp] theorem PermDecisionTree.eval_queryRow {n : ℕ} {β : Type*} (i : Fin n)
    (c : Fin n → PermDecisionTree n β) (π : Equiv.Perm (Fin n)) :
    (PermDecisionTree.queryRow i c).eval π = (c (π i)).eval π := rfl

/-- Evaluation of a column-query node. -/
@[simp] theorem PermDecisionTree.eval_queryCol {n : ℕ} {β : Type*} (j : Fin n)
    (c : Fin n → PermDecisionTree n β) (π : Equiv.Perm (Fin n)) :
    (PermDecisionTree.queryCol j c).eval π = (c (π.symm j)).eval π := rfl

/-- Depth (worst-case number of queries) of a `PermDecisionTree`. -/
@[expose] def PermDecisionTree.depth {n : ℕ} {β : Type*} : PermDecisionTree n β → ℕ
  | .leaf _ => 0
  | .queryRow _ c => 1 + Finset.univ.sup fun k ↦ (c k).depth
  | .queryCol _ c => 1 + Finset.univ.sup fun k ↦ (c k).depth

/-- Depth of a leaf node. -/
@[simp] theorem PermDecisionTree.depth_leaf {n : ℕ} {β : Type*} (b : β) :
    (PermDecisionTree.leaf (n := n) b).depth = 0 := rfl

/-- Depth of a row-query node. -/
@[simp] theorem PermDecisionTree.depth_queryRow {n : ℕ} {β : Type*} (i : Fin n)
    (c : Fin n → PermDecisionTree n β) :
    (PermDecisionTree.queryRow i c).depth = 1 + Finset.univ.sup fun k ↦ (c k).depth := rfl

/-- Depth of a column-query node. -/
@[simp] theorem PermDecisionTree.depth_queryCol {n : ℕ} {β : Type*} (j : Fin n)
    (c : Fin n → PermDecisionTree n β) :
    (PermDecisionTree.queryCol j c).depth = 1 + Finset.univ.sup fun k ↦ (c k).depth := rfl

/-- Build a decision tree querying rows `0, 1, …, k - 1` and evaluating `f` on the uniquely
determined permutation at the leaves. -/
private noncomputable def permTreeAux {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    (k : ℕ) → (Fin n → Option (Fin n)) → PermDecisionTree n Bool
  | 0, partialMap => by
    classical
    exact .leaf (if h : ∃ π : Equiv.Perm (Fin n), ∀ i, ∀ v, partialMap i = some v → π i = v
      then f h.choose else false)
  | k + 1, partialMap =>
    if hk : k < n then
      .queryRow ⟨k, hk⟩ fun v ↦
        permTreeAux f k (Function.update partialMap ⟨k, hk⟩ (some v))
    else
      permTreeAux f k partialMap

private theorem permTreeAux_depth_le {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) (k : ℕ)
    (partialMap : Fin n → Option (Fin n)) :
    (permTreeAux f k partialMap).depth ≤ k := by
  induction k generalizing partialMap with
  | zero => simp [permTreeAux]
  | succ k ih =>
    simp only [permTreeAux]
    split_ifs with hk
    · simp only [PermDecisionTree.depth]
      have hsup : (Finset.univ.sup fun v : Fin n ↦
          (permTreeAux f k (Function.update partialMap ⟨k, hk⟩ (some v))).depth) ≤ k :=
        Finset.sup_le fun v _ ↦ ih (Function.update partialMap ⟨k, hk⟩ (some v))
      omega
    · exact (ih _).trans (Nat.le_succ k)

private theorem permTreeAux_eval {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) (k : ℕ)
    (partialMap : Fin n → Option (Fin n)) (π : Equiv.Perm (Fin n))
    (hagree : ∀ i : Fin n, ∀ v, partialMap i = some v → π i = v)
    (hdom : ∀ i : Fin n, k ≤ i.val → partialMap i = some (π i)) :
    (permTreeAux f k partialMap).eval π = f π := by
  induction k generalizing partialMap with
  | zero =>
    simp only [permTreeAux, PermDecisionTree.eval]
    have hex : ∃ σ : Equiv.Perm (Fin n), ∀ i, ∀ v, partialMap i = some v → σ i = v :=
      ⟨π, hagree⟩
    simp only [hex, ↓reduceDIte]
    have heq : hex.choose = π :=
      Equiv.ext fun i ↦ hex.choose_spec i (π i) (hdom i (Nat.zero_le _))
    rw [heq]
  | succ k ih =>
    simp only [permTreeAux]
    split_ifs with hk
    · simp only [PermDecisionTree.eval]
      refine ih (Function.update partialMap ⟨k, hk⟩ (some (π ⟨k, hk⟩))) ?_ ?_
      · intro i v hv
        by_cases hi : i = ⟨k, hk⟩
        · subst hi
          simp only [Function.update_self, Option.some.injEq] at hv
          exact hv
        · rw [Function.update_of_ne hi] at hv
          exact hagree i v hv
      · intro i hi
        by_cases hi' : i = ⟨k, hk⟩
        · subst hi'; simp
        · rw [Function.update_of_ne hi']
          have hlt : k + 1 ≤ i.val := by
            have : i.val ≠ k := fun h ↦ hi' (Fin.ext h)
            omega
          exact hdom i hlt
    · refine ih partialMap hagree fun i hi ↦ hdom i ?_
      omega

/-- Every Boolean function on `S_n` is computed by a decision tree of depth at most `n`. -/
theorem exists_permDecisionTree {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    ∃ t : PermDecisionTree n Bool, (∀ π, t.eval π = f π) ∧ t.depth ≤ n := by
  refine ⟨permTreeAux f n (fun _ ↦ none), fun π ↦ ?_, permTreeAux_depth_le f n _⟩
  exact permTreeAux_eval f n (fun _ ↦ none) π (fun _ _ h ↦ by cases h)
    (fun i hi ↦ absurd hi (not_le_of_gt i.isLt))

/-- Measure 3: Deterministic decision tree complexity `D(f)` on `S_n`. -/
@[expose] noncomputable def permDecisionTreeComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  sInf {d | ∃ t : PermDecisionTree n Bool, (∀ π, t.eval π = f π) ∧ t.depth ≤ d}

/-- Existence of an optimal decision tree attaining `permDecisionTreeComplexity f`. -/
theorem exists_permDecisionTree_optimal {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    ∃ t : PermDecisionTree n Bool,
      (∀ π, t.eval π = f π) ∧ t.depth ≤ permDecisionTreeComplexity f :=
  Nat.sInf_mem
    (s := {d | ∃ t : PermDecisionTree n Bool, (∀ π, t.eval π = f π) ∧ t.depth ≤ d})
    ⟨n, exists_permDecisionTree f⟩

/-- Upper-bound rule for `permDecisionTreeComplexity`. -/
theorem permDecisionTreeComplexity_le {n d : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    (t : PermDecisionTree n Bool) (heval : ∀ π, t.eval π = f π) (hdepth : t.depth ≤ d) :
    permDecisionTreeComplexity f ≤ d :=
  Nat.sInf_le ⟨t, heval, hdepth⟩

/-! ## Certificate complexity and unambiguous certificate complexity on `S_n` -/

/-- A subset `S ⊆ Fin n` is a certificate for `f` at `π` if fixing `σ i = π i` for all
`i ∈ S` forces `f σ = f π`. -/
@[expose] def IsPermCertificate {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), (∀ i ∈ S, σ i = π i) → f σ = f π

/-- The full set `Finset.univ` is always a certificate for `f` at `π`. -/
theorem isPermCertificate_univ {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) : IsPermCertificate f π Finset.univ := by
  intro σ hσ
  have : σ = π := Equiv.ext fun i ↦ hσ i (mem_univ i)
  rw [this]

/-- Certificate complexity of `f` at input `π`, `C(f, π)`. -/
@[expose] noncomputable def permCertificateComplexityAt {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (π : Equiv.Perm (Fin n)) : ℕ :=
  sInf {k | ∃ S : Finset (Fin n), IsPermCertificate f π S ∧ S.card ≤ k}

/-- Existence of a certificate at `π` of size at most `permCertificateComplexityAt f π`. -/
theorem exists_isPermCertificate_at {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) :
    ∃ S : Finset (Fin n),
      IsPermCertificate f π S ∧ S.card ≤ permCertificateComplexityAt f π :=
  Nat.sInf_mem (s := {k | ∃ S : Finset (Fin n), IsPermCertificate f π S ∧ S.card ≤ k})
    ⟨n, Finset.univ, isPermCertificate_univ f π, by simp⟩

/-- Measure 4: Certificate complexity `C(f)` on `S_n`. -/
@[expose] noncomputable def permCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  Finset.univ.sup (permCertificateComplexityAt f)

/-- Value-specific certificate complexity `C_b(f)` on `S_n`. -/
@[expose] noncomputable def permCertificateComplexityOn {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun π ↦ f π = b).sup (permCertificateComplexityAt f)

/-- `C(f, π) ≤ C_b(f)` whenever `f π = b`. -/
theorem permCertificateComplexityAt_le_on {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    {π : Equiv.Perm (Fin n)} {b : Bool} (h : f π = b) :
    permCertificateComplexityAt f π ≤ permCertificateComplexityOn f b :=
  Finset.le_sup (mem_filter.mpr ⟨mem_univ π, h⟩)

/-- `C_b(f) ≤ C(f)`. -/
theorem permCertificateComplexityOn_le {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) (b : Bool) :
    permCertificateComplexityOn f b ≤ permCertificateComplexity f :=
  Finset.sup_le fun π _ ↦ Finset.le_sup (mem_univ π)

/-- A collection `C` of partial-permutation certificates forms an unambiguous certificate
cover for `f` if each `p ∈ C` is monochromatic for `f` and every `π ∈ S_n` satisfies a
unique `p ∈ C`. -/
@[expose] def IsPermUnambiguousCertCover {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (C : Finset (Finset (Fin n × Fin n))) : Prop :=
  (∀ p ∈ C, ∀ π σ : Equiv.Perm (Fin n),
    (∀ x ∈ p, π x.1 = x.2) → (∀ x ∈ p, σ x.1 = x.2) → f π = f σ) ∧
  (∀ π : Equiv.Perm (Fin n), ∃! p, p ∈ C ∧ ∀ x ∈ p, π x.1 = x.2)

/-- Every function on `S_n` has the trivial unambiguous cover consisting of full graphs of
all permutations. -/
theorem exists_isPermUnambiguousCertCover {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    ∃ C : Finset (Finset (Fin n × Fin n)),
      IsPermUnambiguousCertCover f C ∧ ∀ p ∈ C, p.card ≤ n := by
  classical
  let graph (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.image fun i ↦ (i, σ i)
  refine ⟨Finset.univ.image graph, ⟨?_, ?_⟩, ?_⟩
  · intro p hp π σ hπ hσ
    obtain ⟨τ, -, rfl⟩ := mem_image.mp hp
    have h1 : π = τ := Equiv.ext fun i ↦ hπ (i, τ i) (mem_image_of_mem _ (mem_univ i))
    have h2 : σ = τ := Equiv.ext fun i ↦ hσ (i, τ i) (mem_image_of_mem _ (mem_univ i))
    rw [h1, h2]
  · intro π
    refine ⟨graph π, ⟨mem_image_of_mem _ (mem_univ π), fun x hx ↦ ?_⟩, ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      rfl
    · rintro p ⟨hp, hπp⟩
      obtain ⟨τ, -, rfl⟩ := mem_image.mp hp
      have hτ : τ = π := Equiv.ext fun i ↦ (hπp (i, τ i) (mem_image_of_mem _ (mem_univ i))).symm
      rw [hτ]
  · intro p hp
    obtain ⟨τ, -, rfl⟩ := mem_image.mp hp
    exact Finset.card_image_le.trans (by simp)

/-- Measure 5: Unambiguous certificate complexity `UC(f)` on `S_n`. -/
@[expose] noncomputable def permUnambiguousCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  sInf {w | ∃ C : Finset (Finset (Fin n × Fin n)),
    IsPermUnambiguousCertCover f C ∧ ∀ p ∈ C, p.card ≤ w}

/-- Existence of an optimal unambiguous certificate cover attaining `UC(f)`. -/
theorem exists_isPermUnambiguousCertCover_optimal {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    ∃ C : Finset (Finset (Fin n × Fin n)),
      IsPermUnambiguousCertCover f C ∧
        ∀ p ∈ C, p.card ≤ permUnambiguousCertificateComplexity f :=
  Nat.sInf_mem
    (s := {w | ∃ C : Finset (Finset (Fin n × Fin n)),
      IsPermUnambiguousCertCover f C ∧ ∀ p ∈ C, p.card ≤ w})
    ⟨n, exists_isPermUnambiguousCertCover f⟩

/-! ## Sensitivity, block sensitivity, and fractional block sensitivity on `S_n` -/

/-- A 2-element subset `e = {a, b} ⊆ Fin n` is a sensitive transposition for `f` at `π`
if swapping `a` and `b` flips `f`. -/
@[expose] def IsPermSensitiveSwap {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) (e : Finset (Fin n)) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ e = {a, b} ∧ f (π * Equiv.swap a b) ≠ f π

/-- The family of pairwise disjoint sets of sensitive transpositions at `π`. -/
@[expose] noncomputable def permSensitiveSwapFamilies {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact Finset.univ.filter fun F ↦
    (∀ e ∈ F, IsPermSensitiveSwap f π e) ∧
      (F : Set (Finset (Fin n))).Pairwise Disjoint

/-- Membership characterization for `permSensitiveSwapFamilies`. -/
theorem mem_permSensitiveSwapFamilies {n : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    {π : Equiv.Perm (Fin n)} {F : Finset (Finset (Fin n))} :
    F ∈ permSensitiveSwapFamilies f π ↔
      (∀ e ∈ F, IsPermSensitiveSwap f π e) ∧
        (F : Set (Finset (Fin n))).Pairwise Disjoint := by
  classical
  simp [permSensitiveSwapFamilies]

/-- Sensitivity of `f` at `π`, `s(f, π)`: the maximum number of pairwise disjoint sensitive
transpositions at `π`. -/
@[expose] noncomputable def permSensitivityAt {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (permSensitiveSwapFamilies f π).sup Finset.card

/-- Measure 6: Sensitivity `s(f)` on `S_n`. -/
@[expose] noncomputable def permSensitivity {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  Finset.univ.sup (permSensitivityAt f)

/-- A subset `B ⊆ Fin n` is a sensitive block for `f` at `π` if some permutation `σ`
agreeing with `π` outside `B` satisfies `f σ ≠ f π`. -/
@[expose] def IsPermSensitiveBlock {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), (∀ i ∉ B, σ i = π i) ∧ f σ ≠ f π

/-- The family of pairwise disjoint collections of sensitive blocks at `π`. -/
@[expose] noncomputable def permSensitiveBlockFamilies {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact Finset.univ.filter fun F ↦
    (∀ B ∈ F, IsPermSensitiveBlock f π B) ∧
      (F : Set (Finset (Fin n))).Pairwise Disjoint

/-- Membership characterization for `permSensitiveBlockFamilies`. -/
theorem mem_permSensitiveBlockFamilies {n : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    {π : Equiv.Perm (Fin n)} {F : Finset (Finset (Fin n))} :
    F ∈ permSensitiveBlockFamilies f π ↔
      (∀ B ∈ F, IsPermSensitiveBlock f π B) ∧
        (F : Set (Finset (Fin n))).Pairwise Disjoint := by
  classical
  simp [permSensitiveBlockFamilies]

/-- Block sensitivity of `f` at `π`, `bs(f, π)`. -/
@[expose] noncomputable def permBlockSensitivityAt {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (permSensitiveBlockFamilies f π).sup Finset.card

/-- Supremum characterization of `permBlockSensitivityAt`. -/
theorem permBlockSensitivityAt_eq_sup {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) :
    permBlockSensitivityAt f π = (permSensitiveBlockFamilies f π).sup Finset.card := rfl

/-- Measure 7: Block sensitivity `bs(f)` on `S_n`. -/
@[expose] noncomputable def permBlockSensitivity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  Finset.univ.sup (permBlockSensitivityAt f)

/-- Value-specific block sensitivity `bs_b(f)` on `S_n`. -/
@[expose] noncomputable def permBlockSensitivityOn {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun π ↦ f π = b).sup (permBlockSensitivityAt f)

/-- `bs(f, π) ≤ bs_b(f)` whenever `f π = b`. -/
theorem permBlockSensitivityAt_le_on {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    {π : Equiv.Perm (Fin n)} {b : Bool} (h : f π = b) :
    permBlockSensitivityAt f π ≤ permBlockSensitivityOn f b :=
  Finset.le_sup (mem_filter.mpr ⟨mem_univ π, h⟩)

/-- `bs_b(f) ≤ bs(f)`. -/
theorem permBlockSensitivityOn_le {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) (b : Bool) :
    permBlockSensitivityOn f b ≤ permBlockSensitivity f :=
  Finset.sup_le fun π _ ↦ Finset.le_sup (mem_univ π)

/-- A valid fractional block weight function at `π`: nonnegative weights supported on
sensitive blocks whose total weight covering any coordinate `i` is at most `1`. -/
@[expose] def IsPermFractionalBlockWeight {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ B, 0 ≤ w B) ∧
  (∀ B, ¬IsPermSensitiveBlock f π B → w B = 0) ∧
  (∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B), w B ≤ 1)

/-- Fractional block sensitivity of `f` at `π`, `fbs(f, π)`. -/
@[expose] noncomputable def permFractionalBlockSensitivityAt {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (π : Equiv.Perm (Fin n)) : ℝ :=
  sSup {v : ℝ | ∃ w : Finset (Fin n) → ℝ,
    IsPermFractionalBlockWeight f π w ∧ v = ∑ B : Finset (Fin n), w B}

/-- Measure 8: Fractional block sensitivity `fbs(f)` on `S_n`. -/
@[expose] noncomputable def permFractionalBlockSensitivity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (permFractionalBlockSensitivityAt f)

/-! ## Quantum query complexity on `S_n` -/

/-- Basis index for a quantum query algorithm on `S_n` with workspace `Fin w`:
`some (isCol, queryIndex, answerRegister)` for an active query register, or `none` for an
idle (non-query) register, paired with workspace `Fin w`. Including `none` ensures the
state space is nontrivial even for `n = 0`. -/
abbrev PermQuantumBasis (n w : ℕ) : Type :=
  Option (Bool × Fin n × Fin n) × Fin w

/-- State space of a quantum query algorithm on `S_n` with workspace `Fin w`. -/
abbrev PermQuantumState (n w : ℕ) : Type :=
  EuclideanSpace ℂ (PermQuantumBasis n w)

/-- Modular addition on `Fin n`, well-defined for all `n : ℕ` without needing `NeZero n`. -/
@[expose] def finModAdd {n : ℕ} (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Value formula for `finModAdd`. -/
theorem finModAdd_val {n : ℕ} (a b : Fin n) :
    (finModAdd a b).val = (a.val + b.val) % n := rfl

/-- Modular subtraction on `Fin n`, inverse to `finModAdd · b`. -/
@[expose] def finModSub {n : ℕ} (a b : Fin n) : Fin n :=
  ⟨(a.val + (n - b.val)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- `finModSub` is a left inverse to `finModAdd`. -/
theorem finModSub_finModAdd {n : ℕ} (a b : Fin n) :
    finModSub (finModAdd a b) b = a := by
  ext
  simp only [finModSub, finModAdd]
  have h1 : (a.val + b.val) % n + (n - b.val) ≡ a.val + b.val + (n - b.val) [MOD n] :=
    Nat.ModEq.add_right _ (Nat.mod_modEq _ n)
  have h2 : a.val + b.val + (n - b.val) = a.val + n := by omega
  rw [h2] at h1
  have h3 : (a.val + n) % n = a.val % n := Nat.add_mod_right a.val n
  rw [Nat.ModEq, h3, Nat.mod_eq_of_lt a.isLt] at h1
  exact h1

/-- `finModAdd` is a left inverse to `finModSub`. -/
theorem finModAdd_finModSub {n : ℕ} (a b : Fin n) :
    finModAdd (finModSub a b) b = a := by
  ext
  simp only [finModAdd, finModSub]
  have h1 : (a.val + (n - b.val)) % n + b.val ≡ a.val + (n - b.val) + b.val [MOD n] :=
    Nat.ModEq.add_right _ (Nat.mod_modEq _ n)
  have h2 : a.val + (n - b.val) + b.val = a.val + n := by omega
  rw [h2] at h1
  have h3 : (a.val + n) % n = a.val % n := Nat.add_mod_right a.val n
  rw [Nat.ModEq, h3, Nat.mod_eq_of_lt a.isLt] at h1
  exact h1

/-- The basis permutation corresponding to the reversible row/column query oracle for `π`. -/
@[expose] def permOracleEquiv {n w : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (PermQuantumBasis n w) where
  toFun
    | (none, z) => (none, z)
    | (some (false, i, b), z) => (some (false, i, finModAdd b (π i)), z)
    | (some (true, j, b), z) => (some (true, j, finModAdd b (π.symm j)), z)
  invFun
    | (none, z) => (none, z)
    | (some (false, i, b), z) => (some (false, i, finModSub b (π i)), z)
    | (some (true, j, b), z) => (some (true, j, finModSub b (π.symm j)), z)
  left_inv x := by
    rcases x with ⟨_ | ⟨_ | _, i, b⟩, z⟩ <;> simp [finModSub_finModAdd]
  right_inv x := by
    rcases x with ⟨_ | ⟨_ | _, i, b⟩, z⟩ <;> simp [finModAdd_finModSub]

/-- Action of `(permOracleEquiv π).symm` on an idle basis state. -/
@[simp] theorem permOracleEquiv_symm_none {n w : ℕ} (π : Equiv.Perm (Fin n)) (z : Fin w) :
    (permOracleEquiv π).symm (none, z) = (none, z) := rfl

/-- Action of `(permOracleEquiv π).symm` on a row-query basis state. -/
@[simp] theorem permOracleEquiv_symm_row {n w : ℕ} (π : Equiv.Perm (Fin n))
    (i b : Fin n) (z : Fin w) :
    (permOracleEquiv π).symm (some (false, i, b), z) =
      (some (false, i, finModSub b (π i)), z) := rfl

/-- Action of `(permOracleEquiv π).symm` on a column-query basis state. -/
@[simp] theorem permOracleEquiv_symm_col {n w : ℕ} (π : Equiv.Perm (Fin n))
    (j b : Fin n) (z : Fin w) :
    (permOracleEquiv π).symm (some (true, j, b), z) =
      (some (true, j, finModSub b (π.symm j)), z) := rfl

/-- The unitary permutation query oracle `O_π` on `PermQuantumState n w`:
maps `|some (false, i, b), z⟩ ↦ |some (false, i, b + π(i)), z⟩`,
`|some (true, j, b), z⟩ ↦ |some (true, j, b + π⁻¹(j)), z⟩`,
and leaves `|none, z⟩` fixed. -/
@[expose] noncomputable def permOracle {n w : ℕ} (π : Equiv.Perm (Fin n)) :
    PermQuantumState n w →ₗᵢ[ℂ] PermQuantumState n w :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (permOracleEquiv π)).toLinearIsometry

/-- Coordinates of `permOracle π ψ` are obtained by pulling back along
`(permOracleEquiv π).symm`. -/
theorem permOracle_apply {n w : ℕ} (π : Equiv.Perm (Fin n)) (ψ : PermQuantumState n w)
    (x : PermQuantumBasis n w) :
    permOracle π ψ x = ψ ((permOracleEquiv π).symm x) := by
  simp [permOracle, LinearIsometryEquiv.piLpCongrLeft]

/-- A `T`-query quantum algorithm on `S_n` with workspace size `w`. -/
structure PermQuantumAlgorithm (n T : ℕ) where
  /-- Size of the finite workspace register. -/
  workspace : ℕ
  /-- Initial normalized state. -/
  init : PermQuantumState n workspace
  /-- Normalization condition `‖init‖ = 1`. -/
  norm_init : ‖init‖ = 1
  /-- The `T + 1` input-independent unitary/isometric operators applied before and after
  each oracle query. -/
  unitaries :
    Fin (T + 1) → (PermQuantumState n workspace →ₗᵢ[ℂ] PermQuantumState n workspace)
  /-- Accepting measurement basis states. -/
  accept : Finset (PermQuantumBasis n workspace)

/-- Run the first `t` oracle queries of a `T`-query quantum algorithm on input `π`. -/
@[expose] noncomputable def PermQuantumAlgorithm.runPrefix {n T : ℕ}
    (A : PermQuantumAlgorithm n T) (π : Equiv.Perm (Fin n)) :
    (t : ℕ) → t ≤ T → PermQuantumState n A.workspace
  | 0, _ => A.unitaries 0 A.init
  | t + 1, ht =>
    A.unitaries ⟨t + 1, Nat.lt_succ_of_le ht⟩
      (permOracle π (A.runPrefix π t (Nat.le_of_succ_le ht)))

/-- Zero-query prefix state of a quantum algorithm. -/
@[simp] theorem PermQuantumAlgorithm.runPrefix_zero {n T : ℕ}
    (A : PermQuantumAlgorithm n T) (π : Equiv.Perm (Fin n)) (h0 : 0 ≤ T) :
    A.runPrefix π 0 h0 = A.unitaries 0 A.init := rfl

/-- Step recurrence for `PermQuantumAlgorithm.runPrefix`. -/
@[simp] theorem PermQuantumAlgorithm.runPrefix_succ {n T : ℕ}
    (A : PermQuantumAlgorithm n T) (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : t + 1 ≤ T) :
    A.runPrefix π (t + 1) ht =
      A.unitaries ⟨t + 1, Nat.lt_succ_of_le ht⟩
        (permOracle π (A.runPrefix π t (Nat.le_of_succ_le ht))) := rfl

/-- Final quantum state after all `T` queries. -/
@[expose] noncomputable def PermQuantumAlgorithm.finalState {n T : ℕ}
    (A : PermQuantumAlgorithm n T) (π : Equiv.Perm (Fin n)) :
    PermQuantumState n A.workspace :=
  A.runPrefix π T le_rfl

/-- Characterization of `PermQuantumAlgorithm.finalState` in terms of `runPrefix`. -/
theorem PermQuantumAlgorithm.finalState_eq {n T : ℕ}
    (A : PermQuantumAlgorithm n T) (π : Equiv.Perm (Fin n)) :
    A.finalState π = A.runPrefix π T le_rfl := rfl

/-- Acceptance probability of a quantum query algorithm `A` on input `π`. -/
@[expose] noncomputable def PermQuantumAlgorithm.acceptProb {n T : ℕ}
    (A : PermQuantumAlgorithm n T) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ x ∈ A.accept, ‖A.finalState π x‖ ^ 2

/-- Sum formula for `PermQuantumAlgorithm.acceptProb`. -/
theorem PermQuantumAlgorithm.acceptProb_eq {n T : ℕ}
    (A : PermQuantumAlgorithm n T) (π : Equiv.Perm (Fin n)) :
    A.acceptProb π = ∑ x ∈ A.accept, ‖A.finalState π x‖ ^ 2 := rfl

/-- Measure 9: `ε`-error quantum query complexity `Q_ε(f)` on `S_n`. -/
@[expose] noncomputable def permQuantumQueryComplexity {n : ℕ} (ε : ℝ)
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  sInf {T | ∃ A : PermQuantumAlgorithm n T,
    ∀ π, |A.acceptProb π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε}

end Papers.lipics_itcs_2021_87
