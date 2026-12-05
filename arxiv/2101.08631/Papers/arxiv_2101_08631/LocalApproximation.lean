module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "Constructing
   totally $p$-adic numbers of small height", arXiv:2101.08631,
   https://arxiv.org/abs/2101.08631. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08631.GaloisExtension
public import Papers.arxiv_2101_08631.Preliminaries
public import TauCeti.NumberTheory.LocalField.InertiaDegree

import Mathlib.Algebra.Polynomial.Taylor
import Papers.arxiv_2101_08631.LocalRepresentatives
import TauCeti.NumberTheory.LocalField.GaloisAction
import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

/-!
# Local Polynomial Approximation and Root Lifting

This module formalizes under standard Lean axioms the local polynomial construction and root
lifting machinery for constructing algebraic numbers of small height with prescribed local
splitting behavior over finite extensions of `p`-adic completions of a number field `K`:

1. **Quantitative Hensel root perturbation**
   (`Papers.«arxiv-2101.08631».roots_of_congruent_monic_poly`):
   if two monic polynomials `P, Q ∈ E[X]` of degree `N` over a nonarchimedean local field `E` are
   sufficiently close coefficientwise and `P` splits into `N` separated integral roots in `E`, then
   `Q` also splits into `N` roots in `E` with the same pairwise difference valuations and the same
   derivative valuations at corresponding roots.
2. **Galois-invariant local polynomial approximation**
   (`Papers.«arxiv-2101.08631».claim_local_polynomial`):
   given a finite place `v` of `K` with residue norm `q`, a finite Galois extension `E / K_v` with
   ramification index `e` and inertia degree `f`, a multiple `d` of `#Gal(E / K_v)`, and
   `r ≤ q ^ (f * k)`, there exists a monic polynomial `g_i ∈ (𝓞 K)[X]` of degree `d * r` that
   splits into `d * r` distinct roots in `E` whose pairwise difference valuations are strictly less
   than `k + c` and whose derivative valuations are at most
   `d * ((q ^ (f * k) - 1) / (q ^ f - 1) + c)`.
3. **Congruence root lifting**
   (`Papers.«arxiv-2101.08631».local_roots_of_congruence`):
   every monic polynomial `g ∈ (𝓞 K)[X]` of degree `d * r` congruent to `g_i` modulo
   `v ^ ((d / e) * ((q ^ (f * k) - 1) / (q ^ f - 1) + k + 2 * c))` splits into `d * r` distinct
   roots in `E`.
-/

public section

open scoped NumberField
open IsLocalRing ValuativeRel Polynomial

namespace Papers.arxiv_2101_08631

/-! ### Valuation and Polynomial Helpers -/

section Helpers

private theorem addVal_prod {E ι : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (s : Finset ι) (f : ι → E) :
    addVal E (∏ i ∈ s, f i) = ∑ i ∈ s, addVal E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, addVal_mul, ih]

private theorem le_addVal_sum {E ι : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (s : Finset ι) (f : ι → E) (m : WithTop ℤ)
    (hm : ∀ i ∈ s, m ≤ addVal E (f i)) :
    m ≤ addVal E (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (le_min (hm i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hm j (Finset.mem_insert_of_mem hj))).trans (addVal_add_min _ _)

private theorem addVal_coe_integerRing_eq {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (x : 𝒪[E]) :
    addVal E (x : E) = (IsDiscreteValuationRing.addVal 𝒪[E] x).map Nat.cast := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    have huE : ((u : 𝒪[E]) : E) ≠ 0 := fun h ↦ u.ne_zero (Subtype.ext h)
    have hϖE : ((ϖ : 𝒪[E]) : E) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
    have hu_val : TauCeti.normalizedValuation E (Units.mk0 ((u : 𝒪[E]) : E) huE) = 1 :=
      (TauCeti.normalizedValuation_eq_one_iff _).2
        ((Valuation.Integers.isUnit_iff_valuation_eq_one
          (Valuation.integer.integers (ValuativeRel.valuation E))).mp u.isUnit)
    have hϖ_val : TauCeti.normalizedValuation E (Units.mk0 ((ϖ : 𝒪[E]) : E) hϖE) =
        Multiplicative.ofAdd 1 :=
      TauCeti.normalizedValuation_irreducible hϖ
    have hdvr : IsDiscreteValuationRing.addVal 𝒪[E] ((u : 𝒪[E]) * ϖ ^ n) = (n : ℕ∞) := by
      simp [IsDiscreteValuationRing.addVal_eq_zero_of_unit,
        IsDiscreteValuationRing.addVal_uniformizer hϖ]
    rw [hdvr]
    change addVal E (((u : 𝒪[E]) : E) * ((ϖ : 𝒪[E]) : E) ^ n) = ((n : ℤ) : WithTop ℤ)
    have hu_eq : addVal E ((u : 𝒪[E]) : E) = 0 := by
      rw [← Units.val_mk0 huE, addVal_coe, hu_val, toAdd_one, WithTop.coe_zero]
    have hϖ_eq : addVal E ((ϖ : 𝒪[E]) : E) = 1 := by
      rw [← Units.val_mk0 hϖE, addVal_coe, hϖ_val, toAdd_ofAdd, WithTop.coe_one]
    rw [addVal_mul, addVal_pow, hu_eq, hϖ_eq, nsmul_one, zero_add]
    rfl

private theorem natCast_le_addVal_coe_iff {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (x : 𝒪[E]) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤ addVal E (x : E) ↔
      (n : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[E] x := by
  rw [addVal_coe_integerRing_eq]
  cases IsDiscreteValuationRing.addVal 𝒪[E] x with
  | top =>
    change ((n : ℤ) : WithTop ℤ) ≤ ⊤ ↔ (n : ℕ∞) ≤ ⊤
    simp
  | coe m =>
    change ((n : ℤ) : WithTop ℤ) ≤ ((m : ℤ) : WithTop ℤ) ↔ (n : ℕ∞) ≤ (m : ℕ∞)
    simp

private theorem addVal_coe_lt_natCast_iff {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (x : 𝒪[E]) (n : ℕ) :
    addVal E (x : E) < ((n : ℤ) : WithTop ℤ) ↔
      IsDiscreteValuationRing.addVal 𝒪[E] x < (n : ℕ∞) := by
  rw [← not_le, ← not_le, natCast_le_addVal_coe_iff]

private theorem addVal_coe_toNat {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] {x : 𝒪[E]} (hx : x ≠ 0) :
    addVal E (x : E) = (((IsDiscreteValuationRing.addVal 𝒪[E] x).toNat : ℤ) : WithTop ℤ) := by
  have hne : IsDiscreteValuationRing.addVal 𝒪[E] x ≠ ⊤ :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.2 hx
  cases h : IsDiscreteValuationRing.addVal 𝒪[E] x with
  | top => exact absurd h hne
  | coe m =>
    change addVal E (x : E) = ((m : ℤ) : WithTop ℤ)
    rw [addVal_coe_integerRing_eq, h]
    rfl

private theorem nsmul_coe_withTop (n : ℕ) (z : ℤ) :
    n • (z : WithTop ℤ) = (((n : ℤ) * z : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

private noncomputable def polyOfCoeffs {R : Type*} [CommRing R] (N : ℕ) (c : ℕ → R) : R[X] :=
  ∑ j ∈ Finset.range N, C (c j) * X ^ j + X ^ N

private theorem coeff_polyOfCoeffs {R : Type*} [CommRing R] (N : ℕ) (c : ℕ → R) (j : ℕ) :
    (polyOfCoeffs N c).coeff j = if j < N then c j else if j = N then 1 else 0 := by
  dsimp [polyOfCoeffs]
  have hsum : (∑ i ∈ Finset.range N, C (c i) * X ^ i).coeff j =
      ∑ i ∈ Finset.range N, (C (c i) * X ^ i).coeff j := by
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, coeff_add, ih, Finset.sum_range_succ]
  rw [hsum]
  simp only [coeff_C_mul_X_pow, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hjN : j < N
  · simp [hjN, hjN.ne]
  · simp [hjN]

private theorem natDegree_polyOfCoeffs {R : Type*} [CommRing R] [Nontrivial R]
    (N : ℕ) (c : ℕ → R) :
    (polyOfCoeffs N c).natDegree = N := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (by simp [coeff_polyOfCoeffs]))
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_polyOfCoeffs]
  have h1 : ¬ (j < N) := by omega
  have h2 : j ≠ N := by omega
  simp [h1, h2]

private theorem monic_polyOfCoeffs {R : Type*} [CommRing R] [Nontrivial R]
    (N : ℕ) (c : ℕ → R) :
    (polyOfCoeffs N c).Monic := by
  rw [Monic, leadingCoeff, natDegree_polyOfCoeffs, coeff_polyOfCoeffs]
  simp

private theorem prod_X_sub_C_dvd_of_isRoot {E : Type*} [Field E]
    (s : Finset E) (P : E[X]) (hP : ∀ α ∈ s, P.IsRoot α) :
    (∏ α ∈ s, (X - C α)) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | insert α s hα ih =>
    rw [Finset.prod_insert hα]
    obtain ⟨Q, rfl⟩ := ih P fun β hβ ↦ hP β (Finset.mem_insert_of_mem hβ)
    have hroot : ((∏ β ∈ s, (X - C β)) * Q).IsRoot α := hP α (Finset.mem_insert_self α s)
    rw [IsRoot.def, eval_mul, eval_prod] at hroot
    have hprod_ne : (∏ β ∈ s, (X - C β).eval α) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro β hβ h0
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
      exact hα (h0 ▸ hβ)
    obtain ⟨R, rfl⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp hroot).resolve_left hprod_ne)
    exact ⟨R, by ring⟩

private theorem monic_and_natDegree_prod_X_sub_C {E : Type*} [Field E] (s : Finset E) :
    (∏ α ∈ s, (X - C α)).Monic ∧ (∏ α ∈ s, (X - C α)).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert α s hα ih =>
    rw [Finset.prod_insert hα, Finset.card_insert_of_notMem hα]
    refine ⟨(monic_X_sub_C α).mul ih.1, ?_⟩
    rw [(monic_X_sub_C α).natDegree_mul' ih.1.ne_zero, natDegree_X_sub_C, ih.2, add_comm]

private theorem eq_prod_X_sub_C_of_monic_of_card {E : Type*} [Field E]
    (P : E[X]) (hP_mon : P.Monic) (s : Finset E) (hs_card : s.card = P.natDegree)
    (hs_root : ∀ α ∈ s, P.IsRoot α) :
    P = ∏ α ∈ s, (X - C α) := by
  obtain ⟨R, hR⟩ := prod_X_sub_C_dvd_of_isRoot s P hs_root
  have hprod := monic_and_natDegree_prod_X_sub_C s
  have hR_ne : R ≠ 0 := by rintro rfl; rw [mul_zero] at hR; exact hP_mon.ne_zero hR
  have hdeg : P.natDegree = (∏ α ∈ s, (X - C α)).natDegree + R.natDegree := by
    rw [hR, hprod.1.natDegree_mul' hR_ne]
  rw [hprod.2, hs_card] at hdeg
  have hcR : R = C (R.coeff 0) := eq_C_of_natDegree_le_zero (by omega : R.natDegree ≤ 0)
  have hlc := congrArg leadingCoeff hR
  rw [hP_mon.leadingCoeff, leadingCoeff_mul, hprod.1.leadingCoeff, one_mul, hcR,
    leadingCoeff_C] at hlc
  rw [hR, hcR, ← hlc, C_1, mul_one]

/-- Every root in `E` of a monic polynomial over `E` whose coefficients belong to `𝒪[E]` lies
in `𝒪[E]`. -/
theorem root_mem_integer_of_monic {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (P : E[X]) (hP_mon : P.Monic)
    (hP_int : ∀ j : ℕ, P.coeff j ∈ 𝒪[E]) {α : E} (hα : P.IsRoot α) :
    α ∈ 𝒪[E] := by
  by_contra hnot
  rw [mem_integer_iff_zero_le_addVal, not_le] at hnot
  have hα0 : α ≠ 0 := by rintro rfl; simp at hnot
  let N := P.natDegree
  have hN_pos : 0 < N := by
    by_contra h0
    have hP_deg0 : P.natDegree = 0 := by omega
    have hP1 : P = 1 := by
      rw [eq_C_of_natDegree_le_zero hP_deg0.le]
      have hlc : P.coeff 0 = 1 := by simpa [leadingCoeff, hP_deg0] using hP_mon.leadingCoeff
      rw [hlc, C_1]
    rw [hP1, IsRoot.def, eval_one] at hα
    exact one_ne_zero hα
  have heval : P.eval α = (∑ j ∈ Finset.range N, P.coeff j * α ^ j) + α ^ N := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hP_mon.coeff_natDegree, one_mul]
  have hroot : α ^ N = - ∑ j ∈ Finset.range N, P.coeff j * α ^ j := by
    rw [IsRoot.def, heval] at hα
    exact eq_neg_of_add_eq_zero_right hα
  have hlt : addVal E (α ^ N) < addVal E (- ∑ j ∈ Finset.range N, P.coeff j * α ^ j) := by
    rw [addVal_neg]
    obtain ⟨vα, hvα⟩ := WithTop.ne_top_iff_exists.mp ((addVal_eq_top_iff α).not.2 hα0)
    rw [← hvα, WithTop.coe_lt_zero] at hnot
    have hpowN : addVal E (α ^ N) = (((N : ℤ) * vα : ℤ) : WithTop ℤ) := by
      rw [addVal_pow, ← hvα, nsmul_coe_withTop]
    have hlt_succ : (((N : ℤ) * vα : ℤ) : WithTop ℤ) <
        ((((N - 1 : ℕ) : ℤ) * vα : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_lt_coe, show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega]
      nlinarith
    refine hpowN ▸ hlt_succ.trans_le (le_addVal_sum (Finset.range N)
      (fun j ↦ P.coeff j * α ^ j) ((((N - 1 : ℕ) : ℤ) * vα : ℤ) : WithTop ℤ) fun j hj ↦ ?_)
    rw [Finset.mem_range] at hj
    rw [addVal_mul, addVal_pow, ← hvα, nsmul_coe_withTop]
    have hcj : (0 : WithTop ℤ) ≤ addVal E (P.coeff j) :=
      (mem_integer_iff_zero_le_addVal _).1 (hP_int j)
    have hj_le : ((((N - 1 : ℕ) : ℤ) * vα : ℤ) : WithTop ℤ) ≤
        (((j : ℤ) * vα : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_le_coe]
      have hj1 : (j : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by omega
      nlinarith
    calc
      ((((N - 1 : ℕ) : ℤ) * vα : ℤ) : WithTop ℤ)
          = 0 + ((((N - 1 : ℕ) : ℤ) * vα : ℤ) : WithTop ℤ) := (zero_add _).symm
      _ ≤ addVal E (P.coeff j) + (((j : ℤ) * vα : ℤ) : WithTop ℤ) := add_le_add hcj hj_le
  rw [← hroot] at hlt
  exact (lt_irrefl _ hlt).elim

end Helpers

/-! ### Quantitative Hensel Root Perturbation -/

section HenselPerturbation

private theorem taylor_prod_X_sub_C {E : Type*} [Field E] (s : Finset E) (α : E) :
    (∏ β ∈ s, (X - C β)).taylor α = ∏ β ∈ s, (X + C (α - β)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert β s hβ ih =>
    rw [Finset.prod_insert hβ, Finset.prod_insert hβ, taylor_mul, ih]
    congr 1
    simp only [map_sub, taylor_X, taylor_C]
    ring

private theorem derivative_eval_prod_X_sub_C {E : Type*} [Field E] [DecidableEq E]
    (s : Finset E) {α : E} (hα : α ∈ s) :
    (∏ β ∈ s, (X - C β)).derivative.eval α = ∏ β ∈ s.erase α, (α - β) := by
  have hs : ∏ β ∈ s, (X - C β) = (X - C α) * ∏ β ∈ s.erase α, (X - C β) := by
    conv_lhs => rw [← Finset.insert_erase hα, Finset.prod_insert (Finset.notMem_erase α s)]
  rw [← taylor_coeff_one, hs, taylor_mul, taylor_prod_X_sub_C]
  have hX : (X - C α).taylor α = X := by
    simp only [map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  rw [hX, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_congr rfl fun β _ ↦ by simp

private theorem hasseDeriv_eval_prod_X_sub_C {E : Type*} [Field E] [DecidableEq E]
    (s : Finset E) {α : E} (hα : α ∈ s) (m : ℕ) :
    (hasseDeriv (m + 1) (∏ β ∈ s, (X - C β))).eval α =
      (∏ β ∈ s.erase α, (X + C (α - β))).coeff m := by
  have hs : ∏ β ∈ s, (X - C β) = (X - C α) * ∏ β ∈ s.erase α, (X - C β) := by
    conv_lhs => rw [← Finset.insert_erase hα, Finset.prod_insert (Finset.notMem_erase α s)]
  rw [← taylor_coeff, hs, taylor_mul, taylor_prod_X_sub_C]
  have hX : (X - C α).taylor α = X := by
    simp only [map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  rw [hX, coeff_X_mul]

private theorem addVal_prod_sub_le_coeff_prod_X_add_C {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (s : Finset E) (α : E) (b : ℤ) (hb : ∀ β ∈ s, addVal E (α - β) ≤ (b : WithTop ℤ)) :
    ∀ m : ℕ, addVal E (∏ β ∈ s, (α - β)) ≤
      addVal E ((∏ β ∈ s, (X + C (α - β))).coeff m) + m • (b : WithTop ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m
    cases m with
    | zero => simp
    | succ k =>
      have hcoeff : (1 : E[X]).coeff (k + 1) = 0 := by simp [coeff_one]
      rw [Finset.prod_empty, Finset.prod_empty, hcoeff, addVal_zero]
      exact le_top
  | insert β s hβ ih =>
    have hb_β := hb β (Finset.mem_insert_self β s)
    have ih' := ih fun γ hγ ↦ hb γ (Finset.mem_insert_of_mem hγ)
    intro m
    rw [Finset.prod_insert hβ, Finset.prod_insert hβ, addVal_mul]
    set P := ∏ γ ∈ s, (X + C (α - γ))
    have hmul : (X + C (α - β)) * P = X * P + C (α - β) * P := by ring
    rw [hmul, coeff_add]
    cases m with
    | zero =>
      simp only [coeff_X_mul_zero, zero_add, coeff_C_mul, zero_smul, add_zero, addVal_mul]
      simpa using add_le_add le_rfl (ih' 0)
    | succ k =>
      rw [coeff_X_mul, coeff_C_mul, succ_nsmul']
      have h1 : addVal E (α - β) + addVal E (∏ γ ∈ s, (α - γ)) ≤
          addVal E (P.coeff k) + ((b : WithTop ℤ) + k • (b : WithTop ℤ)) :=
        (add_le_add hb_β (ih' k)).trans_eq (by rw [add_left_comm])
      have h2 : addVal E (α - β) + addVal E (∏ γ ∈ s, (α - γ)) ≤
          addVal E ((α - β) * P.coeff (k + 1)) + ((b : WithTop ℤ) + k • (b : WithTop ℤ)) := by
        rw [addVal_mul, add_assoc]
        exact add_le_add le_rfl (by simpa [succ_nsmul'] using ih' (k + 1))
      have hmin := add_le_add (addVal_add_min (P.coeff k) ((α - β) * P.coeff (k + 1)))
        (le_rfl (a := (b : WithTop ℤ) + k • (b : WithTop ℤ)))
      exact (le_min h1 h2).trans (by simpa [min_add_add_right] using hmin)

private theorem le_addVal_hasseDeriv_of_prod_X_sub_C {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [DecidableEq E]
    (s : Finset E) {α : E} (hα : α ∈ s) (a b : ℤ)
    (ha : addVal E ((∏ β ∈ s, (X - C β)).derivative.eval α) = (a : WithTop ℤ))
    (hb : ∀ β ∈ s.erase α, addVal E (α - β) ≤ (b : WithTop ℤ))
    {ν : ℕ} (hν : 2 ≤ ν) :
    ((a - ((ν : ℤ) - 1) * b : ℤ) : WithTop ℤ) ≤
      addVal E ((hasseDeriv ν (∏ β ∈ s, (X - C β))).eval α) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ν = m + 1 := ⟨ν - 1, by omega⟩
  rw [hasseDeriv_eval_prod_X_sub_C s hα m]
  have hle := addVal_prod_sub_le_coeff_prod_X_add_C (s.erase α) α b hb m
  rw [← derivative_eval_prod_X_sub_C s hα, ha, nsmul_coe_withTop] at hle
  cases hw : addVal E ((∏ β ∈ s.erase α, (X + C (α - β))).coeff m) with
  | top => simp
  | coe w =>
    rw [hw, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
    rw [WithTop.coe_le_coe, show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega]
    omega

private theorem le_addVal_hasseDeriv_sub {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (P Q : E[X]) {α : E} (hα : α ∈ 𝒪[E]) (M : ℤ)
    (hM : ∀ j : ℕ, (M : WithTop ℤ) ≤ addVal E ((Q - P).coeff j)) (ν : ℕ) :
    ((M : ℤ) : WithTop ℤ) ≤ addVal E ((hasseDeriv ν (Q - P)).eval α) := by
  rw [hasseDeriv_apply, eval_sum]
  refine le_addVal_sum (Q - P).support
    (fun j ↦ (monomial (j - ν) ((j.choose ν : E) * (Q - P).coeff j)).eval α)
    (M : WithTop ℤ) fun j _ ↦ ?_
  rw [eval_monomial, mul_assoc, addVal_mul, addVal_mul, addVal_pow]
  have h1 := addVal_natCast_nonneg (E := E) (j.choose ν)
  have h2 := hM j
  have h3 : (0 : WithTop ℤ) ≤ (j - ν) • addVal E α :=
    nsmul_nonneg ((mem_integer_iff_zero_le_addVal α).1 hα) _
  calc
    (M : WithTop ℤ) = 0 + ((M : ℤ) + 0) := by simp
    _ ≤ addVal E ((j.choose ν : ℕ) : E) + (addVal E ((Q - P).coeff j) + (j - ν) • addVal E α) :=
      add_le_add h1 (add_le_add h2 h3)

/-- **Quantitative Hensel root-perturbation lemma**: if `P, Q ∈ E[X]` are monic polynomials of
degree `N` over a nonarchimedean local field `E`, `A ⊆ 𝒪[E]` is a set of `N` distinct roots of `P`
separated by `addVal E (α - β) ≤ b` for `α ≠ β`, and every coefficient of `Q - P` has valuation
at least `M` with `addVal E (P'(α)) + b < M` and `addVal E (P'(α)) + 1 ≤ M` for all `α ∈ A`, then
there is an injection `f : A → E` onto the `N` roots of `Q` such that `addVal E (f x - x) > b`,
pairwise difference valuations and derivative valuations are preserved, and `Q` splits over `E`. -/
theorem roots_of_congruent_monic_poly {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (P Q : E[X]) (N : ℕ)
    (hP_mon : P.Monic) (hQ_mon : Q.Monic) (hP_deg : P.natDegree = N) (hQ_deg : Q.natDegree = N)
    (A : Finset E) (hA_card : A.card = N) (hA_int : ∀ α ∈ A, α ∈ 𝒪[E])
    (hA_root : ∀ α ∈ A, P.IsRoot α) (b M : ℤ)
    (hb_sep : ∀ α ∈ A, ∀ β ∈ A, α ≠ β → addVal E (α - β) ≤ (b : WithTop ℤ))
    (hM_coeff : ∀ j : ℕ, (M : WithTop ℤ) ≤ addVal E ((Q - P).coeff j))
    (hM_lt : ∀ α ∈ A, addVal E (P.derivative.eval α) + (b : WithTop ℤ) < (M : WithTop ℤ))
    (hM_one : ∀ α ∈ A, addVal E (P.derivative.eval α) + 1 ≤ (M : WithTop ℤ)) :
    ∃ f : A → E,
      Function.Injective f ∧
      (∀ x : A, Q.IsRoot (f x)) ∧
      (∀ x : A, (b : WithTop ℤ) < addVal E (f x - x.1)) ∧
      (∀ x y : A, x ≠ y → addVal E (f x - f y) = addVal E (x.1 - y.1)) ∧
      Q = ∏ x : A, (X - C (f x)) ∧
      Q.Splits ∧
      (∀ x : A, addVal E (Q.derivative.eval (f x)) = addVal E (P.derivative.eval x.1)) := by
  classical
  have hP_prod : P = ∏ α ∈ A, (X - C α) :=
    eq_prod_X_sub_C_of_monic_of_card P hP_mon A (hA_card.trans hP_deg.symm) hA_root
  let b' : ℤ := max b 0
  have hb'_nonneg : 0 ≤ b' := le_max_right b 0
  have hb_le_b' : b ≤ b' := le_max_left b 0
  have hb'_sep : ∀ α ∈ A, ∀ β ∈ A, α ≠ β → addVal E (α - β) ≤ (b' : WithTop ℤ) :=
    fun α hα β hβ hne ↦ (hb_sep α hα β hβ hne).trans (WithTop.coe_le_coe.2 hb_le_b')
  have hexists : ∀ x : A, ∃ y : E, Q.IsRoot y ∧ (b : WithTop ℤ) < addVal E (y - x.1) := by
    rintro ⟨α, hα⟩
    have hder_eq : P.derivative.eval α = ∏ β ∈ A.erase α, (α - β) := by
      rw [hP_prod, derivative_eval_prod_X_sub_C A hα]
    have hder_ne : P.derivative.eval α ≠ 0 := by
      rw [hder_eq, Finset.prod_ne_zero_iff]
      intro β hβ h0
      exact (Finset.mem_erase.mp hβ).1 (sub_eq_zero.mp h0).symm
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((addVal_eq_top_iff _).not.2 hder_ne)
    have ha' : addVal E (P.derivative.eval α) = (a : WithTop ℤ) := ha.symm
    have haM1 : a + 1 ≤ M := by
      have h1 := hM_one α hα
      rwa [ha', ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
    have hab'M : ((a + b' : ℤ) : WithTop ℤ) < (M : WithTop ℤ) := by
      rw [WithTop.coe_lt_coe]
      dsimp [b']
      have hlt := hM_lt α hα
      rw [ha', ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
      omega
    have hH_val : ∀ ν : ℕ, (M : WithTop ℤ) ≤ addVal E ((hasseDeriv ν (Q - P)).eval α) :=
      fun ν ↦ le_addVal_hasseDeriv_sub P Q (hA_int α hα) M hM_coeff ν
    have hQ_sub : Q = P + (Q - P) := (add_sub_cancel P Q).symm
    have h1 : ((a + b' : ℤ) : WithTop ℤ) < addVal E (Q.eval α) := by
      have hQeval : Q.eval α = (hasseDeriv 0 (Q - P)).eval α := by
        rw [hasseDeriv_zero, LinearMap.id_apply, eval_sub, (hA_root α hα).eq_zero, sub_zero]
      exact hQeval ▸ hab'M.trans_le (hH_val 0)
    have h2 : addVal E (Q.derivative.eval α) ≤ (a : WithTop ℤ) := by
      have hQder : Q.derivative.eval α = P.derivative.eval α + (hasseDeriv 1 (Q - P)).eval α := by
        rw [hasseDeriv_one]; conv_lhs => rw [hQ_sub]; rw [derivative_add, eval_add]
      have hlt_der : addVal E (P.derivative.eval α) < addVal E ((hasseDeriv 1 (Q - P)).eval α) :=
        ha'.symm ▸ (WithTop.coe_lt_coe.2 (by omega)).trans_le (hH_val 1)
      rw [hQder, addVal_add_eq_min hlt_der.ne, min_eq_left hlt_der.le, ha']
    have h3 : ∀ ν : ℕ, 2 ≤ ν →
        ((a - ((ν : ℤ) - 1) * b' : ℤ) : WithTop ℤ) ≤ addVal E ((hasseDeriv ν Q).eval α) := by
      intro ν hν
      have hQnu : (hasseDeriv ν Q).eval α =
          (hasseDeriv ν P).eval α + (hasseDeriv ν (Q - P)).eval α := by
        conv_lhs => rw [hQ_sub]; rw [map_add, eval_add]
      have hPnu := hP_prod ▸ le_addVal_hasseDeriv_of_prod_X_sub_C A hα a b' (hP_prod ▸ ha')
        (fun β hβ ↦ hb'_sep α hα β (Finset.mem_erase.mp hβ).2 (Finset.mem_erase.mp hβ).1.symm) hν
      have hHnu : ((a - ((ν : ℤ) - 1) * b' : ℤ) : WithTop ℤ) ≤
          addVal E ((hasseDeriv ν (Q - P)).eval α) := by
        have hmul_nonneg : 0 ≤ ((ν : ℤ) - 1) * b' := mul_nonneg (by omega) hb'_nonneg
        exact (WithTop.coe_le_coe.2 (by omega)).trans (hH_val ν)
      exact hQnu ▸ (le_min hPnu hHnu).trans (addVal_add_min _ _)
    obtain ⟨y, hy_root, hy_val⟩ := prop_hensel_val Q α a b' h1 h2 h3
    exact ⟨y, hy_root, (WithTop.coe_le_coe.2 hb_le_b').trans_lt hy_val⟩
  choose f hf_root hf_val using hexists
  have hdiff_val : ∀ x y : A, x ≠ y → addVal E (f x - f y) = addVal E (x.1 - y.1) := by
    intro x y hxy
    have h1 := hb_sep x.1 x.2 y.1 y.2 (Subtype.coe_ne_coe.mpr hxy)
    have h2 : (b : WithTop ℤ) < addVal E ((f x - x.1) + (y.1 - f y)) :=
      (lt_min (hf_val x) (by rw [← addVal_neg, neg_sub]; exact hf_val y)).trans_le
        (addVal_add_min _ _)
    have hsplit : f x - f y = (x.1 - y.1) + ((f x - x.1) + (y.1 - f y)) := by ring
    rw [hsplit, addVal_add_eq_min (h1.trans_lt h2).ne, min_eq_left (h1.trans_lt h2).le]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hv := hdiff_val x y hne
    rw [hxy, sub_self, addVal_zero, eq_comm, addVal_eq_top_iff, sub_eq_zero] at hv
    exact hne (Subtype.ext hv)
  let A' : Finset E := Finset.univ.image f
  have hA'_card : A'.card = N := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hA_card]
  have hA'_root : ∀ α' ∈ A', Q.IsRoot α' := by
    intro α' hα'; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hα'; exact hf_root x
  have hQ_prodA' : Q = ∏ α' ∈ A', (X - C α') :=
    eq_prod_X_sub_C_of_monic_of_card Q hQ_mon A' (hA'_card.trans hQ_deg.symm) hA'_root
  have hQ_prod : Q = ∏ x : A, (X - C (f x)) :=
    hQ_prodA'.trans (Finset.prod_image fun _ _ _ _ h ↦ hf_inj h)
  have hQ_splits : Q.Splits := hQ_prod ▸ Splits.prod fun x _ ↦ Splits.X_sub_C (f x)
  have hQ_der : ∀ x : A, addVal E (Q.derivative.eval (f x)) = addVal E (P.derivative.eval x.1) := by
    intro x
    have hQ_eval : Q.derivative.eval (f x) =
        ∏ y ∈ (Finset.univ : Finset A).erase x, (f x - f y) := by
      rw [hQ_prodA', derivative_eval_prod_X_sub_C A'
        (Finset.mem_image_of_mem f (Finset.mem_univ x))]
      symm
      refine Finset.prod_bij (fun (y : A) _ ↦ f y)
        (fun y hy ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (hf_inj h),
            Finset.mem_image_of_mem f (Finset.mem_univ y)⟩)
        (fun _ _ _ _ h ↦ hf_inj h)
        (fun α' hα' ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨hα'_ne, hα'_mem⟩ := Finset.mem_erase.mp hα'
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hα'_mem
      exact ⟨y, Finset.mem_erase.mpr ⟨fun h ↦ hα'_ne (congrArg f h), Finset.mem_univ y⟩, rfl⟩
    have hP_eval : P.derivative.eval x.1 =
        ∏ y ∈ (Finset.univ : Finset A).erase x, (x.1 - y.1) := by
      rw [hP_prod, derivative_eval_prod_X_sub_C A x.2]
      symm
      refine Finset.prod_bij (fun (y : A) _ ↦ y.1)
        (fun y hy ↦ Finset.mem_erase.mpr
          ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hy).1, y.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun β hβ ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨hβ_ne, hβ_mem⟩ := Finset.mem_erase.mp hβ
      exact ⟨⟨β, hβ_mem⟩, Finset.mem_erase.mpr ⟨fun h ↦ hβ_ne (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩
    rw [hQ_eval, hP_eval, addVal_prod, addVal_prod]
    exact Finset.sum_congr rfl fun y hy ↦ hdiff_val x y (Finset.mem_erase.mp hy).1.symm
  exact ⟨f, hf_inj, hf_root, hf_val, hdiff_val, hQ_prod, hQ_splits, hQ_der⟩

end HenselPerturbation

/-! ### Galois-Invariant Local Polynomial Approximation -/

section LocalApproximation

private theorem geom_sum_mul_sub_one_nat (a k : ℕ) (ha : 1 ≤ a) :
    (∑ j ∈ Finset.range k, a ^ j) * (a - 1) = a ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    have hak : 1 ≤ a ^ k := Nat.one_le_pow k a ha
    have hle : a ^ k ≤ a ^ (k + 1) := pow_succ a k ▸ Nat.le_mul_of_pos_right _ ha
    omega

private theorem two_le_absNorm {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  rw [← v.natCard_residueField_adicCompletion_eq_absNorm (K := K)]
  exact Finite.one_lt_card

/-- Geometric sum identity for the residue cardinality `q ^ f` of a finite extension `E / K_v`. -/
theorem geom_sum_absNorm_eq {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra (v.adicCompletion K) E] [ValuativeExtension (v.adicCompletion K) E] (k : ℕ) :
    ∑ j ∈ Finset.range k,
        Ideal.absNorm v.asIdeal ^ (TauCeti.inertiaDegree (v.adicCompletion K) E * j) =
      (Ideal.absNorm v.asIdeal ^ (TauCeti.inertiaDegree (v.adicCompletion K) E * k) - 1) /
        (Ideal.absNorm v.asIdeal ^ TauCeti.inertiaDegree (v.adicCompletion K) E - 1) := by
  let q := Ideal.absNorm v.asIdeal
  let f := TauCeti.inertiaDegree (v.adicCompletion K) E
  have hq : 2 ≤ q := two_le_absNorm v
  have hf : 0 < f := TauCeti.inertiaDegree_pos
  have hqf : 1 < q ^ f := one_lt_pow₀ (by omega : 1 < q) hf.ne'
  have hsum_eq : ∑ j ∈ Finset.range k, q ^ (f * j) = ∑ j ∈ Finset.range k, (q ^ f) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ pow_mul q f j
  have hk_eq : q ^ (f * k) = (q ^ f) ^ k := pow_mul q f k
  change ∑ j ∈ Finset.range k, q ^ (f * j) = (q ^ (f * k) - 1) / (q ^ f - 1)
  rw [hsum_eq, hk_eq, ← geom_sum_mul_sub_one_nat (q ^ f) k hqf.le,
    Nat.mul_div_cancel _ (by omega : 0 < q ^ f - 1)]

/-- For a finite Galois extension `E / F` of nonarchimedean local fields, the ramification index
`e(E / F)` divides `#Gal(E / F)`. -/
theorem ramificationIndex_dvd_card_aut (F E : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E] :
    TauCeti.ramificationIndex F E ∣ Nat.card (E ≃ₐ[F] E) := by
  rw [IsGalois.card_aut_eq_finrank, ← TauCeti.ramificationIndex_mul_inertiaDegree F E]
  exact dvd_mul_right _ _

private theorem exists_invariant_subset_card {G α : Type*} [Group G] [Finite G]
    [MulAction G α] (A' : Finset α)
    (hAG : ∀ σ : G, ∀ a ∈ A', σ • a ∈ A')
    (hAorb : ∀ a ∈ A', Nat.card (MulAction.orbit G a) = Nat.card G)
    {d r m : ℕ} (hAcard : A'.card = d * m) (hd_dvd : Nat.card G ∣ d) (hr : r ≤ m) :
    ∃ A : Finset α, A ⊆ A' ∧ A.card = d * r ∧ ∀ σ : G, ∀ a ∈ A, σ • a ∈ A := by
  classical
  let _ := Fintype.ofFinite G
  let orb : α → Finset α := fun a ↦ (Finset.univ : Finset G).image (· • a)
  have horb_sub : ∀ a ∈ A', orb a ⊆ A' := by
    intro a ha x hx
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
    exact hAG σ a ha
  have horb_inv : ∀ a : α, ∀ σ : G, ∀ x ∈ orb a, σ • x ∈ orb a := by
    intro a σ x hx
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨σ * τ, Finset.mem_univ _, mul_smul σ τ a⟩
  have horb_card : ∀ a ∈ A', (orb a).card = Nat.card G := by
    intro a ha
    have hcoe : ((orb a : Finset α) : Set α) = MulAction.orbit G a := by
      ext x; simp [orb, MulAction.mem_orbit_iff]
    have hcongr : ↥(orb a) ≃ MulAction.orbit G a :=
      { toFun := fun x ↦ ⟨x.1, hcoe ▸ (Finset.mem_coe.mpr x.2)⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_coe.mp (hcoe.symm ▸ x.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe (orb a), ← Nat.card_eq_fintype_card, Nat.card_congr hcongr]
    exact hAorb a ha
  let Orbits : Finset (Finset α) := A'.image orb
  have hOrbits_disj : Set.PairwiseDisjoint (Orbits : Set (Finset α)) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hO₂
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨σ₂, _, hσ⟩ := Finset.mem_image.mp hx₂
    apply hne
    ext z
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨τ, rfl⟩; exact ⟨τ * σ₁⁻¹ * σ₂, by rw [mul_smul, mul_smul, hσ, inv_smul_smul]⟩
    · rintro ⟨τ, rfl⟩; exact ⟨τ * σ₂⁻¹ * σ₁, by rw [mul_smul, mul_smul, ← hσ, inv_smul_smul]⟩
  have hOrbits_union : Orbits.biUnion id = A' := by
    ext a
    simp only [Orbits, Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hab⟩ ↦ horb_sub b hb hab,
      fun ha ↦ ⟨orb a, ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul G a⟩⟩⟩
  have hA'_sum : A'.card = Orbits.card * Nat.card G := by
    rw [← hOrbits_union, Finset.card_biUnion hOrbits_disj]
    have hsum : ∑ O ∈ Orbits, (id O).card = ∑ _O ∈ Orbits, Nat.card G :=
      Finset.sum_congr rfl fun O hO ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hO; exact horb_card a ha
    rw [hsum, Finset.sum_const, smul_eq_mul]
  obtain ⟨k, rfl⟩ := hd_dvd
  have hOrbits_card : Orbits.card = k * m :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (by rw [← hA'_sum, hAcard]; ring)
  obtain ⟨Orbits_sub, hsub, hsub_card⟩ :=
    Finset.exists_subset_card_eq (hOrbits_card ▸ Nat.mul_le_mul_left k hr)
  refine ⟨Orbits_sub.biUnion id, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨O, hO, haO⟩ := Finset.mem_biUnion.mp ha
    rw [← hOrbits_union]
    exact Finset.mem_biUnion.mpr ⟨O, hsub hO, haO⟩
  · rw [Finset.card_biUnion (hOrbits_disj.subset hsub)]
    have hsum : ∑ O ∈ Orbits_sub, (id O).card = ∑ _O ∈ Orbits_sub, Nat.card G :=
      Finset.sum_congr rfl fun O hO ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hsub hO); exact horb_card a ha
    rw [hsum, Finset.sum_const, smul_eq_mul, hsub_card]; ring
  · intro σ a ha
    obtain ⟨O, hO, haO⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (hsub hO)
    exact Finset.mem_biUnion.mpr ⟨orb b, hO, horb_inv b σ a haO⟩

private theorem exists_integer_poly_of_invariant
    (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E]
    (A : Finset 𝒪[E])
    (hAG : ∀ σ : E ≃ₐ[F] E, ∀ a ∈ A, σ • a ∈ A) :
    ∃ P : 𝒪[F][X], P.Monic ∧ P.natDegree = A.card ∧
      P.map ((algebraMap F E).comp (algebraMap 𝒪[F] F)) = ∏ α ∈ A, (X - C (α : E)) := by
  classical
  let gE : E[X] := ∏ α ∈ A, (X - C (α : E))
  let gOE : 𝒪[E][X] := ∏ α ∈ A, (X - C α)
  have hgE_eq : gE = gOE.map (algebraMap 𝒪[E] E) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    simp
    rfl
  have hgE_inv : ∀ σ : E ≃ₐ[F] E, gE.map σ.toRingHom = gE := by
    intro σ
    rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun a _ ↦ σ • a) (fun a ha ↦ hAG σ a ha)
      (fun a₁ _ a₂ _ h ↦ by simpa [inv_smul_smul] using congrArg (σ⁻¹ • ·) h)
      (fun b hb ↦ ⟨σ⁻¹ • b, hAG σ⁻¹ b hb, smul_inv_smul σ b⟩)
      (fun a _ ↦ by simp)
  have hgal : IsGalois F E := inferInstance
  have hfixed_bot : IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E)) = ⊥ :=
    ((IsGalois.tfae (F := F) (E := E)).out 1 2).mp hgal
  have hex_coeff : ∀ j : ℕ, ∃ y : 𝒪[F], algebraMap F E (y : F) = gE.coeff j := by
    intro j
    have hfix : gE.coeff j ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ _
      simpa [coeff_map] using congrArg (fun p : E[X] ↦ p.coeff j) (hgE_inv σ)
    rw [hfixed_bot, IntermediateField.mem_bot] at hfix
    obtain ⟨x, hx⟩ := hfix
    have hx_int : x ∈ 𝒪[F] := by
      rw [Valuation.mem_integer_iff,
        ← ValuativeExtension.mapValueGroupWithZero_strictMono (A := F) (B := E).le_iff_le,
        map_one, ValuativeExtension.mapValueGroupWithZero_valuation, hx,
        ← Valuation.mem_integer_iff, hgE_eq, coeff_map]
      exact (gOE.coeff j).2
    exact ⟨⟨x, hx_int⟩, hx⟩
  choose c hc using hex_coeff
  let N := A.card
  let P : 𝒪[F][X] := polyOfCoeffs N c
  have hgE_mon_deg : gE.Monic ∧ gE.natDegree = N := by
    have hcoe_inj : Function.Injective (fun α : 𝒪[E] ↦ (α : E)) := Subtype.coe_injective
    have hgE_img : gE = ∏ α ∈ A.image (fun α : 𝒪[E] ↦ (α : E)), (X - C α) := by
      symm; exact Finset.prod_image (f := fun α : E ↦ X - C α) fun _ _ _ _ h ↦ hcoe_inj h
    have hmon := monic_and_natDegree_prod_X_sub_C (A.image (fun α : 𝒪[E] ↦ (α : E)))
    rwa [← hgE_img, Finset.card_image_of_injective A hcoe_inj] at hmon
  refine ⟨P, monic_polyOfCoeffs N c, natDegree_polyOfCoeffs N c, ?_⟩
  ext j
  rw [coeff_map, RingHom.comp_apply, coeff_polyOfCoeffs]
  change algebraMap F E ((if j < N then c j else if j = N then 1 else 0 : 𝒪[F]) : F) = gE.coeff j
  by_cases hjN : j < N
  · simp [hjN, hc j]
  · by_cases heq : j = N
    · subst heq
      have h1 : gE.coeff N = 1 := hgE_mon_deg.2 ▸ hgE_mon_deg.1.coeff_natDegree
      simp [h1]
    · have hgt : gE.natDegree < j := by omega
      simp [hjN, heq, coeff_eq_zero_of_natDegree_lt hgt]

private theorem card_quotient_maximalIdeal_pow_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra (v.adicCompletion K) E] [ValuativeExtension (v.adicCompletion K) E] (l : ℕ) :
    Nat.card (𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l) =
      Ideal.absNorm v.asIdeal ^ (TauCeti.inertiaDegree (v.adicCompletion K) E * l) := by
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
    TauCeti.natCard_residueField (v.adicCompletion K) E,
    v.natCard_residueField_adicCompletion_eq_absNorm, ← pow_mul]

private theorem card_fiber_quotient_factor {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra (v.adicCompletion K) E] [ValuativeExtension (v.adicCompletion K) E]
    {l k : ℕ} (hlk : l ≤ k) (z : 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l) :
    let Qk := 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ k
    let φ : Qk →+* 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l :=
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hlk)
    Nat.card {y : Qk // φ y = z} =
      Ideal.absNorm v.asIdeal ^ (TauCeti.inertiaDegree (v.adicCompletion K) E * (k - l)) := by
  classical
  intro Qk φ
  let q := Ideal.absNorm v.asIdeal
  let f := TauCeti.inertiaDegree (v.adicCompletion K) E
  have hq : 2 ≤ q := two_le_absNorm v
  have hcard_k : Nat.card Qk = q ^ (f * k) :=
    card_quotient_maximalIdeal_pow_adicCompletion v E k
  have hcard_l : Nat.card (𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l) = q ^ (f * l) :=
    card_quotient_maximalIdeal_pow_adicCompletion v E l
  have hfin_k : Finite Qk := Nat.finite_of_card_ne_zero (hcard_k ▸ pow_ne_zero _ (by omega))
  have hfin_l : Finite (𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l) :=
    Nat.finite_of_card_ne_zero (hcard_l ▸ pow_ne_zero _ (by omega))
  let _ := Fintype.ofFinite Qk
  let _ := Fintype.ofFinite (𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l)
  have hsurj : Function.Surjective φ := Ideal.Quotient.factor_surjective _
  have hfib_eq : ∀ z₁ z₂ : 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l,
      (Finset.univ.filter fun y : Qk ↦ φ y = z₁).card =
        (Finset.univ.filter fun y : Qk ↦ φ y = z₂).card := by
    intro z₁ z₂
    obtain ⟨y₁, rfl⟩ := hsurj z₁
    obtain ⟨y₂, rfl⟩ := hsurj z₂
    refine Finset.card_bij (fun y _ ↦ y - y₁ + y₂) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [map_add, map_sub, hy, sub_self, zero_add]
    · intro a₁ _ a₂ _ h
      simpa using congrArg (· - y₂ + y₁) h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨y - y₂ + y₁, by rw [map_add, map_sub, hy, sub_self, zero_add], by ring⟩
  have htot : Fintype.card Qk =
      Fintype.card (𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l) *
        (Finset.univ.filter fun y : Qk ↦ φ y = z).card := by
    rw [← Finset.card_univ (α := Qk), Finset.card_eq_sum_card_fiberwise (f := φ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hsum : ∑ w : 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l,
        (Finset.univ.filter fun y : Qk ↦ φ y = w).card =
        ∑ _w : 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l,
          (Finset.univ.filter fun y : Qk ↦ φ y = z).card :=
      Finset.sum_congr rfl fun w _ ↦ hfib_eq w z
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card] at hcard_k
  rw [Nat.card_eq_fintype_card] at hcard_l
  rw [hcard_k, hcard_l] at htot
  have hpow : q ^ (f * k) = q ^ (f * l) * q ^ (f * (k - l)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hlk]
  have hfilt : (Finset.univ.filter fun y : Qk ↦ φ y = z).card = q ^ (f * (k - l)) :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) (htot.symm.trans hpow)
  let s := Finset.univ.filter fun y : Qk ↦ φ y = z
  have hcongr : {y : Qk // φ y = z} ≃ s :=
    { toFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
      invFun := fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hcongr, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hfilt

private theorem sum_ico_one_lt_eq_nat {n k : ℕ} (hn : n < k) :
    ∑ l ∈ Finset.Ico 1 k, (if l ≤ n then (1 : ℕ) else 0) = n := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Ico 1 k).filter (fun l ↦ l ≤ n) = Finset.Ico 1 (n + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hfilt, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

private theorem sum_addVal_sub_le {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra (v.adicCompletion K) E] [ValuativeExtension (v.adicCompletion K) E]
    (d k c : ℕ) (hd_pos : 0 < d) (hc_pos : 0 < c)
    (A' A_tilde : Finset 𝒪[E]) (hsub : A_tilde ⊆ A')
    (hcard_d : ∀ y : 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ k,
      let _ := Classical.propDecidable
      (A'.filter fun a ↦ Ideal.Quotient.mk _ a = y).card = d)
    (hinj : Set.InjOn (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ (k + c))) A')
    {α : 𝒪[E]} (hα : α ∈ A_tilde) :
    addVal E ((∏ β ∈ A_tilde, (X - C (β : E))).derivative.eval (α : E)) ≤
      (((d : ℤ) * (∑ j ∈ Finset.range k,
        (Ideal.absNorm v.asIdeal : ℤ) ^ (TauCeti.inertiaDegree (v.adicCompletion K) E * j) +
        (c : ℤ)) - 1 : ℤ) : WithTop ℤ) := by
  classical
  let q := Ideal.absNorm v.asIdeal
  let f := TauCeti.inertiaDegree (v.adicCompletion K) E
  have hq : 2 ≤ q := two_le_absNorm v
  have hf : 0 < f := TauCeti.inertiaDegree_pos
  have hcoe_inj : Function.Injective (fun β : 𝒪[E] ↦ (β : E)) := Subtype.coe_injective
  have hprod_eq : ∏ β ∈ A_tilde, (X - C (β : E)) =
      ∏ β ∈ A_tilde.image (fun β : 𝒪[E] ↦ (β : E)), (X - C β) := by
    symm; exact Finset.prod_image (f := fun β : E ↦ X - C β) fun _ _ _ _ h ↦ hcoe_inj h
  have hder_eq : (∏ β ∈ A_tilde, (X - C (β : E))).derivative.eval (α : E) =
      ∏ β ∈ A_tilde.erase α, ((α : E) - (β : E)) := by
    have hderiv := derivative_eval_prod_X_sub_C
      (A_tilde.image (fun β : 𝒪[E] ↦ (β : E))) (Finset.mem_image_of_mem _ hα)
    rw [← hprod_eq] at hderiv
    rw [hderiv]
    symm
    refine Finset.prod_bij (fun (β : 𝒪[E]) _ ↦ (β : E))
      (fun β hβ ↦ Finset.mem_erase.mpr
        ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hβ).1,
          Finset.mem_image_of_mem _ (Finset.mem_erase.mp hβ).2⟩)
      (fun _ _ _ _ h ↦ hcoe_inj h)
      (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hz_ne, hz_mem⟩ := Finset.mem_erase.mp hz
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hz_mem
    exact ⟨β, Finset.mem_erase.mpr ⟨fun h ↦ hz_ne (congrArg Subtype.val h), hβ⟩, rfl⟩
  rw [hder_eq, addVal_prod]
  have hle_A' : ∑ β ∈ A_tilde.erase α, addVal E ((α : E) - (β : E)) ≤
      ∑ β ∈ A'.erase α, addVal E ((α : E) - (β : E)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase α hsub) fun β _ _ ↦
      (mem_integer_iff_zero_le_addVal (((α - β : 𝒪[E]) : E))).1 (α - β).2
  let πk : 𝒪[E] →+* 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ k :=
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ k)
  let S₁ := (A'.erase α).filter (fun β ↦ πk β = πk α)
  let S₂ := (A'.erase α).filter (fun β ↦ πk β ≠ πk α)
  have hsplit_sum := (Finset.sum_filter_add_sum_filter_not (A'.erase α) (fun β ↦ πk β = πk α)
    (fun β ↦ addVal E ((α : E) - (β : E)))).symm
  have hS₁_card : S₁.card = d - 1 := by
    let F0 := let _ := Classical.propDecidable; A'.filter fun a ↦ Ideal.Quotient.mk _ a = πk α
    have hcard : F0.card = d := hcard_d (πk α)
    have hmem : α ∈ F0 := Finset.mem_filter.mpr ⟨hsub hα, rfl⟩
    have hcongr : S₁ ≃ F0.erase α :=
      { toFun := fun β ↦ ⟨β.1, by
          have h := Finset.mem_filter.mp β.2
          exact Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp h.1).1,
              Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h.1).2, h.2⟩⟩⟩
        invFun := fun β ↦ ⟨β.1, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp β.2).1, (Finset.mem_filter.mp (Finset.mem_erase.mp β.2).2).1⟩,
            (Finset.mem_filter.mp (Finset.mem_erase.mp β.2).2).2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have her : (F0.erase α).card + 1 = F0.card := Finset.card_erase_add_one hmem
    rw [← Fintype.card_coe S₁, Fintype.card_congr hcongr, Fintype.card_coe]
    omega
  have hS₁_bound : ∑ β ∈ S₁, addVal E ((α : E) - (β : E)) ≤
      ((((d : ℤ) - 1) * ((k : ℤ) + (c : ℤ) - 1) : ℤ) : WithTop ℤ) := by
    have hsum_le : ∑ β ∈ S₁, addVal E ((α : E) - (β : E)) ≤
        ∑ _β ∈ S₁, (((k : ℤ) + (c : ℤ) - 1 : ℤ) : WithTop ℤ) := by
      refine Finset.sum_le_sum fun β hβ ↦ ?_
      obtain ⟨hβα, hβA'⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hβ).1
      have hmk_ne : IsDiscreteValuationRing.addVal 𝒪[E] (α - β) < ((k + c : ℕ) : ℕ∞) :=
        not_le.mp fun h ↦ hβα (hinj (hsub hα) hβA'
          (TauCeti.IsDiscreteValuationRing.quotient_mk_eq_iff_le_addVal.mpr h)).symm
      have hlt_E := (addVal_coe_lt_natCast_iff (α - β) (k + c)).2 hmk_ne
      cases hv : addVal E ((α : E) - (β : E)) with
      | top => simp [hv] at hlt_E
      | coe w =>
        change addVal E ((α : E) - (β : E)) < (((k + c : ℕ) : ℤ) : WithTop ℤ) at hlt_E
        rw [hv, WithTop.coe_lt_coe] at hlt_E
        rw [WithTop.coe_le_coe]; omega
    rw [Finset.sum_const, hS₁_card, nsmul_coe_withTop,
      show ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 by omega] at hsum_le
    exact hsum_le
  have hS₂_eq : ∑ β ∈ S₂, addVal E ((α : E) - (β : E)) =
      (((d * ∑ l ∈ Finset.Ico 1 k, (q ^ (f * (k - l)) - 1) : ℕ) : ℤ) : WithTop ℤ) := by
    let v_nat : 𝒪[E] → ℕ := fun β ↦ (IsDiscreteValuationRing.addVal 𝒪[E] (α - β)).toNat
    have hβ_lt : ∀ β ∈ S₂, v_nat β < k ∧
        addVal E ((α : E) - (β : E)) = ((v_nat β : ℤ) : WithTop ℤ) := by
      intro β hβ
      have hnot_mem : α - β ∉ IsLocalRing.maximalIdeal 𝒪[E] ^ k :=
        fun h ↦ (Finset.mem_filter.mp hβ).2 (Ideal.Quotient.eq.mpr h).symm
      rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, not_le] at hnot_mem
      have hsub_ne := IsDiscreteValuationRing.addVal_eq_top_iff.not.1 hnot_mem.ne_top
      refine ⟨ENat.natCast_lt_natCast.mp ?_, addVal_coe_toNat hsub_ne⟩
      simpa [v_nat, ENat.natCast_toNat hnot_mem.ne_top] using hnot_mem
    have hsum_cast : ∑ β ∈ S₂, addVal E ((α : E) - (β : E)) =
        (((∑ β ∈ S₂, v_nat β : ℕ) : ℤ) : WithTop ℤ) := by
      rw [Finset.sum_congr rfl fun β hβ ↦ (hβ_lt β hβ).2]
      clear hβ_lt
      induction S₂ using Finset.induction_on with
      | empty => simp
      | insert β s hβ ih =>
        rw [Finset.sum_insert hβ, Finset.sum_insert hβ, ih, Nat.cast_add, WithTop.coe_add]
    rw [hsum_cast]
    congr 2
    have hsum_ico : ∑ β ∈ S₂, v_nat β =
        ∑ β ∈ S₂, ∑ l ∈ Finset.Ico 1 k,
          if Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ l) β =
            Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ l) α then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [← sum_ico_one_lt_eq_nat (hβ_lt β hβ).1]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hiff : l ≤ v_nat β ↔
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ l) β =
            Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ l) α := by
        rw [eq_comm, TauCeti.IsDiscreteValuationRing.quotient_mk_eq_iff_le_addVal]
        have hnot_mem : α - β ∉ IsLocalRing.maximalIdeal 𝒪[E] ^ k :=
          fun h ↦ (Finset.mem_filter.mp hβ).2 (Ideal.Quotient.eq.mpr h).symm
        rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, not_le] at hnot_mem
        rw [← ENat.natCast_toNat hnot_mem.ne_top]
        exact Nat.cast_le.symm
      simp [hiff]
    rw [hsum_ico, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id]
    obtain ⟨hl1, hlk⟩ := Finset.mem_Ico.mp hl
    let Qk := 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ k
    let φ : Qk →+* 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ l :=
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hlk.le)
    have hcard_k : Nat.card Qk = q ^ (f * k) :=
      card_quotient_maximalIdeal_pow_adicCompletion v E k
    have hfin_k : Finite Qk := Nat.finite_of_card_ne_zero (hcard_k ▸ pow_ne_zero _ (by omega))
    let _ := Fintype.ofFinite Qk
    let z := Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ l) α
    let Fz : Finset Qk := Finset.univ.filter fun y ↦ φ y = z
    have hFz_card : Fz.card = q ^ (f * (k - l)) := by
      have hnat := card_fiber_quotient_factor v E hlk.le z
      let s := {y : Qk // φ y = z}
      have hcongr : Fz ≃ s :=
        { toFun := fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
          invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_coe Fz, Fintype.card_congr hcongr, ← Nat.card_eq_fintype_card]
      exact hnat
    let Yl : Finset Qk := Fz.erase (πk α)
    have hYl_card : Yl.card = q ^ (f * (k - l)) - 1 := by
      have her : (Fz.erase (πk α)).card + 1 = Fz.card :=
        Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      change Yl.card + 1 = Fz.card at her
      omega
    let Tl := S₂.filter fun β ↦ Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ l) β = z
    have hTl_eq : Tl = A'.filter fun β ↦ πk β ∈ Yl := by
      ext β
      simp only [Tl, S₂, Yl, Fz, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨_, hβA'⟩, hπ_ne⟩, hφ⟩
        refine ⟨hβA', hπ_ne, ?_⟩
        rwa [Ideal.Quotient.factor_mk]
      · rintro ⟨hβA', hπ_ne, hφ⟩
        refine ⟨⟨⟨fun h ↦ hπ_ne (congrArg πk h), hβA'⟩, hπ_ne⟩, ?_⟩
        change φ (πk β) = z at hφ; rwa [Ideal.Quotient.factor_mk] at hφ
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := A'.filter fun β ↦ πk β ∈ Yl) (f := πk) (t := Yl)
      (fun _ hβ ↦ (Finset.mem_filter.mp hβ).2)
    have hfib_d : ∀ y ∈ Yl, ((A'.filter fun β ↦ πk β ∈ Yl).filter fun β ↦ πk β = y).card = d := by
      intro y hy
      let Fy := let _ := Classical.propDecidable; A'.filter fun a ↦ Ideal.Quotient.mk _ a = y
      have hcard : Fy.card = d := hcard_d y
      have hcongr : ((A'.filter fun β ↦ πk β ∈ Yl).filter fun β ↦ πk β = y) ≃ Fy :=
        { toFun := fun β ↦ ⟨β.1, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp β.2).1).1,
              (Finset.mem_filter.mp β.2).2⟩⟩
          invFun := fun β ↦ ⟨β.1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp β.2).1,
              by rw [(Finset.mem_filter.mp β.2).2]; exact hy⟩,
              (Finset.mem_filter.mp β.2).2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_coe, Fintype.card_congr hcongr, Fintype.card_coe]
      exact hcard
    change Tl.card = d * (q ^ (f * (k - l)) - 1)
    rw [hTl_eq, hfib, Finset.sum_congr rfl hfib_d, Finset.sum_const, hYl_card, smul_eq_mul,
      mul_comm]
  have hcomb_int : ((d : ℤ) - 1) * ((k : ℤ) + (c : ℤ) - 1) +
      ((d * ∑ l ∈ Finset.Ico 1 k, (q ^ (f * (k - l)) - 1) : ℕ) : ℤ) ≤
      (d : ℤ) * (∑ j ∈ Finset.range k, (q : ℤ) ^ (f * j) + (c : ℤ)) - 1 := by
    have hsum_ico_int : ((∑ l ∈ Finset.Ico 1 k, (q ^ (f * (k - l)) - 1) : ℕ) : ℤ) =
        ∑ j ∈ Finset.range k, (q : ℤ) ^ (f * j) - (k : ℤ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · rw [Nat.cast_sum]
        have hcast2 : ∑ l ∈ Finset.Ico 1 k, (((q ^ (f * (k - l)) - 1 : ℕ) : ℤ)) =
            ∑ l ∈ Finset.Ico 1 k, ((q : ℤ) ^ (f * (k - l)) - 1) :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [Int.ofNat_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one]
        have hbij : ∑ l ∈ Finset.Ico 1 k, ((q : ℤ) ^ (f * (k - l)) - 1) =
            ∑ m ∈ Finset.Ico 1 k, ((q : ℤ) ^ (f * m) - 1) :=
          Finset.sum_bij (fun l _ ↦ k - l)
            (fun l hl ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hl).2; omega,
              by have := (Finset.mem_Ico.mp hl).1; omega⟩)
            (fun l₁ hl₁ l₂ hl₂ h ↦ by
              have := (Finset.mem_Ico.mp hl₁).2; have := (Finset.mem_Ico.mp hl₂).2; omega)
            (fun m hm ↦ ⟨k - m, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm).2; omega,
              by have := (Finset.mem_Ico.mp hm).1; omega⟩,
              by have := (Finset.mem_Ico.mp hm).2; omega⟩)
            (fun _ _ ↦ rfl)
        have hrange : ∑ j ∈ Finset.range k, (q : ℤ) ^ (f * j) =
            1 + ∑ m ∈ Finset.Ico 1 k, (q : ℤ) ^ (f * m) := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk_pos]
          simp
        rw [hcast2, hbij, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
          show (k - 1) • (1 : ℤ) = ((k - 1 : ℕ) : ℤ) by simp, hrange,
          show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]
        ring
    rw [Nat.cast_mul, hsum_ico_int]
    have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
    have hc1 : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc_pos
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    linarith
  calc
    ∑ β ∈ A_tilde.erase α, addVal E ((α : E) - (β : E))
        ≤ ∑ β ∈ A'.erase α, addVal E ((α : E) - (β : E)) := hle_A'
    _ = (∑ β ∈ S₁, addVal E ((α : E) - (β : E))) +
          (∑ β ∈ S₂, addVal E ((α : E) - (β : E))) := hsplit_sum
    _ ≤ ((((d : ℤ) - 1) * ((k : ℤ) + (c : ℤ) - 1) : ℤ) : WithTop ℤ) +
          (((d * ∑ l ∈ Finset.Ico 1 k, (q ^ (f * (k - l)) - 1) : ℕ) : ℤ) : WithTop ℤ) :=
        add_le_add hS₁_bound hS₂_eq.le
    _ = ((((d : ℤ) - 1) * ((k : ℤ) + (c : ℤ) - 1) +
          ((d * ∑ l ∈ Finset.Ico 1 k, (q ^ (f * (k - l)) - 1) : ℕ) : ℤ) : ℤ) : WithTop ℤ) :=
        (WithTop.coe_add _ _).symm
    _ ≤ (((d : ℤ) * (∑ j ∈ Finset.range k, (q : ℤ) ^ (f * j) + (c : ℤ)) - 1 : ℤ) :
          WithTop ℤ) :=
        WithTop.coe_le_coe.2 hcomb_int

/-- **Galois-invariant local polynomial approximation**: for a finite place `v` of a number field
`K` with residue norm `q`, a finite Galois extension `E / K_v` with ramification index `e`,
inertia degree `f`, and residue prime `p`, a positive multiple `d` of `#Gal(E / K_v)`,
`r ≤ q ^ (f * k)`, and `c ≥ e * (d + #Gal(E / K_v) + e_p / (p - 1) + 1)`, there exist a monic
polynomial `g_i ∈ (𝓞 K)[X]` of degree `d * r` and a `d * r`-element root set `A_i ⊆ 𝒪[E]` of
`g_i` such that `g_i` splits over `E`, `addVal E (α - β) < k + c` for all distinct `α, β ∈ A_i`,
and `addVal E (g_i'(α)) ≤ d * ((q ^ (f * k) - 1) / (q ^ f - 1) + c)` for all `α ∈ A_i`. -/
theorem claim_local_polynomial {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra (v.adicCompletion K) E] [ValuativeExtension (v.adicCompletion K) E]
    [Module.Finite (v.adicCompletion K) E] [IsGalois (v.adicCompletion K) E]
    (d k c r : ℕ) (hd_pos : 0 < d)
    (hd_dvd : Nat.card (AlgEquiv (v.adicCompletion K) E E) ∣ d)
    (hr_le : r ≤ Ideal.absNorm v.asIdeal ^ (TauCeti.inertiaDegree (v.adicCompletion K) E * k))
    (hc : (TauCeti.ramificationIndex (v.adicCompletion K) E : ℝ) *
      ((d : ℝ) + (Nat.card (AlgEquiv (v.adicCompletion K) E E) : ℝ) +
        (v.asIdeal.ramificationIdx ℤ : ℝ) / ((primeUnder v : ℝ) - 1) + 1) ≤ (c : ℝ)) :
    ∃ (g_i : (𝓞 K)[X]) (A_i : Finset E),
      g_i.Monic ∧
      g_i.natDegree = d * r ∧
      A_i.card = d * r ∧
      (∀ α ∈ A_i, α ∈ 𝒪[E]) ∧
      (∀ α ∈ A_i, (g_i.map ((algebraMap (v.adicCompletion K) E).comp
        (algebraMap (𝓞 K) (v.adicCompletion K)))).IsRoot α) ∧
      (g_i.map ((algebraMap (v.adicCompletion K) E).comp
        (algebraMap (𝓞 K) (v.adicCompletion K)))).Splits ∧
      (∀ α ∈ A_i, ∀ β ∈ A_i, α ≠ β →
        addVal E (α - β) < ((k + c : ℤ) : WithTop ℤ)) ∧
      (∀ α ∈ A_i,
        addVal E ((g_i.map ((algebraMap (v.adicCompletion K) E).comp
          (algebraMap (𝓞 K) (v.adicCompletion K)))).derivative.eval α) ≤
          (((d * (∑ j ∈ Finset.range k,
            Ideal.absNorm v.asIdeal ^ (TauCeti.inertiaDegree (v.adicCompletion K) E * j) +
            c) : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ α ∈ A_i,
        addVal E ((g_i.map ((algebraMap (v.adicCompletion K) E).comp
          (algebraMap (𝓞 K) (v.adicCompletion K)))).derivative.eval α) ≤
          (((d * ((Ideal.absNorm v.asIdeal ^
            (TauCeti.inertiaDegree (v.adicCompletion K) E * k) - 1) /
            (Ideal.absNorm v.asIdeal ^ TauCeti.inertiaDegree (v.adicCompletion K) E - 1) +
            c) : ℕ) : ℤ) : WithTop ℤ)) := by
  classical
  let F := v.adicCompletion K
  let p := primeUnder v
  let e := TauCeti.ramificationIndex F E
  let f := TauCeti.inertiaDegree F E
  let q := Ideal.absNorm v.asIdeal
  let _ : Algebra ℚ_[p] E := Algebra.compHom E (algebraMap ℚ_[p] F)
  have _ : IsScalarTower ℚ_[p] F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite ℚ_[p] E := Module.Finite.trans (R := ℚ_[p]) F E
  have _ : ValuativeExtension ℚ_[p] E := ValuativeExtension.trans ℚ_[p] F E
  let _ : TauCeti.FinitePadicExtension E p := TauCeti.FinitePadicExtension.ofInstances E p
  obtain ⟨c₀, hc₀_rep, hc₀_bd⟩ := prop_galois_representatives_padic p F E hd_dvd
  have hc₀_le : c₀ ≤ c := by
    rw [absoluteRamificationIndex_adicCompletion v] at hc₀_bd
    exact_mod_cast hc₀_bd.trans hc
  have hc_pos : 0 < c := by
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by
      exact_mod_cast TauCeti.ramificationIndex_pos (K := F) (L := E)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hG1 : (1 : ℝ) ≤ (Nat.card (E ≃ₐ[F] E) : ℝ) := by
      exact_mod_cast Nat.card_pos (α := E ≃ₐ[F] E)
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (primeUnder_prime v).one_lt
    have hep0 : 0 ≤ (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1) :=
      div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hp1).le
    have hc3 : (3 : ℝ) ≤ (c : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (0 : ℝ) < (c : ℝ))
  obtain ⟨A', hA'G, hA'orb, hA'card, hA'inj⟩ := hc₀_rep k
  have hA'inj_c := injOn_quotient_mk_of_le hc₀_le hA'inj
  have hA'_card : A'.card = d * q ^ (f * k) := by
    let Qk := 𝒪[E] ⧸ IsLocalRing.maximalIdeal 𝒪[E] ^ k
    have hq2 : 2 ≤ q := two_le_absNorm v
    have hQk_card : Nat.card Qk = q ^ (f * k) :=
      card_quotient_maximalIdeal_pow_adicCompletion v E k
    have hfin_Qk : Finite Qk := Nat.finite_of_card_ne_zero (hQk_card ▸ pow_ne_zero _ (by omega))
    let _ := Fintype.ofFinite Qk
    rw [Finset.card_eq_sum_card_fiberwise
      (f := Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E] ^ k)) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _),
      Finset.sum_congr rfl fun y _ ↦ hA'card y, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, hQk_card, mul_comm]
  let _ := Fintype.ofFinite (E ≃ₐ[F] E)
  obtain ⟨A_tilde, hA_tilde_sub, hA_tilde_card, hA_tilde_inv⟩ :=
    exists_invariant_subset_card A' hA'G hA'orb hA'_card hd_dvd hr_le
  obtain ⟨P_F, hP_F_mon, hP_F_deg, hP_F_map⟩ :=
    exists_integer_poly_of_invariant F E A_tilde hA_tilde_inv
  rw [hA_tilde_card] at hP_F_deg
  let N := d * r
  let b : ℤ := (k : ℤ) + (c : ℤ) - 1
  have hb_nonneg : 0 ≤ b := by omega
  let S_sum : ℤ := ∑ j ∈ Finset.range k, (q : ℤ) ^ (f * j)
  let U : ℤ := (d : ℤ) * (S_sum + (c : ℤ))
  have hS_nonneg : 0 ≤ S_sum := Finset.sum_nonneg fun j _ ↦ pow_nonneg (Nat.cast_nonneg q) _
  have hU_nonneg : 0 ≤ U :=
    mul_nonneg (Nat.cast_nonneg d) (add_nonneg hS_nonneg (Nat.cast_nonneg c))
  let M : ℤ := U + b
  let N_approx : ℕ := M.toNat
  have hN_approx : (N_approx : ℤ) = M := Int.toNat_of_nonneg (add_nonneg hU_nonneg hb_nonneg)
  have hex_coeff : ∀ j : ℕ, ∃ a : 𝓞 K,
      Valued.v (((P_F.coeff j : 𝒪[F]) : F) - algebraMap (𝓞 K) F a) ≤
        WithZero.exp (-(N_approx : ℤ)) := fun j ↦ by
    obtain ⟨a, ha⟩ := v.exists_valued_sub_le (v.integerEquivAdicCompletionIntegers (P_F.coeff j))
      N_approx
    rw [v.coe_integerEquivAdicCompletionIntegers] at ha
    exact ⟨a, ha⟩
  choose a_coeff ha_coeff using hex_coeff
  let g_i : (𝓞 K)[X] := polyOfCoeffs N a_coeff
  have hg_i_mon : g_i.Monic := monic_polyOfCoeffs N a_coeff
  have hg_i_deg : g_i.natDegree = N := natDegree_polyOfCoeffs N a_coeff
  let φK : 𝓞 K →+* E := (algebraMap F E).comp (algebraMap (𝓞 K) F)
  let φF : 𝒪[F] →+* E := (algebraMap F E).comp (algebraMap 𝒪[F] F)
  let P := P_F.map φF
  let Q := g_i.map φK
  have hP_mon : P.Monic := hP_F_mon.map φF
  have hP_deg : P.natDegree = N := (hP_F_mon.natDegree_map φF).trans hP_F_deg
  have hQ_mon : Q.Monic := hg_i_mon.map φK
  have hQ_deg : Q.natDegree = N := (hg_i_mon.natDegree_map φK).trans hg_i_deg
  have hcoe_inj : Function.Injective (fun α : 𝒪[E] ↦ (α : E)) := Subtype.coe_injective
  let A_E : Finset E := A_tilde.image (fun α : 𝒪[E] ↦ (α : E))
  have hA_E_card : A_E.card = N :=
    (Finset.card_image_of_injective A_tilde hcoe_inj).trans hA_tilde_card
  have hA_E_int : ∀ α ∈ A_E, α ∈ 𝒪[E] := by
    intro α hα; obtain ⟨α₀, _, rfl⟩ := Finset.mem_image.mp hα; exact α₀.2
  have hA_E_root : ∀ α ∈ A_E, P.IsRoot α := by
    intro α hα; obtain ⟨α₀, hα₀, rfl⟩ := Finset.mem_image.mp hα
    rw [IsRoot.def, show P = ∏ β ∈ A_tilde, (X - C (β : E)) from hP_F_map, eval_prod]
    exact Finset.prod_eq_zero hα₀ (by simp)
  have hb_sep : ∀ α ∈ A_E, ∀ β ∈ A_E, α ≠ β → addVal E (α - β) ≤ (b : WithTop ℤ) := by
    intro α hα β hβ hne
    obtain ⟨α₀, hα₀, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
    have hmk_ne : IsDiscreteValuationRing.addVal 𝒪[E] (α₀ - β₀) < ((k + c : ℕ) : ℕ∞) :=
      not_le.mp fun h ↦ hne (congrArg Subtype.val (hA'inj_c (hA_tilde_sub hα₀) (hA_tilde_sub hβ₀)
        (TauCeti.IsDiscreteValuationRing.quotient_mk_eq_iff_le_addVal.mpr h)))
    have hlt_E := (addVal_coe_lt_natCast_iff (α₀ - β₀) (k + c)).2 hmk_ne
    cases hv : addVal E ((α₀ : E) - (β₀ : E)) with
    | top => simp [hv] at hlt_E
    | coe w =>
      change addVal E ((α₀ : E) - (β₀ : E)) < (((k + c : ℕ) : ℤ) : WithTop ℤ) at hlt_E
      rw [hv, WithTop.coe_lt_coe] at hlt_E
      rw [WithTop.coe_le_coe]; omega
  have hM_coeff : ∀ j : ℕ, (M : WithTop ℤ) ≤ addVal E ((Q - P).coeff j) := by
    intro j
    rw [coeff_sub]
    by_cases hjN : j < N
    · have hQ_j : Q.coeff j = φK (a_coeff j) := by simp [Q, g_i, coeff_polyOfCoeffs, hjN]
      rw [hQ_j, coeff_map]
      let y_j : 𝒪[F] := ⟨algebraMap (𝓞 K) F (a_coeff j),
        v.algebraMap_mem_integer_adicCompletion (K := K) (a_coeff j)⟩
      let diff_F : 𝒪[F] := y_j - P_F.coeff j
      have hval_F : Valued.v (diff_F : F) ≤ WithZero.exp (-(N_approx : ℤ)) := by
        change Valued.v (algebraMap (𝓞 K) F (a_coeff j) - ((P_F.coeff j : 𝒪[F]) : F)) ≤ _
        rw [Valuation.map_sub_swap]
        exact ha_coeff j
      have hle_F := TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.1
        ((v.mem_maximalIdeal_integer_pow_iff (K := K) (x := diff_F)).2 hval_F)
      have hle_E : ((e * N_approx : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal 𝒪[E] (algebraMap 𝒪[F] 𝒪[E] diff_F) := by
        rw [TauCeti.addVal_algebraMap, nsmul_eq_mul, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hle_F zero_le
      have hN_le_eN : (N_approx : ℕ∞) ≤ ((e * N_approx : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.le_mul_of_pos_left N_approx
          (TauCeti.ramificationIndex_pos (K := F) (L := E))
      have hcoe_diff : ((algebraMap 𝒪[F] 𝒪[E] diff_F : 𝒪[E]) : E) =
          φK (a_coeff j) - φF (P_F.coeff j) := by
        rw [Valuation.HasExtension.val_algebraMap]
        exact map_sub (algebraMap F E) _ _
      rw [← hN_approx, ← hcoe_diff, natCast_le_addVal_coe_iff]
      exact hN_le_eN.trans hle_E
    · by_cases heq : j = N
      · subst heq
        rw [← hQ_deg, hQ_mon.coeff_natDegree, hQ_deg, ← hP_deg, hP_mon.coeff_natDegree, sub_self,
          addVal_zero]
        exact le_top
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j),
          coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j), sub_self, addVal_zero]
        exact le_top
  have hder_P_le : ∀ α ∈ A_E, addVal E (P.derivative.eval α) ≤ ((U - 1 : ℤ) : WithTop ℤ) := by
    intro α hα; obtain ⟨α₀, hα₀, rfl⟩ := Finset.mem_image.mp hα
    rw [show P = ∏ β ∈ A_tilde, (X - C (β : E)) from hP_F_map]
    exact sum_addVal_sub_le v E d k c hd_pos hc_pos A' A_tilde hA_tilde_sub hA'card hA'inj_c hα₀
  have hM_lt : ∀ α ∈ A_E, addVal E (P.derivative.eval α) + (b : WithTop ℤ) < (M : WithTop ℤ) :=
    fun α hα ↦ (add_le_add (hder_P_le α hα) le_rfl).trans_lt
      (by rw [← WithTop.coe_add, WithTop.coe_lt_coe]; dsimp [M]; omega)
  have hM_one : ∀ α ∈ A_E, addVal E (P.derivative.eval α) + 1 ≤ (M : WithTop ℤ) :=
    fun α hα ↦ (add_le_add (hder_P_le α hα) le_rfl).trans
      (by have h1 : (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) := rfl
          rw [h1, ← WithTop.coe_add, WithTop.coe_le_coe]; dsimp [M]; omega)
  obtain ⟨fn, hfn_inj, hfn_root, hfn_val, hfn_diff, _, hQ_splits, hQ_der⟩ :=
    roots_of_congruent_monic_poly P Q N hP_mon hQ_mon hP_deg hQ_deg A_E hA_E_card hA_E_int
      hA_E_root b M hb_sep hM_coeff hM_lt hM_one
  let A_i : Finset E := Finset.univ.image fn
  have hA_i_card : A_i.card = d * r := by
    rw [Finset.card_image_of_injective _ hfn_inj, Finset.card_univ, Fintype.card_coe, hA_E_card]
  have hA_i_int : ∀ α ∈ A_i, α ∈ 𝒪[E] := by
    intro α hα; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hα
    rw [mem_integer_iff_zero_le_addVal, ← sub_add_cancel (fn x) x.1]
    exact (le_min ((WithTop.coe_le_coe.2 hb_nonneg).trans_lt (hfn_val x)).le
      ((mem_integer_iff_zero_le_addVal x.1).1 (hA_E_int x.1 x.2))).trans (addVal_add_min _ _)
  have hA_i_root : ∀ α ∈ A_i, Q.IsRoot α := by
    intro α hα; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hα; exact hfn_root x
  have hA_i_sep : ∀ α ∈ A_i, ∀ β ∈ A_i, α ≠ β →
      addVal E (α - β) < ((k + c : ℤ) : WithTop ℤ) := by
    intro α hα β hβ hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hβ
    have hxy : x ≠ y := fun h ↦ hne (congrArg fn h)
    rw [hfn_diff x y hxy]
    exact (hb_sep x.1 x.2 y.1 y.2 (Subtype.coe_ne_coe.mpr hxy)).trans_lt
      (WithTop.coe_lt_coe.2 (by dsimp [b]; omega))
  have hA_i_der1 : ∀ α ∈ A_i,
      addVal E (Q.derivative.eval α) ≤
        (((d * (∑ j ∈ Finset.range k, q ^ (f * j) + c) : ℕ) : ℤ) : WithTop ℤ) := by
    intro α hα; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hα
    rw [hQ_der x]
    have hU : (U : ℤ) = (((d * (∑ j ∈ Finset.range k, q ^ (f * j) + c) : ℕ) : ℤ)) := by
      dsimp [U, S_sum]; push_cast; rfl
    exact (hder_P_le x.1 x.2).trans (hU ▸ WithTop.coe_le_coe.2 (by omega))
  have hA_i_der2 : ∀ α ∈ A_i,
      addVal E (Q.derivative.eval α) ≤
        (((d * ((q ^ (f * k) - 1) / (q ^ f - 1) + c) : ℕ) : ℤ) : WithTop ℤ) := by
    intro α hα
    have hgeom : ∑ j ∈ Finset.range k, q ^ (f * j) = (q ^ (f * k) - 1) / (q ^ f - 1) :=
      geom_sum_absNorm_eq v E k
    rw [← hgeom]
    exact hA_i_der1 α hα
  exact ⟨g_i, A_i, hg_i_mon, hg_i_deg, hA_i_card, hA_i_int, hA_i_root, hQ_splits, hA_i_sep,
    hA_i_der1, hA_i_der2⟩

end LocalApproximation

/-! ### Local Root Lifting for Congruent Integral Polynomials -/

section CongruenceLifting

private theorem le_addVal_map_sub_of_mem_asIdeal_pow {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra (v.adicCompletion K) E] [ValuativeExtension (v.adicCompletion K) E]
    {x : 𝓞 K} {m : ℕ} (hx : x ∈ v.asIdeal ^ m) :
    ((TauCeti.ramificationIndex (v.adicCompletion K) E * m : ℕ) : WithTop ℤ) ≤
      addVal E (algebraMap (v.adicCompletion K) E (algebraMap (𝓞 K) (v.adicCompletion K) x)) := by
  let F := v.adicCompletion K
  let y : 𝒪[F] := ⟨algebraMap (𝓞 K) F x, v.algebraMap_mem_integer_adicCompletion (K := K) x⟩
  have hval_F : Valued.v (y : F) ≤ WithZero.exp (-(m : ℤ)) :=
    (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := K)).1 hx
  have hle_F := TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.1
    ((v.mem_maximalIdeal_integer_pow_iff (K := K) (x := y)).2 hval_F)
  have hle_E : ((TauCeti.ramificationIndex F E * m : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal 𝒪[E] (algebraMap 𝒪[F] 𝒪[E] y) := by
    rw [TauCeti.addVal_algebraMap, nsmul_eq_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hle_F zero_le
  have hcoe : ((algebraMap 𝒪[F] 𝒪[E] y : 𝒪[E]) : E) =
      algebraMap F E (algebraMap (𝓞 K) F x) := by
    rw [Valuation.HasExtension.val_algebraMap]
  rw [← hcoe]
  exact (natCast_le_addVal_coe_iff (algebraMap 𝒪[F] 𝒪[E] y)
    (TauCeti.ramificationIndex F E * m)).2 hle_E

/-- **Local root lifting under congruence**: if `g_i ∈ (𝓞 K)[X]` is monic of degree `d * r` with
`d * r` roots `A_i ⊆ E` separated by `addVal E (α - β) < k + c` and derivative valuations bounded
by `d * (∑ j < k, q ^ (f * j) + c)`, and `g ∈ (𝓞 K)[X]` is monic of degree `d * r` satisfying
`g ≡ g_i mod v ^ ((d / e) * (∑ j < k, q ^ (f * j) + k + 2 * c))`, then `g` has `d * r` distinct
roots in `E` and splits over `E`. -/
theorem local_roots_of_congruence {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra (v.adicCompletion K) E] [ValuativeExtension (v.adicCompletion K) E]
    [Module.Finite (v.adicCompletion K) E] [IsGalois (v.adicCompletion K) E]
    {d k c r : ℕ} (hd_pos : 0 < d) (hkc_pos : 0 < k + c)
    (hd_dvd : Nat.card (AlgEquiv (v.adicCompletion K) E E) ∣ d)
    (g_i : (𝓞 K)[X]) (A_i : Finset E)
    (hg_i_mon : g_i.Monic) (hg_i_deg : g_i.natDegree = d * r)
    (hA_i_card : A_i.card = d * r)
    (hA_i_root : ∀ α ∈ A_i, (g_i.map ((algebraMap (v.adicCompletion K) E).comp
      (algebraMap (𝓞 K) (v.adicCompletion K)))).IsRoot α)
    (hA_i_sep : ∀ α ∈ A_i, ∀ β ∈ A_i, α ≠ β →
      addVal E (α - β) < ((k + c : ℤ) : WithTop ℤ))
    (hA_i_der : ∀ α ∈ A_i,
      addVal E ((g_i.map ((algebraMap (v.adicCompletion K) E).comp
        (algebraMap (𝓞 K) (v.adicCompletion K)))).derivative.eval α) ≤
        (((d * (∑ j ∈ Finset.range k,
          Ideal.absNorm v.asIdeal ^ (TauCeti.inertiaDegree (v.adicCompletion K) E * j) +
          c) : ℕ) : ℤ) : WithTop ℤ))
    (g : (𝓞 K)[X]) (hg_mon : g.Monic) (hg_deg : g.natDegree = d * r)
    (hg_cong : ∀ j : ℕ, g.coeff j - g_i.coeff j ∈
      v.asIdeal ^ ((d / TauCeti.ramificationIndex (v.adicCompletion K) E) *
        (∑ j ∈ Finset.range k,
          Ideal.absNorm v.asIdeal ^ (TauCeti.inertiaDegree (v.adicCompletion K) E * j) +
          k + 2 * c))) :
    ∃ A : Finset E,
      A.card = d * r ∧
      (∀ α ∈ A, (g.map ((algebraMap (v.adicCompletion K) E).comp
        (algebraMap (𝓞 K) (v.adicCompletion K)))).IsRoot α) ∧
      (g.map ((algebraMap (v.adicCompletion K) E).comp
        (algebraMap (𝓞 K) (v.adicCompletion K)))).Splits := by
  classical
  let F := v.adicCompletion K
  let e := TauCeti.ramificationIndex F E
  let f := TauCeti.inertiaDegree F E
  let q := Ideal.absNorm v.asIdeal
  let φK : 𝓞 K →+* E := (algebraMap F E).comp (algebraMap (𝓞 K) F)
  let P := g_i.map φK
  let Q := g.map φK
  have hP_mon : P.Monic := hg_i_mon.map φK
  have hQ_mon : Q.Monic := hg_mon.map φK
  have hP_deg : P.natDegree = d * r := (hg_i_mon.natDegree_map φK).trans hg_i_deg
  have hQ_deg : Q.natDegree = d * r := (hg_mon.natDegree_map φK).trans hg_deg
  have hA_i_int : ∀ α ∈ A_i, α ∈ 𝒪[E] := by
    intro α hα
    refine root_mem_integer_of_monic P hP_mon (fun j ↦ ?_) (hA_i_root α hα)
    rw [coeff_map]
    let y : 𝒪[F] := ⟨algebraMap (𝓞 K) F (g_i.coeff j),
      v.algebraMap_mem_integer_adicCompletion (K := K) (g_i.coeff j)⟩
    have hcoe : ((algebraMap 𝒪[F] 𝒪[E] y : 𝒪[E]) : E) = φK (g_i.coeff j) := by
      rw [Valuation.HasExtension.val_algebraMap]; rfl
    exact hcoe ▸ (algebraMap 𝒪[F] 𝒪[E] y).2
  let S := ∑ j ∈ Finset.range k, q ^ (f * j)
  let m_i : ℕ := (d / e) * (S + k + 2 * c)
  have hem_eq : e * m_i = d * (S + k + 2 * c) := by
    dsimp [m_i]
    rw [← mul_assoc, Nat.mul_div_cancel' ((ramificationIndex_dvd_card_aut F E).trans hd_dvd)]
  let b : ℤ := (k : ℤ) + (c : ℤ) - 1
  let M : ℤ := ((e * m_i : ℕ) : ℤ)
  have hM_eq : M = (d : ℤ) * ((S : ℤ) + (k : ℤ) + 2 * (c : ℤ)) := by
    change ((e * m_i : ℕ) : ℤ) = _
    rw [hem_eq]; push_cast; ring
  have hb_sep : ∀ α ∈ A_i, ∀ β ∈ A_i, α ≠ β → addVal E (α - β) ≤ (b : WithTop ℤ) := by
    intro α hα β hβ hne
    have hlt := hA_i_sep α hα β hβ hne
    cases hv : addVal E (α - β) with
    | top => simp [hv] at hlt
    | coe w => rw [hv, WithTop.coe_lt_coe] at hlt; rw [WithTop.coe_le_coe]; omega
  have hM_coeff : ∀ j : ℕ, (M : WithTop ℤ) ≤ addVal E ((Q - P).coeff j) := fun j ↦ by
    rw [coeff_sub, coeff_map, coeff_map, ← map_sub]
    exact le_addVal_map_sub_of_mem_asIdeal_pow v E (hg_cong j)
  have hM_lt : ∀ α ∈ A_i, addVal E (P.derivative.eval α) + (b : WithTop ℤ) < (M : WithTop ℤ) := by
    intro α hα
    have hder : addVal E (P.derivative.eval α) ≤
        (((d : ℤ) * ((S : ℤ) + (c : ℤ)) : ℤ) : WithTop ℤ) := by
      have h := hA_i_der α hα
      change addVal E (P.derivative.eval α) ≤ (((d * (S + c) : ℕ) : ℤ) : WithTop ℤ) at h
      push_cast at h
      exact h
    refine (add_le_add hder le_rfl).trans_lt ?_
    rw [← WithTop.coe_add, WithTop.coe_lt_coe, hM_eq]
    have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
    have hmul : (k : ℤ) + (c : ℤ) ≤ (d : ℤ) * ((k : ℤ) + (c : ℤ)) :=
      le_mul_of_one_le_left (by omega) hd1
    dsimp [b]; linarith
  have hM_one : ∀ α ∈ A_i, addVal E (P.derivative.eval α) + 1 ≤ (M : WithTop ℤ) := by
    intro α hα
    have hder : addVal E (P.derivative.eval α) ≤
        (((d : ℤ) * ((S : ℤ) + (c : ℤ)) : ℤ) : WithTop ℤ) := by
      have h := hA_i_der α hα
      change addVal E (P.derivative.eval α) ≤ (((d * (S + c) : ℕ) : ℤ) : WithTop ℤ) at h
      push_cast at h
      exact h
    refine (add_le_add hder le_rfl).trans ?_
    have h1 : (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) := rfl
    rw [h1, ← WithTop.coe_add, WithTop.coe_le_coe, hM_eq]
    have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
    have hkc1 : (1 : ℤ) ≤ (k : ℤ) + (c : ℤ) := by exact_mod_cast hkc_pos
    have hmul : (1 : ℤ) ≤ (d : ℤ) * ((k : ℤ) + (c : ℤ)) := by nlinarith
    linarith
  obtain ⟨fn, hfn_inj, hfn_root, _, _, _, hQ_splits, _⟩ :=
    roots_of_congruent_monic_poly P Q (d * r) hP_mon hQ_mon hP_deg hQ_deg A_i hA_i_card
      hA_i_int hA_i_root b M hb_sep hM_coeff hM_lt hM_one
  refine ⟨Finset.univ.image fn, ?_, ?_, hQ_splits⟩
  · rw [Finset.card_image_of_injective _ hfn_inj, Finset.card_univ, Fintype.card_coe, hA_i_card]
  · intro α hα; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hα; exact hfn_root x

/-- **Local root lifting under congruence (geometric-quotient form)**: version of
`local_roots_of_congruence` expressing the geometric sum `∑ j < k, q ^ (f * j)` in closed form
`(q ^ (f * k) - 1) / (q ^ f - 1)`. -/
theorem local_roots_of_congruence_div {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra (v.adicCompletion K) E] [ValuativeExtension (v.adicCompletion K) E]
    [Module.Finite (v.adicCompletion K) E] [IsGalois (v.adicCompletion K) E]
    {d k c r : ℕ} (hd_pos : 0 < d) (hkc_pos : 0 < k + c)
    (hd_dvd : Nat.card (AlgEquiv (v.adicCompletion K) E E) ∣ d)
    (g_i : (𝓞 K)[X]) (A_i : Finset E)
    (hg_i_mon : g_i.Monic) (hg_i_deg : g_i.natDegree = d * r)
    (hA_i_card : A_i.card = d * r)
    (hA_i_root : ∀ α ∈ A_i, (g_i.map ((algebraMap (v.adicCompletion K) E).comp
      (algebraMap (𝓞 K) (v.adicCompletion K)))).IsRoot α)
    (hA_i_sep : ∀ α ∈ A_i, ∀ β ∈ A_i, α ≠ β →
      addVal E (α - β) < ((k + c : ℤ) : WithTop ℤ))
    (hA_i_der : ∀ α ∈ A_i,
      addVal E ((g_i.map ((algebraMap (v.adicCompletion K) E).comp
        (algebraMap (𝓞 K) (v.adicCompletion K)))).derivative.eval α) ≤
        (((d * ((Ideal.absNorm v.asIdeal ^
          (TauCeti.inertiaDegree (v.adicCompletion K) E * k) - 1) /
          (Ideal.absNorm v.asIdeal ^ TauCeti.inertiaDegree (v.adicCompletion K) E - 1) +
          c) : ℕ) : ℤ) : WithTop ℤ))
    (g : (𝓞 K)[X]) (hg_mon : g.Monic) (hg_deg : g.natDegree = d * r)
    (hg_cong : ∀ j : ℕ, g.coeff j - g_i.coeff j ∈
      v.asIdeal ^ ((d / TauCeti.ramificationIndex (v.adicCompletion K) E) *
        ((Ideal.absNorm v.asIdeal ^
          (TauCeti.inertiaDegree (v.adicCompletion K) E * k) - 1) /
          (Ideal.absNorm v.asIdeal ^ TauCeti.inertiaDegree (v.adicCompletion K) E - 1) +
          k + 2 * c))) :
    ∃ A : Finset E,
      A.card = d * r ∧
      (∀ α ∈ A, (g.map ((algebraMap (v.adicCompletion K) E).comp
        (algebraMap (𝓞 K) (v.adicCompletion K)))).IsRoot α) ∧
      (g.map ((algebraMap (v.adicCompletion K) E).comp
        (algebraMap (𝓞 K) (v.adicCompletion K)))).Splits := by
  have hgeom := geom_sum_absNorm_eq v E k
  rw [← hgeom] at hA_i_der hg_cong
  exact local_roots_of_congruence v E hd_pos hkc_pos hd_dvd g_i A_i hg_i_mon hg_i_deg
    hA_i_card hA_i_root hA_i_sep hA_i_der g hg_mon hg_deg hg_cong

end CongruenceLifting

end Papers.arxiv_2101_08631
