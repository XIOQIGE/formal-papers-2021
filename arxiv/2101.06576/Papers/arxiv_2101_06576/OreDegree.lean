module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Ruyong Feng, Ziming Li,
   Michael F. Singer, Stephen Watt, "Telescopers for differential forms with one parameter",
   arXiv:2101.06576, https://arxiv.org/abs/2101.06576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Degree Theory, Differential Actions, and Sylvester Matrices for `UniDiffOp`

This module defines the univariate differential operator ring
`UniDiffOp k R δ = TauCeti.OreExtension (AlgHom.id k R) (derivToSigma k R δ)` over a differential
ring `(R, δ)`, establishes its order (`opDeg`), leading coefficient (`opLC`), monicity
(`IsMonicOp`), multiplicativity of `opDeg`/`opLC`, absence of zero divisors over domains, the
canonical action `uniOpEnd` on any differential extension, differential functoriality
`mapUniDiffOp`, and the Ore Sylvester matrix `sylvesterMatrix`.

Supports Section 4 (`main.tex:485-785`) of `main.tex`
(`arXiv:2101.06576`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti

section GeneralRing

variable (k : Type*) [Field k] (R : Type*) [CommRing R] [Algebra k R]

/-- View a `k`-derivation `δ : Derivation k R R` as a `SigmaDerivation (AlgHom.id k R)` for
`TauCeti.OreExtension`. -/
def derivToSigma (δ : Derivation k R R) : SigmaDerivation (AlgHom.id k R) where
  toLinearMap := δ.toLinearMap
  leibniz' a b := by
    change δ (a * b) = a * δ b + δ a * b
    rw [δ.leibniz a b, smul_eq_mul, smul_eq_mul, mul_comm (δ a) b]
  map_one' := δ.map_one_eq_zero

@[simp]
theorem derivToSigma_apply (δ : Derivation k R R) (a : R) :
    derivToSigma k R δ a = δ a := by rfl

/-- The univariate differential operator ring `R⟨∂⟩` with commutation rule `∂ * a = a * ∂ + δ(a)`,
implemented directly as `TauCeti.OreExtension (AlgHom.id k R) (derivToSigma k R δ)`. -/
abbrev UniDiffOp (δ : Derivation k R R) :=
  OreExtension (AlgHom.id k R) (derivToSigma k R δ)

/-- Order (natural degree in `∂`) of an operator `P ∈ R⟨∂⟩`. -/
def opDeg {δ : Derivation k R R} (P : UniDiffOp k R δ) : ℕ :=
  P.toFinsupp.support.sup id

/-- Leading coefficient of an operator `P ∈ R⟨∂⟩`. -/
def opLC {δ : Derivation k R R} (P : UniDiffOp k R δ) : R :=
  P.coeff (opDeg k R P)

/-- A univariate differential operator is monic if its leading coefficient is `1`. -/
def IsMonicOp {δ : Derivation k R R} (P : UniDiffOp k R δ) : Prop :=
  opLC k R P = 1

theorem isMonicOp_iff {δ : Derivation k R R} {P : UniDiffOp k R δ} :
    IsMonicOp k R P ↔ opLC k R P = 1 := by rfl

theorem opDeg_eq {δ : Derivation k R R} (P : UniDiffOp k R δ) :
    opDeg k R P = P.toFinsupp.support.sup id := by rfl

theorem opLC_eq {δ : Derivation k R R} (P : UniDiffOp k R δ) :
    opLC k R P = P.coeff (opDeg k R P) := by rfl

@[simp]
theorem opDeg_zero {δ : Derivation k R R} : opDeg k R (0 : UniDiffOp k R δ) = 0 := by
  simp [opDeg, OreExtension.toFinsupp_zero]

theorem opDeg_le_iff {δ : Derivation k R R} {P : UniDiffOp k R δ} {m : ℕ} :
    opDeg k R P ≤ m ↔ ∀ i, m < i → P.coeff i = 0 := by
  rw [opDeg, Finset.sup_le_iff]
  constructor
  · intro h i hi
    by_contra hne
    have hmem : i ∈ P.toFinsupp.support := by
      rw [Finsupp.mem_support_iff, ← OreExtension.coeff_def]; exact hne
    have hle : i ≤ m := h i hmem
    omega
  · intro h i hi
    by_contra hgt
    simp only [id_eq] at hgt
    have hne : P.coeff i ≠ 0 := by
      rw [OreExtension.coeff_def]; exact Finsupp.mem_support_iff.mp hi
    exact hne (h i (by omega))

theorem coeff_eq_zero_of_opDeg_lt {δ : Derivation k R R} {P : UniDiffOp k R δ} {i : ℕ}
    (h : opDeg k R P < i) : P.coeff i = 0 :=
  (opDeg_le_iff k R).mp le_rfl i h

theorem le_opDeg_of_ne_zero {δ : Derivation k R R} {P : UniDiffOp k R δ} {i : ℕ}
    (h : P.coeff i ≠ 0) : i ≤ opDeg k R P := by
  by_contra hlt
  exact h (coeff_eq_zero_of_opDeg_lt k R (by omega))

theorem opDeg_monomial_le {δ : Derivation k R R} (m : ℕ) (a : R) :
    opDeg k R (OreExtension.monomial (σ := AlgHom.id k R) (δ := derivToSigma k R δ) m a) ≤ m := by
  rw [opDeg_le_iff]
  intro i hi
  rw [OreExtension.coeff_monomial]
  have hne : m ≠ i := by omega
  simp [hne]

theorem opDeg_monomial {δ : Derivation k R R} (m : ℕ) {a : R} (ha : a ≠ 0) :
    opDeg k R (OreExtension.monomial (σ := AlgHom.id k R) (δ := derivToSigma k R δ) m a) = m := by
  apply le_antisymm (opDeg_monomial_le k R m a)
  apply le_opDeg_of_ne_zero k R
  simpa [OreExtension.coeff_monomial] using ha

@[simp]
theorem opDeg_C {δ : Derivation k R R} (a : R) :
    opDeg k R (OreExtension.C (σ := AlgHom.id k R) (δ := derivToSigma k R δ) a) = 0 := by
  rw [← OreExtension.monomial_zero_left]
  exact Nat.eq_zero_of_le_zero (opDeg_monomial_le k R 0 a)

@[simp]
theorem opDeg_one {δ : Derivation k R R} : opDeg k R (1 : UniDiffOp k R δ) = 0 := by
  rw [← OreExtension.C_one]; exact opDeg_C k R 1

@[simp]
theorem opDeg_X_pow [Nontrivial R] {δ : Derivation k R R} (m : ℕ) :
    opDeg k R ((OreExtension.X (σ := AlgHom.id k R) (δ := derivToSigma k R δ)) ^ m) = m := by
  rw [OreExtension.X_pow_eq_monomial]
  exact opDeg_monomial k R m one_ne_zero

@[simp]
theorem opDeg_X [Nontrivial R] {δ : Derivation k R R} :
    opDeg k R (OreExtension.X (σ := AlgHom.id k R) (δ := derivToSigma k R δ)) = 1 := by
  simpa using opDeg_X_pow k R (δ := δ) 1

theorem opLC_eq_zero_iff {δ : Derivation k R R} {P : UniDiffOp k R δ} :
    opLC k R P = 0 ↔ P = 0 := by
  constructor
  · intro h0
    by_contra hP
    have hne : P.toFinsupp.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hz
      exact hP (OreExtension.toFinsupp_injective (hz.trans OreExtension.toFinsupp_zero.symm))
    have hmem : opDeg k R P ∈ P.toFinsupp.support := by
      simpa [opDeg] using Finset.sup_mem_of_nonempty (f := id) hne
    rw [Finsupp.mem_support_iff, ← OreExtension.coeff_def] at hmem
    exact hmem h0
  · rintro rfl
    simp [opLC]

@[simp]
theorem opLC_zero {δ : Derivation k R R} : opLC k R (0 : UniDiffOp k R δ) = 0 :=
  (opLC_eq_zero_iff k R).mpr rfl

@[simp]
theorem opLC_monomial {δ : Derivation k R R} (m : ℕ) (a : R) :
    opLC k R (OreExtension.monomial (σ := AlgHom.id k R) (δ := derivToSigma k R δ) m a) = a := by
  by_cases ha : a = 0
  · subst ha; simp [opLC]
  · rw [opLC, opDeg_monomial k R m ha, OreExtension.coeff_monomial]; simp

@[simp]
theorem opLC_C {δ : Derivation k R R} (a : R) :
    opLC k R (OreExtension.C (σ := AlgHom.id k R) (δ := derivToSigma k R δ) a) = a := by
  rw [← OreExtension.monomial_zero_left]; exact opLC_monomial k R 0 a

@[simp]
theorem opLC_one {δ : Derivation k R R} : opLC k R (1 : UniDiffOp k R δ) = 1 := by
  rw [← OreExtension.C_one]; exact opLC_C k R 1

@[simp]
theorem opLC_X_pow {δ : Derivation k R R} (m : ℕ) :
    opLC k R ((OreExtension.X (σ := AlgHom.id k R) (δ := derivToSigma k R δ)) ^ m) = 1 := by
  rw [OreExtension.X_pow_eq_monomial]; exact opLC_monomial k R m 1

@[simp]
theorem opLC_X {δ : Derivation k R R} :
    opLC k R (OreExtension.X (σ := AlgHom.id k R) (δ := derivToSigma k R δ)) = 1 := by
  simpa using opLC_X_pow k R (δ := δ) 1

theorem isMonicOp_ne_zero [Nontrivial R] {δ : Derivation k R R} {P : UniDiffOp k R δ}
    (hP : IsMonicOp k R P) : P ≠ 0 := by
  intro h0
  rw [IsMonicOp, h0, opLC_zero] at hP
  exact zero_ne_one hP

theorem isMonicOp_one {δ : Derivation k R R} : IsMonicOp k R (1 : UniDiffOp k R δ) :=
  opLC_one k R

theorem isMonicOp_X {δ : Derivation k R R} :
    IsMonicOp k R (OreExtension.X : UniDiffOp k R δ) :=
  opLC_X k R

theorem isMonicOp_X_pow {δ : Derivation k R R} (m : ℕ) :
    IsMonicOp k R ((OreExtension.X : UniDiffOp k R δ) ^ m) :=
  opLC_X_pow k R m

theorem opDeg_add_le {δ : Derivation k R R} (P Q : UniDiffOp k R δ) :
    opDeg k R (P + Q) ≤ max (opDeg k R P) (opDeg k R Q) := by
  rw [opDeg_le_iff]
  intro i hi
  rw [OreExtension.coeff_add, coeff_eq_zero_of_opDeg_lt k R (lt_of_le_of_lt (le_max_left _ _) hi),
    coeff_eq_zero_of_opDeg_lt k R (lt_of_le_of_lt (le_max_right _ _) hi), add_zero]

theorem opDeg_neg {δ : Derivation k R R} (P : UniDiffOp k R δ) :
    opDeg k R (-P) = opDeg k R P := by
  apply le_antisymm
  · rw [opDeg_le_iff]
    intro i hi
    rw [OreExtension.coeff_neg, coeff_eq_zero_of_opDeg_lt k R hi, neg_zero]
  · rw [opDeg_le_iff]
    intro i hi
    have h0 := coeff_eq_zero_of_opDeg_lt k R (P := -P) hi
    rw [OreExtension.coeff_neg, neg_eq_zero] at h0
    exact h0

theorem opDeg_sub_le {δ : Derivation k R R} (P Q : UniDiffOp k R δ) :
    opDeg k R (P - Q) ≤ max (opDeg k R P) (opDeg k R Q) := by
  rw [sub_eq_add_neg]
  exact (opDeg_add_le k R P (-Q)).trans (by rw [opDeg_neg])

theorem uniDiffOp_eq_C_of_opDeg_eq_zero {δ : Derivation k R R} {P : UniDiffOp k R δ}
    (h : opDeg k R P = 0) : P = OreExtension.C (P.coeff 0) := by
  apply OreExtension.ext
  intro m
  rw [OreExtension.coeff_C]
  split_ifs with hm
  · subst hm; rfl
  · exact coeff_eq_zero_of_opDeg_lt k R (by omega)

theorem opDeg_X_mul_le {δ : Derivation k R R} (P : UniDiffOp k R δ) :
    opDeg k R (OreExtension.X * P) ≤ opDeg k R P + 1 := by
  rw [opDeg_le_iff]
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    rw [OreExtension.coeff_X_mul_succ, AlgHom.id_apply, derivToSigma_apply,
      coeff_eq_zero_of_opDeg_lt k R (by omega), coeff_eq_zero_of_opDeg_lt k R (by omega),
      map_zero, add_zero]

theorem opDeg_X_pow_mul_le {δ : Derivation k R R} (P : UniDiffOp k R δ) (m : ℕ) :
    opDeg k R (OreExtension.X ^ m * P) ≤ m + opDeg k R P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact (opDeg_X_mul_le k R _).trans (by omega)

theorem coeff_X_pow_mul_add {δ : Derivation k R R} (P : UniDiffOp k R δ) (m n : ℕ)
    (hP : opDeg k R P ≤ n) :
    (OreExtension.X ^ m * P).coeff (m + n) = P.coeff n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, OreExtension.coeff_X_mul_succ, AlgHom.id_apply,
      derivToSigma_apply, ih]
    have hlt : opDeg k R (OreExtension.X ^ m * P) < m + n + 1 :=
      lt_of_le_of_lt (opDeg_X_pow_mul_le k R P m) (by omega)
    rw [coeff_eq_zero_of_opDeg_lt k R hlt, map_zero, add_zero]

theorem opDeg_mul_le {δ : Derivation k R R} (P Q : UniDiffOp k R δ) :
    opDeg k R (P * Q) ≤ opDeg k R P + opDeg k R Q := by
  rw [opDeg_le_iff]
  intro i hi
  conv_lhs => rw [← OreExtension.sum_monomial_eq P, Finset.sum_mul, OreExtension.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_le : m ≤ opDeg k R P :=
    le_opDeg_of_ne_zero k R (by rw [OreExtension.coeff_def]; exact Finsupp.mem_support_iff.mp hm)
  rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul]
  have hlt : opDeg k R (OreExtension.X ^ m * Q) < i :=
    lt_of_le_of_lt (opDeg_X_pow_mul_le k R Q m) (by omega)
  rw [coeff_eq_zero_of_opDeg_lt k R hlt, mul_zero]

theorem coeff_mul_add_eq_of_opDeg_le {δ : Derivation k R R} {P Q : UniDiffOp k R δ} {m n : ℕ}
    (hP : opDeg k R P ≤ m) (hQ : opDeg k R Q ≤ n) :
    (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
  conv_lhs => rw [← OreExtension.sum_monomial_eq P, Finset.sum_mul, OreExtension.finsetSum_coeff]
  by_cases hm : m ∈ P.toFinsupp.support
  · rw [Finset.sum_eq_single m]
    · rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul,
        coeff_X_pow_mul_add k R Q m n hQ]
    · intro i hi him
      have hile : i ≤ m :=
        (le_opDeg_of_ne_zero k R
          (by rw [OreExtension.coeff_def]; exact Finsupp.mem_support_iff.mp hi)).trans hP
      rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul]
      have hlt : opDeg k R (OreExtension.X ^ i * Q) < m + n :=
        lt_of_le_of_lt (opDeg_X_pow_mul_le k R Q i) (by omega)
      rw [coeff_eq_zero_of_opDeg_lt k R hlt, mul_zero]
    · intro h; exact (h hm).elim
  · have hm0 : P.coeff m = 0 := by
      rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hm
    rw [hm0, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i ≠ m := fun h ↦ hm (h ▸ hi)
    have hile : i ≤ m :=
      (le_opDeg_of_ne_zero k R
        (by rw [OreExtension.coeff_def]; exact Finsupp.mem_support_iff.mp hi)).trans hP
    rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul]
    have hlt : opDeg k R (OreExtension.X ^ i * Q) < m + n :=
      lt_of_le_of_lt (opDeg_X_pow_mul_le k R Q i) (by omega)
    rw [coeff_eq_zero_of_opDeg_lt k R hlt, mul_zero]

theorem coeff_mul_opDeg_add_opDeg {δ : Derivation k R R} (P Q : UniDiffOp k R δ) :
    (P * Q).coeff (opDeg k R P + opDeg k R Q) = opLC k R P * opLC k R Q :=
  coeff_mul_add_eq_of_opDeg_le k R le_rfl le_rfl

theorem opDeg_mul [NoZeroDivisors R] {δ : Derivation k R R} {P Q : UniDiffOp k R δ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) : opDeg k R (P * Q) = opDeg k R P + opDeg k R Q := by
  refine (opDeg_mul_le k R P Q).antisymm (le_opDeg_of_ne_zero k R ?_)
  rw [coeff_mul_opDeg_add_opDeg]
  exact mul_ne_zero ((opLC_eq_zero_iff k R).not.mpr hP) ((opLC_eq_zero_iff k R).not.mpr hQ)

theorem opLC_mul [NoZeroDivisors R] {δ : Derivation k R R} (P Q : UniDiffOp k R δ) :
    opLC k R (P * Q) = opLC k R P * opLC k R Q := by
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  rw [opLC, opDeg_mul k R hP hQ, coeff_mul_opDeg_add_opDeg]

theorem uniDiffOp_noZeroDivisors [NoZeroDivisors R] {δ : Derivation k R R} :
    NoZeroDivisors (UniDiffOp k R δ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {P Q} hPQ := by
    by_cases hP : P = 0
    · exact Or.inl hP
    · right
      have ht := congrArg (fun r ↦ r.coeff (opDeg k R P + opDeg k R Q)) hPQ
      rw [coeff_mul_opDeg_add_opDeg, OreExtension.coeff_zero] at ht
      exact (opLC_eq_zero_iff k R).mp
        ((mul_eq_zero.mp ht).resolve_left ((opLC_eq_zero_iff k R).not.mpr hP))

theorem uniDiffOp_isDomain [IsDomain R] {δ : Derivation k R R} :
    IsDomain (UniDiffOp k R δ) := by
  have := uniDiffOp_noZeroDivisors k R (δ := δ)
  exact NoZeroDivisors.to_isDomain _

theorem isMonicOp_mul [NoZeroDivisors R] {δ : Derivation k R R} {P Q : UniDiffOp k R δ}
    (hP : IsMonicOp k R P) (hQ : IsMonicOp k R Q) : IsMonicOp k R (P * Q) := by
  rw [IsMonicOp, opLC_mul, hP, hQ, mul_one]

/-- Action of `R⟨∂⟩` on any `R`-algebra `U` carrying a `k`-derivation `D_U` extending `δ`. -/
def uniOpEnd {δ : Derivation k R R} (U : Type*) [CommRing U] [Algebra k U] [Algebra R U]
    [IsScalarTower k R U] (D_U : Derivation k U U)
    (hD : ∀ a : R, D_U (algebraMap R U a) = algebraMap R U (δ a)) :
    UniDiffOp k R δ →ₐ[k] Module.End k U :=
  OreExtension.liftAlgHom
    ((Algebra.lmul k U).comp (IsScalarTower.toAlgHom k R U))
    D_U.toLinearMap
    (fun a ↦ by
      ext u
      change D_U (algebraMap R U a * u) =
        algebraMap R U a * D_U u + algebraMap R U (δ a) * u
      rw [D_U.leibniz, smul_eq_mul, smul_eq_mul, hD a]
      ring)

theorem uniOpEnd_C {δ : Derivation k R R} (U : Type*) [CommRing U] [Algebra k U] [Algebra R U]
    [IsScalarTower k R U] (D_U : Derivation k U U)
    (hD : ∀ a : R, D_U (algebraMap R U a) = algebraMap R U (δ a)) (a : R) (u : U) :
    uniOpEnd k R U D_U hD (OreExtension.C a) u = algebraMap R U a * u := by
  unfold uniOpEnd
  rw [OreExtension.liftAlgHom_C]
  rfl

theorem uniOpEnd_X {δ : Derivation k R R} (U : Type*) [CommRing U] [Algebra k U] [Algebra R U]
    [IsScalarTower k R U] (D_U : Derivation k U U)
    (hD : ∀ a : R, D_U (algebraMap R U a) = algebraMap R U (δ a)) (u : U) :
    uniOpEnd k R U D_U hD OreExtension.X u = D_U u := by
  unfold uniOpEnd
  rw [OreExtension.liftAlgHom_X]
  rfl

theorem uniOpEnd_X_pow {δ : Derivation k R R} (U : Type*) [CommRing U] [Algebra k U]
    [Algebra R U] [IsScalarTower k R U] (D_U : Derivation k U U)
    (hD : ∀ a : R, D_U (algebraMap R U a) = algebraMap R U (δ a)) (m : ℕ) (u : U) :
    uniOpEnd k R U D_U hD (OreExtension.X ^ m) u = (D_U : U → U)^[m] u := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, uniOpEnd_X, ih, Function.iterate_succ_apply']

theorem uniOpEnd_apply_eq_sum {δ : Derivation k R R} (U : Type*) [CommRing U] [Algebra k U]
    [Algebra R U] [IsScalarTower k R U] (D_U : Derivation k U U)
    (hD : ∀ a : R, D_U (algebraMap R U a) = algebraMap R U (δ a))
    (P : UniDiffOp k R δ) (u : U) :
    uniOpEnd k R U D_U hD P u =
      ∑ i ∈ Finset.range (opDeg k R P + 1),
        algebraMap R U (P.coeff i) * (D_U : U → U)^[i] u := by
  have hP : P = ∑ i ∈ Finset.range (opDeg k R P + 1),
      OreExtension.C (P.coeff i) * OreExtension.X ^ i := by
    conv_lhs => rw [← OreExtension.sum_monomial_eq P]
    have hsub : P.toFinsupp.support ⊆ Finset.range (opDeg k R P + 1) := by
      intro i hi
      rw [Finset.mem_range]
      have hne : P.coeff i ≠ 0 := by
        rw [OreExtension.coeff_def]; exact Finsupp.mem_support_iff.mp hi
      exact Nat.lt_succ_of_le (le_opDeg_of_ne_zero k R hne)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i _ ↦ (OreExtension.C_mul_X_pow_eq_monomial _ _).symm
    · intro i _ hi
      have h0 : P.coeff i = 0 := by
        rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hi
      rw [h0, map_zero]
  conv_lhs => rw [hP]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp, uniOpEnd_C, uniOpEnd_X_pow]

private lemma mapUniDiffOp_comm_id {R' : Type*} [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') (a : R) :
    f ((AlgHom.id k R) a) = (AlgHom.id k R') (f a) := rfl

private lemma mapUniDiffOp_comm_deriv {R' : Type*} [CommRing R'] [Algebra k R']
    {δ : Derivation k R R} {δ' : Derivation k R' R'}
    (f : R →ₐ[k] R') (hf : ∀ a, f (δ a) = δ' (f a)) (a : R) :
    f ((derivToSigma k R δ) a) = (derivToSigma k R' δ') (f a) := hf a

/-- Mapping an operator ring along a differential algebra homomorphism. -/
def mapUniDiffOp {R' : Type*} [CommRing R'] [Algebra k R']
    {δ : Derivation k R R} {δ' : Derivation k R' R'}
    (f : R →ₐ[k] R') (hf : ∀ a, f (δ a) = δ' (f a)) :
    UniDiffOp k R δ →ₐ[k] UniDiffOp k R' δ' :=
  OreExtension.mapAlgHom (σ := AlgHom.id k R) (σ' := AlgHom.id k R')
    (δ := derivToSigma k R δ) (δ' := derivToSigma k R' δ') f
    (mapUniDiffOp_comm_id k R f) (mapUniDiffOp_comm_deriv k R f hf)

theorem mapUniDiffOp_coeff {R' : Type*} [CommRing R'] [Algebra k R']
    {δ : Derivation k R R} {δ' : Derivation k R' R'}
    (f : R →ₐ[k] R') (hf : ∀ a, f (δ a) = δ' (f a)) (P : UniDiffOp k R δ) (i : ℕ) :
    (mapUniDiffOp k R f hf P).coeff i = f (P.coeff i) := by
  classical
  have hP := (OreExtension.sum_monomial_eq P).symm
  conv_lhs => rw [hP, map_sum, OreExtension.finsetSum_coeff]
  have hterm : ∀ m ∈ P.toFinsupp.support,
      (mapUniDiffOp k R f hf (OreExtension.monomial m (P.coeff m))).coeff i =
        if m = i then f (P.coeff i) else 0 := by
    intro m _
    rw [mapUniDiffOp, OreExtension.mapAlgHom_monomial, OreExtension.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · have h0 : P.coeff i = 0 := by
      rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hi
    rw [h0, map_zero]

theorem mapUniDiffOp_C {R' : Type*} [CommRing R'] [Algebra k R']
    {δ : Derivation k R R} {δ' : Derivation k R' R'}
    (f : R →ₐ[k] R') (hf : ∀ a, f (δ a) = δ' (f a)) (a : R) :
    mapUniDiffOp k R f hf (OreExtension.C a) = OreExtension.C (f a) :=
  OreExtension.mapAlgHom_C (σ := AlgHom.id k R) (σ' := AlgHom.id k R')
    (δ := derivToSigma k R δ) (δ' := derivToSigma k R' δ') f
    (mapUniDiffOp_comm_id k R f) (mapUniDiffOp_comm_deriv k R f hf) a

theorem mapUniDiffOp_X {R' : Type*} [CommRing R'] [Algebra k R']
    {δ : Derivation k R R} {δ' : Derivation k R' R'}
    (f : R →ₐ[k] R') (hf : ∀ a, f (δ a) = δ' (f a)) :
    mapUniDiffOp k R f hf OreExtension.X = OreExtension.X :=
  OreExtension.mapAlgHom_X (σ := AlgHom.id k R) (σ' := AlgHom.id k R')
    (δ := derivToSigma k R δ) (δ' := derivToSigma k R' δ') f
    (mapUniDiffOp_comm_id k R f) (mapUniDiffOp_comm_deriv k R f hf)

theorem mapUniDiffOp_opDeg_le {R' : Type*} [CommRing R'] [Algebra k R']
    {δ : Derivation k R R} {δ' : Derivation k R' R'}
    (f : R →ₐ[k] R') (hf : ∀ a, f (δ a) = δ' (f a)) (P : UniDiffOp k R δ) :
    opDeg k R' (mapUniDiffOp k R f hf P) ≤ opDeg k R P := by
  rw [opDeg_le_iff]
  intro i hi
  rw [mapUniDiffOp_coeff, coeff_eq_zero_of_opDeg_lt k R hi, map_zero]

/-- The Ore Sylvester matrix over a differential ring `(R, δ)` for operators `P` of degree `dP`
and `L` of degree `dL`. -/
def sylvesterMatrix {δ : Derivation k R R} (P L : UniDiffOp k R δ) (dP dL : ℕ) :
    Matrix (Fin (dP + dL)) (Fin (dP + dL)) R :=
  let e : Fin dL ⊕ Fin dP ≃ Fin (dP + dL) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm dL dP))
  Matrix.of fun r c ↦ match e.symm c with
    | Sum.inl i => (OreExtension.X ^ i.val * P).coeff r.val
    | Sum.inr j => (OreExtension.X ^ j.val * L).coeff r.val

theorem sylvesterMatrix_apply_inl {δ : Derivation k R R} (P L : UniDiffOp k R δ) (dP dL : ℕ)
    (r : Fin (dP + dL)) (i : Fin dL) :
    sylvesterMatrix k R P L dP dL r
        ((finSumFinEquiv.trans (finCongr (Nat.add_comm dL dP))) (Sum.inl i)) =
      (OreExtension.X ^ i.val * P).coeff r.val := by
  simp [sylvesterMatrix]

theorem sylvesterMatrix_apply_inr {δ : Derivation k R R} (P L : UniDiffOp k R δ) (dP dL : ℕ)
    (r : Fin (dP + dL)) (j : Fin dP) :
    sylvesterMatrix k R P L dP dL r
        ((finSumFinEquiv.trans (finCongr (Nat.add_comm dL dP))) (Sum.inr j)) =
      (OreExtension.X ^ j.val * L).coeff r.val := by
  simp [sylvesterMatrix]

theorem map_sylvesterMatrix {R' : Type*} [CommRing R'] [Algebra k R']
    {δ : Derivation k R R} {δ' : Derivation k R' R'}
    (f : R →ₐ[k] R') (hf : ∀ a, f (δ a) = δ' (f a))
    (P L : UniDiffOp k R δ) (dP dL : ℕ) :
    (sylvesterMatrix k R P L dP dL).map f =
      sylvesterMatrix k R' (mapUniDiffOp k R f hf P) (mapUniDiffOp k R f hf L) dP dL := by
  have hX : mapUniDiffOp k R f hf OreExtension.X = OreExtension.X :=
    mapUniDiffOp_X k R f hf
  ext r c
  simp only [Matrix.map_apply, sylvesterMatrix, Matrix.of_apply]
  cases ((finSumFinEquiv.trans (finCongr (Nat.add_comm dL dP))).symm c) with
  | inl i =>
    rw [← mapUniDiffOp_coeff k R f hf, map_mul, map_pow, hX]
  | inr j =>
    rw [← mapUniDiffOp_coeff k R f hf, map_mul, map_pow, hX]

end GeneralRing

end Papers.arxiv_2101_06576
