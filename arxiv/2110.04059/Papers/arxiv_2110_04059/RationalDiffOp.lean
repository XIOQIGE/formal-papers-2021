module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Ángeles García-Ferrero, David
   Gómez-Ullate, Robert Milson, and James Munday, "Exceptional Gegenbauer polynomials via
   isospectral deformation", arXiv:2110.04059 (v1), https://arxiv.org/abs/2110.04059.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Algebra.OreExtension.Degree

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Rational Differential Operators and Real-Analytic Evaluation

This module constructs the noncommutative ring `DiffOp K = K(X)[D; id, ∂]` of linear
differential operators with rational function coefficients over a field `K`, together with the
real-analytic evaluation map `evalReal`, pole-free regularity predicate `DiffOp.IsRegularAt`,
real-analytic action `DiffOp.evalAnalytic`, and the rational identity theorem on open intervals
(`eq_of_evalReal_eqOn_Ioo`).

## Main declarations

- **Rational differential operator ring (`DiffOp`)**:
  - `derivLinearMap`, `derivSigmaDerivation`, `DiffOp`: Ore extension
    $K(X)[D; \mathrm{id}, \partial]$ over a field $K$, with `IsDomain` instance.
  - `DiffOp.C`, `DiffOp.D`, `DiffOp.D_mul_C`, `DiffOp.D_mul_C_sub_C_mul_D`,
    `DiffOp.D_sq_mul_C`, `DiffOp.C_mul_D_mul_C_inv`, `DiffOp.C_mul_D_sq_mul_C_inv`.
  - `DiffOp.IsOrder`, `firstOrderOp`, `secondOrderOp`,
    `DiffOp.isOrder_one_iff_exists_firstOrderOp`, `DiffOp.isOrder_two_iff_exists_secondOrderOp`.
  - `DiffOp.toEnd`, `DiffOp.apply`: algebraic action on $K(X)$.
- **Real-analytic evaluation and composition**:
  - `evalReal`, `hasDerivAt_evalReal`, `contDiffAt_evalReal`,
    `iterate_deriv_evalReal`, `eq_of_evalReal_eqOn_Ioo`.
  - `DiffOp.IsRegularAt`, `DiffOp.evalAnalytic`, `DiffOp.evalAnalytic_evalReal`,
    `DiffOp.evalAnalytic_mul`, `DiffOp.evalAnalytic_mul_of_contDiffAt_infty`.

## Source correspondence

Supports Section 2 (`\label{sec:algDar}`, lines 359–366 and differential operator algebra) of
`arxiv-xgegen.tex` (`arXiv:2110.04059v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Polynomial Topology

namespace Papers.arxiv_2110_04059

/-! ### 1. Rational Differential Operator Ring -/

section DiffOpRing

variable (K : Type*) [Field K]

/-- The formal derivative on `RatFunc K` bundled as a `K`-linear endomorphism. -/
noncomputable def derivLinearMap : RatFunc K →ₗ[K] RatFunc K where
  toFun := RatFunc.deriv
  map_add' := RatFunc.deriv_add
  map_smul' := RatFunc.deriv_smul

theorem derivLinearMap_def :
    (derivLinearMap K : RatFunc K → RatFunc K) = RatFunc.deriv := rfl

@[simp, grind =]
theorem derivLinearMap_apply (f : RatFunc K) :
    derivLinearMap K f = RatFunc.deriv f := rfl

/-- The formal derivative on `RatFunc K` bundled as an `id`-skew derivation for Ore extensions. -/
noncomputable def derivSigmaDerivation :
    TauCeti.SigmaDerivation (AlgHom.id K (RatFunc K)) where
  toLinearMap := derivLinearMap K
  leibniz' a b := by simp [RatFunc.deriv_mul, add_comm]
  map_one' := by simp

@[simp, grind =]
theorem derivSigmaDerivation_apply (f : RatFunc K) :
    derivSigmaDerivation K f = RatFunc.deriv f := rfl

/-- The ring `K(X)[D]` of linear differential operators with rational coefficients over `K`. -/
abbrev DiffOp : Type _ :=
  TauCeti.OreExtension (AlgHom.id K (RatFunc K)) (derivSigmaDerivation K)

end DiffOpRing

section ArbitraryField

variable {K : Type*} [Field K]

/-- The ring of rational differential operators over a field is a domain. -/
scoped instance instIsDomainDiffOp : IsDomain (DiffOp K) :=
  TauCeti.OreExtension.isDomain fun _ _ h ↦ h

namespace DiffOp

/-- Multiplication by a rational function `f ∈ K(X)` as a zero-order differential operator. -/
noncomputable def C (f : RatFunc K) : DiffOp K :=
  TauCeti.OreExtension.C f

/-- The formal differentiation operator `D ∈ K(X)[D]`. -/
noncomputable def D : DiffOp K :=
  TauCeti.OreExtension.X

theorem C_def (f : RatFunc K) : C f = TauCeti.OreExtension.C f := rfl

theorem D_def : (D : DiffOp K) = TauCeti.OreExtension.X := rfl

@[simp]
theorem C_zero : C (0 : RatFunc K) = 0 := map_zero _

@[simp]
theorem C_one : C (1 : RatFunc K) = 1 := TauCeti.OreExtension.C_one

theorem C_add (f g : RatFunc K) : C (f + g) = C f + C g := map_add _ f g

theorem C_neg (f : RatFunc K) : C (-f) = -C f := map_neg _ f

theorem C_sub (f g : RatFunc K) : C (f - g) = C f - C g := map_sub _ f g

theorem C_mul (f g : RatFunc K) : C (f * g) = C f * C g := TauCeti.OreExtension.C_mul f g

theorem C_injective : Function.Injective (C : RatFunc K → DiffOp K) :=
  fun _ _ h ↦ TauCeti.OreExtension.CRingHom_injective (by simpa [C_def] using h)

@[simp, grind =]
theorem C_eq_zero_iff {f : RatFunc K} : C f = 0 ↔ f = 0 :=
  ⟨fun h ↦ C_injective (h.trans C_zero.symm), fun h ↦ h ▸ C_zero⟩

theorem algebraMap_eq_C (c : K) : algebraMap K (DiffOp K) c = C (RatFunc.C c) :=
  TauCeti.OreExtension.algebraMap_apply c

theorem C_ratFuncC_comm (c : K) (L : DiffOp K) :
    C (RatFunc.C c) * L = L * C (RatFunc.C c) := by
  rw [← algebraMap_eq_C]
  exact Algebra.commutes c L

@[simp, grind =]
theorem coeff_C (f : RatFunc K) (n : ℕ) :
    (C f).coeff n = if n = 0 then f else 0 :=
  TauCeti.OreExtension.coeff_C f n

@[simp, grind =]
theorem coeff_D (n : ℕ) :
    (D : DiffOp K).coeff n = if n = 1 then 1 else 0 :=
  TauCeti.OreExtension.coeff_X n

@[simp, grind =]
theorem coeff_D_pow (k n : ℕ) :
    ((D : DiffOp K) ^ k).coeff n = if n = k then 1 else 0 := by
  rw [D_def, TauCeti.OreExtension.X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
  simp only [eq_comm]

@[simp, grind =]
theorem coeff_C_mul (f : RatFunc K) (L : DiffOp K) (n : ℕ) :
    (C f * L).coeff n = f * L.coeff n :=
  TauCeti.OreExtension.coeff_C_mul f L n

@[simp, grind =]
theorem coeff_D_mul_zero (L : DiffOp K) :
    (D * L).coeff 0 = RatFunc.deriv (L.coeff 0) :=
  TauCeti.OreExtension.coeff_X_mul_zero L

@[simp, grind =]
theorem coeff_D_mul_succ (L : DiffOp K) (n : ℕ) :
    (D * L).coeff (n + 1) = L.coeff n + RatFunc.deriv (L.coeff (n + 1)) :=
  TauCeti.OreExtension.coeff_X_mul_succ L n

@[simp]
theorem D_ne_zero : (D : DiffOp K) ≠ 0 := by
  intro h
  have hc := congrArg (fun L : DiffOp K ↦ L.coeff 1) h
  simp at hc

@[simp]
theorem natDegree_C (f : RatFunc K) : (C f).natDegree = 0 :=
  TauCeti.OreExtension.natDegree_C f

@[simp]
theorem natDegree_D : (D : DiffOp K).natDegree = 1 :=
  TauCeti.OreExtension.natDegree_X

@[simp]
theorem natDegree_D_pow (k : ℕ) : ((D : DiffOp K) ^ k).natDegree = k :=
  TauCeti.OreExtension.natDegree_X_pow k

/-- Product rule commutation `D * C f = C f * D + C f'` in `RatFunc.DiffOp K`. -/
theorem D_mul_C (f : RatFunc K) : D * C f = C f * D + C (RatFunc.deriv f) :=
  TauCeti.OreExtension.X_mul_C f

/-- Commutator identity `[D, C f] = C f'` in `RatFunc.DiffOp K`. -/
theorem D_mul_C_sub_C_mul_D (f : RatFunc K) :
    D * C f - C f * D = C (RatFunc.deriv f) :=
  sub_eq_of_eq_add' (D_mul_C f)

/-- Second-order Leibniz rule `D^2 * C f = C f * D^2 + C (2 f') * D + C f''` in `DiffOp K`. -/
theorem D_sq_mul_C (f : RatFunc K) :
    D ^ 2 * C f =
      C f * D ^ 2 + C (2 * RatFunc.deriv f) * D + C (RatFunc.deriv (RatFunc.deriv f)) := by
  calc
    D ^ 2 * C f = D * (D * C f) := by rw [sq, mul_assoc]
    _ = D * (C f * D + C (RatFunc.deriv f)) := by rw [D_mul_C]
    _ = (D * C f) * D + D * C (RatFunc.deriv f) := by rw [mul_add, mul_assoc]
    _ = (C f * D + C (RatFunc.deriv f)) * D +
          (C (RatFunc.deriv f) * D + C (RatFunc.deriv (RatFunc.deriv f))) := by
        rw [D_mul_C, D_mul_C]
    _ = C f * D ^ 2 + C (2 * RatFunc.deriv f) * D + C (RatFunc.deriv (RatFunc.deriv f)) := by
        rw [sq, two_mul, C_add]
        noncomm_ring

/-- Gauge conjugation of `D` by a nonzero rational function `s`: `s D s⁻¹ = D - (s' / s)`. -/
theorem C_mul_D_mul_C_inv {s : RatFunc K} (hs : s ≠ 0) :
    C s * D * C s⁻¹ = D - C (RatFunc.deriv s / s) := by
  have h1 : C s * C s⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hs, C_one]
  have h2 : C s * C (RatFunc.deriv s⁻¹) = -C (RatFunc.deriv s / s) := by
    rw [← C_mul, ← C_neg, RatFunc.deriv_inv]
    congr 1
    field_simp
  calc
    C s * D * C s⁻¹ = C s * (C s⁻¹ * D + C (RatFunc.deriv s⁻¹)) := by
      rw [mul_assoc, D_mul_C]
    _ = (C s * C s⁻¹) * D + C s * C (RatFunc.deriv s⁻¹) := by
      rw [mul_add, mul_assoc]
    _ = D - C (RatFunc.deriv s / s) := by
      rw [h1, one_mul, h2, sub_eq_add_neg]

/-- Gauge conjugation of `D^2` by a nonzero rational function `s`:
`s D^2 s⁻¹ = D^2 - 2 σ D + (σ^2 - σ')` where `σ = s' / s`. -/
theorem C_mul_D_sq_mul_C_inv {s : RatFunc K} (hs : s ≠ 0) :
    C s * D ^ 2 * C s⁻¹ =
      D ^ 2 - C (2 * (RatFunc.deriv s / s)) * D +
        C ((RatFunc.deriv s / s) ^ 2 - RatFunc.deriv (RatFunc.deriv s / s)) := by
  set σ : RatFunc K := RatFunc.deriv s / s
  have hinv : C s⁻¹ * C s = 1 := by rw [← C_mul, inv_mul_cancel₀ hs, C_one]
  have hsq : C s * D ^ 2 * C s⁻¹ = (C s * D * C s⁻¹) * (C s * D * C s⁻¹) := by
    calc
      C s * D ^ 2 * C s⁻¹ = C s * (D * 1 * D) * C s⁻¹ := by rw [mul_one, sq]
      _ = C s * (D * (C s⁻¹ * C s) * D) * C s⁻¹ := by rw [hinv]
      _ = (C s * D * C s⁻¹) * (C s * D * C s⁻¹) := by noncomm_ring
  rw [hsq, C_mul_D_mul_C_inv hs]
  change (D - C σ) * (D - C σ) = D ^ 2 - C (2 * σ) * D + C (σ ^ 2 - RatFunc.deriv σ)
  have hDσ : D * C σ = C σ * D + C (RatFunc.deriv σ) := D_mul_C σ
  have h2σ : C (2 * σ) = C σ + C σ := by rw [two_mul, C_add]
  have hσ2 : C (σ ^ 2 - RatFunc.deriv σ) = C σ * C σ - C (RatFunc.deriv σ) := by
    rw [C_sub, sq, C_mul]
  rw [sub_mul, mul_sub, mul_sub, hDσ, h2σ, hσ2, sq]
  noncomm_ring

/-- Predicate asserting that `L ∈ K(X)[D]` is an `n`-th order rational differential operator,
meaning `L ≠ 0` and its top `D`-exponent is `n`. -/
def IsOrder (n : ℕ) (L : DiffOp K) : Prop :=
  L ≠ 0 ∧ L.natDegree = n

theorem isOrder_def (n : ℕ) (L : DiffOp K) :
    L.IsOrder n = (L ≠ 0 ∧ L.natDegree = n) := rfl

@[simp, grind =]
theorem isOrder_iff {n : ℕ} {L : DiffOp K} :
    L.IsOrder n ↔ L ≠ 0 ∧ L.natDegree = n := Iff.rfl

theorem IsOrder.ne_zero {n : ℕ} {L : DiffOp K} (h : L.IsOrder n) : L ≠ 0 := h.1

theorem IsOrder.natDegree_eq {n : ℕ} {L : DiffOp K} (h : L.IsOrder n) : L.natDegree = n := h.2

theorem IsOrder.coeff_ne_zero {n : ℕ} {L : DiffOp K} (h : L.IsOrder n) : L.coeff n ≠ 0 := by
  rw [← h.2, ← TauCeti.OreExtension.leadingCoeff_def]
  exact TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr h.1

theorem IsOrder.mul {m n : ℕ} {L₁ L₂ : DiffOp K} (h₁ : L₁.IsOrder m) (h₂ : L₂.IsOrder n) :
    (L₁ * L₂).IsOrder (m + n) :=
  ⟨mul_ne_zero h₁.1 h₂.1, by
    rw [TauCeti.OreExtension.natDegree_mul (fun _ _ h ↦ h) h₁.1 h₂.1, h₁.2, h₂.2]⟩

end DiffOp

/-- First-order rational differential operator `b (D - w) ∈ K(X)[D]`. -/
noncomputable def firstOrderOp (b w : RatFunc K) : DiffOp K :=
  DiffOp.C b * (DiffOp.D - DiffOp.C w)

/-- Second-order rational differential operator `p D^2 + q D + r ∈ K(X)[D]`. -/
noncomputable def secondOrderOp (p q r : RatFunc K) : DiffOp K :=
  DiffOp.C p * DiffOp.D ^ 2 + DiffOp.C q * DiffOp.D + DiffOp.C r

theorem firstOrderOp_def (b w : RatFunc K) :
    firstOrderOp b w = DiffOp.C b * (DiffOp.D - DiffOp.C w) := rfl

theorem secondOrderOp_def (p q r : RatFunc K) :
    secondOrderOp p q r = DiffOp.C p * DiffOp.D ^ 2 + DiffOp.C q * DiffOp.D + DiffOp.C r := rfl

@[simp, grind =]
theorem coeff_firstOrderOp (b w : RatFunc K) (n : ℕ) :
    (firstOrderOp b w).coeff n = if n = 1 then b else if n = 0 then -(b * w) else 0 := by
  rw [firstOrderOp_def, mul_sub, ← DiffOp.C_mul, TauCeti.OreExtension.coeff_sub,
    DiffOp.coeff_C_mul, DiffOp.coeff_D, DiffOp.coeff_C]
  split_ifs with h1 h0 <;> simp_all

@[simp, grind =]
theorem coeff_secondOrderOp (p q r : RatFunc K) (n : ℕ) :
    (secondOrderOp p q r).coeff n =
      if n = 2 then p else if n = 1 then q else if n = 0 then r else 0 := by
  rw [secondOrderOp_def, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_add,
    DiffOp.coeff_C_mul, DiffOp.coeff_D_pow, DiffOp.coeff_C_mul, DiffOp.coeff_D, DiffOp.coeff_C]
  split_ifs <;> simp_all

@[simp, grind =]
theorem secondOrderOp_eq_iff {p₁ q₁ r₁ p₂ q₂ r₂ : RatFunc K} :
    secondOrderOp p₁ q₁ r₁ = secondOrderOp p₂ q₂ r₂ ↔ p₁ = p₂ ∧ q₁ = q₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have h2 := congrArg (fun L : DiffOp K ↦ L.coeff 2) h
  have h1 := congrArg (fun L : DiffOp K ↦ L.coeff 1) h
  have h0 := congrArg (fun L : DiffOp K ↦ L.coeff 0) h
  simp only [coeff_secondOrderOp] at h2 h1 h0
  exact ⟨by simpa using h2, by simpa using h1, by simpa using h0⟩

theorem natDegree_firstOrderOp_le (b w : RatFunc K) :
    (firstOrderOp b w).natDegree ≤ 1 := by
  refine TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
  simp [show i ≠ 1 by omega, show i ≠ 0 by omega]

theorem natDegree_secondOrderOp_le (p q r : RatFunc K) :
    (secondOrderOp p q r).natDegree ≤ 2 := by
  refine TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
  simp [show i ≠ 2 by omega, show i ≠ 1 by omega, show i ≠ 0 by omega]

@[simp, grind =]
theorem natDegree_firstOrderOp {b : RatFunc K} (hb : b ≠ 0) (w : RatFunc K) :
    (firstOrderOp b w).natDegree = 1 :=
  (natDegree_firstOrderOp_le b w).antisymm <|
    TauCeti.OreExtension.le_natDegree_of_ne_zero (by simpa using hb)

@[simp, grind =]
theorem natDegree_secondOrderOp {p : RatFunc K} (hp : p ≠ 0) (q r : RatFunc K) :
    (secondOrderOp p q r).natDegree = 2 :=
  (natDegree_secondOrderOp_le p q r).antisymm <|
    TauCeti.OreExtension.le_natDegree_of_ne_zero (by simpa using hp)

theorem isOrder_firstOrderOp_iff {b w : RatFunc K} :
    (firstOrderOp b w).IsOrder 1 ↔ b ≠ 0 := by
  refine ⟨fun h hb ↦ h.coeff_ne_zero (by simp [hb]), fun hb ↦ ⟨?_, natDegree_firstOrderOp hb w⟩⟩
  intro h0
  have hc := congrArg (fun L : DiffOp K ↦ L.coeff 1) h0
  simp [hb] at hc

theorem isOrder_secondOrderOp_iff {p q r : RatFunc K} :
    (secondOrderOp p q r).IsOrder 2 ↔ p ≠ 0 := by
  refine ⟨fun h hp ↦ h.coeff_ne_zero (by simp [hp]),
    fun hp ↦ ⟨?_, natDegree_secondOrderOp hp q r⟩⟩
  intro h0
  have hc := congrArg (fun L : DiffOp K ↦ L.coeff 2) h0
  simp [hp] at hc

namespace DiffOp

/-- Every first-order operator in `RatFunc.DiffOp K` has the form `b (D - w)` with `b ≠ 0`. -/
theorem isOrder_one_iff_exists_firstOrderOp (L : DiffOp K) :
    L.IsOrder 1 ↔ ∃ b w : RatFunc K, b ≠ 0 ∧ L = firstOrderOp b w := by
  refine ⟨fun h ↦ ?_, by rintro ⟨b, w, hb, rfl⟩; exact isOrder_firstOrderOp_iff.mpr hb⟩
  have hdeg : L.natDegree = 1 := h.2
  have hb : L.coeff 1 ≠ 0 := h.coeff_ne_zero
  refine ⟨L.coeff 1, -L.coeff 0 / L.coeff 1, hb, TauCeti.OreExtension.ext fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [coeff_firstOrderOp, mul_div_cancel₀ _ hb]
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [coeff_firstOrderOp]
    · have hgt : L.natDegree < n := by omega
      simp [coeff_firstOrderOp, hn0, hn1, TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hgt]

/-- Every second-order operator in `RatFunc.DiffOp K` has the form `p D^2 + q D + r` with
`p ≠ 0`. -/
theorem isOrder_two_iff_exists_secondOrderOp (L : DiffOp K) :
    L.IsOrder 2 ↔ ∃ p q r : RatFunc K, p ≠ 0 ∧ L = secondOrderOp p q r := by
  refine ⟨fun h ↦ ?_, by rintro ⟨p, q, r, hp, rfl⟩; exact isOrder_secondOrderOp_iff.mpr hp⟩
  have hdeg : L.natDegree = 2 := h.2
  have hp : L.coeff 2 ≠ 0 := h.coeff_ne_zero
  refine ⟨L.coeff 2, L.coeff 1, L.coeff 0, hp, TauCeti.OreExtension.ext fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [coeff_secondOrderOp]
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [coeff_secondOrderOp]
    · rcases eq_or_ne n 2 with rfl | hn2
      · simp [coeff_secondOrderOp]
      · have hgt : L.natDegree < n := by omega
        simp [coeff_secondOrderOp, hn0, hn1, hn2,
          TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hgt]

/-- Canonical `K`-algebra representation of `RatFunc.DiffOp K` acting on `RatFunc K`. -/
noncomputable def toEnd : DiffOp K →ₐ[K] Module.End K (RatFunc K) :=
  TauCeti.OreExtension.liftAlgHom (Algebra.lsmul K K (RatFunc K)) (derivLinearMap K) fun a ↦ by
    ext f
    simp [RatFunc.deriv_mul, add_comm]

/-- Algebraic action of a rational differential operator `L ∈ K(X)[D]` on `f ∈ K(X)`. -/
noncomputable def apply (L : DiffOp K) (f : RatFunc K) : RatFunc K :=
  L.toEnd f

theorem apply_def (L : DiffOp K) (f : RatFunc K) : L.apply f = L.toEnd f := rfl

@[simp, grind =]
theorem apply_C (g f : RatFunc K) : (C g).apply f = g * f := by
  simp [apply_def, toEnd, C_def]

@[simp, grind =]
theorem apply_D (f : RatFunc K) : (D : DiffOp K).apply f = RatFunc.deriv f := by
  simp [apply_def, toEnd, D_def]

@[simp]
theorem apply_zero (f : RatFunc K) : (0 : DiffOp K).apply f = 0 := by simp [apply_def]

@[simp]
theorem apply_one (f : RatFunc K) : (1 : DiffOp K).apply f = f := by simp [apply_def]

@[simp, grind =]
theorem apply_add (L₁ L₂ : DiffOp K) (f : RatFunc K) :
    (L₁ + L₂).apply f = L₁.apply f + L₂.apply f := by simp [apply_def]

@[simp, grind =]
theorem apply_neg (L : DiffOp K) (f : RatFunc K) :
    (-L).apply f = -L.apply f := by simp [apply_def]

@[simp, grind =]
theorem apply_sub (L₁ L₂ : DiffOp K) (f : RatFunc K) :
    (L₁ - L₂).apply f = L₁.apply f - L₂.apply f := by simp [apply_def]

@[simp, grind =]
theorem apply_mul (L₁ L₂ : DiffOp K) (f : RatFunc K) :
    (L₁ * L₂).apply f = L₁.apply (L₂.apply f) := by simp [apply_def]

theorem apply_D_pow (k : ℕ) (f : RatFunc K) :
    ((D : DiffOp K) ^ k).apply f = RatFunc.deriv^[k] f := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', apply_mul, ih, apply_D, Function.iterate_succ_apply']

theorem apply_eq_sum (L : DiffOp K) (f : RatFunc K) :
    L.apply f = ∑ k ∈ L.toFinsupp.support, L.coeff k * RatFunc.deriv^[k] f := by
  conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq L]
  have hsum : ∀ (s : Finset ℕ),
      apply (∑ k ∈ s, (TauCeti.OreExtension.monomial k (L.coeff k) : DiffOp K)) f =
        ∑ k ∈ s, L.coeff k * RatFunc.deriv^[k] f := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, apply_add, ih, Finset.sum_insert hk,
        ← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← C_def, ← D_def,
        apply_mul, apply_C, apply_D_pow]
  exact hsum L.toFinsupp.support

@[simp, grind =]
theorem apply_firstOrderOp (b w f : RatFunc K) :
    (firstOrderOp b w).apply f = b * (RatFunc.deriv f - w * f) := by
  simp [firstOrderOp_def]

@[simp, grind =]
theorem apply_secondOrderOp (p q r f : RatFunc K) :
    (secondOrderOp p q r).apply f =
      p * RatFunc.deriv (RatFunc.deriv f) + q * RatFunc.deriv f + r * f := by
  simp [secondOrderOp_def, sq]

end DiffOp

end ArbitraryField

/-! ### 2. Real-Analytic Evaluation and Regularity -/

/-- Pointwise evaluation of a real rational function `f ∈ ℝ(X)` at `x ∈ ℝ` via its normalized
coprime representation `f.num.eval x / f.denom.eval x`. -/
noncomputable def evalReal (f : RatFunc ℝ) (x : ℝ) : ℝ :=
  f.num.eval x / f.denom.eval x

theorem evalReal_def (f : RatFunc ℝ) (x : ℝ) :
    evalReal f x = f.num.eval x / f.denom.eval x := rfl

private theorem denom_eval_ne_zero_and_evalReal_div {p q : ℝ[X]} {x : ℝ} (hqx : q.eval x ≠ 0) :
    (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q).denom.eval x ≠ 0 ∧
      evalReal (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) x =
        p.eval x / q.eval x := by
  have hq : q ≠ 0 := fun h0 ↦ hqx (by simp [h0])
  set f : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q
  obtain ⟨r, hr⟩ := (RatFunc.denom_dvd hq).2 ⟨p, rfl⟩
  have hf_den : f.denom.eval x ≠ 0 := fun h0 ↦ hqx (by rw [hr, Polynomial.eval_mul, h0, zero_mul])
  have hcross := congrArg (Polynomial.eval x)
    ((RatFunc.num_mul_eq_mul_denom_iff (p := p) hq).2 rfl)
  simp only [Polynomial.eval_mul] at hcross
  exact ⟨hf_den, by rw [evalReal_def, div_eq_div_iff hf_den hqx]; exact hcross⟩

@[simp, grind =]
theorem evalReal_algebraMap (p : ℝ[X]) (x : ℝ) :
    evalReal (algebraMap ℝ[X] (RatFunc ℝ) p) x = p.eval x := by
  simp [evalReal_def]

@[simp, grind =]
theorem evalReal_C (c : ℝ) (x : ℝ) : evalReal (RatFunc.C c) x = c := by
  simp [evalReal_def]

@[simp]
theorem evalReal_zero (x : ℝ) : evalReal 0 x = 0 := by
  simp [evalReal_def]

@[simp]
theorem evalReal_one (x : ℝ) : evalReal 1 x = 1 := by
  simp [evalReal_def]

@[simp, grind =]
theorem evalReal_X (x : ℝ) : evalReal RatFunc.X x = x := by
  simp [evalReal_def]

theorem denom_C_eval_ne_zero (c x : ℝ) : (RatFunc.C c).denom.eval x ≠ 0 := by
  simp

@[scoped simp]
theorem denom_neg (f : RatFunc ℝ) : (-f).denom = f.denom := by
  have hneg : -f = algebraMap ℝ[X] (RatFunc ℝ) (-f.num) / algebraMap ℝ[X] (RatFunc ℝ) f.denom := by
    conv_lhs => rw [← f.num_div_denom]
    rw [map_neg, neg_div]
  refine ((RatFunc.num_eq_and_denom_eq_iff_eq_div ?_ f.monic_denom).2 hneg).2
  exact f.isCoprime_num_denom.neg_left

@[simp, grind =]
theorem evalReal_neg (f : RatFunc ℝ) (x : ℝ) : evalReal (-f) x = -evalReal f x := by
  have hneg : -f = algebraMap ℝ[X] (RatFunc ℝ) (-f.num) / algebraMap ℝ[X] (RatFunc ℝ) f.denom := by
    conv_lhs => rw [← f.num_div_denom]
    rw [map_neg, neg_div]
  by_cases hf : f.denom.eval x = 0
  · simp [evalReal_def, hf]
  · rw [hneg, (denom_eval_ne_zero_and_evalReal_div hf).2, Polynomial.eval_neg, neg_div,
      evalReal_def]

theorem denom_add_eval_ne_zero {f g : RatFunc ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (hg : g.denom.eval x ≠ 0) :
    (f + g).denom.eval x ≠ 0 := by
  have hfg : f + g =
      algebraMap ℝ[X] (RatFunc ℝ) (f.num * g.denom + f.denom * g.num) /
        algebraMap ℝ[X] (RatFunc ℝ) (f.denom * g.denom) := by
    conv_lhs => rw [← f.num_div_denom, ← g.num_div_denom]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero g.denom_ne_zero), map_add, map_mul, map_mul, map_mul]
  rw [hfg]
  exact (denom_eval_ne_zero_and_evalReal_div (by simp [hf, hg])).1

theorem evalReal_add {f g : RatFunc ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (hg : g.denom.eval x ≠ 0) :
    evalReal (f + g) x = evalReal f x + evalReal g x := by
  have hfg : f + g =
      algebraMap ℝ[X] (RatFunc ℝ) (f.num * g.denom + f.denom * g.num) /
        algebraMap ℝ[X] (RatFunc ℝ) (f.denom * g.denom) := by
    conv_lhs => rw [← f.num_div_denom, ← g.num_div_denom]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero g.denom_ne_zero), map_add, map_mul, map_mul, map_mul]
  rw [hfg, (denom_eval_ne_zero_and_evalReal_div (by simp [hf, hg])).2]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, evalReal_def]
  field_simp

theorem denom_sub_eval_ne_zero {f g : RatFunc ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (hg : g.denom.eval x ≠ 0) :
    (f - g).denom.eval x ≠ 0 := by
  rw [sub_eq_add_neg]
  exact denom_add_eval_ne_zero hf (by simpa using hg)

theorem evalReal_sub {f g : RatFunc ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (hg : g.denom.eval x ≠ 0) :
    evalReal (f - g) x = evalReal f x - evalReal g x := by
  rw [sub_eq_add_neg, evalReal_add hf (by simpa using hg), evalReal_neg, ← sub_eq_add_neg]

theorem denom_mul_eval_ne_zero {f g : RatFunc ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (hg : g.denom.eval x ≠ 0) :
    (f * g).denom.eval x ≠ 0 := by
  have hfg : f * g =
      algebraMap ℝ[X] (RatFunc ℝ) (f.num * g.num) /
        algebraMap ℝ[X] (RatFunc ℝ) (f.denom * g.denom) := by
    conv_lhs => rw [← f.num_div_denom, ← g.num_div_denom]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  rw [hfg]
  exact (denom_eval_ne_zero_and_evalReal_div (by simp [hf, hg])).1

theorem evalReal_mul {f g : RatFunc ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (hg : g.denom.eval x ≠ 0) :
    evalReal (f * g) x = evalReal f x * evalReal g x := by
  have hfg : f * g =
      algebraMap ℝ[X] (RatFunc ℝ) (f.num * g.num) /
        algebraMap ℝ[X] (RatFunc ℝ) (f.denom * g.denom) := by
    conv_lhs => rw [← f.num_div_denom, ← g.num_div_denom]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  rw [hfg, (denom_eval_ne_zero_and_evalReal_div (by simp [hf, hg])).2]
  simp only [Polynomial.eval_mul, evalReal_def]
  field_simp

theorem denom_pow_eval_ne_zero {f : RatFunc ℝ} {x : ℝ} (hf : f.denom.eval x ≠ 0) (n : ℕ) :
    (f ^ n).denom.eval x ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact denom_mul_eval_ne_zero ih hf

theorem evalReal_pow {f : RatFunc ℝ} {x : ℝ} (hf : f.denom.eval x ≠ 0) (n : ℕ) :
    evalReal (f ^ n) x = evalReal f x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, evalReal_mul (denom_pow_eval_ne_zero hf n) hf, ih, pow_succ]

theorem denom_div_eval_ne_zero {f g : RatFunc ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (hgx : evalReal g x ≠ 0) :
    (f / g).denom.eval x ≠ 0 := by
  have hgn : g.num.eval x ≠ 0 := fun h0 ↦ hgx (by simp [evalReal_def, h0])
  have hdiv : f / g =
      algebraMap ℝ[X] (RatFunc ℝ) (f.num * g.denom) /
        algebraMap ℝ[X] (RatFunc ℝ) (f.denom * g.num) := by
    conv_lhs => rw [← f.num_div_denom, ← g.num_div_denom]
    rw [div_div_div_eq, ← map_mul, ← map_mul]
  rw [hdiv]
  exact (denom_eval_ne_zero_and_evalReal_div (by simp [hf, hgn])).1

theorem evalReal_div {f g : RatFunc ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (hg : g.denom.eval x ≠ 0) (hgx : evalReal g x ≠ 0) :
    evalReal (f / g) x = evalReal f x / evalReal g x := by
  have hgn : g.num.eval x ≠ 0 := fun h0 ↦ hgx (by simp [evalReal_def, h0])
  have hdiv : f / g =
      algebraMap ℝ[X] (RatFunc ℝ) (f.num * g.denom) /
        algebraMap ℝ[X] (RatFunc ℝ) (f.denom * g.num) := by
    conv_lhs => rw [← f.num_div_denom, ← g.num_div_denom]
    rw [div_div_div_eq, ← map_mul, ← map_mul]
  rw [hdiv, (denom_eval_ne_zero_and_evalReal_div (by simp [hf, hgn])).2]
  simp only [Polynomial.eval_mul, evalReal_def]
  field_simp

theorem denom_sum_eval_ne_zero {ι : Type*} (s : Finset ι) {f : ι → RatFunc ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, (f i).denom.eval x ≠ 0) :
    (∑ i ∈ s, f i).denom.eval x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact denom_add_eval_ne_zero (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem evalReal_sum {ι : Type*} (s : Finset ι) {f : ι → RatFunc ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, (f i).denom.eval x ≠ 0) :
    evalReal (∑ i ∈ s, f i) x = ∑ i ∈ s, evalReal (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, (f i).denom.eval x ≠ 0 :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, evalReal_add ha_ne (denom_sum_eval_ne_zero s hs_ne),
      ih hs_ne, Finset.sum_insert ha]

theorem denom_prod_eval_ne_zero {ι : Type*} (s : Finset ι) {f : ι → RatFunc ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, (f i).denom.eval x ≠ 0) :
    (∏ i ∈ s, f i).denom.eval x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact denom_mul_eval_ne_zero (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem evalReal_prod {ι : Type*} (s : Finset ι) {f : ι → RatFunc ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, (f i).denom.eval x ≠ 0) :
    evalReal (∏ i ∈ s, f i) x = ∏ i ∈ s, evalReal (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, (f i).denom.eval x ≠ 0 :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, evalReal_mul ha_ne (denom_prod_eval_ne_zero s hs_ne),
      ih hs_ne, Finset.prod_insert ha]

theorem denom_deriv_eval_ne_zero {f : RatFunc ℝ} {x : ℝ} (hf : f.denom.eval x ≠ 0) :
    (RatFunc.deriv f).denom.eval x ≠ 0 := by
  rw [RatFunc.deriv_def]
  exact (denom_eval_ne_zero_and_evalReal_div (by simp [hf])).1

theorem denom_iterate_deriv_eval_ne_zero {f : RatFunc ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (k : ℕ) :
    (RatFunc.deriv^[k] f).denom.eval x ≠ 0 := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact denom_deriv_eval_ne_zero ih

/-- At any pole-free point `x`, `evalReal f` has analytic derivative
`evalReal (RatFunc.deriv f) x`. -/
theorem hasDerivAt_evalReal {f : RatFunc ℝ} {x : ℝ} (hf : f.denom.eval x ≠ 0) :
    HasDerivAt (evalReal f) (evalReal (RatFunc.deriv f) x) x := by
  have hd := (f.num.hasDerivAt x).div (f.denom.hasDerivAt x) hf
  have heq : evalReal (RatFunc.deriv f) x =
      (f.num.derivative.eval x * f.denom.eval x - f.num.eval x * f.denom.derivative.eval x) /
        f.denom.eval x ^ 2 := by
    rw [RatFunc.deriv_def, (denom_eval_ne_zero_and_evalReal_div (by simp [hf])).2]
    simp
  rwa [heq]

theorem deriv_evalReal {f : RatFunc ℝ} {x : ℝ} (hf : f.denom.eval x ≠ 0) :
    _root_.deriv (evalReal f) x = evalReal (RatFunc.deriv f) x :=
  (hasDerivAt_evalReal hf).deriv

/-- Smoothness (`C^n` for any `n : ℕ∞ω`, including `∞` and `ω`) of `evalReal f` away from
poles. -/
theorem contDiffAt_evalReal {f : RatFunc ℝ} {x : ℝ} {n : ℕ∞ω} (hf : f.denom.eval x ≠ 0) :
    ContDiffAt ℝ n (evalReal f) x := by
  have hnum : ContDiffAt ℝ n (fun t ↦ f.num.eval t) x := by
    simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) f.num n).contDiffAt
  have hden : ContDiffAt ℝ n (fun t ↦ f.denom.eval t) x := by
    simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) f.denom n).contDiffAt
  exact hnum.div hden hf

/-- Analytic derivative of `evalReal (RatFunc.deriv^[k] f)` equals `deriv^[k] (evalReal f)`
away from poles of `f`. -/
theorem iterate_deriv_evalReal {f : RatFunc ℝ} {x : ℝ} (hf : f.denom.eval x ≠ 0) :
    ∀ k : ℕ, _root_.deriv^[k] (evalReal f) x = evalReal (RatFunc.deriv^[k] f) x
  | 0 => rfl
  | k + 1 => by
    have hev : _root_.deriv^[k] (evalReal f) =ᶠ[𝓝 x]
        fun t ↦ evalReal (RatFunc.deriv^[k] f) t := by
      have hcont : ContinuousAt (fun t ↦ f.denom.eval t) x := Polynomial.continuousAt f.denom
      filter_upwards [hcont.eventually_ne hf] with t ht
      exact iterate_deriv_evalReal ht k
    rw [Function.iterate_succ_apply', hev.deriv_eq,
      deriv_evalReal (denom_iterate_deriv_eval_ne_zero hf k), Function.iterate_succ_apply']

/-- **Rational identity theorem on open intervals**: if `a < b` and `evalReal f` agrees with
`evalReal g` at every pole-free point of `(a, b)`, then `f = g` in `RatFunc ℝ`. -/
theorem eq_of_evalReal_eqOn_Ioo {a b : ℝ} (hab : a < b) {f g : RatFunc ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f.denom.eval x ≠ 0 → g.denom.eval x ≠ 0 →
      evalReal f x = evalReal g x) : f = g := by
  have hpoly : f.num * g.denom = g.num * f.denom := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hfin : ((f.denom.roots.toFinset : Set ℝ) ∪ g.denom.roots.toFinset).Finite :=
      (Finset.finite_toSet _).union (Finset.finite_toSet _)
    have hinf : (Set.Ioo a b \ ((f.denom.roots.toFinset : Set ℝ) ∪
        g.denom.roots.toFinset)).Infinite :=
      (Set.Ioo_infinite hab).sdiff hfin
    refine hinf.mono fun x hx ↦ ?_
    have hxIoo : x ∈ Set.Ioo a b := hx.1
    have hfx : f.denom.eval x ≠ 0 := fun h0 ↦
      hx.2 (Set.mem_union_left _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots f.denom_ne_zero).mpr h0)))
    have hgx : g.denom.eval x ≠ 0 := fun h0 ↦
      hx.2 (Set.mem_union_right _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots g.denom_ne_zero).mpr h0)))
    have hev := h x hxIoo hfx hgx
    simp only [evalReal_def, div_eq_div_iff hfx hgx] at hev
    simpa [Polynomial.eval_mul] using hev
  have h1 := congrArg (algebraMap ℝ[X] (RatFunc ℝ)) hpoly
  simp only [map_mul] at h1
  rw [← f.num_div_denom, ← g.num_div_denom]
  exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
    (RatFunc.algebraMap_ne_zero g.denom_ne_zero)).mpr h1

/-- Convenience form of the rational identity theorem using `f = 0` on `(a, b)` away from poles
of `f`. -/
theorem eq_zero_of_evalReal_eqOn_Ioo {a b : ℝ} (hab : a < b) {f : RatFunc ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f.denom.eval x ≠ 0 → evalReal f x = 0) : f = 0 :=
  eq_of_evalReal_eqOn_Ioo hab fun x hx hfx _ ↦ by simpa using h x hx hfx

namespace DiffOp

/-- Regularity of a real rational differential operator `L` at `x ∈ ℝ`: none of the rational
coefficients `L.coeff k` has a pole at `x`. -/
def IsRegularAt (L : DiffOp ℝ) (x : ℝ) : Prop :=
  ∀ k : ℕ, (L.coeff k).denom.eval x ≠ 0

theorem isRegularAt_def (L : DiffOp ℝ) (x : ℝ) :
    L.IsRegularAt x = ∀ k : ℕ, (L.coeff k).denom.eval x ≠ 0 := rfl

@[simp, grind =]
theorem isRegularAt_iff {L : DiffOp ℝ} {x : ℝ} :
    L.IsRegularAt x ↔ ∀ k : ℕ, (L.coeff k).denom.eval x ≠ 0 := Iff.rfl

theorem isRegularAt_C {f : RatFunc ℝ} {x : ℝ} (hf : f.denom.eval x ≠ 0) :
    (C f).IsRegularAt x := fun k ↦ by
  rw [coeff_C]
  split_ifs <;> simp [hf]

theorem isRegularAt_D (x : ℝ) : (D : DiffOp ℝ).IsRegularAt x := fun k ↦ by
  rw [coeff_D]
  split_ifs <;> simp

theorem isRegularAt_firstOrderOp {b w : RatFunc ℝ} {x : ℝ}
    (hb : b.denom.eval x ≠ 0) (hw : w.denom.eval x ≠ 0) :
    (firstOrderOp b w).IsRegularAt x := fun k ↦ by
  rw [coeff_firstOrderOp]
  split_ifs
  · exact hb
  · simpa using denom_mul_eval_ne_zero hb hw
  · simp

theorem isRegularAt_secondOrderOp {p q r : RatFunc ℝ} {x : ℝ}
    (hp : p.denom.eval x ≠ 0) (hq : q.denom.eval x ≠ 0) (hr : r.denom.eval x ≠ 0) :
    (secondOrderOp p q r).IsRegularAt x := fun k ↦ by
  rw [coeff_secondOrderOp]
  split_ifs
  · exact hp
  · exact hq
  · exact hr
  · simp

theorem IsRegularAt.add {L₁ L₂ : DiffOp ℝ} {x : ℝ}
    (h₁ : L₁.IsRegularAt x) (h₂ : L₂.IsRegularAt x) : (L₁ + L₂).IsRegularAt x := fun k ↦ by
  rw [TauCeti.OreExtension.coeff_add]
  exact denom_add_eval_ne_zero (h₁ k) (h₂ k)

theorem IsRegularAt.neg {L : DiffOp ℝ} {x : ℝ} (h : L.IsRegularAt x) : (-L).IsRegularAt x :=
  fun k ↦ by
    rw [TauCeti.OreExtension.coeff_neg]
    simpa using h k

theorem IsRegularAt.sub {L₁ L₂ : DiffOp ℝ} {x : ℝ}
    (h₁ : L₁.IsRegularAt x) (h₂ : L₂.IsRegularAt x) : (L₁ - L₂).IsRegularAt x :=
  h₁.add h₂.neg

private theorem isRegularAt_D_mul {L : DiffOp ℝ} {x : ℝ} (h : L.IsRegularAt x) :
    (D * L).IsRegularAt x := by
  intro k
  cases k with
  | zero =>
    rw [coeff_D_mul_zero]
    exact denom_deriv_eval_ne_zero (h 0)
  | succ k =>
    rw [coeff_D_mul_succ]
    exact denom_add_eval_ne_zero (h k) (denom_deriv_eval_ne_zero (h (k + 1)))

private theorem isRegularAt_D_pow_mul {L : DiffOp ℝ} {x : ℝ} (h : L.IsRegularAt x) :
    ∀ k : ℕ, (D ^ k * L).IsRegularAt x
  | 0 => by simpa using h
  | k + 1 => by
    rw [pow_succ', mul_assoc]
    exact isRegularAt_D_mul (isRegularAt_D_pow_mul h k)

private theorem isRegularAt_C_mul {f : RatFunc ℝ} {L : DiffOp ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (h : L.IsRegularAt x) : (C f * L).IsRegularAt x := fun k ↦ by
  rw [coeff_C_mul]
  exact denom_mul_eval_ne_zero hf (h k)

theorem IsRegularAt.mul {L₁ L₂ : DiffOp ℝ} {x : ℝ}
    (h₁ : L₁.IsRegularAt x) (h₂ : L₂.IsRegularAt x) : (L₁ * L₂).IsRegularAt x := by
  rw [← TauCeti.OreExtension.sum_monomial_eq L₁, Finset.sum_mul]
  have hsum : ∀ (s : Finset ℕ), (∀ k ∈ s, (L₁.coeff k).denom.eval x ≠ 0) →
      IsRegularAt (∑ k ∈ s, TauCeti.OreExtension.monomial k (L₁.coeff k) * L₂) x := by
    classical
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      intro _; simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      have hk_ne := hs k (Finset.mem_insert_self k s)
      have hs_ne : ∀ j ∈ s, (L₁.coeff j).denom.eval x ≠ 0 :=
        fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      refine IsRegularAt.add ?_ (ih hs_ne)
      rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← C_def, ← D_def, mul_assoc]
      exact isRegularAt_C_mul hk_ne (isRegularAt_D_pow_mul h₂ k)
  exact hsum _ fun k _ ↦ h₁ k

theorem IsRegularAt.eventually {L : DiffOp ℝ} {x : ℝ} (h : L.IsRegularAt x) :
    ∀ᶠ t in 𝓝 x, L.IsRegularAt t := by
  have hfin : ∀ k ∈ L.toFinsupp.support, ∀ᶠ t in 𝓝 x, (L.coeff k).denom.eval t ≠ 0 := fun k _ ↦
    (Polynomial.continuousAt (L.coeff k).denom).eventually_ne (h k)
  filter_upwards [(Filter.eventually_all_finset L.toFinsupp.support).mpr hfin] with t ht k
  by_cases hk : k ∈ L.toFinsupp.support
  · exact ht k hk
  · have hc0 : L.coeff k = 0 := by simpa [TauCeti.OreExtension.coeff_def] using
      Finsupp.notMem_support_iff.mp hk
    simp [hc0]

/-- Real-analytic action of a rational differential operator `L ∈ ℝ(X)[D]` on `y : ℝ → ℝ` at
`x ∈ ℝ`: `∑ k, evalReal (L.coeff k) x * deriv^[k] y x`. -/
noncomputable def evalAnalytic (L : DiffOp ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ L.toFinsupp.support, evalReal (L.coeff k) x * _root_.deriv^[k] y x

theorem evalAnalytic_def (L : DiffOp ℝ) (y : ℝ → ℝ) (x : ℝ) :
    L.evalAnalytic y x =
      ∑ k ∈ L.toFinsupp.support, evalReal (L.coeff k) x * _root_.deriv^[k] y x := rfl

theorem evalAnalytic_eq_sum_range (L : DiffOp ℝ) (y : ℝ → ℝ) (x : ℝ) {n : ℕ}
    (hn : L.natDegree ≤ n) :
    L.evalAnalytic y x =
      ∑ k ∈ Finset.range (n + 1), evalReal (L.coeff k) x * _root_.deriv^[k] y x := by
  rw [evalAnalytic_def]
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_range]
    have hle := (TauCeti.OreExtension.le_natDegree_of_ne_zero
      (by simpa [TauCeti.OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hk)).trans hn
    omega
  · intro k _ hk
    have hc0 : L.coeff k = 0 := by simpa [TauCeti.OreExtension.coeff_def] using
      Finsupp.notMem_support_iff.mp hk
    simp [hc0]

theorem evalAnalytic_eq_sum_range_natDegree (L : DiffOp ℝ) (y : ℝ → ℝ) (x : ℝ) :
    L.evalAnalytic y x =
      ∑ k ∈ Finset.range (L.natDegree + 1), evalReal (L.coeff k) x * _root_.deriv^[k] y x :=
  evalAnalytic_eq_sum_range L y x le_rfl

@[simp]
theorem evalAnalytic_zero (y : ℝ → ℝ) (x : ℝ) : (0 : DiffOp ℝ).evalAnalytic y x = 0 := by
  simp [evalAnalytic_def]

@[simp, grind =]
theorem evalAnalytic_C (f : RatFunc ℝ) (y : ℝ → ℝ) (x : ℝ) :
    (C f).evalAnalytic y x = evalReal f x * y x := by
  rw [evalAnalytic_eq_sum_range (n := 0) (C f) y x (by simp)]
  simp

@[simp, grind =]
theorem evalAnalytic_D (y : ℝ → ℝ) (x : ℝ) :
    (D : DiffOp ℝ).evalAnalytic y x = _root_.deriv y x := by
  rw [evalAnalytic_eq_sum_range (n := 1) (D : DiffOp ℝ) y x (by simp)]
  simp [Finset.sum_range_succ]

@[simp, grind =]
theorem evalAnalytic_D_pow (k : ℕ) (y : ℝ → ℝ) (x : ℝ) :
    ((D : DiffOp ℝ) ^ k).evalAnalytic y x = _root_.deriv^[k] y x := by
  rw [evalAnalytic_eq_sum_range (n := k) ((D : DiffOp ℝ) ^ k) y x (by simp)]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · intro hk
    simp at hk

@[simp, grind =]
theorem evalAnalytic_firstOrderOp (b w : RatFunc ℝ) (y : ℝ → ℝ) (x : ℝ)
    (hb : b.denom.eval x ≠ 0) (hw : w.denom.eval x ≠ 0) :
    (firstOrderOp b w).evalAnalytic y x =
      evalReal b x * (_root_.deriv y x - evalReal w x * y x) := by
  rw [evalAnalytic_eq_sum_range (n := 1) _ y x (natDegree_firstOrderOp_le b w),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [coeff_firstOrderOp, Function.iterate_zero, id_eq, Function.iterate_one]
  norm_num
  rw [evalReal_mul hb hw]
  ring

@[simp, grind =]
theorem evalAnalytic_secondOrderOp (p q r : RatFunc ℝ) (y : ℝ → ℝ) (x : ℝ) :
    (secondOrderOp p q r).evalAnalytic y x =
      evalReal p x * _root_.deriv (_root_.deriv y) x +
        evalReal q x * _root_.deriv y x + evalReal r x * y x := by
  rw [evalAnalytic_eq_sum_range (n := 2) _ y x (natDegree_secondOrderOp_le p q r),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [coeff_secondOrderOp, Function.iterate_zero, id_eq, Function.iterate_succ_apply']
  norm_num
  ring

theorem evalAnalytic_add {L₁ L₂ : DiffOp ℝ} {y : ℝ → ℝ} {x : ℝ}
    (h₁ : L₁.IsRegularAt x) (h₂ : L₂.IsRegularAt x) :
    (L₁ + L₂).evalAnalytic y x = L₁.evalAnalytic y x + L₂.evalAnalytic y x := by
  rw [evalAnalytic_eq_sum_range (L₁ + L₂) y x (TauCeti.OreExtension.natDegree_add_le L₁ L₂),
    evalAnalytic_eq_sum_range L₁ y x (le_max_left _ _),
    evalAnalytic_eq_sum_range L₂ y x (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.OreExtension.coeff_add, evalReal_add (h₁ k) (h₂ k)]
  ring

theorem evalAnalytic_neg (L : DiffOp ℝ) (y : ℝ → ℝ) (x : ℝ) :
    (-L).evalAnalytic y x = -L.evalAnalytic y x := by
  have hdeg : (-L).natDegree ≤ L.natDegree := by
    refine TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
    rw [TauCeti.OreExtension.coeff_neg, TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hi,
      neg_zero]
  rw [evalAnalytic_eq_sum_range (-L) y x hdeg, evalAnalytic_eq_sum_range_natDegree L y x,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.OreExtension.coeff_neg, evalReal_neg]
  ring

theorem evalAnalytic_sub {L₁ L₂ : DiffOp ℝ} {y : ℝ → ℝ} {x : ℝ}
    (h₁ : L₁.IsRegularAt x) (h₂ : L₂.IsRegularAt x) :
    (L₁ - L₂).evalAnalytic y x = L₁.evalAnalytic y x - L₂.evalAnalytic y x := by
  rw [sub_eq_add_neg, evalAnalytic_add h₁ h₂.neg, evalAnalytic_neg, ← sub_eq_add_neg]

theorem evalAnalytic_smul (c : ℝ) (L : DiffOp ℝ) (y : ℝ → ℝ) (x : ℝ) :
    (c • L).evalAnalytic y x = c * L.evalAnalytic y x := by
  have hdeg : (c • L).natDegree ≤ L.natDegree := by
    refine TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
    rw [TauCeti.OreExtension.coeff_smul, TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hi,
      smul_zero]
  rw [evalAnalytic_eq_sum_range (c • L) y x hdeg, evalAnalytic_eq_sum_range_natDegree L y x,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.OreExtension.coeff_smul]
  change evalReal (c • L.coeff k) x * _root_.deriv^[k] y x =
    c * (evalReal (L.coeff k) x * _root_.deriv^[k] y x)
  rw [Algebra.smul_def, RatFunc.algebraMap_eq_C]
  by_cases hc : (L.coeff k).denom.eval x = 0
  · by_cases hc0 : c = 0
    · simp [hc0]
    · have hmul : RatFunc.C c * L.coeff k =
          algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C c * (L.coeff k).num) /
            algebraMap ℝ[X] (RatFunc ℝ) (L.coeff k).denom := by
        conv_lhs => rw [← (L.coeff k).num_div_denom, ← RatFunc.algebraMap_C c,
          mul_div_assoc', ← map_mul]
      have hden_eq : (RatFunc.C c * L.coeff k).denom = (L.coeff k).denom := by
        refine ((RatFunc.num_eq_and_denom_eq_iff_eq_div ?_ (L.coeff k).monic_denom).2 hmul).2
        rw [mul_comm]
        exact (L.coeff k).isCoprime_num_denom.mul_left
          ⟨Polynomial.C c⁻¹, 0, by simp [← map_mul, hc0]⟩
      simp [evalReal_def, hden_eq, hc]
  · rw [evalReal_mul (by simp) hc, evalReal_C, mul_assoc]

theorem evalAnalytic_congr {L : DiffOp ℝ} {y₁ y₂ : ℝ → ℝ} {x : ℝ} (h : y₁ =ᶠ[𝓝 x] y₂) :
    L.evalAnalytic y₁ x = L.evalAnalytic y₂ x := by
  rw [evalAnalytic_def, evalAnalytic_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ∀ m : ℕ, _root_.deriv^[m] y₁ =ᶠ[𝓝 x] _root_.deriv^[m] y₂ := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Filter.EventuallyEq.deriv ih
  rw [(hk k).eq_of_nhds]

/-- On any pole-free rational function `f ∈ ℝ(X)`, analytic evaluation agrees with algebraic
operator application `L.apply f`. -/
theorem evalAnalytic_evalReal {L : DiffOp ℝ} {f : RatFunc ℝ} {x : ℝ}
    (hL : L.IsRegularAt x) (hf : f.denom.eval x ≠ 0) :
    L.evalAnalytic (evalReal f) x = evalReal (L.apply f) x := by
  rw [evalAnalytic_def, apply_eq_sum]
  have hsupp : ∀ k ∈ L.toFinsupp.support,
      (L.coeff k * RatFunc.deriv^[k] f).denom.eval x ≠ 0 := fun k _ ↦
    denom_mul_eval_ne_zero (hL k) (denom_iterate_deriv_eval_ne_zero hf k)
  rw [evalReal_sum _ hsupp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalReal_mul (hL k) (denom_iterate_deriv_eval_ne_zero hf k), iterate_deriv_evalReal hf k]

private lemma contDiffAt_iterate_deriv_nat :
    ∀ (k : ℕ) {n : ℕ} {f : ℝ → ℝ} {x : ℝ},
      ContDiffAt ℝ (n + k : ℕ) f x → ContDiffAt ℝ n (_root_.deriv^[k] f) x
  | 0, _, _, _, hf => hf
  | k + 1, n, f, x, hf => by
    have hk := contDiffAt_iterate_deriv_nat k (n := n + 1)
      (hf.of_le (by exact_mod_cast (by omega : n + 1 + k ≤ n + (k + 1))))
    simpa only [Function.iterate_succ_apply'] using hk.derivWithin (m := (n : ℕ∞ω)) (by simp)

private lemma hasDerivAt_iterate_deriv_nat {k n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hk : 1 + k ≤ n) (hf : ContDiffAt ℝ n f x) :
    HasDerivAt (_root_.deriv^[k] f) (_root_.deriv^[k + 1] f x) x := by
  have h1 : ContDiffAt ℝ 1 (_root_.deriv^[k] f) x :=
    contDiffAt_iterate_deriv_nat k (hf.of_le (by exact_mod_cast hk))
  simpa only [Function.iterate_succ_apply'] using (h1.differentiableAt (by simp)).hasDerivAt

private lemma contDiffAt_evalAnalytic {L : DiffOp ℝ} {y : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hL : L.IsRegularAt x) (hy : ContDiffAt ℝ (n + L.natDegree : ℕ) y x) :
    ContDiffAt ℝ n (L.evalAnalytic y) x := by
  have hev : (fun t ↦ ∑ k ∈ Finset.range (L.natDegree + 1),
      evalReal (L.coeff k) t * _root_.deriv^[k] y t) =ᶠ[𝓝 x] L.evalAnalytic y :=
    Filter.Eventually.of_forall fun t ↦ (evalAnalytic_eq_sum_range_natDegree L y t).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
  refine ContDiffAt.sum fun k hk ↦ ?_
  have hkn : k ≤ L.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (contDiffAt_evalReal (hL k)).mul (contDiffAt_iterate_deriv_nat k
    (hy.of_le (by exact_mod_cast (by omega : n + k ≤ n + L.natDegree))))

private lemma evalAnalytic_D_mul {L : DiffOp ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hL : L.IsRegularAt x) (hy : ContDiffAt ℝ (L.natDegree + 1 : ℕ) y x) :
    (D * L).evalAnalytic y x = _root_.deriv (L.evalAnalytic y) x := by
  have hev : L.evalAnalytic y =ᶠ[𝓝 x]
      fun t ↦ ∑ k ∈ Finset.range (L.natDegree + 1),
        evalReal (L.coeff k) t * _root_.deriv^[k] y t :=
    Filter.Eventually.of_forall fun t ↦ evalAnalytic_eq_sum_range_natDegree L y t
  rw [hev.deriv_eq]
  have hterm : ∀ k ∈ Finset.range (L.natDegree + 1),
      HasDerivAt (fun t ↦ evalReal (L.coeff k) t * _root_.deriv^[k] y t)
        (evalReal (RatFunc.deriv (L.coeff k)) x * _root_.deriv^[k] y x +
          evalReal (L.coeff k) x * _root_.deriv^[k + 1] y x) x := fun k hk ↦ by
    have hkn : k ≤ L.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (hasDerivAt_evalReal (hL k)).fun_mul
      (hasDerivAt_iterate_deriv_nat (by omega : 1 + k ≤ L.natDegree + 1) hy)
  rw [(HasDerivAt.fun_sum hterm).deriv,
    evalAnalytic_eq_sum_range (n := L.natDegree + 1) (D * L) y x
      (TauCeti.OreExtension.natDegree_X_mul_le L),
    Finset.sum_add_distrib]
  have hL_range :
      ∑ k ∈ Finset.range (L.natDegree + 1 + 1),
        evalReal ((D * L).coeff k) x * _root_.deriv^[k] y x =
      evalReal ((D * L).coeff 0) x * _root_.deriv^[0] y x +
        ∑ k ∈ Finset.range (L.natDegree + 1),
          evalReal ((D * L).coeff (k + 1)) x * _root_.deriv^[k + 1] y x := by
    rw [Finset.sum_range_succ' (fun k ↦ evalReal (TauCeti.OreExtension.coeff (D * L) k) x *
      _root_.deriv^[k] y x) (L.natDegree + 1), add_comm]
  have htop_zero : L.coeff (L.natDegree + 1) = 0 :=
    TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  have hR1 :
      ∑ k ∈ Finset.range (L.natDegree + 1),
        evalReal (RatFunc.deriv (L.coeff k)) x * _root_.deriv^[k] y x =
      evalReal (RatFunc.deriv (L.coeff 0)) x * _root_.deriv^[0] y x +
        ∑ k ∈ Finset.range L.natDegree,
          evalReal (RatFunc.deriv (L.coeff (k + 1))) x * _root_.deriv^[k + 1] y x := by
    rw [Finset.sum_range_succ'
      (fun k ↦ evalReal (RatFunc.deriv (TauCeti.OreExtension.coeff L k)) x *
        _root_.deriv^[k] y x) L.natDegree, add_comm]
  have hR2 :
      ∑ k ∈ Finset.range (L.natDegree + 1),
        evalReal (L.coeff k) x * _root_.deriv^[k + 1] y x =
      (∑ k ∈ Finset.range L.natDegree,
        evalReal (L.coeff k) x * _root_.deriv^[k + 1] y x) +
        evalReal (L.coeff L.natDegree) x * _root_.deriv^[L.natDegree + 1] y x :=
    Finset.sum_range_succ _ _
  have hL2 :
      ∑ k ∈ Finset.range (L.natDegree + 1),
        evalReal ((D * L).coeff (k + 1)) x * _root_.deriv^[k + 1] y x =
      (∑ k ∈ Finset.range L.natDegree,
        evalReal ((D * L).coeff (k + 1)) x * _root_.deriv^[k + 1] y x) +
        evalReal ((D * L).coeff (L.natDegree + 1)) x * _root_.deriv^[L.natDegree + 1] y x :=
    Finset.sum_range_succ _ _
  rw [hL_range, hL2, hR1, hR2]
  simp only [coeff_D_mul_zero, coeff_D_mul_succ, htop_zero, RatFunc.deriv_zero, add_zero]
  have hmid :
      ∑ k ∈ Finset.range L.natDegree,
        evalReal (L.coeff k + RatFunc.deriv (L.coeff (k + 1))) x * _root_.deriv^[k + 1] y x =
      ∑ k ∈ Finset.range L.natDegree,
        (evalReal (L.coeff k) x * _root_.deriv^[k + 1] y x +
          evalReal (RatFunc.deriv (L.coeff (k + 1))) x * _root_.deriv^[k + 1] y x) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + 1 ≤ L.natDegree := Finset.mem_range.mp hk
    rw [evalReal_add (hL k) (denom_deriv_eval_ne_zero (hL (k + 1)))]
    ring
  rw [hmid, Finset.sum_add_distrib]
  ring

private lemma evalAnalytic_D_pow_mul :
    ∀ (m : ℕ) {L : DiffOp ℝ} {y : ℝ → ℝ} {x : ℝ},
      L.IsRegularAt x → ContDiffAt ℝ (m + L.natDegree : ℕ) y x →
      (D ^ m * L).evalAnalytic y x = _root_.deriv^[m] (L.evalAnalytic y) x
  | 0, _, _, _, _, _ => by simp
  | m + 1, L, y, x, hL, hy => by
    have hdeg_le : (D ^ m * L).natDegree ≤ m + L.natDegree :=
      TauCeti.OreExtension.natDegree_X_pow_mul_le L m
    have hev : (D ^ m * L).evalAnalytic y =ᶠ[𝓝 x]
        fun t ↦ _root_.deriv^[m] (L.evalAnalytic y) t := by
      have hy_ev : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ (m + L.natDegree : ℕ) y t :=
        (hy.of_le (by exact_mod_cast (by omega : m + L.natDegree ≤ m + 1 + L.natDegree))).eventually
          (by exact_mod_cast WithTop.coe_ne_top)
      filter_upwards [(isRegularAt_D_pow_mul hL m).eventually, hL.eventually, hy_ev]
        with t _ hLt hyt
      exact evalAnalytic_D_pow_mul m hLt hyt
    rw [pow_succ', mul_assoc, evalAnalytic_D_mul (isRegularAt_D_pow_mul hL m)
      (hy.of_le (by exact_mod_cast (by omega : (D ^ m * L).natDegree + 1 ≤ m + 1 + L.natDegree))),
      Function.iterate_succ_apply', hev.deriv_eq]

private lemma evalAnalytic_C_mul (f : RatFunc ℝ) (L : DiffOp ℝ) (y : ℝ → ℝ) (x : ℝ)
    (hf : f.denom.eval x ≠ 0) (hL : L.IsRegularAt x) :
    (C f * L).evalAnalytic y x = evalReal f x * L.evalAnalytic y x := by
  have hdeg : (C f * L).natDegree ≤ L.natDegree := by
    refine TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
    rw [coeff_C_mul, TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hi, mul_zero]
  rw [evalAnalytic_eq_sum_range (C f * L) y x hdeg, evalAnalytic_eq_sum_range_natDegree L y x,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul, evalReal_mul hf (hL k), mul_assoc]

/-- **Analytic composition of rational differential operators**: at any point `x` where both
`L₁` and `L₂` are regular, for `C^(L₁.natDegree + L₂.natDegree)` functions `y`,
`(L₁ * L₂).evalAnalytic y x = L₁.evalAnalytic (L₂.evalAnalytic y) x`. -/
theorem evalAnalytic_mul {L₁ L₂ : DiffOp ℝ} {y : ℝ → ℝ} {x : ℝ}
    (h₁ : L₁.IsRegularAt x) (h₂ : L₂.IsRegularAt x)
    (hy : ContDiffAt ℝ (L₁.natDegree + L₂.natDegree : ℕ) y x) :
    (L₁ * L₂).evalAnalytic y x = L₁.evalAnalytic (L₂.evalAnalytic y) x := by
  have hsum : ∀ (s : Finset ℕ), (∀ k ∈ s, (L₁.coeff k).denom.eval x ≠ 0) →
      (∀ k ∈ s, k ≤ L₁.natDegree) →
      (∑ k ∈ s, C (L₁.coeff k) * D ^ k * L₂).evalAnalytic y x =
        ∑ k ∈ s, evalReal (L₁.coeff k) x * _root_.deriv^[k] (L₂.evalAnalytic y) x := by
    classical
    intro s hs hle
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have hk_ne := hs k (Finset.mem_insert_self k s)
      have hs_ne : ∀ j ∈ s, (L₁.coeff j).denom.eval x ≠ 0 :=
        fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      have hk_le := hle k (Finset.mem_insert_self k s)
      have hs_le : ∀ j ∈ s, j ≤ L₁.natDegree := fun j hj ↦ hle j (Finset.mem_insert_of_mem hj)
      have hterm_reg : (C (L₁.coeff k) * D ^ k * L₂).IsRegularAt x := by
        rw [mul_assoc]
        exact isRegularAt_C_mul hk_ne (isRegularAt_D_pow_mul h₂ k)
      have hsum_reg : IsRegularAt (∑ j ∈ s, C (L₁.coeff j) * D ^ j * L₂) x := by
        clear hk ih hk_ne hk_le hterm_reg
        have hreg_aux : ∀ (u : Finset ℕ),
            (∀ j ∈ u, (L₁.coeff j).denom.eval x ≠ 0) →
            IsRegularAt (∑ j ∈ u, C (L₁.coeff j) * D ^ j * L₂) x := by
          intro u hu
          induction u using Finset.induction_on with
          | empty => intro _; simp
          | insert a t ha ih' =>
            rw [Finset.sum_insert ha]
            refine IsRegularAt.add ?_
              (ih' fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
            rw [mul_assoc]
            exact isRegularAt_C_mul (hu a (Finset.mem_insert_self a t))
              (isRegularAt_D_pow_mul h₂ a)
        exact hreg_aux s hs_ne
      rw [Finset.sum_insert hk, evalAnalytic_add hterm_reg hsum_reg, ih hs_ne hs_le,
        Finset.sum_insert hk, mul_assoc,
        evalAnalytic_C_mul _ _ y x hk_ne (isRegularAt_D_pow_mul h₂ k),
        evalAnalytic_D_pow_mul k h₂ (hy.of_le (by exact_mod_cast (by omega : k + L₂.natDegree ≤
          L₁.natDegree + L₂.natDegree)))]
  have hdecomp : L₁ * L₂ = ∑ k ∈ L₁.toFinsupp.support, C (L₁.coeff k) * D ^ k * L₂ := by
    conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq L₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← C_def, ← D_def]
  rw [hdecomp, evalAnalytic_def]
  exact hsum _ (fun k _ ↦ h₁ k) fun k hk ↦ TauCeti.OreExtension.le_natDegree_of_ne_zero
    (by simpa [TauCeti.OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hk)

/-- Analytic composition for `C^∞` functions `y` at regular points of `L₁` and `L₂`. -/
theorem evalAnalytic_mul_of_contDiffAt_infty {L₁ L₂ : DiffOp ℝ} {y : ℝ → ℝ} {x : ℝ}
    (h₁ : L₁.IsRegularAt x) (h₂ : L₂.IsRegularAt x) (hy : ContDiffAt ℝ ∞ y x) :
    (L₁ * L₂).evalAnalytic y x = L₁.evalAnalytic (L₂.evalAnalytic y) x :=
  evalAnalytic_mul h₁ h₂ (hy.of_le (by simp))

end DiffOp

end Papers.arxiv_2110_04059
