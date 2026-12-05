module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucien Lapierre, Petr Lisonek,
   "Non-existence results for vectorial bent functions with Dillon exponent", arXiv:2110.15585
   (v1), https://arxiv.org/abs/2110.15585. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Kloosterman.BinaryKloosterman
public import Mathlib.FieldTheory.IntermediateField.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement

/-!
# Core Definitions: Walsh Transforms, Bent and Hyperbent Functions, and Dillon Monomials

This module formalizes the foundational definitions and structural API for
`arXiv:2110.15585v1` (*Non-existence results for vectorial bent functions with Dillon exponent*
by Lucien Lapierre and Petr Lisoněk). All declarations reside in
`namespace Papers.arxiv_2110_15585` and are proved under standard Lean axioms.

## Main declarations

- `walshTransform`, `walshTransform_def`, `walshTransform_eq_sum_ite_trace`,
  `walshTransform_comp_mul_right`, `walshTransform_eq_walshTransform_trace`: integer-valued
  Walsh transform $W_f(a, b) = \sum_{x \in E} (-1)^{\mathrm{Tr}(b f(x)) + \mathrm{Tr}(a x)}$ of
  a map $f : E \to K$ between finite fields of characteristic $2$, together with linear domain
  rescaling and scalar component reduction.
- `IsBent`, `IsHyperbent`, `isBent_iff_of_even_binaryDegree`, `isBent_iff_units`,
  `isBent_comp_mul_right_iff`, `isBent_iff_forall_trace_comp`, `IsHyperbent.isBent`,
  `not_bijective_pow_zero`, `bijective_pow_iff_coprime`, `bijective_pow_iff`: bent and hyperbent
  predicates on finite fields of characteristic $2$, trace-component bentness characterization,
  and coprimality characterization of bijective monomial substitutions.
- `IsKloostermanZero`, `unitCoset`, `dillonMonomial`, `absDillonMonomial`,
  `trace_mul_dillonMonomial`, `trace_mul_dillonMonomial_eq_absDillonMonomial`: Kloosterman zeros
  in $F^\times$, multiplicative subfield unit cosets $a K^\times \subseteq M$, vectorial Dillon
  monomials $x \mapsto \mathrm{Tr}_{L/K}(a x^{2^m - 1})$, and Boolean Dillon monomials
  $x \mapsto \mathrm{Tr}_{L/\mathbb{F}_2}(a x^{2^m - 1})$.
- `frobeniusSubfield`, `frobeniusIntermediateField`, `binaryDegree_frobeniusSubfield`,
  `binaryDegree_frobeniusIntermediateField`, `mem_range_algebraMap_iff_pow_two_pow_eq_self`,
  `frobeniusSubfieldRingEquivGaloisField`, `galoisFieldRingHom`, `galoisFieldAlgebra`,
  `frobeniusSubfieldAlgebra`, `frobeniusSubfield_isScalarTower`: canonical Frobenius-fixed
  subfields and intermediate fields $\{x \in L \mid x^{2^m} = x\}$, exact degree formulas, and
  coherent `GaloisField` embeddings and scalar towers.
-/

public section

namespace Papers.arxiv_2110_15585

open FiniteField

/-! ### 1. Walsh Transform -/

section WalshTransform

private lemma zmod_two_sign_mul (u v : ZMod 2) :
    (if u = 0 then (1 : ℤ) else -1) * (if v = 0 then (1 : ℤ) else -1) =
      if u + v = 0 then 1 else -1 := by
  decide +revert

/-- Integer-valued Walsh transform
$W_f(a, b) = \sum_{x \in E} (-1)^{\mathrm{Tr}_{K/\mathbb{F}_2}(b f(x)) +
\mathrm{Tr}_{E/\mathbb{F}_2}(a x)}$ of a function $f : E \to K$ between finite fields of
characteristic $2$. -/
noncomputable def walshTransform {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] (f : E → K) (a : E) (b : K) : ℤ :=
  ∑ x : E, binaryAddChar K ℤ (b * f x) * binaryAddChar E ℤ (a * x)

/-- Defining character-sum formula for `walshTransform`. -/
theorem walshTransform_def {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] (f : E → K) (a : E) (b : K) :
    walshTransform f a b =
      ∑ x : E, binaryAddChar K ℤ (b * f x) * binaryAddChar E ℤ (a * x) := by rfl

/-- Explicit trace-sign sum representation
$W_f(a, b) = \sum_{x \in E} (-1)^{\mathrm{Tr}_{K/\mathbb{F}_2}(b f(x)) +
\mathrm{Tr}_{E/\mathbb{F}_2}(a x)}$ in terms of `Algebra.trace (ZMod 2)`. -/
theorem walshTransform_eq_sum_ite_trace {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Algebra (ZMod 2) E] [Field K] [Finite K] [CharP K 2] [Algebra (ZMod 2) K]
    (f : E → K) (a : E) (b : K) :
    walshTransform f a b =
      ∑ x : E,
        if Algebra.trace (ZMod 2) K (b * f x) + Algebra.trace (ZMod 2) E (a * x) = 0 then 1
        else -1 := by
  rw [walshTransform_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [binaryAddChar_apply, binaryAddChar_apply, zmod_two_sign_mul]

/-- Change of variables $y = v x$ ($v \neq 0$) in `walshTransform`:
$W_{x \mapsto f(v x)}(a, b) = W_f(v^{-1} a, b)$. -/
theorem walshTransform_comp_mul_right {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] (f : E → K) {v : E} (hv : v ≠ 0) (a : E) (b : K) :
    walshTransform (fun x ↦ f (v * x)) a b = walshTransform f (v⁻¹ * a) b := by
  symm
  rw [walshTransform_def, walshTransform_def, ← Equiv.sum_comp (Equiv.mulLeft₀ v hv)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Equiv.mulLeft₀_apply]
  have hmul : v⁻¹ * a * (v * x) = a * x := by
    calc
      v⁻¹ * a * (v * x) = a * (v⁻¹ * v) * x := by ring
      _ = a * x := by rw [inv_mul_cancel₀ hv, mul_one]
  rw [hmul]

/-- Reduction of `walshTransform f a b` to the Boolean Walsh transform of the scalar trace
component $x \mapsto \mathrm{Tr}_{K/\mathbb{F}_2}(b f(x))$ at $(a, 1)$. -/
theorem walshTransform_eq_walshTransform_trace {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] [Algebra (ZMod 2) K] (f : E → K) (a : E) (b : K) :
    walshTransform f a b =
      walshTransform (fun x ↦ Algebra.trace (ZMod 2) K (b * f x)) a (1 : ZMod 2) := by
  rw [walshTransform_def, walshTransform_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [one_mul, binaryAddChar_comp_trace (F := ZMod 2) (E := K)]

end WalshTransform

/-! ### 2. Bent and Hyperbent Functions -/

section BentAndHyperbent

/-- A function $f : E \to K$ between finite fields of characteristic $2$ is *bent* if the binary
degree $n = [E : \mathbb{F}_2]$ is even and $|W_f(a, b)| = 2^{n / 2}$ for every $a \in E$ and
every nonzero $b \in K^\times$. -/
def IsBent {E K : Type*} [Field E] [Fintype E] [CharP E 2] [Field K] [Finite K] [CharP K 2]
    (f : E → K) : Prop :=
  Even (binaryDegree E) ∧
    ∀ (a : E) {b : K}, b ≠ 0 → |walshTransform f a b| = (2 : ℤ) ^ (binaryDegree E / 2)

/-- Defining formula for `IsBent`. -/
theorem isBent_def {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] (f : E → K) :
    IsBent f =
      (Even (binaryDegree E) ∧
        ∀ (a : E) {b : K}, b ≠ 0 →
          |walshTransform f a b| = (2 : ℤ) ^ (binaryDegree E / 2)) := by rfl

/-- Logical characterization of `IsBent`. -/
@[simp, grind =]
theorem isBent_iff {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] (f : E → K) :
    IsBent f ↔
      Even (binaryDegree E) ∧
        ∀ (a : E) {b : K}, b ≠ 0 →
          |walshTransform f a b| = (2 : ℤ) ^ (binaryDegree E / 2) :=
  Iff.rfl

/-- Every bent function $f : E \to K$ has even domain binary degree $[E : \mathbb{F}_2]$. -/
theorem IsBent.even_binaryDegree {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] {f : E → K} (hf : IsBent f) :
    Even (binaryDegree E) :=
  hf.1

/-- Walsh magnitude identity $|W_f(a, b)| = 2^{[E : \mathbb{F}_2] / 2}$ for a bent function $f$
and $b \neq 0$. -/
theorem IsBent.abs_walshTransform_eq {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] {f : E → K} (hf : IsBent f) (a : E) {b : K} (hb : b ≠ 0) :
    |walshTransform f a b| = (2 : ℤ) ^ (binaryDegree E / 2) :=
  hf.2 a hb

/-- When $[E : \mathbb{F}_2]$ is already known to be even, `IsBent f` reduces to the Walsh
magnitude condition for all $a \in E$ and $b \neq 0$. -/
theorem isBent_iff_of_even_binaryDegree {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] {f : E → K} (heven : Even (binaryDegree E)) :
    IsBent f ↔
      ∀ (a : E) {b : K}, b ≠ 0 → |walshTransform f a b| = (2 : ℤ) ^ (binaryDegree E / 2) := by
  simp [heven]

/-- Formulation of `IsBent` quantifying over units $b \in K^\times$. -/
theorem isBent_iff_units {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] (f : E → K) :
    IsBent f ↔
      Even (binaryDegree E) ∧
        ∀ (a : E) (b : Kˣ), |walshTransform f a (b : K)| = (2 : ℤ) ^ (binaryDegree E / 2) := by
  rw [isBent_iff]
  refine and_congr_right' ⟨fun h a b ↦ h a b.ne_zero, fun h a b hb ↦ ?_⟩
  simpa using h a (Units.mk0 b hb)

/-- Invariance of `IsBent` under nonzero multiplicative domain rescaling $x \mapsto v x$. -/
theorem isBent_comp_mul_right_iff {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] (f : E → K) {v : E} (hv : v ≠ 0) :
    IsBent (fun x ↦ f (v * x)) ↔ IsBent f := by
  rw [isBent_iff, isBent_iff]
  refine and_congr_right' ⟨fun h a b hb ↦ ?_, fun h a b hb ↦ ?_⟩
  · have h1 := h (v * a) hb
    rwa [walshTransform_comp_mul_right f hv, inv_mul_cancel_left₀ hv] at h1
  · rw [walshTransform_comp_mul_right f hv]
    exact h (v⁻¹ * a) hb

/-- Componentwise characterization of vectorial bentness: $f : E \to K$ is bent if and only if
every nonzero trace component $x \mapsto \mathrm{Tr}_{K/\mathbb{F}_2}(b f(x))$ ($b \neq 0$) is
bent. -/
theorem isBent_iff_forall_trace_comp {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] [Algebra (ZMod 2) K] (f : E → K) :
    IsBent f ↔
      ∀ {b : K}, b ≠ 0 → IsBent (fun x ↦ Algebra.trace (ZMod 2) K (b * f x)) := by
  constructor
  · intro hf b hb
    rw [isBent_iff]
    refine ⟨hf.1, fun a {c} hc ↦ ?_⟩
    have hc1 : c = 1 := by
      revert c hc
      decide
    subst hc1
    rw [← walshTransform_eq_walshTransform_trace]
    exact hf.2 a hb
  · intro h
    rw [isBent_iff]
    refine ⟨(h (one_ne_zero : (1 : K) ≠ 0)).1, fun a {b} hb ↦ ?_⟩
    rw [walshTransform_eq_walshTransform_trace]
    exact (h hb).2 a (by decide : (1 : ZMod 2) ≠ 0)

/-- A function $f : E \to K$ between finite fields of characteristic $2$ is *hyperbent* if
$x \mapsto f(x^d)$ is bent for every exponent $d \in \mathbb{N}$ such that $x \mapsto x^d$ is a
bijection on $E$. -/
def IsHyperbent {E K : Type*} [Field E] [Fintype E] [CharP E 2] [Field K] [Finite K] [CharP K 2]
    (f : E → K) : Prop :=
  ∀ d : ℕ, Function.Bijective (fun x : E ↦ x ^ d) → IsBent (fun x : E ↦ f (x ^ d))

/-- Defining formula for `IsHyperbent`. -/
theorem isHyperbent_def {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] (f : E → K) :
    IsHyperbent f =
      (∀ d : ℕ, Function.Bijective (fun x : E ↦ x ^ d) → IsBent (fun x : E ↦ f (x ^ d))) := by
  rfl

/-- Logical characterization of `IsHyperbent`. -/
@[simp, grind =]
theorem isHyperbent_iff {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] (f : E → K) :
    IsHyperbent f ↔
      ∀ d : ℕ, Function.Bijective (fun x : E ↦ x ^ d) → IsBent (fun x : E ↦ f (x ^ d)) :=
  Iff.rfl

/-- Every hyperbent function is bent (specializing $d = 1$). -/
theorem IsHyperbent.isBent {E K : Type*} [Field E] [Fintype E] [CharP E 2]
    [Field K] [Finite K] [CharP K 2] {f : E → K} (hf : IsHyperbent f) :
    IsBent f := by
  have h1 : (fun x : E ↦ x ^ 1) = id := funext pow_one
  have hf1 := hf 1 (h1 ▸ Function.bijective_id)
  simpa using hf1

/-- Over any field $E$, the $0$-th power map $x \mapsto x^0$ is not bijective. -/
theorem not_bijective_pow_zero (E : Type*) [Field E] :
    ¬ Function.Bijective (fun x : E ↦ x ^ 0) := by
  intro hbij
  have h01 : (0 : E) = 1 := hbij.1 (by simp)
  exact zero_ne_one h01

/-- For $d \ge 1$ over a finite field $E$, the monomial map $x \mapsto x^d$ is bijective on $E$
if and only if $\gcd(d, |E| - 1) = 1$. -/
theorem bijective_pow_iff_coprime {E : Type*} [Field E] [Fintype E] {d : ℕ} (hd : 1 ≤ d) :
    Function.Bijective (fun x : E ↦ x ^ d) ↔ Nat.Coprime d (Fintype.card E - 1) := by
  let _ := Classical.decEq E
  have hd0 : d ≠ 0 := by omega
  rw [← Finite.injective_iff_bijective]
  have hunits : Function.Injective (fun x : E ↦ x ^ d) ↔
      Function.Injective (fun u : Eˣ ↦ u ^ d) := by
    constructor
    · intro hinj u v huv
      dsimp only at huv
      ext
      exact hinj (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val huv)
    · intro hinj x y hxy
      dsimp only at hxy
      by_cases hx : x = 0
      · subst hx
        rw [zero_pow hd0] at hxy
        exact (eq_zero_of_pow_eq_zero hxy.symm).symm
      · have hy : y ≠ 0 := fun hy0 ↦ pow_ne_zero d hx (by rw [hxy, hy0, zero_pow hd0])
        have huv : Units.mk0 x hx ^ d = Units.mk0 y hy ^ d := by
          ext
          simpa using hxy
        simpa using congrArg Units.val (hinj huv)
  rw [hunits]
  let N := Fintype.card E - 1
  have hcard_gt : 1 < Fintype.card E := Fintype.one_lt_card
  have hN_pos : 0 < N := by omega
  have hcard_u : Fintype.card Eˣ = N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  constructor
  · intro hinj
    obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hordγ : orderOf γ = N := by
      rw [← hcard_u, ← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hγ
    let g := Nat.gcd d N
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hN_pos
    have hg_d : g ∣ d := Nat.gcd_dvd_left d N
    have hg_N : g ∣ N := Nat.gcd_dvd_right d N
    rcases hg_d with ⟨q, hq⟩
    have hpow1 : (γ ^ (N / g)) ^ d = (1 : Eˣ) ^ d := by
      rw [hq, ← pow_mul γ (N / g) (g * q), ← mul_assoc, Nat.div_mul_cancel hg_N, pow_mul,
        ← hordγ, pow_orderOf_eq_one, one_pow, one_pow]
    have hγ1 : γ ^ (N / g) = 1 := hinj hpow1
    have hord_dvd : orderOf γ ∣ N / g := orderOf_dvd_of_pow_eq_one hγ1
    have hN_dvd : N ∣ N / g := hordγ ▸ hord_dvd
    have hdiv_pos : 0 < N / g := Nat.div_pos (Nat.le_of_dvd hN_pos hg_N) hg_pos
    have hle : N ≤ N / g := Nat.le_of_dvd hdiv_pos hN_dvd
    by_contra hne
    have hgt : 1 < g := by
      change g ≠ 1 at hne
      omega
    exact absurd (Nat.div_lt_self hN_pos hgt) (not_lt_of_ge hle)
  · intro hcop u v huv
    dsimp only at huv
    let w : Eˣ := u * v⁻¹
    have hwd : w ^ d = 1 := by
      dsimp only [w]
      rw [mul_pow, huv, inv_pow, mul_inv_cancel]
    have hwN : w ^ N = 1 := by
      rw [← hcard_u]
      exact pow_card_eq_one
    have hdvd1 : orderOf w ∣ d := orderOf_dvd_of_pow_eq_one hwd
    have hdvd2 : orderOf w ∣ N := orderOf_dvd_of_pow_eq_one hwN
    have hord1 : orderOf w = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2)
    have hw1 : w = 1 := orderOf_eq_one_iff.mp hord1
    exact mul_inv_eq_one.mp hw1

/-- Complete characterization of bijective monomial maps $x \mapsto x^d$ on a finite field $E$
for arbitrary $d \in \mathbb{N}$. -/
theorem bijective_pow_iff {E : Type*} [Field E] [Fintype E] {d : ℕ} :
    Function.Bijective (fun x : E ↦ x ^ d) ↔ 1 ≤ d ∧ Nat.Coprime d (Fintype.card E - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun h ↦ absurd h (not_bijective_pow_zero E), fun h ↦ absurd h.1 (by decide)⟩
  · have hd1 : 1 ≤ d := Nat.succ_le_of_lt hd
    exact ⟨fun h ↦ ⟨hd1, (bijective_pow_iff_coprime hd1).mp h⟩,
      fun h ↦ (bijective_pow_iff_coprime hd1).mpr h.2⟩

end BentAndHyperbent

/-! ### 3. Kloosterman Zeros, Multiplicative Unit Cosets, and Dillon Monomials -/

section KloostermanAndDillon

/-- An element $a \in F$ of a finite field $F$ of characteristic $2$ is a *Kloosterman zero* in
$F$ if $a \neq 0$ and $\mathcal{K}_{|F|}(a) = 0$. -/
def IsKloostermanZero (F : Type*) [Field F] [Fintype F] [CharP F 2] (a : F) : Prop :=
  a ≠ 0 ∧ binaryKloostermanSum F a = 0

/-- Defining formula for `IsKloostermanZero`. -/
theorem isKloostermanZero_def (F : Type*) [Field F] [Fintype F] [CharP F 2] (a : F) :
    IsKloostermanZero F a = (a ≠ 0 ∧ binaryKloostermanSum F a = 0) := by rfl

/-- Logical characterization of `IsKloostermanZero`. -/
@[simp, grind =]
theorem isKloostermanZero_iff (F : Type*) [Field F] [Fintype F] [CharP F 2] (a : F) :
    IsKloostermanZero F a ↔ a ≠ 0 ∧ binaryKloostermanSum F a = 0 :=
  Iff.rfl

/-- Multiplicative unit coset $a K^\times = \{a \cdot \iota(z) \mid z \in K^\times\}$ inside an
extension field $M / K$. -/
def unitCoset (K : Type*) {M : Type*} [Field K] [Field M] [Algebra K M] (a : M) : Set M :=
  { u : M | ∃ z : K, z ≠ 0 ∧ u = a * algebraMap K M z }

/-- Defining set expression for `unitCoset`. -/
theorem unitCoset_def (K : Type*) {M : Type*} [Field K] [Field M] [Algebra K M] (a : M) :
    unitCoset K a = { u : M | ∃ z : K, z ≠ 0 ∧ u = a * algebraMap K M z } := by rfl

/-- Membership characterization for `unitCoset K a`. -/
@[simp, grind =]
theorem mem_unitCoset_iff (K : Type*) {M : Type*} [Field K] [Field M] [Algebra K M] {a u : M} :
    u ∈ unitCoset K a ↔ ∃ z : K, z ≠ 0 ∧ u = a * algebraMap K M z :=
  Iff.rfl

/-- For every nonzero $z \in K^\times$, $a \cdot \iota(z)$ lies in `unitCoset K a`. -/
theorem mul_algebraMap_mem_unitCoset (K : Type*) {M : Type*} [Field K] [Field M] [Algebra K M]
    (a : M) {z : K} (hz : z ≠ 0) :
    a * algebraMap K M z ∈ unitCoset K a :=
  ⟨z, hz, rfl⟩

/-- Every element $a \in M$ belongs to its own `K`-unit coset `unitCoset K a` ($z = 1$). -/
theorem self_mem_unitCoset (K : Type*) {M : Type*} [Field K] [Field M] [Algebra K M] (a : M) :
    a ∈ unitCoset K a :=
  ⟨1, one_ne_zero, by simp⟩

/-- Every element of `unitCoset K a` is nonzero when $a \neq 0$. -/
theorem ne_zero_of_mem_unitCoset {K M : Type*} [Field K] [Field M] [Algebra K M] {a u : M}
    (ha : a ≠ 0) (hu : u ∈ unitCoset K a) :
    u ≠ 0 := by
  rcases hu with ⟨z, hz, rfl⟩
  exact mul_ne_zero ha ((map_ne_zero_iff (algebraMap K M) (algebraMap K M).injective).mpr hz)

/-- Vectorial Dillon monomial $f(x) = \mathrm{Tr}_{L/K}(a x^{2^m - 1})$ from $L$ to $K$. -/
noncomputable def dillonMonomial (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (m : ℕ) (a x : L) : K :=
  Algebra.trace K L (a * x ^ (2 ^ m - 1))

/-- Unapplied function-valued defining formula for `dillonMonomial`. -/
theorem dillonMonomial_def (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (m : ℕ) (a : L) :
    dillonMonomial K m a = fun x : L ↦ Algebra.trace K L (a * x ^ (2 ^ m - 1)) := by rfl

/-- Pointwise evaluation of `dillonMonomial`. -/
@[simp, grind =]
theorem dillonMonomial_apply (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (m : ℕ) (a x : L) :
    dillonMonomial K m a x = Algebra.trace K L (a * x ^ (2 ^ m - 1)) := by rfl

/-- For $m \ge 1$, `dillonMonomial K m a 0 = 0`. -/
@[grind =]
theorem dillonMonomial_zero_right (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (hm : 1 ≤ m) (a : L) :
    dillonMonomial K m a 0 = 0 := by
  have hpow_ge : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hexp : 2 ^ m - 1 ≠ 0 := by omega
  rw [dillonMonomial_apply, zero_pow hexp, mul_zero, map_zero]

/-- Multiplicative rescaling identity
$\mathrm{Tr}_{L/K}((a v^{2^m - 1}) x^{2^m - 1}) = \mathrm{Tr}_{L/K}(a (v x)^{2^m - 1})$. -/
theorem dillonMonomial_mul_pow (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (m : ℕ) (a v x : L) :
    dillonMonomial K m (a * v ^ (2 ^ m - 1)) x = dillonMonomial K m a (v * x) := by
  rw [dillonMonomial_apply, dillonMonomial_apply, mul_pow, mul_assoc]

/-- Scalar trace composition with `dillonMonomial` along a finite field tower
$\mathbb{F}_2 \subseteq K \subseteq L$. -/
theorem trace_mul_dillonMonomial (K : Type*) {L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [Algebra (ZMod 2) K] [Algebra (ZMod 2) L]
    [IsScalarTower (ZMod 2) K L] (m : ℕ) (b : K) (a x : L) :
    Algebra.trace (ZMod 2) K (b * dillonMonomial K m a x) =
      dillonMonomial (ZMod 2) m (algebraMap K L b * a) x := by
  rw [dillonMonomial_apply, dillonMonomial_apply, ← smul_eq_mul, ← map_smul, Algebra.smul_def,
    ← mul_assoc, Algebra.trace_trace]

/-- Boolean Dillon monomial $x \mapsto \mathrm{Tr}_{L/\mathbb{F}_2}(a x^{2^m - 1})$ valued in
`ZMod 2`, defined via `ZMod.algebra L 2` without requiring an ambient `Algebra (ZMod 2) L`
instance. -/
noncomputable def absDillonMonomial {L : Type*} [Field L] [CharP L 2] (m : ℕ) (a x : L) :
    ZMod 2 :=
  @dillonMonomial (ZMod 2) L _ _ (ZMod.algebra L 2) m a x

/-- Unapplied defining formula for `absDillonMonomial`. -/
theorem absDillonMonomial_def {L : Type*} [Field L] [CharP L 2] (m : ℕ) (a : L) :
    absDillonMonomial m a = @dillonMonomial (ZMod 2) L _ _ (ZMod.algebra L 2) m a := by rfl

/-- Agreement of `absDillonMonomial` with `dillonMonomial (ZMod 2)` for any `Algebra (ZMod 2) L`
instance. -/
@[simp, grind =]
theorem absDillonMonomial_eq_dillonMonomial {L : Type*} [Field L] [CharP L 2]
    [Algebra (ZMod 2) L] (m : ℕ) (a x : L) :
    absDillonMonomial m a x = dillonMonomial (ZMod 2) m a x := by
  have halg : ZMod.algebra L 2 = ‹Algebra (ZMod 2) L› := Subsingleton.elim _ _
  exact congrFun (congrArg (fun inst ↦ @dillonMonomial (ZMod 2) L _ _ inst m a) halg) x

/-- Unapplied function equality between `absDillonMonomial` and `dillonMonomial (ZMod 2)`. -/
theorem absDillonMonomial_eq_dillonMonomial_fun {L : Type*} [Field L] [CharP L 2]
    [Algebra (ZMod 2) L] (m : ℕ) (a : L) :
    absDillonMonomial m a = dillonMonomial (ZMod 2) m a := by
  ext x
  exact absDillonMonomial_eq_dillonMonomial m a x

/-- Scalar trace of `b * dillonMonomial K m a x` equals
`absDillonMonomial m (algebraMap K L b * a) x` without requiring an ambient `Algebra (ZMod 2) L`
instance. -/
theorem trace_mul_dillonMonomial_eq_absDillonMonomial (K : Type*) {L : Type*}
    [Field K] [Finite K] [Field L] [Finite L] [CharP L 2] [Algebra K L]
    [Algebra (ZMod 2) K] (m : ℕ) (b : K) (a x : L) :
    Algebra.trace (ZMod 2) K (b * dillonMonomial K m a x) =
      absDillonMonomial m (algebraMap K L b * a) x := by
  let _ := ZMod.algebra L 2
  have _ : IsScalarTower (ZMod 2) K L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rcases ZMod.intCast_surjective c with ⟨n, rfl⟩
    simp
  rw [trace_mul_dillonMonomial, absDillonMonomial_eq_dillonMonomial]

end KloostermanAndDillon

/-! ### 4. Canonical Frobenius-Fixed Subfields, Intermediate Fields, and `GaloisField` Towers -/

section FrobeniusTowers

/-- If $k \mid m$ and $x^{2^k} = x$, then $x^{2^m} = x$. -/
theorem pow_two_pow_eq_self_of_dvd {M : Type*} [Monoid M] {k m : ℕ} (hdvd : k ∣ m) {x : M}
    (hx : x ^ 2 ^ k = x) :
    x ^ 2 ^ m = x := by
  rcases hdvd with ⟨t, rfl⟩
  induction t with
  | zero => simp
  | succ t ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

/-- Canonical Frobenius-fixed subfield $\{x \in L \mid x^{2^m} = x\}$ inside a field $L$ of
characteristic $2$. -/
def frobeniusSubfield (L : Type*) [Field L] [CharP L 2] (m : ℕ) : Subfield L where
  carrier := { x : L | x ^ 2 ^ m = x }
  mul_mem' {x y} hx hy := by
    change x ^ 2 ^ m = x at hx
    change y ^ 2 ^ m = y at hy
    change (x * y) ^ 2 ^ m = x * y
    rw [mul_pow, hx, hy]
  one_mem' := one_pow (2 ^ m)
  add_mem' {x y} hx hy := by
    change x ^ 2 ^ m = x at hx
    change y ^ 2 ^ m = y at hy
    change (x + y) ^ 2 ^ m = x + y
    rw [add_pow_char_pow x y 2 m, hx, hy]
  zero_mem' := zero_pow (pow_ne_zero m two_ne_zero)
  neg_mem' {x} hx := by
    have hneg : -x = x := by
      have h2 : (2 : L) = 0 := CharP.cast_eq_zero L 2
      linear_combination -x * h2
    change x ^ 2 ^ m = x at hx
    change (-x) ^ 2 ^ m = -x
    rw [hneg, hx]
  inv_mem' {x} hx := by
    change x ^ 2 ^ m = x at hx
    change x⁻¹ ^ 2 ^ m = x⁻¹
    rw [inv_pow, hx]

/-- Underlying carrier set of `frobeniusSubfield L m`. -/
theorem frobeniusSubfield_carrier (L : Type*) [Field L] [CharP L 2] (m : ℕ) :
    (frobeniusSubfield L m : Set L) = { x : L | x ^ 2 ^ m = x } := by rfl

/-- Membership characterization `x ∈ frobeniusSubfield L m ↔ x ^ 2 ^ m = x`. -/
@[simp, grind =]
theorem mem_frobeniusSubfield_iff {L : Type*} [Field L] [CharP L 2] {m : ℕ} {x : L} :
    x ∈ frobeniusSubfield L m ↔ x ^ 2 ^ m = x :=
  Iff.rfl

/-- Inclusion `frobeniusSubfield L k ≤ frobeniusSubfield L m` whenever `k ∣ m`. -/
theorem frobeniusSubfield_le_of_dvd (L : Type*) [Field L] [CharP L 2] {k m : ℕ} (hdvd : k ∣ m) :
    frobeniusSubfield L k ≤ frobeniusSubfield L m :=
  fun _ hx ↦ pow_two_pow_eq_self_of_dvd hdvd hx

/-- Canonical inclusion ring homomorphism `frobeniusSubfield L k →+* frobeniusSubfield L m` for
`k ∣ m`. -/
def frobeniusSubfieldInclusion (L : Type*) [Field L] [CharP L 2] {k m : ℕ} (hdvd : k ∣ m) :
    frobeniusSubfield L k →+* frobeniusSubfield L m :=
  Subfield.inclusion (frobeniusSubfield_le_of_dvd L hdvd)

/-- Underlying-element evaluation of `frobeniusSubfieldInclusion`. -/
@[simp, grind =]
theorem coe_frobeniusSubfieldInclusion (L : Type*) [Field L] [CharP L 2] {k m : ℕ}
    (hdvd : k ∣ m) (x : frobeniusSubfield L k) :
    (frobeniusSubfieldInclusion L hdvd x : L) = (x : L) := by rfl

/-- Canonical `Algebra` structure on `frobeniusSubfield L m` over `frobeniusSubfield L k` when
`k ∣ m`, induced by literal subfield inclusion. -/
@[instance_reducible]
def frobeniusSubfieldAlgebra (L : Type*) [Field L] [CharP L 2] {k m : ℕ} (hdvd : k ∣ m) :
    Algebra (frobeniusSubfield L k) (frobeniusSubfield L m) :=
  (frobeniusSubfieldInclusion L hdvd).toAlgebra

/-- Coherent scalar-tower compatibility for `frobeniusSubfield L k ≤ frobeniusSubfield L m ≤ ⊤`
inside `L`. -/
theorem frobeniusSubfield_isScalarTower (L : Type*) [Field L] [CharP L 2] {k m : ℕ}
    (hdvd : k ∣ m) :
    let _ := frobeniusSubfieldAlgebra L hdvd
    IsScalarTower (frobeniusSubfield L k) (frobeniusSubfield L m) L := by
  let _ := frobeniusSubfieldAlgebra L hdvd
  exact IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Canonical Frobenius-fixed intermediate field $\{x \in L \mid x^{2^m} = x\}$ over $K$ inside
$L$ whenever $[K : \mathbb{F}_2] \mid m$. -/
def frobeniusIntermediateField (K L : Type*) [Field K] [Finite K] [CharP K 2]
    [Field L] [CharP L 2] [Algebra K L] (m : ℕ) (hkm : binaryDegree K ∣ m) :
    IntermediateField K L :=
  (frobeniusSubfield L m).toIntermediateField fun x ↦ by
    let _ := Fintype.ofFinite K
    rw [mem_frobeniusSubfield_iff, ← map_pow]
    congr 1
    apply pow_two_pow_eq_self_of_dvd hkm
    rw [← card_eq_two_pow_binaryDegree]
    exact FiniteField.pow_card x

/-- Underlying subfield of `frobeniusIntermediateField K L m hkm` equals
`frobeniusSubfield L m`. -/
theorem frobeniusIntermediateField_toSubfield (K L : Type*) [Field K] [Finite K] [CharP K 2]
    [Field L] [CharP L 2] [Algebra K L] (m : ℕ) (hkm : binaryDegree K ∣ m) :
    (frobeniusIntermediateField K L m hkm).toSubfield = frobeniusSubfield L m := by rfl

/-- Membership characterization `x ∈ frobeniusIntermediateField K L m hkm ↔ x ^ 2 ^ m = x`. -/
@[simp, grind =]
theorem mem_frobeniusIntermediateField_iff {K L : Type*} [Field K] [Finite K] [CharP K 2]
    [Field L] [CharP L 2] [Algebra K L] {m : ℕ} {hkm : binaryDegree K ∣ m} {x : L} :
    x ∈ frobeniusIntermediateField K L m hkm ↔ x ^ 2 ^ m = x :=
  Iff.rfl

private lemma card_filter_eval_eq_zero_le_natDegree {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {f : Polynomial F} (hf : f ≠ 0) :
    (Finset.univ.filter fun x : F ↦ f.eval x = 0).card ≤ f.natDegree := by
  have hsub : (Finset.univ.filter fun x : F ↦ f.eval x = 0) ⊆ f.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le f.roots).trans (Polynomial.card_roots' f))

private lemma two_pow_sub_one_dvd_of_dvd {m n : ℕ} (hdvd : m ∣ n) :
    2 ^ m - 1 ∣ 2 ^ n - 1 := by
  rcases hdvd with ⟨t, rfl⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : 2 ^ (m * (t + 1)) - 1 = 2 ^ (m * t) * (2 ^ m - 1) + (2 ^ (m * t) - 1) := by
      have h1 : 0 < 2 ^ m := Nat.two_pow_pos m
      have h2 : 1 ≤ 2 ^ (m * t) := Nat.one_le_two_pow
      have h3 : 2 ^ (m * t) ≤ 2 ^ (m * t) * 2 ^ m := Nat.le_mul_of_pos_right _ h1
      rw [mul_add, mul_one, pow_add, Nat.mul_sub_one]
      omega
    rw [hsplit]
    exact dvd_add (dvd_mul_left _ _) ih

private lemma X_pow_sub_X_dvd_of_sub_one_dvd {F : Type*} [CommRing F] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hdvd : a - 1 ∣ b - 1) :
    (Polynomial.X ^ a - Polynomial.X : Polynomial F) ∣
      (Polynomial.X ^ b - Polynomial.X : Polynomial F) := by
  rcases hdvd with ⟨k, hk⟩
  have hxa : (Polynomial.X ^ a - Polynomial.X : Polynomial F) =
      Polynomial.X * (Polynomial.X ^ (a - 1) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_add, pow_one]
    ring
  have hxb : (Polynomial.X ^ b - Polynomial.X : Polynomial F) =
      Polynomial.X * (Polynomial.X ^ (b - 1) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_add, pow_one]
    ring
  rw [hxa, hxb]
  refine mul_dvd_mul_left Polynomial.X ?_
  rw [hk, pow_mul]
  simpa using sub_dvd_pow_sub_pow (Polynomial.X ^ (a - 1) : Polynomial F) 1 k

/-- Whenever $m \mid [L : \mathbb{F}_2]$, the Frobenius-fixed subfield `frobeniusSubfield L m`
has binary degree $m$. -/
theorem binaryDegree_frobeniusSubfield {L : Type*} [Field L] [Finite L] [CharP L 2] {m : ℕ}
    (hml : m ∣ binaryDegree L) :
    binaryDegree (frobeniusSubfield L m) = m := by
  classical
  let _ := Fintype.ofFinite L
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hml (binaryDegree_pos L)
  have hpow_gt : 1 < 2 ^ m := Nat.one_lt_pow (Nat.ne_of_gt hm_pos) (by decide : 1 < 2)
  have hcard_L : Fintype.card L = 2 ^ binaryDegree L := card_eq_two_pow_binaryDegree L
  have hcard_gt : 1 < Fintype.card L := Fintype.one_lt_card
  let P : Polynomial L := Polynomial.X ^ 2 ^ m - Polynomial.X
  let Q : Polynomial L := Polynomial.X ^ Fintype.card L - Polynomial.X
  have hdegP : P.natDegree = 2 ^ m := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (2 ^ m)
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hpow_gt
  have hdegQ : Q.natDegree = Fintype.card L := by
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (Fintype.card L)
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hcard_gt
  have hP0 : P ≠ 0 := fun h ↦ by
    rw [h, Polynomial.natDegree_zero] at hdegP
    omega
  have hQ0 : Q ≠ 0 := fun h ↦ by
    rw [h, Polynomial.natDegree_zero] at hdegQ
    omega
  have hdvd_nat : 2 ^ m - 1 ∣ Fintype.card L - 1 := by
    rw [hcard_L]
    exact two_pow_sub_one_dvd_of_dvd hml
  have hdvdPQ : P ∣ Q :=
    X_pow_sub_X_dvd_of_sub_one_dvd (by omega) (by omega) hdvd_nat
  rcases hdvdPQ with ⟨R, hQR⟩
  have hR0 : R ≠ 0 := right_ne_zero_of_mul (hQR ▸ hQ0)
  have hdeg_add : Q.natDegree = P.natDegree + R.natDegree := by
    rw [hQR, Polynomial.natDegree_mul hP0 hR0]
  let SP : Finset L := Finset.univ.filter fun x ↦ P.eval x = 0
  let SR : Finset L := Finset.univ.filter fun x ↦ R.eval x = 0
  have huniv_sub : (Finset.univ : Finset L) ⊆ SP ∪ SR := by
    intro x _
    have hQeval : Q.eval x = 0 := by
      dsimp only [Q]
      simp [FiniteField.pow_card]
    rw [hQR, Polynomial.eval_mul] at hQeval
    rcases mul_eq_zero.mp hQeval with hPe | hRe
    · exact Finset.mem_union_left SR (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hPe⟩)
    · exact Finset.mem_union_right SP (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hRe⟩)
  have hcard_le_union : Fintype.card L ≤ SP.card + SR.card :=
    (Finset.card_le_card huniv_sub).trans (Finset.card_union_le SP SR)
  have hSP_le : SP.card ≤ P.natDegree := card_filter_eval_eq_zero_le_natDegree hP0
  have hSR_le : SR.card ≤ R.natDegree := card_filter_eval_eq_zero_le_natDegree hR0
  have hSP_eq : SP.card = 2 ^ m := by omega
  have hsub_card : Fintype.card (frobeniusSubfield L m) = SP.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_frobeniusSubfield_iff, SP, P,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
  rw [card_eq_two_pow_binaryDegree (frobeniusSubfield L m), hSP_eq] at hsub_card
  exact Nat.pow_right_injective (by decide : 1 < 2) hsub_card

/-- Whenever $[K : \mathbb{F}_2] \mid m$ and $m \mid [L : \mathbb{F}_2]$, the Frobenius-fixed
intermediate field `frobeniusIntermediateField K L m hkm` has binary degree $m$. -/
theorem binaryDegree_frobeniusIntermediateField {K L : Type*} [Field K] [Finite K] [CharP K 2]
    [Field L] [Finite L] [CharP L 2] [Algebra K L] {m : ℕ} {hkm : binaryDegree K ∣ m}
    (hml : m ∣ binaryDegree L) :
    binaryDegree (frobeniusIntermediateField K L m hkm) = m :=
  binaryDegree_frobeniusSubfield hml

/-- Galois fixed-field criterion for finite extensions of characteristic $2$: an element
$x \in L$ lies in the image of `algebraMap K L` if and only if $x^{2^{[K : \mathbb{F}_2]}} = x$. -/
theorem mem_range_algebraMap_iff_pow_two_pow_eq_self {K L : Type*} [Field K] [Finite K]
    [CharP K 2] [Field L] [Finite L] [CharP L 2] [Algebra K L] {x : L} :
    x ∈ Set.range (algebraMap K L) ↔ x ^ 2 ^ binaryDegree K = x := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite L
  constructor
  · rintro ⟨c, rfl⟩
    rw [← map_pow, ← card_eq_two_pow_binaryDegree K, FiniteField.pow_card]
  · intro hx
    let S : Finset L := Finset.univ.image (algebraMap K L)
    let T : Finset L := Finset.univ.filter fun y : L ↦ y ^ 2 ^ binaryDegree K = y
    have hST : S ⊆ T := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by
        rw [← map_pow, ← card_eq_two_pow_binaryDegree K, FiniteField.pow_card]⟩
    have hcardS : S.card = 2 ^ binaryDegree K := by
      rw [Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ,
        card_eq_two_pow_binaryDegree K]
    have hcardT : T.card = 2 ^ binaryDegree K := by
      have hsub : Fintype.card (frobeniusSubfield L (binaryDegree K)) = T.card :=
        Fintype.card_subtype _
      rw [card_eq_two_pow_binaryDegree,
        binaryDegree_frobeniusSubfield (binaryDegree_dvd_of_algebra K L)] at hsub
      exact hsub.symm
    have hEq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
    have hxS : x ∈ S := hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rcases Finset.mem_image.mp hxS with ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩

/-- Canonical ring isomorphism between `frobeniusSubfield L k` and `GaloisField 2 k` whenever
$k$ divides $[L : \mathbb{F}_2]$. -/
noncomputable def frobeniusSubfieldRingEquivGaloisField (L : Type*) [Field L] [Finite L]
    [CharP L 2] {k : ℕ} (hdvd : k ∣ binaryDegree L) :
    frobeniusSubfield L k ≃+* GaloisField 2 k := by
  let _ := ZMod.algebra (frobeniusSubfield L k) 2
  let _ := Fintype.ofFinite (frobeniusSubfield L k)
  refine (GaloisField.algEquivGaloisFieldOfFintype 2 k ?_).toRingEquiv
  rw [card_eq_two_pow_binaryDegree, binaryDegree_frobeniusSubfield hdvd]

/-- Canonical ring embedding `GaloisField 2 k →+* GaloisField 2 n` onto the Frobenius-fixed
subfield $\{x \in \mathrm{GF}(2^n) \mid x^{2^k} = x\}$ whenever $k \mid n$ ($n > 0$). -/
noncomputable def galoisFieldRingHom {k n : ℕ} [Fact (0 < n)] (hdvd : k ∣ n) :
    GaloisField 2 k →+* GaloisField 2 n :=
  (frobeniusSubfield (GaloisField 2 n) k).subtype.comp
    (frobeniusSubfieldRingEquivGaloisField (GaloisField 2 n)
      (by rw [binaryDegree_galoisField]; exact hdvd)).symm.toRingHom

/-- Every element in the image of `galoisFieldRingHom hdvd` is fixed by $x \mapsto x^{2^k}$. -/
@[simp, grind =]
theorem galoisFieldRingHom_pow_two_pow {k n : ℕ} [Fact (0 < n)] (hdvd : k ∣ n)
    (x : GaloisField 2 k) :
    galoisFieldRingHom hdvd x ^ 2 ^ k = galoisFieldRingHom hdvd x :=
  ((frobeniusSubfieldRingEquivGaloisField (GaloisField 2 n)
    (by rw [binaryDegree_galoisField]; exact hdvd)).symm x).2

/-- The field range of `galoisFieldRingHom hdvd` is literally
`frobeniusSubfield (GaloisField 2 n) k`. -/
theorem fieldRange_galoisFieldRingHom {k n : ℕ} [Fact (0 < n)] (hdvd : k ∣ n) :
    (galoisFieldRingHom hdvd).fieldRange = frobeniusSubfield (GaloisField 2 n) k := by
  ext y
  rw [RingHom.mem_fieldRange]
  constructor
  · rintro ⟨x, rfl⟩
    exact galoisFieldRingHom_pow_two_pow hdvd x
  · intro hy
    refine ⟨frobeniusSubfieldRingEquivGaloisField (GaloisField 2 n)
      (by rw [binaryDegree_galoisField]; exact hdvd) ⟨y, hy⟩, ?_⟩
    simp [galoisFieldRingHom]

/-- `Algebra (GaloisField 2 k) (GaloisField 2 n)` induced by `galoisFieldRingHom hdvd`. -/
@[instance_reducible]
noncomputable def galoisFieldAlgebra {k n : ℕ} [Fact (0 < n)] (hdvd : k ∣ n) :
    Algebra (GaloisField 2 k) (GaloisField 2 n) :=
  (galoisFieldRingHom hdvd).toAlgebra

/-- Coherent composite `Algebra (GaloisField 2 k) (GaloisField 2 n)` factoring through
`GaloisField 2 m` for a 3-level divisibility chain `k ∣ m`, `m ∣ n`. -/
@[instance_reducible]
noncomputable def galoisFieldTowerAlgebra {k m n : ℕ} [Fact (0 < m)] [Fact (0 < n)]
    (hkm : k ∣ m) (hmn : m ∣ n) :
    Algebra (GaloisField 2 k) (GaloisField 2 n) :=
  ((galoisFieldRingHom hmn).comp (galoisFieldRingHom hkm)).toAlgebra

/-- Scalar-tower coherence for `GaloisField 2 k → GaloisField 2 m → GaloisField 2 n` equipped
with `galoisFieldAlgebra hkm`, `galoisFieldAlgebra hmn`, and `galoisFieldTowerAlgebra hkm hmn`. -/
theorem galoisField_isScalarTower {k m n : ℕ} [Fact (0 < m)] [Fact (0 < n)]
    (hkm : k ∣ m) (hmn : m ∣ n) :
    let _ := galoisFieldAlgebra hkm
    let _ := galoisFieldAlgebra hmn
    let _ := galoisFieldTowerAlgebra hkm hmn
    IsScalarTower (GaloisField 2 k) (GaloisField 2 m) (GaloisField 2 n) := by
  let _ := galoisFieldAlgebra hkm
  let _ := galoisFieldAlgebra hmn
  let _ := galoisFieldTowerAlgebra hkm hmn
  exact IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

end FrobeniusTowers

end Papers.arxiv_2110_15585

end
