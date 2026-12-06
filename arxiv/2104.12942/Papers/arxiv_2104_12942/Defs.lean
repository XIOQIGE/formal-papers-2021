module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqiang Wang, Dabin Zheng, "Several
   classes of PcN power functions over finite fields", arXiv:2104.12942 (v1),
   https://arxiv.org/abs/2104.12942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.FieldTheory.Finite.PowerGcd
import PaperLib.FieldTheory.Finite.PowerWaring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Lattice.Order
import Mathlib.FieldTheory.Perfect

/-!
# Multiplicative $c$-Differential Uniformity, Spectra, and Preliminaries

This module formalizes the foundational definitions and preliminary lemmas for multiplicative
$c$-differential uniformity over finite fields $K$:

1. **Multiplicative $c$-derivative and $c$-differential uniformity**:
   - `cDeriv`: the multiplicative $c$-derivative ${}_c D_a F(x) = F(x + a) - c F(x)$.
   - `cDiffCount`: the $c$-differential count
     ${}_c\Delta_F(a, b) = \#\{x \in K : F(x + a) - c F(x) = b\}$.
   - `cDiffUniformity`, `IsCDiffUniform`, `IsPcN`, `IsAPcN`: the $c$-differential uniformity
     ${}_c\Delta_F = \max \{ {}_c\Delta_F(a, b) : a, b \in K,\; a \neq 0 \text{ if } c = 1 \}$,
     perfect $c$-nonlinear ($\mathrm{PcN}$, ${}_c\Delta_F = 1$) functions, and almost perfect
     $c$-nonlinear ($\mathrm{APcN}$, ${}_c\Delta_F = 2$) functions, together with bijectivity,
     unique-solution, and characteristic-$2$ non-existence characterizations.
2. **Differential spectrum**:
   - `cDiffFreq` ($\omega_i$) and `cDiffSpectrum` ($\mathbb{S}$), together with the partition and
     weighted sum identities $\sum_{i \le {}_c\Delta_F} \omega_i = |K|$ and
     $\sum_{i \le {}_c\Delta_F} i \omega_i = |K|$.
3. **Power-function $c$-differential uniformity**:
   - Reduction of ${}_c\Delta_{x^d}(a, b)$ to ${}_c\Delta_{x^d}(1, b / a^d)$ for $a \neq 0$, exact
     evaluation of ${}_c\Delta_{x^d}(0, b)$ for $c \neq 1$ and $d > 0$ via $\gcd(d, |K| - 1)$,
     exact formulas `cDiffUniformity_pow_of_ne_one` and `cDiffUniformity_pow_one` for
     ${}_c\Delta_{x^d}$, Frobenius invariance `cDiffUniformity_pow_mul_ringChar_pow`, and
     $\mathrm{PcN}$ / $\mathrm{APcN}$ characterizations for monomials.
4. **Number-theoretic preliminaries**:
   - Wrappers for $\gcd(p^k + 1, p^m - 1)$ and linear modular congruence solvability.

## Main declarations

- `cDeriv`, `cDiffCount`, `cDiffUniformity`, `IsCDiffUniform`, `IsPcN`, `IsAPcN`
- `cDiffCount_le_cDiffUniformity`, `cDiffUniformity_le_iff`, `isPcN_iff_forall_existsUnique`,
  `isPcN_iff_forall_bijective`, `not_isPcN_one_of_charTwo`, `isAPcN_iff`
- `cDiffFreq`, `cDiffSpectrum`, `sum_cDiffFreq`, `sum_mul_cDiffFreq`
- `cDiffCount_pow_eq_one_div`, `cDiffCount_pow_zero_eq_zero`,
  `cDiffCount_pow_zero_of_ne_zero`, `cDiffUniformity_pow_of_ne_one`,
  `cDiffUniformity_pow_of_ne_one_sSup`, `cDiffUniformity_pow_one`,
  `isPcN_pow_iff_of_ne_one`, `isAPcN_pow_iff_of_ne_one`
- `gcd_pow_add_one_pow_sub_one`, `gcd_two_pow_add_one_two_pow_sub_one`,
  `exists_mul_modEq_iff_gcd_dvd`, `exists_mul_modEq_one_iff_isCoprime`

## Source correspondence

- `main.tex` (Sections 1 & 2):
  - Section 1, Definition 1: `cDeriv`, `cDiffCount`, `cDiffUniformity`, `IsCDiffUniform`,
    `IsPcN`, `IsAPcN`.
  - Section 2, Lemma 2: `cDiffCount_pow_eq_one_div`, `cDiffCount_pow_zero_eq_zero`,
    `cDiffCount_pow_zero_of_ne_zero`, `cDiffUniformity_pow_of_ne_one`,
    `cDiffUniformity_pow_of_ne_one_sSup`, `cDiffUniformity_pow_one`.
  - Section 2, Definition 4: `cDiffFreq`, `cDiffSpectrum`.
  - Section 2, Lemma 6: `gcd_pow_add_one_pow_sub_one`, `gcd_two_pow_add_one_two_pow_sub_one`.
  - Section 2, Lemma 7: `exists_mul_modEq_iff_gcd_dvd`, `exists_mul_modEq_one_iff_isCoprime`.

## Formalization Notes

None in this module (see `Papers/arxiv_2104_12942/Errata.lean` for paper-level errata items).
-/

public section

namespace Papers.arxiv_2104_12942

/-!
### 1. Multiplicative $c$-derivative, $c$-differential uniformity, PcN, and APcN
-/

section CDiffDefinitions

private lemma subsingleton_of_natCard_le_one {α : Type*} [Finite α] (h : Nat.card α ≤ 1) :
    Subsingleton α := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at h
  exact h

/-- The multiplicative $c$-derivative ${}_c D_a F(x) = F(x + a) - c F(x)$ of a function
$F : K \to K$ with respect to $a \in K$. -/
@[expose, nolint defsWithUnderscore]
def cDeriv (K : Type*) [Field K] (c : K) (F : K → K) (a x : K) : K :=
  F (x + a) - c * F x

/-- Definitional unfolding of `cDeriv`. -/
theorem cDeriv_def (K : Type*) [Field K] (c : K) (F : K → K) (a x : K) :
    cDeriv K c F a x = F (x + a) - c * F x :=
  rfl

/-- Evaluation of `cDeriv` at $x$. -/
@[simp]
theorem cDeriv_apply (K : Type*) [Field K] (c : K) (F : K → K) (a x : K) :
    cDeriv K c F a x = F (x + a) - c * F x :=
  rfl

/-- The $c$-differential count ${}_c\Delta_F(a, b) = \#\{x \in K : F(x + a) - c F(x) = b\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cDiffCount (K : Type*) [Field K] (c : K) (F : K → K)
    (a b : K) : ℕ :=
  Nat.card { x : K // cDeriv K c F a x = b }

/-- Definitional unfolding of `cDiffCount`. -/
theorem cDiffCount_def (K : Type*) [Field K] (c : K) (F : K → K) (a b : K) :
    cDiffCount K c F a b = Nat.card { x : K // cDeriv K c F a x = b } :=
  rfl

/-- Finset-filter cardinality expression for `cDiffCount`. -/
theorem cDiffCount_eq_card_filter (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (c : K) (F : K → K) (a b : K) :
    cDiffCount K c F a b = (Finset.univ.filter fun x : K ↦ cDeriv K c F a x = b).card := by
  rw [cDiffCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Transport `cDiffCount` across an explicit equivalence of solution subtypes. -/
theorem cDiffCount_congr_equiv {K : Type*} [Field K] {c₁ c₂ : K}
    {F₁ F₂ : K → K} {a₁ a₂ b₁ b₂ : K}
    (e : { x : K // cDeriv K c₁ F₁ a₁ x = b₁ } ≃ { x : K // cDeriv K c₂ F₂ a₂ x = b₂ }) :
    cDiffCount K c₁ F₁ a₁ b₁ = cDiffCount K c₂ F₂ a₂ b₂ :=
  Nat.card_congr e

/-- When `cDeriv K c F a` is bijective, every output difference $b \in K$ has count $1$. -/
theorem cDiffCount_eq_one_of_bijective {K : Type*} [Field K] {c : K} {F : K → K}
    {a : K} (hbij : Function.Bijective (cDeriv K c F a)) (b : K) :
    cDiffCount K c F a b = 1 := by
  rw [cDiffCount_def]
  obtain ⟨x₀, hx₀, huniq⟩ := Function.bijective_iff_existsUnique _ |>.mp hbij b
  have hne : Nonempty { x : K // cDeriv K c F a x = b } := ⟨⟨x₀, hx₀⟩⟩
  have hsub : Subsingleton { x : K // cDeriv K c F a x = b } :=
    ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ Subtype.ext ((huniq x₁ hx₁).trans (huniq x₂ hx₂).symm)⟩
  exact @Nat.card_unique _ hne hsub

/-- `cDeriv K c F a` is injective if and only if every $c$-differential count at $a$ is $\le 1$. -/
theorem cDiffCount_le_one_iff_injective {K : Type*} [Field K] [Finite K] (c : K) (F : K → K)
    (a : K) :
    (∀ b : K, cDiffCount K c F a b ≤ 1) ↔ Function.Injective (cDeriv K c F a) := by
  refine ⟨fun hle x₁ x₂ hx ↦ ?_, fun hinj b ↦ ?_⟩
  · have hsub : Subsingleton { x : K // cDeriv K c F a x = cDeriv K c F a x₁ } :=
      subsingleton_of_natCard_le_one (hle (cDeriv K c F a x₁))
    exact congrArg Subtype.val
      (@Subsingleton.elim _ hsub ⟨x₁, rfl⟩ ⟨x₂, hx.symm⟩)
  · rw [cDiffCount_eq_one_of_bijective (Finite.injective_iff_bijective.mp hinj) b]

/-- `cDeriv K c F a` is bijective if and only if every $c$-differential count at $a$ equals $1$. -/
theorem cDiffCount_eq_one_iff_bijective {K : Type*} [Field K] [Finite K] (c : K) (F : K → K)
    (a : K) :
    (∀ b : K, cDiffCount K c F a b = 1) ↔ Function.Bijective (cDeriv K c F a) := by
  refine ⟨fun h1 ↦ ?_, fun hbij b ↦ cDiffCount_eq_one_of_bijective hbij b⟩
  exact Finite.injective_iff_bijective.mp
    ((cDiffCount_le_one_iff_injective c F a).mp fun b ↦ (h1 b).le)

/-- For every $a \in K$, the $c$-differential counts ${}_c\Delta_F(a, b)$ sum to $|K|$ over all
$b \in K$. -/
theorem sum_cDiffCount {K : Type*} [Field K] [Fintype K] (c : K) (F : K → K) (a : K) :
    ∑ b : K, cDiffCount K c F a b = Nat.card K := by
  classical
  simp_rw [cDiffCount_eq_card_filter]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun x : K ↦ cDeriv K c F a x) (s := (Finset.univ : Finset K))
    (t := (Finset.univ : Finset K)) (fun _ _ ↦ Finset.mem_univ _)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hpart]

/-- The $c$-differential uniformity ${}_c\Delta_F$ of $F : K \to K$, defined as
$\max \{ {}_c\Delta_F(a, b) : a, b \in K,\; a \neq 0 \text{ if } c = 1 \}$. -/
@[nolint defsWithUnderscore]
noncomputable def cDiffUniformity (K : Type*) [Field K] [Finite K] (c : K) (F : K → K) : ℕ := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  exact Finset.sup (Finset.univ.filter fun p : K × K ↦ c = 1 → p.1 ≠ 0)
    fun p ↦ cDiffCount K c F p.1 p.2

/-- $F : K \to K$ is differentially $(c, \delta)$-uniform if ${}_c\Delta_F = \delta$. -/
@[expose, nolint defsWithUnderscore]
def IsCDiffUniform (K : Type*) [Field K] [Finite K] (c : K) (δ : ℕ) (F : K → K) : Prop :=
  cDiffUniformity K c F = δ

/-- Definitional unfolding of `IsCDiffUniform`. -/
theorem isCDiffUniform_def (K : Type*) [Field K] [Finite K] (c : K) (δ : ℕ) (F : K → K) :
    IsCDiffUniform K c δ F = (cDiffUniformity K c F = δ) :=
  rfl

/-- $F : K \to K$ is perfect $c$-nonlinear ($\mathrm{PcN}$) if ${}_c\Delta_F = 1$. -/
@[expose, nolint defsWithUnderscore]
def IsPcN (K : Type*) [Field K] [Finite K] (c : K) (F : K → K) : Prop :=
  IsCDiffUniform K c 1 F

/-- Definitional unfolding of `IsPcN`. -/
theorem isPcN_def (K : Type*) [Field K] [Finite K] (c : K) (F : K → K) :
    IsPcN K c F = (cDiffUniformity K c F = 1) :=
  rfl

/-- $F : K \to K$ is almost perfect $c$-nonlinear ($\mathrm{APcN}$) if ${}_c\Delta_F = 2$. -/
@[expose, nolint defsWithUnderscore]
def IsAPcN (K : Type*) [Field K] [Finite K] (c : K) (F : K → K) : Prop :=
  IsCDiffUniform K c 2 F

/-- Definitional unfolding of `IsAPcN`. -/
theorem isAPcN_def (K : Type*) [Field K] [Finite K] (c : K) (F : K → K) :
    IsAPcN K c F = (cDiffUniformity K c F = 2) :=
  rfl

/-- Every admissible pair $(a, b)$ has $c$-differential count at most ${}_c\Delta_F$. -/
theorem cDiffCount_le_cDiffUniformity {K : Type*} [Field K] [Finite K] (c : K) (F : K → K)
    {a b : K} (ha : c = 1 → a ≠ 0) :
    cDiffCount K c F a b ≤ cDiffUniformity K c F := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  change cDiffCount K c F a b ≤
    Finset.sup (Finset.univ.filter fun p : K × K ↦ c = 1 → p.1 ≠ 0)
      fun p ↦ cDiffCount K c F p.1 p.2
  exact Finset.le_sup (f := fun p : K × K ↦ cDiffCount K c F p.1 p.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), ha⟩)

/-- Upper-bound characterization of $c$-differential uniformity: ${}_c\Delta_F \le \delta$ if and
only if ${}_c\Delta_F(a, b) \le \delta$ for all admissible $(a, b)$. -/
theorem cDiffUniformity_le_iff {K : Type*} [Field K] [Finite K] (c : K) (F : K → K) (δ : ℕ) :
    cDiffUniformity K c F ≤ δ ↔
      ∀ a b : K, (c = 1 → a ≠ 0) → cDiffCount K c F a b ≤ δ := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  change (Finset.sup (Finset.univ.filter fun p : K × K ↦ c = 1 → p.1 ≠ 0)
    fun p ↦ cDiffCount K c F p.1 p.2) ≤ δ ↔ _
  rw [Finset.sup_le_iff]
  refine ⟨fun h a b ha ↦ h (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), ha⟩),
    fun h p hp ↦ h p.1 p.2 (Finset.mem_filter.mp hp).2⟩

/-- The supremum defining `cDiffUniformity` is attained at some admissible pair $(a, b)$. -/
theorem exists_cDiffCount_eq_cDiffUniformity {K : Type*} [Field K] [Finite K] (c : K)
    (F : K → K) :
    ∃ a b : K, (c = 1 → a ≠ 0) ∧ cDiffCount K c F a b = cDiffUniformity K c F := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let S : Finset (K × K) := Finset.univ.filter fun p : K × K ↦ c = 1 → p.1 ≠ 0
  have hne : S.Nonempty :=
    ⟨((1 : K), (0 : K)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ one_ne_zero⟩⟩
  obtain ⟨⟨a, b⟩, hab_mem, hab_eq⟩ := Finset.exists_mem_eq_sup S hne
    fun p ↦ cDiffCount K c F p.1 p.2
  exact ⟨a, b, (Finset.mem_filter.mp hab_mem).2, hab_eq.symm⟩

/-- Over any finite field $K$, every function $F : K \to K$ satisfies $1 \le {}_c\Delta_F$. -/
theorem one_le_cDiffUniformity {K : Type*} [Field K] [Finite K] (c : K) (F : K → K) :
    1 ≤ cDiffUniformity K c F := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  by_contra hlt
  have hzero : cDiffUniformity K c F = 0 := by omega
  have hsum : ∑ b : K, cDiffCount K c F 1 b = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hle := cDiffCount_le_cDiffUniformity c F (a := (1 : K)) (b := b) fun _ ↦ one_ne_zero
    omega
  have hpos : 0 < Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  rw [sum_cDiffCount] at hsum
  omega

/-- Exact-value characterization of $c$-differential uniformity. -/
theorem cDiffUniformity_eq_iff {K : Type*} [Field K] [Finite K] (c : K) (F : K → K) (δ : ℕ) :
    cDiffUniformity K c F = δ ↔
      (∀ a b : K, (c = 1 → a ≠ 0) → cDiffCount K c F a b ≤ δ) ∧
        (∃ a b : K, (c = 1 → a ≠ 0) ∧ cDiffCount K c F a b = δ) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hle, a, b, ha, hab⟩ ↦ ?_⟩
  · subst heq
    exact ⟨(cDiffUniformity_le_iff c F _).mp le_rfl, exists_cDiffCount_eq_cDiffUniformity c F⟩
  · exact le_antisymm ((cDiffUniformity_le_iff c F δ).mpr hle)
      (hab ▸ cDiffCount_le_cDiffUniformity c F ha)

/-- Characterization of `IsCDiffUniform`. -/
theorem isCDiffUniform_iff {K : Type*} [Field K] [Finite K] (c : K) (δ : ℕ) (F : K → K) :
    IsCDiffUniform K c δ F ↔
      (∀ a b : K, (c = 1 → a ≠ 0) → cDiffCount K c F a b ≤ δ) ∧
        (∃ a b : K, (c = 1 → a ≠ 0) ∧ cDiffCount K c F a b = δ) :=
  cDiffUniformity_eq_iff c F δ

/-- A function $F : K \to K$ is $\mathrm{PcN}$ if and only if every admissible $c$-differential
count is at most $1$. -/
theorem isPcN_iff_forall_le_one {K : Type*} [Field K] [Finite K] (c : K) (F : K → K) :
    IsPcN K c F ↔ ∀ a b : K, (c = 1 → a ≠ 0) → cDiffCount K c F a b ≤ 1 := by
  rw [isPcN_def, ← cDiffUniformity_le_iff]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (one_le_cDiffUniformity c F)⟩

/-- For $c \neq 1$, $F : K \to K$ is $\mathrm{PcN}$ if and only if ${}_c D_a F$ is bijective for
every $a \in K$. -/
theorem isPcN_iff_forall_bijective {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 1)
    (F : K → K) :
    IsPcN K c F ↔ ∀ a : K, Function.Bijective (cDeriv K c F a) := by
  rw [isPcN_iff_forall_le_one]
  refine ⟨fun h a ↦ Finite.injective_iff_bijective.mp
      ((cDiffCount_le_one_iff_injective c F a).mp fun b ↦ h a b fun h1 ↦ absurd h1 hc),
    fun h a b _ ↦ by rw [cDiffCount_eq_one_of_bijective (h a) b]⟩

/-- For $c \neq 1$, $F : K \to K$ is $\mathrm{PcN}$ if and only if $F(x + a) - c F(x) = b$ has a
unique solution $x \in K$ for every $a, b \in K$. -/
theorem isPcN_iff_forall_existsUnique {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 1)
    (F : K → K) :
    IsPcN K c F ↔ ∀ a b : K, ∃! x : K, cDeriv K c F a x = b := by
  rw [isPcN_iff_forall_bijective hc]
  simp_rw [Function.bijective_iff_existsUnique]

/-- Over a finite field of characteristic $2$, no function $F : K \to K$ is $1$-$\mathrm{PcN}$
(i.e., there are no planar / PN functions in characteristic $2$). -/
theorem not_isPcN_one_of_charTwo {K : Type*} [Field K] [Finite K] [CharP K 2] (F : K → K) :
    ¬ IsPcN K 1 F := by
  intro hpcn
  rw [isPcN_iff_forall_le_one] at hpcn
  let b : K := F 1 - F 0
  have hle : cDiffCount K 1 F 1 b ≤ 1 := hpcn 1 b fun _ ↦ one_ne_zero
  have hsub : Subsingleton { x : K // cDeriv K 1 F 1 x = b } :=
    subsingleton_of_natCard_le_one hle
  have hx0 : cDeriv K 1 F 1 0 = b := by
    simp [b]
  have hx1 : cDeriv K 1 F 1 1 = b := by
    have h2 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
    have hneg : F 0 - F 1 = F 1 - F 0 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, CharTwo.neg_eq, CharTwo.neg_eq, add_comm]
    simp only [cDeriv_apply, h2, one_mul]
    exact hneg
  have h01 : (0 : K) = 1 :=
    congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨0, hx0⟩ ⟨1, hx1⟩)
  exact zero_ne_one h01

/-- Characterization of almost perfect $c$-nonlinear ($\mathrm{APcN}$) functions: ${}_c\Delta_F = 2$
if and only if every admissible $c$-differential count is $\le 2$ and at least one equals $2$. -/
theorem isAPcN_iff {K : Type*} [Field K] [Finite K] (c : K) (F : K → K) :
    IsAPcN K c F ↔
      (∀ a b : K, (c = 1 → a ≠ 0) → cDiffCount K c F a b ≤ 2) ∧
        (∃ a b : K, (c = 1 → a ≠ 0) ∧ cDiffCount K c F a b = 2) :=
  isCDiffUniform_iff c 2 F

end CDiffDefinitions

/-!
### 2. Differential spectrum
-/

section CDiffSpectrum

/-- The frequency $\omega_i = \#\{b \in K : {}_c\Delta_F(a, b) = i\}$ of output differences $b$
occurring with multiplicity $i$ at input difference $a \in K$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cDiffFreq (K : Type*) [Field K] (c : K) (F : K → K)
    (a : K) (i : ℕ) : ℕ :=
  Nat.card { b : K // cDiffCount K c F a b = i }

/-- Definitional unfolding of `cDiffFreq`. -/
theorem cDiffFreq_def (K : Type*) [Field K] (c : K) (F : K → K) (a : K) (i : ℕ) :
    cDiffFreq K c F a i = Nat.card { b : K // cDiffCount K c F a b = i } :=
  rfl

/-- Finset-filter cardinality expression for `cDiffFreq`. -/
theorem cDiffFreq_eq_card_filter (K : Type*) [Field K] [Fintype K]
    (c : K) (F : K → K) (a : K) (i : ℕ) :
    cDiffFreq K c F a i = (Finset.univ.filter fun b : K ↦ cDiffCount K c F a b = i).card := by
  rw [cDiffFreq_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The $c$-differential spectrum $\mathbb{S} = \{\omega_i : 0 \le i \le {}_c\Delta_F,\;
\omega_i > 0\}$ of $F$ at input difference $a \in K$. -/
@[expose, nolint defsWithUnderscore]
def cDiffSpectrum (K : Type*) [Field K] [Finite K] (c : K) (F : K → K) (a : K) : Set ℕ :=
  { w : ℕ | ∃ i ≤ cDiffUniformity K c F, w = cDiffFreq K c F a i ∧ 0 < w }

/-- Definitional unfolding of `cDiffSpectrum`. -/
theorem cDiffSpectrum_def (K : Type*) [Field K] [Finite K] (c : K) (F : K → K) (a : K) :
    cDiffSpectrum K c F a =
      { w : ℕ | ∃ i ≤ cDiffUniformity K c F, w = cDiffFreq K c F a i ∧ 0 < w } :=
  rfl

/-- Membership characterization for `cDiffSpectrum`. -/
theorem mem_cDiffSpectrum_iff {K : Type*} [Field K] [Finite K] {c : K} {F : K → K} {a : K}
    {w : ℕ} :
    w ∈ cDiffSpectrum K c F a ↔
      ∃ i ≤ cDiffUniformity K c F, w = cDiffFreq K c F a i ∧ 0 < w :=
  Iff.rfl

/-- Total frequency identity: for any admissible $a \in K$, the frequencies $\omega_i$ over
$0 \le i \le {}_c\Delta_F$ sum to $|K|$. -/
theorem sum_cDiffFreq {K : Type*} [Field K] [Finite K] (c : K) (F : K → K) {a : K}
    (ha : c = 1 → a ≠ 0) :
    ∑ i ∈ Finset.Iic (cDiffUniformity K c F), cDiffFreq K c F a i = Nat.card K := by
  let _ : Fintype K := Fintype.ofFinite K
  simp_rw [cDiffFreq_eq_card_filter]
  have hmaps : ∀ b ∈ (Finset.univ : Finset K),
      cDiffCount K c F a b ∈ Finset.Iic (cDiffUniformity K c F) :=
    fun b _ ↦ Finset.mem_Iic.mpr (cDiffCount_le_cDiffUniformity c F ha)
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hpart]

/-- Weighted frequency identity: for any admissible $a \in K$, $\sum_{i=0}^{{}_c\Delta_F} i \omega_i
= |K|$. -/
theorem sum_mul_cDiffFreq {K : Type*} [Field K] [Finite K] (c : K) (F : K → K) {a : K}
    (ha : c = 1 → a ≠ 0) :
    ∑ i ∈ Finset.Iic (cDiffUniformity K c F), i * cDiffFreq K c F a i = Nat.card K := by
  let _ : Fintype K := Fintype.ofFinite K
  simp_rw [cDiffFreq_eq_card_filter]
  have hmaps : ∀ b ∈ (Finset.univ : Finset K),
      cDiffCount K c F a b ∈ Finset.Iic (cDiffUniformity K c F) :=
    fun b _ ↦ Finset.mem_Iic.mpr (cDiffCount_le_cDiffUniformity c F ha)
  have hfib := Finset.sum_fiberwise_of_maps_to (g := fun b : K ↦ cDiffCount K c F a b)
    (f := fun b : K ↦ cDiffCount K c F a b) hmaps
  have hterm : ∀ i ∈ Finset.Iic (cDiffUniformity K c F),
      ∑ b ∈ Finset.univ.filter (fun b : K ↦ cDiffCount K c F a b = i), cDiffCount K c F a b =
        i * (Finset.univ.filter fun b : K ↦ cDiffCount K c F a b = i).card := by
    intro i _
    have hcongr : ∑ b ∈ Finset.univ.filter (fun b : K ↦ cDiffCount K c F a b = i),
        cDiffCount K c F a b =
        ∑ _b ∈ Finset.univ.filter (fun b : K ↦ cDiffCount K c F a b = i), i :=
      Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.mp hb).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← Finset.sum_congr rfl hterm, hfib, sum_cDiffCount]

end CDiffSpectrum

/-!
### 3. Power-function $c$-differential uniformity
-/

section PowerCDiff

/-- Scaling invariance at nonzero input differences: for $a \neq 0$,
${}_c\Delta_{x^d}(a, b) = {}_c\Delta_{x^d}(1, b / a^d)$. -/
theorem cDiffCount_pow_eq_one_div {K : Type*} [Field K] (c : K) (d : ℕ)
    {a : K} (ha : a ≠ 0) (b : K) :
    cDiffCount K c (fun x ↦ x ^ d) a b = cDiffCount K c (fun x ↦ x ^ d) 1 (b / a ^ d) := by
  have had : a ^ d ≠ 0 := pow_ne_zero d ha
  have hderiv : ∀ y : K,
      cDeriv K c (fun x ↦ x ^ d) a (a * y) = a ^ d * cDeriv K c (fun x ↦ x ^ d) 1 y := by
    intro y
    simp only [cDeriv_apply]
    have h1 : a * y + a = a * (y + 1) := by ring
    rw [h1, mul_pow, mul_pow]
    ring
  refine cDiffCount_congr_equiv
    { toFun := fun ⟨x, hx⟩ ↦ ⟨a⁻¹ * x, ?_⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨a * y, ?_⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (mul_inv_cancel_left₀ ha x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (inv_mul_cancel_left₀ ha y) }
  · have hmul : a * (a⁻¹ * x) = x := mul_inv_cancel_left₀ ha x
    have h2 : a ^ d * cDeriv K c (fun z ↦ z ^ d) 1 (a⁻¹ * x) = b := by
      rw [← hderiv (a⁻¹ * x), hmul]
      exact hx
    exact (eq_div_iff had).mpr (by rw [mul_comm]; exact h2)
  · rw [hderiv y, hy, mul_div_cancel₀ _ had]

/-- At $a = 0$ and $b = 0$, for $c \neq 1$ and $d > 0$, ${}_c\Delta_{x^d}(0, 0) = 1$. -/
theorem cDiffCount_pow_zero_eq_zero {K : Type*} [Field K] {c : K} (hc : c ≠ 1)
    {d : ℕ} (hd : 0 < d) :
    cDiffCount K c (fun x ↦ x ^ d) 0 0 = 1 := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [cDiffCount_def]
  have heq : ∀ x : K, cDeriv K c (fun z ↦ z ^ d) 0 x = 0 ↔ x ^ d = 0 := by
    intro x
    simp only [cDeriv_apply, add_zero]
    have hsub : x ^ d - c * x ^ d = (1 - c) * x ^ d := by ring
    rw [hsub, mul_eq_zero, or_iff_right h1c]
  refine (Nat.card_congr (Equiv.subtypeEquivRight heq)).trans ?_
  exact FiniteField.natCard_pow_fiber_zero (by omega : 1 ≤ d)

private lemma units_pow_eq_one_iff_pow_gcd_eq_one {K : Type*} [Field K] [Finite K]
    (d : ℕ) (z : Kˣ) :
    z ^ d = 1 ↔ z ^ Nat.gcd d (Nat.card K - 1) = 1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card Kˣ = Nat.card K - 1 := by
    rw [Fintype.card_units, Nat.card_eq_fintype_card]
  have hord_dvd : orderOf z ∣ Nat.card K - 1 := hcard ▸ orderOf_dvd_card
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
  exact ⟨fun h ↦ ⟨h, hord_dvd⟩, fun h ↦ h.1⟩

private lemma natCard_pow_fiber_eq_gcd_of_exists {K : Type*} [Field K] [Finite K]
    {d : ℕ} (hd : 0 < d) {v : K} (hv : v ≠ 0) (hex : ∃ u : K, u ^ d = v) :
    Nat.card { u : K // u ^ d = v } = Nat.gcd d (Nat.card K - 1) := by
  set e := Nat.gcd d (Nat.card K - 1)
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_left _ hd
  have he_dvd : e ∣ Nat.card K - 1 := Nat.gcd_dvd_right d (Nat.card K - 1)
  have hex_e : ∃ u : K, u ^ e = v :=
    (FiniteField.exists_pow_eq_iff_exists_pow_gcd_eq (by omega : 1 ≤ d) v).mp hex
  obtain ⟨u₀, hu₀⟩ := hex
  obtain ⟨u₁, hu₁⟩ := hex_e
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hv (by rw [← hu₀, h0, zero_pow hd.ne'])
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hv (by rw [← hu₁, h0, zero_pow he_pos.ne'])
  let w₀ : Kˣ := Units.mk0 u₀ hu₀_ne
  let w₁ : Kˣ := Units.mk0 u₁ hu₁_ne
  let wv : Kˣ := Units.mk0 v hv
  have hw₀ : w₀ ^ d = wv := Units.ext (by simp [w₀, wv, hu₀])
  have hw₁ : w₁ ^ e = wv := Units.ext (by simp [w₁, wv, hu₁])
  have hfiber_e : Nat.card { u : K // u ^ e = v } = e :=
    FiniteField.natCard_pow_fiber_of_exists (by omega : 1 ≤ e) he_dvd hv ⟨u₁, hu₁⟩
  rw [← hfiber_e]
  refine Nat.card_congr
    { toFun := fun ⟨u, hu⟩ ↦
        let hu_ne : u ≠ 0 := fun h0 ↦ hv (by rw [← hu, h0, zero_pow hd.ne'])
        ⟨((Units.mk0 u hu_ne * w₀⁻¹ * w₁ : Kˣ) : K), by
          set w : Kˣ := Units.mk0 u hu_ne
          have hw : w ^ d = wv := Units.ext (by simp [w, wv, hu])
          have hz_d : (w * w₀⁻¹) ^ d = 1 := by
            rw [mul_pow, inv_pow, hw, hw₀, mul_inv_cancel]
          have hz_e : (w * w₀⁻¹) ^ e = 1 :=
            (units_pow_eq_one_iff_pow_gcd_eq_one d _).mp hz_d
          have hmul_e : (w * w₀⁻¹ * w₁) ^ e = wv := by
            rw [mul_pow, hz_e, one_mul, hw₁]
          exact (Units.val_pow_eq_pow_val _ e).symm.trans (congrArg Units.val hmul_e)⟩
      invFun := fun ⟨u, hu⟩ ↦
        let hu_ne : u ≠ 0 := fun h0 ↦ hv (by rw [← hu, h0, zero_pow he_pos.ne'])
        ⟨((Units.mk0 u hu_ne * w₁⁻¹ * w₀ : Kˣ) : K), by
          set w : Kˣ := Units.mk0 u hu_ne
          have hw : w ^ e = wv := Units.ext (by simp [w, wv, hu])
          have hz_e : (w * w₁⁻¹) ^ e = 1 := by
            rw [mul_pow, inv_pow, hw, hw₁, mul_inv_cancel]
          have hz_d : (w * w₁⁻¹) ^ d = 1 :=
            (units_pow_eq_one_iff_pow_gcd_eq_one d _).mpr hz_e
          have hmul_d : (w * w₁⁻¹ * w₀) ^ d = wv := by
            rw [mul_pow, hz_d, one_mul, hw₀]
          exact (Units.val_pow_eq_pow_val _ d).symm.trans (congrArg Units.val hmul_d)⟩
      left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (by simp [Units.mk0_val])
      right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (by simp [Units.mk0_val]) }

/-- For $c \neq 1$, $d > 0$, and $b \neq 0$, ${}_c\Delta_{x^d}(0, b)$ equals $\gcd(d, |K| - 1)$
when $b / (1 - c)$ is a $d$-th power in $K$, and $0$ otherwise. -/
theorem cDiffCount_pow_zero_of_ne_zero {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 1)
    {d : ℕ} (hd : 0 < d) {b : K} (hb : b ≠ 0) :
    cDiffCount K c (fun x ↦ x ^ d) 0 b =
      by
        classical
        exact if ∃ u : K, u ^ d = b / (1 - c) then Nat.gcd d (Nat.card K - 1) else 0 := by
  classical
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hv : b / (1 - c) ≠ 0 := div_ne_zero hb h1c
  have heq : ∀ x : K, cDeriv K c (fun z ↦ z ^ d) 0 x = b ↔ x ^ d = b / (1 - c) := by
    intro x
    simp only [cDeriv_apply, add_zero]
    have hsub : x ^ d - c * x ^ d = (1 - c) * x ^ d := by ring
    rw [hsub, eq_div_iff h1c, mul_comm]
  rw [cDiffCount_def, Nat.card_congr (Equiv.subtypeEquivRight heq)]
  split_ifs with hex
  · exact natCard_pow_fiber_eq_gcd_of_exists hd hv hex
  · exact FiniteField.natCard_pow_fiber_of_not_exists hex

/-- Upper bound ${}_c\Delta_{x^d}(0, b) \le \gcd(d, |K| - 1)$ for $c \neq 1$, $d > 0$, and all
$b \in K$. -/
theorem cDiffCount_pow_zero_le_gcd {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 1)
    {d : ℕ} (hd : 0 < d) (b : K) :
    cDiffCount K c (fun x ↦ x ^ d) 0 b ≤ Nat.gcd d (Nat.card K - 1) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [cDiffCount_pow_zero_eq_zero hc hd]
    exact Nat.succ_le_of_lt (Nat.gcd_pos_of_pos_left _ hd)
  · rw [cDiffCount_pow_zero_of_ne_zero hc hd hb]
    split_ifs <;> simp

/-- Exact count ${}_c\Delta_{x^d}(0, 1 - c) = \gcd(d, |K| - 1)$ for $c \neq 1$ and $d > 0$. -/
theorem cDiffCount_pow_zero_one_sub {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 1)
    {d : ℕ} (hd : 0 < d) :
    cDiffCount K c (fun x ↦ x ^ d) 0 (1 - c) = Nat.gcd d (Nat.card K - 1) := by
  classical
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [cDiffCount_pow_zero_of_ne_zero hc hd h1c, div_self h1c]
  split_ifs with hex
  · rfl
  · exact absurd ⟨1, one_pow d⟩ hex

/-- For $c \neq 1$ and $d > 0$, the $c$-differential uniformity of $F(x) = x^d$ over $K$ equals
$\max\bigl(\max_{b \in K} {}_c\Delta_F(1, b),\; \gcd(d, |K| - 1)\bigr)$. -/
theorem cDiffUniformity_pow_of_ne_one {K : Type*} [Field K] [Fintype K] {c : K} (hc : c ≠ 1)
    {d : ℕ} (hd : 0 < d) :
    cDiffUniformity K c (fun x ↦ x ^ d) =
      max (Finset.sup Finset.univ fun b : K ↦ cDiffCount K c (fun x ↦ x ^ d) 1 b)
        (Nat.gcd d (Nat.card K - 1)) := by
  set M := max (Finset.sup Finset.univ fun b : K ↦ cDiffCount K c (fun x ↦ x ^ d) 1 b)
    (Nat.gcd d (Nat.card K - 1))
  refine le_antisymm ((cDiffUniformity_le_iff c (fun x ↦ x ^ d) M).mpr fun a b _ ↦ ?_) ?_
  · rcases eq_or_ne a 0 with rfl | ha
    · exact (cDiffCount_pow_zero_le_gcd hc hd b).trans (le_max_right _ _)
    · rw [cDiffCount_pow_eq_one_div c d ha b]
      exact (Finset.le_sup (Finset.mem_univ (b / a ^ d))).trans (le_max_left _ _)
  · refine max_le (Finset.sup_le fun b _ ↦ ?_) ?_
    · exact cDiffCount_le_cDiffUniformity c (fun x ↦ x ^ d) (a := (1 : K)) (b := b)
        fun _ ↦ one_ne_zero
    · rw [← cDiffCount_pow_zero_one_sub hc hd]
      exact cDiffCount_le_cDiffUniformity c (fun x ↦ x ^ d) (a := (0 : K)) (b := 1 - c)
        fun h1 ↦ absurd h1 hc

/-- Set-supremum formulation of `cDiffUniformity_pow_of_ne_one`: for $c \neq 1$ and $d > 0$,
${}_c\Delta_{x^d} = \sup \bigl(\{{}_c\Delta_{x^d}(1, b) : b \in K\} \cup
\{\gcd(d, |K| - 1)\}\bigr)$. -/
theorem cDiffUniformity_pow_of_ne_one_sSup {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 1)
    {d : ℕ} (hd : 0 < d) :
    cDiffUniformity K c (fun x ↦ x ^ d) =
      sSup (Set.range (fun b : K ↦ cDiffCount K c (fun x ↦ x ^ d) 1 b) ∪
        {Nat.gcd d (Nat.card K - 1)}) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let S : Set ℕ :=
    Set.range (fun b : K ↦ cDiffCount K c (fun x ↦ x ^ d) 1 b) ∪ {Nat.gcd d (Nat.card K - 1)}
  have hfin : S.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  have hne : S.Nonempty := ⟨Nat.gcd d (Nat.card K - 1), Or.inr (Set.mem_singleton _)⟩
  rw [cDiffUniformity_pow_of_ne_one hc hd]
  refine le_antisymm ?_ ?_
  · refine max_le (Finset.sup_le fun b _ ↦ ?_) ?_
    · exact le_csSup hfin.bddAbove (Or.inl ⟨b, rfl⟩)
    · exact le_csSup hfin.bddAbove (Or.inr (Set.mem_singleton _))
  · refine csSup_le hne fun x hx ↦ ?_
    rcases hx with ⟨b, rfl⟩ | rfl
    · exact (Finset.le_sup (Finset.mem_univ b)).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- For $c = 1$ and $d > 0$, the differential uniformity of $F(x) = x^d$ over $K$ equals
$\max_{b \in K} {}_1\Delta_F(1, b)$. -/
theorem cDiffUniformity_pow_one {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : 0 < d) :
    cDiffUniformity K 1 (fun x ↦ x ^ d) =
      Finset.sup Finset.univ fun b : K ↦ cDiffCount K 1 (fun x ↦ x ^ d) 1 b := by
  have _ := hd
  refine le_antisymm ((cDiffUniformity_le_iff 1 (fun x ↦ x ^ d) _).mpr fun a b ha ↦ ?_) ?_
  · rw [cDiffCount_pow_eq_one_div 1 d (ha rfl) b]
    exact Finset.le_sup (Finset.mem_univ (b / a ^ d))
  · exact Finset.sup_le fun b _ ↦
      cDiffCount_le_cDiffUniformity 1 (fun x ↦ x ^ d) (a := (1 : K)) (b := b)
        fun _ ↦ one_ne_zero

/-- For $c \neq 1$ and $d > 0$, $F(x) = x^d$ is $\mathrm{PcN}$ over $K$ if and only if
$\gcd(d, |K| - 1) = 1$ and $x \mapsto (x + 1)^d - c x^d$ is bijective on $K$. -/
theorem isPcN_pow_iff_of_ne_one {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 1)
    {d : ℕ} (hd : 0 < d) :
    IsPcN K c (fun x ↦ x ^ d) ↔
      Nat.Coprime d (Nat.card K - 1) ∧ Function.Bijective (cDeriv K c (fun x ↦ x ^ d) 1) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  rw [isPcN_def, cDiffUniformity_pow_of_ne_one hc hd, Nat.Coprime]
  set sup1 := Finset.sup Finset.univ fun b : K ↦ cDiffCount K c (fun x ↦ x ^ d) 1 b
  set g := Nat.gcd d (Nat.card K - 1)
  have hg_pos : 1 ≤ g := Nat.succ_le_of_lt (Nat.gcd_pos_of_pos_left _ hd)
  have hsup1_pos : 1 ≤ sup1 := by
    by_contra hlt
    have h0 : sup1 = 0 := by omega
    have hsum : ∑ b : K, cDiffCount K c (fun x ↦ x ^ d) 1 b = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hle : cDiffCount K c (fun x ↦ x ^ d) 1 b ≤ sup1 :=
        Finset.le_sup (Finset.mem_univ b)
      omega
    have hpos : 0 < Nat.card K := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    rw [sum_cDiffCount] at hsum
    omega
  refine ⟨fun hmax ↦ ?_, fun ⟨hg1, hbij⟩ ↦ ?_⟩
  · have hsup1_le : sup1 ≤ 1 := (le_max_left sup1 g).trans hmax.le
    have hg_le : g ≤ 1 := (le_max_right sup1 g).trans hmax.le
    have hbij : Function.Bijective (cDeriv K c (fun x ↦ x ^ d) 1) :=
      Finite.injective_iff_bijective.mp
        ((cDiffCount_le_one_iff_injective c (fun x ↦ x ^ d) 1).mp fun b ↦
          (Finset.le_sup (Finset.mem_univ b)).trans hsup1_le)
    exact ⟨le_antisymm hg_le hg_pos, hbij⟩
  · have hsup1_eq : sup1 = 1 :=
      le_antisymm (Finset.sup_le fun b _ ↦ by rw [cDiffCount_eq_one_of_bijective hbij b])
        hsup1_pos
    rw [hsup1_eq, hg1, max_self]

/-- Sufficient criterion for a power function $x^d$ ($d > 0$) with $c \neq 1$ to be $\mathrm{PcN}$:
$\gcd(d, |K| - 1) = 1$ and injectivity of $x \mapsto (x + 1)^d - c x^d$. -/
theorem isPcN_pow_of_ne_one_of_coprime_of_injective {K : Type*} [Field K] [Finite K]
    {c : K} (hc : c ≠ 1) {d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime d (Nat.card K - 1))
    (hinj : Function.Injective (cDeriv K c (fun x ↦ x ^ d) 1)) :
    IsPcN K c (fun x ↦ x ^ d) :=
  (isPcN_pow_iff_of_ne_one hc hd).mpr ⟨hcop, Finite.injective_iff_bijective.mp hinj⟩

/-- For $c \neq 1$ and $d > 0$, $F(x) = x^d$ is $\mathrm{APcN}$ over $K$ if and only if
$\gcd(d, |K| - 1) \le 2$, every ${}_c\Delta_F(1, b) \le 2$, and at least one of $\gcd(d, |K| - 1)$
or some ${}_c\Delta_F(1, b)$ equals $2$. -/
theorem isAPcN_pow_iff_of_ne_one {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 1)
    {d : ℕ} (hd : 0 < d) :
    IsAPcN K c (fun x ↦ x ^ d) ↔
      Nat.gcd d (Nat.card K - 1) ≤ 2 ∧
        (∀ b : K, cDiffCount K c (fun x ↦ x ^ d) 1 b ≤ 2) ∧
        (Nat.gcd d (Nat.card K - 1) = 2 ∨
          ∃ b : K, cDiffCount K c (fun x ↦ x ^ d) 1 b = 2) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  rw [isAPcN_def, cDiffUniformity_pow_of_ne_one hc hd]
  set sup1 := Finset.sup Finset.univ fun b : K ↦ cDiffCount K c (fun x ↦ x ^ d) 1 b
  set g := Nat.gcd d (Nat.card K - 1)
  have hsup1_le_iff : sup1 ≤ 2 ↔ ∀ b : K, cDiffCount K c (fun x ↦ x ^ d) 1 b ≤ 2 := by
    change Finset.sup Finset.univ (fun b : K ↦ cDiffCount K c (fun x ↦ x ^ d) 1 b) ≤ 2 ↔ _
    rw [Finset.sup_le_iff]
    exact ⟨fun h b ↦ h b (Finset.mem_univ b), fun h b _ ↦ h b⟩
  refine ⟨fun hmax ↦ ?_, fun ⟨hg_le, hcount_le, hor⟩ ↦ ?_⟩
  · have hsup1_le : sup1 ≤ 2 := (le_max_left sup1 g).trans hmax.le
    have hg_le : g ≤ 2 := (le_max_right sup1 g).trans hmax.le
    refine ⟨hg_le, hsup1_le_iff.mp hsup1_le, ?_⟩
    rcases max_cases sup1 g with ⟨heq, _⟩ | ⟨heq, _⟩
    · right
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun b : K ↦ cDiffCount K c (fun x ↦ x ^ d) 1 b
      exact ⟨b, hb.symm.trans (heq.symm.trans hmax)⟩
    · left
      exact heq.symm.trans hmax
  · have hsup1_le : sup1 ≤ 2 := hsup1_le_iff.mpr hcount_le
    rcases hor with hg2 | ⟨b, hb2⟩
    · exact le_antisymm (max_le hsup1_le hg_le) (hg2 ▸ le_max_right sup1 g)
    · have hsup1_ge : 2 ≤ sup1 := hb2 ▸ Finset.le_sup (Finset.mem_univ b)
      exact le_antisymm (max_le hsup1_le hg_le) (hsup1_ge.trans (le_max_left sup1 g))

/-- Frobenius invariance of $c$-differential uniformity for power functions: multiplying the
exponent $d$ by $(\mathrm{char}\,K)^h$ preserves ${}_c\Delta_{x^d}$. -/
theorem cDiffUniformity_pow_mul_ringChar_pow {K : Type*} [Field K] [Finite K] (c : K) (d h : ℕ) :
    cDiffUniformity K c (fun x ↦ x ^ (d * ringChar K ^ h)) =
      cDiffUniformity K c (fun x ↦ x ^ d) := by
  have hprime : Nat.Prime (ringChar K) :=
    (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right
      (CharP.ringChar_ne_zero_of_finite K)
  let _ : ExpChar K (ringChar K) := ExpChar.prime hprime
  let φ : K ≃+* K := RingEquiv.ofBijective (frobenius K (ringChar K) ^ h)
    ((Finite.injective_iff_bijective.mp (frobenius_inj K (ringChar K))).iterate h)
  have hφ_pow : ∀ x : K, φ x = x ^ (ringChar K ^ h) := by
    intro x
    change ((frobenius K (ringChar K) ^ h) x) = x ^ (ringChar K ^ h)
    induction h generalizing x with
    | zero => simp
    | succ h ih =>
      rw [pow_succ]
      change (frobenius K (ringChar K) ^ h) (frobenius K (ringChar K) x) =
        x ^ (ringChar K ^ (h + 1))
      rw [ih, frobenius_def, ← pow_mul, mul_comm, ← pow_succ]
  have hcount : ∀ a b : K,
      cDiffCount K c (fun x ↦ x ^ (d * ringChar K ^ h)) a b =
        cDiffCount K c (fun y ↦ y ^ d) (φ a) b := by
    intro a b
    refine cDiffCount_congr_equiv
      { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, ?_⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, ?_⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y) }
    · simp only [cDeriv_apply] at hx ⊢
      rw [← map_add, hφ_pow (x + a), hφ_pow x, ← pow_mul, ← pow_mul, mul_comm (ringChar K ^ h) d]
      exact hx
    · simp only [cDeriv_apply] at hy ⊢
      have h1 : φ (φ.symm y + a) = y + φ a := by rw [map_add, φ.apply_symm_apply]
      have h2 : φ (φ.symm y) = y := φ.apply_symm_apply y
      rw [mul_comm d (ringChar K ^ h), pow_mul, pow_mul, ← hφ_pow, ← hφ_pow, h1, h2]
      exact hy
  refine le_antisymm ?_ ?_
  · rw [cDiffUniformity_le_iff]
    intro a b ha
    rw [hcount a b]
    refine cDiffCount_le_cDiffUniformity c (fun y ↦ y ^ d) fun h1 ↦ ?_
    exact (map_ne_zero_iff φ φ.injective).mpr (ha h1)
  · rw [cDiffUniformity_le_iff]
    intro a' b ha'
    have ha_eq : φ (φ.symm a') = a' := φ.apply_symm_apply a'
    rw [← ha_eq, ← hcount (φ.symm a') b]
    refine cDiffCount_le_cDiffUniformity c (fun x ↦ x ^ (d * ringChar K ^ h)) fun h1 ↦ ?_
    intro h0
    apply ha' h1
    rw [← ha_eq, h0, map_zero]

/-- Frobenius invariance of the $\mathrm{PcN}$ property for power functions. -/
theorem isPcN_pow_mul_ringChar_pow_iff {K : Type*} [Field K] [Finite K] (c : K) (d h : ℕ) :
    IsPcN K c (fun x ↦ x ^ (d * ringChar K ^ h)) ↔ IsPcN K c (fun x ↦ x ^ d) := by
  simp only [isPcN_def, cDiffUniformity_pow_mul_ringChar_pow]

end PowerCDiff

/-!
### 4. Number-theoretic preliminaries
-/

section NumberTheoryPrelims

/-- Exact evaluation of $\gcd(p^k + 1, p^m - 1)$ for a prime $p$ and positive integers $k, m$. -/
theorem gcd_pow_add_one_pow_sub_one {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (hm : 0 < m) :
    Nat.gcd (p ^ k + 1) (p ^ m - 1) =
      if p = 2 then (2 ^ Nat.gcd (2 * k) m - 1) / (2 ^ Nat.gcd k m - 1)
      else if padicValNat 2 m ≤ padicValNat 2 k then 2
      else p ^ Nat.gcd k m + 1 :=
  Nat.gcd_pow_add_one_pow_sub_one hp hk hm

/-- Specialization of `gcd_pow_add_one_pow_sub_one` at $p = 2$. -/
theorem gcd_two_pow_add_one_two_pow_sub_one {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    Nat.gcd (2 ^ k + 1) (2 ^ m - 1) =
      if padicValNat 2 m ≤ padicValNat 2 k then 1 else 2 ^ Nat.gcd k m + 1 :=
  Nat.gcd_two_pow_add_one_two_pow_sub_one hk hm

/-- A linear congruence $a x \equiv b \pmod{n}$ over $\mathbb{Z}$ has a solution if and only if
$\gcd(a, n)$ divides $b$. -/
theorem exists_mul_modEq_iff_gcd_dvd (a b : ℤ) (n : ℕ) :
    (∃ x : ℤ, a * x ≡ b [ZMOD n]) ↔ (Int.gcd a n : ℤ) ∣ b :=
  Int.exists_mul_modEq_iff_gcd_dvd a b n

/-- For a positive modulus $n > 0$, $a \in \mathbb{N}$ admits a positive modular inverse $x > 0$
with $a x \equiv 1 \pmod{n}$ if and only if $\gcd(a, n) = 1$. -/
theorem exists_mul_modEq_one_iff_isCoprime {a n : ℕ} (hn : 0 < n) :
    (∃ x : ℕ, 0 < x ∧ a * x ≡ 1 [MOD n]) ↔ Nat.Coprime a n :=
  Nat.exists_mul_modEq_one_iff_isCoprime hn

end NumberTheoryPrelims

end Papers.arxiv_2104_12942
