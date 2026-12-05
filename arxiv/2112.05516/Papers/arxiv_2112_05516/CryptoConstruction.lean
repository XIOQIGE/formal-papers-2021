module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Artamonov, Sucheta Chakrabarti,
   Sharwan K. Tiwari, V. T. Markov, "Algebraic Properties of Subquasigroups and Construction of
   Cryptographically Suitable Finite Quasigroups", arXiv:2112.05516v1,
   https://arxiv.org/abs/2112.05516v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.KepkaIsotopy
public import PaperLib.Algebra.Loop.Subquasigroup
public import PaperLib.Algebra.Universal.MaltsevCompleteness
public import PaperLib.LinearAlgebra.Matrix.KoenigRados
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2112_05516.FiniteFieldConstruction

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cryptographic Quasigroup Construction, König--Radoš Criterion, and Examples

Formalization of Section 4 (`\label{s3}`, Part 2) of Artamonov--Chakrabarti--Tiwari--Markov
(`arXiv:2112.05516`): two-generation (`d = 1`), singleton subquasigroup characterization and
existence of subquasigroup-free polynomially complete instances (`\label{corConst}`),
König--Radoš rank criterion and search algorithm (`\label{qgalgo}`), concrete `𝔽₈` examples
(`\label{exConst1}`, Example 2), isotopy across `(c, m)`, Kepka's isotopy theorem, and the exact
`q ^ 2` count of associative triples.

## Source correspondence (`arXiv:2112.05516`, Section 4, lines 830–1070)

- `\label{tn1}`, `\label{l1}`, `\label{l3}`: `PowerMulQ.leftMulPerm_pow_val`,
  `PowerMulQ.subquasigroup_mem_eq_zero_of_ne_top`, `PowerMulQ.subquasigroupClosure_pair_eq_top`.
- `\label{corConst}`, König--Radoš, `\label{qgalgo}`: `PowerMulQ.singleton_isSubquasigroup_iff`,
  `PowerMulQ.no_nonempty_proper_subquasigroup_iff`,
  `PowerMulQ.no_nonempty_proper_subquasigroup_iff_not_mem_range`,
  `PowerMulQ.exists_crypto_constant_complete`, `PowerMulQ.card_roots_eq_sub_rank_leftCirculant`,
  `PowerMulQ.no_nonempty_proper_subquasigroup_iff_rank_eq`,
  `PowerMulQ.card_proper_subquasigroup_eq_sub_rank_leftCirculant`, `findCryptoConstant`,
  `findCryptoConstant_isSome`, `findCryptoConstant_spec`.
- `\label{exConst1}`, Ex. 2, lines 1041–1070: `F8`, `exConst1Q`, `exConst2Q`, `exConst1_mul_table`,
  `exConst2_mul_table`, `exConst1_properties`, `exConst2_properties`, `isotopic_varying_c_m`,
  `kepka_isotopic_no_proper_subquasigroup`, `PowerMulQ.card_associative_triples`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_05516

open Quasigroup (Subquasigroup)

namespace PowerMulQ

private lemma exists_non_surjective_pow_sub {K : Type*} [Field K] [Finite K]
    {m : ℕ} (hm0 : 0 < m) : ∃ γ : K, γ ≠ 0 ∧ ∀ x : K, x ^ m - x ≠ γ := by
  have hnot : ¬ Function.Surjective (fun x : K ↦ x ^ m - x) := fun h ↦
    zero_ne_one (Finite.injective_iff_surjective.mpr h (by simp [zero_pow hm0.ne']))
  rw [Function.Surjective, not_forall] at hnot; obtain ⟨γ, hγ⟩ := hnot
  exact ⟨γ, fun h0 ↦ hγ ⟨0, by simp [zero_pow hm0.ne', h0]⟩, fun x hx ↦ hγ ⟨x, hx⟩⟩

section TwoGenAndCrypto
variable {K : Type*} [Field K] [Fintype K] {α β c : K} {m : ℕ}

/-! ### Two-Generation Theorem (`d = 1`) -/

/-- Closed-form formula for `(leftMulPerm x ^ k) y` in `PowerMulQ K α β c m 1` when `β ≠ 1`. -/
theorem leftMulPerm_pow_val (hα : α ≠ 0) (hβ : β ≠ 0) (hβ1 : β ≠ 1) (hm0 : 0 < m)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (x y : PowerMulQ K α β c m 1) (k : ℕ) :
    let _ : Quasigroup (PowerMulQ K α β c m 1) :=
      toQuasigroup hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
    ((Quasigroup.leftMulPerm x ^ k) y).val =
      α * ((1 - β ^ k) / (1 - β)) * x.val ^ m + ((1 - β ^ k) / (1 - β)) * c + β ^ k * y.val := by
  dsimp only; let _ : Quasigroup (PowerMulQ K α β c m 1) :=
    toQuasigroup hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply, val_mul, pow_one, ih]
    field_simp [h1β]; ring

/-- For `d = 1`, elements `x, y` of a proper subquasigroup `W ≠ ⊤` of `PowerMulQ K α β c m 1`
satisfy `α * x.val ^ m + (β - 1) * y.val + c = 0`. -/
theorem subquasigroup_mem_eq_zero_of_ne_top (hq2 : 2 < Fintype.card K) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1))
    (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) :
    let _ : Quasigroup (PowerMulQ K α β c m 1) :=
      toQuasigroup hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
    ∀ {W : Subquasigroup (PowerMulQ K α β c m 1)} {x y : PowerMulQ K α β c m 1},
      W ≠ ⊤ → x ∈ W → y ∈ W → α * x.val ^ m + (β - 1) * y.val + c = 0 := by
  classical
  dsimp only; let _ : Quasigroup (PowerMulQ K α β c m 1) :=
    toQuasigroup hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
  intro W x y hW hx hy; let u := Units.mk0 β hβ
  have hord : orderOf u = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hβ_gen, Nat.card_eq_fintype_card, Fintype.card_units]
  have hβ1 := gen_ne_one hq2 hβ hβ_gen; have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  let σ := Quasigroup.leftMulPerm x
  have hiter_mem : ∀ k : ℕ, (σ ^ k) y ∈ W := fun k ↦ by induction k with
    | zero => simpa using hy
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply]; exact W.mul_mem hx ih
  by_cases hhit : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card K - 2 ∧ (σ ^ k) y = y
  · obtain ⟨k, hk1, hk2, hky⟩ := hhit
    have hpow_ne : β ^ k ≠ 1 := fun h1 ↦ by
      have := Nat.le_of_dvd hk1 (hord ▸ orderOf_dvd_of_pow_eq_one
        (Units.ext (by simpa [u] using h1))); omega
    have hval := congrArg PowerMulQ.val hky; rw [leftMulPerm_pow_val hα hβ hβ1 hm0 hm x y k] at hval
    have hsub : ((1 - β ^ k) / (1 - β)) * ((β - 1) * y.val) = β ^ k * y.val - y.val := by
      field_simp [h1β]; ring
    exact (mul_eq_zero.mp (by linear_combination hval + hsub :
      ((1 - β ^ k) / (1 - β)) * (α * x.val ^ m + (β - 1) * y.val + c) = 0)).resolve_left
      (div_ne_zero (sub_ne_zero.mpr hpow_ne.symm) h1β)
  · push Not at hhit
    let f : Fin (Fintype.card K - 1) → W := fun i ↦ ⟨(σ ^ i.1) y, hiter_mem i.1⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      wlog hle : i.1 ≤ j.1 generalizing i j
      · exact (this j i hij.symm (Nat.le_of_not_ge hle)).symm
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Fin.ext heq
      · exact absurd ((σ ^ i.1).injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
          exact (congrArg Subtype.val hij).symm) (hhit (j.1 - i.1) (by omega) (by omega))
    have hcard_le : Fintype.card K - 1 ≤ Fintype.card W := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
    have hwall : 2 * Fintype.card W ≤ Fintype.card K := by
      simpa only [card_powerMulQ] using Subquasigroup.two_mul_card_le W hW
    omega

/-- For `d = 1` with `2 < |K|` and `β` generating `Kˣ`, any two distinct elements generate
`PowerMulQ K α β c m 1`. -/
theorem subquasigroupClosure_pair_eq_top (hq2 : 2 < Fintype.card K) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1))
    (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) :
    let _ : Quasigroup (PowerMulQ K α β c m 1) :=
      toQuasigroup hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
    ∀ x y : PowerMulQ K α β c m 1, x ≠ y →
      Subquasigroup.subquasigroupClosure ({x, y} : Set (PowerMulQ K α β c m 1)) = ⊤ := by
  dsimp only; let _ : Quasigroup (PowerMulQ K α β c m 1) :=
    toQuasigroup hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
  intro x y hxy; by_contra hne
  have hxW := Subquasigroup.subset_subquasigroupClosure {x, y} (Set.mem_insert x {y})
  have hyW := Subquasigroup.subset_subquasigroupClosure {x, y} (Set.mem_insert_of_mem x rfl)
  have h1 := subquasigroup_mem_eq_zero_of_ne_top hq2 hα hβ hm0 hm hβ_gen hne hxW hyW
  have h2 := subquasigroup_mem_eq_zero_of_ne_top hq2 hα hβ hm0 hm hβ_gen hne hxW hxW
  rcases mul_eq_zero.mp (by linear_combination h1 - h2 : (β - 1) * (y.val - x.val) = 0) with h | h
  · exact gen_ne_one hq2 hβ hβ_gen (sub_eq_zero.mp h)
  · exact hxy (PowerMulQ.ext (sub_eq_zero.mp h).symm)

/-! ### Cryptographic Construction, König--Radoš Root Count, and Algorithm -/

/-- A singleton `{⟨x⟩}` is a subquasigroup of `PowerMulQ K (1 - β) β c m 1` iff
`x ^ m - x + c / (1 - β) = 0`. -/
theorem singleton_isSubquasigroup_iff (hβ : β ≠ 0) (hβ1 : β ≠ 1) (hm0 : 0 < m)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (x : K) :
    let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) :=
      toQuasigroup (sub_ne_zero.mpr hβ1.symm) hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
    Quasigroup.IsSubquasigroup₀ ({of x} : Set (PowerMulQ K (1 - β) β c m 1)) ↔
      x ^ m - x + c / (1 - β) = 0 := by
  dsimp only; let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) :=
    toQuasigroup (sub_ne_zero.mpr hβ1.symm) hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have hidem : (of x : PowerMulQ K (1 - β) β c m 1) * of x = of x ↔
      x ^ m - x + c / (1 - β) = 0 := by
    rw [PowerMulQ.ext_iff, val_mul, val_of, pow_one]
    have hmul : (1 - β) * x ^ m + β * x + c - x = (1 - β) * (x ^ m - x + c / (1 - β)) := by
      field_simp [h1β]; ring
    exact ⟨fun h ↦ (mul_eq_zero.mp (by rw [← hmul, h, sub_self])).resolve_left h1β,
      fun h ↦ sub_eq_zero.mp (by rw [hmul, h, mul_zero])⟩
  refine ⟨fun hsub ↦ hidem.mp (hsub.mul_mem rfl rfl), fun hroot ↦ ?_⟩
  have hxx : (of x : PowerMulQ K (1 - β) β c m 1) * of x = of x := hidem.mpr hroot
  exact ⟨by rintro u v rfl rfl; exact hxx,
    by rintro u v rfl rfl; exact Quasigroup.ldiv_eq_iff.mpr hxx,
    by rintro u v rfl rfl; exact Quasigroup.rdiv_eq_iff.mpr hxx⟩

private lemma eq_singleton_of_nonempty_ne_top (hq2 : 2 < Fintype.card K) (hβ : β ≠ 0)
    (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1))
    (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) :
    let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) := cryptoQuasigroup hq2 hβ hm0 hm hβ_gen
    ∀ {W : Subquasigroup (PowerMulQ K (1 - β) β c m 1)} {a : PowerMulQ K (1 - β) β c m 1},
      a ∈ W → W ≠ ⊤ →
      (W : Set (PowerMulQ K (1 - β) β c m 1)) = {of a.val} ∧
        a.val ^ m - a.val + c / (1 - β) = 0 := by
  have h1β := one_sub_gen_ne_zero hq2 hβ hβ_gen; have hβ1 := gen_ne_one hq2 hβ hβ_gen; dsimp only
  let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) := cryptoQuasigroup hq2 hβ hm0 hm hβ_gen
  intro W a ha hntop
  have hsub : ∀ b ∈ W, b = a := fun b hb ↦ by_contra fun hba ↦ hntop (top_unique
    ((subquasigroupClosure_pair_eq_top hq2 h1β hβ hm0 hm hβ_gen a b (Ne.symm hba)) ▸
      Subquasigroup.subquasigroupClosure_minimal (Set.pair_subset ha hb)))
  have hcar : (W : Set (PowerMulQ K (1 - β) β c m 1)) = {of a.val} := by
    ext z; exact ⟨fun hz ↦ by simp [hsub z hz],
      fun hz ↦ by rw [Set.mem_singleton_iff.mp hz]; simpa using ha⟩
  exact ⟨hcar, (singleton_isSubquasigroup_iff hβ hβ1 hm0 hm a.val).mp
    (by rw [← hcar]; exact W.isSubquasigroup₀)⟩

/-- `PowerMulQ K (1 - β) β c m 1` has no nonempty proper subquasigroup iff
`x ^ m - x + c / (1 - β) ≠ 0` for all `x : K`. -/
theorem no_nonempty_proper_subquasigroup_iff (hq2 : 2 < Fintype.card K)
    (hβ : β ≠ 0) (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1))
    (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) :
    let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) := cryptoQuasigroup hq2 hβ hm0 hm hβ_gen
    (∀ W : Subquasigroup (PowerMulQ K (1 - β) β c m 1), W.Nonempty → W = ⊤) ↔
      ∀ x : K, x ^ m - x + c / (1 - β) ≠ 0 := by
  have hβ1 := gen_ne_one hq2 hβ hβ_gen; dsimp only
  let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) := cryptoQuasigroup hq2 hβ hm0 hm hβ_gen
  refine ⟨fun hno x hroot ↦ ?_, fun hne W ⟨a, ha⟩ ↦ by_contra fun hntop ↦ ?_⟩
  · let W := Subquasigroup.ofIsSubquasigroup₀
      ((singleton_isSubquasigroup_iff hβ hβ1 hm0 hm x).mpr hroot)
    obtain ⟨y, hy⟩ := exists_ne (of x : PowerMulQ K (1 - β) β c m 1)
    exact hy (Set.mem_singleton_iff.mp (by rw [hno W ⟨of x, rfl⟩]; trivial : y ∈ W))
  · exact hne a.val (eq_singleton_of_nonempty_ne_top hq2 hβ hm0 hm hβ_gen ha hntop).2

/-- Equivalent range criterion for having no nonempty proper subquasigroups:
`-(c / (1 - β)) ∉ Set.range (fun x : K ↦ x ^ m - x)`. -/
theorem no_nonempty_proper_subquasigroup_iff_not_mem_range (hq2 : 2 < Fintype.card K)
    (hβ : β ≠ 0) (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1))
    (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) :
    let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) := cryptoQuasigroup hq2 hβ hm0 hm hβ_gen
    (∀ W : Subquasigroup (PowerMulQ K (1 - β) β c m 1), W.Nonempty → W = ⊤) ↔
      -(c / (1 - β)) ∉ Set.range (fun x : K ↦ x ^ m - x) := by
  have hiff := no_nonempty_proper_subquasigroup_iff (c := c) hq2 hβ hm0 hm hβ_gen
  dsimp only at hiff ⊢; rw [hiff]; simp only [Set.mem_range, not_exists]
  exact forall_congr' fun x ↦ not_iff_not.mpr (by rw [eq_neg_iff_add_eq_zero])

/-- Existence of `c ∈ Kˣ` such that `PowerMulQ K (1 - β) β c m 1` is polynomially complete and
has no nonempty proper subquasigroups. -/
theorem exists_crypto_constant_complete (p r : ℕ) [CharP K p] (hq : Fintype.card K = p ^ r)
    (hβ : β ≠ 0) (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤)
    (hm1 : 1 < m) (hm_lt : m < Fintype.card K - 1) (hm : Nat.Coprime m (Fintype.card K - 1))
    (hnot : ¬ ∃ l < r, m ≡ p ^ l [MOD Fintype.card K - 1]) :
    ∃ c : K, c ≠ 0 ∧ (let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) :=
        cryptoQuasigroup (by omega) hβ (by omega) hm hβ_gen
      (∀ W : Subquasigroup (PowerMulQ K (1 - β) β c m 1), W.Nonempty → W = ⊤) ∧
      FirstOrder.Language.IsPolynomiallyComplete
        FirstOrder.Language.quasigroupLanguage (PowerMulQ K (1 - β) β c m 1) ∧
      ∀ x : K, Quasigroup.IsSubquasigroup₀ ({of x} : Set (PowerMulQ K (1 - β) β c m 1)) ↔
        x ^ m - x + c / (1 - β) = 0) := by
  have hm0 : 0 < m := (by omega); have hq2 : 2 < Fintype.card K := by omega
  have h1β := one_sub_gen_ne_zero hq2 hβ hβ_gen; have hβ1 := gen_ne_one hq2 hβ hβ_gen
  obtain ⟨γ, hγ0, hγ⟩ := exists_non_surjective_pow_sub (K := K) hm0
  have hiff := no_nonempty_proper_subquasigroup_iff (c := -(1 - β) * γ) hq2 hβ hm0 hm hβ_gen
  dsimp only at hiff
  refine ⟨-(1 - β) * γ, mul_ne_zero (neg_ne_zero.mpr h1β) hγ0, hiff.mpr fun x hx ↦ ?_,
    isPolynomiallyComplete_of_d_eq_one p r hq h1β hβ hm0 hm hnot,
    fun x ↦ singleton_isSubquasigroup_iff hβ hβ1 hm0 hm x⟩
  rw [show (-(1 - β) * γ) / (1 - β) = -γ by field_simp [h1β], ← sub_eq_add_neg] at hx
  exact hγ x (sub_eq_zero.mp hx)

/-- König--Radoš root count for `x ^ m - x + c / (1 - β) = 0` when `c ≠ 0` and `β ≠ 1`. -/
theorem card_roots_eq_sub_rank_leftCirculant (hβ1 : β ≠ 1) (hm0 : 0 < m) (hc : c ≠ 0)
    [DecidablePred fun x : K ↦ x ^ m - x + c / (1 - β) = 0] :
    (Finset.univ.filter fun x : K ↦ x ^ m - x + c / (1 - β) = 0).card =
      (Fintype.card K - 1) - (Matrix.leftCirculant (Polynomial.circulantCoeffMod
        (Fintype.card K - 1) (Polynomial.X ^ m - Polynomial.X +
          Polynomial.C (c / (1 - β))))).rank :=
  FiniteField.card_roots_X_pow_sub_X_add_C hm0.ne' (div_ne_zero hc (sub_ne_zero.mpr hβ1.symm))

/-- For `c ≠ 0`, `PowerMulQ K (1 - β) β c m 1` has no nonempty proper subquasigroup iff the
`(q - 1) × (q - 1)` left-circulant matrix of `X ^ m - X + C (c / (1 - β))` has rank `q - 1`. -/
theorem no_nonempty_proper_subquasigroup_iff_rank_eq (hq2 : 2 < Fintype.card K)
    (hβ : β ≠ 0) (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1))
    (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) (hc : c ≠ 0) :
    let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) := cryptoQuasigroup hq2 hβ hm0 hm hβ_gen
    (∀ W : Subquasigroup (PowerMulQ K (1 - β) β c m 1), W.Nonempty → W = ⊤) ↔
      (Matrix.leftCirculant (Polynomial.circulantCoeffMod (Fintype.card K - 1)
        (Polynomial.X ^ m - Polynomial.X + Polynomial.C (c / (1 - β))))).rank =
        Fintype.card K - 1 := by
  have hiff := no_nonempty_proper_subquasigroup_iff (c := c) hq2 hβ hm0 hm hβ_gen
  dsimp only at hiff ⊢; rw [hiff]
  exact FiniteField.forall_pow_sub_add_ne_zero_iff_rank_leftCirculant hm0.ne'
    (div_ne_zero hc (one_sub_gen_ne_zero hq2 hβ hβ_gen))

/-- Exact count of nonempty proper subquasigroups of `PowerMulQ K (1 - β) β c m 1` (`c ≠ 0`) via
König--Radoš: `(q - 1) - rank(leftCirculant(X ^ m - X + C (c / (1 - β))))`. -/
theorem card_proper_subquasigroup_eq_sub_rank_leftCirculant (hq2 : 2 < Fintype.card K)
    (hβ : β ≠ 0) (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1))
    (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) (hc : c ≠ 0) :
    let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) := cryptoQuasigroup hq2 hβ hm0 hm hβ_gen
    Nat.card {W : Subquasigroup (PowerMulQ K (1 - β) β c m 1) // W.Nonempty ∧ W ≠ ⊤} =
      (Fintype.card K - 1) - (Matrix.leftCirculant (Polynomial.circulantCoeffMod
        (Fintype.card K - 1) (Polynomial.X ^ m - Polynomial.X +
          Polynomial.C (c / (1 - β))))).rank := by
  classical
  have hβ1 := gen_ne_one hq2 hβ hβ_gen; dsimp only
  let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) := cryptoQuasigroup hq2 hβ hm0 hm hβ_gen
  let R := {x : K // x ^ m - x + c / (1 - β) = 0}
  let S := {W : Subquasigroup (PowerMulQ K (1 - β) β c m 1) // W.Nonempty ∧ W ≠ ⊤}
  let toS : R → S := fun ⟨x, hx⟩ ↦ ⟨Subquasigroup.ofIsSubquasigroup₀
      ((singleton_isSubquasigroup_iff hβ hβ1 hm0 hm x).mpr hx), ⟨⟨of x, rfl⟩, fun htop ↦ by
        obtain ⟨y, hy⟩ := exists_ne (of x : PowerMulQ K (1 - β) β c m 1)
        exact hy (Set.mem_singleton_iff.mp (by rw [htop]; trivial :
          y ∈ Subquasigroup.ofIsSubquasigroup₀
            ((singleton_isSubquasigroup_iff hβ hβ1 hm0 hm x).mpr hx)))⟩⟩
  have hbij : Function.Bijective toS := ⟨fun ⟨x₁, h₁⟩ ⟨x₂, _⟩ h ↦ by
    have hcar := congrArg (fun s : S ↦ (s.1 : Set (PowerMulQ K (1 - β) β c m 1))) h
    have hmem : of x₁ ∈ ((toS ⟨x₁, h₁⟩).1 : Set (PowerMulQ K (1 - β) β c m 1)) := rfl
    rw [hcar] at hmem; exact Subtype.ext (congrArg PowerMulQ.val (Set.mem_singleton_iff.mp hmem)),
    fun ⟨W, ⟨a, ha⟩, hntop⟩ ↦ by
      obtain ⟨hcar, hrt⟩ := eq_singleton_of_nonempty_ne_top hq2 hβ hm0 hm hβ_gen ha hntop
      exact ⟨⟨a.val, hrt⟩, Subtype.ext (SetLike.coe_injective hcar.symm)⟩⟩
  rw [← Nat.card_eq_of_bijective toS hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_roots_eq_sub_rank_leftCirculant hβ1 hm0 hc

end TwoGenAndCrypto
end PowerMulQ

/-- Computable search algorithm over an enumeration `L` of `K` for a nonzero `c` such that
`x ^ m - x + c / (1 - β) ≠ 0` for all `x ∈ L`. -/
def findCryptoConstant {K : Type*} [Field K] [DecidableEq K]
    (L : List K) (β : K) (m : ℕ) : Option K :=
  L.find? fun c ↦ decide (c ≠ 0) && L.all fun x ↦ decide (x ^ m - x + c / (1 - β) ≠ 0)

/-- Whenever `L` covers finite `K`, `0 < m`, and `β ≠ 1`, `findCryptoConstant L β m` succeeds. -/
theorem findCryptoConstant_isSome {K : Type*} [Field K] [Finite K] [DecidableEq K]
    {L : List K} (hL : ∀ x : K, x ∈ L) {β : K} (hβ1 : β ≠ 1) {m : ℕ} (hm0 : 0 < m) :
    (findCryptoConstant L β m).isSome = true := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  obtain ⟨γ, hγ0, hγ⟩ := PowerMulQ.exists_non_surjective_pow_sub (K := K) hm0
  have hdiv : (-(1 - β) * γ) / (1 - β) = -γ := by field_simp [h1β]
  rw [findCryptoConstant, List.isSome_find?, List.any_eq_true]
  exact ⟨-(1 - β) * γ, hL _, Bool.and_eq_true_iff.mpr ⟨decide_eq_true
    (mul_ne_zero (neg_ne_zero.mpr h1β) hγ0), List.all_eq_true.mpr fun x _ ↦ decide_eq_true
      fun hx ↦ by rw [hdiv, ← sub_eq_add_neg] at hx; exact hγ x (sub_eq_zero.mp hx)⟩⟩

/-- Any `c` returned by `findCryptoConstant L β m` yields a subquasigroup-free polynomially
complete `PowerMulQ K (1 - β) β c m 1` whose König--Radoš matrix has full rank `|K| - 1`. -/
theorem findCryptoConstant_spec {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (p r : ℕ) [CharP K p] (hq : Fintype.card K = p ^ r)
    {L : List K} (hL : ∀ x : K, x ∈ L) {β : K} (hβ : β ≠ 0)
    (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤)
    {m : ℕ} (hm1 : 1 < m) (hm_lt : m < Fintype.card K - 1)
    (hm : Nat.Coprime m (Fintype.card K - 1))
    (hnot : ¬ ∃ l < r, m ≡ p ^ l [MOD Fintype.card K - 1])
    {c : K} (hfind : findCryptoConstant L β m = some c) :
    c ≠ 0 ∧ (let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) :=
        PowerMulQ.cryptoQuasigroup (by omega) hβ (by omega) hm hβ_gen
      (∀ W : Subquasigroup (PowerMulQ K (1 - β) β c m 1), W.Nonempty → W = ⊤) ∧
      FirstOrder.Language.IsPolynomiallyComplete
        FirstOrder.Language.quasigroupLanguage (PowerMulQ K (1 - β) β c m 1) ∧
      (Matrix.leftCirculant (Polynomial.circulantCoeffMod (Fintype.card K - 1)
        (Polynomial.X ^ m - Polynomial.X + Polynomial.C (c / (1 - β))))).rank =
        Fintype.card K - 1) := by
  unfold findCryptoConstant at hfind
  obtain ⟨hc0_b, hall_b⟩ := Bool.and_eq_true_iff.mp (List.find?_some (p := fun c : K ↦
    decide (c ≠ 0) && L.all fun x ↦ decide (x ^ m - x + c / (1 - β) ≠ 0)) hfind)
  have hc0 : c ≠ 0 := of_decide_eq_true hc0_b
  have hall : ∀ x : K, x ^ m - x + c / (1 - β) ≠ 0 := fun x ↦
    of_decide_eq_true (List.all_eq_true.mp hall_b x (hL x))
  have hq2 : 2 < Fintype.card K := (by omega); have hm0 : 0 < m := by omega
  have hno := PowerMulQ.no_nonempty_proper_subquasigroup_iff (c := c) hq2 hβ hm0 hm hβ_gen
  dsimp only at hno
  exact ⟨hc0, hno.mpr hall, PowerMulQ.isPolynomiallyComplete_of_d_eq_one p r hq
    (one_sub_gen_ne_zero hq2 hβ hβ_gen) hβ hm0 hm hnot,
    (PowerMulQ.no_nonempty_proper_subquasigroup_iff_rank_eq (c := c)
      hq2 hβ hm0 hm hβ_gen hc0).mp (hno.mpr hall)⟩

/-! ### Concrete Examples over `𝔽₈` -/

section ConcreteExamples

/-- The primitive polynomial `X ^ 3 + X + 1` over `ZMod 2`. -/
noncomputable def f8Poly : (ZMod 2)[X] := Polynomial.X ^ 3 + Polynomial.X + 1

theorem f8Poly_monic : f8Poly.Monic := by
  have hd1 : (Polynomial.X + (1 : (ZMod 2)[X])).degree = 1 := by
    rw [← Polynomial.C_1]; exact Polynomial.degree_X_add_C 1
  simpa [f8Poly, add_assoc] using (Polynomial.monic_X_pow 3).add_of_left
    (by rw [hd1, Polynomial.degree_X_pow]; decide)

theorem f8Poly_natDegree : f8Poly.natDegree = 3 := by
  have hd1 : (Polynomial.X + (1 : (ZMod 2)[X])).natDegree = 1 := by
    rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1
  have hlt : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod 2)[X]).natDegree := by rw [hd1, Polynomial.natDegree_X_pow]; decide
  simpa [f8Poly, add_assoc] using Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt

theorem irreducible_f8Poly : Irreducible f8Poly := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [f8Poly_natDegree]; decide) fun x hx ↦ ?_
  rw [Polynomial.IsRoot.def] at hx; have hev : f8Poly.eval x = x ^ 3 + x + 1 := by simp [f8Poly]
  rw [hev] at hx; fin_cases x <;> revert hx <;> decide

/-- Explicit 8-element finite field `𝔽₈ = 𝔽₂[a] / (a ^ 3 + a + 1)`. -/
@[ext] structure F8 where
  /-- Underlying class in `AdjoinRoot f8Poly`. -/
  val : AdjoinRoot f8Poly

namespace F8

/-- Canonical equivalence `F8 ≃ AdjoinRoot f8Poly`. -/
def adjoinEquiv : F8 ≃ AdjoinRoot f8Poly := ⟨F8.val, F8.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

noncomputable instance instField : Field F8 :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Irreducible f8Poly) := ⟨irreducible_f8Poly⟩
  adjoinEquiv.field

/-- Primitive element `a` satisfying `a ^ 3 = a + 1` in `F8`. -/
noncomputable def a : F8 := ⟨AdjoinRoot.root f8Poly⟩

theorem two_eq_zero : (2 : F8) = 0 := by
  apply F8.ext; change ((2 : ℕ) : AdjoinRoot f8Poly) = 0
  rw [← map_natCast (AdjoinRoot.of f8Poly), show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero]

instance instCharP : CharP F8 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr two_eq_zero

theorem a_cube : a ^ 3 = a + 1 := by
  have hroot := AdjoinRoot.eval₂_root f8Poly
  rw [f8Poly, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_one] at hroot
  linear_combination (F8.ext hroot : a ^ 3 + a + 1 = 0) - (a + 1) * two_eq_zero

private lemma zmod2_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Canonical embedding `ZMod 2 →+* F8`. -/
noncomputable def coeZ2 : ZMod 2 →+* F8 where
  toFun c := if c = 0 then 0 else 1
  map_one' := ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)
  map_zero' := ite_eq_left rfl
  map_mul' x y := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod2_zero_or_one x with rfl | rfl <;> rcases zmod2_zero_or_one y with rfl | rfl <;>
      simp [h10]
  map_add' x y := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : F8) + 1 = 0 := by linear_combination two_eq_zero
    have h12 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases zmod2_zero_or_one x with rfl | rfl <;> rcases zmod2_zero_or_one y with rfl | rfl <;>
      simp [h10, h11, h12]

private lemma coeZ2_adjoin (u : ZMod 2) : AdjoinRoot.of f8Poly u = adjoinEquiv (coeZ2 u) := by
  rcases zmod2_zero_or_one u with rfl | rfl <;> [exact map_zero _; exact map_one _]

/-- Vector representation `b0 + b1 * a + b2 * a ^ 2` in `F8`. -/
noncomputable def ofBits (b0 b1 b2 : ZMod 2) : F8 :=
  coeZ2 b0 + coeZ2 b1 * a + coeZ2 b2 * a ^ 2

private lemma ofBits_inj {b0 b1 b2 c0 c1 c2 : ZMod 2}
    (h : ofBits b0 b1 b2 = ofBits c0 c1 c2) : b0 = c0 ∧ b1 = c1 ∧ b2 = c2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : (ZMod 2)[X] := Polynomial.C (b0 - c0) + Polynomial.C (b1 - c1) * Polynomial.X +
    Polynomial.C (b2 - c2) * Polynomial.X ^ 2
  have hzero : coeZ2 (b0 - c0) + coeZ2 (b1 - c1) * a + coeZ2 (b2 - c2) * a ^ 2 = 0 := by
    simp only [coeZ2.map_sub]
    calc coeZ2 b0 - coeZ2 c0 + (coeZ2 b1 - coeZ2 c1) * a + (coeZ2 b2 - coeZ2 c2) * a ^ 2
        = ofBits b0 b1 b2 - ofBits c0 c1 c2 := by simp only [ofBits]; ring
      _ = 0 := sub_eq_zero.mpr h
  have hmk : AdjoinRoot.mk f8Poly P = 0 := by
    simp only [P, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, coeZ2_adjoin,
      show AdjoinRoot.root f8Poly = adjoinEquiv a from rfl]
    exact (congrArg adjoinEquiv hzero).trans rfl
  have hdegP : P.degree < f8Poly.degree := by
    rw [Polynomial.degree_eq_natDegree f8Poly_monic.ne_zero, f8Poly_natDegree]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt ((Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Polynomial.degree_C_le.trans_lt (by decide))
        ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide))))
      ((Polynomial.degree_C_mul_X_pow_le 2 _).trans_lt (by decide)))
  have hP0 := Polynomial.eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.mp hmk) hdegP
  have hc (k : ℕ) := congrArg (fun q : (ZMod 2)[X] ↦ q.coeff k) hP0
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
  simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc0 hc1 hc2
  exact ⟨sub_eq_zero.mp (by simpa using hc0), sub_eq_zero.mp (by simpa using hc1),
    sub_eq_zero.mp (by simpa using hc2)⟩

private lemma exists_ofBits (x : F8) : ∃ b0 b1 b2 : ZMod 2, ofBits b0 b1 b2 = x := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨p, hp⟩ := Quotient.exists_rep x.val; let q := p %ₘ f8Poly
  have hmk : AdjoinRoot.mk f8Poly q = x.val := by
    rw [← hp]; refine AdjoinRoot.mk_eq_mk.mpr ⟨-(p /ₘ f8Poly), ?_⟩
    dsimp only [q]; rw [Polynomial.modByMonic_eq_sub_mul_div p f8Poly]; ring
  have hlt : q.natDegree < 3 := by
    have hd := Polynomial.degree_modByMonic_lt p f8Poly_monic
    by_cases hq0 : q = 0
    · rw [hq0, Polynomial.natDegree_zero]; decide
    · rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree f8Poly_monic.ne_zero,
        f8Poly_natDegree] at hd; exact WithBot.coe_lt_coe.mp hd
  have hqeq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X +
      Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 := by
    ext n; rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hlt.trans_le hn), Polynomial.coeff_add,
        Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by omega), zero_add,
        Polynomial.coeff_C_mul_X, ite_eq_right (by omega), zero_add,
        Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  refine ⟨q.coeff 0, q.coeff 1, q.coeff 2, F8.ext ?_⟩; conv_rhs => rw [← hmk, hqeq]
  simp only [ofBits, adjoinEquiv, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    coeZ2_adjoin]; rfl

/-- Parity bit `n % 2` in `ZMod 2`. -/
def bitToZ2 (n : ℕ) : ZMod 2 := if n % 2 = 0 then 0 else 1

private lemma bitToZ2_eq_natCast (n : ℕ) : bitToZ2 n = (n : ZMod 2) := by
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
  · simp only [bitToZ2, h, ↓reduceIte]
    exact ((ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_of_mod_eq_zero h)).symm
  · simp only [bitToZ2, h, Nat.one_ne_zero, ↓reduceIte]
    exact ZMod.val_injective 2 (by rw [ZMod.val_one, ZMod.val_natCast, h])

private lemma bitToZ2_inj {a b : ℕ} (h : bitToZ2 a = bitToZ2 b) : a % 2 = b % 2 := by
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb | hb <;> simp [bitToZ2, ha, hb] at h ⊢

/-- Binary tag `Fin 8 ≃ F8` sending `0 ↦ 0, 1 ↦ 1, 2 ↦ a, 3 ↦ a+1, 4 ↦ a², ..., 7 ↦ a²+a+1`. -/
noncomputable def tag : Fin 8 ≃ F8 :=
  let toFun : Fin 8 → F8 := fun i ↦ ofBits (bitToZ2 i.1) (bitToZ2 (i.1 / 2)) (bitToZ2 (i.1 / 4))
  Equiv.ofBijective toFun ⟨fun i j h ↦ by
    obtain ⟨h0, h1, h2⟩ := ofBits_inj h
    have b0 := bitToZ2_inj h0; have b1 := bitToZ2_inj h1; have b2 := bitToZ2_inj h2
    exact Fin.ext (by omega), fun x ↦ by
    obtain ⟨b0, b1, b2, rfl⟩ := exists_ofBits x
    rcases zmod2_zero_or_one b0 with rfl | rfl <;> rcases zmod2_zero_or_one b1 with rfl | rfl <;>
      rcases zmod2_zero_or_one b2 with rfl | rfl <;>
      [refine ⟨0, ?_⟩; refine ⟨4, ?_⟩; refine ⟨2, ?_⟩; refine ⟨6, ?_⟩;
       refine ⟨1, ?_⟩; refine ⟨5, ?_⟩; refine ⟨3, ?_⟩; refine ⟨7, ?_⟩] <;> simp [toFun, bitToZ2]⟩

noncomputable instance instFintype : Fintype F8 := Fintype.ofEquiv (Fin 8) tag
noncomputable instance instDecidableEq : DecidableEq F8 := tag.symm.decidableEq
@[simp] theorem card_eq_eight : Fintype.card F8 = 8 := by simpa using Fintype.card_congr tag.symm

theorem tag_zero : tag 0 = 0 := by simp [tag, bitToZ2, ofBits, coeZ2]
theorem tag_one : tag 1 = 1 := by simp [tag, bitToZ2, ofBits, coeZ2]
theorem tag_two : tag 2 = a := by simp [tag, bitToZ2, ofBits, coeZ2]
theorem tag_three : tag 3 = a + 1 := by simp [tag, bitToZ2, ofBits, coeZ2, add_comm]
theorem tag_four : tag 4 = a ^ 2 := by simp [tag, bitToZ2, ofBits, coeZ2]
theorem tag_five : tag 5 = a ^ 2 + 1 := by simp [tag, bitToZ2, ofBits, coeZ2, add_comm]
theorem tag_six : tag 6 = a ^ 2 + a := by simp [tag, bitToZ2, ofBits, coeZ2, add_comm]
theorem tag_seven : tag 7 = a ^ 2 + a + 1 := by simp [tag, bitToZ2, ofBits, coeZ2]; ring

/-- Computable addition on `Fin 8` corresponding to `F8` addition. -/
def finAdd (i j : Fin 8) : Fin 8 := ⟨i.1 ^^^ j.1, Nat.xor_lt_two_pow (n := 3) i.2 j.2⟩

/-- Computable multiplication on `Fin 8` corresponding to `F8` multiplication (`a ^ 3 = a + 1`). -/
def finMul (i j : Fin 8) : Fin 8 :=
  let b0 := i.1 % 2; let b1 := (i.1 / 2) % 2; let b2 := i.1 / 4
  let c0 := j.1 % 2; let c1 := (j.1 / 2) % 2; let c2 := j.1 / 4
  ⟨(b0 * c0 + b1 * c2 + b2 * c1) % 2 + 2 * ((b0 * c1 + b1 * c0 + b1 * c2 + b2 * c1 +
    b2 * c2) % 2) + 4 * ((b0 * c2 + b1 * c1 + b2 * c0 + b2 * c2) % 2), by omega⟩

/-- Computable exponentiation on `Fin 8` corresponding to `F8` powers. -/
def finPow (i : Fin 8) : ℕ → Fin 8
  | 0 => 1
  | k + 1 => finMul (finPow i k) i

private lemma zmod_mod2_cast (n : ℕ) : ((n % 2 : ℕ) : ZMod 2) = (n : ZMod 2) :=
  ZMod.val_injective 2 (by rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod])

private lemma tag_apply (i : Fin 8) :
    tag i = ofBits ((i.1 % 2 : ℕ) : ZMod 2) (((i.1 / 2) % 2 : ℕ) : ZMod 2)
      ((i.1 / 4 : ℕ) : ZMod 2) := by
  change ofBits (bitToZ2 i.1) (bitToZ2 (i.1 / 2)) (bitToZ2 (i.1 / 4)) = _
  rw [bitToZ2_eq_natCast, bitToZ2_eq_natCast, bitToZ2_eq_natCast, zmod_mod2_cast, zmod_mod2_cast]

private lemma tag_add (i j : Fin 8) : tag i + tag j = tag (finAdd i j) := by
  have hadd : ∀ b0 b1 b2 c0 c1 c2 : ZMod 2,
      ofBits b0 b1 b2 + ofBits c0 c1 c2 = ofBits (b0 + c0) (b1 + c1) (b2 + c2) :=
    fun b0 b1 b2 c0 c1 c2 ↦ by simp only [ofBits, coeZ2.map_add]; ring
  have hcast : ∀ x y z : ℕ, (x + y) % 2 = z % 2 → (x : ZMod 2) + (y : ZMod 2) = (z : ZMod 2) :=
    fun x y z h ↦ ZMod.val_injective 2 (by simp [ZMod.val_add, ZMod.val_natCast, h])
  rw [tag_apply, tag_apply, hadd, tag_apply, zmod_mod2_cast (finAdd i j).1,
    zmod_mod2_cast ((finAdd i j).1 / 2)]
  congr 1
  · exact hcast _ _ _ ((by decide : ∀ u v : Fin 8, (u.1 % 2 + v.1 % 2) % 2 = (finAdd u v).1 % 2)
      i j)
  · exact hcast _ _ _ ((by decide : ∀ u v : Fin 8, ((u.1 / 2) % 2 + (v.1 / 2) % 2) % 2 =
      ((finAdd u v).1 / 2) % 2) i j)
  · exact hcast _ _ _ ((by decide : ∀ u v : Fin 8, (u.1 / 4 + v.1 / 4) % 2 =
      ((finAdd u v).1 / 4) % 2) i j)

private lemma ofBits_mul (b0 b1 b2 c0 c1 c2 : ZMod 2) :
    ofBits b0 b1 b2 * ofBits c0 c1 c2 =
      ofBits (b0 * c0 + b1 * c2 + b2 * c1) (b0 * c1 + b1 * c0 + b1 * c2 + b2 * c1 + b2 * c2)
        (b0 * c2 + b1 * c1 + b2 * c0 + b2 * c2) := by
  simp only [ofBits, coeZ2.map_add, coeZ2.map_mul]
  have ha4 : a ^ 4 = a ^ 2 + a := by linear_combination a * a_cube
  linear_combination (coeZ2 b1 * coeZ2 c2 + coeZ2 b2 * coeZ2 c1) * a_cube +
    (coeZ2 b2 * coeZ2 c2) * ha4

private lemma tag_mul (i j : Fin 8) : tag i * tag j = tag (finMul i j) := by
  rw [tag_apply, tag_apply, ofBits_mul, tag_apply]
  have h0 : ((finMul i j).1 % 2 : ℕ) = (i.1 % 2 * (j.1 % 2) + (i.1 / 2) % 2 * (j.1 / 4) +
      i.1 / 4 * ((j.1 / 2) % 2)) % 2 := by dsimp only [finMul]; omega
  have h1 : (((finMul i j).1 / 2) % 2 : ℕ) = (i.1 % 2 * ((j.1 / 2) % 2) + (i.1 / 2) % 2 *
      (j.1 % 2) + (i.1 / 2) % 2 * (j.1 / 4) + i.1 / 4 * ((j.1 / 2) % 2) +
      i.1 / 4 * (j.1 / 4)) % 2 := by dsimp only [finMul]; omega
  have h2 : ((finMul i j).1 / 4 : ℕ) = (i.1 % 2 * (j.1 / 4) + (i.1 / 2) % 2 * ((j.1 / 2) % 2) +
      i.1 / 4 * (j.1 % 2) + i.1 / 4 * (j.1 / 4)) % 2 := by dsimp only [finMul]; omega
  rw [h0, h1, h2]; simp only [zmod_mod2_cast, Nat.cast_add, Nat.cast_mul]

private lemma tag_pow (i : Fin 8) (k : ℕ) : tag i ^ k = tag (finPow i k) := by
  induction k with
  | zero => simp [finPow, tag_one]
  | succ k ih => rw [pow_succ, ih, tag_mul, finPow]

theorem a_ne_zero : a ≠ 0 := by rw [← tag_two, ← tag_zero]; exact fun h ↦ by cases (tag.injective h)

theorem a_generates_units : Subgroup.zpowers (Units.mk0 a a_ne_zero) = ⊤ := by
  rw [eq_top_iff]; intro u _; obtain ⟨i, hi⟩ := tag.surjective u.val
  obtain ⟨k, _, hk⟩ := (by decide : ∀ x : Fin 8, x ≠ 0 → ∃ k < 7, finPow 2 k = x) i
    (by rintro rfl; exact u.ne_zero (tag_zero ▸ hi.symm))
  exact (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← tag_two, tag_pow, hk, hi]) :
    (Units.mk0 a a_ne_zero) ^ k = u) ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k

/-- Enumeration of `F8` matching tags `0..7`. -/
noncomputable def allList : List F8 := (List.finRange 8).map tag
theorem mem_allList (x : F8) : x ∈ allList := by
  obtain ⟨i, rfl⟩ := tag.surjective x; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
end F8

private lemma f8_neg_eq_self (z : F8) : -z = z := by
  have := F8.two_eq_zero; linear_combination -z * this
private lemma f8_two_lt : 2 < Fintype.card F8 := (by rw [F8.card_eq_eight]; decide)
private lemma f8_card_pow2 : Fintype.card F8 = 2 ^ 3 := (by rw [F8.card_eq_eight]; decide)
private lemma f8_one_sub_a : 1 - F8.a ≠ 0 :=
  one_sub_gen_ne_zero f8_two_lt F8.a_ne_zero F8.a_generates_units

private lemma leftCirculant_row0_X_pow_sub_X_add_C {m : ℕ} (hm1 : 1 < m) (hm7 : m < 7) (γ : F8)
    (j : Fin 7) :
    Matrix.leftCirculant (Polynomial.circulantCoeffMod 7
      (Polynomial.X ^ m - Polynomial.X + Polynomial.C γ)) 0 j =
      if j.1 = 0 then γ else if j.1 = 1 then 1 else if j.1 = m then 1 else 0 := by
  classical
  let P : F8[X] := Polynomial.X ^ m - Polynomial.X + Polynomial.C γ
  have hp : P.natDegree < 7 := ((Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le m)
      (Polynomial.natDegree_X_le.trans (by omega)))) (by simp))).trans_lt hm7
  rw [Matrix.leftCirculant_apply, zero_add, Polynomial.circulantCoeffMod_eq_of_natDegree_lt hp j]
  simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  have hm0' : (0 : ℕ) ≠ m := (by omega); have hm1' : (1 : ℕ) ≠ m := by omega
  rcases eq_or_ne j.1 0 with h0 | h0; · rw [h0]; simp [hm0']
  · rcases eq_or_ne j.1 1 with h1 | h1; · rw [h1]; simp [hm1', f8_neg_eq_self]
    · rcases eq_or_ne j.1 m with hm | hm; · rw [hm]; simp [hm0'.symm, hm1']
      · simp [h0, h1, Ne.symm h1, hm]

/-- Example 1 quasigroup over `𝔽₈`: `x * y = (1 - a) * x ^ 3 + a * y + 1` (`c = 1, m = 3`). -/
abbrev exConst1Q := PowerMulQ F8 (1 - F8.a) F8.a 1 3 1

/-- Example 2 quasigroup over `𝔽₈`: `x * y = (1 - a) * x ^ 5 + a * y + a ^ 2` (`c = a^2, m = 5`). -/
abbrev exConst2Q := PowerMulQ F8 (1 - F8.a) F8.a (F8.a ^ 2) 5 1

noncomputable instance : Quasigroup exConst1Q := PowerMulQ.cryptoQuasigroup
  (by exact f8_two_lt) F8.a_ne_zero (by decide) (by rw [F8.card_eq_eight]; decide)
  F8.a_generates_units

noncomputable instance : Quasigroup exConst2Q := PowerMulQ.cryptoQuasigroup
  (by exact f8_two_lt) F8.a_ne_zero (by decide) (by rw [F8.card_eq_eight]; decide)
  F8.a_generates_units

private def f8PowAffineFin (cIdx : Fin 8) (m : ℕ) (i j : Fin 8) : Fin 8 :=
  F8.finAdd (F8.finAdd (F8.finMul 3 (F8.finPow i m)) (F8.finMul 2 j)) cIdx

private lemma f8_mul_table_eq {c : F8} {cIdx : Fin 8} (hc : c = F8.tag cIdx) {m : ℕ}
    (table : Fin 8 → Fin 8 → Fin 8)
    (hfin : ∀ i j : Fin 8, f8PowAffineFin cIdx m i j = table i j) (i j : Fin 8) :
    (PowerMulQ.of (F8.tag i) * PowerMulQ.of (F8.tag j) : PowerMulQ F8 (1 - F8.a) F8.a c m 1) =
      PowerMulQ.of (F8.tag (table i j)) := by
  have h1a : 1 - F8.a = F8.tag 3 := by rw [F8.tag_three, sub_eq_add_neg, f8_neg_eq_self, add_comm]
  rw [show (PowerMulQ.of (F8.tag i) * PowerMulQ.of (F8.tag j) :
        PowerMulQ F8 (1 - F8.a) F8.a c m 1) = PowerMulQ.of (F8.tag (f8PowAffineFin cIdx m i j))
      from PowerMulQ.ext <| by
    rw [PowerMulQ.val_mul, PowerMulQ.val_of, PowerMulQ.val_of, pow_one, h1a, hc,
      ← F8.tag_two, F8.tag_pow, F8.tag_mul, F8.tag_mul, F8.tag_add, F8.tag_add]; rfl, hfin i j]

/-- Verification of the full 8×8 multiplication table of Example 1 (`\label{exConst1}`). -/
theorem exConst1_mul_table :
    let table : Fin 8 → Fin 8 → Fin 8 := ![
      ![1, 3, 5, 7, 2, 0, 6, 4], ![2, 0, 6, 4, 1, 3, 5, 7], ![4, 6, 0, 2, 7, 5, 3, 1],
      ![6, 4, 2, 0, 5, 7, 1, 3], ![5, 7, 1, 3, 6, 4, 2, 0], ![0, 2, 4, 6, 3, 1, 7, 5],
      ![3, 1, 7, 5, 0, 2, 4, 6], ![7, 5, 3, 1, 4, 6, 0, 2]]
    ∀ i j : Fin 8, (PowerMulQ.of (F8.tag i) * PowerMulQ.of (F8.tag j) : exConst1Q) =
      PowerMulQ.of (F8.tag (table i j)) := f8_mul_table_eq F8.tag_one.symm _ (by decide)

/-- Verification of the full 8×8 multiplication table of Example 2 (lines 1011–1022). -/
theorem exConst2_mul_table :
    let table : Fin 8 → Fin 8 → Fin 8 := ![
      ![4, 6, 0, 2, 7, 5, 3, 1], ![7, 5, 3, 1, 4, 6, 0, 2], ![6, 4, 2, 0, 5, 7, 1, 3],
      ![2, 0, 6, 4, 1, 3, 5, 7], ![1, 3, 5, 7, 2, 0, 6, 4], ![3, 1, 7, 5, 0, 2, 4, 6],
      ![0, 2, 4, 6, 3, 1, 7, 5], ![5, 7, 1, 3, 6, 4, 2, 0]]
    ∀ i j : Fin 8, (PowerMulQ.of (F8.tag i) * PowerMulQ.of (F8.tag j) : exConst2Q) =
      PowerMulQ.of (F8.tag (table i j)) := f8_mul_table_eq F8.tag_four.symm _ (by decide)

private lemma f8_not_pow2 {m : ℕ} (hm3 : m ≠ 1) (hm2 : m ≠ 2) (hm4 : m ≠ 4) (hm7 : m < 7) :
    ¬ ∃ l < 3, m ≡ 2 ^ l [MOD Fintype.card F8 - 1] := by
  rw [F8.card_eq_eight]; rintro ⟨l, hl, hmod⟩; change m % 7 = (2 ^ l) % 7 at hmod
  rw [Nat.mod_eq_of_lt hm7] at hmod; interval_cases l <;> simp at hmod <;> omega

/-- In Example 1 (`c = 1, m = 3`), `x ^ 3 - x + 1 / (1 - a) ≠ 0` for all `x ∈ F8`, the left
circulant matrix has first row `(a ^ 2 + a, 1, 0, 1, 0, 0, 0)` and rank `7`, and `exConst1Q` is
polynomially complete with no nonempty proper subquasigroups. -/
theorem exConst1_properties :
    (1 : F8) / (1 - F8.a) = F8.a ^ 2 + F8.a ∧ (∀ x : F8, x ^ 3 - x + 1 / (1 - F8.a) ≠ 0) ∧
    (∀ j : Fin 7, Matrix.leftCirculant (Polynomial.circulantCoeffMod 7
      (Polynomial.X ^ 3 - Polynomial.X + Polynomial.C ((1 : F8) / (1 - F8.a)))) 0 j =
      ![F8.a ^ 2 + F8.a, 1, 0, 1, 0, 0, 0] j) ∧
    (Matrix.leftCirculant (Polynomial.circulantCoeffMod (Fintype.card F8 - 1)
      (Polynomial.X ^ 3 - Polynomial.X + Polynomial.C ((1 : F8) / (1 - F8.a))))).rank = 7 ∧
    (∀ W : Subquasigroup exConst1Q, W.Nonempty → W = ⊤) ∧
    FirstOrder.Language.IsPolynomiallyComplete
      FirstOrder.Language.quasigroupLanguage exConst1Q := by
  have hcop3 : Nat.Coprime 3 (Fintype.card F8 - 1) := by rw [F8.card_eq_eight]; decide
  have hinv : (1 : F8) / (1 - F8.a) = F8.a ^ 2 + F8.a := by
    rw [div_eq_iff f8_one_sub_a]; linear_combination F8.two_eq_zero + F8.a_cube
  have hne : ∀ x : F8, x ^ 3 - x + 1 / (1 - F8.a) ≠ 0 := fun x ↦ by
    rw [hinv]; obtain ⟨i, rfl⟩ := F8.tag.surjective x
    rw [← F8.tag_six, sub_eq_add_neg, f8_neg_eq_self, F8.tag_pow, F8.tag_add, F8.tag_add,
      ← F8.tag_zero, ne_eq, F8.tag.injective.eq_iff]; revert i; decide
  have hno := PowerMulQ.no_nonempty_proper_subquasigroup_iff (c := (1 : F8)) f8_two_lt
    F8.a_ne_zero (by decide) hcop3 F8.a_generates_units
  dsimp only at hno
  exact ⟨hinv, hne,
    (fun j ↦ by
      rw [leftCirculant_row0_X_pow_sub_X_add_C (by decide) (by decide), hinv]; fin_cases j <;> rfl),
    by simpa only [F8.card_eq_eight] using
      (PowerMulQ.no_nonempty_proper_subquasigroup_iff_rank_eq (c := (1 : F8)) f8_two_lt
        F8.a_ne_zero (by decide) hcop3 F8.a_generates_units one_ne_zero).mp (hno.mpr hne),
    hno.mpr hne, PowerMulQ.isPolynomiallyComplete_of_d_eq_one 2 3 f8_card_pow2 f8_one_sub_a
      F8.a_ne_zero (by decide) hcop3
      (f8_not_pow2 (by decide) (by decide) (by decide) (by decide))⟩

/-- In Example 2 (`c = a ^ 2, m = 5`), `a` is the unique root of `x ^ 5 - x + (a ^ 2 + 1) = 0`,
the true left-circulant matrix has first row `(a ^ 2 + 1, 1, 0, 0, 0, 1, 0)` (differing from the
copied `m = 3` typo at index `5`) and rank `6`, `{⟨a⟩}` is the unique nonempty proper
subquasigroup, and `exConst2Q` is polynomially complete. -/
theorem exConst2_properties :
    (F8.a ^ 2) / (1 - F8.a) = F8.a ^ 2 + 1 ∧
    (∀ x : F8, x ^ 5 - x + (F8.a ^ 2) / (1 - F8.a) = 0 ↔ x = F8.a) ∧
    (∀ j : Fin 7, Matrix.leftCirculant (Polynomial.circulantCoeffMod 7
      (Polynomial.X ^ 5 - Polynomial.X + Polynomial.C ((F8.a ^ 2) / (1 - F8.a)))) 0 j =
      ![F8.a ^ 2 + 1, 1, 0, 0, 0, 1, 0] j) ∧
    Matrix.leftCirculant (Polynomial.circulantCoeffMod 7
      (Polynomial.X ^ 5 - Polynomial.X + Polynomial.C ((F8.a ^ 2) / (1 - F8.a)))) 0 5 ≠
      ![F8.a ^ 2 + 1, 1, 0, 1, 0, 0, 0] 5 ∧
    (Matrix.leftCirculant (Polynomial.circulantCoeffMod (Fintype.card F8 - 1)
      (Polynomial.X ^ 5 - Polynomial.X + Polynomial.C ((F8.a ^ 2) / (1 - F8.a))))).rank = 6 ∧
    (∀ W : Subquasigroup exConst2Q, W.Nonempty → W ≠ ⊤ →
      (W : Set exConst2Q) = {PowerMulQ.of F8.a}) ∧
    FirstOrder.Language.IsPolynomiallyComplete
      FirstOrder.Language.quasigroupLanguage exConst2Q := by
  have hcop5 : Nat.Coprime 5 (Fintype.card F8 - 1) := by rw [F8.card_eq_eight]; decide
  have hinv : (F8.a ^ 2) / (1 - F8.a) = F8.a ^ 2 + 1 := by
    rw [div_eq_iff f8_one_sub_a]; linear_combination F8.a_cube + F8.a * F8.two_eq_zero
  have hroot_iff : ∀ x : F8, x ^ 5 - x + (F8.a ^ 2) / (1 - F8.a) = 0 ↔ x = F8.a := fun x ↦ by
    rw [hinv]; obtain ⟨i, rfl⟩ := F8.tag.surjective x
    rw [← F8.tag_five, sub_eq_add_neg, f8_neg_eq_self, F8.tag_pow, F8.tag_add, F8.tag_add,
      ← F8.tag_zero, ← F8.tag_two, F8.tag.injective.eq_iff, F8.tag.injective.eq_iff]
    fin_cases i <;> decide
  have hrow0 : ∀ j : Fin 7, Matrix.leftCirculant (Polynomial.circulantCoeffMod 7
      (Polynomial.X ^ 5 - Polynomial.X + Polynomial.C ((F8.a ^ 2) / (1 - F8.a)))) 0 j =
      ![F8.a ^ 2 + 1, 1, 0, 0, 0, 1, 0] j := fun j ↦ by
    rw [leftCirculant_row0_X_pow_sub_X_add_C (by decide) (by decide), hinv]; fin_cases j <;> rfl
  have hrank : (Matrix.leftCirculant (Polynomial.circulantCoeffMod (Fintype.card F8 - 1)
      (Polynomial.X ^ 5 - Polynomial.X + Polynomial.C ((F8.a ^ 2) / (1 - F8.a))))).rank = 6 := by
    have hkr := PowerMulQ.card_roots_eq_sub_rank_leftCirculant (K := F8) (m := 5) (c := F8.a ^ 2)
      (gen_ne_one f8_two_lt F8.a_ne_zero F8.a_generates_units) (by decide)
      (pow_ne_zero 2 F8.a_ne_zero)
    rw [show (Finset.univ.filter fun x : F8 ↦ x ^ 5 - x + F8.a ^ 2 / (1 - F8.a) = 0) = {F8.a}
        from Finset.ext fun x ↦ by simp [hroot_iff x], Finset.card_singleton] at hkr
    simp only [F8.card_eq_eight, Nat.reduceSub] at hkr ⊢
    have hle : (Matrix.leftCirculant (Polynomial.circulantCoeffMod 7 (Polynomial.X ^ 5 -
        Polynomial.X + Polynomial.C (F8.a ^ 2 / (1 - F8.a))))).rank ≤ 7 := Matrix.rank_le_height _
    omega
  exact ⟨hinv, hroot_iff, hrow0, by rw [hrow0 5]; exact one_ne_zero, hrank, fun W ⟨u, hu⟩ hntop ↦ by
      have heq := @PowerMulQ.eq_singleton_of_nonempty_ne_top F8 _ _ F8.a (F8.a ^ 2) 5 f8_two_lt
        F8.a_ne_zero (by decide) hcop5 F8.a_generates_units
      dsimp only at heq; obtain ⟨hcar, hrt⟩ := heq hu hntop; rw [hcar, (hroot_iff u.val).mp hrt],
    PowerMulQ.isPolynomiallyComplete_of_d_eq_one 2 3 f8_card_pow2 f8_one_sub_a F8.a_ne_zero
      (by decide) hcop5 (f8_not_pow2 (by decide) (by decide) (by decide) (by decide))⟩
end ConcreteExamples

/-! ### Isotopy Class, Kepka's Theorem, and Associative Triples -/

/-- All quasigroups `PowerMulQ K (1 - β) β c m 1` obtained by varying `c : K` and coprime `m > 0`
belong to the same isotopy class. -/
theorem isotopic_varying_c_m {K : Type*} [Field K] [Fintype K] {β : K} (hβ : β ≠ 0) (hβ1 : β ≠ 1)
    (c₁ c₂ : K) {m₁ m₂ : ℕ} (hm₁0 : 0 < m₁) (hm₂0 : 0 < m₂)
    (hm₁ : Nat.Coprime m₁ (Fintype.card K - 1)) (hm₂ : Nat.Coprime m₂ (Fintype.card K - 1)) :
    @Quasigroup.Isotopic (PowerMulQ K (1 - β) β c₁ m₁ 1) (PowerMulQ K (1 - β) β c₂ m₂ 1)
      (PowerMulQ.toQuasigroup (sub_ne_zero.mpr hβ1.symm) hβ hm₁0 Nat.one_pos hm₁
        (Nat.coprime_one_left _)) (PowerMulQ.toQuasigroup (sub_ne_zero.mpr hβ1.symm) hβ hm₂0
        Nat.one_pos hm₂ (Nat.coprime_one_left _)) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  let _ := PowerMulQ.toQuasigroup (c := c₁) h1β hβ hm₁0 Nat.one_pos hm₁ (Nat.coprime_one_left _)
  let _ := PowerMulQ.toQuasigroup (c := c₁) h1β hβ Nat.one_pos Nat.one_pos
    (Nat.coprime_one_left _) (Nat.coprime_one_left _)
  let _ := PowerMulQ.toQuasigroup (c := c₂) h1β hβ Nat.one_pos Nat.one_pos
    (Nat.coprime_one_left _) (Nat.coprime_one_left _)
  let _ := PowerMulQ.toQuasigroup (c := c₂) h1β hβ hm₂0 Nat.one_pos hm₂ (Nat.coprime_one_left _)
  let id1 : PowerMulQ K (1 - β) β c₁ 1 1 ≃ PowerMulQ K (1 - β) β c₂ 1 1 :=
    ⟨fun x ↦ ⟨x.val⟩, fun x ↦ ⟨x.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h12 : Quasigroup.Isotopic (PowerMulQ K (1 - β) β c₁ 1 1) (PowerMulQ K (1 - β) β c₂ 1 1) :=
    ⟨@Quasigroup.Isotopism.mk (PowerMulQ K (1 - β) β c₁ 1 1) (PowerMulQ K (1 - β) β c₂ 1 1) _ _
      id1 id1 ⟨fun z ↦ ⟨z.val + (c₂ - c₁)⟩, fun z ↦ ⟨z.val - (c₂ - c₁)⟩,
        fun z ↦ PowerMulQ.ext (add_sub_cancel_right z.val _),
        fun z ↦ PowerMulQ.ext (sub_add_cancel z.val _)⟩
      (fun x y ↦ PowerMulQ.ext <| by change ((1 - β) * x.val ^ 1 + β * y.val ^ 1 + c₁) +
        (c₂ - c₁) = (1 - β) * x.val ^ 1 + β * y.val ^ 1 + c₂; ring)⟩
  exact (PowerMulQ.isotopic_one_one (c := c₁) h1β hβ hm₁0 Nat.one_pos hm₁
    (Nat.coprime_one_left _)).trans (h12.trans (PowerMulQ.isotopic_one_one (c := c₂) h1β hβ hm₂0
    Nat.one_pos hm₂ (Nat.coprime_one_left _)).symm)

/-- Kepka's isotopy theorem: every countable quasigroup of cardinality at least `3` is isotopic
to a quasigroup with no nonempty proper subquasigroups. -/
theorem kepka_isotopic_no_proper_subquasigroup {Q : Type*} [inst₀ : Quasigroup Q] [Countable Q]
    (hcard : (3 : ENat) ≤ ENat.card Q) :
    ∃ inst : Quasigroup Q, Nonempty (@Quasigroup.Isotopism Q Q inst₀ inst) ∧
      ∀ W : @Subquasigroup Q inst, @Subquasigroup.Nonempty Q inst W → W = ⊤ :=
  Quasigroup.exists_isotopic_no_proper_subquasigroup_of_countable hcard

/-- The number of associative triples `(x, y, z)` in `PowerMulQ K (1 - β) β c m 1` (`β ≠ 0`,
`β ≠ 1`, `0 < m`, `Nat.Coprime m (|K| - 1)`) equals `|K| ^ 2`. -/
theorem PowerMulQ.card_associative_triples {K : Type*} [Field K] [Fintype K] {β c : K}
    (hβ : β ≠ 0) (hβ1 : β ≠ 1) {m : ℕ} (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1)) :
    let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) := PowerMulQ.toQuasigroup
      (sub_ne_zero.mpr hβ1.symm) hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
    Nat.card {t : PowerMulQ K (1 - β) β c m 1 × PowerMulQ K (1 - β) β c m 1 ×
        PowerMulQ K (1 - β) β c m 1 // (t.1 * t.2.1) * t.2.2 = t.1 * (t.2.1 * t.2.2)} =
      (Fintype.card K) ^ 2 := by
  classical
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  let _ : Quasigroup (PowerMulQ K (1 - β) β c m 1) :=
    PowerMulQ.toQuasigroup h1β hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
  let zOf : PowerMulQ K (1 - β) β c m 1 → PowerMulQ K (1 - β) β c m 1 →
      PowerMulQ K (1 - β) β c m 1 := fun x y ↦
    ⟨x.val ^ m / β + y.val ^ m - ((1 - β) * x.val ^ m + β * y.val + c) ^ m / β + c / (1 - β)⟩
  have hiff : ∀ x y z : PowerMulQ K (1 - β) β c m 1, (x * y) * z = x * (y * z) ↔ z = zOf x y :=
    fun x y z ↦ by
      rw [PowerMulQ.ext_iff, PowerMulQ.ext_iff]; simp only [PowerMulQ.val_mul, pow_one, zOf]
      have hmul : (1 - β) * ((1 - β) * x.val ^ m + β * y.val + c) ^ m + β * z.val + c -
          ((1 - β) * x.val ^ m + β * ((1 - β) * y.val ^ m + β * z.val + c) + c) = β * (1 - β) *
          (z.val - (x.val ^ m / β + y.val ^ m - ((1 - β) * x.val ^ m + β * y.val + c) ^ m / β +
            c / (1 - β))) := by field_simp [hβ, h1β]; ring
      exact ⟨fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp (by rw [← hmul, h, sub_self])).resolve_left
          (mul_ne_zero hβ h1β)), fun h ↦ sub_eq_zero.mp (by rw [hmul, h, sub_self, mul_zero])⟩
  let e : (PowerMulQ K (1 - β) β c m 1 × PowerMulQ K (1 - β) β c m 1) ≃
      {t : PowerMulQ K (1 - β) β c m 1 × PowerMulQ K (1 - β) β c m 1 ×
          PowerMulQ K (1 - β) β c m 1 // (t.1 * t.2.1) * t.2.2 = t.1 * (t.2.1 * t.2.2)} :=
    ⟨fun p ↦ ⟨(p.1, p.2, zOf p.1 p.2), (hiff p.1 p.2 (zOf p.1 p.2)).mpr rfl⟩,
      fun t ↦ (t.1.1, t.1.2.1), fun _ ↦ rfl,
      fun t ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl ((hiff _ _ _).mp t.2).symm))⟩
  dsimp only; rw [(Nat.card_congr e).symm, Nat.card_eq_fintype_card, Fintype.card_prod,
    PowerMulQ.card_powerMulQ, pow_two]

end Papers.arxiv_2112_05516
