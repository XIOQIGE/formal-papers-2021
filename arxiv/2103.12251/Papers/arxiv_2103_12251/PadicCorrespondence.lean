module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinny Pagano, "A $p$-adic Approach To
   Piecewise Polynomial Dynamical Systems", arXiv:2103.12251, https://arxiv.org/abs/2103.12251.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2103_12251.CycleStats

import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# p-adic Correspondence for Piecewise Polynomial Dynamical Systems

Convergence in $\mathbb{Z}_p$ of integer sequences weighted by $p^i$ and the $p$-adic
correspondence theorem relating an orbit's initial value $-n \in \mathbb{Z}_p$ to two branch
series indexed by $p \mid \alpha_i$ and $p \nmid \alpha_i$.

## Main declarations

- `Papers.arxiv_2103_12251.summable_int_mul_pow_padicInt`,
  `Papers.arxiv_2103_12251.summable_ite_int_mul_pow_padicInt`:
  convergence in $\mathbb{Z}_p$ of integer sequences and branch-filtered sequences weighted by
  $p^i$.
- `Papers.arxiv_2103_12251.padic_correspondence_branchDiff`,
  `Papers.arxiv_2103_12251.padic_correspondence`,
  `Papers.arxiv_2103_12251.hasSum_padic_correspondence`,
  `Papers.arxiv_2103_12251.padic_correspondence_subtype`,
  `Papers.arxiv_2103_12251.padic_correspondence_padic`,
  `Papers.arxiv_2103_12251.padic_correspondence_Icc`,
  `Papers.arxiv_2103_12251.padic_correspondence_piecewisePolyIntMap`,
  `Papers.arxiv_2103_12251.padic_correspondence_of_coeff`:
  variants of the $p$-adic correspondence identity in $\mathbb{Z}_p$ and $\mathbb{Q}_p$.

## Source correspondence

- `arXiv:2103.12251` (`main.tex`, Theorem `` at lines
  64–82): `padic_correspondence`, `padic_correspondence_Icc`, and
  `padic_correspondence_of_coeff` (together with the branch-difference, `HasSum`, subtype,
  $\mathbb{Q}_p$, and `piecewisePolyIntMap` variants).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12251

open Polynomial

section PadicSummability

/-- Any `ℤ`-valued sequence weighted by `(p : ℤ_[p]) ^ i` is summable in `ℤ_[p]`. -/
theorem summable_int_mul_pow_padicInt {p : ℕ} [Fact p.Prime] (c : ℕ → ℤ) :
    Summable fun i : ℕ ↦ (c i : ℤ_[p]) * (p : ℤ_[p]) ^ i := by
  simpa only [mul_comm] using PadicInt.summable_pow_mul fun i ↦ (c i : ℤ_[p])

/-- Filtered `ℤ`-valued sequence weighted by `(p : ℤ_[p]) ^ i` is summable in `ℤ_[p]`. -/
theorem summable_ite_int_mul_pow_padicInt {p : ℕ} [Fact p.Prime]
    (R : ℤ → Prop) [DecidablePred R] (α c : ℕ → ℤ) :
    Summable fun i : ℕ ↦ if R (α i) then (c i : ℤ_[p]) * (p : ℤ_[p]) ^ i else 0 := by
  have h :
      (fun i : ℕ ↦ if R (α i) then (c i : ℤ_[p]) * (p : ℤ_[p]) ^ i else 0) =
        fun i : ℕ ↦ ((if R (α i) then c i else 0 : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ i := by
    refine funext fun i ↦ ?_
    split_ifs <;> simp
  rw [h]
  exact summable_int_mul_pow_padicInt (fun i ↦ if R (α i) then c i else 0)

end PadicSummability

section PrivateHelpers

private def branchTermDvd (P : ℤ[X]) (x : ℤ) : ℤ :=
  P.coeff 0 + (P.coeff 1 - 1) * x + ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * x ^ k

private def branchTermNotDvd (p : ℕ) (Q : ℤ[X]) (x : ℤ) : ℤ :=
  (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * x +
    ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * x ^ k

private lemma branchDiffTerm_eq_ite (p : ℕ) (P Q : ℤ[X]) (x : ℤ) :
    branchDiffTerm p P Q x =
      (if (p : ℤ) ∣ x then branchTermDvd P x else 0) +
        (if ¬ (p : ℤ) ∣ x then branchTermNotDvd p Q x else 0) := by
  by_cases hx : (p : ℤ) ∣ x
  · rw [branchDiffTerm_of_dvd P Q hx]
    simp [branchTermDvd, hx]
  · rw [branchDiffTerm_of_not_dvd P Q hx]
    simp [branchTermNotDvd, hx]

private lemma branchTermDvd_eq_Icc (P : ℤ[X]) (N₁ : ℕ) (hP : ∀ k, N₁ < k → P.coeff k = 0)
    (x : ℤ) :
    branchTermDvd P x =
      P.coeff 0 + (P.coeff 1 - 1) * x + ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * x ^ k := by
  have hev := eval_eq_split_Icc P N₁ hP x
  have hevs := eval_eq_split_support P x
  have hsum :
      ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * x ^ k =
        ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * x ^ k :=
    add_left_cancel (hevs.symm.trans hev)
  simp [branchTermDvd, hsum]

private lemma branchTermNotDvd_eq_Icc (p : ℕ) (Q : ℤ[X]) (N₂ : ℕ)
    (hQ : ∀ k, N₂ < k → Q.coeff k = 0) (x : ℤ) :
    branchTermNotDvd p Q x =
      (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * x +
        ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * x ^ k := by
  have hev := eval_eq_split_Icc Q N₂ hQ x
  have hevs := eval_eq_split_support Q x
  have hsum :
      ∑ k ∈ Q.support.filter (2 ≤ ·), Q.coeff k * x ^ k =
        ∑ k ∈ Finset.Icc 2 N₂, Q.coeff k * x ^ k :=
    add_left_cancel (hevs.symm.trans hev)
  have hmul1 :
      ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * x ^ k =
        (p : ℤ) * ∑ k ∈ Q.support.filter (2 ≤ ·), Q.coeff k * x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hmul2 :
      ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * x ^ k =
        (p : ℤ) * ∑ k ∈ Finset.Icc 2 N₂, Q.coeff k * x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [branchTermNotDvd, hmul1, hsum, ← hmul2]

end PrivateHelpers

section PadicCorrespondence

/-- Single-series form of the $p$-adic correspondence identity: for any integer orbit satisfying
`IsPiecewisePolyStep p P Q (α i) (α (i + 1))` with prime `p`,
`-(α 0 : ℤ_[p]) = ∑' i, (branchDiffTerm p P Q (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i`. -/
theorem padic_correspondence_branchDiff {p : ℕ} [Fact p.Prime] {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1))) :
    -((α 0 : ℤ) : ℤ_[p]) =
      ∑' i : ℕ, (branchDiffTerm p P Q (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i := by
  let a : ℕ → ℤ_[p] := fun i ↦ (α i : ℤ_[p]) * (p : ℤ_[p]) ^ i
  let b : ℕ → ℤ_[p] := fun i ↦ (branchDiffTerm p P Q (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i
  have ha : Summable a := summable_int_mul_pow_padicInt α
  have hb : Summable b := summable_int_mul_pow_padicInt (fun i ↦ branchDiffTerm p P Q (α i))
  have hshift : (fun i : ℕ ↦ a (i + 1)) = fun i : ℕ ↦ a i + b i := by
    refine funext fun i ↦ ?_
    dsimp only [a, b]
    have hs : (p : ℤ) * α (i + 1) - α i = branchDiffTerm p P Q (α i) :=
      mul_sub_eq_branchDiffTerm (hstep i)
    have hcz : (p : ℤ) * α (i + 1) = α i + branchDiffTerm p P Q (α i) := by omega
    have hsc : (p : ℤ_[p]) * (α (i + 1) : ℤ_[p]) =
        (α i : ℤ_[p]) + (branchDiffTerm p P Q (α i) : ℤ_[p]) := by
      exact_mod_cast hcz
    calc
      (α (i + 1) : ℤ_[p]) * (p : ℤ_[p]) ^ (i + 1) =
          ((p : ℤ_[p]) * (α (i + 1) : ℤ_[p])) * (p : ℤ_[p]) ^ i := by
        rw [pow_succ']
        ring
      _ = ((α i : ℤ_[p]) + (branchDiffTerm p P Q (α i) : ℤ_[p])) * (p : ℤ_[p]) ^ i := by
        rw [hsc]
      _ = (α i : ℤ_[p]) * (p : ℤ_[p]) ^ i +
            (branchDiffTerm p P Q (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i := by
        ring
  have htsum_eq : ∑' i : ℕ, a i = a 0 + (∑' i : ℕ, a i + ∑' i : ℕ, b i) := by
    calc
      ∑' i : ℕ, a i = a 0 + ∑' i : ℕ, a (i + 1) := ha.tsum_eq_zero_add
      _ = a 0 + ∑' i : ℕ, (a i + b i) := by rw [hshift]
      _ = a 0 + (∑' i : ℕ, a i + ∑' i : ℕ, b i) := by rw [ha.tsum_add hb]
  have ha0 : a 0 = (α 0 : ℤ_[p]) := by simp [a]
  rw [ha0] at htsum_eq
  have hcancel : ∑' i : ℕ, a i + 0 = ∑' i : ℕ, a i + ((α 0 : ℤ_[p]) + ∑' i : ℕ, b i) := by
    rw [add_zero]
    exact htsum_eq.trans (by ring)
  have hzero : (α 0 : ℤ_[p]) + ∑' i : ℕ, b i = 0 := (add_left_cancel hcancel).symm
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hzero) |>.symm

private lemma summable_branchTermDvd {p : ℕ} [Fact p.Prime] (P : ℤ[X]) (α : ℕ → ℤ) :
    Summable fun i : ℕ ↦
      if (p : ℤ) ∣ α i then (branchTermDvd P (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i else 0 :=
  summable_ite_int_mul_pow_padicInt (fun x ↦ (p : ℤ) ∣ x) α (fun i ↦ branchTermDvd P (α i))

private lemma summable_branchTermNotDvd {p : ℕ} [Fact p.Prime] (Q : ℤ[X]) (α : ℕ → ℤ) :
    Summable fun i : ℕ ↦
      if ¬ (p : ℤ) ∣ α i then
        (branchTermNotDvd p Q (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i else 0 :=
  summable_ite_int_mul_pow_padicInt (fun x ↦ ¬ (p : ℤ) ∣ x) α
    (fun i ↦ branchTermNotDvd p Q (α i))

/-- $p$-adic correspondence identity in $\mathbb{Z}_p$: for any integer orbit `α : ℕ → ℤ`
satisfying `IsPiecewisePolyStep p P Q (α i) (α (i + 1))` at each step, `-(α 0 : ℤ_[p])`
equals the sum of the `p ∣ α i` and `¬ (p : ℤ) ∣ α i` $p$-adic branch series. -/
theorem padic_correspondence {p : ℕ} [Fact p.Prime] {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1))) :
    -((α 0 : ℤ) : ℤ_[p]) =
      (∑' i : ℕ, if (p : ℤ) ∣ α i then
        ((P.coeff 0 + (P.coeff 1 - 1) * α i +
          ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * α i ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i
      else 0) +
      (∑' i : ℕ, if ¬ (p : ℤ) ∣ α i then
        (((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i +
          ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * α i ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i
      else 0) := by
  have hd := summable_branchTermDvd (p := p) P α
  have hnd := summable_branchTermNotDvd (p := p) Q α
  have hrew :
      (fun i : ℕ ↦ (branchDiffTerm p P Q (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i) =
        fun i : ℕ ↦
          (if (p : ℤ) ∣ α i then (branchTermDvd P (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i else 0) +
          (if ¬ (p : ℤ) ∣ α i then
            (branchTermNotDvd p Q (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i else 0) := by
    refine funext fun i ↦ ?_
    rw [branchDiffTerm_eq_ite p P Q (α i)]
    push_cast
    by_cases hx : (p : ℤ) ∣ α i <;> simp [hx]
  rw [padic_correspondence_branchDiff hstep, hrew, hd.tsum_add hnd]
  rfl

/-- `HasSum` formulation of `padic_correspondence`. -/
theorem hasSum_padic_correspondence {p : ℕ} [Fact p.Prime] {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1))) :
    HasSum
      (fun i : ℕ ↦
        (if (p : ℤ) ∣ α i then
          ((P.coeff 0 + (P.coeff 1 - 1) * α i +
            ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * α i ^ k : ℤ) : ℤ_[p]) *
            (p : ℤ_[p]) ^ i
        else 0) +
        (if ¬ (p : ℤ) ∣ α i then
          (((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i +
            ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * α i ^ k : ℤ) : ℤ_[p]) *
            (p : ℤ_[p]) ^ i
        else 0))
      (-((α 0 : ℤ) : ℤ_[p])) := by
  have hd := summable_branchTermDvd (p := p) P α
  have hnd := summable_branchTermNotDvd (p := p) Q α
  simp only [branchTermDvd, branchTermNotDvd] at hd hnd
  have hsum := (hd.add hnd).hasSum
  rw [hd.tsum_add hnd, ← padic_correspondence hstep] at hsum
  exact hsum

/-- Subtype-indexed version of `padic_correspondence`. -/
theorem padic_correspondence_subtype {p : ℕ} [Fact p.Prime] {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1))) :
    -((α 0 : ℤ) : ℤ_[p]) =
      (∑' i : {i : ℕ // (p : ℤ) ∣ α i},
        ((P.coeff 0 + (P.coeff 1 - 1) * α i.1 +
          ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * α i.1 ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i.1) +
      (∑' i : {i : ℕ // ¬ (p : ℤ) ∣ α i},
        (((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i.1 +
          ∑ k ∈ Q.support.filter (2 ≤ ·),
            (p : ℤ) * Q.coeff k * α i.1 ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i.1) := by
  have h1 :
      (∑' i : {i : ℕ // (p : ℤ) ∣ α i},
        (branchTermDvd P (α i.1) : ℤ_[p]) * (p : ℤ_[p]) ^ i.1) =
        ∑' i : ℕ, if (p : ℤ) ∣ α i then
          (branchTermDvd P (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i else 0 := by
    have hs :
        (∑' i : {i : ℕ // (p : ℤ) ∣ α i},
          (branchTermDvd P (α i.1) : ℤ_[p]) * (p : ℤ_[p]) ^ i.1) =
          ∑' i : ℕ, Set.indicator {i : ℕ | (p : ℤ) ∣ α i}
            (fun i ↦ (branchTermDvd P (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i) i :=
      tsum_subtype {i : ℕ | (p : ℤ) ∣ α i}
        (fun i ↦ (branchTermDvd P (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i)
    rw [hs]
    refine tsum_congr fun i ↦ ?_
    simp [Set.indicator_apply]
  have h2 :
      (∑' i : {i : ℕ // ¬ (p : ℤ) ∣ α i},
        (branchTermNotDvd p Q (α i.1) : ℤ_[p]) * (p : ℤ_[p]) ^ i.1) =
        ∑' i : ℕ, if ¬ (p : ℤ) ∣ α i then
          (branchTermNotDvd p Q (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i else 0 := by
    have hs :
        (∑' i : {i : ℕ // ¬ (p : ℤ) ∣ α i},
          (branchTermNotDvd p Q (α i.1) : ℤ_[p]) * (p : ℤ_[p]) ^ i.1) =
          ∑' i : ℕ, Set.indicator {i : ℕ | ¬ (p : ℤ) ∣ α i}
            (fun i ↦ (branchTermNotDvd p Q (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i) i :=
      tsum_subtype {i : ℕ | ¬ (p : ℤ) ∣ α i}
        (fun i ↦ (branchTermNotDvd p Q (α i) : ℤ_[p]) * (p : ℤ_[p]) ^ i)
    rw [hs]
    refine tsum_congr fun i ↦ ?_
    simp [Set.indicator_apply]
  change -((α 0 : ℤ) : ℤ_[p]) =
    (∑' i : {i : ℕ // (p : ℤ) ∣ α i}, (branchTermDvd P (α i.1) : ℤ_[p]) * (p : ℤ_[p]) ^ i.1) +
    (∑' i : {i : ℕ // ¬ (p : ℤ) ∣ α i},
      (branchTermNotDvd p Q (α i.1) : ℤ_[p]) * (p : ℤ_[p]) ^ i.1)
  rw [h1, h2]
  exact padic_correspondence hstep

/-- Ambient $\mathbb{Q}_p$ version of `padic_correspondence`. -/
theorem padic_correspondence_padic {p : ℕ} [Fact p.Prime] {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1))) :
    -((α 0 : ℤ) : ℚ_[p]) =
      (∑' i : ℕ, if (p : ℤ) ∣ α i then
        ((P.coeff 0 + (P.coeff 1 - 1) * α i +
          ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * α i ^ k : ℤ) : ℚ_[p]) *
          (p : ℚ_[p]) ^ i
      else 0) +
      (∑' i : ℕ, if ¬ (p : ℤ) ∣ α i then
        (((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i +
          ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * α i ^ k : ℤ) : ℚ_[p]) *
          (p : ℚ_[p]) ^ i
      else 0) := by
  have hcast := congrArg (PadicInt.Coe.ringHom (p := p)) (padic_correspondence hstep)
  have hd := summable_branchTermDvd (p := p) P α
  have hnd := summable_branchTermNotDvd (p := p) Q α
  simp only [branchTermDvd, branchTermNotDvd] at hd hnd
  have hcont : Continuous (PadicInt.Coe.ringHom (p := p)) :=
    PadicInt.isOpenEmbedding_coe.continuous
  rw [map_neg, map_add, hd.map_tsum _ hcont, hnd.map_tsum _ hcont] at hcast
  simpa [apply_ite] using hcast

/-- Explicit `Finset.Icc 2 N₁` / `Finset.Icc 2 N₂` form of `padic_correspondence`. -/
theorem padic_correspondence_Icc {p N₁ N₂ : ℕ} [Fact p.Prime] {P Q : ℤ[X]}
    (hP : ∀ k, N₁ < k → P.coeff k = 0) (hQ : ∀ k, N₂ < k → Q.coeff k = 0)
    {α : ℕ → ℤ} (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1))) :
    -((α 0 : ℤ) : ℤ_[p]) =
      (∑' i : ℕ, if (p : ℤ) ∣ α i then
        ((P.coeff 0 + (P.coeff 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * α i ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i
      else 0) +
      (∑' i : ℕ, if ¬ (p : ℤ) ∣ α i then
        (((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * α i ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i
      else 0) := by
  have h := padic_correspondence (p := p) hstep
  have hs1 :
      (fun i : ℕ ↦ if (p : ℤ) ∣ α i then
        ((P.coeff 0 + (P.coeff 1 - 1) * α i +
          ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * α i ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i else 0) =
      fun i : ℕ ↦ if (p : ℤ) ∣ α i then
        ((P.coeff 0 + (P.coeff 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * α i ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i else 0 := by
    refine funext fun i ↦ ?_
    by_cases hx : (p : ℤ) ∣ α i
    · have hb := branchTermDvd_eq_Icc P N₁ hP (α i)
      simp only [branchTermDvd] at hb
      simp [hx, hb]
    · simp [hx]
  have hs2 :
      (fun i : ℕ ↦ if ¬ (p : ℤ) ∣ α i then
        (((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i +
          ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * α i ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i else 0) =
      fun i : ℕ ↦ if ¬ (p : ℤ) ∣ α i then
        (((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * α i ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i else 0 := by
    refine funext fun i ↦ ?_
    by_cases hx : (p : ℤ) ∣ α i
    · simp [hx]
    · have hb := branchTermNotDvd_eq_Icc p Q N₂ hQ (α i)
      simp only [branchTermNotDvd] at hb
      simp [hx, hb]
  rw [← hs1, ← hs2]
  exact h

/-- Specialization of `padic_correspondence` to iterates of `piecewisePolyIntMap` when
`(p : ℤ) ∣ P.coeff 0`. -/
theorem padic_correspondence_piecewisePolyIntMap {p : ℕ} [Fact p.Prime] {P : ℤ[X]}
    (hp0 : (p : ℤ) ∣ P.coeff 0) (Q : ℤ[X]) (n : ℤ) :
    -(n : ℤ_[p]) =
      (∑' i : ℕ, if (p : ℤ) ∣ (piecewisePolyIntMap p P Q)^[i] n then
        ((P.coeff 0 + (P.coeff 1 - 1) * (piecewisePolyIntMap p P Q)^[i] n +
          ∑ k ∈ P.support.filter (2 ≤ ·),
            P.coeff k * ((piecewisePolyIntMap p P Q)^[i] n) ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i
      else 0) +
      (∑' i : ℕ, if ¬ (p : ℤ) ∣ (piecewisePolyIntMap p P Q)^[i] n then
        (((p : ℤ) * Q.coeff 0 +
          ((p : ℤ) * Q.coeff 1 - 1) * (piecewisePolyIntMap p P Q)^[i] n +
          ∑ k ∈ Q.support.filter (2 ≤ ·),
            (p : ℤ) * Q.coeff k * ((piecewisePolyIntMap p P Q)^[i] n) ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i
      else 0) := by
  have hpPos : 0 < p := (Fact.out : p.Prime).pos
  have hstep : ∀ i : ℕ, IsPiecewisePolyStep p P Q
      ((piecewisePolyIntMap p P Q)^[i] n) ((piecewisePolyIntMap p P Q)^[i + 1] n) :=
    fun i ↦ by
      rw [Function.iterate_succ_apply']
      exact isPiecewisePolyStep_piecewisePolyIntMap hpPos hp0 Q _
  simpa using padic_correspondence (p := p) (P := P) (Q := Q) hstep

/-- Explicit coefficient-sequence and rational `piecewisePolyMap` form of the $p$-adic
correspondence identity for `1 ≤ p`, `1 ≤ N₁`, and `1 ≤ N₂`. -/
theorem padic_correspondence_of_coeff {p N₁ N₂ : ℕ} [Fact p.Prime] (hp : 1 ≤ p)
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (a b : ℕ → ℤ) {α : ℕ → ℤ}
    (hstep : ∀ i, ((α (i + 1) : ℤ) : ℚ) =
      piecewisePolyMap p
        (∑ k ∈ Finset.range (N₁ + 1), C (a k) * X ^ k)
        (∑ k ∈ Finset.range (N₂ + 1), C (b k) * X ^ k) (α i)) :
    -((α 0 : ℤ) : ℤ_[p]) =
      (∑' i : ℕ, if (p : ℤ) ∣ α i then
        ((a 0 + (a 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₁, a k * α i ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i
      else 0) +
      (∑' i : ℕ, if ¬ (p : ℤ) ∣ α i then
        (((p : ℤ) * b 0 + ((p : ℤ) * b 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * b k * α i ^ k : ℤ) : ℤ_[p]) *
          (p : ℤ_[p]) ^ i
      else 0) := by
  let P : ℤ[X] := ∑ k ∈ Finset.range (N₁ + 1), C (a k) * X ^ k
  let Q : ℤ[X] := ∑ k ∈ Finset.range (N₂ + 1), C (b k) * X ^ k
  have hP : ∀ k, N₁ < k → P.coeff k = 0 := fun k hk ↦ by
    simp [P, show ¬ k < N₁ + 1 by omega]
  have hQ : ∀ k, N₂ < k → Q.coeff k = 0 := fun k hk ↦ by
    simp [Q, show ¬ k < N₂ + 1 by omega]
  have hst : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)) := fun i ↦
    (isPiecewisePolyStep_iff_cast_eq hp P Q (α i) (α (i + 1))).mpr (hstep i)
  have hcorr := padic_correspondence_Icc (p := p) hP hQ hst
  have hP0 : P.coeff 0 = a 0 := by simp [P]
  have hP1 : P.coeff 1 = a 1 := by simp [P, show 1 < N₁ + 1 by omega]
  have hQ0 : Q.coeff 0 = b 0 := by simp [Q]
  have hQ1 : Q.coeff 1 = b 1 := by simp [Q, show 1 < N₂ + 1 by omega]
  have hPs : ∀ x : ℤ,
      ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * x ^ k = ∑ k ∈ Finset.Icc 2 N₁, a k * x ^ k :=
    fun x ↦ Finset.sum_congr rfl fun k hk ↦ by
      have hkN : k < N₁ + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2
      simp [P, hkN]
  have hQs : ∀ x : ℤ,
      ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * x ^ k =
        ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * b k * x ^ k :=
    fun x ↦ Finset.sum_congr rfl fun k hk ↦ by
      have hkN : k < N₂ + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2
      simp [Q, hkN]
  simpa only [hP0, hP1, hQ0, hQ1, hPs, hQs] using hcorr

end PadicCorrespondence

end Papers.arxiv_2103_12251
