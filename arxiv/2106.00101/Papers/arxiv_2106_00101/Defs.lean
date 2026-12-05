module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachid Bellaama, Benharrat Belaïdi, "Lower
   Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear
   Differential-Difference Equations", arXiv:2106.00101, https://arxiv.org/abs/2106.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Linear Differential-Difference and Difference Equations on the Complex Plane

Foundational definitions and algebraic/meromorphic infrastructure for the linear
differential-difference and pure linear difference equations studied by Bellaama and Belaïdi
(`main.tex`, `arXiv:2106.00101v1`), modeled directly on complex
functions `ℂ → ℂ`, `iteratedDeriv`, `Meromorphic`, and the codiscrete filter `Filter.codiscrete ℂ`.

1. **Linear differential-difference operator** (`linDiffDiffEval`):
   represents the left-hand side $\sum_{i=0}^{n} \sum_{j=0}^{m} A_{ij}(z) f^{(j)}(z + c_i)$ of
   Equations `(1.2)` and `(1.3)`, together with linearity, codiscrete congruence, and meromorphy
   (`meromorphic_linDiffDiffEval`).
2. **Meromorphic solution predicates** (`IsMeroDiffDiffSolution`, `IsMeroDiffSolution`):
   require `Meromorphic f` together with equality `=ᶠ[codiscrete ℂ]` against the right-hand side
   (so poles on discrete sets do not introduce spurious pointwise discrepancies), with direct
   constructors from pointwise equalities (`of_forall`, `of_differentiable_forall`) and vector-space
   closure laws.
3. **Pure linear difference equation bridge** (`linDiffEval`, `extendShiftsZero`,
   `injective_extendShiftsZero`, `linDiffEval_eq_linDiffDiffEval`,
   `isMeroDiffSolution_iff_isMeroDiffDiffSolution`):
   represents Equation `(1.1)` with coefficients `A : Fin (n + 2) → ℂ → ℂ` (accommodating both
   LHS indices $0, \dots, n$ and RHS index $n + 1$) and identifies it with the $m = 0$
   specialization of `linDiffDiffEval` under shift extension `c ↦ Fin.cons 0 c`.
4. **Algebraic isolation identity `(3.1)`** (`eq_neg_coeff_of_linDiffDiffEval_eq`,
   `norm_coeff_le_of_linDiffDiffEval_eq`,
   `eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffDiffSolution`):
   isolates $-A_{l0}(z)$ as a uniform sum over `Finset.univ.erase (l, 0)` of logarithmic
   derivative and shift-quotient factors minus $F(z) / f(z + c_l)$, both pointwise and along
   `Filter.codiscrete ℂ` for any meromorphic solution not codiscretely zero.

## Main declarations

All declarations live in `namespace Papers.arxiv_2106_00101`:

* `linDiffDiffEval`, `linDiffDiffEval_def`, `linDiffDiffEval_apply`, `linDiffDiffEval_zero`,
  `linDiffDiffEval_fun_zero`, `linDiffDiffEval_neg`, `linDiffDiffEval_smul`,
  `linDiffDiffEval_add_of_contDiffAt`, `linDiffDiffEval_add`,
  `linDiffDiffEval_add_of_differentiable`, `linDiffDiffEval_add_codiscrete`, `linDiffDiffEval_sub`,
  `linDiffDiffEval_sub_of_differentiable`, `linDiffDiffEval_sub_codiscrete`,
  `linDiffDiffEval_congr_codiscrete`, `meromorphic_linDiffDiffEval`
* `IsMeroDiffDiffSolution`, `isMeroDiffDiffSolution_def`, `isMeroDiffDiffSolution_iff`,
  `IsMeroDiffDiffSolution.meromorphic`, `IsMeroDiffDiffSolution.eventuallyEq`,
  `IsMeroDiffDiffSolution.of_forall`, `IsMeroDiffDiffSolution.of_differentiable_forall`,
  `IsMeroDiffDiffSolution.congr_codiscrete`, `IsMeroDiffDiffSolution.zero`,
  `IsMeroDiffDiffSolution.neg`, `IsMeroDiffDiffSolution.smul`, `IsMeroDiffDiffSolution.add`,
  `IsMeroDiffDiffSolution.sub`
* `linDiffEval`, `linDiffEval_def`, `linDiffEval_apply`, `linDiffEval_zero`,
  `linDiffEval_fun_zero`, `linDiffEval_neg`, `linDiffEval_smul`, `linDiffEval_add`,
  `linDiffEval_sub`, `linDiffEval_congr_codiscrete`, `meromorphic_linDiffEval`
* `IsMeroDiffSolution`, `isMeroDiffSolution_def`, `isMeroDiffSolution_iff`,
  `IsMeroDiffSolution.meromorphic`, `IsMeroDiffSolution.eventuallyEq`,
  `IsMeroDiffSolution.of_forall`, `IsMeroDiffSolution.of_differentiable_forall`,
  `IsMeroDiffSolution.congr_codiscrete`
* `extendShiftsZero`, `extendShiftsZero_def`, `extendShiftsZero_apply`, `extendShiftsZero_zero`,
  `extendShiftsZero_succ`, `injective_extendShiftsZero`, `linDiffEval_eq_linDiffDiffEval`,
  `isMeroDiffSolution_iff_isMeroDiffDiffSolution`
* `eventually_codiscrete_comp_add`, `eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero`,
  `eq_neg_coeff_of_linDiffDiffEval_eq`, `norm_coeff_le_of_linDiffDiffEval_eq`,
  `eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffDiffSolution`,
  `eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffDiffSolution_zero`,
  `eq_neg_coeff_of_linDiffEval_eq`, `eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffSolution`,
  `eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffSolution_zero`

## Source correspondence

* `main.tex`:
  - Eq. `(1.1)` (lines 97–101): `linDiffEval`, `IsMeroDiffSolution`, `extendShiftsZero`,
    `injective_extendShiftsZero`, `linDiffEval_eq_linDiffDiffEval`,
    `isMeroDiffSolution_iff_isMeroDiffDiffSolution`
  - Eq. `(1.2)` (line 187): `IsMeroDiffDiffSolution n m A c 0 f`
  - Eq. `(1.3)` (line 241): `linDiffDiffEval`, `IsMeroDiffDiffSolution`
  - Eq. `(3.1)` (lines 427–435) and Eq. `(3.2)` (lines 438–450):
    `eq_neg_coeff_of_linDiffDiffEval_eq`, `norm_coeff_le_of_linDiffDiffEval_eq`,
    `eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffDiffSolution`

## Formalization Notes

None (the abstract mentions non-zero distinct shifts $c_i$, while Eq. `(1.1)` and Examples
`4.1` and `4.3` also include the unshifted term $c_0 = 0$; `linDiffDiffEval` and
`IsMeroDiffDiffSolution` permit arbitrary `c : Fin (n + 1) → ℂ`, while `extendShiftsZero` embeds
Eq. `(1.1)` with `c 0 = 0`).
-/

public section

namespace Papers.arxiv_2106_00101

open Filter Set Topology

/-! ### Section 1: Linear Differential-Difference Operator and Solution Predicate -/

section DiffDiffOperator

/-- Evaluation of the linear differential-difference operator
$\sum_{i=0}^{n} \sum_{j=0}^{m} A_{ij}(z) f^{(j)}(z + c_i)$ at `z : ℂ`. -/
noncomputable def linDiffDiffEval (n m : ℕ)
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    A i j z * iteratedDeriv (j : ℕ) f (z + c i)

/-- Function-level unfolding of `linDiffDiffEval`. -/
theorem linDiffDiffEval_def (n m : ℕ)
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ) (f : ℂ → ℂ) :
    linDiffDiffEval n m A c f = fun z ↦
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        A i j z * iteratedDeriv (j : ℕ) f (z + c i) := by rfl

/-- Pointwise evaluation formula for `linDiffDiffEval`. -/
@[simp, grind =]
theorem linDiffDiffEval_apply (n m : ℕ)
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    linDiffDiffEval n m A c f z =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        A i j z * iteratedDeriv (j : ℕ) f (z + c i) := by rfl

/-- Applying `linDiffDiffEval` to `0` yields `0`. -/
theorem linDiffDiffEval_zero (n m : ℕ)
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ) (z : ℂ) :
    linDiffDiffEval n m A c 0 z = 0 := by
  simp [linDiffDiffEval_apply]

/-- Applying `linDiffDiffEval` to `fun _ ↦ 0` yields `0`. -/
theorem linDiffDiffEval_fun_zero (n m : ℕ)
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ) (z : ℂ) :
    linDiffDiffEval n m A c (fun _ ↦ 0) z = 0 := by
  simp [linDiffDiffEval_apply]

/-- Negation commutes with `linDiffDiffEval`. -/
theorem linDiffDiffEval_neg (n m : ℕ)
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    linDiffDiffEval n m A c (-f) z = -linDiffDiffEval n m A c f z := by
  simp [linDiffDiffEval_apply, Finset.sum_neg_distrib]

/-- Scalar multiplication by `α : ℂ` commutes with `linDiffDiffEval`. -/
theorem linDiffDiffEval_smul (n m : ℕ)
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    (α : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    linDiffDiffEval n m A c (α • f) z = α * linDiffDiffEval n m A c f z := by
  simp only [linDiffDiffEval_apply, iteratedDeriv_const_smul_field, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Pointwise additivity of `linDiffDiffEval` at `z` when `f` and `g` are `C^m` at every shifted
point `z + c i`. -/
theorem linDiffDiffEval_add_of_contDiffAt {n m : ℕ}
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) {c : Fin (n + 1) → ℂ}
    {f g : ℂ → ℂ} {z : ℂ}
    (hf : ∀ i : Fin (n + 1), ContDiffAt ℂ m f (z + c i))
    (hg : ∀ i : Fin (n + 1), ContDiffAt ℂ m g (z + c i)) :
    linDiffDiffEval n m A c (f + g) z =
      linDiffDiffEval n m A c f z + linDiffDiffEval n m A c g z := by
  simp only [linDiffDiffEval_apply]
  have hsum : ∀ i : Fin (n + 1),
      (∑ j : Fin (m + 1), A i j z * iteratedDeriv (j : ℕ) (f + g) (z + c i)) =
        (∑ j : Fin (m + 1), A i j z * iteratedDeriv (j : ℕ) f (z + c i)) +
          ∑ j : Fin (m + 1), A i j z * iteratedDeriv (j : ℕ) g (z + c i) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ((j : ℕ) : WithTop ℕ∞) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    rw [iteratedDeriv_add ((hf i).of_le hj) ((hg i).of_le hj), mul_add]
  simp_rw [hsum, Finset.sum_add_distrib]

/-- Pointwise additivity of `linDiffDiffEval` at `z` when `f` and `g` are analytic at every
shifted point `z + c i`. -/
theorem linDiffDiffEval_add {n m : ℕ}
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) {c : Fin (n + 1) → ℂ}
    {f g : ℂ → ℂ} {z : ℂ}
    (hf : ∀ i : Fin (n + 1), AnalyticAt ℂ f (z + c i))
    (hg : ∀ i : Fin (n + 1), AnalyticAt ℂ g (z + c i)) :
    linDiffDiffEval n m A c (f + g) z =
      linDiffDiffEval n m A c f z + linDiffDiffEval n m A c g z :=
  linDiffDiffEval_add_of_contDiffAt A
    (fun i ↦ (hf i).contDiffAt) (fun i ↦ (hg i).contDiffAt)

/-- Pointwise additivity of `linDiffDiffEval` on entire functions `f, g : ℂ → ℂ`. -/
theorem linDiffDiffEval_add_of_differentiable {n m : ℕ}
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (z : ℂ) :
    linDiffDiffEval n m A c (f + g) z =
      linDiffDiffEval n m A c f z + linDiffDiffEval n m A c g z :=
  linDiffDiffEval_add A (fun i ↦ hf.analyticAt (z + c i)) (fun i ↦ hg.analyticAt (z + c i))

/-- Pointwise subtractivity of `linDiffDiffEval` at `z` when `f` and `g` are analytic at every
shifted point `z + c i`. -/
theorem linDiffDiffEval_sub {n m : ℕ}
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) {c : Fin (n + 1) → ℂ}
    {f g : ℂ → ℂ} {z : ℂ}
    (hf : ∀ i : Fin (n + 1), AnalyticAt ℂ f (z + c i))
    (hg : ∀ i : Fin (n + 1), AnalyticAt ℂ g (z + c i)) :
    linDiffDiffEval n m A c (f - g) z =
      linDiffDiffEval n m A c f z - linDiffDiffEval n m A c g z := by
  rw [sub_eq_add_neg, linDiffDiffEval_add A hf (fun i ↦ (hg i).neg), linDiffDiffEval_neg,
    sub_eq_add_neg]

/-- Pointwise subtractivity of `linDiffDiffEval` on entire functions `f, g : ℂ → ℂ`. -/
theorem linDiffDiffEval_sub_of_differentiable {n m : ℕ}
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (z : ℂ) :
    linDiffDiffEval n m A c (f - g) z =
      linDiffDiffEval n m A c f z - linDiffDiffEval n m A c g z :=
  linDiffDiffEval_sub A (fun i ↦ hf.analyticAt (z + c i)) (fun i ↦ hg.analyticAt (z + c i))

/-- Translating a codiscretely holding predicate `P` on `ℂ` by a constant shift `w : ℂ` still
holds along `Filter.codiscrete ℂ`. -/
theorem eventually_codiscrete_comp_add {P : ℂ → Prop} (w : ℂ)
    (h : ∀ᶠ u in codiscrete ℂ, P u) : ∀ᶠ z in codiscrete ℂ, P (z + w) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmem : ∀ᶠ u in 𝓝[≠] (z + w), P u := h (z + w)
  change ∀ᶠ u in 𝓝[≠] z, P (u + w)
  rw [eventually_nhdsWithin_iff] at hmem ⊢
  filter_upwards [(continuousAt_id.add continuousAt_const).preimage_mem_nhds hmem] with u hu hne
  exact hu (by simpa using hne)

/-- Additivity of `linDiffDiffEval` along `Filter.codiscrete ℂ` for meromorphic functions. -/
theorem linDiffDiffEval_add_codiscrete {n m : ℕ}
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) :
    linDiffDiffEval n m A c (f + g) =ᶠ[codiscrete ℂ]
      fun z ↦ linDiffDiffEval n m A c f z + linDiffDiffEval n m A c g z := by
  have hf_an : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w :=
    hf.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hg_an : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ g w :=
    hg.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hfg_an : ∀ᶠ z in codiscrete ℂ,
      ∀ i : Fin (n + 1), AnalyticAt ℂ f (z + c i) ∧ AnalyticAt ℂ g (z + c i) :=
    eventually_all.mpr fun i ↦
      (eventually_codiscrete_comp_add (c i) hf_an).and
        (eventually_codiscrete_comp_add (c i) hg_an)
  filter_upwards [hfg_an] with z hz
  exact linDiffDiffEval_add A (fun i ↦ (hz i).1) (fun i ↦ (hz i).2)

/-- Subtractivity of `linDiffDiffEval` along `Filter.codiscrete ℂ` for meromorphic functions. -/
theorem linDiffDiffEval_sub_codiscrete {n m : ℕ}
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) :
    linDiffDiffEval n m A c (f - g) =ᶠ[codiscrete ℂ]
      fun z ↦ linDiffDiffEval n m A c f z - linDiffDiffEval n m A c g z := by
  have hadd := linDiffDiffEval_add_codiscrete A c hf hg.neg
  filter_upwards [hadd] with z hz
  rw [sub_eq_add_neg, hz, linDiffDiffEval_neg, sub_eq_add_neg]

private lemma eventually_nhds_eventuallyEq_of_codiscrete {f g : ℂ → ℂ}
    (h : f =ᶠ[codiscrete ℂ] g) : ∀ᶠ w in codiscrete ℂ, f =ᶠ[𝓝 w] g := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro x
  have hx : ∀ᶠ y in 𝓝[≠] x, f y = g y := mem_codiscrete_iff_forall_mem_nhdsNE.mp h x
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hx
  obtain ⟨U, hU_eq, hU_open, hxU⟩ := hx
  change ∀ᶠ y in 𝓝[≠] x, f =ᶠ[𝓝 y] g
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff]
  refine ⟨U, fun y hy hyx ↦ ?_, hU_open, hxU⟩
  refine eventually_nhds_iff.mpr ⟨U \ {x}, fun w hw ↦ hU_eq w hw.1 hw.2,
    hU_open.sdiff isClosed_singleton, ⟨hy, hyx⟩⟩

/-- Congruence of `linDiffDiffEval` under codiscrete equality on `ℂ`. -/
theorem linDiffDiffEval_congr_codiscrete {n m : ℕ}
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    linDiffDiffEval n m A c f =ᶠ[codiscrete ℂ] linDiffDiffEval n m A c g := by
  have hloc : ∀ᶠ z in codiscrete ℂ, ∀ i : Fin (n + 1), f =ᶠ[𝓝 (z + c i)] g :=
    eventually_all.mpr fun i ↦
      eventually_codiscrete_comp_add (c i) (eventually_nhds_eventuallyEq_of_codiscrete h)
  filter_upwards [hloc] with z hz
  simp only [linDiffDiffEval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hz i).iteratedDeriv (j : ℕ) |>.eq_of_nhds]

/-- Applying `linDiffDiffEval` to a meromorphic function with meromorphic coefficients produces a
meromorphic function. -/
theorem meromorphic_linDiffDiffEval {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} (hA : ∀ i j, Meromorphic (A i j))
    {c : Fin (n + 1) → ℂ} {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (linDiffDiffEval n m A c f) := by
  rw [linDiffDiffEval_def]
  refine Meromorphic.fun_sum fun i _ ↦ Meromorphic.fun_sum fun j _ ↦ ?_
  have hderiv : Meromorphic (iteratedDeriv (j : ℕ) f) := by
    rw [iteratedDeriv_eq_iterate]
    exact hf.iterated_deriv
  exact (hA i j).fun_mul (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hderiv)

/-- A meromorphic function `f : ℂ → ℂ` is a meromorphic solution to the linear
differential-difference equation with coefficients `A`, shifts `c`, and right-hand side `F`
(homogeneous when `F = 0`) if `f` is meromorphic and `linDiffDiffEval n m A c f` agrees with `F`
along `Filter.codiscrete ℂ`. -/
def IsMeroDiffDiffSolution (n m : ℕ)
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    (F f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ linDiffDiffEval n m A c f =ᶠ[codiscrete ℂ] F

/-- Definitional unfolding of `IsMeroDiffDiffSolution`. -/
theorem isMeroDiffDiffSolution_def (n m : ℕ)
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
    (F f : ℂ → ℂ) :
    IsMeroDiffDiffSolution n m A c F f ↔
      Meromorphic f ∧ linDiffDiffEval n m A c f =ᶠ[codiscrete ℂ] F := Iff.rfl

/-- Simplifier characterization of `IsMeroDiffDiffSolution`. -/
@[simp, grind =]
theorem isMeroDiffDiffSolution_iff {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ}
    {F f : ℂ → ℂ} :
    IsMeroDiffDiffSolution n m A c F f ↔
      Meromorphic f ∧ linDiffDiffEval n m A c f =ᶠ[codiscrete ℂ] F := Iff.rfl

/-- Extract meromorphy from `IsMeroDiffDiffSolution`. -/
theorem IsMeroDiffDiffSolution.meromorphic {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    (h : IsMeroDiffDiffSolution n m A c F f) : Meromorphic f := h.1

/-- Extract the codiscrete equation identity from `IsMeroDiffDiffSolution`. -/
theorem IsMeroDiffDiffSolution.eventuallyEq {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    (h : IsMeroDiffDiffSolution n m A c F f) :
    linDiffDiffEval n m A c f =ᶠ[codiscrete ℂ] F := h.2

/-- Construct `IsMeroDiffDiffSolution` from meromorphy and a pointwise equation on `ℂ`. -/
theorem IsMeroDiffDiffSolution.of_forall {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    (hf : Meromorphic f) (heq : ∀ z, linDiffDiffEval n m A c f z = F z) :
    IsMeroDiffDiffSolution n m A c F f :=
  ⟨hf, Eventually.of_forall heq⟩

/-- Construct `IsMeroDiffDiffSolution` for an entire function `f` satisfying the equation
pointwise on `ℂ`. -/
theorem IsMeroDiffDiffSolution.of_differentiable_forall {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (heq : ∀ z, linDiffDiffEval n m A c f z = F z) :
    IsMeroDiffDiffSolution n m A c F f :=
  ⟨fun z ↦ (hf.analyticAt z).meromorphicAt, Eventually.of_forall heq⟩

/-- Invariance of `IsMeroDiffDiffSolution` under codiscrete equality of `f`. -/
theorem IsMeroDiffDiffSolution.congr_codiscrete {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f g : ℂ → ℂ}
    (hf : IsMeroDiffDiffSolution n m A c F f) (hfg : f =ᶠ[codiscrete ℂ] g) :
    IsMeroDiffDiffSolution n m A c F g :=
  ⟨hf.1.congr_codiscrete hfg,
    (linDiffDiffEval_congr_codiscrete A c hfg).symm.trans hf.2⟩

/-- The zero function solves the homogeneous linear differential-difference equation. -/
theorem IsMeroDiffDiffSolution.zero (n m : ℕ)
    (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ) :
    IsMeroDiffDiffSolution n m A c 0 0 :=
  ⟨Meromorphic.const (0 : ℂ), Eventually.of_forall fun z ↦ linDiffDiffEval_zero n m A c z⟩

/-- Negating a solution negates the right-hand side. -/
theorem IsMeroDiffDiffSolution.neg {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    (hf : IsMeroDiffDiffSolution n m A c F f) :
    IsMeroDiffDiffSolution n m A c (-F) (-f) := by
  refine ⟨hf.1.neg, ?_⟩
  filter_upwards [hf.2] with z hz
  rw [linDiffDiffEval_neg, hz, Pi.neg_apply]

/-- Scaling a solution by `α : ℂ` scales the right-hand side by `α`. -/
theorem IsMeroDiffDiffSolution.smul {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    (α : ℂ) (hf : IsMeroDiffDiffSolution n m A c F f) :
    IsMeroDiffDiffSolution n m A c (α • F) (α • f) := by
  refine ⟨hf.1.const_smul α, ?_⟩
  filter_upwards [hf.2] with z hz
  rw [linDiffDiffEval_smul, hz, Pi.smul_apply, smul_eq_mul]

/-- Superposition principle: the sum of two meromorphic solutions solves the equation with summed
right-hand sides. -/
theorem IsMeroDiffDiffSolution.add {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ}
    {F₁ F₂ f₁ f₂ : ℂ → ℂ}
    (h₁ : IsMeroDiffDiffSolution n m A c F₁ f₁)
    (h₂ : IsMeroDiffDiffSolution n m A c F₂ f₂) :
    IsMeroDiffDiffSolution n m A c (F₁ + F₂) (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  filter_upwards [linDiffDiffEval_add_codiscrete A c h₁.1 h₂.1, h₁.2, h₂.2] with z hadd hz1 hz2
  rw [hadd, hz1, hz2, Pi.add_apply]

/-- The difference of two meromorphic solutions solves the equation with subtracted right-hand
sides. -/
theorem IsMeroDiffDiffSolution.sub {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ}
    {F₁ F₂ f₁ f₂ : ℂ → ℂ}
    (h₁ : IsMeroDiffDiffSolution n m A c F₁ f₁)
    (h₂ : IsMeroDiffDiffSolution n m A c F₂ f₂) :
    IsMeroDiffDiffSolution n m A c (F₁ - F₂) (f₁ - f₂) := by
  refine ⟨h₁.1.sub h₂.1, ?_⟩
  filter_upwards [linDiffDiffEval_sub_codiscrete A c h₁.1 h₂.1, h₁.2, h₂.2] with z hsub hz1 hz2
  rw [hsub, hz1, hz2, Pi.sub_apply]

end DiffDiffOperator

/-! ### Section 2: Pure Linear Difference Equation `(1.1)` and Bridge to `m = 0` -/

section DiffOperator

/-- Evaluation of the pure linear difference expression
$A_n(z) f(z + c_n) + \cdots + A_1(z) f(z + c_1) + A_0(z) f(z)$ at `z : ℂ`. -/
noncomputable def linDiffEval (n : ℕ) (A : Fin (n + 1) → ℂ → ℂ) (c : Fin n → ℂ)
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  A 0 z * f z + ∑ i : Fin n, A i.succ z * f (z + c i)

/-- Function-level unfolding of `linDiffEval`. -/
theorem linDiffEval_def (n : ℕ) (A : Fin (n + 1) → ℂ → ℂ) (c : Fin n → ℂ) (f : ℂ → ℂ) :
    linDiffEval n A c f = fun z ↦
      A 0 z * f z + ∑ i : Fin n, A i.succ z * f (z + c i) := by rfl

/-- Pointwise evaluation formula for `linDiffEval`. -/
@[simp, grind =]
theorem linDiffEval_apply (n : ℕ) (A : Fin (n + 1) → ℂ → ℂ) (c : Fin n → ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    linDiffEval n A c f z = A 0 z * f z + ∑ i : Fin n, A i.succ z * f (z + c i) := by rfl

/-- Applying `linDiffEval` to `0` yields `0`. -/
theorem linDiffEval_zero (n : ℕ) (A : Fin (n + 1) → ℂ → ℂ) (c : Fin n → ℂ) (z : ℂ) :
    linDiffEval n A c 0 z = 0 := by
  simp [linDiffEval_apply]

/-- Applying `linDiffEval` to `fun _ ↦ 0` yields `0`. -/
theorem linDiffEval_fun_zero (n : ℕ) (A : Fin (n + 1) → ℂ → ℂ) (c : Fin n → ℂ) (z : ℂ) :
    linDiffEval n A c (fun _ ↦ 0) z = 0 := by
  simp [linDiffEval_apply]

/-- Negation commutes with `linDiffEval`. -/
theorem linDiffEval_neg (n : ℕ) (A : Fin (n + 1) → ℂ → ℂ) (c : Fin n → ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    linDiffEval n A c (-f) z = -linDiffEval n A c f z := by
  simp only [linDiffEval_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Scalar multiplication by `α : ℂ` commutes with `linDiffEval`. -/
theorem linDiffEval_smul (n : ℕ) (A : Fin (n + 1) → ℂ → ℂ) (c : Fin n → ℂ)
    (α : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    linDiffEval n A c (α • f) z = α * linDiffEval n A c f z := by
  simp only [linDiffEval_apply, Pi.smul_def, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Pointwise additivity of `linDiffEval`. -/
theorem linDiffEval_add (n : ℕ) (A : Fin (n + 1) → ℂ → ℂ) (c : Fin n → ℂ)
    (f g : ℂ → ℂ) (z : ℂ) :
    linDiffEval n A c (f + g) z = linDiffEval n A c f z + linDiffEval n A c g z := by
  simp only [linDiffEval_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Pointwise subtractivity of `linDiffEval`. -/
theorem linDiffEval_sub (n : ℕ) (A : Fin (n + 1) → ℂ → ℂ) (c : Fin n → ℂ)
    (f g : ℂ → ℂ) (z : ℂ) :
    linDiffEval n A c (f - g) z = linDiffEval n A c f z - linDiffEval n A c g z := by
  rw [sub_eq_add_neg, linDiffEval_add, linDiffEval_neg, sub_eq_add_neg]

/-- Congruence of `linDiffEval` under codiscrete equality on `ℂ`. -/
theorem linDiffEval_congr_codiscrete {n : ℕ} (A : Fin (n + 1) → ℂ → ℂ) (c : Fin n → ℂ)
    {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    linDiffEval n A c f =ᶠ[codiscrete ℂ] linDiffEval n A c g := by
  have hshifts : ∀ᶠ z in codiscrete ℂ, ∀ i : Fin n, f (z + c i) = g (z + c i) :=
    eventually_all.mpr fun i ↦ eventually_codiscrete_comp_add (c i) h
  filter_upwards [h, hshifts] with z hz hzi
  simp only [linDiffEval_apply, hz]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hzi i]

/-- Applying `linDiffEval` to a meromorphic function with meromorphic coefficients produces a
meromorphic function. -/
theorem meromorphic_linDiffEval {n : ℕ}
    {A : Fin (n + 1) → ℂ → ℂ} (hA : ∀ i, Meromorphic (A i))
    {c : Fin n → ℂ} {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (linDiffEval n A c f) := by
  rw [linDiffEval_def]
  refine ((hA 0).fun_mul hf).fun_add (Meromorphic.fun_sum fun i _ ↦ ?_)
  exact (hA i.succ).fun_mul (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf)

/-- A meromorphic function `f : ℂ → ℂ` solves the pure linear difference equation with
coefficients `A : Fin (n + 2) → ℂ → ℂ` (where `A 0, ..., A n` are the left-hand coefficients and
`A (Fin.last (n + 1))` is the right-hand side) and shifts `c : Fin n → ℂ` if `f` is meromorphic
and `linDiffEval n (fun i ↦ A i.castSucc) c f` agrees with `A (Fin.last (n + 1))` along
`Filter.codiscrete ℂ`. -/
def IsMeroDiffSolution (n : ℕ) (A : Fin (n + 2) → ℂ → ℂ) (c : Fin n → ℂ)
    (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧
    linDiffEval n (fun i ↦ A i.castSucc) c f =ᶠ[codiscrete ℂ] A (Fin.last (n + 1))

/-- Definitional unfolding of `IsMeroDiffSolution`. -/
theorem isMeroDiffSolution_def (n : ℕ) (A : Fin (n + 2) → ℂ → ℂ) (c : Fin n → ℂ)
    (f : ℂ → ℂ) :
    IsMeroDiffSolution n A c f ↔
      Meromorphic f ∧
        linDiffEval n (fun i ↦ A i.castSucc) c f =ᶠ[codiscrete ℂ] A (Fin.last (n + 1)) :=
  Iff.rfl

/-- Simplifier characterization of `IsMeroDiffSolution`. -/
@[simp, grind =]
theorem isMeroDiffSolution_iff {n : ℕ} {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ}
    {f : ℂ → ℂ} :
    IsMeroDiffSolution n A c f ↔
      Meromorphic f ∧
        linDiffEval n (fun i ↦ A i.castSucc) c f =ᶠ[codiscrete ℂ] A (Fin.last (n + 1)) :=
  Iff.rfl

/-- Extract meromorphy from `IsMeroDiffSolution`. -/
theorem IsMeroDiffSolution.meromorphic {n : ℕ} {A : Fin (n + 2) → ℂ → ℂ}
    {c : Fin n → ℂ} {f : ℂ → ℂ} (h : IsMeroDiffSolution n A c f) :
    Meromorphic f := h.1

/-- Extract the codiscrete equation identity from `IsMeroDiffSolution`. -/
theorem IsMeroDiffSolution.eventuallyEq {n : ℕ} {A : Fin (n + 2) → ℂ → ℂ}
    {c : Fin n → ℂ} {f : ℂ → ℂ} (h : IsMeroDiffSolution n A c f) :
    linDiffEval n (fun i ↦ A i.castSucc) c f =ᶠ[codiscrete ℂ] A (Fin.last (n + 1)) := h.2

/-- Construct `IsMeroDiffSolution` from meromorphy and a pointwise identity on `ℂ`. -/
theorem IsMeroDiffSolution.of_forall {n : ℕ} {A : Fin (n + 2) → ℂ → ℂ}
    {c : Fin n → ℂ} {f : ℂ → ℂ} (hf : Meromorphic f)
    (heq : ∀ z, linDiffEval n (fun i ↦ A i.castSucc) c f z = A (Fin.last (n + 1)) z) :
    IsMeroDiffSolution n A c f :=
  ⟨hf, Eventually.of_forall heq⟩

/-- Construct `IsMeroDiffSolution` for an entire function `f` satisfying the pure linear difference
equation pointwise on `ℂ`. -/
theorem IsMeroDiffSolution.of_differentiable_forall {n : ℕ} {A : Fin (n + 2) → ℂ → ℂ}
    {c : Fin n → ℂ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (heq : ∀ z, linDiffEval n (fun i ↦ A i.castSucc) c f z = A (Fin.last (n + 1)) z) :
    IsMeroDiffSolution n A c f :=
  ⟨fun z ↦ (hf.analyticAt z).meromorphicAt, Eventually.of_forall heq⟩

/-- Invariance of `IsMeroDiffSolution` under codiscrete equality of `f`. -/
theorem IsMeroDiffSolution.congr_codiscrete {n : ℕ} {A : Fin (n + 2) → ℂ → ℂ}
    {c : Fin n → ℂ} {f g : ℂ → ℂ} (hf : IsMeroDiffSolution n A c f)
    (hfg : f =ᶠ[codiscrete ℂ] g) :
    IsMeroDiffSolution n A c g :=
  ⟨hf.1.congr_codiscrete hfg,
    (linDiffEval_congr_codiscrete (fun i ↦ A i.castSucc) c hfg).symm.trans hf.2⟩

/-- Extend a shift tuple `c : Fin n → ℂ` by prepending `0` as the `0`-th shift. -/
def extendShiftsZero {n : ℕ} (c : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons 0 c

/-- Definitional unfolding of `extendShiftsZero`. -/
theorem extendShiftsZero_def {n : ℕ} (c : Fin n → ℂ) :
    extendShiftsZero c = Fin.cons 0 c := by rfl

/-- Pointwise unfolding of `extendShiftsZero`. -/
theorem extendShiftsZero_apply {n : ℕ} (c : Fin n → ℂ) (i : Fin (n + 1)) :
    extendShiftsZero c i = (Fin.cons (0 : ℂ) c : Fin (n + 1) → ℂ) i := by rfl

/-- The `0`-th entry of `extendShiftsZero c` is `0`. -/
@[simp, grind =]
theorem extendShiftsZero_zero {n : ℕ} (c : Fin n → ℂ) :
    extendShiftsZero c 0 = 0 := by rfl

/-- The successor entries of `extendShiftsZero c` agree with `c`. -/
@[simp, grind =]
theorem extendShiftsZero_succ {n : ℕ} (c : Fin n → ℂ) (i : Fin n) :
    extendShiftsZero c i.succ = c i := by rfl

/-- If `c : Fin n → ℂ` has nonzero entries and is injective, then `extendShiftsZero c` is
injective. -/
theorem injective_extendShiftsZero {n : ℕ} {c : Fin n → ℂ}
    (hc0 : ∀ i, c i ≠ 0) (hc : Function.Injective c) :
    Function.Injective (extendShiftsZero c) :=
  Fin.cons_injective_of_injective (by rintro ⟨i, hi⟩; exact hc0 i hi) hc

/-- Bridge identity identifying `linDiffEval` as the `m = 0` specialization of
`linDiffDiffEval`. -/
theorem linDiffEval_eq_linDiffDiffEval (n : ℕ) (B : Fin (n + 1) → ℂ → ℂ)
    (c : Fin n → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    linDiffEval n B c f z =
      linDiffDiffEval n 0 (fun i _ ↦ B i) (extendShiftsZero c) f z := by
  simp only [linDiffEval_apply, linDiffDiffEval_apply]
  rw [Fin.sum_univ_succ]
  simp

/-- Bridge equivalence identifying pure linear difference solutions with `m = 0` linear
differential-difference solutions under `extendShiftsZero`. -/
theorem isMeroDiffSolution_iff_isMeroDiffDiffSolution (n : ℕ)
    (A : Fin (n + 2) → ℂ → ℂ) (c : Fin n → ℂ) (f : ℂ → ℂ) :
    IsMeroDiffSolution n A c f ↔
      IsMeroDiffDiffSolution n 0 (fun i _ ↦ A i.castSucc) (extendShiftsZero c)
        (A (Fin.last (n + 1))) f := by
  simp only [isMeroDiffSolution_iff, isMeroDiffDiffSolution_iff]
  refine and_congr_right fun _ ↦ ?_
  have heq : linDiffEval n (fun i ↦ A i.castSucc) c f =
      linDiffDiffEval n 0 (fun i _ ↦ A i.castSucc) (extendShiftsZero c) f := by
    ext z
    exact linDiffEval_eq_linDiffDiffEval n (fun i ↦ A i.castSucc) c f z
  rw [heq]

end DiffOperator

/-! ### Section 3: Algebraic Isolation Identity `(3.1)` and Norm Bound `(3.2)` -/

section IsolationIdentity

/-- A meromorphic function on `ℂ` that is not codiscretely zero is codiscretely non-zero. -/
theorem eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero {f : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ 0 := by
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := by
    by_contra htop
    push Not at htop
    exact hne (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp htop)
  exact hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u

/-- Algebraic isolation identity: dividing `linDiffDiffEval n m A c f z = F z` by `f (z + c l)`
expresses `-A l 0 z` as the uniform sum over `Finset.univ.erase (l, 0)` of
`A i j z * (f^(j)(z + c i) / f(z + c i)) * (f(z + c i) / f(z + c l))` minus
`F z / f(z + c l)`. -/
theorem eq_neg_coeff_of_linDiffDiffEval_eq {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    {l : Fin (n + 1)} {z : ℂ} (hsol : linDiffDiffEval n m A c f z = F z)
    (hl : f (z + c l) ≠ 0)
    (hf_ne : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)), j ≠ 0 → f (z + c i) ≠ 0) :
    -A l 0 z =
      (∑ p ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
        A p.1 p.2 z * (iteratedDeriv (p.2 : ℕ) f (z + c p.1) / f (z + c p.1)) *
          (f (z + c p.1) / f (z + c l))) - F z / f (z + c l) := by
  have hprod : ∑ p : Fin (n + 1) × Fin (m + 1),
      A p.1 p.2 z * iteratedDeriv (p.2 : ℕ) f (z + c p.1) = F z := by
    rw [Fintype.sum_prod_type]
    simpa [linDiffDiffEval_apply] using hsol
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (l, (0 : Fin (m + 1))))] at hprod
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, iteratedDeriv_zero] at hprod
  have hterm : ∀ p ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
      A p.1 p.2 z * (iteratedDeriv (p.2 : ℕ) f (z + c p.1) / f (z + c p.1)) *
          (f (z + c p.1) / f (z + c l)) =
        A p.1 p.2 z * iteratedDeriv (p.2 : ℕ) f (z + c p.1) / f (z + c l) := by
    intro p _
    rcases eq_or_ne p.2 0 with hj0 | hj0
    · simp only [hj0, Fin.coe_ofNat_eq_mod, Nat.zero_mod, iteratedDeriv_zero]
      by_cases hfp : f (z + c p.1) = 0
      · simp [hfp]
      · field_simp [hfp, hl]
    · have hfp := hf_ne p.1 p.2 hj0
      field_simp [hfp, hl]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← sub_div, eq_div_iff hl]
  linear_combination -hprod

/-- Triangle-inequality norm bound derived from `eq_neg_coeff_of_linDiffDiffEval_eq`. -/
theorem norm_coeff_le_of_linDiffDiffEval_eq {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    {l : Fin (n + 1)} {z : ℂ} (hsol : linDiffDiffEval n m A c f z = F z)
    (hl : f (z + c l) ≠ 0)
    (hf_ne : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)), j ≠ 0 → f (z + c i) ≠ 0) :
    ‖A l 0 z‖ ≤
      (∑ p ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
        ‖A p.1 p.2 z‖ *
          ‖iteratedDeriv (p.2 : ℕ) f (z + c p.1) / f (z + c p.1)‖ *
          ‖f (z + c p.1) / f (z + c l)‖) +
        ‖F z / f (z + c l)‖ := by
  have heq := eq_neg_coeff_of_linDiffDiffEval_eq hsol hl hf_ne
  rw [← norm_neg (A l 0 z), heq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [norm_mul, norm_mul]

/-- Codiscrete form of the algebraic isolation identity for any meromorphic solution `f` of a
linear differential-difference equation that is not codiscretely zero. -/
theorem eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffDiffSolution {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    (hsol : IsMeroDiffDiffSolution n m A c F f) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (l : Fin (n + 1)) :
    (fun z ↦ -A l 0 z) =ᶠ[codiscrete ℂ] fun z ↦
      (∑ p ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
        A p.1 p.2 z * (iteratedDeriv (p.2 : ℕ) f (z + c p.1) / f (z + c p.1)) *
          (f (z + c p.1) / f (z + c l))) - F z / f (z + c l) := by
  have hf_ne : ∀ᶠ w in codiscrete ℂ, f w ≠ 0 :=
    eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero hsol.1 hne
  have hshifts_ne : ∀ᶠ z in codiscrete ℂ, ∀ i : Fin (n + 1), f (z + c i) ≠ 0 :=
    eventually_all.mpr fun i ↦ eventually_codiscrete_comp_add (c i) hf_ne
  filter_upwards [hsol.2, hshifts_ne] with z hz hzne
  exact eq_neg_coeff_of_linDiffDiffEval_eq hz (hzne l) (fun i _ _ ↦ hzne i)

/-- Homogeneous codiscrete isolation identity when the right-hand side `F` vanishes along
`Filter.codiscrete ℂ`. -/
theorem eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffDiffSolution_zero {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    (hsol : IsMeroDiffDiffSolution n m A c F f)
    (hF : F =ᶠ[codiscrete ℂ] 0) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) (l : Fin (n + 1)) :
    (fun z ↦ -A l 0 z) =ᶠ[codiscrete ℂ] fun z ↦
      ∑ p ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
        A p.1 p.2 z * (iteratedDeriv (p.2 : ℕ) f (z + c p.1) / f (z + c p.1)) *
          (f (z + c p.1) / f (z + c l)) := by
  filter_upwards [eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffDiffSolution hsol hne l,
    hF] with z hz hzF
  simpa [hzF] using hz

/-- Algebraic isolation identity for a pure linear difference equation at index `l : Fin (n + 1)`:
dividing `linDiffEval n B c f z = F z` by `f (z + extendShiftsZero c l)` expresses `-B l z` as a
sum over `Finset.univ.erase l` minus `F z / f (z + extendShiftsZero c l)`. -/
theorem eq_neg_coeff_of_linDiffEval_eq {n : ℕ}
    {B : Fin (n + 1) → ℂ → ℂ} {c : Fin n → ℂ} {F f : ℂ → ℂ}
    {l : Fin (n + 1)} {z : ℂ} (hsol : linDiffEval n B c f z = F z)
    (hl : f (z + extendShiftsZero c l) ≠ 0) :
    -B l z =
      (∑ i ∈ Finset.univ.erase l,
        B i z * (f (z + extendShiftsZero c i) / f (z + extendShiftsZero c l))) -
        F z / f (z + extendShiftsZero c l) := by
  have hsum : ∑ i : Fin (n + 1), B i z * f (z + extendShiftsZero c i) = F z := by
    rw [Fin.sum_univ_succ]
    simpa [linDiffEval_apply] using hsol
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hsum
  have hterm : ∀ i ∈ Finset.univ.erase l,
      B i z * (f (z + extendShiftsZero c i) / f (z + extendShiftsZero c l)) =
        B i z * f (z + extendShiftsZero c i) / f (z + extendShiftsZero c l) :=
    fun i _ ↦ mul_div_assoc' _ _ _
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← sub_div, eq_div_iff hl]
  linear_combination -hsum

/-- Codiscrete isolation identity for a pure linear difference equation when `l : Fin (n + 1)` and
`¬ (f =ᶠ[codiscrete ℂ] 0)`. -/
theorem eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffSolution {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ}
    (hsol : IsMeroDiffSolution n A c f) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (l : Fin (n + 1)) :
    (fun z ↦ -A l.castSucc z) =ᶠ[codiscrete ℂ] fun z ↦
      (∑ i ∈ Finset.univ.erase l,
        A i.castSucc z * (f (z + extendShiftsZero c i) / f (z + extendShiftsZero c l))) -
        A (Fin.last (n + 1)) z / f (z + extendShiftsZero c l) := by
  have hf_ne : ∀ᶠ w in codiscrete ℂ, f w ≠ 0 :=
    eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero hsol.1 hne
  have hl_ne : ∀ᶠ z in codiscrete ℂ, f (z + extendShiftsZero c l) ≠ 0 :=
    eventually_codiscrete_comp_add (extendShiftsZero c l) hf_ne
  filter_upwards [hsol.2, hl_ne] with z hz hzl
  exact eq_neg_coeff_of_linDiffEval_eq hz hzl

/-- Homogeneous codiscrete isolation identity for a pure linear difference equation when
`A (Fin.last (n + 1))` vanishes along `Filter.codiscrete ℂ`. -/
theorem eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffSolution_zero {n : ℕ}
    {A : Fin (n + 2) → ℂ → ℂ} {c : Fin n → ℂ} {f : ℂ → ℂ}
    (hsol : IsMeroDiffSolution n A c f)
    (hF : A (Fin.last (n + 1)) =ᶠ[codiscrete ℂ] 0) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (l : Fin (n + 1)) :
    (fun z ↦ -A l.castSucc z) =ᶠ[codiscrete ℂ] fun z ↦
      ∑ i ∈ Finset.univ.erase l,
        A i.castSucc z * (f (z + extendShiftsZero c i) / f (z + extendShiftsZero c l)) := by
  filter_upwards [eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffSolution hsol hne l,
    hF] with z hz hzF
  simpa [hzF] using hz

end IsolationIdentity

end Papers.arxiv_2106_00101
