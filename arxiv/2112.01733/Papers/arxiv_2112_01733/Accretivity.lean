/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Alberto G. Setti, Radosław
   K. Wojciechowski, "The generalized porous medium equation on graphs: existence and uniqueness
   of solutions with $$\ell ^1$$ data", arXiv:2112.01733, https://arxiv.org/abs/2112.01733, DOI:
   https://doi.org/10.1007/s00526-022-02249-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01733.GraphSetup

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Accretivity, $m$-Accretivity of Finite-Graph Laplacians, Counterexample, and $\mathcal{L}|_\Omega$

Formalizes Section 2.3 and Appendix B of Davide Bianchi, Alberto G. Setti, and Radosław K.
Wojciechowski, *The generalized porous medium equation on graphs: existence and uniqueness of
solutions with $\ell^1$ data* (`arXiv:2112.01733v2`), covering $\ell^p(X, \mu)$ semi-inner brackets,
finite-graph $m$-accretivity of $\Delta$ ($1 \le p < \infty$), the four-vertex $\ell^2$
counterexample, and Appendix B accretivity and density results (with `StrictMono φ` alone sufficing
in Proposition B.2 and Corollaries B.3–B.4).

## Main declarations

- **Semi-inner brackets (`\label{def:m-accretivity}`, `\label{rem:accretivity_l^2}`)**:
  `GPME.upperSemiInner_weightedLp_one`, `GPME.mul_upperSemiInner_weightedLp_one`,
  `GPME.upperSemiInner_weightedLp_gt_one`, `GPME.mul_upperSemiInner_weightedLp_gt_one`.
- **Finite-graph $\Delta$ & $\ell^2$ counterexample (`\label{lem:m-accretivity_for_finite_graphs}`,
  `\label{ex:1}`)**: `GPME.rpow_sub_mul_add_sub_nonneg`, `memWeightedLp_of_fintype`,
  `GPME.weightedSchrodingerLp`, `GPME.isMAccretive_weightedSchrodinger_finite`,
  `GPME.inner_ex1_gpme_eq_neg_thirteen`, `GPME.not_isAccretive_ex1_gpme_l2`.
- **Appendix B (`\label{prop:nonnegativity}`–`\label{rem:Omega_Lmin}`)**:
  `GPME.prop_nonnegativity`, `GPME.isAccretive_gpmeOp_finite`, `GPME.isAccretive_approxGpmeOp`,
  `GPME.gpmeOmega`, `GPME.closure_gpmeOmega_eq_univ`, `GPME.isAccretive_gpmePartialOp_omega`,
  `GPME.gpmeMinimalOp`, `GPME.gpmeOmegaMinimal`, `GPME.isAccretive_gpmePartialOp_omegaMinimal`,
  `GPME.approxGpmeMinimal_sub_apply`, `GPME.abs_approxGpmeMinimal_sub_apply`.

## Source correspondence

Corresponds to `GPMEgraphs_REVISED-FINAL.tex` (`arXiv:2112.01733v2`):
Section 2.3 (`\label{def:m-accretivity}`, `\label{rem:accretivity_l^2}`,
`\label{accretivity_for_lp}`, `\label{lem:m-accretivity_for_finite_graphs}`, `\label{ex:1}`) and
Appendix B (`\label{prop:nonnegativity}`, `\label{cor:accretivityL-finite}`,
`\label{cor:accretivity_lmin}`, `\label{def:Omega}`, `\label{lem:FC0}`, `\label{lem:FC}`,
`\label{lem:L_Omega_accretive}`, `\label{rem:Omega_Lmin}`).

In Remark 10 (`\label{rem:Omega_Lmin}`, lines 2554–2558 of `arXiv:2112.01733v2`), the displayed
expression for $|(\mathrm{id} + \lambda \mathcal{L}_{\mathrm{min}}) u_n(x) - g(x)|$ on
$X \setminus X_n$ omits $\lambda / \mu(x)$, $\phi(\cdot)$, and outer modulus bars; we prove the
exact formula in `GPME.approxGpmeMinimal_sub_apply` and `GPME.abs_approxGpmeMinimal_sub_apply` (see
`README.md#formalization-notes`).
-/

@[expose] public section

open WeightedGraph
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2112_01733.GPME

/-! ### Explicit $\ell^p(X, \mu)$ Semi-Inner Brackets -/

section SemiInnerLp

variable {X : Type*} {μ : X → ℝ} {hμ : ∀ x, 0 < μ x}

private lemma summable_upperSemiInner_weightedLp_one (z k : WeightedLp μ hμ 1) :
    Summable (fun x : X ↦ (if k x = 0 then |z x| else z x * Real.sign (k x)) * μ x) := by
  refine Summable.of_norm_bounded z.summable_abs_mul fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hμ x)]
  refine mul_le_mul_of_nonneg_right ?_ (hμ x).le
  split_ifs with hkx
  · rw [abs_abs]
  · rw [abs_mul]
    obtain h | h | h := Real.sign_apply_eq (k x)
    · rw [h, abs_neg, abs_one, mul_one]
    · rw [h, abs_zero, mul_zero]; exact abs_nonneg _
    · rw [h, abs_one, mul_one]

/-- Explicit $\ell^1(X, \mu)$ upper semi-inner bracket formula (valid unconditionally for all
$z, k \in \ell^1(X, \mu)$, including $k = 0$):
$\langle z, k \rangle_+ = \sum_{x \in X} (\text{if } k(x) = 0 \text{ then } |z(x)| \text{ else }
z(x)\,\mathrm{sgn}(k(x)))\,\mu(x)$. -/
theorem upperSemiInner_weightedLp_one (z k : WeightedLp μ hμ 1) :
    AccretiveOperator.upperSemiInner z k =
      ∑' x : X, (if k x = 0 then |z x| else z x * Real.sign (k x)) * μ x := by
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by positivity
  have ht_lim : Filter.Tendsto t Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall ht_pos⟩
    simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hnorm_lim :
      Filter.Tendsto (fun n : ℕ ↦ (‖k + t n • z‖ - ‖k‖) / t n) Filter.atTop
        (nhds (AccretiveOperator.upperSemiInner z k)) :=
    (AccretiveOperator.tendsto_norm_sub_div_upperSemiInner z k).comp ht_lim
  have hquot_eq : ∀ n : ℕ,
      (‖k + t n • z‖ - ‖k‖) / t n =
        ∑' x : X, ((|k x + t n * z x| - |k x|) / t n) * μ x := by
    intro n
    rw [(k + t n • z).norm_one_eq_tsum, k.norm_one_eq_tsum,
      ← (k + t n • z).summable_abs_mul.tsum_sub k.summable_abs_mul, div_eq_mul_inv,
      ← tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    simp only [WeightedLp.add_apply, WeightedLp.smul_apply]
    ring
  have htsum_lim :
      Filter.Tendsto
        (fun n : ℕ ↦ ∑' x : X, ((|k x + t n * z x| - |k x|) / t n) * μ x)
        Filter.atTop
        (nhds (∑' x : X, (if k x = 0 then |z x| else z x * Real.sign (k x)) * μ x)) := by
    refine tendsto_tsum_of_dominated_convergence z.summable_abs_mul ?_ ?_
    · intro x
      by_cases hkx : k x = 0
      · simp only [hkx, ↓reduceIte]
        refine tendsto_const_nhds.congr fun n ↦ ?_
        rw [zero_add, abs_zero, sub_zero, abs_mul, abs_of_pos (ht_pos n),
          mul_div_cancel_left₀ _ (ht_pos n).ne']
      · simp only [hkx, ↓reduceIte]
        have hzero : Filter.Tendsto (fun n : ℕ ↦ t n * |z x|) Filter.atTop (nhds 0) := by
          simpa [t, one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const |z x|
        have hev : ∀ᶠ n : ℕ in Filter.atTop, t n * |z x| < |k x| :=
          hzero.eventually (gt_mem_nhds (abs_pos.mpr hkx))
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ Eq.symm ?_)
        dsimp only
        rcases lt_or_gt_of_ne hkx with hneg | hpos
        · have hlt : k x + t n * z x < 0 := by
            have h1 : t n * z x ≤ t n * |z x| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (ht_pos n).le
            have h2 : |k x| = -k x := abs_of_neg hneg
            linarith
          rw [abs_of_neg hlt, abs_of_neg hneg, Real.sign_of_neg hneg]
          have hnum : -(k x + t n * z x) - -k x = -(t n * z x) := by ring
          rw [hnum, neg_div, mul_div_cancel_left₀ _ (ht_pos n).ne']
          ring
        · have hgt : 0 < k x + t n * z x := by
            have h1 : -(t n * |z x|) ≤ t n * z x := by
              have := neg_abs_le (z x)
              nlinarith [ht_pos n]
            have h2 : |k x| = k x := abs_of_pos hpos
            linarith
          rw [abs_of_pos hgt, abs_of_pos hpos, Real.sign_of_pos hpos]
          have hnum : k x + t n * z x - k x = t n * z x := by ring
          rw [hnum, mul_div_cancel_left₀ _ (ht_pos n).ne', mul_one]
    · refine Filter.Eventually.of_forall fun n x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hμ x)]
      refine mul_le_mul_of_nonneg_right ?_ (hμ x).le
      rw [abs_div, abs_of_pos (ht_pos n), div_le_iff₀ (ht_pos n)]
      have htri : |(|k x + t n * z x| - |k x|)| ≤ |(k x + t n * z x) - k x| :=
        abs_abs_sub_abs_le _ _
      have hdiff : |(k x + t n * z x) - k x| = |z x| * t n := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (ht_pos n), mul_comm]
      exact htri.trans_eq hdiff
  have hnorm_lim' :
      Filter.Tendsto
        (fun n : ℕ ↦ ∑' x : X, ((|k x + t n * z x| - |k x|) / t n) * μ x)
        Filter.atTop (nhds (AccretiveOperator.upperSemiInner z k)) :=
    hnorm_lim.congr fun n ↦ hquot_eq n
  exact tendsto_nhds_unique hnorm_lim' htsum_lim

/-- Split-sum representation of the $\ell^1(X, \mu)$ upper semi-inner bracket over $\{x \mid k(x)
= 0\}$ and $\{x \mid k(x) \neq 0\}$. -/
theorem upperSemiInner_weightedLp_one_eq_add (z k : WeightedLp μ hμ 1) :
    AccretiveOperator.upperSemiInner z k =
      (∑' x : {x : X // k x = 0}, |z x| * μ x) +
        ∑' x : {x : X // k x ≠ 0}, z x * Real.sign (k x) * μ x := by
  classical
  rw [upperSemiInner_weightedLp_one,
    ← (summable_upperSemiInner_weightedLp_one z k).tsum_subtype_add_tsum_subtype_compl
      (s := {x : X | k x = 0})]
  congr 1
  · refine tsum_congr fun x ↦ ?_
    have hx : k x = 0 := x.2
    simp [hx]
  · refine tsum_congr fun x ↦ ?_
    have hx : k x ≠ 0 := x.2
    simp [hx]

/-- Norm-scaled $\ell^1(X, \mu)$ semi-inner bracket formula matching the `(accretivity_for_lp)`
convention $\|k\|_1 \langle z, k \rangle_+$ at $p = 1$. -/
theorem mul_upperSemiInner_weightedLp_one (z k : WeightedLp μ hμ 1) :
    ‖k‖ * AccretiveOperator.upperSemiInner z k =
      ‖k‖ * ((∑' x : {x : X // k x = 0}, |z x| * μ x) +
        ∑' x : {x : X // k x ≠ 0}, z x * Real.sign (k x) * μ x) := by
  rw [upperSemiInner_weightedLp_one_eq_add]

private lemma summable_sign_mul (z k : WeightedLp μ hμ 1) :
    Summable (fun x : X ↦ z x * Real.sign (k x) * μ x) := by
  refine Summable.of_norm_bounded z.summable_abs_mul fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hμ x)]
  refine mul_le_mul_of_nonneg_right ?_ (hμ x).le
  obtain hs | hs | hs := Real.sign_apply_eq (k x)
  · rw [hs, abs_neg, abs_one, mul_one]
  · rw [hs, abs_zero, mul_zero]; exact abs_nonneg _
  · rw [hs, abs_one, mul_one]

/-- Sufficient sign-sum criterion for nonnegativity of the $\ell^1(X, \mu)$ semi-inner bracket:
if $\sum_{x \in X} z(x)\,\mathrm{sgn}(k(x))\,\mu(x) \ge 0$, then $\langle z, k \rangle_+ \ge 0$.
-/
theorem nonneg_upperSemiInner_weightedLp_one_of_sign_tsum {z k : WeightedLp μ hμ 1}
    (h : 0 ≤ ∑' x : X, z x * Real.sign (k x) * μ x) :
    0 ≤ AccretiveOperator.upperSemiInner z k := by
  rw [upperSemiInner_weightedLp_one]
  refine h.trans ((summable_sign_mul z k).tsum_le_tsum (fun x ↦ ?_)
    (summable_upperSemiInner_weightedLp_one z k))
  by_cases hkx : k x = 0
  · simp only [hkx, Real.sign_zero, mul_zero, zero_mul, ↓reduceIte]
    exact mul_nonneg (abs_nonneg _) (hμ x).le
  · simp [hkx]

/-- Filtered sign-sum criterion for nonnegativity of the $\ell^1(X, \mu)$ semi-inner bracket over
$\{x \in X \mid k(x) \neq 0\}$. -/
theorem nonneg_upperSemiInner_weightedLp_one_of_subtype_sign_tsum {z k : WeightedLp μ hμ 1}
    (h : 0 ≤ ∑' x : {x : X // k x ≠ 0}, z x * Real.sign (k x) * μ x) :
    0 ≤ AccretiveOperator.upperSemiInner z k := by
  classical
  refine nonneg_upperSemiInner_weightedLp_one_of_sign_tsum ?_
  rw [← (summable_sign_mul z k).tsum_subtype_add_tsum_subtype_compl (s := {x : X | k x = 0})]
  have hz0 : (∑' x : {x : X | k x = 0}, z x * Real.sign (k x) * μ x) = 0 := by
    convert tsum_zero with x
    simp [show k x = 0 from x.2]
  rw [hz0, zero_add]
  exact h

private lemma abs_rpow_add_sub_div_le {a b q t : ℝ} (hq : 1 ≤ q) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |(|a + t * b| ^ q - |a| ^ q) / t| ≤ |a - b| ^ q + |a + b| ^ q + 2 * |a| ^ q := by
  have hconv := convexOn_rpow hq
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hub : (|a + t * b| ^ q - |a| ^ q) / t ≤ |a + b| ^ q - |a| ^ q := by
    have htri : |a + t * b| ≤ (1 - t) * |a| + t * |a + b| := by
      calc |a + t * b| = |(1 - t) * a + t * (a + b)| := by ring_nf
        _ ≤ |(1 - t) * a| + |t * (a + b)| := abs_add_le _ _
        _ = (1 - t) * |a| + t * |a + b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0.le]
    have hpow : |a + t * b| ^ q ≤ (1 - t) * |a| ^ q + t * |a + b| ^ q := by
      calc |a + t * b| ^ q ≤ ((1 - t) * |a| + t * |a + b|) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) htri hq0
        _ ≤ (1 - t) * |a| ^ q + t * |a + b| ^ q := by
            simpa [smul_eq_mul] using
              hconv.2 (abs_nonneg a) (abs_nonneg (a + b)) (sub_nonneg.mpr ht1) ht0.le
                (sub_add_cancel 1 t)
    rw [div_le_iff₀ ht0]
    linarith
  have hmid : |a| ^ q - |a - t * b| ^ q ≤ |a + t * b| ^ q - |a| ^ q := by
    have htri : |a| ≤ (1 / 2 : ℝ) * |a - t * b| + (1 / 2 : ℝ) * |a + t * b| := by
      calc |a| = |(1 / 2 : ℝ) * (a - t * b) + (1 / 2 : ℝ) * (a + t * b)| := by ring_nf
        _ ≤ |(1 / 2 : ℝ) * (a - t * b)| + |(1 / 2 : ℝ) * (a + t * b)| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |a - t * b| + (1 / 2 : ℝ) * |a + t * b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    have hpow : |a| ^ q ≤ (1 / 2 : ℝ) * |a - t * b| ^ q + (1 / 2 : ℝ) * |a + t * b| ^ q := by
      calc |a| ^ q ≤ ((1 / 2 : ℝ) * |a - t * b| + (1 / 2 : ℝ) * |a + t * b|) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) htri hq0
        _ ≤ (1 / 2 : ℝ) * |a - t * b| ^ q + (1 / 2 : ℝ) * |a + t * b| ^ q := by
            simpa [smul_eq_mul] using
              hconv.2 (abs_nonneg (a - t * b)) (abs_nonneg (a + t * b)) (by norm_num) (by norm_num)
                (by norm_num)
    linarith
  have hub_neg : (|a - t * b| ^ q - |a| ^ q) / t ≤ |a - b| ^ q - |a| ^ q := by
    have htri : |a - t * b| ≤ (1 - t) * |a| + t * |a - b| := by
      calc |a - t * b| = |(1 - t) * a + t * (a - b)| := by ring_nf
        _ ≤ |(1 - t) * a| + |t * (a - b)| := abs_add_le _ _
        _ = (1 - t) * |a| + t * |a - b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0.le]
    have hpow : |a - t * b| ^ q ≤ (1 - t) * |a| ^ q + t * |a - b| ^ q := by
      calc |a - t * b| ^ q ≤ ((1 - t) * |a| + t * |a - b|) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) htri hq0
        _ ≤ (1 - t) * |a| ^ q + t * |a - b| ^ q := by
            simpa [smul_eq_mul] using
              hconv.2 (abs_nonneg a) (abs_nonneg (a - b)) (sub_nonneg.mpr ht1) ht0.le
                (sub_add_cancel 1 t)
    rw [div_le_iff₀ ht0]
    linarith
  have hlb : |a| ^ q - |a - b| ^ q ≤ (|a + t * b| ^ q - |a| ^ q) / t := by
    have h1 : (|a| ^ q - |a - t * b| ^ q) / t ≤ (|a + t * b| ^ q - |a| ^ q) / t :=
      div_le_div_of_nonneg_right hmid ht0.le
    have h2 : |a| ^ q - |a - b| ^ q ≤ (|a| ^ q - |a - t * b| ^ q) / t := by
      have : -((|a - t * b| ^ q - |a| ^ q) / t) = (|a| ^ q - |a - t * b| ^ q) / t := by ring
      linarith
    exact h2.trans h1
  have ha0 : 0 ≤ |a| ^ q := Real.rpow_nonneg (abs_nonneg _) _
  have hm0 : 0 ≤ |a - b| ^ q := Real.rpow_nonneg (abs_nonneg _) _
  have hp0 : 0 ≤ |a + b| ^ q := Real.rpow_nonneg (abs_nonneg _) _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_abs_rpow_add_sub_div (a b q : ℝ) (hq : 1 < q) :
    Filter.Tendsto (fun t : ℝ ↦ (|a + t * b| ^ q - |a| ^ q) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (q * b * |a| ^ (q - 1) * Real.sign a)) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hderiv : HasDerivAt (fun t : ℝ ↦ (-(a + t * b)) ^ q) (q * (-a) ^ (q - 1) * (-b)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(a + t * b)) (-b) 0 := by
        rw [show (fun t : ℝ ↦ -(a + t * b)) = (fun t : ℝ ↦ -a + t * (-b)) from
          funext fun t ↦ by ring]
        simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (-b)).const_add (-a)
      have hrp : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * (-a) ^ (q - 1)) (-(a + 0 * b)) := by
        rw [zero_mul, add_zero]
        exact Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr ha).ne')
      have hcomp : HasDerivAt ((fun s : ℝ ↦ s ^ q) ∘ (fun t : ℝ ↦ -(a + t * b)))
          (q * (-a) ^ (q - 1) * (-b)) 0 := hrp.comp 0 hlin
      simpa only [Function.comp_def, mul_assoc] using hcomp
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi 0) ↦ (ht.ne' : t ≠ 0))
    have hneg_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), a + t * b < 0 := by
      have hcont : Continuous (fun t : ℝ ↦ a + t * b) := by fun_prop
      exact nhdsWithin_le_nhds ((hcont.tendsto 0).eventually (gt_mem_nhds (by simpa using ha)))
    have heq_val : q * (-a) ^ (q - 1) * (-b) = q * b * |a| ^ (q - 1) * Real.sign a := by
      rw [abs_of_neg ha, Real.sign_of_neg ha]
      ring
    rw [← heq_val]
    refine hslope.congr' ((hneg_ev.and self_mem_nhdsWithin).mono fun t ⟨ht, (_ : 0 < t)⟩ ↦ ?_)
    dsimp only
    rw [zero_add, zero_mul, add_zero, smul_eq_mul, abs_of_neg ht, abs_of_neg ha, div_eq_inv_mul]
  · simp only [zero_add, abs_zero, Real.sign_zero, mul_zero]
    have hq1 : 0 < q - 1 := sub_pos.mpr hq
    have hq0 : 0 < q := zero_lt_one.trans hq
    have h0 : Filter.Tendsto (fun t : ℝ ↦ t ^ (q - 1) * |b| ^ q)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ (q - 1) * |b| ^ q)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (q - 1) * |b| ^ q) 0 :=
        (continuousAt_id.rpow_const (Or.inr hq1.le)).mul continuousAt_const
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hq1.ne', zero_mul] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg b),
      show t ^ q = t * t ^ (q - 1) by
        rw [← Real.rpow_one_add' ht.le (by linarith), add_sub_cancel],
      Real.zero_rpow hq0.ne', sub_zero, mul_assoc, mul_div_cancel_left₀ _ ht.ne']
  · have hderiv : HasDerivAt (fun t : ℝ ↦ (a + t * b) ^ q) (q * a ^ (q - 1) * b) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
        simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
      have hrp : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * a ^ (q - 1)) (a + 0 * b) := by
        rw [zero_mul, add_zero]
        exact Real.hasDerivAt_rpow_const (Or.inl ha.ne')
      have hcomp : HasDerivAt ((fun s : ℝ ↦ s ^ q) ∘ (fun t : ℝ ↦ a + t * b))
          (q * a ^ (q - 1) * b) 0 := hrp.comp 0 hlin
      simpa only [Function.comp_def, mul_assoc] using hcomp
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi 0) ↦ (ht.ne' : t ≠ 0))
    have hpos_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a + t * b := by
      have hcont : Continuous (fun t : ℝ ↦ a + t * b) := by fun_prop
      exact nhdsWithin_le_nhds ((hcont.tendsto 0).eventually (lt_mem_nhds (by simpa using ha)))
    have heq_val : q * a ^ (q - 1) * b = q * b * |a| ^ (q - 1) * Real.sign a := by
      rw [abs_of_pos ha, Real.sign_of_pos ha]
      ring
    rw [← heq_val]
    refine hslope.congr' ((hpos_ev.and self_mem_nhdsWithin).mono fun t ⟨ht, (_ : 0 < t)⟩ ↦ ?_)
    dsimp only
    rw [zero_add, zero_mul, add_zero, smul_eq_mul, abs_of_pos ht, abs_of_pos ha, div_eq_inv_mul]

private lemma rpow_sub_one_mul_sign_eq (s q : ℝ) :
    |s| ^ (q - 1) * Real.sign s = s * |s| ^ (q - 2) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hpos : 0 < -s := neg_pos.mpr hs
    rw [abs_of_neg hs, Real.sign_of_neg hs,
      show q - 1 = 1 + (q - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
    ring
  · simp
  · rw [abs_of_pos hs, Real.sign_of_pos hs,
      show q - 1 = 1 + (q - 2) by ring, Real.rpow_add hs, Real.rpow_one]
    ring

/-- Explicit $\ell^p(X, \mu)$ upper semi-inner bracket formula for $1 < p < \infty$ and
$k \neq 0$:
$\langle z, k \rangle_+ = \|k\|_p^{1 - p} \sum_{x \in X} z(x) |k(x)|^{p - 1}\,\mathrm{sgn}(k(x))\,
\mu(x)$. -/
theorem upperSemiInner_weightedLp_gt_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (z k : WeightedLp μ hμ p) (hk : k ≠ 0) :
    AccretiveOperator.upperSemiInner z k =
      ‖k‖ ^ (1 - p.toReal) *
        ∑' x : X, z x * |k x| ^ (p.toReal - 1) * Real.sign (k x) * μ x := by
  let q : ℝ := p.toReal
  have hq : 1 < q := by
    simpa [q] using ENNReal.toReal_strict_mono hp_top hp1
  have hq0 : 0 < q := zero_lt_one.trans hq
  let bound : X → ℝ := fun x ↦
    (|(k - z) x| ^ q + |(k + z) x| ^ q + 2 * |k x| ^ q) * μ x
  have hbound_sum : Summable bound := by
    have h1 := (k - z).summable_abs_rpow_mul hp_top
    have h2 := (k + z).summable_abs_rpow_mul hp_top
    have h3 := (k.summable_abs_rpow_mul hp_top).mul_left 2
    exact ((h1.add h2).add h3).congr fun x ↦ by dsimp [bound]; ring
  have hsum_pow :
      Filter.Tendsto (fun t : ℝ ↦ (‖k + t • z‖ ^ q - ‖k‖ ^ q) / t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑' x : X, q * z x * |k x| ^ (q - 1) * Real.sign (k x) * μ x)) := by
    have htsum :
        Filter.Tendsto
          (fun t : ℝ ↦ ∑' x : X, ((|k x + t * z x| ^ q - |k x| ^ q) / t) * μ x)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∑' x : X, q * z x * |k x| ^ (q - 1) * Real.sign (k x) * μ x)) := by
      refine tendsto_tsum_of_dominated_convergence hbound_sum ?_ ?_
      · intro x
        simpa [mul_assoc] using (tendsto_abs_rpow_add_sub_div (k x) (z x) q hq).mul_const (μ x)
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht x
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hμ x)]
        refine mul_le_mul_of_nonneg_right ?_ (hμ x).le
        simpa [WeightedLp.sub_apply, WeightedLp.add_apply] using
          abs_rpow_add_sub_div_le hq.le ht.1 ht.2.le
    refine htsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    rw [(k + t • z).hasSum_abs_rpow_mul hp_top |>.tsum_eq.symm,
      (k.hasSum_abs_rpow_mul hp_top).tsum_eq.symm,
      ← ((k + t • z).summable_abs_rpow_mul hp_top).tsum_sub (k.summable_abs_rpow_mul hp_top),
      div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    simp only [WeightedLp.add_apply, WeightedLp.smul_apply]
    ring
  let N : ℝ → ℝ := fun t ↦ ‖k + t • z‖ ^ q
  have hN0_eq : N 0 = ‖k‖ ^ q := by simp [N]
  have hN0_pos : 0 < N 0 := by
    rw [hN0_eq]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) q
  have hN_cont : Continuous N := by
    have hlin : Continuous (fun t : ℝ ↦ k + t • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hlin.norm.rpow_const fun _ ↦ Or.inr hq0.le
  have hN_lim : Filter.Tendsto N (nhdsWithin 0 (Set.Ioi 0)) (nhds (N 0)) :=
    (hN_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  let f : ℝ → ℝ := fun s ↦ s ^ (1 / q)
  have hf_deriv : HasDerivAt f ((1 / q) * (N 0) ^ (1 / q - 1)) (N 0) :=
    Real.hasDerivAt_rpow_const (Or.inl hN0_pos.ne')
  let g : ℝ → ℝ := Function.update (fun s ↦ (f s - f (N 0)) / (s - N 0)) (N 0)
    ((1 / q) * (N 0) ^ (1 / q - 1))
  have hg_lim : Filter.Tendsto (fun t ↦ g (N t)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / q) * (N 0) ^ (1 / q - 1))) := by
    have hcomp := hf_deriv.continuousAt_div.tendsto.comp hN_lim
    rw [Function.update_self] at hcomp
    exact hcomp
  have hN_diff_lim :
      Filter.Tendsto (fun t : ℝ ↦ (N t - N 0) / t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑' x : X, q * z x * |k x| ^ (q - 1) * Real.sign (k x) * μ x)) := by
    simpa [N, hN0_eq] using hsum_pow
  have hprod_lim :
      Filter.Tendsto (fun t : ℝ ↦ g (N t) * ((N t - N 0) / t))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((1 / q) * (N 0) ^ (1 / q - 1)) *
          ∑' x : X, q * z x * |k x| ^ (q - 1) * Real.sign (k x) * μ x)) :=
    hg_lim.mul hN_diff_lim
  have hquot_lim :
      Filter.Tendsto (fun t : ℝ ↦ (‖k + t • z‖ - ‖k‖) / t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((1 / q) * (N 0) ^ (1 / q - 1)) *
          ∑' x : X, q * z x * |k x| ^ (q - 1) * Real.sign (k x) * μ x)) := by
    refine hprod_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hNt : f (N t) = ‖k + t • z‖ := by
      dsimp [f, N]
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hN0 : f (N 0) = ‖k‖ := by
      dsimp [f, N]
      rw [zero_smul, add_zero, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne',
        Real.rpow_one]
    rw [← hNt, ← hN0]
    by_cases heq : N t = N 0
    · simp [heq]
    · dsimp [g]
      rw [Function.update_of_ne heq]
      field_simp [sub_ne_zero.mpr heq, ht.ne']
  have hval :
      ((1 / q) * (N 0) ^ (1 / q - 1)) *
          (∑' x : X, q * z x * |k x| ^ (q - 1) * Real.sign (k x) * μ x) =
        ‖k‖ ^ (1 - q) * ∑' x : X, z x * |k x| ^ (q - 1) * Real.sign (k x) * μ x := by
    have hkn : (N 0) ^ (1 / q - 1) = ‖k‖ ^ (1 - q) := by
      dsimp [N]
      rw [zero_smul, add_zero, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      field_simp [hq0.ne']
    have hsum_q :
        (∑' x : X, q * z x * |k x| ^ (q - 1) * Real.sign (k x) * μ x) =
          q * ∑' x : X, z x * |k x| ^ (q - 1) * Real.sign (k x) * μ x := by
      rw [← tsum_mul_left]
      exact tsum_congr fun x ↦ by ring
    rw [hkn, hsum_q]
    field_simp [hq0.ne']
  rw [AccretiveOperator.upperSemiInner_eq_of_tendsto hquot_lim, hval]

/-- Variant of `upperSemiInner_weightedLp_gt_one` written with $z(x) k(x) |k(x)|^{p - 2} \mu(x)$,
valid for $1 < p < \infty$ and $k \neq 0$. -/
theorem upperSemiInner_weightedLp_gt_one_eq_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) (z k : WeightedLp μ hμ p) (hk : k ≠ 0) :
    AccretiveOperator.upperSemiInner z k =
      ‖k‖ ^ (1 - p.toReal) * ∑' x : X, z x * k x * |k x| ^ (p.toReal - 2) * μ x := by
  rw [upperSemiInner_weightedLp_gt_one hp1 hp_top z k hk]
  congr 1
  refine tsum_congr fun x ↦ ?_
  rw [mul_assoc (z x), mul_assoc (z x), rpow_sub_one_mul_sign_eq (k x) p.toReal]
  ring

/-- Norm-scaled $\ell^p(X, \mu)$ semi-inner bracket formula matching `(accretivity_for_lp)` at
$1 < p < \infty$ (valid unconditionally for all $z, k \in \ell^p(X, \mu)$, including $k = 0$). -/
theorem mul_upperSemiInner_weightedLp_gt_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) (z k : WeightedLp μ hμ p) :
    ‖k‖ * AccretiveOperator.upperSemiInner z k =
      ‖k‖ ^ (2 - p.toReal) * ∑' x : X, z x * k x * |k x| ^ (p.toReal - 2) * μ x := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [upperSemiInner_weightedLp_gt_one_eq_mul hp1 hp_top z k hk, ← mul_assoc]
    congr 1
    have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
    nth_rw 1 [← Real.rpow_one ‖k‖]
    rw [← Real.rpow_add hkn]
    congr 1
    ring

/-- Unconditional characterization of nonnegativity of the $\ell^p(X, \mu)$ semi-inner bracket
for $1 < p < \infty$ (including $k = 0$). -/
theorem upperSemiInner_nonneg_iff_tsum_nonneg_of_gt_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) (z k : WeightedLp μ hμ p) :
    0 ≤ AccretiveOperator.upperSemiInner z k ↔
      0 ≤ ∑' x : X, z x * |k x| ^ (p.toReal - 1) * Real.sign (k x) * μ x := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [norm_nonneg]
  · rw [upperSemiInner_weightedLp_gt_one hp1 hp_top z k hk]
    have hpos : 0 < ‖k‖ ^ (1 - p.toReal) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) _
    exact mul_nonneg_iff_of_pos_left hpos

/-- Unconditional characterization of nonnegativity of the $\ell^p(X, \mu)$ semi-inner bracket
for $1 < p < \infty$ in terms of $z(x) k(x) |k(x)|^{p - 2} \mu(x)$. -/
theorem upperSemiInner_nonneg_iff_tsum_mul_nonneg_of_gt_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (z k : WeightedLp μ hμ p) :
    0 ≤ AccretiveOperator.upperSemiInner z k ↔
      0 ≤ ∑' x : X, z x * k x * |k x| ^ (p.toReal - 2) * μ x := by
  rw [upperSemiInner_nonneg_iff_tsum_nonneg_of_gt_one hp1 hp_top]
  refine iff_of_eq (congrArg (0 ≤ ·) (tsum_congr fun x ↦ ?_))
  rw [mul_assoc (z x), mul_assoc (z x), rpow_sub_one_mul_sign_eq (k x) p.toReal]
  ring

end SemiInnerLp

/-! ### Finite-Graph $m$-Accretivity of $\Delta$ on $\ell^p(X, \mu)$ -/

section FiniteGraphMAccretive

private lemma rpow_sub_mul_add_sub_eq {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    a ^ q + b ^ q - a ^ (q - 1) * b - a * b ^ (q - 1) = (a ^ (q - 1) - b ^ (q - 1)) * (a - b) := by
  have ha_mul : a ^ q = a ^ (q - 1) * a := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [Real.zero_rpow hq.ne', mul_zero]
    · conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add ha_pos, Real.rpow_one]
  have hb_mul : b ^ q = b ^ (q - 1) * b := by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [Real.zero_rpow hq.ne', mul_zero]
    · conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hb_pos, Real.rpow_one]
  rw [ha_mul, hb_mul]
  ring

/-- Key elementary inequality underlying finite-graph $\ell^p$ accretivity: for all $a, b \ge 0$
and $q > 1$,
$a^q + b^q - a^{q - 1} b - a b^{q - 1} = (a^{q - 1} - b^{q - 1})(a - b) \ge 0$. -/
theorem rpow_sub_mul_add_sub_nonneg {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 < q) :
    0 ≤ a ^ q + b ^ q - a ^ (q - 1) * b - a * b ^ (q - 1) := by
  rw [rpow_sub_mul_add_sub_eq ha hb (zero_lt_one.trans hq)]
  have hq1 : 0 ≤ q - 1 := (sub_pos.mpr hq).le
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.rpow_le_rpow ha hab hq1)) (sub_nonpos.mpr hab)
  · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hq1)) (sub_nonneg.mpr hba)

/-- Every function on a finite vertex set belongs to $\ell^p(X, \mu)$. -/
lemma memWeightedLp_of_fintype {X : Type*} [Finite X] (μ : X → ℝ) (p : ℝ≥0∞)
    (u : X → ℝ) : MemWeightedLp μ p u := by
  simpa using memWeightedLp_finsupp μ p (Finsupp.equivFunOnFinite.symm u)

/-- Every function on a finite vertex set belongs to $\mathrm{dom}(\Delta)$. -/
private lemma inFormalDomain_of_fintype {X : Type*} [Finite X] (w : X → X → ℝ) (u : X → ℝ) :
    InFormalDomain w u := by
  simpa using inFormalDomain_finsupp w (Finsupp.equivFunOnFinite.symm u)

/-- On a finite vertex set $X$, the weighted space $\ell^p(X, \mu)$ is finite-dimensional over
$\mathbb{R}$. -/
local instance instModuleFiniteWeightedLp {X : Type*} [Finite X] {μ : X → ℝ}
    {hμ : ∀ x, 0 < μ x} {p : ℝ≥0∞} : Module.Finite ℝ (WeightedLp μ hμ p) := by
  let e : (X → ℝ) ≃ₗ[ℝ] WeightedLp μ hμ p :=
    { toFun f := WeightedLp.ofMem hμ f (memWeightedLp_of_fintype μ p f)
      invFun u x := u x
      left_inv f := funext fun x ↦ WeightedLp.coe_ofMem hμ f _ x
      right_inv u := by ext x; exact WeightedLp.coe_ofMem hμ (fun y ↦ u y) _ x
      map_add' f g := by ext x; simp
      map_smul' c f := by ext x; simp }
  exact e.finiteDimensional

/-- On a finite vertex set $X$, the normalized Schrödinger operator $\Delta u(x) =
\mu(x)^{-1} \sum_y w(x, y)(u(x) - u(y)) + (\kappa(x)/\mu(x)) u(x)$ defines a bounded linear
operator $\ell^p(X, \mu) \to \ell^p(X, \mu)$ for every $p \in [1, \infty]$. -/
noncomputable def weightedSchrodingerLp {X : Type*} [Fintype X]
    (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    WeightedLp μ hμ p →L[ℝ] WeightedLp μ hμ p :=
  LinearMap.toContinuousLinearMap
    { toFun u := WeightedLp.ofMem hμ (weightedSchrodinger w κ μ u)
        (memWeightedLp_of_fintype μ p _)
      map_add' u v := by
        ext x
        rw [WeightedLp.coe_ofMem, WeightedLp.add_apply, WeightedLp.coe_ofMem,
          WeightedLp.coe_ofMem, weightedSchrodinger_def, weightedSchrodinger_def,
          weightedSchrodinger_def, formalSchrodinger_def, formalSchrodinger_def,
          formalSchrodinger_def, formalLaplacian_def, formalLaplacian_def, formalLaplacian_def,
          tsum_fintype, tsum_fintype, tsum_fintype]
        simp only [WeightedLp.add_apply]
        have hsum : (∑ y : X, w x y * (u x + v x - (u y + v y))) =
            (∑ y : X, w x y * (u x - u y)) + ∑ y : X, w x y * (v x - v y) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hsum]; ring
      map_smul' c u := by
        ext x
        have hc : ⇑(c • u) = c • ⇑u := funext fun y ↦ WeightedLp.smul_apply c u y
        rw [WeightedLp.coe_ofMem, RingHom.id_apply, WeightedLp.smul_apply, WeightedLp.coe_ofMem,
          hc]
        exact weightedSchrodinger_smul w κ μ c u x }

lemma weightedSchrodingerLp_def {X : Type*} [Fintype X]
    (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ⇑(weightedSchrodingerLp w κ μ hμ p) = fun u : WeightedLp μ hμ p ↦
      WeightedLp.ofMem hμ (weightedSchrodinger w κ μ u) (memWeightedLp_of_fintype μ p _) :=
  rfl

@[simp, grind =]
lemma weightedSchrodingerLp_apply {X : Type*} [Fintype X]
    (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : WeightedLp μ hμ p) (x : X) :
    weightedSchrodingerLp w κ μ hμ p u x = weightedSchrodinger w κ μ u x :=
  WeightedLp.coe_ofMem hμ _ _ x

private lemma mul_sign_sub_nonneg (a b : ℝ) :
    0 ≤ (a - b) * (Real.sign a - Real.sign b) := by
  have hmono : Monotone Real.sign := by
    intro r s hrs
    rcases lt_trichotomy r 0 with hr | rfl | hr <;> rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [Real.sign_of_neg hr, Real.sign_of_neg hs]
    · rw [Real.sign_of_neg hr, Real.sign_zero]; norm_num
    · rw [Real.sign_of_neg hr, Real.sign_of_pos hs]; norm_num
    · linarith
    · rfl
    · rw [Real.sign_zero, Real.sign_of_pos hs]; norm_num
    · linarith
    · linarith
    · rw [Real.sign_of_pos hr, Real.sign_of_pos hs]
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr (hmono hab))
  · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (hmono hba))

private lemma mul_mul_rpow_sub_two_eq {q : ℝ} (hq0 : 0 < q) (s : ℝ) :
    s * (s * |s| ^ (q - 2)) = |s| ^ q := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow hq0.ne']
  · have hsq : s * s = |s| ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]
    calc s * (s * |s| ^ (q - 2)) = (s * s) * |s| ^ (q - 2) := by ring
      _ = |s| ^ (2 : ℝ) * |s| ^ (q - 2) := by rw [hsq]
      _ = |s| ^ (2 + (q - 2)) := (Real.rpow_add (abs_pos.mpr hs) 2 (q - 2)).symm
      _ = |s| ^ q := by ring_nf

/-- **Proposition 2.5** (`\label{lem:m-accretivity_for_finite_graphs}`): on any finite graph
$G = (X, w, \kappa, \mu)$ with $w \ge 0$ symmetric, $\kappa \ge 0$, and $\mu > 0$, the
normalized Schrödinger operator $\Delta$ is $m$-accretive on $\ell^p(X, \mu)$ for every
$p \in [1, \infty)$. -/
theorem isMAccretive_weightedSchrodinger_finite {X : Type*} [Fintype X]
    {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    AccretiveOperator.IsMAccretive
      (AccretiveOperator.ofFun (weightedSchrodingerLp w κ μ hμ p)) := by
  let L := weightedSchrodingerLp w κ μ hμ p
  have hacc : AccretiveOperator.IsAccretive (AccretiveOperator.ofFun L) := by
    rw [AccretiveOperator.isAccretive_ofFun_iff_upperSemiInner_nonneg]
    intro u v
    rw [← L.map_sub]
    let z : WeightedLp μ hμ p := u - v
    rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1
    · refine nonneg_upperSemiInner_weightedLp_one_of_sign_tsum ?_
      let φ : X →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun x ↦ Real.sign (z x))
      have hgreen := green_formula_weighted (κ := κ) hw hμ (inFormalDomain_of_fintype w z) φ
      have hlhs : (∑' x : X, L z x * Real.sign (z x) * μ x) =
          ∑' x : X, weightedSchrodinger w κ μ z x * φ x * μ x :=
        tsum_congr fun x ↦ by simp [L, φ]
      rw [hlhs, hgreen]
      refine add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun e ↦ ?_))
        (tsum_nonneg fun x ↦ ?_)
      · rw [mul_assoc]
        have hsign : 0 ≤ (z e.1 - z e.2) * (φ e.1 - φ e.2) := by
          simpa [φ] using mul_sign_sub_nonneg (z e.1) (z e.2)
        exact mul_nonneg (hw.nonneg e.1 e.2) hsign
      · have hsign : 0 ≤ z x * φ x := by simpa [φ, mul_comm] using Real.sign_mul_nonneg (z x)
        simpa [mul_assoc] using mul_nonneg (hκ x) hsign
    · rw [upperSemiInner_nonneg_iff_tsum_mul_nonneg_of_gt_one hp1 hp_top]
      let q : ℝ := p.toReal
      have hq : 1 < q := by simpa [q] using ENNReal.toReal_strict_mono hp_top hp1
      have hq0 : 0 < q := zero_lt_one.trans hq
      let ψ : X →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun x ↦ z x * |z x| ^ (q - 2))
      have hgreen := green_formula_weighted (κ := κ) hw hμ (inFormalDomain_of_fintype w z) ψ
      have hlhs : (∑' x : X, L z x * z x * |z x| ^ (q - 2) * μ x) =
          ∑' x : X, weightedSchrodinger w κ μ z x * ψ x * μ x :=
        tsum_congr fun x ↦ by simp [L, ψ, mul_assoc]
      rw [hlhs, hgreen]
      refine add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun e ↦ ?_))
        (tsum_nonneg fun x ↦ ?_)
      · rw [mul_assoc]
        refine mul_nonneg (hw.nonneg e.1 e.2) ?_
        have hcross : ∀ a b : ℝ, b * (a * |a| ^ (q - 2)) ≤ |a| ^ (q - 1) * |b| := fun a b ↦ by
          rcases eq_or_ne a 0 with rfl | ha
          · simp [Real.zero_rpow (sub_pos.mpr hq).ne']
          · have hmul : |a| * |a| ^ (q - 2) = |a| ^ (q - 1) := by
              nth_rw 1 [← Real.rpow_one |a|]
              rw [← Real.rpow_add (abs_pos.mpr ha) 1 (q - 2)]
              congr 1; ring
            calc b * (a * |a| ^ (q - 2)) ≤ |b * (a * |a| ^ (q - 2))| := le_abs_self _
              _ = |b| * (|a| * |a| ^ (q - 2)) := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
              _ = |a| ^ (q - 1) * |b| := by rw [hmul, mul_comm]
        have hexp : (z e.1 - z e.2) * (ψ e.1 - ψ e.2) =
            (z e.1 * (z e.1 * |z e.1| ^ (q - 2)) + z e.2 * (z e.2 * |z e.2| ^ (q - 2))) -
              z e.2 * (z e.1 * |z e.1| ^ (q - 2)) - z e.1 * (z e.2 * |z e.2| ^ (q - 2)) := by
          have h1 : ψ e.1 = z e.1 * |z e.1| ^ (q - 2) := rfl
          have h2 : ψ e.2 = z e.2 * |z e.2| ^ (q - 2) := rfl
          rw [h1, h2]; ring
        rw [hexp, mul_mul_rpow_sub_two_eq hq0 (z e.1), mul_mul_rpow_sub_two_eq hq0 (z e.2)]
        have hc1 := hcross (z e.1) (z e.2)
        have hc2 := hcross (z e.2) (z e.1)
        have hineq := rpow_sub_mul_add_sub_nonneg (abs_nonneg (z e.1)) (abs_nonneg (z e.2)) hq
        linarith
      · have hprod : z x * ψ x = |z x| ^ q := by
          change z x * (z x * |z x| ^ (q - 2)) = |z x| ^ q
          exact mul_mul_rpow_sub_two_eq hq0 (z x)
        rw [mul_assoc, hprod]
        exact mul_nonneg (hκ x) (Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨hacc, fun t ht ↦ ?_⟩
  ext g
  simp only [AccretiveOperator.mem_resolventRange_iff, AccretiveOperator.mem_ofFun_iff,
    exists_eq_left, Set.mem_univ, iff_true]
  let T : WeightedLp μ hμ p →ₗ[ℝ] WeightedLp μ hμ p :=
    LinearMap.id + t • (L : WeightedLp μ hμ p →ₗ[ℝ] WeightedLp μ hμ p)
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hnorm := hacc.norm_sub_le (x := u) (y := 0) (u := L u) (v := L 0) rfl rfl ht.le
    have hL0 : L 0 = 0 := L.map_zero
    have hTu : (u - 0) + t • (L u - L 0) = T u := by
      rw [hL0, sub_zero, sub_zero]
      rfl
    rw [hTu, hu, norm_zero, sub_zero] at hnorm
    exact norm_le_zero_iff.mp hnorm
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj g
  exact ⟨u, hu⟩

/-- Norm contraction inequality for the resolvent of the finite-graph Schrödinger operator:
$\|u\|_{\ell^p(X, \mu)} \le \|(\mathrm{id} + \lambda \Delta) u\|_{\ell^p(X, \mu)}$ for
$\lambda > 0$ and $1 \le p < \infty$. -/
theorem norm_le_norm_add_smul_weightedSchrodinger_finite {X : Type*} [Fintype X]
    {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : WeightedLp μ hμ p) {t : ℝ} (ht : 0 < t) :
    ‖u‖ ≤ ‖u + t • weightedSchrodingerLp w κ μ hμ p u‖ := by
  have hacc := (isMAccretive_weightedSchrodinger_finite hw hκ hμ p hp_top).isAccretive
  have h := hacc.norm_sub_le (x := u) (y := 0)
    (u := weightedSchrodingerLp w κ μ hμ p u) (v := weightedSchrodingerLp w κ μ hμ p 0)
    rfl rfl ht.le
  simpa using h

end FiniteGraphMAccretive

/-! ### Four-Vertex Path Counterexample on $\ell^2$ (`\label{ex:1}`) -/

section CounterexampleEx1

/-- Edge weights on the 4-vertex path graph $\{0, 1, 2, 3\}$ (`\label{ex:1}`): unit weight
between consecutive vertices and zero otherwise. -/
def ex1Weight (i j : Fin 4) : ℝ :=
  if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

lemma ex1Weight_def (i j : Fin 4) :
    ex1Weight i j = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 := rfl

@[simp, grind =]
lemma ex1Weight_apply (i j : Fin 4) :
    ex1Weight i j = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 := rfl

/-- Unit vertex measure $\mu \equiv 1$ on the 4-vertex path graph (`\label{ex:1}`). -/
def ex1Mu (_ : Fin 4) : ℝ := 1

lemma ex1Mu_def (i : Fin 4) : ex1Mu i = 1 := rfl

@[simp, grind =]
lemma ex1Mu_apply (i : Fin 4) : ex1Mu i = 1 := rfl

lemma ex1Mu_pos (i : Fin 4) : 0 < ex1Mu i := by simp

/-- The cubic-type PME filtration map $\phi(s) = s |s|^3$ (`\label{ex:1}`). -/
noncomputable def ex1Filtration (s : ℝ) : ℝ := pmeFiltration 4 s

lemma ex1Filtration_def (s : ℝ) : ex1Filtration s = pmeFiltration 4 s := rfl

@[simp, grind =]
lemma ex1Filtration_apply (s : ℝ) : ex1Filtration s = pmeFiltration 4 s := rfl

/-- The 4-vertex path weight `ex1Weight` satisfies `IsGraphWeight`. -/
theorem isGraphWeight_ex1Weight : IsGraphWeight ex1Weight := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ Summable.of_finite⟩
  · rw [ex1Weight_apply]; split_ifs <;> norm_num
  · rw [ex1Weight_apply, ex1Weight_apply]; simp only [or_comm]
  · rw [ex1Weight_apply]; simp

/-- The PME filtration map $\phi(s) = s |s|^3$ satisfies `IsFiltrationMap`. -/
theorem isFiltrationMap_ex1Filtration : IsFiltrationMap ex1Filtration := by
  have heq : ex1Filtration = pmeFiltration 4 := funext ex1Filtration_def
  rw [heq]
  exact isFiltrationMap_pmeFiltration (by norm_num : (0 : ℝ) < 4)

/-- Nemytskii operator $\Phi(u)(i) = u(i) |u(i)|^3$ on $\ell^2(\mathrm{Fin}\,4, 1)$. -/
noncomputable def ex1Nemytskii (u : WeightedLp ex1Mu ex1Mu_pos 2) :
    WeightedLp ex1Mu ex1Mu_pos 2 :=
  WeightedLp.ofMem ex1Mu_pos (nemytskii ex1Filtration u) (memWeightedLp_of_fintype _ _ _)

lemma ex1Nemytskii_def (u : WeightedLp ex1Mu ex1Mu_pos 2) :
    ex1Nemytskii u =
      WeightedLp.ofMem ex1Mu_pos (nemytskii ex1Filtration u) (memWeightedLp_of_fintype _ _ _) :=
  rfl

@[simp, grind =]
lemma ex1Nemytskii_apply (u : WeightedLp ex1Mu ex1Mu_pos 2) (i : Fin 4) :
    ex1Nemytskii u i = ex1Filtration (u i) :=
  WeightedLp.coe_ofMem ex1Mu_pos _ _ i

/-- In the unnumbered Example (`\label{ex:1}`), the Nemytskii operator $\Phi$ is accretive on
$\ell^2(\mathrm{Fin}\,4, \mu)$. -/
theorem isAccretive_ex1Filtration_l2 :
    AccretiveOperator.IsAccretive (AccretiveOperator.ofFun ex1Nemytskii) := by
  rw [AccretiveOperator.isAccretive_ofFun_iff_upperSemiInner_nonneg]
  simp_rw [AccretiveOperator.upperSemiInner_nonneg_iff_inner_nonneg]
  intro u v
  rw [WeightedLp.inner_two_eq_tsum]
  refine tsum_nonneg fun i ↦ ?_
  simp only [WeightedLp.sub_apply, ex1Nemytskii_apply, ex1Mu_apply, mul_one]
  have hmono := isFiltrationMap_ex1Filtration.strictMono.monotone
  rcases le_total (u i) (v i) with huv | hvu
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono huv)) (sub_nonpos.mpr huv)
  · exact mul_nonneg (sub_nonneg.mpr (hmono hvu)) (sub_nonneg.mpr hvu)

/-- In the unnumbered Example (`\label{ex:1}`), the graph Laplacian $\Delta$ ($\kappa \equiv 0$) is
$m$-accretive on $\ell^2(\mathrm{Fin}\,4, \mu)$. -/
theorem isMAccretive_ex1Laplacian_l2 :
    AccretiveOperator.IsMAccretive
      (AccretiveOperator.ofFun (weightedSchrodingerLp ex1Weight 0 ex1Mu ex1Mu_pos 2)) :=
  isMAccretive_weightedSchrodinger_finite isGraphWeight_ex1Weight (fun _ ↦ le_rfl) ex1Mu_pos 2
    (by norm_num)

/-- Composition $\mathcal{L} = \Delta \Phi$ on $\ell^2(\mathrm{Fin}\,4, \mu)$ in the unnumbered
Example (`\label{ex:1}`). -/
noncomputable def ex1GpmeL2 (u : WeightedLp ex1Mu ex1Mu_pos 2) :
    WeightedLp ex1Mu ex1Mu_pos 2 :=
  weightedSchrodingerLp ex1Weight 0 ex1Mu ex1Mu_pos 2 (ex1Nemytskii u)

lemma ex1GpmeL2_def (u : WeightedLp ex1Mu ex1Mu_pos 2) :
    ex1GpmeL2 u = weightedSchrodingerLp ex1Weight 0 ex1Mu ex1Mu_pos 2 (ex1Nemytskii u) :=
  rfl

@[simp, grind =]
lemma ex1GpmeL2_apply (u : WeightedLp ex1Mu ex1Mu_pos 2) (i : Fin 4) :
    ex1GpmeL2 u i = weightedSchrodinger ex1Weight 0 ex1Mu (nemytskii ex1Filtration u) i := by
  rw [ex1GpmeL2_def, weightedSchrodingerLp_apply, weightedSchrodinger_def, weightedSchrodinger_def,
    formalSchrodinger_def, formalSchrodinger_def, formalLaplacian_def, formalLaplacian_def]
  simp

/-- Explicit inner-product computation in the unnumbered Example (`\label{ex:1}`): for
$u = (3, 4, 0, 0)$ and $v = (0, 3, 0, 0)$ in $\ell^2(\mathrm{Fin}\,4, \mu)$,
$\langle \mathcal{L} u - \mathcal{L} v, u - v \rangle_{\ell^2} = -13$. -/
theorem inner_ex1_gpme_eq_neg_thirteen {u v : WeightedLp ex1Mu ex1Mu_pos 2}
    (hu : ⇑u = ![3, 4, 0, 0]) (hv : ⇑v = ![0, 3, 0, 0]) :
    ⟪ex1GpmeL2 u - ex1GpmeL2 v, u - v⟫_ℝ = -13 := by
  rw [WeightedLp.inner_two_eq_tsum, tsum_fintype, Fin.sum_univ_four]
  simp only [WeightedLp.sub_apply, ex1GpmeL2_apply, weightedSchrodinger_def, formalSchrodinger_def,
    formalLaplacian_def, tsum_fintype, Fin.sum_univ_four, ex1Weight_apply, ex1Mu_apply,
    ex1Filtration_apply, nemytskii_apply, pmeFiltration_def, Pi.zero_apply, zero_mul, add_zero,
    div_one, mul_one]
  rw [show u 0 = 3 from congrFun hu 0, show u 1 = 4 from congrFun hu 1,
    show u 2 = 0 from congrFun hu 2, show u 3 = 0 from congrFun hu 3,
    show v 0 = 0 from congrFun hv 0, show v 1 = 3 from congrFun hv 1,
    show v 2 = 0 from congrFun hv 2, show v 3 = 0 from congrFun hv 3,
    show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- **Unnumbered Example** (`\label{ex:1}`): although both $\Phi$ and $\Delta$ are accretive on
$\ell^2(\mathrm{Fin}\,4, \mu)$, their composition $\mathcal{L} = \Delta \Phi$ fails to be
accretive on $\ell^2(\mathrm{Fin}\,4, \mu)$. -/
theorem not_isAccretive_ex1_gpme_l2 :
    ¬ AccretiveOperator.IsAccretive (AccretiveOperator.ofFun ex1GpmeL2) := by
  intro hacc
  rw [AccretiveOperator.isAccretive_ofFun_iff_upperSemiInner_nonneg] at hacc
  simp_rw [AccretiveOperator.upperSemiInner_nonneg_iff_inner_nonneg] at hacc
  let u : WeightedLp ex1Mu ex1Mu_pos 2 :=
    WeightedLp.ofMem ex1Mu_pos ![3, 4, 0, 0] (memWeightedLp_of_fintype _ _ _)
  let v : WeightedLp ex1Mu ex1Mu_pos 2 :=
    WeightedLp.ofMem ex1Mu_pos ![0, 3, 0, 0] (memWeightedLp_of_fintype _ _ _)
  have hu : ⇑u = ![3, 4, 0, 0] := funext fun i ↦ WeightedLp.coe_ofMem ex1Mu_pos _ _ i
  have hv : ⇑v = ![0, 3, 0, 0] := funext fun i ↦ WeightedLp.coe_ofMem ex1Mu_pos _ _ i
  have hinner := hacc u v
  rw [inner_ex1_gpme_eq_neg_thirteen hu hv] at hinner
  norm_num at hinner

end CounterexampleEx1

/-! ### Appendix B: Sign Nonnegativity, $\Omega$, Density, and Accretivity of $\mathcal{L}|_\Omega$
-/

section AppendixB

private lemma sign_sub_eq_sign_map_sub {φ : ℝ → ℝ} (hφ : StrictMono φ) (a b : ℝ) :
    Real.sign (a - b) = Real.sign (φ a - φ b) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [Real.sign_of_neg (sub_neg.mpr hlt), Real.sign_of_neg (sub_neg.mpr (hφ hlt))]
  · simp
  · rw [Real.sign_of_pos (sub_pos.mpr hgt), Real.sign_of_pos (sub_pos.mpr (hφ hgt))]

/-- **Proposition B.2** (`\label{prop:nonnegativity}`, filtered equality): restricting the sum
$\sum_{x \in X} (\mathcal{L} u(x) - \mathcal{L} v(x))\,\mathrm{sgn}(u(x) - v(x))\,\mu(x)$ to
$\{x \in X \mid u(x) \neq v(x)\}$ does not change its value. -/
theorem prop_nonnegativity_filter {X : Type*} [Fintype X] (w : X → X → ℝ) (κ μ : X → ℝ)
    (φ : ℝ → ℝ) (u v : X → ℝ) :
    ∑ x : X with u x ≠ v x,
        (weightedSchrodinger w κ μ (nemytskii φ u) x -
          weightedSchrodinger w κ μ (nemytskii φ v) x) * Real.sign (u x - v x) * μ x =
      ∑ x : X,
        (weightedSchrodinger w κ μ (nemytskii φ u) x -
          weightedSchrodinger w κ μ (nemytskii φ v) x) * Real.sign (u x - v x) * μ x := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : u x = v x
  · simp [hx]
  · simp [hx]

/-- **Proposition B.2** (`\label{prop:nonnegativity}`): on a finite graph $(X, w, \kappa, \mu)$
with $\kappa \ge 0$ and $\mu > 0$, if $\phi : \mathbb{R} \to \mathbb{R}$ is strictly increasing,
then for all $u, v : X \to \mathbb{R}$,
$\sum_{x \in X} (\Delta \Phi u(x) - \Delta \Phi v(x))\,\mathrm{sgn}(u(x) - v(x))\,\mu(x) \ge 0$.
-/
theorem prop_nonnegativity {X : Type*} [Fintype X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (u v : X → ℝ) :
    0 ≤ ∑ x : X,
      (weightedSchrodinger w κ μ (nemytskii φ u) x -
        weightedSchrodinger w κ μ (nemytskii φ v) x) * Real.sign (u x - v x) * μ x := by
  let h : X → ℝ := fun x ↦ φ (u x) - φ (v x)
  let ψ : X →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun x ↦ Real.sign (h x))
  have hgreen := green_formula_weighted (κ := κ) hw hμ (inFormalDomain_of_fintype w h) ψ
  have hsum_eq :
      (∑ x : X,
          (weightedSchrodinger w κ μ (nemytskii φ u) x -
            weightedSchrodinger w κ μ (nemytskii φ v) x) * Real.sign (u x - v x) * μ x) =
        ∑' x : X, weightedSchrodinger w κ μ h x * ψ x * μ x := by
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsub : weightedSchrodinger w κ μ (nemytskii φ u) x -
          weightedSchrodinger w κ μ (nemytskii φ v) x =
        weightedSchrodinger w κ μ h x :=
      (weightedSchrodinger_sub hw κ μ (inFormalDomain_of_fintype w _)
        (inFormalDomain_of_fintype w _) x).symm
    rw [hsub, sign_sub_eq_sign_map_sub hφ (u x) (v x)]
    simp [ψ, h]
  rw [hsum_eq, hgreen]
  refine add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun e ↦ ?_))
    (tsum_nonneg fun x ↦ ?_)
  · rw [mul_assoc]
    refine mul_nonneg (hw.nonneg e.1 e.2) ?_
    simpa [ψ] using mul_sign_sub_nonneg (h e.1) (h e.2)
  · have hsign : 0 ≤ h x * ψ x := by
      simpa [ψ, mul_comm] using Real.sign_mul_nonneg (h x)
    simpa [mul_assoc] using mul_nonneg (hκ x) hsign

/-- On a finite graph, every $u \in \ell^1(X, \mu)$ lies in $\mathrm{dom}(\mathcal{L})$. -/
theorem inGpmeDomain_of_fintype {X : Type*} [Finite X] (w : X → X → ℝ) (κ μ : X → ℝ)
    (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) (u : WeightedLp μ hμ 1) :
    InGpmeDomain w κ μ hμ φ u :=
  (inGpmeDomain_iff w κ μ hμ φ u).mpr
    ⟨inFormalDomain_of_fintype w _, memWeightedLp_of_fintype μ 1 _⟩

/-- **Corollary B.3** (`\label{cor:accretivityL-finite}`): on a finite graph with $\kappa \ge 0$,
$\mu > 0$, and strictly increasing $\phi$, the nonlinear GPME operator $\mathcal{L} = \Delta \Phi$
is accretive on $\ell^1(X, \mu)$. -/
theorem isAccretive_gpmeOp_finite {X : Type*} [Finite X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    AccretiveOperator.IsAccretive (AccretiveOperator.ofFun (gpmeOp w κ μ hμ φ)) := by
  let instF : Fintype X := Fintype.ofFinite X
  rw [AccretiveOperator.isAccretive_ofFun_iff_upperSemiInner_nonneg]
  intro u v
  refine nonneg_upperSemiInner_weightedLp_one_of_sign_tsum ?_
  rw [tsum_fintype]
  have hnonneg := @prop_nonnegativity X instF w hw κ μ hκ hμ φ hφ u v
  refine hnonneg.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [WeightedLp.sub_apply, WeightedLp.sub_apply,
    gpmeOp_apply_of_mem (inGpmeDomain_of_fintype w κ μ hμ φ u),
    gpmeOp_apply_of_mem (inGpmeDomain_of_fintype w κ μ hμ φ v)]

/-- Equivalent partial-operator formulation of Corollary B.3 (`\label{cor:accretivityL-finite}`) on
$\mathrm{dom}(\mathcal{L}) = \ell^1(X, \mu)$ for a finite graph. -/
theorem isAccretive_gpmePartialOp_univ_finite {X : Type*} [Finite X] {w : X → X → ℝ}
    (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    AccretiveOperator.IsAccretive (gpmePartialOp w κ μ hμ φ Set.univ) := by
  rw [gpmePartialOp_def, AccretiveOperator.ofPartFun_univ]
  exact isAccretive_gpmeOp_finite hw hκ hμ hφ

/-- **Corollary B.4** (`\label{cor:accretivity_lmin}`): for any graph $(X, w, \kappa, \mu)$
with $\kappa \ge 0$, $\mu > 0$, any finite subset $A \subseteq X$, and any strictly increasing
$\phi : \mathbb{R} \to \mathbb{R}$, the Dirichlet-stage approximating operator $\mathcal{L}_A$ is
accretive on $\ell^1(X, \mu)$. -/
theorem isAccretive_approxGpmeOp {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {A : Set X} (hA : A.Finite) :
    AccretiveOperator.IsAccretive
      (AccretiveOperator.ofFun (approxGpmeOp w κ μ hμ φ hA)) := by
  classical
  rw [AccretiveOperator.isAccretive_ofFun_iff_upperSemiInner_nonneg]
  intro u v
  refine nonneg_upperSemiInner_weightedLp_one_of_sign_tsum ?_
  let instF : Fintype A := hA.fintype
  have hnonneg := @prop_nonnegativity A instF (fun a b : A ↦ w a b)
    (isGraphWeight_restrict hw A) (dirichletKilling w κ A) (fun a : A ↦ μ a)
    (dirichletKilling_nonneg hw hκ A) (fun a : A ↦ hμ a) φ hφ
    (restrictToSet A u) (restrictToSet A v)
  refine hnonneg.trans_eq ?_
  rw [tsum_eq_sum (s := hA.toFinset)]
  · rw [← Finset.sum_coe_sort hA.toFinset]
    refine @Fintype.sum_equiv A (↥hA.toFinset) ℝ instF (Finset.Subtype.fintype hA.toFinset) _
      (Equiv.subtypeEquivRight (fun x ↦ hA.mem_toFinset.symm)) _ _ fun x ↦ ?_
    simp only [WeightedLp.sub_apply, approxGpmeOp_apply, Equiv.subtypeEquivRight_apply,
      Subtype.coe_mk, approxGpmeRaw_of_mem w κ μ φ (⇑u) x.2,
      approxGpmeRaw_of_mem w κ μ φ (⇑v) x.2, restrictToSet_def]
    rfl
  · intro x hx
    have hxA : x ∉ A := fun hmem ↦ hx (hA.mem_toFinset.mpr hmem)
    rw [WeightedLp.sub_apply, approxGpmeOp_apply, approxGpmeOp_apply,
      approxGpmeRaw_of_notMem w κ μ φ (⇑u) hxA, approxGpmeRaw_of_notMem w κ μ φ (⇑v) hxA,
      sub_self, zero_mul, zero_mul]

/-- Domain $\Omega \subseteq \mathrm{dom}(\mathcal{L})$ of Definition B.5 (`\label{def:Omega}`):
equals $\mathrm{dom}(\mathcal{L})$ when $X$ is finite, and consists of all
$u \in \mathrm{dom}(\mathcal{L})$ admitting a sequence $\{u_n\}_n$ with
$\mathrm{supp}(u_n) \subseteq X_n$, $u_n \to u$ in $\ell^1(X, \mu)$, and
$\mathcal{L}_n u_n \to \mathcal{L} u$ in $\ell^1(X, \mu)$ when $X$ is infinite. -/
def gpmeOmega {X : Type*} (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) : Set (WeightedLp μ hμ 1) :=
  {u | InGpmeDomain w κ μ hμ φ u ∧
    (Infinite X →
      ∃ uSeq : ℕ → WeightedLp μ hμ 1,
        (∀ n, ∀ x ∉ Xseq n, uSeq n x = 0) ∧
        Filter.Tendsto uSeq Filter.atTop (nhds u) ∧
        Filter.Tendsto (fun n ↦ approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n))
          Filter.atTop (nhds (gpmeOp w κ μ hμ φ u)))}

lemma gpmeOmega_def {X : Type*} (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) :
    gpmeOmega w κ μ hμ φ Xseq hXfin =
      {u | InGpmeDomain w κ μ hμ φ u ∧
        (Infinite X →
          ∃ uSeq : ℕ → WeightedLp μ hμ 1,
            (∀ n, ∀ x ∉ Xseq n, uSeq n x = 0) ∧
            Filter.Tendsto uSeq Filter.atTop (nhds u) ∧
            Filter.Tendsto (fun n ↦ approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n))
              Filter.atTop (nhds (gpmeOp w κ μ hμ φ u)))} :=
  rfl

@[simp, grind =]
lemma mem_gpmeOmega_iff {X : Type*} {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {Xseq : ℕ → Set X} {hXfin : ∀ n, (Xseq n).Finite}
    {u : WeightedLp μ hμ 1} :
    u ∈ gpmeOmega w κ μ hμ φ Xseq hXfin ↔
      InGpmeDomain w κ μ hμ φ u ∧
        (Infinite X →
          ∃ uSeq : ℕ → WeightedLp μ hμ 1,
            (∀ n, ∀ x ∉ Xseq n, uSeq n x = 0) ∧
            Filter.Tendsto uSeq Filter.atTop (nhds u) ∧
            Filter.Tendsto (fun n ↦ approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n))
              Filter.atTop (nhds (gpmeOp w κ μ hμ φ u))) :=
  Iff.rfl

lemma gpmeOmega_eq_of_finite {X : Type*} [Finite X] (w : X → X → ℝ) (κ μ : X → ℝ)
    (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) :
    gpmeOmega w κ μ hμ φ Xseq hXfin = {u | InGpmeDomain w κ μ hμ φ u} := by
  ext u
  simp [not_infinite_iff_finite.mpr ‹Finite X›]

lemma mem_gpmeOmega_iff_of_infinite {X : Type*} [Infinite X] {w : X → X → ℝ} {κ μ : X → ℝ}
    {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ} {Xseq : ℕ → Set X} {hXfin : ∀ n, (Xseq n).Finite}
    {u : WeightedLp μ hμ 1} :
    u ∈ gpmeOmega w κ μ hμ φ Xseq hXfin ↔
      InGpmeDomain w κ μ hμ φ u ∧
        ∃ uSeq : ℕ → WeightedLp μ hμ 1,
          (∀ n, ∀ x ∉ Xseq n, uSeq n x = 0) ∧
          Filter.Tendsto uSeq Filter.atTop (nhds u) ∧
          Filter.Tendsto (fun n ↦ approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n))
            Filter.atTop (nhds (gpmeOp w κ μ hμ φ u)) := by
  simp [‹Infinite X›]

theorem gpmeOmega_subset_inGpmeDomain {X : Type*} (w : X → X → ℝ) (κ μ : X → ℝ)
    (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) :
    gpmeOmega w κ μ hμ φ Xseq hXfin ⊆ {u | InGpmeDomain w κ μ hμ φ u} :=
  fun _ hu ↦ hu.1

/-- **Lemma B.6** (`\label{lem:FC0}`): if $\phi(0) = 0$, then every finitely supported function
$u \in C_c(X)$ belongs to $\mathrm{dom}(\mathcal{L})$. -/
theorem ofFinsupp_mem_inGpmeDomain {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    (κ : X → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (ψ : X →₀ ℝ) :
    InGpmeDomain w κ μ hμ φ (WeightedLp.ofFinsupp μ hμ 1 ψ) := by
  let η : X →₀ ℝ := ψ.mapRange φ hφ0
  have hnem : nemytskii φ (WeightedLp.ofFinsupp μ hμ 1 ψ) = ⇑η := by
    ext x
    simp [η]
  rw [inGpmeDomain_iff, hnem]
  refine ⟨inFormalDomain_finsupp w η, (memWeightedLp_one_iff hμ _).mpr ?_⟩
  have hdiag : Summable (fun x : X ↦ (weightedDegree w x + |κ x|) * |η x|) :=
    summable_of_ne_finset_zero (s := η.support) fun x hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, abs_zero, mul_zero]
  have hoff : Summable (fun x : X ↦ ∑ y ∈ η.support, w x y * |η y|) := by
    refine summable_sum fun y _ ↦ ?_
    exact ((hw.summable y).mul_right |η y|).congr fun x ↦ by rw [hw.symm x y]
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le)
    (fun x ↦ ?_) (hdiag.add hoff)
  have hmul : |weightedSchrodinger w κ μ η x| * μ x = |formalSchrodinger w κ η x| := by
    rw [weightedSchrodinger_def, abs_div, abs_of_pos (hμ x), div_mul_cancel₀ _ (hμ x).ne']
  rw [hmul, formalSchrodinger_def, formalLaplacian_eq_deg_mul_sub hw (inFormalDomain_finsupp w η) x]
  have htsum_eq : (∑' y : X, w x y * η y) = ∑ y ∈ η.support, w x y * η y :=
    tsum_eq_sum fun y hy ↦ by rw [Finsupp.notMem_support_iff.mp hy, mul_zero]
  have htsum_abs : |∑ y ∈ η.support, w x y * η y| ≤ ∑ y ∈ η.support, w x y * |η y| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hw.nonneg x y)]
  rw [htsum_eq]
  calc |weightedDegree w x * η x - (∑ y ∈ η.support, w x y * η y) + κ x * η x|
      = |(weightedDegree w x * η x + κ x * η x) - ∑ y ∈ η.support, w x y * η y| := by ring_nf
    _ ≤ |weightedDegree w x * η x + κ x * η x| + |∑ y ∈ η.support, w x y * η y| := abs_sub _ _
    _ ≤ (|weightedDegree w x * η x| + |κ x * η x|) + ∑ y ∈ η.support, w x y * |η y| :=
        add_le_add (abs_add_le _ _) htsum_abs
    _ = (weightedDegree w x + |κ x|) * |η x| + ∑ y ∈ η.support, w x y * |η y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (weightedDegree_nonneg hw x)]
        ring

private lemma exists_nat_finset_subset_of_isFiniteExhaustion {X : Type*} {Xseq : ℕ → Set X}
    (hX : IsFiniteExhaustion Xseq) (S : Finset X) :
    ∃ N : ℕ, (S : Set X) ⊆ Xseq N := by
  classical
  obtain ⟨_, hXmono, hXuniv⟩ := (isFiniteExhaustion_iff Xseq).mp hX
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    have ha : a ∈ ⋃ n, Xseq n := by rw [hXuniv]; trivial
    obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp ha
    refine ⟨max N₁ N₂, fun x hx ↦ ?_⟩
    rcases Finset.mem_coe.mp hx |> Finset.mem_insert.mp with rfl | hxS
    · exact hXmono (le_max_right N₁ N₂) hN₂
    · exact hXmono (le_max_left N₁ N₂) (hN₁ hxS)

/-- **Lemma B.7** (`\label{lem:FC}`, containment): under any finite exhaustion $X_n$ and
$\phi(0) = 0$, every finitely supported function $u \in C_c(X)$ belongs to $\Omega$. -/
theorem ofFinsupp_mem_gpmeOmega {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    (κ : X → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) (ψ : X →₀ ℝ) :
    WeightedLp.ofFinsupp μ hμ 1 ψ ∈ gpmeOmega w κ μ hμ φ Xseq hX.1 := by
  obtain ⟨hXfin, hXmono, hXuniv⟩ := (isFiniteExhaustion_iff Xseq).mp hX
  let u : WeightedLp μ hμ 1 := WeightedLp.ofFinsupp μ hμ 1 ψ
  have hu_dom : InGpmeDomain w κ μ hμ φ u := ofFinsupp_mem_inGpmeDomain hw κ hμ hφ0 ψ
  refine ⟨hu_dom, fun _ ↦ ?_⟩
  let uSeq : ℕ → WeightedLp μ hμ 1 :=
    fun n ↦ extendByZeroWeightedLp hμ 1 (hXfin n) (restrictToSet (Xseq n) u)
  have hsupp : ∀ n, ∀ x ∉ Xseq n, uSeq n x = 0 := fun n x hx ↦ by simp [uSeq, hx]
  obtain ⟨N, hN⟩ := exists_nat_finset_subset_of_isFiniteExhaustion hX ψ.support
  have huSeq_eq : ∀ n ≥ N, uSeq n = u := fun n hn ↦ by
    ext x
    by_cases hx : x ∈ Xseq n
    · rw [coe_extendByZeroWeightedLp, extendByZero_of_mem _ hx, restrictToSet_apply]
    · have hnot : x ∉ ψ.support := fun hmem ↦ hx (hXmono hn (hN hmem))
      simp [uSeq, u, hx, Finsupp.notMem_support_iff.mp hnot]
  have hconv_u : Filter.Tendsto uSeq Filter.atTop (nhds u) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (huSeq_eq n hn).symm⟩)
  have happrox_eq : ∀ n ≥ N, ∀ x ∈ Xseq n,
      approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n) x = gpmeOp w κ μ hμ φ u x := by
    intro n hn x hx
    have hvan : ∀ y ∉ Xseq n, nemytskii φ u y = 0 := fun y hy ↦ by
      have hnot : y ∉ ψ.support := fun hmem ↦ hy (hXmono hn (hN hmem))
      simp [u, Finsupp.notMem_support_iff.mp hnot, hφ0]
    have hdom_n : InFormalDomain w (nemytskii φ u) := by
      have heq : nemytskii φ u = ⇑(ψ.mapRange φ hφ0) := by ext y; simp [u]
      rw [heq]; exact inFormalDomain_finsupp w _
    have hrest : InRestrictedDomain w (Xseq n) (nemytskii φ u) :=
      inRestrictedDomain_of_inFormalDomain hdom_n hvan
    have hdir := dirichletSchrodinger_restrictToSet_eq (κ := κ) (μ := μ) hw hrest ⟨x, hx⟩
    rw [show restrictToSet (Xseq n) (nemytskii φ ⇑u) =
        nemytskii φ (restrictToSet (Xseq n) ⇑u) from rfl] at hdir
    rw [approxGpmeOp_apply, approxGpmeRaw_of_mem w κ μ φ _ hx, huSeq_eq n hn,
      gpmeOp_apply_of_mem hu_dom, hdir]
  have hnorm_lim : Filter.Tendsto
      (fun n ↦ ‖approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n) - gpmeOp w κ μ hμ φ u‖)
      Filter.atTop (nhds 0) := by
    have hf_lim :
        Filter.Tendsto
          (fun n ↦ ∑' x : X,
            |(approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n) - gpmeOp w κ μ hμ φ u) x| * μ x)
          Filter.atTop (nhds (∑' _ : X, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (gpmeOp w κ μ hμ φ u).summable_abs_mul ?_ ?_
      · intro x
        have hx_ex : x ∈ ⋃ m, Xseq m := by rw [hXuniv]; trivial
        obtain ⟨M, hM⟩ := Set.mem_iUnion.mp hx_ex
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨max N M, fun n hn ↦ ?_⟩)
        have hx_n : x ∈ Xseq n := hXmono (le_trans (le_max_right N M) hn) hM
        dsimp only
        rw [WeightedLp.sub_apply, happrox_eq n (le_trans (le_max_left N M) hn) x hx_n,
          sub_self, abs_zero, zero_mul]
      · refine Filter.eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (hμ x)]
        refine mul_le_mul_of_nonneg_right ?_ (hμ x).le
        rw [WeightedLp.sub_apply]
        by_cases hx : x ∈ Xseq n
        · rw [happrox_eq n hn x hx, sub_self, abs_zero]; exact abs_nonneg _
        · rw [approxGpmeOp_apply, approxGpmeRaw_of_notMem w κ μ φ _ hx, zero_sub, abs_neg]
    rw [tsum_zero] at hf_lim
    refine hf_lim.congr fun n ↦ ?_
    exact (approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n) - gpmeOp w κ μ hμ φ u).norm_one_eq_tsum.symm
  exact ⟨uSeq, hsupp, hconv_u, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim⟩

/-- **Lemma B.7** (`\label{lem:FC}`): under any finite exhaustion $X_n$ and $\phi(0) = 0$,
$\Omega$ is dense in $\ell^1(X, \mu)$, i.e. $\overline{\Omega} = \ell^1(X, \mu)$. -/
theorem closure_gpmeOmega_eq_univ {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    (κ : X → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) :
    closure (gpmeOmega w κ μ hμ φ Xseq hX.1) = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  have hdense :=
    (WeightedLp.denseRange_ofFinsupp (μ := μ) (hμ := hμ) (p := 1) ENNReal.one_ne_top).closure_range
  rw [← hdense]
  refine closure_mono ?_
  rintro _ ⟨ψ, rfl⟩
  exact ofFinsupp_mem_gpmeOmega hw κ hμ hφ0 hX ψ

/-- Density of $\mathrm{dom}(\mathcal{L})$ in $\ell^1(X, \mu)$ when $\phi(0) = 0$:
$\overline{\mathrm{dom}(\mathcal{L})} = \ell^1(X, \mu)$. -/
theorem closure_inGpmeDomain_eq_univ {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    (κ : X → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) :
    closure {u : WeightedLp μ hμ 1 | InGpmeDomain w κ μ hμ φ u} = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  have hdense :=
    (WeightedLp.denseRange_ofFinsupp (μ := μ) (hμ := hμ) (p := 1) ENNReal.one_ne_top).closure_range
  rw [← hdense]
  refine closure_mono ?_
  rintro _ ⟨ψ, rfl⟩
  exact ofFinsupp_mem_inGpmeDomain hw κ hμ hφ0 ψ

/-- **Lemma B.8** (`\label{lem:L_Omega_accretive}`): for any graph $(X, w, \kappa, \mu)$ with
$\kappa \ge 0$, $\mu > 0$, strictly increasing $\phi$, and any finite sets $X_n$, the restricted
operator $\mathcal{L}|_\Omega$ is accretive on $\ell^1(X, \mu)$. -/
theorem isAccretive_gpmePartialOp_omega {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) :
    AccretiveOperator.IsAccretive
      (gpmePartialOp w κ μ hμ φ (gpmeOmega w κ μ hμ φ Xseq hXfin)) := by
  by_cases hfin : Finite X
  · have hacc := isAccretive_gpmeOp_finite hw hκ hμ hφ
    refine hacc.mono fun u z hz ↦ ?_
    rw [mem_gpmePartialOp_iff] at hz
    rw [AccretiveOperator.mem_ofFun_iff]
    exact hz.2
  · have hinf : Infinite X := not_finite_iff_infinite.mp hfin
    refine AccretiveOperator.isAccretive_of_approx (l := Filter.atTop)
      (Aseq := fun n ↦ AccretiveOperator.ofFun (approxGpmeOp w κ μ hμ φ (hXfin n)))
      (fun n ↦ isAccretive_approxGpmeOp hw hκ hμ hφ (hXfin n)) ?_
    intro u z hz
    rw [mem_gpmePartialOp_iff] at hz
    obtain ⟨_, uSeq, _, hconv_u, hconv_L⟩ := (@mem_gpmeOmega_iff_of_infinite _ hinf w κ μ hμ φ Xseq
      hXfin u).mp hz.1
    refine ⟨uSeq, fun n ↦ approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n), fun _ ↦ rfl, hconv_u, ?_⟩
    simpa [hz.2] using hconv_L

/-- Minimal GPME operator $\mathcal{L}_{\min} \coloneqq \mathcal{L}|_{C_c(X)}$ on
$\ell^1(X, \mu)$ (`\label{rem:Omega_Lmin}`). -/
noncomputable def gpmeMinimalOp {X : Type*} (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (φ : ℝ → ℝ) : WeightedLp μ hμ 1 → Set (WeightedLp μ hμ 1) :=
  gpmePartialOp w κ μ hμ φ (Set.range (WeightedLp.ofFinsupp μ hμ 1))

lemma gpmeMinimalOp_def {X : Type*} (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (φ : ℝ → ℝ) :
    gpmeMinimalOp w κ μ hμ φ =
      gpmePartialOp w κ μ hμ φ (Set.range (WeightedLp.ofFinsupp μ hμ 1)) := rfl

@[simp, grind =]
lemma mem_gpmeMinimalOp_iff {X : Type*} {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {u z : WeightedLp μ hμ 1} :
    z ∈ gpmeMinimalOp w κ μ hμ φ u ↔
      (∃ ψ : X →₀ ℝ, WeightedLp.ofFinsupp μ hμ 1 ψ = u) ∧ z = gpmeOp w κ μ hμ φ u := by
  simp [gpmeMinimalOp_def, mem_gpmePartialOp_iff]

/-- Graph-closure domain $\Omega'$ of $\mathcal{L}_{\min}$ (`\label{rem:Omega_Lmin}`):
all $u \in \mathrm{dom}(\mathcal{L})$ admitting $u_n \in C_c(X)$ with $u_n \to u$ and
$\mathcal{L}_{\min} u_n \to \mathcal{L} u$ in $\ell^1(X, \mu)$. -/
def gpmeOmegaMinimal {X : Type*} (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (φ : ℝ → ℝ) : Set (WeightedLp μ hμ 1) :=
  {u | InGpmeDomain w κ μ hμ φ u ∧ ∃ ψSeq : ℕ → (X →₀ ℝ),
    Filter.Tendsto (fun n ↦ WeightedLp.ofFinsupp μ hμ 1 (ψSeq n)) Filter.atTop (nhds u) ∧
    Filter.Tendsto (fun n ↦ gpmeOp w κ μ hμ φ (WeightedLp.ofFinsupp μ hμ 1 (ψSeq n)))
      Filter.atTop (nhds (gpmeOp w κ μ hμ φ u))}

lemma gpmeOmegaMinimal_def {X : Type*} (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (φ : ℝ → ℝ) :
    gpmeOmegaMinimal w κ μ hμ φ =
      {u | InGpmeDomain w κ μ hμ φ u ∧ ∃ ψSeq : ℕ → (X →₀ ℝ),
        Filter.Tendsto (fun n ↦ WeightedLp.ofFinsupp μ hμ 1 (ψSeq n)) Filter.atTop (nhds u) ∧
        Filter.Tendsto (fun n ↦ gpmeOp w κ μ hμ φ (WeightedLp.ofFinsupp μ hμ 1 (ψSeq n)))
          Filter.atTop (nhds (gpmeOp w κ μ hμ φ u))} := rfl

@[simp, grind =]
lemma mem_gpmeOmegaMinimal_iff {X : Type*} {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {u : WeightedLp μ hμ 1} :
    u ∈ gpmeOmegaMinimal w κ μ hμ φ ↔
      InGpmeDomain w κ μ hμ φ u ∧ ∃ ψSeq : ℕ → (X →₀ ℝ),
        Filter.Tendsto (fun n ↦ WeightedLp.ofFinsupp μ hμ 1 (ψSeq n)) Filter.atTop (nhds u) ∧
        Filter.Tendsto (fun n ↦ gpmeOp w κ μ hμ φ (WeightedLp.ofFinsupp μ hμ 1 (ψSeq n)))
          Filter.atTop (nhds (gpmeOp w κ μ hμ φ u)) := Iff.rfl

theorem gpmeOmegaMinimal_subset_inGpmeDomain {X : Type*} (w : X → X → ℝ) (κ μ : X → ℝ)
    (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) :
    gpmeOmegaMinimal w κ μ hμ φ ⊆ {u | InGpmeDomain w κ μ hμ φ u} := fun _ hu ↦ hu.1

/-- Accretivity of the minimal operator $\mathcal{L}_{\min} = \mathcal{L}|_{C_c(X)}$
(`\label{rem:Omega_Lmin}`). -/
theorem isAccretive_gpmeMinimal {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hφ0 : φ 0 = 0) :
    AccretiveOperator.IsAccretive (gpmeMinimalOp w κ μ hμ φ) := by
  classical
  rw [gpmeMinimalOp_def, gpmePartialOp_def,
    AccretiveOperator.isAccretive_ofPartFun_iff_upperSemiInner_nonneg]
  rintro _ ⟨ψ₁, rfl⟩ _ ⟨ψ₂, rfl⟩
  let u₁ := WeightedLp.ofFinsupp μ hμ 1 ψ₁
  let u₂ := WeightedLp.ofFinsupp μ hμ 1 ψ₂
  refine nonneg_upperSemiInner_weightedLp_one_of_sign_tsum ?_
  let S : Finset X := ψ₁.support ∪ ψ₂.support
  let A : Set X := (S : Set X)
  have hnonneg := prop_nonnegativity (isGraphWeight_restrict hw A)
    (dirichletKilling_nonneg hw hκ A) (fun a : A ↦ hμ a) hφ
    (restrictToSet A u₁) (restrictToSet A u₂)
  refine hnonneg.trans_eq ?_
  have hvan₁ : ∀ x ∉ A, nemytskii φ u₁ x = 0 := fun x hx ↦ by
    have hx1 : x ∉ ψ₁.support := fun h ↦ hx (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
    simp [u₁, Finsupp.notMem_support_iff.mp hx1, hφ0]
  have hvan₂ : ∀ x ∉ A, nemytskii φ u₂ x = 0 := fun x hx ↦ by
    have hx2 : x ∉ ψ₂.support := fun h ↦ hx (Finset.mem_coe.mpr (Finset.mem_union_right _ h))
    simp [u₂, Finsupp.notMem_support_iff.mp hx2, hφ0]
  have hdom₁ : InGpmeDomain w κ μ hμ φ u₁ := ofFinsupp_mem_inGpmeDomain hw κ hμ hφ0 ψ₁
  have hdom₂ : InGpmeDomain w κ μ hμ φ u₂ := ofFinsupp_mem_inGpmeDomain hw κ hμ hφ0 ψ₂
  have hrest₁ := inRestrictedDomain_of_inFormalDomain hdom₁.1 hvan₁
  have hrest₂ := inRestrictedDomain_of_inFormalDomain hdom₂.1 hvan₂
  rw [tsum_eq_sum (s := S)]
  · rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdir₁ := dirichletSchrodinger_restrictToSet_eq (κ := κ) (μ := μ) hw hrest₁ x
    have hdir₂ := dirichletSchrodinger_restrictToSet_eq (κ := κ) (μ := μ) hw hrest₂ x
    rw [show restrictToSet A (nemytskii φ ⇑u₁) =
        nemytskii φ (restrictToSet A ⇑u₁) from rfl] at hdir₁
    rw [show restrictToSet A (nemytskii φ ⇑u₂) =
        nemytskii φ (restrictToSet A ⇑u₂) from rfl] at hdir₂
    simp only [WeightedLp.sub_apply]
    rw [gpmeOp_apply_of_mem hdom₁, gpmeOp_apply_of_mem hdom₂, ← hdir₁, ← hdir₂]
    rfl
  · intro x hx
    have hx1 : x ∉ ψ₁.support := fun h ↦ hx (Finset.mem_union_left _ h)
    have hx2 : x ∉ ψ₂.support := fun h ↦ hx (Finset.mem_union_right _ h)
    have hu1x : u₁ x = 0 := by simp [u₁, Finsupp.notMem_support_iff.mp hx1]
    have hu2x : u₂ x = 0 := by simp [u₂, Finsupp.notMem_support_iff.mp hx2]
    rw [WeightedLp.sub_apply, WeightedLp.sub_apply, hu1x, hu2x, sub_self, Real.sign_zero,
      mul_zero, zero_mul]

/-- Accretivity of $\mathcal{L}|_{\Omega'}$ on the minimal closure domain $\Omega'$
(`\label{rem:Omega_Lmin}`). -/
theorem isAccretive_gpmePartialOp_omegaMinimal {X : Type*} {w : X → X → ℝ}
    (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    {φ : ℝ → ℝ} (hφ : StrictMono φ) (hφ0 : φ 0 = 0) :
    AccretiveOperator.IsAccretive (gpmePartialOp w κ μ hμ φ (gpmeOmegaMinimal w κ μ hμ φ)) := by
  refine AccretiveOperator.isAccretive_of_approx (ι := ℕ) (l := Filter.atTop)
    (Aseq := fun _ ↦ gpmeMinimalOp w κ μ hμ φ)
    (fun _ ↦ isAccretive_gpmeMinimal hw hκ hμ hφ hφ0) ?_
  intro u z hz
  rw [mem_gpmePartialOp_iff] at hz
  obtain ⟨_, ψSeq, hconv_u, hconv_L⟩ := mem_gpmeOmegaMinimal_iff.mp hz.1
  refine ⟨fun n ↦ WeightedLp.ofFinsupp μ hμ 1 (ψSeq n),
    fun n ↦ gpmeOp w κ μ hμ φ (WeightedLp.ofFinsupp μ hμ 1 (ψSeq n)),
    fun n ↦ ?_, hconv_u, ?_⟩
  · rw [mem_gpmeMinimalOp_iff]
    exact ⟨⟨ψSeq n, rfl⟩, rfl⟩
  · simpa [hz.2] using hconv_L

/-- Exact pointwise mismatch formula for $(\mathrm{id} + \lambda \mathcal{L}_{\min}) u_n - g$
when $\mathrm{supp}(u_n) \subseteq A$, $\phi(0) = 0$, and $(\mathrm{id} + \lambda \mathcal{L}_A)
u_n = g$ on $A$ (`\label{rem:Omega_Lmin}`): zero on $A$, and
$-((\lambda / \mu(x)) \sum_{y \in A} w(x, y)\,\phi(u_n(y)) + g(x))$ on $X \setminus A$. -/
theorem approxGpmeMinimal_sub_apply {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    (κ : X → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    {A : Set X} (hA : A.Finite) {ψ : X →₀ ℝ} (hzero : ∀ x ∉ A, ψ x = 0)
    (g : X → ℝ) (t : ℝ)
    (hsol : ∀ x ∈ A,
      (WeightedLp.ofFinsupp μ hμ 1 ψ +
        t • approxGpmeOp w κ μ hμ φ hA (WeightedLp.ofFinsupp μ hμ 1 ψ)) x = g x) :
    (∀ x ∈ A,
      (WeightedLp.ofFinsupp μ hμ 1 ψ +
        t • gpmeOp w κ μ hμ φ (WeightedLp.ofFinsupp μ hμ 1 ψ)) x - g x = 0) ∧
    (∀ x ∉ A,
      (WeightedLp.ofFinsupp μ hμ 1 ψ +
        t • gpmeOp w κ μ hμ φ (WeightedLp.ofFinsupp μ hμ 1 ψ)) x - g x =
        -((t / μ x) * (∑ y ∈ hA.toFinset, w x y * φ (ψ y)) + g x)) := by
  let u := WeightedLp.ofFinsupp μ hμ 1 ψ
  have hdom : InGpmeDomain w κ μ hμ φ u := ofFinsupp_mem_inGpmeDomain hw κ hμ hφ0 ψ
  have hvan : ∀ x ∉ A, nemytskii φ u x = 0 := fun x hx ↦ by
    simp [u, hzero x hx, hφ0]
  have hrest : InRestrictedDomain w A (nemytskii φ u) :=
    inRestrictedDomain_of_inFormalDomain hdom.1 hvan
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hdir := dirichletSchrodinger_restrictToSet_eq (κ := κ) (μ := μ) hw hrest ⟨x, hx⟩
    rw [show restrictToSet A (nemytskii φ ⇑u) = nemytskii φ (restrictToSet A ⇑u) from rfl] at hdir
    have heq_op : gpmeOp w κ μ hμ φ u x = approxGpmeOp w κ μ hμ φ hA u x := by
      rw [gpmeOp_apply_of_mem hdom, approxGpmeOp_apply, approxGpmeRaw_of_mem w κ μ φ _ hx, hdir]
    have hs := hsol x hx
    simp only [WeightedLp.add_apply, WeightedLp.smul_apply] at hs ⊢
    rw [heq_op, hs, sub_self]
  · have hux : u x = 0 := by simp [u, hzero x hx]
    have hφux : φ (u x) = 0 := by rw [hux, hφ0]
    have htsum : (∑' y : X, w x y * (nemytskii φ u x - nemytskii φ u y)) =
        -(∑ y ∈ hA.toFinset, w x y * φ (ψ y)) := by
      rw [tsum_eq_sum (s := hA.toFinset)]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp [u, hux, hφ0]
      · intro y hy
        have hyA : y ∉ A := by simpa using hy
        simp [u, hux, hzero y hyA, hφ0]
    have hLp : gpmeOp w κ μ hμ φ u x = -(∑ y ∈ hA.toFinset, w x y * φ (ψ y)) / μ x := by
      rw [gpmeOp_apply_of_mem hdom, weightedSchrodinger_def, formalSchrodinger_def,
        formalLaplacian_def, htsum, nemytskii_apply, hφux, mul_zero, add_zero]
    simp only [WeightedLp.add_apply, WeightedLp.smul_apply]
    rw [hux, hLp]
    ring

/-- Modulus version of `approxGpmeMinimal_sub_apply` (`\label{rem:Omega_Lmin}`). -/
theorem abs_approxGpmeMinimal_sub_apply {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    (κ : X → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    {A : Set X} (hA : A.Finite) {ψ : X →₀ ℝ} (hzero : ∀ x ∉ A, ψ x = 0)
    (g : X → ℝ) (t : ℝ)
    (hsol : ∀ x ∈ A,
      (WeightedLp.ofFinsupp μ hμ 1 ψ +
        t • approxGpmeOp w κ μ hμ φ hA (WeightedLp.ofFinsupp μ hμ 1 ψ)) x = g x) :
    (∀ x ∈ A,
      |(WeightedLp.ofFinsupp μ hμ 1 ψ +
        t • gpmeOp w κ μ hμ φ (WeightedLp.ofFinsupp μ hμ 1 ψ)) x - g x| = 0) ∧
    (∀ x ∉ A,
      |(WeightedLp.ofFinsupp μ hμ 1 ψ +
        t • gpmeOp w κ μ hμ φ (WeightedLp.ofFinsupp μ hμ 1 ψ)) x - g x| =
        |(t / μ x) * (∑ y ∈ hA.toFinset, w x y * φ (ψ y)) + g x|) := by
  obtain ⟨h1, h2⟩ := approxGpmeMinimal_sub_apply hw κ hμ hφ0 hA hzero g t hsol
  exact ⟨fun x hx ↦ by rw [h1 x hx, abs_zero], fun x hx ↦ by rw [h2 x hx, abs_neg]⟩

end AppendixB

end Papers.arxiv_2112_01733.GPME
