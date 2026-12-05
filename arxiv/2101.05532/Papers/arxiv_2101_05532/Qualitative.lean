module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import Papers.arxiv_2101_05532.Basic

import PaperLib.Analysis.ODE.Bendixson
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Stationary Points, Positive Invariance, and Global Existence

Formalization of Lemma 3.1 (``), parts (a)–(c), and Figure 1 equilibrium
classification of Eilertsen, Roussel, Schnell, and Walcher (`arXiv:2101.05532` v1,
`openMM1.tex`, §3.1):

1. **Part (a)** (`infinite_stationarySet_iff`): nonnegative parameters admit infinitely many
   stationary points iff $(k_0 = 0 \land k_1 = 0) \lor (k_0 = 0 \land e_T = 0) \lor
   (k_0 = 0 \land k_2 = 0)$.
2. **Part (b)**: finite stationary sets are `Set.Subsingleton`; uniqueness holds iff `r.IsGeneric`
   at $P_0 = (\widehat{s}, \widehat{c})$. For positive rates, $P_0$ is an attracting node in the
   open first quadrant iff $k_2 e_T - k_0 > 0$, and a hyperbolic saddle in the open second quadrant
   iff $k_2 e_T - k_0 < 0$ (with Figure 1 benchmarks `exSubcritical` at $(20, 5/6)$ and
   `exSupercritical` at $(-28, 7/6)$).
3. **Part (c)**: for nonnegative parameters, `firstQuadrant` is positively invariant with unique
   global forward solutions satisfying $s(t) + c(t) \le s_0 + c_0 + k_0 t$, `r.invariantStrip` is
   positively invariant, and entry into `r.invariantStrip` holds under $k_{-1} + k_2 > 0$ and
   $e_T > 0$ (while failing when $e_T = 0$ and $c(0) > 0$).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.stationarySet`, `infinite_stationarySet_iff`,
  `finite_stationarySet_subsingleton`, `stationarySet_eq_singleton_of_isGeneric`,
  `existsUnique_stationaryPt_iff`, `stationaryPt_quadrant_iff`, `hasFDerivAt_field_prodMatrixCLM`,
  `stationaryPt_attracting_node`, `stationaryPt_saddle`,
  `exSubcritical_stationaryPt_attracting_node`, `exSupercritical_stationaryPt_saddle`.
* `Papers.arxiv_2101_05532.ReactionRates.locallyLipschitzOn_field`,
  `mem_firstQuadrant_of_isLocalForwardODESol`, `isPositivelyInvariant_firstQuadrant`,
  `sum_le_add_k0_mul_of_isLocalForwardODESol`, `existsUnique_globalForward_firstQuadrant`,
  `isPositivelyInvariant_invariantStrip`, `exists_time_mem_invariantStrip`,
  `pos_snd_of_eT_zero`, `strip_entry_fails_when_eT_zero`.

## Source correspondence

* `openMM1.tex` §3.1, `` (lines 259–289): Part (a) `infinite_stationarySet_iff`;
  Part (b) `finite_stationarySet_subsingleton`, `stationarySet_eq_singleton_of_isGeneric`,
  `existsUnique_stationaryPt_iff`, `stationaryPt_quadrant_iff`, `stationaryPt_attracting_node`,
  `stationaryPt_saddle`; Part (c) `isPositivelyInvariant_firstQuadrant`,
  `existsUnique_globalForward_firstQuadrant`, `isPositivelyInvariant_invariantStrip`,
  `exists_time_mem_invariantStrip`.
* `openMM1.tex` §2, Figure 1 (lines 232–240): `exSubcritical_stationaryPt_attracting_node`,
  `exSupercritical_stationaryPt_saddle`.

## Formalization Notes

* `openMM1.tex` §3.1, Lemma `` part (c) (line 282): finite-time entry into
  $\{c \le e_T\}$ requires $e_T > 0$ in addition to $k_{-1} + k_2 > 0$; when $e_T = 0$ and
  $c(0) > 0$, every global forward solution in `firstQuadrant` satisfies $c(t) > 0$ for all
  $t \ge 0$ (`pos_snd_of_eT_zero`, `strip_entry_fails_when_eT_zero`, and
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Matrix ODE Set Topology

namespace ReactionRates

/-- The set of stationary points $\{(s, c) \in \mathbb{R}^2 \mid \dot{s}(s, c) = 0,\;
\dot{c}(s, c) = 0\}$ of the open Michaelis--Menten system. -/
def stationarySet (r : ReactionRates) : Set (ℝ × ℝ) := {x | r.field x = 0}

theorem stationarySet_def (r : ReactionRates) :
    r.stationarySet = {x : ℝ × ℝ | r.field x = 0} := by rfl

theorem mem_stationarySet_iff_field {r : ReactionRates} {x : ℝ × ℝ} :
    x ∈ r.stationarySet ↔ r.field x = 0 := by rfl

@[simp, grind =]
theorem mem_stationarySet_iff {r : ReactionRates} {x : ℝ × ℝ} :
    x ∈ r.stationarySet ↔ r.sDot x.1 x.2 = 0 ∧ r.cDot x.1 x.2 = 0 := by
  simp only [stationarySet, mem_ofPred_eq, field_apply, Prod.mk_eq_zero]

/-- Equivalent algebraic characterization of stationary points via `k2 * c = k0` and
`cDot = 0`. -/
theorem mem_stationarySet_iff_k2_mul {r : ReactionRates} {s c : ℝ} :
    (s, c) ∈ r.stationarySet ↔
      r.k2 * c = r.k0 ∧ r.k1 * (r.eT - c) * s = (r.km1 + r.k2) * c := by
  rw [mem_stationarySet_iff]
  constructor
  · rintro ⟨hs, hc⟩
    have hsum := r.sDot_add_cDot s c
    rw [hs, hc, add_zero] at hsum
    exact ⟨by linarith, by rw [cDot_apply] at hc; linarith⟩
  · rintro ⟨hk, hc⟩
    exact ⟨by rw [sDot_apply]; linarith, by rw [cDot_apply]; linarith⟩

/-! ### Lemma 3.1(a): Classification of Infinite Stationary Sets -/

private theorem subsingleton_stationarySet_of_not_deg {r : ReactionRates} (hr : r.IsNonneg)
    (h1 : ¬ (r.k0 = 0 ∧ r.k1 = 0)) (h2 : ¬ (r.k0 = 0 ∧ r.eT = 0))
    (h3 : ¬ (r.k0 = 0 ∧ r.k2 = 0)) : r.stationarySet.Subsingleton := by
  rw [isNonneg_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  rintro ⟨s₁, c₁⟩ hmem₁ ⟨s₂, c₂⟩ hmem₂
  rw [mem_stationarySet_iff_k2_mul] at hmem₁ hmem₂
  by_cases hk2_0 : r.k2 = 0
  · have hk0_ne : r.k0 ≠ 0 := fun h0 ↦ h3 ⟨h0, hk2_0⟩
    rw [hk2_0, zero_mul] at hmem₁
    exact absurd hmem₁.1.symm hk0_ne
  · have hc_eq : c₁ = c₂ := mul_left_cancel₀ hk2_0 (hmem₁.1.trans hmem₂.1.symm)
    subst hc_eq
    by_cases hk1_0 : r.k1 = 0
    · have hk0_ne : r.k0 ≠ 0 := fun h0 ↦ h1 ⟨h0, hk1_0⟩
      rw [hk1_0, zero_mul, zero_mul] at hmem₁
      have h0pos : 0 < r.k0 := lt_of_le_of_ne hk0 hk0_ne.symm
      have h2pos : 0 < r.k2 := lt_of_le_of_ne hk2 (Ne.symm hk2_0)
      have hc_pos : 0 < c₁ := by nlinarith [hmem₁.1]
      nlinarith [hmem₁.2]
    · by_cases heTc : r.eT - c₁ = 0
      · rw [heTc, mul_zero, zero_mul] at hmem₁
        have h2pos : 0 < r.k2 := lt_of_le_of_ne hk2 (Ne.symm hk2_0)
        have hc0 : c₁ = 0 := by nlinarith [hmem₁.2]
        have heT0 : r.eT = 0 := by linarith
        have hk00 : r.k0 = 0 := by rw [← hmem₁.1, hc0, mul_zero]
        exact absurd ⟨hk00, heT0⟩ h2
      · have hs_eq : s₁ = s₂ := by
          have hne : r.k1 * (r.eT - c₁) ≠ 0 := mul_ne_zero hk1_0 heTc
          exact mul_left_cancel₀ hne (hmem₁.2.trans hmem₂.2.symm)
        rw [hs_eq]

/-- **Lemma 3.1(a)**: Under nonnegative parameters $k_0, e_T, k_1, k_2, k_{-1} \ge 0$, the open
Michaelis--Menten system admits infinitely many stationary points in $\mathbb{R}^2$ if and only if
$k_0 = k_1 = 0$, or $k_0 = e_T = 0$, or $k_0 = k_2 = 0$. -/
theorem infinite_stationarySet_iff {r : ReactionRates} (hr : r.IsNonneg) :
    r.stationarySet.Infinite ↔
      (r.k0 = 0 ∧ r.k1 = 0) ∨ (r.k0 = 0 ∧ r.eT = 0) ∨ (r.k0 = 0 ∧ r.k2 = 0) := by
  constructor
  · intro hinf
    by_contra hnot
    push Not at hnot
    exact hinf (subsingleton_stationarySet_of_not_deg hr
      (fun ⟨a, b⟩ ↦ hnot.1 a b) (fun ⟨a, b⟩ ↦ hnot.2.1 a b) (fun ⟨a, b⟩ ↦ hnot.2.2 a b)).finite
  · rw [isNonneg_iff] at hr
    rcases hr with ⟨_, _, hk1, _, hkm1⟩
    rintro (⟨hk0_0, hk1_0⟩ | ⟨hk0_0, heT_0⟩ | ⟨hk0_0, hk2_0⟩)
    · refine Set.infinite_of_injective_forall_mem (f := fun s : ℝ ↦ (s, (0 : ℝ)))
        (fun _ _ h ↦ (Prod.mk.inj h).1) fun s ↦ ?_
      rw [mem_stationarySet_iff_k2_mul, hk0_0, hk1_0]; simp
    · refine Set.infinite_of_injective_forall_mem (f := fun s : ℝ ↦ (s, (0 : ℝ)))
        (fun _ _ h ↦ (Prod.mk.inj h).1) fun s ↦ ?_
      rw [mem_stationarySet_iff_k2_mul, hk0_0, heT_0]; simp
    · by_cases hk1_0 : r.k1 = 0
      · refine Set.infinite_of_injective_forall_mem (f := fun s : ℝ ↦ (s, (0 : ℝ)))
          (fun _ _ h ↦ (Prod.mk.inj h).1) fun s ↦ ?_
        rw [mem_stationarySet_iff_k2_mul, hk0_0, hk1_0]; simp
      · have hk1_pos : 0 < r.k1 := lt_of_le_of_ne hk1 (Ne.symm hk1_0)
        refine Set.infinite_of_injective_forall_mem
          (f := fun n : ℕ ↦
            ((n : ℝ) + 1, r.k1 * r.eT * ((n : ℝ) + 1) / (r.k1 * ((n : ℝ) + 1) + r.km1)))
          (fun a b h ↦ Nat.cast_injective (add_right_cancel (congrArg Prod.fst h))) fun n ↦ ?_
        rw [mem_stationarySet_iff_k2_mul, hk0_0, hk2_0]
        have hden : 0 < r.k1 * ((n : ℝ) + 1) + r.km1 := by positivity
        exact ⟨by ring, by field_simp [hden.ne']; ring⟩

/-! ### Lemma 3.1(b): Uniqueness, Quadrant Location, and Stability Classification of $P_0$ -/

/-- **Lemma 3.1(b), part 1**: If the stationary set in $\mathbb{R}^2$ is finite (for nonnegative
parameters), then it has at most one element (`Set.Subsingleton`). -/
theorem finite_stationarySet_subsingleton {r : ReactionRates} (hr : r.IsNonneg)
    (hfin : r.stationarySet.Finite) : r.stationarySet.Subsingleton := by
  have hnotinf : ¬ r.stationarySet.Infinite := hfin.not_infinite
  rw [infinite_stationarySet_iff hr] at hnotinf
  push Not at hnotinf
  exact subsingleton_stationarySet_of_not_deg hr
    (fun ⟨a, b⟩ ↦ hnotinf.1 a b) (fun ⟨a, b⟩ ↦ hnotinf.2.1 a b)
    (fun ⟨a, b⟩ ↦ hnotinf.2.2 a b)

/-- Under the genericity conditions \eqref{genercond}, $P_0 = (\widehat{s}, \widehat{c})$ is the
unique stationary point of system \eqref{mmo} in $\mathbb{R}^2$. -/
theorem stationarySet_eq_singleton_of_isGeneric {r : ReactionRates} (hgen : r.IsGeneric) :
    r.stationarySet = {r.stationaryPt} := by
  rw [isGeneric_iff] at hgen
  rcases hgen with ⟨hk1, hk2, hcap⟩
  ext ⟨s, c⟩
  simp only [mem_stationarySet_iff_k2_mul, mem_singleton_iff, Prod.ext_iff,
    stationaryPt_fst, stationaryPt_snd]
  constructor
  · rintro ⟨hk, hc⟩
    have hc_eq : c = r.k0 / r.k2 := (eq_div_iff hk2).mpr (by linarith)
    refine ⟨?_, hc_eq⟩
    rw [hc_eq] at hc
    have hprod : r.k1 * (r.k2 * r.eT - r.k0) ≠ 0 := mul_ne_zero hk1 hcap
    rw [eq_div_iff hprod]
    have hc' := congrArg (· * r.k2) hc
    field_simp [hk2] at hc'
    linarith
  · rintro ⟨hs, hc⟩
    rw [hs, hc]
    have hprod : r.k1 * (r.k2 * r.eT - r.k0) ≠ 0 := mul_ne_zero hk1 hcap
    have h1 : r.k1 * (r.eT - r.k0 / r.k2) = r.k1 * (r.k2 * r.eT - r.k0) / r.k2 := by
      field_simp [hk2]
    refine ⟨by rw [mul_div_cancel₀ _ hk2], ?_⟩
    rw [h1, div_mul_div_comm,
      show r.k1 * (r.k2 * r.eT - r.k0) * ((r.km1 + r.k2) * r.k0) =
        ((r.km1 + r.k2) * r.k0) * (r.k1 * (r.k2 * r.eT - r.k0)) by ring,
      mul_div_mul_right _ _ hprod, mul_div_assoc]

/-- **Lemma 3.1(b), part 2**: There exists a unique stationary point in $\mathbb{R}^2$
if and only if the genericity conditions $k_1 \neq 0$, $k_2 \neq 0$, and $k_2 e_T - k_0 \neq 0$
hold (under nonnegative parameters). -/
theorem existsUnique_stationaryPt_iff {r : ReactionRates} (hr : r.IsNonneg) :
    (∃! x : ℝ × ℝ, x ∈ r.stationarySet) ↔ r.IsGeneric := by
  constructor
  · rintro ⟨⟨s₀, c₀⟩, hmem, huniq⟩
    have hfin : r.stationarySet.Finite :=
      Set.Subsingleton.finite fun x hx y hy ↦ (huniq x hx).trans (huniq y hy).symm
    have hnotinf : ¬ r.stationarySet.Infinite := hfin.not_infinite
    rw [infinite_stationarySet_iff hr] at hnotinf
    push Not at hnotinf
    rcases hnotinf with ⟨h1, h2, h3⟩
    rw [isNonneg_iff] at hr
    rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
    rw [mem_stationarySet_iff_k2_mul] at hmem
    have hk2_ne : r.k2 ≠ 0 := fun hk2_0 ↦ by
      rw [hk2_0, zero_mul] at hmem; exact h3 hmem.1.symm hk2_0
    have hk1_ne : r.k1 ≠ 0 := fun hk1_0 ↦ by
      rw [hk1_0, zero_mul, zero_mul] at hmem
      have hk2_pos : 0 < r.k2 := lt_of_le_of_ne hk2 (Ne.symm hk2_ne)
      have hc0 : c₀ = 0 := by nlinarith [hmem.2]
      exact h1 (by rw [← hmem.1, hc0, mul_zero]) hk1_0
    have hcap_ne : r.k2 * r.eT - r.k0 ≠ 0 := fun hcap_0 ↦ by
      have hceT : c₀ = r.eT := mul_left_cancel₀ hk2_ne (by linarith [hmem.1])
      rw [hceT, sub_self, mul_zero, zero_mul] at hmem
      have hk2_pos : 0 < r.k2 := lt_of_le_of_ne hk2 (Ne.symm hk2_ne)
      have heT0 : r.eT = 0 := by nlinarith [hmem.2]
      exact h2 (by rw [← hmem.1, heT0, mul_zero]) heT0
    exact isGeneric_iff.mpr ⟨hk1_ne, hk2_ne, hcap_ne⟩
  · intro hgen
    refine ⟨r.stationaryPt, ?_, fun x hx ↦ ?_⟩
    · rw [stationarySet_eq_singleton_of_isGeneric hgen]; exact mem_singleton _
    · rw [stationarySet_eq_singleton_of_isGeneric hgen] at hx; exact mem_singleton_iff.mp hx

/-- **Lemma 3.1(b), part 3**: For positive parameters satisfying \eqref{genercond}, $P_0$ lies in
the open first quadrant ($\widehat{s} > 0, \widehat{c} > 0$) iff $k_2 e_T - k_0 > 0$, and in the
open second quadrant ($\widehat{s} < 0, \widehat{c} > 0$) iff $k_2 e_T - k_0 < 0$. -/
theorem stationaryPt_quadrant_iff {r : ReactionRates} (hr : r.IsPos) (hgen : r.IsGeneric) :
    ((0 < r.stationaryPt.1 ∧ 0 < r.stationaryPt.2) ↔ 0 < r.k2 * r.eT - r.k0) ∧
    ((r.stationaryPt.1 < 0 ∧ 0 < r.stationaryPt.2) ↔ r.k2 * r.eT - r.k0 < 0) := by
  rw [isPos_iff] at hr; rw [isGeneric_iff] at hgen
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hchat : 0 < r.stationaryPt.2 := by rw [stationaryPt_snd]; exact div_pos hk0 hk2
  have hnum : 0 < (r.km1 + r.k2) * r.k0 := mul_pos (by linarith) hk0
  constructor
  · simp only [hchat, and_true, stationaryPt_fst]
    constructor
    · intro hs
      by_contra hle
      have hneg : r.k2 * r.eT - r.k0 < 0 := lt_of_le_of_ne (not_lt.mp hle) hgen.2.2
      have : (r.km1 + r.k2) * r.k0 / (r.k1 * (r.k2 * r.eT - r.k0)) < 0 :=
        div_neg_of_pos_of_neg hnum (mul_neg_of_pos_of_neg hk1 hneg)
      linarith
    · intro hpos
      exact div_pos hnum (mul_pos hk1 hpos)
  · simp only [hchat, and_true, stationaryPt_fst]
    constructor
    · intro hs
      by_contra hge
      have hpos : 0 < r.k2 * r.eT - r.k0 := lt_of_le_of_ne (not_lt.mp hge) hgen.2.2.symm
      have : 0 < (r.km1 + r.k2) * r.k0 / (r.k1 * (r.k2 * r.eT - r.k0)) :=
        div_pos hnum (mul_pos hk1 hpos)
      linarith
    · intro hneg
      exact div_neg_of_pos_of_neg hnum (mul_neg_of_pos_of_neg hk1 hneg)

/-- The Fréchet derivative of `r.field` at `(s, c)` equals `ODE.prodMatrixCLM (r.jacobianAt s c)`.
-/
theorem hasFDerivAt_field_prodMatrixCLM (r : ReactionRates) (x : ℝ × ℝ) :
    HasFDerivAt r.field (ODE.prodMatrixCLM (r.jacobianAt x.1 x.2)) x := by
  refine (r.hasFDerivAt_field x).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  ext <;> simp [ODE.prodMatrixCLM_apply, jacobianAt_00, jacobianAt_01, jacobianAt_10,
    jacobianAt_11]

/-- **Lemma 3.1(b), attracting node at $P_0$**: When parameters are positive and
$k_2 e_T - k_0 > 0$, the Jacobian $J(P_0)$ has negative trace, positive determinant, strictly
positive discriminant $\mathrm{tr}^2 - 4 \det > 0$ (hence two distinct strictly negative real
eigenvalues, i.e., an attracting node), and $P_0$ is locally asymptotically stable for `r.field`. -/
theorem stationaryPt_attracting_node {r : ReactionRates} (hr : r.IsPos)
    (hcap : 0 < r.k2 * r.eT - r.k0) :
    let J := r.jacobianAt r.stationaryPt.1 r.stationaryPt.2
    J.trace < 0 ∧ 0 < J.det ∧ 4 * J.det < J.trace ^ 2 ∧
    (∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧
      ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ)) ∧
    ODE.IsLocallyAsymptoticallyStable r.field r.stationaryPt := by
  have hr' := hr
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hgen : r.IsGeneric := isGeneric_iff.mpr ⟨hk1.ne', hk2.ne', hcap.ne'⟩
  have hs_pos : 0 < r.stationaryPt.1 := ((r.stationaryPt_quadrant_iff hr' hgen).1.mpr hcap).1
  have heTc : 0 < r.eT - r.stationaryPt.2 := by
    rw [stationaryPt_snd, sub_pos, div_lt_iff₀ hk2]; linarith
  intro J
  have htr : J.trace < 0 := by
    dsimp only [J]; rw [trace_jacobianAt]; nlinarith [mul_pos hk1 heTc, mul_pos hk1 hs_pos]
  have hdet : 0 < J.det := by
    dsimp only [J]; rw [det_jacobianAt]; exact mul_pos (mul_pos hk1 hk2) heTc
  have hdisc : 4 * J.det < J.trace ^ 2 := by
    dsimp only [J]; rw [trace_jacobianAt, det_jacobianAt]
    set a : ℝ := r.k1 * (r.eT - r.stationaryPt.2)
    set b : ℝ := r.k1 * r.stationaryPt.1 + r.km1
    have ha : 0 < a := mul_pos hk1 heTc
    have hb : 0 < b := by nlinarith [mul_pos hk1 hs_pos]
    rw [show r.k1 * r.k2 * (r.eT - r.stationaryPt.2) = r.k2 * a by dsimp only [a]; ring,
      show -(r.k1 * (r.eT - r.stationaryPt.2) + r.k1 * r.stationaryPt.1 + r.km1 + r.k2) =
        -(a + b + r.k2) by dsimp only [a, b]; ring]
    nlinarith [sq_nonneg (a - r.k2), sq_nonneg b, mul_pos hb (add_pos ha hk2)]
  have hnode := ODE.charpoly_finTwo_stableNode htr hdet hdisc
  have hf0 : r.field r.stationaryPt = 0 :=
    mem_stationarySet_iff_field.mp (by rw [stationarySet_eq_singleton_of_isGeneric hgen]; exact rfl)
  exact ⟨htr, hdet, hdisc, ⟨_, _, hnode.1, hnode.2.1, hnode.2.2.2⟩,
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hf0
      (r.hasFDerivAt_field_prodMatrixCLM r.stationaryPt) htr hdet⟩

/-- **Lemma 3.1(b), hyperbolic saddle at $P_0$**: When parameters are positive and
$k_2 e_T - k_0 < 0$, the Jacobian $J(P_0)$ has strictly negative determinant (hence one positive
and one negative real eigenvalue), $P_0$ is not Lyapunov stable, and `r.field` admits local $C^1$
stable and unstable manifold graphs and non-equilibrium converging trajectories at $P_0$. -/
theorem stationaryPt_saddle {r : ReactionRates} (hr : r.IsPos) (hcap : r.k2 * r.eT - r.k0 < 0) :
    let J := r.jacobianAt r.stationaryPt.1 r.stationaryPt.2
    J.det < 0 ∧
    (∃ μ_pos : ℝ, 0 < μ_pos ∧ ODE.IsPlanarCharRoot (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ_pos) ∧
    (∃ μ_neg : ℝ, μ_neg < 0 ∧ ODE.IsPlanarCharRoot (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ_neg) ∧
    ¬ ODE.IsLyapunovStable r.field r.stationaryPt ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ r.field w) (Ici 0) ∧
      y 0 ≠ r.stationaryPt ∧ Tendsto y atTop (𝓝 r.stationaryPt)) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ r.field w) (Iic 0) ∧
      y 0 ≠ r.stationaryPt ∧ Tendsto y atBot (𝓝 r.stationaryPt)) := by
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hgen : r.IsGeneric := isGeneric_iff.mpr ⟨hk1.ne', hk2.ne', hcap.ne⟩
  have heTc : r.eT - r.stationaryPt.2 < 0 := by
    rw [stationaryPt_snd, sub_neg, lt_div_iff₀ hk2]; linarith
  intro J
  have hdet : J.det < 0 := by
    dsimp only [J]; rw [det_jacobianAt]
    exact mul_neg_of_pos_of_neg (mul_pos hk1 hk2) heTc
  have hdet_ent : J 0 0 * J 1 1 - J 0 1 * J 1 0 < 0 := by rwa [← Matrix.det_fin_two]
  have hf0 : r.field r.stationaryPt = 0 := by
    rw [← mem_stationarySet_iff_field, stationarySet_eq_singleton_of_isGeneric hgen]
    exact mem_singleton _
  have hderiv := r.hasFDerivAt_field_prodMatrixCLM r.stationaryPt
  have hcd : ContDiffAt ℝ 1 r.field r.stationaryPt :=
    (r.contDiff_field.of_le (by simp)).contDiffAt
  have hnotstab : ¬ ODE.IsLyapunovStable r.field r.stationaryPt :=
    ODE.not_isLyapunovStable_of_contDiffAt_det_neg hf0 hcd hderiv hdet
  have hdet_clm :
      ((ODE.prodMatrixCLM J) (1, 0)).1 * ((ODE.prodMatrixCLM J) (0, 1)).2 -
        ((ODE.prodMatrixCLM J) (0, 1)).1 * ((ODE.prodMatrixCLM J) (1, 0)).2 < 0 := by
    simpa [ODE.prodMatrixCLM_apply, Matrix.det_fin_two] using hdet
  obtain ⟨_, _, _, _, _, _, _, hfwd, _, hbwd⟩ :=
    ODE.exists_planar_saddle_localManifolds_of_det_neg (n := 1) le_rfl hcd hf0 hderiv hdet_clm
  exact ⟨hdet, ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet_ent,
    ODE.exists_neg_of_isPlanarCharRoot_of_det_neg hdet_ent, hnotstab, hfwd, hbwd⟩

/-- **Figure 1(a) benchmark**: for `exSubcritical`, the unique stationary point is `(20, 5/6)` in
the open first quadrant and is an attracting node. -/
theorem exSubcritical_stationaryPt_attracting_node :
    exSubcritical.stationaryPt = (20, 5 / 6) ∧
    (0 < exSubcritical.stationaryPt.1 ∧ 0 < exSubcritical.stationaryPt.2) ∧
    (let J := exSubcritical.jacobianAt exSubcritical.stationaryPt.1 exSubcritical.stationaryPt.2
     J.trace < 0 ∧ 0 < J.det ∧ 4 * J.det < J.trace ^ 2 ∧
     ODE.IsLocallyAsymptoticallyStable exSubcritical.field exSubcritical.stationaryPt) := by
  have hnode := stationaryPt_attracting_node exSubcritical_isPos exSubcritical_subcritical
  have hpt : exSubcritical.stationaryPt = (20, 5 / 6) := by
    ext <;> simp [stationaryPt_fst, stationaryPt_snd] <;> norm_num
  refine ⟨hpt, ?_, hnode.1, hnode.2.1, hnode.2.2.1, hnode.2.2.2.2⟩
  rw [hpt]; norm_num

/-- **Figure 1(b) benchmark**: for `exSupercritical`, the unique stationary point is `(-28, 7/6)`
in the open second quadrant and is a hyperbolic saddle. -/
theorem exSupercritical_stationaryPt_saddle :
    exSupercritical.stationaryPt = (-28, 7 / 6) ∧
    (exSupercritical.stationaryPt.1 < 0 ∧ 0 < exSupercritical.stationaryPt.2) ∧
    (let J :=
      exSupercritical.jacobianAt exSupercritical.stationaryPt.1 exSupercritical.stationaryPt.2
     J.det < 0 ∧ ¬ ODE.IsLyapunovStable exSupercritical.field exSupercritical.stationaryPt) := by
  have hsad := stationaryPt_saddle exSupercritical_isPos exSupercritical_supercritical
  have hpt : exSupercritical.stationaryPt = (-28, 7 / 6) := by
    ext <;> simp [stationaryPt_fst, stationaryPt_snd] <;> norm_num
  refine ⟨hpt, ?_, hsad.1, hsad.2.2.2.1⟩
  rw [hpt]; norm_num

/-! ### Lemma 3.1(c): Positive Invariance, Global Existence, and Strip Entry -/

/-- Locally Lipschitz property of the smooth polynomial vector field `r.field`. -/
theorem locallyLipschitzOn_field (r : ReactionRates) : LocallyLipschitzOn univ r.field := by
  intro x _
  obtain ⟨K, U, hU, hLip⟩ := (r.contDiff_field.of_le (by simp)).contDiffAt.exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hLip⟩

private theorem hasDerivWithinAt_fst_field {r : ReactionRates} {x₀ : ℝ × ℝ} {T : ℝ}
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsLocalForwardODESol r.field univ x₀ T x) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u ↦ (x u).1) (r.sDot (x t).1 (x t).2) (Icc 0 T) t := by
  have h : HasDerivWithinAt (fun u ↦ (x u).1) (r.field (x t)).1 (Icc 0 T) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)
  rwa [field_apply] at h

private theorem hasDerivWithinAt_snd_field {r : ReactionRates} {x₀ : ℝ × ℝ} {T : ℝ}
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsLocalForwardODESol r.field univ x₀ T x) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u ↦ (x u).2) (r.cDot (x t).1 (x t).2) (Icc 0 T) t := by
  have h : HasDerivWithinAt (fun u ↦ (x u).2) (r.field (x t)).2 (Icc 0 T) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)
  rwa [field_apply] at h

private theorem hasDerivAt_sq_min_zero (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (min x 0) ^ 2) (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hev : (fun x : ℝ ↦ (min x 0) ^ 2) =ᶠ[𝓝 u] (fun x : ℝ ↦ x ^ 2) :=
      Filter.Eventually.mono (Iio_mem_nhds hlt) fun x hx ↦ by simp [min_eq_left (le_of_lt hx)]
    simpa [min_eq_left hlt.le] using ((hasDerivAt_pow 2 u).congr_of_eventuallyEq hev)
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, zero_add]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) (fun t ↦ ?_)
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
    by_cases ht : t = 0
    · simp [ht]
    · rcases le_or_gt t 0 with hle | hgt
      · rw [min_eq_left hle, sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
      · simp [min_eq_right hgt.le]
  · have hev : (fun x : ℝ ↦ (min x 0) ^ 2) =ᶠ[𝓝 u] (fun _ : ℝ ↦ (0 : ℝ)) :=
      Filter.Eventually.mono (Ioi_mem_nhds hgt) fun x hx ↦ by simp [min_eq_right (le_of_lt hx)]
    simpa [min_eq_right hgt.le] using ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev)

/-- **Local positive invariance of the first quadrant**: any local forward ODE solution of
`r.field` on `[0, T]` with nonnegative parameters starting in the first quadrant stays in the
first quadrant throughout `[0, T]`. -/
theorem mem_firstQuadrant_of_isLocalForwardODESol {r : ReactionRates} (hr : r.IsNonneg)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ firstQuadrant) {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol r.field univ x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ firstQuadrant := by
  rw [isNonneg_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  rw [mem_firstQuadrant_iff] at hx₀
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0 ⟨le_rfl, hx.nonneg⟩)
  let K : ℝ := 2 * (r.k1 * (r.eT + M) + r.km1 + r.k2 + r.k1 * M) + 1
  let g : ℝ → ℝ := fun t ↦ (min (x t).1 0) ^ 2 + (min (x t).2 0) ^ 2
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [hx.apply_zero, min_eq_right hx₀.1, min_eq_right hx₀.2]; ring
  have hg_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt g
        (2 * min (x t).1 0 * r.sDot (x t).1 (x t).2 +
          2 * min (x t).2 0 * r.cDot (x t).1 (x t).2) (Icc 0 T) t := fun t ht ↦ by
    exact ((hasDerivAt_sq_min_zero (x t).1).comp_hasDerivWithinAt t
        (hasDerivWithinAt_fst_field hx ht)).add
      ((hasDerivAt_sq_min_zero (x t).2).comp_hasDerivWithinAt t (hasDerivWithinAt_snd_field hx ht))
  have hg_le : ∀ t ∈ Icc 0 T,
      2 * min (x t).1 0 * r.sDot (x t).1 (x t).2 +
        2 * min (x t).2 0 * r.cDot (x t).1 (x t).2 ≤ (2 * K) * g t := by
    intro t ht
    let s : ℝ := (x t).1; let c : ℝ := (x t).2
    let sm : ℝ := min s 0; let cm : ℝ := min c 0
    have hsm_le0 : sm ≤ 0 := min_le_right s 0
    have hcm_le0 : cm ≤ 0 := min_le_right c 0
    have hnorm := hM t ht
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    have hsM : |s| ≤ M := (le_max_left _ _).trans hnorm
    have hcM : |c| ≤ M := (le_max_right _ _).trans hnorm
    have hterm1 : 2 * sm * r.sDot s c ≤
        2 * (r.k1 * (r.eT + M)) * sm ^ 2 + 2 * r.km1 * (sm * cm) := by
      by_cases hs0 : s ≤ 0
      · have hsm : sm = s := min_eq_left hs0
        rw [sDot_apply]
        have h1 : 2 * sm * r.k0 ≤ 0 := by nlinarith
        have h2 : -(2 * sm * (r.k1 * (r.eT - c) * s)) ≤ 2 * (r.k1 * (r.eT + M)) * sm ^ 2 := by
          have hc_ge : -(r.eT + M) ≤ r.eT - c := by linarith [(abs_le.mp hcM).2]
          rw [show -(2 * sm * (r.k1 * (r.eT - c) * s)) = -2 * r.k1 * (r.eT - c) * sm ^ 2 by
            rw [hsm]; ring]
          nlinarith [mul_nonneg hk1 (sq_nonneg sm)]
        have h3 : 2 * sm * (r.km1 * c) ≤ 2 * r.km1 * (sm * cm) := by
          have : 2 * r.km1 * sm ≤ 0 := by nlinarith
          nlinarith [min_le_left c 0]
        linarith
      · have hsm : sm = 0 := min_eq_right (le_of_not_ge hs0); rw [hsm]; simp
    have hterm2 : 2 * cm * r.cDot s c ≤
        2 * (r.km1 + r.k2 + r.k1 * M) * cm ^ 2 + 2 * (r.k1 * r.eT) * (sm * cm) := by
      by_cases hc0 : c ≤ 0
      · have hcm : cm = c := min_eq_left hc0
        rw [cDot_apply]
        have h1 : 2 * cm * (r.k1 * r.eT * s) ≤ 2 * (r.k1 * r.eT) * (sm * cm) := by
          have : 2 * (r.k1 * r.eT) * cm ≤ 0 := by nlinarith [mul_nonneg hk1 heT]
          nlinarith [min_le_left s 0]
        have h2 : -(2 * cm * (r.k1 * c * s)) ≤ 2 * (r.k1 * M) * cm ^ 2 := by
          rw [show -(2 * cm * (r.k1 * c * s)) = -2 * r.k1 * s * cm ^ 2 by rw [hcm]; ring]
          have hs_ge : -M ≤ s := (abs_le.mp hsM).1
          nlinarith [mul_nonneg hk1 (sq_nonneg cm)]
        have h3 : -(2 * cm * ((r.km1 + r.k2) * c)) ≤ 2 * (r.km1 + r.k2) * cm ^ 2 := by
          rw [show -(2 * cm * ((r.km1 + r.k2) * c)) = -2 * (r.km1 + r.k2) * cm ^ 2 by
            rw [hcm]; ring]
          nlinarith [mul_nonneg (add_nonneg hkm1 hk2) (sq_nonneg cm)]
        linarith
      · have hcm : cm = 0 := min_eq_right (le_of_not_ge hc0); rw [hcm]; simp
    have hcomb : 2 * (r.km1 + r.k1 * r.eT) * (sm * cm) ≤
        (r.km1 + r.k1 * r.eT) * (sm ^ 2 + cm ^ 2) := by
      have : 0 ≤ r.km1 + r.k1 * r.eT := by nlinarith
      nlinarith [sq_nonneg (sm - cm)]
    change 2 * sm * r.sDot s c + 2 * cm * r.cDot s c ≤ 2 * K * (sm ^ 2 + cm ^ 2)
    have hc1 : 2 * r.k1 * (r.eT + M) + (r.km1 + r.k1 * r.eT) ≤ 2 * K := by dsimp only [K]; nlinarith
    have hc2 : 2 * (r.km1 + r.k2 + r.k1 * M) + (r.km1 + r.k1 * r.eT) ≤ 2 * K := by
      dsimp only [K]; nlinarith
    nlinarith [hterm1, hterm2, hcomb, hc1, hc2, sq_nonneg sm, sq_nonneg cm]
  have hzero : ∀ t ∈ Icc 0 T, g t = 0 := fun t ht ↦ by
    have hle := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1
      (fun u hu ↦ (hg_deriv u (Icc_subset_Icc_right ht.2 hu)).continuousWithinAt.mono
        (Icc_subset_Icc_right ht.2))
      continuousOn_const intervalIntegrable_const
      (fun u hu ↦ (hg_deriv u ⟨hu.1.le, hu.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
      (fun u hu ↦ hg_le u ⟨hu.1.le, hu.2.le.trans ht.2⟩)
    rw [hg0, zero_mul] at hle
    exact le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
  intro t ht
  have hg0' := hzero t ht
  have hms : min (x t).1 0 = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (min (x t).1 0), sq_nonneg (min (x t).2 0)])
  have hmc : min (x t).2 0 = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (min (x t).1 0), sq_nonneg (min (x t).2 0)])
  exact mem_firstQuadrant_iff.mpr
    ⟨by linarith [min_le_left (x t).1 0], by linarith [min_le_left (x t).2 0]⟩

/-- **Lemma 3.1(c), part 1**: The closed first quadrant $\{s \ge 0, c \ge 0\}$ is positively
invariant for the open Michaelis--Menten system under nonnegative parameters. -/
theorem isPositivelyInvariant_firstQuadrant {r : ReactionRates} (hr : r.IsNonneg) :
    ODE.IsPositivelyInvariant r.field firstQuadrant := by
  intro x hx hx0 t ht
  exact r.mem_firstQuadrant_of_isLocalForwardODESol hr hx0 (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Linear growth bound $s(t) + c(t) \le s(0) + c(0) + k_0 t$ on any local forward solution
in the first quadrant (proof of Lemma 3.1(c), line 287). -/
theorem sum_le_add_k0_mul_of_isLocalForwardODESol {r : ReactionRates} (hr : r.IsNonneg)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ firstQuadrant) {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol r.field univ x₀ T x) :
    ∀ t ∈ Icc 0 T, (x t).1 + (x t).2 ≤ x₀.1 + x₀.2 + r.k0 * t := by
  have hQ := r.mem_firstQuadrant_of_isLocalForwardODESol hr hx₀ hx
  rw [isNonneg_iff] at hr
  let φ : ℝ → ℝ := fun t ↦ (x t).1 + (x t).2 - r.k0 * t
  have hderiv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt φ (-r.k2 * (x t).2) (Icc 0 T) t := fun t ht ↦ by
    have h3 : HasDerivWithinAt (fun u : ℝ ↦ r.k0 * u) r.k0 (Icc 0 T) t := by
      simpa using ((hasDerivAt_id' t).const_mul r.k0).hasDerivWithinAt
    refine (((hasDerivWithinAt_fst_field hx ht).add
      (hasDerivWithinAt_snd_field hx ht)).sub h3).congr_deriv ?_
    rw [sDot_add_cDot]; ring
  have hanti : AntitoneOn φ (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hderiv t ht).continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ by
        have hmem := mem_firstQuadrant_iff.mp (hQ t (interior_subset ht))
        nlinarith [hr.2.2.2.1, hmem.2])
  intro t ht
  have hle := hanti ⟨le_rfl, hx.nonneg⟩ ht ht.1
  dsimp only [φ] at hle
  rw [hx.apply_zero, mul_zero, sub_zero] at hle
  linarith

/-- **Lemma 3.1(c), part 2**: For nonnegative parameters, every initial condition $x_0$ in the
first quadrant admits a unique global forward solution on $[0, \infty)$ (remaining in the first
quadrant and obeying $s(t) + c(t) \le s_0 + c_0 + k_0 t$). -/
theorem existsUnique_globalForward_firstQuadrant {r : ReactionRates} (hr : r.IsNonneg)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ firstQuadrant) :
    ∃ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol r.field univ x₀ x ∧
      (∀ t ≥ 0, x t ∈ firstQuadrant) ∧
      (∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol r.field univ x₀ y → ∀ t ≥ 0, y t = x t) := by
  have hlip := r.locallyLipschitzOn_field
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hlip (mem_univ x₀) with
    ⟨x, hx, _⟩ | ⟨Tmax, _, x, _, hxIco, _, hexit⟩
  · refine ⟨x, hx, fun t ht ↦ r.isPositivelyInvariant_firstQuadrant hr x ?_ ?_ t ht,
      fun y hy t ht ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hlip hy hx ht⟩ <;> rwa [hx.apply_zero]
  · exfalso
    have hr' := hr
    rw [isNonneg_iff] at hr
    let R : ℝ := x₀.1 + x₀.2 + r.k0 * Tmax + 1
    let K : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc 0 R
    have hstay : ∀ t ∈ Ico 0 Tmax, x t ∈ K := fun t ht ↦ by
      have hloc : ODE.IsLocalForwardODESol r.field univ x₀ t x := hxIco.restrict_Icc ht.1 ht.2
      have hQ := mem_firstQuadrant_iff.mp
        (r.mem_firstQuadrant_of_isLocalForwardODESol hr' hx₀ hloc t ⟨ht.1, le_rfl⟩)
      have hsum := r.sum_le_add_k0_mul_of_isLocalForwardODESol hr' hx₀ hloc t ⟨ht.1, le_rfl⟩
      have hleR : (x t).1 + (x t).2 ≤ R := by dsimp only [R]; nlinarith [hr.1, ht.2.le]
      exact ⟨⟨hQ.1, by linarith [hQ.2]⟩, ⟨hQ.2, by linarith [hQ.1]⟩⟩
    obtain ⟨t, ht, hnotK⟩ := hexit K (isCompact_Icc.prod isCompact_Icc) (subset_univ K)
    exact hnotK t ⟨le_rfl, ht.2⟩ (hstay t ht)

/-- **Lemma 3.1(c), part 3**: The strip $W = \{(s, c) \mid s \ge 0,\; 0 \le c \le e_T\}$ is
positively invariant for `r.field` under nonnegative parameters. -/
theorem isPositivelyInvariant_invariantStrip {r : ReactionRates} (hr : r.IsNonneg) :
    ODE.IsPositivelyInvariant r.field r.invariantStrip := by
  intro x hx hx0 t ht
  have hr' := hr
  rw [isNonneg_iff] at hr
  rw [mem_invariantStrip_iff] at hx0
  have hQ := mem_firstQuadrant_iff.mp
    (r.isPositivelyInvariant_firstQuadrant hr' x hx
      (mem_firstQuadrant_iff.mpr ⟨hx0.1, hx0.2.1⟩) t ht)
  refine mem_invariantStrip_iff.mpr ⟨hQ.1, hQ.2, ?_⟩
  let hloc := hx.restrict_Icc ht
  let g : ℝ → ℝ := fun u ↦ (min (r.eT - (x u).2) 0) ^ 2
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [min_eq_right (sub_nonneg.mpr hx0.2.2)]; ring
  have hg_deriv : ∀ u ∈ Icc 0 t,
      HasDerivWithinAt g (2 * min (r.eT - (x u).2) 0 * (-r.cDot (x u).1 (x u).2))
        (Icc 0 t) u := fun u hu ↦ by
    have heTc : HasDerivWithinAt (fun τ ↦ r.eT - (x τ).2) (-r.cDot (x u).1 (x u).2)
        (Icc 0 t) u :=
      ((hasDerivWithinAt_const u (Icc 0 t) r.eT).sub
        (hasDerivWithinAt_snd_field hloc hu)).congr_deriv (by ring)
    exact (hasDerivAt_sq_min_zero (r.eT - (x u).2)).comp_hasDerivWithinAt u heTc
  have hanti : AntitoneOn g (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun u hu ↦ (hg_deriv u hu).continuousWithinAt)
      (fun u hu ↦ (hg_deriv u (interior_subset hu)).mono interior_subset)
      (fun u hu ↦ by
        set d : ℝ := r.eT - (x u).2
        by_cases hd : d ≤ 0
        · rw [min_eq_left hd]
          have hQu := mem_firstQuadrant_iff.mp
            (r.isPositivelyInvariant_firstQuadrant hr' x hx
              (mem_firstQuadrant_iff.mpr ⟨hx0.1, hx0.2.1⟩) u (interior_subset hu).1)
          have hc_le : r.cDot (x u).1 (x u).2 ≤ 0 := by
            rw [cDot_apply]
            have h1 : r.k1 * d * (x u).1 ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.2.2.1 hd) hQu.1
            nlinarith [mul_nonneg (add_nonneg hr.2.2.2.2 hr.2.2.2.1) hQu.2]
          nlinarith
        · rw [min_eq_right (le_of_not_ge hd)]; simp)
  have hzero : g t = 0 :=
    le_antisymm ((hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht).trans_eq hg0) (sq_nonneg _)
  have hmin0 : min (r.eT - (x t).2) 0 = 0 := sq_eq_zero_iff.mp hzero
  linarith [min_le_left (r.eT - (x t).2) 0]

/-- **Lemma 3.1(c), part 4 (repaired with $e_T > 0$)**: Under nonnegative parameters with
$k_{-1} + k_2 > 0$ and $e_T > 0$, every global forward solution starting in the first quadrant
enters the positively invariant strip $W = \{s \ge 0,\; 0 \le c \le e_T\}$ at some finite time
$T \ge 0$ (and stays in $W$ for all $t \ge T$). -/
theorem exists_time_mem_invariantStrip {r : ReactionRates} (hr : r.IsNonneg)
    (hsum : 0 < r.km1 + r.k2) (heT : 0 < r.eT)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ firstQuadrant) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) :
    ∃ T ≥ 0, ∀ t ≥ T, x t ∈ r.invariantStrip := by
  have hr' := hr
  rw [isNonneg_iff] at hr
  have hx₀' := mem_firstQuadrant_iff.mp hx₀
  have hx_eq : ODE.IsGlobalForwardODESol r.field univ (x 0) x := by rwa [hx.apply_zero]
  by_cases h0 : x₀.2 ≤ r.eT
  · exact ⟨0, le_rfl, fun t ht ↦
      r.isPositivelyInvariant_invariantStrip hr' x hx_eq
        (mem_invariantStrip_iff.mpr (by rw [hx.apply_zero]; exact ⟨hx₀'.1, hx₀'.2, h0⟩)) t ht⟩
  · push Not at h0
    let T : ℝ := (x₀.2 - r.eT) / ((r.km1 + r.k2) * r.eT) + 1
    have hT_pos : 0 < T := by dsimp only [T]; positivity
    have hex_le : ∃ t₀ ∈ Icc 0 T, (x t₀).2 ≤ r.eT := by
      by_contra hnot
      push Not at hnot
      have hderiv : ∀ t ∈ Icc 0 T,
          HasDerivWithinAt (fun u ↦ (x u).2 + (r.km1 + r.k2) * r.eT * u)
            (r.cDot (x t).1 (x t).2 + (r.km1 + r.k2) * r.eT) (Icc 0 T) t := fun t ht ↦ by
        have hlin : HasDerivWithinAt (fun u : ℝ ↦ (r.km1 + r.k2) * r.eT * u)
            ((r.km1 + r.k2) * r.eT) (Icc 0 T) t := by
          simpa using ((hasDerivAt_id' t).const_mul ((r.km1 + r.k2) * r.eT)).hasDerivWithinAt
        exact (hasDerivWithinAt_snd_field (hx.restrict_Icc hT_pos.le) ht).add hlin
      have hanti : AntitoneOn (fun u ↦ (x u).2 + (r.km1 + r.k2) * r.eT * u) (Icc 0 T) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
          (fun t ht ↦ (hderiv t ht).continuousWithinAt)
          (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
          (fun t ht ↦ by
            have hmem := interior_subset ht
            have hQ := mem_firstQuadrant_iff.mp
              (r.isPositivelyInvariant_firstQuadrant hr' x hx_eq
                (by rwa [hx.apply_zero]) t hmem.1)
            have hgt := hnot t hmem
            rw [cDot_apply]
            have h1 : r.k1 * (r.eT - (x t).2) * (x t).1 ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos hr.2.2.1 (by linarith)) hQ.1
            nlinarith)
      have hle := hanti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
      dsimp only at hle
      rw [hx.apply_zero, mul_zero, add_zero] at hle
      have hmul : (r.km1 + r.k2) * r.eT * T = (x₀.2 - r.eT) + (r.km1 + r.k2) * r.eT := by
        dsimp only [T]; field_simp [(mul_pos hsum heT).ne']
      linarith [hnot T ⟨hT_pos.le, le_rfl⟩, mul_pos hsum heT]
    rcases hex_le with ⟨t₀, ht₀, hct₀⟩
    have hQt₀ := mem_firstQuadrant_iff.mp
      (r.isPositivelyInvariant_firstQuadrant hr' x hx_eq (by rwa [hx.apply_zero]) t₀ ht₀.1)
    refine ⟨t₀, ht₀.1, fun t ht ↦ ?_⟩
    have hshift : ODE.IsGlobalForwardODESol r.field univ (x (0 + t₀)) (fun u ↦ x (u + t₀)) := by
      simpa only [zero_add] using hx.shift ht₀.1
    have hmem := r.isPositivelyInvariant_invariantStrip hr' (fun u ↦ x (u + t₀)) hshift
      (mem_invariantStrip_iff.mpr (by simpa only [zero_add] using ⟨hQt₀.1, hQt₀.2, hct₀⟩))
      (t - t₀) (sub_nonneg.mpr ht)
    simpa [sub_add_cancel] using hmem

/-- **Positivity preservation when $e_T = 0$**: for any nonnegative parameters with $e_T = 0$,
any initial point $x_0$ in the first quadrant with $0 < x_0.2$, and any global forward ODE
solution starting at $x_0$, the complex concentration satisfies $0 < (x\,t).2$ for all
$t \ge 0$ (and hence $x\,t \notin W$). -/
theorem pos_snd_of_eT_zero {r : ReactionRates} (hr : r.IsNonneg) (heT : r.eT = 0)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ firstQuadrant) (hc₀ : 0 < x₀.2) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) : ∀ t ≥ 0, 0 < (x t).2 := by
  intro t ht
  have hloc := hx.restrict_Icc ht
  have hQ := r.mem_firstQuadrant_of_isLocalForwardODESol hr hx₀ hloc
  have hsum := r.sum_le_add_k0_mul_of_isLocalForwardODESol hr hx₀ hloc
  rw [isNonneg_iff] at hr
  rcases hr with ⟨hk0, _, hk1, hk2, hkm1⟩
  let M : ℝ := x₀.1 + x₀.2 + r.k0 * t
  let K : ℝ := r.k1 * M + r.km1 + r.k2
  let φ : ℝ → ℝ := fun u ↦ (x u).2 * Real.exp (K * u)
  have hderiv : ∀ u ∈ Icc 0 t,
      HasDerivWithinAt φ ((r.cDot (x u).1 (x u).2 + K * (x u).2) * Real.exp (K * u))
        (Icc 0 t) u := fun u hu ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (K * τ)) (K * Real.exp (K * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id' u).const_mul K).exp
    refine ((hasDerivWithinAt_snd_field hloc hu).mul hexp.hasDerivWithinAt).congr_deriv ?_
    ring
  have hmono : MonotoneOn φ (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun u hu ↦ (hderiv u hu).continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).mono interior_subset)
      (fun u hu ↦ by
        have hmem := interior_subset hu
        have hQu := mem_firstQuadrant_iff.mp (hQ u hmem)
        have hsu := hsum u hmem
        have hs_le : (x u).1 ≤ M := by dsimp only [M]; nlinarith [hQu.2, hk0, hmem.2]
        have hcoef : r.cDot (x u).1 (x u).2 + K * (x u).2 = r.k1 * (M - (x u).1) * (x u).2 := by
          rw [cDot_apply, heT]; dsimp only [K]; ring
        rw [hcoef]
        exact mul_nonneg (mul_nonneg (mul_nonneg hk1 (sub_nonneg.mpr hs_le)) hQu.2)
          (Real.exp_pos _).le)
  have hle : φ 0 ≤ φ t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [φ] at hle
  rw [hx.apply_zero, mul_zero, Real.exp_zero, mul_one] at hle
  exact pos_of_mul_pos_left (lt_of_lt_of_le hc₀ hle) (Real.exp_pos _).le

/-- **Counterexample for Lemma 3.1(c) when $e_T = 0$**: with $e_T = 0$ and
$k_0 = k_1 = k_2 = k_{-1} = 1$ (satisfying all nonnegativity conditions, strict positivity of all
rate constants, and $k_{-1} + k_2 = 2 > 0$), the unique global forward solution starting at
$(0, 1)$ in the first quadrant satisfies $0 < (x\,t).2$ for all $t \ge 0$ and never enters
$W = \{c \le e_T\}$. -/
theorem strip_entry_fails_when_eT_zero :
    let r : ReactionRates := ⟨1, 0, 1, 1, 1⟩
    let x₀ : ℝ × ℝ := (0, 1)
    r.IsNonneg ∧ 0 < r.k0 ∧ 0 < r.k1 ∧ 0 < r.k2 ∧ 0 < r.km1 ∧ r.eT = 0 ∧
    0 < r.km1 + r.k2 ∧ x₀ ∈ firstQuadrant ∧
    ∃ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol r.field univ x₀ x ∧
      (∀ t ≥ 0, x t ∈ firstQuadrant) ∧
      (∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol r.field univ x₀ y → ∀ t ≥ 0, y t = x t) ∧
      ∀ t ≥ 0, x t ∉ r.invariantStrip := by
  intro r x₀
  have hr : r.IsNonneg := by rw [isNonneg_iff]; norm_num [r]
  have hx₀ : x₀ ∈ firstQuadrant := by rw [mem_firstQuadrant_iff]; norm_num [x₀]
  obtain ⟨x, hx, hxQ, huniq⟩ := r.existsUnique_globalForward_firstQuadrant hr hx₀
  refine ⟨hr, by norm_num [r], by norm_num [r], by norm_num [r], by norm_num [r], rfl,
    by norm_num [r], hx₀, x, hx, hxQ, huniq, fun t ht hmem ↦ ?_⟩
  have hpos := r.pos_snd_of_eT_zero hr rfl hx₀ (by norm_num [x₀]) hx t ht
  have hle : (x t).2 ≤ 0 := (mem_invariantStrip_iff.mp hmem).2.2
  linarith

end ReactionRates

end Papers.arxiv_2101_05532
