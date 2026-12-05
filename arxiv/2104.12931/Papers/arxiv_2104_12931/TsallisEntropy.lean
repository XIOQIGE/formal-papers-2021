module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Moradi, Shigeru Furuichi,
   Mohammad Sababheh, "Some Operator Inequalities via Convexity", arXiv:2104.12931,
   https://arxiv.org/abs/2104.12931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
public import Papers.arxiv_2104_12931.ConvexityAndMeans

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Subsection 2.3: Tsallis Relative Operator Entropy

This module formalizes Subsection 2.3 (*Tsallis Relative Operator Entropy*) and the corresponding
introductory definitions of *Some operator inequalities via convexity* by Hamid Reza Moradi,
Shigeru Furuichi, and Mohammad Sababheh (`arXiv:2104.12931v1`):

* **Definitions and basic identities**: `tLog` ($\ln_t x$), `tsallisRelativeOperatorEntropy`
  ($T_t(A|B)$), `relativeOperatorEntropy` ($S(A|B)$), exact evaluations at $t = 1, 1/2, 0$, the
  identity $T_t(A|B) = t^{-1}(A \sharp_t B - A)$, and $\lim_{t \to 0^+} T_t(A|B) = S(A|B)$.
* **Lemma 2.1** (`lemma_2_1_convex`, `lemma_2_1_concave`, `lemma_2_1`): convexity of
  $t \mapsto \ln_t x$ for $x \ge 1$ and concavity for $0 < x \le 1$.
* **Proposition 2.1** (`proposition_2_1_le`, `proposition_2_1_ge`, `proposition_2_1`): operator
  convexity of $t \mapsto T_t(A|B)$ for $0 < A \le B$ and concavity for $0 < B \le A$.
* **Theorem 2.7** (`theorem_2_7_of_le`, `theorem_2_7_of_ge`, `theorem_2_7_counterexample`):
  two-sided refinements of $(1-t) S(A|B) + t(B-A) - T_t(A|B)$ for $A \le B$, reversed bounds for
  $B \le A$, and a counterexample showing the unconditioned statement fails without an order
  hypothesis between $A$ and $B$.
* **Theorem 2.8** (`theorem_2_8`, `relativeOperatorEntropy_le_tsallis`): convexity of
  $t \mapsto \mathrm{Re}\langle (A \sharp_t B) x, x \rangle$, operator monotonicity of
  $t \mapsto T_t(A|B)$, and $S(A|B) \le T_t(A|B)$.

All proofs proceed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Ring Set Topology

namespace Papers.arxiv_2104_12931

/-! ### Definitions and Basic Identities -/

/-- The $t$-logarithmic function $\ln_t x = (x^t - 1) / t$ for $t \ne 0$, extended continuously at
$t = 0$ by $\ln_0 x = \log x$. -/
def tLog (t x : ℝ) : ℝ :=
  if t = 0 then Real.log x else (x ^ t - 1) / t

theorem tLog_def (t x : ℝ) :
    tLog t x = if t = 0 then Real.log x else (x ^ t - 1) / t := by rfl

@[simp]
theorem tLog_zero (x : ℝ) : tLog 0 x = Real.log x := by simp [tLog_def]

theorem tLog_of_ne_zero {t : ℝ} (ht : t ≠ 0) (x : ℝ) : tLog t x = (x ^ t - 1) / t := by
  simp [tLog_def, ht]

theorem tLog_half (x : ℝ) : tLog (1 / 2) x = 2 * (Real.sqrt x - 1) := by
  rw [tLog_of_ne_zero (by norm_num), Real.sqrt_eq_rpow]; ring

theorem tLog_one (x : ℝ) : tLog 1 x = x - 1 := by
  rw [tLog_of_ne_zero one_ne_zero, Real.rpow_one, div_one]

/-- Limit of the $t$-logarithmic function as $t \to 0^+$:
$\lim_{t \to 0^+} \ln_t x = \log x$ for every $x > 0$. -/
theorem tendsto_tLog_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ tLog t x) (𝓝[>] 0) (𝓝 (Real.log x)) := by
  refine (tendsto_rpow_sub_one_log hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [tLog_of_ne_zero (ne_of_gt ht), div_eq_inv_mul]

/-- Continuity of $t \mapsto \ln_t x$ on $[0, \infty)$ for every $x > 0$. -/
theorem continuousOn_tLog_Ici {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ ↦ tLog t x) (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact continuousWithinAt_Ioi_iff_Ici.mp (by
      simpa only [ContinuousWithinAt, tLog_zero] using tendsto_tLog_zero hx)
  · have hcont : ContinuousAt (fun s : ℝ ↦ (x ^ s - 1) / s) t :=
      ((continuousAt_const.rpow continuousAt_id (Or.inl hx.ne')).sub continuousAt_const).div
        continuousAt_id ht_pos.ne'
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
    exact (tLog_of_ne_zero (ne_of_gt hs) x).symm

section OperatorDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Tsallis relative operator entropy
$T_t(A | B) = A^{1/2} \ln_t(A^{-1/2} B A^{-1/2}) A^{1/2}$ on bounded Hilbert-space operators. -/
def tsallisRelativeOperatorEntropy (t : ℝ) (A B : E →L[ℂ] E) : E →L[ℂ] E :=
  CFC.conjSqrt A (cfc (tLog t) (CFC.conjSqrt A⁻¹ʳ B))

theorem tsallisRelativeOperatorEntropy_def (t : ℝ) (A B : E →L[ℂ] E) :
    tsallisRelativeOperatorEntropy t A B =
      CFC.conjSqrt A (cfc (tLog t) (CFC.conjSqrt A⁻¹ʳ B)) := by rfl

/-- Relative operator entropy
$S(A | B) = A^{1/2} \log(A^{-1/2} B A^{-1/2}) A^{1/2}$ on bounded Hilbert-space operators. -/
def relativeOperatorEntropy (A B : E →L[ℂ] E) : E →L[ℂ] E :=
  CFC.conjSqrt A (CFC.log (CFC.conjSqrt A⁻¹ʳ B))

theorem relativeOperatorEntropy_def (A B : E →L[ℂ] E) :
    relativeOperatorEntropy A B = CFC.conjSqrt A (CFC.log (CFC.conjSqrt A⁻¹ʳ B)) := by rfl

private lemma isStrictlyPositive_conjSqrt_inv {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    IsStrictlyPositive (CFC.conjSqrt A⁻¹ʳ B) :=
  (CFC.isStrictlyPositive_conjSqrt_iff A⁻¹ʳ B hA.ringInverse).mpr hB

private lemma spectrum_pos_of_isStrictlyPositive {X : E →L[ℂ] E} (hX : IsStrictlyPositive X) :
    ∀ r ∈ spectrum ℝ X, 0 < r :=
  (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hX).2

private lemma continuousOn_log_spectrum {X : E →L[ℂ] E} (hX : IsStrictlyPositive X) :
    ContinuousOn Real.log (spectrum ℝ X) :=
  Real.continuousOn_log.mono fun r hr ↦ (spectrum_pos_of_isStrictlyPositive hX r hr).ne'

private lemma continuousOn_tLog_spectrum {X : E →L[ℂ] E} (hX : IsStrictlyPositive X) (t : ℝ) :
    ContinuousOn (tLog t) (spectrum ℝ X) := by
  by_cases ht : t = 0
  · subst ht
    rw [show tLog 0 = Real.log from funext tLog_zero]
    exact continuousOn_log_spectrum hX
  · rw [show tLog t = fun r ↦ (r ^ t - 1) / t from funext (tLog_of_ne_zero ht)]
    exact ((continuousOn_id.rpow_const fun r hr ↦
      Or.inl (spectrum_pos_of_isStrictlyPositive hX r hr).ne').sub
        continuousOn_const).div_const t

/-- Exact algebraic representation $T_t(A | B) = t^{-1} (A \sharp_t B - A)$ for strictly positive
operators $A, B \in \mathcal{B}(\mathcal{H})$ and $t \ne 0$. -/
theorem tsallisRelativeOperatorEntropy_eq_div {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) {t : ℝ} (ht : t ≠ 0) :
    tsallisRelativeOperatorEntropy t A B =
      t⁻¹ • (operatorWeightedGeometricMean t A B - A) := by
  rw [tsallisRelativeOperatorEntropy_def, operatorWeightedGeometricMean_def]
  set X : E →L[ℂ] E := CFC.conjSqrt A⁻¹ʳ B
  have hX := isStrictlyPositive_conjSqrt_inv hA hB
  have hcont_rpow : ContinuousOn (fun r : ℝ ↦ r ^ t) (spectrum ℝ X) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (spectrum_pos_of_isStrictlyPositive hX r hr).ne'
  have hcfc : cfc (tLog t) X = t⁻¹ • (X ^ t - (1 : E →L[ℂ] E)) := by
    rw [show tLog t = fun r : ℝ ↦ t⁻¹ * (r ^ t - 1) from
        funext fun r ↦ by rw [tLog_of_ne_zero ht, div_eq_inv_mul],
      cfc_const_mul t⁻¹ (fun r : ℝ ↦ r ^ t - 1) X (hcont_rpow.sub continuousOn_const),
      cfc_sub (fun r : ℝ ↦ r ^ t) (fun _ : ℝ ↦ (1 : ℝ)) X hcont_rpow continuousOn_const,
      cfc_const_one ℝ X, CFC.rpow_eq_cfc_real hX.nonneg]
  rw [hcfc, map_smul, map_sub, CFC.conjSqrt_one A hA.nonneg]

/-- Evaluation at $t = 1$: $T_1(A | B) = B - A$ for strictly positive $A, B$. -/
theorem tsallisRelativeOperatorEntropy_one {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    tsallisRelativeOperatorEntropy 1 A B = B - A := by
  rw [tsallisRelativeOperatorEntropy_eq_div hA hB one_ne_zero, inv_one, one_smul,
    operatorWeightedGeometricMean_def,
    CFC.rpow_one _ (isStrictlyPositive_conjSqrt_inv hA hB).nonneg,
    CFC.conjSqrt_conjSqrt_ringInverse A B hA]

/-- Evaluation at $t = 1/2$: $T_{1/2}(A | B) = 2 (A \sharp B - A)$ for strictly positive $A, B$. -/
theorem tsallisRelativeOperatorEntropy_half {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    tsallisRelativeOperatorEntropy (1 / 2) A B =
      (2 : ℝ) • (TauCeti.geometricMean A B - A) := by
  rw [tsallisRelativeOperatorEntropy_eq_div hA hB (by norm_num),
    operatorWeightedGeometricMean_def, TauCeti.geometricMean_def, CFC.sqrt_eq_rpow]
  norm_num

/-- Evaluation at $t = 0$: $T_0(A | B) = S(A | B)$. -/
theorem tsallisRelativeOperatorEntropy_zero (A B : E →L[ℂ] E) :
    tsallisRelativeOperatorEntropy 0 A B = relativeOperatorEntropy A B := by
  rw [tsallisRelativeOperatorEntropy_def, relativeOperatorEntropy_def,
    show tLog 0 = Real.log from funext tLog_zero]
  rfl

/-- Convergence of the Tsallis relative operator entropy to the relative operator entropy as
$t \to 0^+$: $\lim_{t \to 0^+} T_t(A | B) = S(A | B)$ in operator norm. -/
theorem tendsto_tsallisRelativeOperatorEntropy_zero {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    Tendsto (fun t : ℝ ↦ tsallisRelativeOperatorEntropy t A B) (𝓝[>] 0)
      (𝓝 (relativeOperatorEntropy A B)) := by
  set X : E →L[ℂ] E := CFC.conjSqrt A⁻¹ʳ B
  have hcfc_lim : Tendsto (fun t : ℝ ↦ cfc (tLog t) X) (𝓝[>] 0) (𝓝 (CFC.log X)) := by
    refine (CFC.tendsto_cfc_rpow_sub_one_log (isStrictlyPositive_conjSqrt_inv hA hB)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [show (fun r : ℝ ↦ t⁻¹ * (r ^ t - 1)) = tLog t from
      funext fun r ↦ by rw [tLog_of_ne_zero (ne_of_gt ht), div_eq_inv_mul]]
  rw [show (fun t : ℝ ↦ tsallisRelativeOperatorEntropy t A B) =
      fun t : ℝ ↦ CFC.conjSqrt A (cfc (tLog t) X) from
      funext fun t ↦ tsallisRelativeOperatorEntropy_def t A B,
    relativeOperatorEntropy_def]
  exact ((CFC.conjSqrt A).continuous.tendsto (CFC.log X)).comp hcfc_lim

end OperatorDefs

/-! ### Lemma 2.1: Convexity and Concavity of the $t$-Logarithmic Function -/

private def tsallisAux (y : ℝ) : ℝ :=
  y * (Real.log y) ^ 2 - 2 * y * Real.log y + 2 * y - 2

private lemma hasDerivAt_tsallisAux {y : ℝ} (hy : 0 < y) :
    HasDerivAt tsallisAux ((Real.log y) ^ 2) y := by
  unfold tsallisAux
  have hlog : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.ne'
  have h1 := (hasDerivAt_id' y).fun_mul (hlog.fun_pow 2)
  have h2 := ((hasDerivAt_id' y).const_mul 2).fun_mul hlog
  have h3 := (hasDerivAt_id' y).const_mul 2
  refine (((h1.fun_sub h2).fun_add h3).fun_sub (hasDerivAt_const y (2 : ℝ))).congr_deriv ?_
  have hy' : y ≠ 0 := hy.ne'
  field_simp; ring

private lemma tsallisAux_monotoneOn : MonotoneOn tsallisAux (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
    (fun y hy ↦ (hasDerivAt_tsallisAux hy).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun y hy ↦ (hasDerivAt_tsallisAux hy).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro y hy
    rw [(hasDerivAt_tsallisAux hy).deriv]
    exact sq_nonneg _

private lemma hasDerivAt_tLog {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ tLog s x)
      ((t * x ^ t * Real.log x - (x ^ t - 1)) / t ^ 2) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ x ^ s) (x ^ t * Real.log x) t := by
    simpa [mul_comm] using (hasDerivAt_id' t).const_rpow hx
  have hdiv : HasDerivAt (fun s : ℝ ↦ (x ^ s - 1) / s)
      ((t * x ^ t * Real.log x - (x ^ t - 1)) / t ^ 2) t :=
    ((hpow.sub_const 1).fun_div (hasDerivAt_id' t) ht.ne').congr_deriv (by ring)
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact tLog_of_ne_zero (ne_of_gt hs) x

private lemma hasDerivAt_deriv_tLog {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (deriv (fun s : ℝ ↦ tLog s x))
      ((1 / t ^ 3) * tsallisAux (x ^ t)) t := by
  set g : ℝ → ℝ := fun s ↦ (s * x ^ s * Real.log x - (x ^ s - 1)) / s ^ 2
  have hpow : HasDerivAt (fun s : ℝ ↦ x ^ s) (x ^ t * Real.log x) t := by
    simpa [mul_comm] using (hasDerivAt_id' t).const_rpow hx
  have hnum := (((hasDerivAt_id' t).fun_mul hpow).mul_const (Real.log x)).fun_sub (hpow.sub_const 1)
  have hg : HasDerivAt g ((1 / t ^ 3) * tsallisAux (x ^ t)) t := by
    refine (hnum.fun_div ((hasDerivAt_id' t).fun_pow 2) (pow_ne_zero 2 ht.ne')).congr_deriv ?_
    unfold tsallisAux; rw [Real.log_rpow hx]
    have ht' : t ≠ 0 := ht.ne'
    field_simp; ring
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact (hasDerivAt_tLog hx hs).deriv

private lemma differentiableOn_tLog_Ioi {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℝ (fun s : ℝ ↦ tLog s x) (interior (Ici 0)) ∧
      DifferentiableOn ℝ (deriv (fun s : ℝ ↦ tLog s x)) (interior (Ici 0)) := by
  rw [interior_Ici]
  exact ⟨fun t ht ↦ (hasDerivAt_tLog hx ht).differentiableAt.differentiableWithinAt,
    fun t ht ↦ (hasDerivAt_deriv_tLog hx ht).differentiableAt.differentiableWithinAt⟩

/-- **Lemma 2.1 (convex case)**: for $x \ge 1$, the $t$-logarithmic function $t \mapsto \ln_t x$
is convex on $(0, \infty)$ and on $[0, \infty)$. -/
theorem lemma_2_1_convex {x : ℝ} (hx : 1 ≤ x) :
    ConvexOn ℝ (Ioi 0) (fun t : ℝ ↦ tLog t x) ∧ ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ tLog t x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hIci : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ tLog t x) := by
    refine convexOn_of_deriv2_nonneg (convex_Ici (0 : ℝ)) (continuousOn_tLog_Ici hx_pos)
      (differentiableOn_tLog_Ioi hx_pos).1 (differentiableOn_tLog_Ioi hx_pos).2 ?_
    rw [interior_Ici]
    intro t ht
    have ht_pos : 0 < t := ht
    change 0 ≤ deriv (deriv (fun s : ℝ ↦ tLog s x)) t
    rw [(hasDerivAt_deriv_tLog hx_pos ht_pos).deriv]
    have haux : 0 ≤ tsallisAux (x ^ t) := by
      rw [show (0 : ℝ) = tsallisAux 1 by simp [tsallisAux]]
      have hge := Real.one_le_rpow hx ht_pos.le
      exact tsallisAux_monotoneOn zero_lt_one (lt_of_lt_of_le zero_lt_one hge) hge
    exact mul_nonneg (by positivity) haux
  exact ⟨hIci.subset Ioi_subset_Ici_self (convex_Ioi 0), hIci⟩

/-- **Lemma 2.1 (concave case)**: for $0 < x \le 1$, the $t$-logarithmic function
$t \mapsto \ln_t x$ is concave on $(0, \infty)$ and on $[0, \infty)$. -/
theorem lemma_2_1_concave {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    ConcaveOn ℝ (Ioi 0) (fun t : ℝ ↦ tLog t x) ∧ ConcaveOn ℝ (Ici 0) (fun t : ℝ ↦ tLog t x) := by
  have hIci : ConcaveOn ℝ (Ici 0) (fun t : ℝ ↦ tLog t x) := by
    refine concaveOn_of_deriv2_nonpos (convex_Ici (0 : ℝ)) (continuousOn_tLog_Ici hx₀)
      (differentiableOn_tLog_Ioi hx₀).1 (differentiableOn_tLog_Ioi hx₀).2 ?_
    rw [interior_Ici]
    intro t ht
    have ht_pos : 0 < t := ht
    change deriv (deriv (fun s : ℝ ↦ tLog s x)) t ≤ 0
    rw [(hasDerivAt_deriv_tLog hx₀ ht_pos).deriv]
    have haux : tsallisAux (x ^ t) ≤ 0 := by
      rw [show (0 : ℝ) = tsallisAux 1 by simp [tsallisAux]]
      exact tsallisAux_monotoneOn (Real.rpow_pos_of_pos hx₀ t) zero_lt_one
        (Real.rpow_le_one hx₀.le hx₁ ht_pos.le)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) haux
  exact ⟨hIci.subset Ioi_subset_Ici_self (convex_Ioi 0), hIci⟩

/-- **Lemma 2.1**: combined convexity ($x \ge 1$) and concavity ($0 < x \le 1$) of
$t \mapsto \ln_t x$. -/
theorem lemma_2_1 {x : ℝ} :
    (1 ≤ x → ConvexOn ℝ (Ioi 0) (fun t : ℝ ↦ tLog t x) ∧
      ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ tLog t x)) ∧
    (0 < x → x ≤ 1 → ConcaveOn ℝ (Ioi 0) (fun t : ℝ ↦ tLog t x) ∧
      ConcaveOn ℝ (Ici 0) (fun t : ℝ ↦ tLog t x)) :=
  ⟨fun hx ↦ lemma_2_1_convex hx, fun hx₀ hx₁ ↦ lemma_2_1_concave hx₀ hx₁⟩

section OperatorResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### Proposition 2.1: Convexity and Concavity of $t \mapsto T_t(A | B)$ -/

private lemma one_le_spectrum_conjSqrt_of_le {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (hAB : A ≤ B) :
    ∀ r ∈ spectrum ℝ (CFC.conjSqrt A⁻¹ʳ B), 1 ≤ r := by
  have h1X : (1 : E →L[ℂ] E) ≤ CFC.conjSqrt A⁻¹ʳ B := by
    rw [← CFC.conjSqrt_ringInverse_self A hA]; exact CFC.conjSqrt_le_conjSqrt hAB
  exact (CFC.one_le_iff _ (isStrictlyPositive_conjSqrt_inv hA hB).isSelfAdjoint).mp h1X

private lemma spectrum_conjSqrt_le_one_of_ge {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (hBA : B ≤ A) :
    ∀ r ∈ spectrum ℝ (CFC.conjSqrt A⁻¹ʳ B), r ≤ 1 := by
  have hX1 : CFC.conjSqrt A⁻¹ʳ B ≤ algebraMap ℝ (E →L[ℂ] E) 1 := by
    rw [map_one, ← CFC.conjSqrt_ringInverse_self A hA]; exact CFC.conjSqrt_le_conjSqrt hBA
  exact (le_algebraMap_iff_spectrum_le (a := CFC.conjSqrt A⁻¹ʳ B)
    (isStrictlyPositive_conjSqrt_inv hA hB).isSelfAdjoint).mp hX1

private lemma cfc_convexComb_tLog {X : E →L[ℂ] E} (hX : IsStrictlyPositive X) (a b t : ℝ) :
    cfc (fun r ↦ (1 - t) * tLog a r + t * tLog b r) X =
      (1 - t) • cfc (tLog a) X + t • cfc (tLog b) X := by
  have hca := continuousOn_tLog_spectrum hX a
  have hcb := continuousOn_tLog_spectrum hX b
  rw [cfc_add (f := fun r ↦ (1 - t) * tLog a r) (g := fun r ↦ t * tLog b r)
      (hf := continuousOn_const.mul hca) (hg := continuousOn_const.mul hcb),
    cfc_const_mul (1 - t) (tLog a) X hca, cfc_const_mul t (tLog b) X hcb]

/-- **Proposition 2.1 (convex case)**: if $0 < A \le B$, then
$T_{(1 - t) a + t b}(A | B) \le (1 - t) T_a(A | B) + t T_b(A | B)$ for all
$a, b \in (0, 1]$ and $t \in [0, 1]$. -/
theorem proposition_2_1_le {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A)
    (hB : IsStrictlyPositive B) (hAB : A ≤ B) {a b t : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (hb : b ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    tsallisRelativeOperatorEntropy ((1 - t) * a + t * b) A B ≤
      (1 - t) • tsallisRelativeOperatorEntropy a A B +
        t • tsallisRelativeOperatorEntropy b A B := by
  have hX := isStrictlyPositive_conjSqrt_inv hA hB
  have hcfc : cfc (tLog ((1 - t) * a + t * b)) (CFC.conjSqrt A⁻¹ʳ B) ≤
      (1 - t) • cfc (tLog a) (CFC.conjSqrt A⁻¹ʳ B) +
        t • cfc (tLog b) (CFC.conjSqrt A⁻¹ʳ B) := by
    rw [← cfc_convexComb_tLog hX a b t]
    exact cfc_mono (hf := continuousOn_tLog_spectrum hX _)
      (hg := (continuousOn_const.mul (continuousOn_tLog_spectrum hX a)).add
        (continuousOn_const.mul (continuousOn_tLog_spectrum hX b))) fun r hr ↦ by
      simpa only [smul_eq_mul] using (lemma_2_1_convex
        (one_le_spectrum_conjSqrt_of_le hA hB hAB r hr)).1.2 ha.1 hb.1
          (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa only [tsallisRelativeOperatorEntropy_def, map_add, map_smul] using
    CFC.conjSqrt_le_conjSqrt (c := A) hcfc

/-- **Proposition 2.1 (concave case)**: if $0 < B \le A$, then
$(1 - t) T_a(A | B) + t T_b(A | B) \le T_{(1 - t) a + t b}(A | B)$ for all
$a, b \in (0, 1]$ and $t \in [0, 1]$. -/
theorem proposition_2_1_ge {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A)
    (hB : IsStrictlyPositive B) (hBA : B ≤ A) {a b t : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (hb : b ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • tsallisRelativeOperatorEntropy a A B +
      t • tsallisRelativeOperatorEntropy b A B ≤
      tsallisRelativeOperatorEntropy ((1 - t) * a + t * b) A B := by
  have hX := isStrictlyPositive_conjSqrt_inv hA hB
  have hcfc : (1 - t) • cfc (tLog a) (CFC.conjSqrt A⁻¹ʳ B) +
      t • cfc (tLog b) (CFC.conjSqrt A⁻¹ʳ B) ≤
      cfc (tLog ((1 - t) * a + t * b)) (CFC.conjSqrt A⁻¹ʳ B) := by
    rw [← cfc_convexComb_tLog hX a b t]
    exact cfc_mono
      (hf := (continuousOn_const.mul (continuousOn_tLog_spectrum hX a)).add
        (continuousOn_const.mul (continuousOn_tLog_spectrum hX b)))
      (hg := continuousOn_tLog_spectrum hX _) fun r hr ↦ by
      simpa only [smul_eq_mul] using (lemma_2_1_concave
        (spectrum_pos_of_isStrictlyPositive hX r hr)
        (spectrum_conjSqrt_le_one_of_ge hA hB hBA r hr)).1.2 ha.1 hb.1
          (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa only [tsallisRelativeOperatorEntropy_def, map_add, map_smul] using
    CFC.conjSqrt_le_conjSqrt (c := A) hcfc

/-- **Proposition 2.1**: combined operator convexity ($A \le B$) and concavity ($B \le A$) of
$t \mapsto T_t(A | B)$. -/
theorem proposition_2_1 {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    {a b t : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (A ≤ B → tsallisRelativeOperatorEntropy ((1 - t) * a + t * b) A B ≤
      (1 - t) • tsallisRelativeOperatorEntropy a A B +
        t • tsallisRelativeOperatorEntropy b A B) ∧
    (B ≤ A → (1 - t) • tsallisRelativeOperatorEntropy a A B +
      t • tsallisRelativeOperatorEntropy b A B ≤
        tsallisRelativeOperatorEntropy ((1 - t) * a + t * b) A B) :=
  ⟨fun hAB ↦ proposition_2_1_le hA hB hAB ha hb ht,
    fun hBA ↦ proposition_2_1_ge hA hB hBA ha hb ht⟩

/-! ### Theorem 2.7: Two-Sided Refinements and Counterexample to the Unconditioned Claim -/

private lemma theorem_2_7_lift {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A)
    (hB : IsStrictlyPositive B) {t c₁ c₂ : ℝ}
    (hpt : ∀ r ∈ spectrum ℝ (CFC.conjSqrt A⁻¹ʳ B),
      c₁ * ((r - 1 + Real.log r) / 2 - 2 * (Real.sqrt r - 1)) ≤
          (1 - t) * Real.log r + t * (r - 1) - tLog t r ∧
        (1 - t) * Real.log r + t * (r - 1) - tLog t r ≤
          c₂ * ((r - 1 + Real.log r) / 2 - 2 * (Real.sqrt r - 1))) :
    c₁ • ((1 / 2 : ℝ) • (B - A + relativeOperatorEntropy A B) -
          (2 : ℝ) • (TauCeti.geometricMean A B - A)) ≤
      (1 - t) • relativeOperatorEntropy A B + t • (B - A) -
        tsallisRelativeOperatorEntropy t A B ∧
    (1 - t) • relativeOperatorEntropy A B + t • (B - A) -
        tsallisRelativeOperatorEntropy t A B ≤
      c₂ • ((1 / 2 : ℝ) • (B - A + relativeOperatorEntropy A B) -
          (2 : ℝ) • (TauCeti.geometricMean A B - A)) := by
  set X : E →L[ℂ] E := CFC.conjSqrt A⁻¹ʳ B
  have hX := isStrictlyPositive_conjSqrt_inv hA hB
  have hclog := continuousOn_log_spectrum hX
  have hcsub : ContinuousOn (fun r : ℝ ↦ r - 1) (spectrum ℝ X) :=
    continuousOn_id.sub continuousOn_const
  have hc1 : ContinuousOn (fun r : ℝ ↦ r - 1 + Real.log r) (spectrum ℝ X) := hcsub.add hclog
  have hc2 : ContinuousOn (fun r : ℝ ↦ Real.sqrt r - 1) (spectrum ℝ X) :=
    Real.continuous_sqrt.continuousOn.sub continuousOn_const
  have hc_mid : ContinuousOn (fun r : ℝ ↦ (r - 1 + Real.log r) / 2 - 2 * (Real.sqrt r - 1))
      (spectrum ℝ X) := (hc1.div_const 2).sub (continuousOn_const.mul hc2)
  have hc_lin : ContinuousOn (fun r : ℝ ↦ (1 - t) * Real.log r + t * (r - 1) - tLog t r)
      (spectrum ℝ X) :=
    ((continuousOn_const.mul hclog).add (continuousOn_const.mul hcsub)).sub
      (continuousOn_tLog_spectrum hX t)
  have hmid_eq : CFC.conjSqrt A
      (cfc (fun r : ℝ ↦ (r - 1 + Real.log r) / 2 - 2 * (Real.sqrt r - 1)) X) =
      (1 / 2 : ℝ) • (B - A + relativeOperatorEntropy A B) -
        (2 : ℝ) • (TauCeti.geometricMean A B - A) := by
    have hcfc : cfc (fun r : ℝ ↦ (r - 1 + Real.log r) / 2 - 2 * (Real.sqrt r - 1)) X =
        (1 / 2 : ℝ) • (X - 1 + CFC.log X) - (2 : ℝ) • (CFC.sqrt X - 1) := by
      rw [show (fun r : ℝ ↦ (r - 1 + Real.log r) / 2 - 2 * (Real.sqrt r - 1)) =
          fun r : ℝ ↦ (1 / 2 : ℝ) * (r - 1 + Real.log r) - (2 : ℝ) * (Real.sqrt r - 1) from
          funext fun r ↦ by ring,
        cfc_sub (f := fun r : ℝ ↦ (1 / 2 : ℝ) * (r - 1 + Real.log r))
          (g := fun r : ℝ ↦ (2 : ℝ) * (Real.sqrt r - 1)) X
          (continuousOn_const.mul hc1) (continuousOn_const.mul hc2),
        cfc_const_mul (1 / 2 : ℝ) _ X hc1, cfc_const_mul (2 : ℝ) _ X hc2,
        cfc_add (f := fun r : ℝ ↦ r - 1) (g := Real.log) X hcsub hclog,
        cfc_sub (f := fun r : ℝ ↦ r) (g := fun _ : ℝ ↦ (1 : ℝ)) X
          continuousOn_id continuousOn_const,
        cfc_sub (f := Real.sqrt) (g := fun _ : ℝ ↦ (1 : ℝ)) X
          Real.continuous_sqrt.continuousOn continuousOn_const,
        cfc_id' ℝ X hX.isSelfAdjoint, cfc_const_one ℝ X]
      rw [show cfc Real.sqrt X = CFC.sqrt X by
        rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hX.nonneg]
        exact cfc_congr fun r _ ↦ Real.sqrt_eq_rpow r]
      rfl
    rw [hcfc, map_sub, map_smul, map_smul, map_add, map_sub, map_sub,
      CFC.conjSqrt_conjSqrt_ringInverse A B hA, CFC.conjSqrt_one A hA.nonneg,
      ← relativeOperatorEntropy_def, ← TauCeti.geometricMean_def]
  have hlin_eq : CFC.conjSqrt A
      (cfc (fun r : ℝ ↦ (1 - t) * Real.log r + t * (r - 1) - tLog t r) X) =
      (1 - t) • relativeOperatorEntropy A B + t • (B - A) -
        tsallisRelativeOperatorEntropy t A B := by
    have hcfc : cfc (fun r : ℝ ↦ (1 - t) * Real.log r + t * (r - 1) - tLog t r) X =
        (1 - t) • CFC.log X + t • (X - 1) - cfc (tLog t) X := by
      rw [cfc_sub (f := fun r : ℝ ↦ (1 - t) * Real.log r + t * (r - 1)) (g := tLog t) X
          ((continuousOn_const.mul hclog).add (continuousOn_const.mul hcsub))
          (continuousOn_tLog_spectrum hX t),
        cfc_add (f := fun r ↦ (1 - t) * Real.log r) (g := fun r ↦ t * (r - 1)) X
          (continuousOn_const.mul hclog) (continuousOn_const.mul hcsub),
        cfc_const_mul (1 - t) Real.log X hclog, cfc_const_mul t _ X hcsub,
        cfc_sub (f := fun r : ℝ ↦ r) (g := fun _ : ℝ ↦ (1 : ℝ)) X
          continuousOn_id continuousOn_const,
        cfc_id' ℝ X hX.isSelfAdjoint, cfc_const_one ℝ X]
      rfl
    rw [hcfc, map_sub, map_add, map_smul, map_smul, map_sub,
      CFC.conjSqrt_conjSqrt_ringInverse A B hA, CFC.conjSqrt_one A hA.nonneg,
      ← relativeOperatorEntropy_def, ← tsallisRelativeOperatorEntropy_def]
  have hlow : c₁ • cfc (fun r : ℝ ↦ (r - 1 + Real.log r) / 2 - 2 * (Real.sqrt r - 1)) X ≤
      cfc (fun r : ℝ ↦ (1 - t) * Real.log r + t * (r - 1) - tLog t r) X := by
    rw [← cfc_const_mul c₁ _ X hc_mid]
    exact cfc_mono (hf := continuousOn_const.mul hc_mid) (hg := hc_lin) fun r hr ↦ (hpt r hr).1
  have hup : cfc (fun r : ℝ ↦ (1 - t) * Real.log r + t * (r - 1) - tLog t r) X ≤
      c₂ • cfc (fun r : ℝ ↦ (r - 1 + Real.log r) / 2 - 2 * (Real.sqrt r - 1)) X := by
    rw [← cfc_const_mul c₂ _ X hc_mid]
    exact cfc_mono (hf := hc_lin) (hg := continuousOn_const.mul hc_mid) fun r hr ↦ (hpt r hr).2
  exact ⟨by simpa only [map_smul, hmid_eq, hlin_eq] using CFC.conjSqrt_le_conjSqrt (c := A) hlow,
    by simpa only [map_smul, hmid_eq, hlin_eq] using CFC.conjSqrt_le_conjSqrt (c := A) hup⟩

/-- **Theorem 2.7 (sharp repair under $A \le B$)**: for strictly positive operators
$A, B \in \mathcal{B}(\mathcal{H})$ with $A \le B$ and $t \in (0, 1]$, with
$r = \min\{t, 1 - t\}$ and $R = \max\{t, 1 - t\}$,
$$2 r \left(\frac{B - A + S(A | B)}{2} - 2(A \sharp B - A)\right)
  \le (1 - t) S(A | B) + t(B - A) - T_t(A | B)
  \le 2 R \left(\frac{B - A + S(A | B)}{2} - 2(A \sharp B - A)\right).$$ -/
theorem theorem_2_7_of_le {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    (hAB : A ≤ B) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (2 * min t (1 - t)) •
        ((1 / 2 : ℝ) • (B - A + relativeOperatorEntropy A B) -
          (2 : ℝ) • (TauCeti.geometricMean A B - A)) ≤
      (1 - t) • relativeOperatorEntropy A B + t • (B - A) -
        tsallisRelativeOperatorEntropy t A B ∧
    (1 - t) • relativeOperatorEntropy A B + t • (B - A) -
        tsallisRelativeOperatorEntropy t A B ≤
      (2 * max t (1 - t)) •
        ((1 / 2 : ℝ) • (B - A + relativeOperatorEntropy A B) -
          (2 : ℝ) • (TauCeti.geometricMean A B - A)) := by
  refine theorem_2_7_lift hA hB fun r hr ↦ ?_
  have h := lemma_1_1 (lemma_2_1_convex (one_le_spectrum_conjSqrt_of_le hA hB hAB r hr)).2
    (a := 0) (b := 1) le_rfl zero_le_one ⟨ht.1.le, ht.2⟩
  rw [show (1 - t) * (0 : ℝ) + t * 1 = t by ring, show ((0 : ℝ) + 1) / 2 = 1 / 2 by ring,
    tLog_zero, tLog_one, tLog_half] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Theorem 2.7 (reversed inequality under $B \le A$)**: for strictly positive operators
$A, B \in \mathcal{B}(\mathcal{H})$ with $B \le A$ and $t \in (0, 1]$, both inequalities reverse:
$$2 R \left(\frac{B - A + S(A | B)}{2} - 2(A \sharp B - A)\right)
  \le (1 - t) S(A | B) + t(B - A) - T_t(A | B)
  \le 2 r \left(\frac{B - A + S(A | B)}{2} - 2(A \sharp B - A)\right).$$ -/
theorem theorem_2_7_of_ge {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    (hBA : B ≤ A) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (2 * max t (1 - t)) •
        ((1 / 2 : ℝ) • (B - A + relativeOperatorEntropy A B) -
          (2 : ℝ) • (TauCeti.geometricMean A B - A)) ≤
      (1 - t) • relativeOperatorEntropy A B + t • (B - A) -
        tsallisRelativeOperatorEntropy t A B ∧
    (1 - t) • relativeOperatorEntropy A B + t • (B - A) -
        tsallisRelativeOperatorEntropy t A B ≤
      (2 * min t (1 - t)) •
        ((1 / 2 : ℝ) • (B - A + relativeOperatorEntropy A B) -
          (2 : ℝ) • (TauCeti.geometricMean A B - A)) := by
  have hX := isStrictlyPositive_conjSqrt_inv hA hB
  refine theorem_2_7_lift hA hB fun r hr ↦ ?_
  have h := lemma_1_1
    (lemma_2_1_concave (spectrum_pos_of_isStrictlyPositive hX r hr)
      (spectrum_conjSqrt_le_one_of_ge hA hB hBA r hr)).2.neg
    (a := 0) (b := 1) le_rfl zero_le_one ⟨ht.1.le, ht.2⟩
  simp only [Pi.neg_apply] at h
  rw [show (1 - t) * (0 : ℝ) + t * 1 = t by ring, show ((0 : ℝ) + 1) / 2 = 1 / 2 by ring,
    tLog_zero, tLog_one, tLog_half] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma isStrictlyPositive_smul_one {c : ℝ} (hc : 0 < c) :
    IsStrictlyPositive (c • (1 : E →L[ℂ] E)) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  refine IsUnit.isStrictlyPositive
    ((isUnit_iff_ne_zero.mpr hc.ne').map (algebraMap ℝ (E →L[ℂ] E))) ?_
  rw [Algebra.algebraMap_eq_smul_one]
  exact smul_nonneg hc.le zero_le_one

private lemma sqrt_smul_one {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : E →L[ℂ] E)) = Real.sqrt c • (1 : E →L[ℂ] E) := by
  rw [CFC.sqrt_eq_iff (c • 1) (Real.sqrt c • 1) (smul_nonneg hc zero_le_one)
    (smul_nonneg (Real.sqrt_nonneg c) zero_le_one)]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, Real.mul_self_sqrt hc]

private lemma conjSqrt_smul_one {c : ℝ} (hc : 0 ≤ c) (T : E →L[ℂ] E) :
    CFC.conjSqrt (c • (1 : E →L[ℂ] E)) T = c • T := by
  rw [CFC.conjSqrt_apply, sqrt_smul_one hc]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, Real.mul_self_sqrt hc]

omit [CompleteSpace E] in
private lemma ringInverse_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : E →L[ℂ] E))⁻¹ʳ = c⁻¹ • (1 : E →L[ℂ] E) := by
  let u : (E →L[ℂ] E)ˣ :=
    ⟨c • 1, c⁻¹ • 1,
      by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul],
      by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  exact Ring.inverse_unit u

omit [CompleteSpace E] in
private lemma le_of_smul_one_le [Nontrivial E] {c₁ c₂ : ℝ}
    (h : c₁ • (1 : E →L[ℂ] E) ≤ c₂ • (1 : E →L[ℂ] E)) : c₁ ≤ c₂ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpos := (show 0 ≤ (c₂ - c₁) • (1 : E →L[ℂ] E) by rw [sub_smul]; exact sub_nonneg.mpr h)
    |>.re_inner_nonneg_left x
  rw [sub_zero, smul_apply, one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hpos
  have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  nlinarith

/-- **Counterexample to the unconditioned statement of Theorem 2.7**: on any nontrivial complex
Hilbert space $E$, taking $A = 16 \cdot 1$, $B = 1$, and $t = 1/4$ satisfies $A > 0$, $B > 0$,
and $t \in (0, 1]$, yet both inequalities in the unconditioned claim fail strictly. -/
theorem theorem_2_7_counterexample [Nontrivial E] :
    let A : E →L[ℂ] E := (16 : ℝ) • 1
    let B : E →L[ℂ] E := 1
    let t : ℝ := 1 / 4
    IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ t ∈ Ioc (0 : ℝ) 1 ∧
      ¬ ((2 * min t (1 - t)) •
            ((1 / 2 : ℝ) • (B - A + relativeOperatorEntropy A B) -
              (2 : ℝ) • (TauCeti.geometricMean A B - A)) ≤
          (1 - t) • relativeOperatorEntropy A B + t • (B - A) -
            tsallisRelativeOperatorEntropy t A B) ∧
      ¬ ((1 - t) • relativeOperatorEntropy A B + t • (B - A) -
            tsallisRelativeOperatorEntropy t A B ≤
          (2 * max t (1 - t)) •
            ((1 / 2 : ℝ) • (B - A + relativeOperatorEntropy A B) -
              (2 : ℝ) • (TauCeti.geometricMean A B - A))) := by
  intro A B t
  have hA : IsStrictlyPositive A := isStrictlyPositive_smul_one (by norm_num)
  have hB : IsStrictlyPositive B := by
    have h1 := isStrictlyPositive_smul_one (E := E) (c := 1) zero_lt_one; rwa [one_smul] at h1
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num [t], by norm_num [t]⟩
  have hX : CFC.conjSqrt A⁻¹ʳ B = (1 / 16 : ℝ) • (1 : E →L[ℂ] E) := by
    dsimp [A, B]; rw [ringInverse_smul_one (by norm_num), conjSqrt_smul_one (by norm_num), one_div]
  have hS : relativeOperatorEntropy A B = (-64 * Real.log 2 : ℝ) • (1 : E →L[ℂ] E) := by
    rw [relativeOperatorEntropy_def, hX, ← Algebra.algebraMap_eq_smul_one (1 / 16 : ℝ),
      CFC.log_algebraMap, Algebra.algebraMap_eq_smul_one, conjSqrt_smul_one (by norm_num),
      smul_smul]
    congr 1
    rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
  have hG : TauCeti.geometricMean A B = (4 : ℝ) • (1 : E →L[ℂ] E) := by
    rw [TauCeti.geometricMean_def, hX, sqrt_smul_one (by norm_num),
      conjSqrt_smul_one (by norm_num), smul_smul]
    congr 1
    rw [show Real.sqrt (1 / 16 : ℝ) = 1 / 4 from
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)]
    norm_num
  have hT : tsallisRelativeOperatorEntropy t A B = (-32 : ℝ) • (1 : E →L[ℂ] E) := by
    rw [tsallisRelativeOperatorEntropy_def, hX, ← Algebra.algebraMap_eq_smul_one (1 / 16 : ℝ),
      cfc_algebraMap (1 / 16 : ℝ) (tLog t), Algebra.algebraMap_eq_smul_one,
      conjSqrt_smul_one (by norm_num), smul_smul]
    congr 1
    rw [tLog_of_ne_zero (by norm_num [t])]
    have hrpow : (1 / 16 : ℝ) ^ (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [show t = (1 / 4 : ℝ) from rfl, hrpow]; norm_num
  have hM : (1 / 2 : ℝ) • (B - A + relativeOperatorEntropy A B) -
      (2 : ℝ) • (TauCeti.geometricMean A B - A) =
      (33 / 2 - 32 * Real.log 2 : ℝ) • (1 : E →L[ℂ] E) := by
    rw [hS, hG]; dsimp [A, B]; rw [← one_smul ℝ (1 : E →L[ℂ] E)]
    simp only [← sub_smul, ← add_smul, smul_smul]; congr 1; ring
  have hD : (1 - t) • relativeOperatorEntropy A B + t • (B - A) -
      tsallisRelativeOperatorEntropy t A B =
      (113 / 4 - 48 * Real.log 2 : ℝ) • (1 : E →L[ℂ] E) := by
    rw [hS, hT]; dsimp [A, B, t]; rw [← one_smul ℝ (1 : E →L[ℂ] E)]
    simp only [← sub_smul, ← add_smul, smul_smul]; congr 1; ring
  refine ⟨hA, hB, ht, ?_, ?_⟩
  · intro hle
    rw [hM, hD, show 2 * min t (1 - t) = (1 / 2 : ℝ) by dsimp [t]; norm_num, smul_smul] at hle
    have hsc := le_of_smul_one_le hle
    have hlog2 := Real.log_two_gt_d9
    linarith
  · intro hle
    rw [hM, hD, show 2 * max t (1 - t) = (3 / 2 : ℝ) by dsimp [t]; norm_num, smul_smul] at hle
    have hsc := le_of_smul_one_le hle
    linarith

/-! ### Theorem 2.8: Monotonicity of $t \mapsto T_t(A | B)$ -/

/-- Convexity of $t \mapsto \mathrm{Re}\langle (A \sharp_t B) x, x \rangle$ on $[0, 1]$, obtained
directly from `remark_1_1_log_convex` applied to $X = A^{-1/2} B A^{-1/2}$ and $y = A^{1/2} x$. -/
theorem convexOn_re_inner_operatorWeightedGeometricMean_Icc {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    ConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ ↦ RCLike.re ⟪operatorWeightedGeometricMean t A B x, x⟫_ℂ) := by
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  rw [show (fun t : ℝ ↦ RCLike.re ⟪operatorWeightedGeometricMean t A B x, x⟫_ℂ) =
      fun t : ℝ ↦ RCLike.re ⟪((CFC.conjSqrt A⁻¹ʳ B) ^ t) (CFC.sqrt A x), CFC.sqrt A x⟫_ℂ from
      funext fun t ↦ by
        rw [operatorWeightedGeometricMean_def, CFC.conjSqrt_apply, mul_apply_eq_comp,
          mul_apply_eq_comp, hsqrt_sa.isSymmetric.apply_clm]]
  by_cases hy : CFC.sqrt A x = 0
  · simp only [hy, map_zero, inner_zero_left]
    exact convexOn_const 0 (convex_Icc 0 1)
  · exact (remark_1_1_log_convex (isStrictlyPositive_conjSqrt_inv hA hB) hy).2

/-- Convexity of $t \mapsto \mathrm{Re}\langle (A \sharp_t B) x, x \rangle$ on $[0, \infty)$ for
strictly positive operators $A, B \in \mathcal{B}(\mathcal{H})$ and every $x \in \mathcal{H}$. -/
theorem convexOn_re_inner_operatorWeightedGeometricMean_Ici {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    ConvexOn ℝ (Ici (0 : ℝ))
      (fun t : ℝ ↦ RCLike.re ⟪operatorWeightedGeometricMean t A B x, x⟫_ℂ) := by
  set X : E →L[ℂ] E := CFC.conjSqrt A⁻¹ʳ B
  have hX := isStrictlyPositive_conjSqrt_inv hA hB
  have hspec := spectrum_pos_of_isStrictlyPositive hX
  refine ⟨convex_Ici (0 : ℝ), fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpt : ∀ r ∈ spectrum ℝ X, r ^ (a * t₁ + b * t₂) ≤ a * r ^ t₁ + b * r ^ t₂ := by
    intro r hr
    have hr_pos := hspec r hr
    rw [Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hr_pos,
      show Real.log r * (a * t₁ + b * t₂) = a * (Real.log r * t₁) + b * (Real.log r * t₂) by ring]
    simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hc1 : ContinuousOn (fun r : ℝ ↦ r ^ t₁) (spectrum ℝ X) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (hspec r hr).ne'
  have hc2 : ContinuousOn (fun r : ℝ ↦ r ^ t₂) (spectrum ℝ X) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (hspec r hr).ne'
  have hcfc : X ^ (a * t₁ + b * t₂) ≤ a • (X ^ t₁) + b • (X ^ t₂) := by
    rw [CFC.rpow_eq_cfc_real hX.nonneg, CFC.rpow_eq_cfc_real hX.nonneg,
      CFC.rpow_eq_cfc_real hX.nonneg]
    calc cfc (fun r : ℝ ↦ r ^ (a * t₁ + b * t₂)) X
        ≤ cfc (fun r : ℝ ↦ a * r ^ t₁ + b * r ^ t₂) X :=
          cfc_mono (hf := continuousOn_id.rpow_const fun r hr ↦ Or.inl (hspec r hr).ne')
            (hg := (continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)) hpt
      _ = a • cfc (fun r : ℝ ↦ r ^ t₁) X + b • cfc (fun r : ℝ ↦ r ^ t₂) X := by
          rw [cfc_add (f := fun r ↦ a * r ^ t₁) (g := fun r ↦ b * r ^ t₂)
            (hf := continuousOn_const.mul hc1) (hg := continuousOn_const.mul hc2),
            cfc_const_mul a _ X hc1, cfc_const_mul b _ X hc2]
  have hop : operatorWeightedGeometricMean (a * t₁ + b * t₂) A B ≤
      a • operatorWeightedGeometricMean t₁ A B + b • operatorWeightedGeometricMean t₂ A B := by
    simpa only [operatorWeightedGeometricMean_def, map_add, map_smul] using
      CFC.conjSqrt_le_conjSqrt (c := A) hcfc
  have hre := (sub_nonneg.mpr hop).re_inner_nonneg_left x
  simp only [sub_apply, add_apply, smul_apply, zero_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_sub_left, inner_add_left,
    inner_smul_left, inner_zero_left, RCLike.conj_ofReal, map_sub, map_add, map_zero,
    RCLike.re_ofReal_mul] at hre
  linarith

private lemma isSelfAdjoint_conjSqrt {A T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (CFC.conjSqrt A T) := by
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  rw [CFC.conjSqrt_apply, IsSelfAdjoint, star_mul, star_mul, hsqrt_sa.star_eq, hT.star_eq,
    mul_assoc]

private lemma isSelfAdjoint_tsallisRelativeOperatorEntropy (t : ℝ) (A B : E →L[ℂ] E) :
    IsSelfAdjoint (tsallisRelativeOperatorEntropy t A B) := by
  rw [tsallisRelativeOperatorEntropy_def]
  exact isSelfAdjoint_conjSqrt (cfc_predicate (tLog t) _)

private lemma le_of_forall_re_inner_le {P Q : E →L[ℂ] E} (hP : IsSelfAdjoint P)
    (hQ : IsSelfAdjoint Q) (h : ∀ x : E, RCLike.re ⟪P x, x⟫_ℂ ≤ RCLike.re ⟪Q x, x⟫_ℂ) :
    P ≤ Q := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  have hsymm : (Q - P).IsSymmetric := (hQ.sub hP).isSymmetric
  refine ⟨hsymm, fun x ↦ ?_⟩
  have hreal : (⟪(Q - P) x, x⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm, hsymm.apply_clm])
  rw [Complex.le_def]
  refine ⟨?_, by rw [Complex.zero_im, hreal]⟩
  have hx := h x
  change (⟪P x, x⟫_ℂ).re ≤ (⟪Q x, x⟫_ℂ).re at hx
  simp only [sub_apply, inner_sub_left, Complex.zero_re, Complex.sub_re]
  linarith

/-- **Theorem 2.8**: for strictly positive operators $A, B \in \mathcal{B}(\mathcal{H})$ and
$0 < t \le s$, the Tsallis relative operator entropy is operator monotone in the parameter:
$$T_t(A | B) \le T_s(A | B).$$ -/
theorem theorem_2_8 {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    tsallisRelativeOperatorEntropy t A B ≤ tsallisRelativeOperatorEntropy s A B := by
  have hs : 0 < s := lt_of_lt_of_le ht hts
  refine le_of_forall_re_inner_le
    (isSelfAdjoint_tsallisRelativeOperatorEntropy t A B)
    (isSelfAdjoint_tsallisRelativeOperatorEntropy s A B) fun x ↦ ?_
  set g : ℝ → ℝ := fun u ↦ RCLike.re ⟪operatorWeightedGeometricMean u A B x, x⟫_ℂ
  have hmono := (convexOn_re_inner_operatorWeightedGeometricMean_Ici hA hB x).slope_mono
    self_mem_Ici (a := t) (b := s) ⟨ht.le, ht.ne'⟩ ⟨hs.le, hs.ne'⟩ hts
  have hg0 : g 0 = RCLike.re ⟪A x, x⟫_ℂ := by
    dsimp [g]
    rw [operatorWeightedGeometricMean_def,
      CFC.rpow_zero _ (isStrictlyPositive_conjSqrt_inv hA hB).nonneg,
      CFC.conjSqrt_one A hA.nonneg]
  have hslope_eq : ∀ {u : ℝ}, u ≠ 0 →
      slope g 0 u = RCLike.re ⟪tsallisRelativeOperatorEntropy u A B x, x⟫_ℂ := by
    intro u hu
    rw [tsallisRelativeOperatorEntropy_eq_div hA hB hu, slope_def_field, sub_zero, hg0]
    simp only [g, smul_apply, sub_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_left, inner_sub_left, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul,
      div_eq_inv_mul]
  rwa [hslope_eq ht.ne', hslope_eq hs.ne'] at hmono

/-- Lower bound by the relative operator entropy: for strictly positive operators
$A, B \in \mathcal{B}(\mathcal{H})$ and $t > 0$,
$$S(A | B) \le T_t(A | B).$$ -/
theorem relativeOperatorEntropy_le_tsallis {A B : E →L[ℂ] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) {t : ℝ} (ht : 0 < t) :
    relativeOperatorEntropy A B ≤ tsallisRelativeOperatorEntropy t A B := by
  have hS_sa : IsSelfAdjoint (relativeOperatorEntropy A B) := by
    rw [relativeOperatorEntropy_def]; exact isSelfAdjoint_conjSqrt IsSelfAdjoint.log
  refine le_of_forall_re_inner_le hS_sa
    (isSelfAdjoint_tsallisRelativeOperatorEntropy t A B) fun x ↦ ?_
  have hlim : Tendsto (fun u : ℝ ↦ RCLike.re ⟪tsallisRelativeOperatorEntropy u A B x, x⟫_ℂ)
      (𝓝[>] 0) (𝓝 (RCLike.re ⟪relativeOperatorEntropy A B x, x⟫_ℂ)) :=
    RCLike.continuous_re.continuousAt.tendsto.comp
      ((((ContinuousLinearMap.apply ℂ E x).continuous.tendsto _).comp
        (tendsto_tsallisRelativeOperatorEntropy_zero hA hB)).inner tendsto_const_nhds)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with u hu
  have hsub := (sub_nonneg.mpr (theorem_2_8 hA hB hu.1 hu.2.le)).re_inner_nonneg_left x
  simp only [sub_apply, zero_apply, inner_sub_left, inner_zero_left, map_sub, map_zero] at hsub
  linarith

end OperatorResults

end Papers.arxiv_2104_12931

end
