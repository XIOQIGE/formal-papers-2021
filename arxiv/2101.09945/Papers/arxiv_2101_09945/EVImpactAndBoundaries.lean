module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Tadano, Yoshihiko Susuki, Atsushi
   Ishigame, "Asymptotic Assessment of Distribution Voltage Profile Using a Nonlinear ODE
   Model", arXiv:2101.09945 (v1), https://arxiv.org/abs/2101.09945, DOI:
   https://doi.org/10.1587/nolta.13.149. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09945.PerturbationTheorems
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# EV Impact Decomposition, Bifurcation Kirchhoff Limits, and SVR Boundary Conditions

This module formalizes Section 3.3 (Remarks), Appendix B (``), and Appendix C
(``) of Haruki Tadano, Yoshihiko Susuki, and Atsushi Ishigame, *Asymptotic
Assessment of Distribution Voltage Profile Using a Nonlinear ODE Model* (`arXiv:2101.09945v1`):

1. **EV Charging vs. Load Decomposition (Section 3.3.1, `\eqref{eqn:ep_EV}`–`\eqref{eqn:v_ev}`)**:
   Decomposing $\varepsilon = \varepsilon_{\mathrm{ev}} + \varepsilon_{\mathrm{load}}$ splits
   $v_{[K]}(x; \varepsilon_{\mathrm{ev}} + \varepsilon_{\mathrm{load}})$ into the baseline
   load-only voltage profile $v_{[K]}(x; \varepsilon_{\mathrm{load}})$ plus the conditioned EV
   voltage impact $\Delta v_{\mathrm{ev \mid load}}(x)$, alongside the erratum counterexample for
   line 521's typographical $\tilde{p}$ in $q(x)$.
2. **Three-Feeder Bifurcation Boundary Conditions and Appendix B Kirchhoff Derivation
   (Section 3.3.2 & Appendix B, `\eqref{eqn:boundary}`, `\eqref{eqn:perbound}`,
   `\eqref{eqn:s_abc}`–`\eqref{eqn:ws}`)**:
   Continuity of $(\theta, v)$ and Kirchhoff balance of $(s, w)$ at a bifurcation point $T$,
   order-by-order superposition, and an end-to-end right-hand limit ($\delta \to +0$) derivation
   from Kirchhoff's current law `\eqref{eqn:Kirchhoff}` to $w_A = w_B + w_C$ and $s_A = s_B + s_C$.
3. **Step Voltage Regulator (SVR) Boundary Conditions (Appendix C, `\eqref{eqn:svr}`,
   `\eqref{eqn:svr_per}`)**:
   Jump conditions across an ideal tap-changing transformer of turn ratio $n > 0$ at
   $x = \xi \in (0, L)$, one-sided limit formulation ($\delta \to \pm 0$), conservation of $v w$,
   and perturbation superposition.

## Main declarations

- `Papers.arxiv_2101_09945.scaledPower_add`,
  `Papers.arxiv_2101_09945.erratum_eq16_reactive_power_mismatch`,
  `Papers.arxiv_2101_09945.evConditionedVoltageImpact3`,
  `Papers.arxiv_2101_09945.evConditionedVoltageImpact4`,
  `Papers.arxiv_2101_09945.evConditionedVoltageImpact`,
  `Papers.arxiv_2101_09945.asympV_three_add_eq_load_add_evImpact`,
  `Papers.arxiv_2101_09945.asympV_add_eq_load_add_evImpact`
- `Papers.arxiv_2101_09945.HasBifurcationBoundary`,
  `Papers.arxiv_2101_09945.hasBifurcationBoundary_asympSum`,
  `Papers.arxiv_2101_09945.kirchhoff_current_law_iff_normalizedPhasor_sum`,
  `Papers.arxiv_2101_09945.hasDerivWithinAt_normalizedPhasor_feederA`,
  `Papers.arxiv_2101_09945.hasDerivWithinAt_normalizedPhasor_feederB`,
  `Papers.arxiv_2101_09945.tendsto_normalizedPhasor_diffQuot_feederA`,
  `Papers.arxiv_2101_09945.tendsto_normalizedPhasor_diffQuot_feederB`,
  `Papers.arxiv_2101_09945.kirchhoff_phasor_balance_iff`,
  `Papers.arxiv_2101_09945.hasBifurcationBoundary_s_w_of_kirchhoff`,
  `Papers.arxiv_2101_09945.hasBifurcationBoundary_s_w_of_kirchhoff_limits`
- `Papers.arxiv_2101_09945.HasSVRBoundary`,
  `Papers.arxiv_2101_09945.hasSVRBoundary_perturbationSum`,
  `Papers.arxiv_2101_09945.hasSVRBoundary_asympSum_with_baseline`,
  `Papers.arxiv_2101_09945.mul_eq_of_hasSVRBoundary`,
  `Papers.arxiv_2101_09945.hasSVRBoundary_of_oneSidedLimits`,
  `Papers.arxiv_2101_09945.hasSVRBoundary_of_twoSidedLimits`

## Source correspondence

- Section 3.3.1 (`\eqref{eqn:ep_EV}`, `\eqref{eqn:v_ep}`, `\eqref{eqn:v_ev}`, lines 506–548)
- Section 3.3.2 (`\eqref{eqn:boundary}`, `\eqref{eqn:perbound}`, lines 559–613)
- Appendix B (``, `\eqref{eqn:s_abc}`–`\eqref{eqn:ws}`, lines 948–1061)
- Appendix C (``, `\eqref{eqn:svr}`, `\eqref{eqn:svr_per}`, lines 1062–1102)

## Formalization notes

Documents and repairs item 3 (Section 3.3.1, line 521) in `Papers/arxiv_2101_09945/README.md`
(`## Formalization Notes`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2101_09945

/-! ### Section 3.3.1: EV Charging vs. Load Decomposition -/

/-- Decomposing the utilization parameter as $\varepsilon = \varepsilon_{\mathrm{ev}} +
\varepsilon_{\mathrm{load}}$ (`\eqref{eqn:ep_EV}`) splits the scaled power density
$p(x) = \varepsilon \tilde{p}(x)$ into $\varepsilon_{\mathrm{ev}} \tilde{p}(x) +
\varepsilon_{\mathrm{load}} \tilde{p}(x)$ (Section 3.3.1, line 521). -/
theorem scaledPower_add (εEv εLoad : ℝ) (pTilde : ℝ → ℝ) (x : ℝ) :
    scaledPower (εEv + εLoad) pTilde x =
      scaledPower εEv pTilde x + scaledPower εLoad pTilde x := by
  simp only [scaledPower_apply]
  ring

theorem scaledPower_add_fn (εEv εLoad : ℝ) (pTilde : ℝ → ℝ) :
    scaledPower (εEv + εLoad) pTilde =
      scaledPower εEv pTilde + scaledPower εLoad pTilde := by
  ext x
  exact scaledPower_add εEv εLoad pTilde x

/-- Erratum counterexample for Section 3.3.1 (unlabeled Eq. (16), line 521) of
`arXiv:2101.09945v1`: the reactive power decomposition writes
$q(x) = \varepsilon_{\mathrm{ev}} \tilde{q}(x) + \varepsilon_{\mathrm{load}} \tilde{p}(x)$
instead of $\varepsilon_{\mathrm{ev}} \tilde{q}(x) + \varepsilon_{\mathrm{load}} \tilde{q}(x)$,
which disagrees with $q(x) = (\varepsilon_{\mathrm{ev}} + \varepsilon_{\mathrm{load}})\tilde{q}(x)$
whenever $\varepsilon_{\mathrm{load}} \neq 0$ and $\tilde{p}(x) \neq \tilde{q}(x)$. -/
theorem erratum_eq16_reactive_power_mismatch :
    let εEv : ℝ := 1 / 4
    let εLoad : ℝ := 1 / 2
    let pTilde : ℝ → ℝ := fun _ ↦ 1
    let qTilde : ℝ → ℝ := fun _ ↦ 0
    scaledPower (εEv + εLoad) qTilde 0 ≠
      scaledPower εEv qTilde 0 + scaledPower εLoad pTilde 0 := by
  simp only [scaledPower_apply]
  norm_num

/-- Third-order conditioned EV charging impact on the voltage amplitude
$\Delta v_{\mathrm{ev \mid load}}^{(3)}(x)$ (`\eqref{eqn:v_ev}`, lines 535–544). -/
noncomputable def evConditionedVoltageImpact3 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εEv εLoad x : ℝ) : ℝ :=
  (εEv * pertV1 L G B pTilde qTilde x +
    εEv ^ 2 * pertV2 L G B pTilde qTilde x +
    εEv ^ 3 * pertV3 L G B pTilde qTilde x) +
  (2 * εEv * εLoad * pertV2 L G B pTilde qTilde x +
    3 * εEv * εLoad * (εEv + εLoad) * pertV3 L G B pTilde qTilde x)

theorem evConditionedVoltageImpact3_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εEv εLoad x : ℝ) :
    evConditionedVoltageImpact3 L G B pTilde qTilde εEv εLoad x =
      (εEv * pertV1 L G B pTilde qTilde x +
        εEv ^ 2 * pertV2 L G B pTilde qTilde x +
        εEv ^ 3 * pertV3 L G B pTilde qTilde x) +
      (2 * εEv * εLoad * pertV2 L G B pTilde qTilde x +
        3 * εEv * εLoad * (εEv + εLoad) * pertV3 L G B pTilde qTilde x) := by
  rfl

@[simp, grind =]
theorem evConditionedVoltageImpact3_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εEv εLoad x : ℝ) :
    evConditionedVoltageImpact3 L G B pTilde qTilde εEv εLoad x =
      (εEv * pertV1 L G B pTilde qTilde x +
        εEv ^ 2 * pertV2 L G B pTilde qTilde x +
        εEv ^ 3 * pertV3 L G B pTilde qTilde x) +
      (2 * εEv * εLoad * pertV2 L G B pTilde qTilde x +
        3 * εEv * εLoad * (εEv + εLoad) * pertV3 L G B pTilde qTilde x) := by
  rfl

/-- Fourth-order conditioned EV charging impact on the voltage amplitude
$\Delta v_{\mathrm{ev \mid load}}^{(4)}(x)$ (Figure 4 and Table 2, lines 723–749). -/
noncomputable def evConditionedVoltageImpact4 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εEv εLoad x : ℝ) : ℝ :=
  evConditionedVoltageImpact3 L G B pTilde qTilde εEv εLoad x +
    (εEv ^ 4 + (4 * εEv ^ 3 * εLoad + 6 * εEv ^ 2 * εLoad ^ 2 + 4 * εEv * εLoad ^ 3)) *
      pertV4 L G B pTilde qTilde x

theorem evConditionedVoltageImpact4_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εEv εLoad x : ℝ) :
    evConditionedVoltageImpact4 L G B pTilde qTilde εEv εLoad x =
      evConditionedVoltageImpact3 L G B pTilde qTilde εEv εLoad x +
        (εEv ^ 4 + (4 * εEv ^ 3 * εLoad + 6 * εEv ^ 2 * εLoad ^ 2 + 4 * εEv * εLoad ^ 3)) *
          pertV4 L G B pTilde qTilde x := by
  rfl

@[simp, grind =]
theorem evConditionedVoltageImpact4_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εEv εLoad x : ℝ) :
    evConditionedVoltageImpact4 L G B pTilde qTilde εEv εLoad x =
      evConditionedVoltageImpact3 L G B pTilde qTilde εEv εLoad x +
        (εEv ^ 4 + (4 * εEv ^ 3 * εLoad + 6 * εEv ^ 2 * εLoad ^ 2 + 4 * εEv * εLoad ^ 3)) *
          pertV4 L G B pTilde qTilde x := by
  rfl

/-- General $K$-th order conditioned EV charging impact on the voltage amplitude
$\Delta v_{\mathrm{ev \mid load}}^{[K]}(x) := v_{[K]}(x; \varepsilon_{\mathrm{ev}} +
\varepsilon_{\mathrm{load}}) - v_{[K]}(x; \varepsilon_{\mathrm{load}})$ (`\eqref{eqn:v_ep}`,
`\eqref{eqn:v_ev}`). -/
noncomputable def evConditionedVoltageImpact (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (K : ℕ) (εEv εLoad x : ℝ) : ℝ :=
  asympV L G B pTilde qTilde K (εEv + εLoad) x - asympV L G B pTilde qTilde K εLoad x

theorem evConditionedVoltageImpact_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (K : ℕ) (εEv εLoad x : ℝ) :
    evConditionedVoltageImpact L G B pTilde qTilde K εEv εLoad x =
      asympV L G B pTilde qTilde K (εEv + εLoad) x - asympV L G B pTilde qTilde K εLoad x := by
  rfl

@[simp, grind =]
theorem evConditionedVoltageImpact_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (K : ℕ) (εEv εLoad x : ℝ) :
    evConditionedVoltageImpact L G B pTilde qTilde K εEv εLoad x =
      asympV L G B pTilde qTilde K (εEv + εLoad) x - asympV L G B pTilde qTilde K εLoad x := by
  rfl

theorem asympV_three_eq (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (ε x : ℝ) :
    asympV L G B pTilde qTilde 3 ε x =
      1 + ε * pertV1 L G B pTilde qTilde x +
        ε ^ 2 * pertV2 L G B pTilde qTilde x +
        ε ^ 3 * pertV3 L G B pTilde qTilde x := by
  have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [asympV_apply, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    not_false_eq_true, or_self, Finset.sum_insert, Finset.sum_singleton, pow_one,
    pertVN_one, pertVN_two, pertVN_three]
  ring

theorem asympV_four_eq (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (ε x : ℝ) :
    asympV L G B pTilde qTilde 4 ε x =
      1 + ε * pertV1 L G B pTilde qTilde x +
        ε ^ 2 * pertV2 L G B pTilde qTilde x +
        ε ^ 3 * pertV3 L G B pTilde qTilde x +
        ε ^ 4 * pertV4 L G B pTilde qTilde x := by
  have hIcc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  rw [asympV_apply, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    not_false_eq_true, or_self, Finset.sum_insert, Finset.sum_singleton, pow_one,
    pertVN_one, pertVN_two, pertVN_three, pertVN_four]
  ring

theorem asympV_three_add_eq_load_add_evImpact (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εEv εLoad x : ℝ) :
    asympV L G B pTilde qTilde 3 (εEv + εLoad) x =
      asympV L G B pTilde qTilde 3 εLoad x +
        evConditionedVoltageImpact3 L G B pTilde qTilde εEv εLoad x := by
  rw [asympV_three_eq, asympV_three_eq, evConditionedVoltageImpact3_apply]
  ring

theorem evConditionedVoltageImpact_three_eq (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εEv εLoad x : ℝ) :
    evConditionedVoltageImpact L G B pTilde qTilde 3 εEv εLoad x =
      evConditionedVoltageImpact3 L G B pTilde qTilde εEv εLoad x := by
  rw [evConditionedVoltageImpact_apply, asympV_three_add_eq_load_add_evImpact]
  ring

theorem asympV_four_add_eq_load_add_evImpact4 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εEv εLoad x : ℝ) :
    asympV L G B pTilde qTilde 4 (εEv + εLoad) x =
      asympV L G B pTilde qTilde 4 εLoad x +
        evConditionedVoltageImpact4 L G B pTilde qTilde εEv εLoad x := by
  rw [asympV_four_eq, asympV_four_eq, evConditionedVoltageImpact4_apply,
    evConditionedVoltageImpact3_apply]
  ring

theorem evConditionedVoltageImpact_four_eq (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εEv εLoad x : ℝ) :
    evConditionedVoltageImpact L G B pTilde qTilde 4 εEv εLoad x =
      evConditionedVoltageImpact4 L G B pTilde qTilde εEv εLoad x := by
  rw [evConditionedVoltageImpact_apply, asympV_four_add_eq_load_add_evImpact4]
  ring

theorem asympV_add_eq_load_add_evImpact (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (K : ℕ) (εEv εLoad x : ℝ) :
    asympV L G B pTilde qTilde K (εEv + εLoad) x =
      asympV L G B pTilde qTilde K εLoad x +
        evConditionedVoltageImpact L G B pTilde qTilde K εEv εLoad x := by
  rw [evConditionedVoltageImpact_apply]
  ring

theorem evConditionedVoltageImpact3_zero_ev (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εLoad x : ℝ) :
    evConditionedVoltageImpact3 L G B pTilde qTilde 0 εLoad x = 0 := by
  rw [evConditionedVoltageImpact3_apply]
  ring

theorem evConditionedVoltageImpact4_zero_ev (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (εLoad x : ℝ) :
    evConditionedVoltageImpact4 L G B pTilde qTilde 0 εLoad x = 0 := by
  rw [evConditionedVoltageImpact4_apply, evConditionedVoltageImpact3_apply]
  ring

theorem evConditionedVoltageImpact_zero_ev (L G B : ℝ) (pTilde qTilde : ℝ → ℝ)
    (K : ℕ) (εLoad x : ℝ) :
    evConditionedVoltageImpact L G B pTilde qTilde K 0 εLoad x = 0 := by
  rw [evConditionedVoltageImpact_apply, zero_add, sub_self]

/-! ### Section 3.3.2 & Appendix B: Three-Feeder Bifurcation and Kirchhoff Phasor Derivation -/

/-- Boundary condition at a bifurcation point $T$ joining incoming feeder $A$ with outgoing branch
feeders $B$ and $C$ (`\eqref{eqn:boundary}`, Section 3.3.2, lines 566–576): continuity of voltage
phase and amplitude ($\theta_A = \theta_B = \theta_C$, $v_A = v_B = v_C$) together with Kirchhoff
flux and gradient balance ($s_A = s_B + s_C$, $w_A = w_B + w_C$). -/
def HasBifurcationBoundary (θA θB θC vA vB vC sA sB sC wA wB wC : ℝ) : Prop :=
  θA = θB ∧ θB = θC ∧ vA = vB ∧ vB = vC ∧ sA = sB + sC ∧ wA = wB + wC

theorem hasBifurcationBoundary_def (θA θB θC vA vB vC sA sB sC wA wB wC : ℝ) :
    HasBifurcationBoundary θA θB θC vA vB vC sA sB sC wA wB wC =
      (θA = θB ∧ θB = θC ∧ vA = vB ∧ vB = vC ∧ sA = sB + sC ∧ wA = wB + wC) := by
  rfl

@[simp, grind =]
theorem hasBifurcationBoundary_iff (θA θB θC vA vB vC sA sB sC wA wB wC : ℝ) :
    HasBifurcationBoundary θA θB θC vA vB vC sA sB sC wA wB wC ↔
      θA = θB ∧ θB = θC ∧ vA = vB ∧ vB = vC ∧ sA = sB + sC ∧ wA = wB + wC := by
  rfl

/-- Order-by-order superposition of `\eqref{eqn:perbound}` yields `\eqref{eqn:boundary}` for the
truncated asymptotic expansions at every $\varepsilon \in \mathbb{R}$ (Section 3.3.2). -/
theorem hasBifurcationBoundary_asympSum (K : ℕ) (ε : ℝ)
    (θA θB θC vA vB vC sA sB sC wA wB wC : ℕ → ℝ)
    (h : ∀ i ∈ Finset.Icc 1 K,
      HasBifurcationBoundary (θA i) (θB i) (θC i) (vA i) (vB i) (vC i)
        (sA i) (sB i) (sC i) (wA i) (wB i) (wC i)) :
    HasBifurcationBoundary
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * θA i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * θB i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * θC i)
      (1 + ∑ i ∈ Finset.Icc 1 K, ε ^ i * vA i)
      (1 + ∑ i ∈ Finset.Icc 1 K, ε ^ i * vB i)
      (1 + ∑ i ∈ Finset.Icc 1 K, ε ^ i * vC i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * sA i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * sB i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * sC i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * wA i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * wB i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * wC i) := by
  rw [hasBifurcationBoundary_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).1]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).2.1]
  · congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).2.2.1]
  · congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).2.2.2.1]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).2.2.2.2.1, mul_add]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).2.2.2.2.2, mul_add]

theorem hasBifurcationBoundary_of_forall_eps_firstOrder
    {θA1 θB1 θC1 vA1 vB1 vC1 sA1 sB1 sC1 wA1 wB1 wC1 : ℝ}
    (h : ∀ ε : ℝ, HasBifurcationBoundary
      (ε * θA1) (ε * θB1) (ε * θC1)
      (1 + ε * vA1) (1 + ε * vB1) (1 + ε * vC1)
      (ε * sA1) (ε * sB1) (ε * sC1)
      (ε * wA1) (ε * wB1) (ε * wC1)) :
    HasBifurcationBoundary θA1 θB1 θC1 vA1 vB1 vC1 sA1 sB1 sC1 wA1 wB1 wC1 := by
  have h1 := h 1
  simp only [hasBifurcationBoundary_iff, one_mul, add_right_inj] at h1 ⊢
  exact h1

/-- **Appendix B, equation `\eqref{eqn:Kirchhoff}` (lines 1011–1020)**: For nonzero feeder
impedance $\dot{Z} \neq 0$ and distance $\delta \neq 0$, Kirchhoff's current law at the
bifurcation point $T$ for the phasors $\dot{V}_j = v_j e^{\mathrm{i} \theta_j}$ and
$\dot{V}_T = v_T e^{\mathrm{i} \theta_T}$ is equivalent to the vanishing of the normalized phasor
difference-quotient sum. -/
theorem kirchhoff_current_law_iff_normalizedPhasor_sum
    {Z : ℂ} (hZ : Z ≠ 0) {δ : ℝ} (hδ : δ ≠ 0)
    (vA vB vC vT θA θB θC θT : ℝ) :
    ((vA : ℂ) * Complex.exp (Complex.I * (θA : ℂ)) -
        (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ))) / ((δ : ℂ) * Z) -
      ((vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
        (vB : ℂ) * Complex.exp (Complex.I * (θB : ℂ))) / ((δ : ℂ) * Z) -
      ((vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
        (vC : ℂ) * Complex.exp (Complex.I * (θC : ℂ))) / ((δ : ℂ) * Z) = 0 ↔
    ((vA : ℂ) * Complex.exp (Complex.I * ((θA - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ) +
      ((vB : ℂ) * Complex.exp (Complex.I * ((θB - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ) +
      ((vC : ℂ) * Complex.exp (Complex.I * ((θC - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ) = 0 := by
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  have hexp_ne : Complex.exp (Complex.I * (θT : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hfac : ∀ (v θ : ℝ),
      (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
        (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) =
      Complex.exp (Complex.I * (θT : ℂ)) *
        ((v : ℂ) * Complex.exp (Complex.I * ((θ - θT : ℝ) : ℂ)) - (vT : ℂ)) := by
    intro v θ
    have hmul : Complex.exp (Complex.I * (θT : ℂ)) *
        Complex.exp (Complex.I * ((θ - θT : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (v : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
          (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ))
        = (v : ℂ) * (Complex.exp (Complex.I * (θT : ℂ)) *
            Complex.exp (Complex.I * ((θ - θT : ℝ) : ℂ))) -
          (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) := by rw [hmul]
      _ = Complex.exp (Complex.I * (θT : ℂ)) *
            ((v : ℂ) * Complex.exp (Complex.I * ((θ - θT : ℝ) : ℂ)) - (vT : ℂ)) := by ring
  have hid :
      ((vA : ℂ) * Complex.exp (Complex.I * (θA : ℂ)) -
          (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ))) / ((δ : ℂ) * Z) -
        ((vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
          (vB : ℂ) * Complex.exp (Complex.I * (θB : ℂ))) / ((δ : ℂ) * Z) -
        ((vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
          (vC : ℂ) * Complex.exp (Complex.I * (θC : ℂ))) / ((δ : ℂ) * Z) =
      (Complex.exp (Complex.I * (θT : ℂ)) / Z) *
        (((vA : ℂ) * Complex.exp (Complex.I * ((θA - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ) +
         ((vB : ℂ) * Complex.exp (Complex.I * ((θB - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ) +
         ((vC : ℂ) * Complex.exp (Complex.I * ((θC - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ)) := by
    have hB : (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
        (vB : ℂ) * Complex.exp (Complex.I * (θB : ℂ)) =
        - ((vB : ℂ) * Complex.exp (Complex.I * (θB : ℂ)) -
          (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ))) := by ring
    have hC : (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
        (vC : ℂ) * Complex.exp (Complex.I * (θC : ℂ)) =
        - ((vC : ℂ) * Complex.exp (Complex.I * (θC : ℂ)) -
          (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ))) := by ring
    rw [hB, hC, hfac vA θA, hfac vB θB, hfac vC θC]
    field_simp
    ring
  rw [hid, mul_eq_zero, or_iff_right (div_ne_zero hexp_ne hZ)]

/-- **Appendix B, lines 981–1048 (right-hand derivative along incoming feeder $A$)**: Along
feeder $A$ parametrized by $\delta \ge 0$ from the bifurcation point $T$ ($\delta = 0$), where
$v_A(0) = v_T$, $\theta_A(0) = \theta_T$, and the right-hand derivatives satisfy
$v_A'^+(0) = -w_A$ (`\eqref{eqn:w_abc}`) and $\theta_A'^+(0) = s_A$ (`\eqref{eqn:s_abc}`), the
normalized phasor $\delta \mapsto v_A(\delta) e^{\mathrm{i}(\theta_A(\delta) - \theta_T)}$ has
right-hand derivative $-w_A + \mathrm{i} v_T s_A$ at $\delta = 0$. -/
theorem hasDerivWithinAt_normalizedPhasor_feederA {vA θA : ℝ → ℝ} {vT θT wA sA : ℝ}
    (hv0 : vA 0 = vT) (hθ0 : θA 0 = θT)
    (hv : HasDerivWithinAt vA (-wA) (Set.Ici 0) 0) (hθ : HasDerivWithinAt θA sA (Set.Ici 0) 0) :
    HasDerivWithinAt
      (fun δ : ℝ ↦ (vA δ : ℂ) * Complex.exp (Complex.I * ((θA δ - θT : ℝ) : ℂ)))
      ((-wA : ℂ) + Complex.I * (vT : ℂ) * (sA : ℂ)) (Set.Ici 0) 0 := by
  have hv_c : HasDerivWithinAt (fun δ : ℝ ↦ (vA δ : ℂ)) ((-wA : ℝ) : ℂ) (Set.Ici 0) 0 :=
    hv.ofReal_comp
  have hθ_c : HasDerivWithinAt (fun δ : ℝ ↦ ((θA δ - θT : ℝ) : ℂ)) (sA : ℂ) (Set.Ici 0) 0 :=
    (hθ.sub_const θT).ofReal_comp
  have hIθ : HasDerivWithinAt (fun δ : ℝ ↦ Complex.I * ((θA δ - θT : ℝ) : ℂ))
      (Complex.I * (sA : ℂ)) (Set.Ici 0) 0 := hθ_c.const_mul Complex.I
  have hexp : HasDerivWithinAt (fun δ : ℝ ↦ Complex.exp (Complex.I * ((θA δ - θT : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((θA 0 - θT : ℝ) : ℂ)) * (Complex.I * (sA : ℂ))) (Set.Ici 0) 0 :=
    hIθ.cexp
  have hmul := hv_c.mul hexp
  convert hmul using 1
  rw [hv0, hθ0, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg]
  ring

/-- Right-hand difference-quotient limit $\lim_{\delta \to +0}
\frac{v_A(\delta) e^{\mathrm{i}(\theta_A(\delta) - \theta_T)} - v_T}{\delta}
= -w_A + \mathrm{i} v_T s_A$ (Appendix B, lines 1044–1048). -/
theorem tendsto_normalizedPhasor_diffQuot_feederA {vA θA : ℝ → ℝ} {vT θT wA sA : ℝ}
    (hv0 : vA 0 = vT) (hθ0 : θA 0 = θT)
    (hv : HasDerivWithinAt vA (-wA) (Set.Ici 0) 0) (hθ : HasDerivWithinAt θA sA (Set.Ici 0) 0) :
    Filter.Tendsto
      (fun δ : ℝ ↦
        ((vA δ : ℂ) * Complex.exp (Complex.I * ((θA δ - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ))
      (𝓝[>] 0) (𝓝 ((-wA : ℂ) + Complex.I * (vT : ℂ) * (sA : ℂ))) := by
  have hd := (hasDerivWithinAt_normalizedPhasor_feederA hv0 hθ0 hv hθ).mono Set.Ioi_subset_Ici_self
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hIoi : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
  rw [hIoi] at hd
  refine hd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (_ : 0 < δ) ↦ ?_)
  simp only [slope_def_module, sub_zero, hv0, hθ0, sub_self, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- **Appendix B, lines 985–1051 (right-hand derivative along outgoing feeder $B$ or $C$)**:
Along an outgoing branch feeder parametrized by $\delta \ge 0$ from $T$ ($\delta = 0$) with
$v_B(0) = v_T$, $\theta_B(0) = \theta_T$, $v_B'^+(0) = w_B$, and $\theta_B'^+(0) = -s_B$, the
normalized phasor has right-hand derivative $w_B - \mathrm{i} v_T s_B$ at $\delta = 0$. -/
theorem hasDerivWithinAt_normalizedPhasor_feederB {vB θB : ℝ → ℝ} {vT θT wB sB : ℝ}
    (hv0 : vB 0 = vT) (hθ0 : θB 0 = θT)
    (hv : HasDerivWithinAt vB wB (Set.Ici 0) 0) (hθ : HasDerivWithinAt θB (-sB) (Set.Ici 0) 0) :
    HasDerivWithinAt
      (fun δ : ℝ ↦ (vB δ : ℂ) * Complex.exp (Complex.I * ((θB δ - θT : ℝ) : ℂ)))
      ((wB : ℂ) - Complex.I * (vT : ℂ) * (sB : ℂ)) (Set.Ici 0) 0 := by
  have hv_c : HasDerivWithinAt (fun δ : ℝ ↦ (vB δ : ℂ)) (wB : ℂ) (Set.Ici 0) 0 := hv.ofReal_comp
  have hθ_c : HasDerivWithinAt (fun δ : ℝ ↦ ((θB δ - θT : ℝ) : ℂ)) ((-sB : ℝ) : ℂ) (Set.Ici 0) 0 :=
    (hθ.sub_const θT).ofReal_comp
  have hIθ : HasDerivWithinAt (fun δ : ℝ ↦ Complex.I * ((θB δ - θT : ℝ) : ℂ))
      (Complex.I * ((-sB : ℝ) : ℂ)) (Set.Ici 0) 0 := hθ_c.const_mul Complex.I
  have hexp : HasDerivWithinAt (fun δ : ℝ ↦ Complex.exp (Complex.I * ((θB δ - θT : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((θB 0 - θT : ℝ) : ℂ)) * (Complex.I * ((-sB : ℝ) : ℂ)))
      (Set.Ici 0) 0 := hIθ.cexp
  have hmul := hv_c.mul hexp
  convert hmul using 1
  rw [hv0, hθ0, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg]
  ring

/-- Right-hand difference-quotient limit $\lim_{\delta \to +0}
\frac{v_B(\delta) e^{\mathrm{i}(\theta_B(\delta) - \theta_T)} - v_T}{\delta}
= w_B - \mathrm{i} v_T s_B$ (Appendix B, lines 1049–1051). -/
theorem tendsto_normalizedPhasor_diffQuot_feederB {vB θB : ℝ → ℝ} {vT θT wB sB : ℝ}
    (hv0 : vB 0 = vT) (hθ0 : θB 0 = θT)
    (hv : HasDerivWithinAt vB wB (Set.Ici 0) 0) (hθ : HasDerivWithinAt θB (-sB) (Set.Ici 0) 0) :
    Filter.Tendsto
      (fun δ : ℝ ↦
        ((vB δ : ℂ) * Complex.exp (Complex.I * ((θB δ - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ))
      (𝓝[>] 0) (𝓝 ((wB : ℂ) - Complex.I * (vT : ℂ) * (sB : ℂ))) := by
  have hd := (hasDerivWithinAt_normalizedPhasor_feederB hv0 hθ0 hv hθ).mono Set.Ioi_subset_Ici_self
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hIoi : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
  rw [hIoi] at hd
  refine hd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (_ : 0 < δ) ↦ ?_)
  simp only [slope_def_module, sub_zero, hv0, hθ0, sub_self, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- **Appendix B, equations `\eqref{eqn:ws}` and lines 1057–1060**: When $v_T \neq 0$, the complex
Kirchhoff phasor derivative balance equals $0$ iff $w_A = w_B + w_C$ and $s_A = s_B + s_C$. -/
theorem kirchhoff_phasor_balance_iff {vT : ℝ} (hvT : vT ≠ 0)
    (wA wB wC sA sB sC : ℝ) :
    ((-wA : ℂ) + Complex.I * (vT : ℂ) * (sA : ℂ)) +
      ((wB : ℂ) - Complex.I * (vT : ℂ) * (sB : ℂ)) +
      ((wC : ℂ) - Complex.I * (vT : ℂ) * (sC : ℂ)) = 0 ↔
      wA = wB + wC ∧ sA = sB + sC := by
  constructor
  · intro h
    have hre := congr_arg Complex.re h
    have him := congr_arg Complex.im h
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, sub_self, mul_zero,
      sub_zero, add_zero, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.I_re,
      Complex.ofReal_im, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul,
      Complex.mul_re, sub_self, mul_zero, zero_add, Complex.zero_im] at him
    have hs_prod : vT * (sA - (sB + sC)) = 0 := by linarith
    have hs_sub : sA - (sB + sC) = 0 := (mul_eq_zero.mp hs_prod).resolve_left hvT
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hw, hs⟩
    rw [hw, hs]
    push_cast
    ring

theorem kirchhoff_phasor_balance_iff_of_pos {vT : ℝ} (hvT : 0 < vT)
    (wA wB wC sA sB sC : ℝ) :
    ((-wA : ℂ) + Complex.I * (vT : ℂ) * (sA : ℂ)) +
      ((wB : ℂ) - Complex.I * (vT : ℂ) * (sB : ℂ)) +
      ((wC : ℂ) - Complex.I * (vT : ℂ) * (sC : ℂ)) = 0 ↔
      wA = wB + wC ∧ sA = sB + sC :=
  kirchhoff_phasor_balance_iff (ne_of_gt hvT) wA wB wC sA sB sC

/-- **End-to-end Appendix B derivation (``, lines 963–1060)**: If feeders $A, B, C$
meet at bifurcation point $T$ with common limit values $v_T > 0$ and $\theta_T$, right-hand
derivatives satisfying `\eqref{eqn:s_abc}` and `\eqref{eqn:w_abc}`, and Kirchhoff's current law
`\eqref{eqn:Kirchhoff}` holds for all small $\delta > 0$ with nonzero impedance $\dot{Z} \neq 0$,
then $w_A = w_B + w_C$ and $s_A = s_B + s_C$. -/
theorem hasBifurcationBoundary_s_w_of_kirchhoff
    {vA vB vC θA θB θC : ℝ → ℝ} {vT θT wA wB wC sA sB sC : ℝ} {Z : ℂ}
    (hvT : 0 < vT) (hZ : Z ≠ 0)
    (hvA0 : vA 0 = vT) (hvB0 : vB 0 = vT) (hvC0 : vC 0 = vT)
    (hθA0 : θA 0 = θT) (hθB0 : θB 0 = θT) (hθC0 : θC 0 = θT)
    (hvA : HasDerivWithinAt vA (-wA) (Set.Ici 0) 0)
    (hvB : HasDerivWithinAt vB wB (Set.Ici 0) 0)
    (hvC : HasDerivWithinAt vC wC (Set.Ici 0) 0)
    (hθA : HasDerivWithinAt θA sA (Set.Ici 0) 0)
    (hθB : HasDerivWithinAt θB (-sB) (Set.Ici 0) 0)
    (hθC : HasDerivWithinAt θC (-sC) (Set.Ici 0) 0)
    (hkcl : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ((vA δ : ℂ) * Complex.exp (Complex.I * (θA δ : ℂ)) -
          (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ))) / ((δ : ℂ) * Z) -
        ((vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
          (vB δ : ℂ) * Complex.exp (Complex.I * (θB δ : ℂ))) / ((δ : ℂ) * Z) -
        ((vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
          (vC δ : ℂ) * Complex.exp (Complex.I * (θC δ : ℂ))) / ((δ : ℂ) * Z) = 0) :
    wA = wB + wC ∧ sA = sB + sC := by
  have hlimA := tendsto_normalizedPhasor_diffQuot_feederA hvA0 hθA0 hvA hθA
  have hlimB := tendsto_normalizedPhasor_diffQuot_feederB hvB0 hθB0 hvB hθB
  have hlimC := tendsto_normalizedPhasor_diffQuot_feederB hvC0 hθC0 hvC hθC
  have hlimSum := (hlimA.add hlimB).add hlimC
  have hzero : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ((vA δ : ℂ) * Complex.exp (Complex.I * ((θA δ - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ) +
        ((vB δ : ℂ) * Complex.exp (Complex.I * ((θB δ - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ) +
        ((vC δ : ℂ) * Complex.exp (Complex.I * ((θC δ - θT : ℝ) : ℂ)) - (vT : ℂ)) /
          (δ : ℂ) = 0 := by
    filter_upwards [hkcl, self_mem_nhdsWithin] with δ hδ_kcl (hδ_pos : 0 < δ)
    exact (kirchhoff_current_law_iff_normalizedPhasor_sum hZ hδ_pos.ne'
      (vA δ) (vB δ) (vC δ) vT (θA δ) (θB δ) (θC δ) θT).mp hδ_kcl
  have hlimZero : Filter.Tendsto
      (fun δ : ℝ ↦
        ((vA δ : ℂ) * Complex.exp (Complex.I * ((θA δ - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ) +
        ((vB δ : ℂ) * Complex.exp (Complex.I * ((θB δ - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ) +
        ((vC δ : ℂ) * Complex.exp (Complex.I * ((θC δ - θT : ℝ) : ℂ)) - (vT : ℂ)) / (δ : ℂ))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  have heq : ((-wA : ℂ) + Complex.I * (vT : ℂ) * (sA : ℂ)) +
      ((wB : ℂ) - Complex.I * (vT : ℂ) * (sB : ℂ)) +
      ((wC : ℂ) - Complex.I * (vT : ℂ) * (sC : ℂ)) = 0 :=
    tendsto_nhds_unique hlimSum hlimZero
  exact (kirchhoff_phasor_balance_iff_of_pos hvT wA wB wC sA sB sC).mp heq

/-- **Appendix B difference-quotient derivation (``, `\eqref{eqn:s_abc}`–
`\eqref{eqn:ws}`, lines 981–1060)**: Directly from the one-sided difference-quotient definitions
of $s_{j,1}(0)$ (`\eqref{eqn:s_abc}`) and $w_{j,1}(0)$ (`\eqref{eqn:w_abc}`) as $\delta \to +0$
together with $v_T > 0$, $\dot{Z} \neq 0$, and Kirchhoff's current law `\eqref{eqn:Kirchhoff}`,
we obtain $w_A = w_B + w_C$ and $s_A = s_B + s_C$ without assuming values at $\delta = 0$. -/
theorem hasBifurcationBoundary_s_w_of_kirchhoff_limits
    {vA vB vC θA θB θC : ℝ → ℝ} {vT θT wA wB wC sA sB sC : ℝ} {Z : ℂ}
    (hvT : 0 < vT) (hZ : Z ≠ 0)
    (hsA : Filter.Tendsto (fun δ : ℝ ↦ -((θT - θA δ) / δ)) (𝓝[>] 0) (𝓝 sA))
    (hsB : Filter.Tendsto (fun δ : ℝ ↦ -((θB δ - θT) / δ)) (𝓝[>] 0) (𝓝 sB))
    (hsC : Filter.Tendsto (fun δ : ℝ ↦ -((θC δ - θT) / δ)) (𝓝[>] 0) (𝓝 sC))
    (hwA : Filter.Tendsto (fun δ : ℝ ↦ (vT - vA δ) / δ) (𝓝[>] 0) (𝓝 wA))
    (hwB : Filter.Tendsto (fun δ : ℝ ↦ (vB δ - vT) / δ) (𝓝[>] 0) (𝓝 wB))
    (hwC : Filter.Tendsto (fun δ : ℝ ↦ (vC δ - vT) / δ) (𝓝[>] 0) (𝓝 wC))
    (hkcl : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ((vA δ : ℂ) * Complex.exp (Complex.I * (θA δ : ℂ)) -
          (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ))) / ((δ : ℂ) * Z) -
        ((vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
          (vB δ : ℂ) * Complex.exp (Complex.I * (θB δ : ℂ))) / ((δ : ℂ) * Z) -
        ((vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
          (vC δ : ℂ) * Complex.exp (Complex.I * (θC δ : ℂ))) / ((δ : ℂ) * Z) = 0) :
    wA = wB + wC ∧ sA = sB + sC := by
  let patch (f : ℝ → ℝ) (f0 : ℝ) (x : ℝ) : ℝ := if x = 0 then f0 else f x
  have hpatch0 : ∀ f f0, patch f f0 0 = f0 :=
    fun f f0 ↦ ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hpatch_ne : ∀ f f0 {δ : ℝ}, δ ≠ 0 → patch f f0 δ = f δ :=
    fun f f0 _ hδ ↦ ite_eq_right_iff.mpr fun h ↦ (hδ h).elim
  have hderiv : ∀ {f : ℝ → ℝ} {f0 d : ℝ},
      Filter.Tendsto (fun δ : ℝ ↦ (f δ - f0) / δ) (𝓝[>] 0) (𝓝 d) →
      HasDerivWithinAt (patch f f0) d (Set.Ici 0) 0 := by
    intro f f0 d hf
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
    refine hf.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ?_)
    rw [slope_def_field, sub_zero, hpatch_ne f f0 hδ.ne', hpatch0]
  have hkcl' : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ((patch vA vT δ : ℂ) * Complex.exp (Complex.I * (patch θA θT δ : ℂ)) -
          (vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ))) / ((δ : ℂ) * Z) -
        ((vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
          (patch vB vT δ : ℂ) * Complex.exp (Complex.I * (patch θB θT δ : ℂ))) / ((δ : ℂ) * Z) -
        ((vT : ℂ) * Complex.exp (Complex.I * (θT : ℂ)) -
          (patch vC vT δ : ℂ) * Complex.exp (Complex.I * (patch θC θT δ : ℂ))) / ((δ : ℂ) * Z) =
        0 := by
    filter_upwards [hkcl, self_mem_nhdsWithin] with δ hδ_kcl (hδ_pos : 0 < δ)
    have hδ0 : δ ≠ 0 := hδ_pos.ne'
    rw [hpatch_ne vA vT hδ0, hpatch_ne vB vT hδ0, hpatch_ne vC vT hδ0,
      hpatch_ne θA θT hδ0, hpatch_ne θB θT hδ0, hpatch_ne θC θT hδ0]
    exact hδ_kcl
  exact hasBifurcationBoundary_s_w_of_kirchhoff hvT hZ
    (hpatch0 vA vT) (hpatch0 vB vT) (hpatch0 vC vT)
    (hpatch0 θA θT) (hpatch0 θB θT) (hpatch0 θC θT)
    (hderiv (hwA.neg.congr fun δ ↦ by ring))
    (hderiv hwB)
    (hderiv hwC)
    (hderiv (hsA.congr fun δ ↦ by ring))
    (hderiv (hsB.neg.congr fun δ ↦ by ring))
    (hderiv (hsC.neg.congr fun δ ↦ by ring))
    hkcl'

/-! ### Appendix C: Step Voltage Regulator (SVR) Boundary Conditions -/

/-- Boundary condition across an ideal step voltage regulator (SVR) with positive tap turn ratio
$n > 0$ installed at $x = \xi \in (0, L)$ (`\eqref{eqn:svr}`, Appendix C, lines 1068–1084):
$n > 0$, $\theta(\xi^-) = \theta(\xi^+)$, $v(\xi^-) = \frac{1}{n} v(\xi^+)$,
$s(\xi^-) = s(\xi^+)$, and $w(\xi^-) = n w(\xi^+)$. -/
def HasSVRBoundary (n : ℝ) (θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus : ℝ) : Prop :=
  0 < n ∧ θMinus = θPlus ∧ vMinus = (1 / n) * vPlus ∧ sMinus = sPlus ∧ wMinus = n * wPlus

theorem hasSVRBoundary_def (n : ℝ)
    (θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus : ℝ) :
    HasSVRBoundary n θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus =
      (0 < n ∧ θMinus = θPlus ∧ vMinus = (1 / n) * vPlus ∧
        sMinus = sPlus ∧ wMinus = n * wPlus) := by
  rfl

@[simp, grind =]
theorem hasSVRBoundary_iff (n : ℝ)
    (θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus : ℝ) :
    HasSVRBoundary n θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus ↔
      0 < n ∧ θMinus = θPlus ∧ vMinus = (1 / n) * vPlus ∧
        sMinus = sPlus ∧ wMinus = n * wPlus := by
  rfl

/-- If each perturbation order $i \in \{1, \ldots, K\}$ satisfies `\eqref{eqn:svr_per}` for turn
ratio $n > 0$, then for every $\varepsilon \in \mathbb{R}$ the perturbation sums satisfy
`HasSVRBoundary n` (Appendix C, lines 1086–1101). -/
theorem hasSVRBoundary_perturbationSum {n : ℝ} (hn : 0 < n) (K : ℕ) (ε : ℝ)
    (θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus : ℕ → ℝ)
    (h : ∀ i ∈ Finset.Icc 1 K,
      HasSVRBoundary n (θMinus i) (θPlus i) (vMinus i) (vPlus i)
        (sMinus i) (sPlus i) (wMinus i) (wPlus i)) :
    HasSVRBoundary n
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * θMinus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * θPlus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * vMinus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * vPlus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * sMinus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * sPlus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * wMinus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * wPlus i) := by
  rw [hasSVRBoundary_iff]
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).2.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(h i hi).2.2.1]
    ring
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).2.2.2.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(h i hi).2.2.2.2]
    ring

/-- Superposition of the SVR boundary conditions including unperturbed baseline voltages
$v_0(\xi^-) = (1/n) v_0(\xi^+)$ (`\eqref{eqn:svr}`, `\eqref{eqn:svr_per}`). -/
theorem hasSVRBoundary_asympSum_with_baseline {n : ℝ} (hn : 0 < n) (K : ℕ)
    (ε v0Minus v0Plus : ℝ) (hv0 : v0Minus = (1 / n) * v0Plus)
    (θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus : ℕ → ℝ)
    (h : ∀ i ∈ Finset.Icc 1 K,
      HasSVRBoundary n (θMinus i) (θPlus i) (vMinus i) (vPlus i)
        (sMinus i) (sPlus i) (wMinus i) (wPlus i)) :
    HasSVRBoundary n
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * θMinus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * θPlus i)
      (v0Minus + ∑ i ∈ Finset.Icc 1 K, ε ^ i * vMinus i)
      (v0Plus + ∑ i ∈ Finset.Icc 1 K, ε ^ i * vPlus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * sMinus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * sPlus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * wMinus i)
      (∑ i ∈ Finset.Icc 1 K, ε ^ i * wPlus i) := by
  have hsum := hasSVRBoundary_perturbationSum hn K ε
    θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus h
  rw [hasSVRBoundary_iff] at hsum ⊢
  refine ⟨hn, hsum.2.1, ?_, hsum.2.2.2.1, hsum.2.2.2.2⟩
  rw [hv0, hsum.2.2.1]
  ring

/-- Across an ideal SVR (`HasSVRBoundary`), the voltage-gradient product $v w$ is conserved:
$v(\xi^-) w(\xi^-) = v(\xi^+) w(\xi^+)$ (`\eqref{eqn:svr}`). -/
theorem mul_eq_of_hasSVRBoundary {n θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus : ℝ}
    (h : HasSVRBoundary n θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus) :
    vMinus * wMinus = vPlus * wPlus := by
  rcases h with ⟨hn, _, hv, _, hw⟩
  rw [hv, hw]
  calc
    (1 / n * vPlus) * (n * wPlus) = ((1 / n) * n) * (vPlus * wPlus) := by ring
    _ = vPlus * wPlus := by rw [one_div_mul_cancel hn.ne', one_mul]

/-- One-sided limit characterization of `\eqref{eqn:svr}` (Appendix C, line 1085): if the left and
right limits of $(\theta, v, s, w)$ at $\xi$ exist and satisfy the SVR jump relations for every
small $\delta > 0$, then the limit values satisfy `HasSVRBoundary`. -/
theorem hasSVRBoundary_of_oneSidedLimits {n ξ : ℝ} (hn : 0 < n)
    {θ v s w : ℝ → ℝ} {θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus : ℝ}
    (hθM : Filter.Tendsto (fun δ ↦ θ (ξ - δ)) (𝓝[>] 0) (𝓝 θMinus))
    (hθP : Filter.Tendsto (fun δ ↦ θ (ξ + δ)) (𝓝[>] 0) (𝓝 θPlus))
    (hvM : Filter.Tendsto (fun δ ↦ v (ξ - δ)) (𝓝[>] 0) (𝓝 vMinus))
    (hvP : Filter.Tendsto (fun δ ↦ v (ξ + δ)) (𝓝[>] 0) (𝓝 vPlus))
    (hsM : Filter.Tendsto (fun δ ↦ s (ξ - δ)) (𝓝[>] 0) (𝓝 sMinus))
    (hsP : Filter.Tendsto (fun δ ↦ s (ξ + δ)) (𝓝[>] 0) (𝓝 sPlus))
    (hwM : Filter.Tendsto (fun δ ↦ w (ξ - δ)) (𝓝[>] 0) (𝓝 wMinus))
    (hwP : Filter.Tendsto (fun δ ↦ w (ξ + δ)) (𝓝[>] 0) (𝓝 wPlus))
    (hθ_eq : Filter.Tendsto (fun δ ↦ θ (ξ - δ) - θ (ξ + δ)) (𝓝[>] 0) (𝓝 0))
    (hv_eq : Filter.Tendsto (fun δ ↦ v (ξ - δ) - (1 / n) * v (ξ + δ)) (𝓝[>] 0) (𝓝 0))
    (hs_eq : Filter.Tendsto (fun δ ↦ s (ξ - δ) - s (ξ + δ)) (𝓝[>] 0) (𝓝 0))
    (hw_eq : Filter.Tendsto (fun δ ↦ w (ξ - δ) - n * w (ξ + δ)) (𝓝[>] 0) (𝓝 0)) :
    HasSVRBoundary n θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus := by
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · exact sub_eq_zero.mp (tendsto_nhds_unique (hθM.sub hθP) hθ_eq)
  · exact sub_eq_zero.mp (tendsto_nhds_unique (hvM.sub (hvP.const_mul (1 / n))) hv_eq)
  · exact sub_eq_zero.mp (tendsto_nhds_unique (hsM.sub hsP) hs_eq)
  · exact sub_eq_zero.mp (tendsto_nhds_unique (hwM.sub (hwP.const_mul n)) hw_eq)

/-- **Two-sided limit formulation of Appendix C (`\eqref{eqn:svr}`, line 1085)**:
Writing the left-hand and right-hand limits literally as $\lim_{\delta \to -0} f(\xi + \delta)$ and
$\lim_{\delta \to +0} f(\xi + \delta)$ (`𝓝[<] 0` and `𝓝[>] 0`), if these limits exist and the SVR
jump relations hold for all sufficiently small $\delta > 0$, then the limit values satisfy
`HasSVRBoundary`. -/
theorem hasSVRBoundary_of_twoSidedLimits {n ξ : ℝ} (hn : 0 < n)
    {θ v s w : ℝ → ℝ} {θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus : ℝ}
    (hθM : Filter.Tendsto (fun δ ↦ θ (ξ + δ)) (𝓝[<] 0) (𝓝 θMinus))
    (hθP : Filter.Tendsto (fun δ ↦ θ (ξ + δ)) (𝓝[>] 0) (𝓝 θPlus))
    (hvM : Filter.Tendsto (fun δ ↦ v (ξ + δ)) (𝓝[<] 0) (𝓝 vMinus))
    (hvP : Filter.Tendsto (fun δ ↦ v (ξ + δ)) (𝓝[>] 0) (𝓝 vPlus))
    (hsM : Filter.Tendsto (fun δ ↦ s (ξ + δ)) (𝓝[<] 0) (𝓝 sMinus))
    (hsP : Filter.Tendsto (fun δ ↦ s (ξ + δ)) (𝓝[>] 0) (𝓝 sPlus))
    (hwM : Filter.Tendsto (fun δ ↦ w (ξ + δ)) (𝓝[<] 0) (𝓝 wMinus))
    (hwP : Filter.Tendsto (fun δ ↦ w (ξ + δ)) (𝓝[>] 0) (𝓝 wPlus))
    (hsvr : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      θ (ξ - δ) = θ (ξ + δ) ∧ v (ξ - δ) = (1 / n) * v (ξ + δ) ∧
        s (ξ - δ) = s (ξ + δ) ∧ w (ξ - δ) = n * w (ξ + δ)) :
    HasSVRBoundary n θMinus θPlus vMinus vPlus sMinus sPlus wMinus wPlus := by
  have hneg : Filter.Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] 0) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ neg_lt_zero.mpr hδ⟩
    simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hθ_eq : Filter.Tendsto (fun δ ↦ θ (ξ - δ) - θ (ξ + δ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hsvr.mono fun δ h ↦ (sub_eq_zero.mpr h.1).symm)
  have hv_eq : Filter.Tendsto (fun δ ↦ v (ξ - δ) - (1 / n) * v (ξ + δ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hsvr.mono fun δ h ↦ (sub_eq_zero.mpr h.2.1).symm)
  have hs_eq : Filter.Tendsto (fun δ ↦ s (ξ - δ) - s (ξ + δ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hsvr.mono fun δ h ↦ (sub_eq_zero.mpr h.2.2.1).symm)
  have hw_eq : Filter.Tendsto (fun δ ↦ w (ξ - δ) - n * w (ξ + δ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hsvr.mono fun δ h ↦ (sub_eq_zero.mpr h.2.2.2).symm)
  exact hasSVRBoundary_of_oneSidedLimits hn
    (hθM.comp hneg) hθP (hvM.comp hneg) hvP (hsM.comp hneg) hsP (hwM.comp hneg) hwP
    hθ_eq hv_eq hs_eq hw_eq

end Papers.arxiv_2101_09945
