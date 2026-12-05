module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.Examples
public import Papers.arxiv_2112_08496.Lemma1Counterexamples
public import Papers.arxiv_2112_08496.StabilityResults

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Corollary 3 Global-Boundedness and Unbounded-Derivative Errata (`README.md#formalization-notes`,
Erratum 4)

This module constructs compiling Lean 4 counterexamples on genuine mathematical carriers
satisfying all standing hypotheses of Shakouri and Assadian (`arXiv:2112.08496v1`), witnessing
the global-boundedness and higher-order necessity discrepancies in Corollary 3
(`\label{corollary:1}`, item 1; Errata 4b and 4c in `README.md#formalization-notes`; see also
`Papers/arxiv_2112_08496/StabilityCounterexamples.lean`):

- `Papers.arxiv_2112_08496.erratum_corollary3_globalBound_counterexample`: proves for $n = 1$,
  $T = \{1\}$, $\mu(t) = 1 - e^{-t}$, $\kappa(s) = -\ln(1 - s)$, scalar plant $\dot{x} = u$
  ($g = 1$, $F = \{0\}$), and smooth autonomous feedback
  $\pi_0(\xi, t) = \xi_1(\xi_1^2 - 1)/(\xi_1^2 + 1)$ that BOTH the closed-loop normal-form
  system `(1)` and the transformed system `(14)` are globally uniformly Lyapunov stable, yet the
  transformed trajectory $\xi(t) = (e^t + \sqrt{e^{2t} + 4}) / 2$ satisfies
  $\|\mathfrak{B}_1[\mu(\Delta t)]\xi(t)\| = \xi(t) \to \infty$ as $t \to \infty$ — refuting the
  printed global-boundedness conjunct ($\forall \xi(t_0), \exists \sigma > 0,
  \|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le \sigma$) even in dimension $n = 1$.
- `Papers.arxiv_2112_08496.erratum_corollary3_necessity_counterexample`: proves for $n = 2$,
  $T = \{1\}$, double integrator $\dot{x}_1 = x_2, \dot{x}_2 = u$ ($g = 1$, $F = \{0\}$), smooth
  class $\mathcal{M}(2, 1)$ map $\mu = \text{unboundedSpikeClassM}$ with inverse $\kappa \in
  \mathcal{K}(2, 1)$, and smooth feedback $\pi_0(\xi, t) = \frac{\ddot{\mu}(t)}{\dot{\mu}(t)}\xi_2
  - \dot{\mu}(t)^2 \xi_1$ that the closed-loop system `(1)` is globally Lyapunov stable at
  $t_0 = 0$, yet the transformed system `(14)` is neither Lyapunov stable at $t_0 = 0$ nor uniformly
  Lyapunov stable — showing that for $n \ge 2$ the converse direction requires uniform boundedness
  of $\mu^{(1)}, \dots, \mu^{(n-1)}$.

## Source correspondence

Corresponds to Erratum 4 in `README.md#formalization-notes` for
`root.tex` (`arXiv:2112.08496v1`, item 1).

## Formalization Notes

Theorem-level counterexamples on genuine carriers for Erratum 4.
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix Set
open scoped ContDiff Topology

section Corollary3GlobalAndNecessityErrata

/-- **Erratum 4b (global-boundedness conjunct) counterexample** (`\label{corollary:1}`, item 1):
for $n = 1$, $T = \{1\}$, exponential time-scale pair $\mu(t) = 1 - e^{-t}$,
$\kappa(s) = -\ln(1 - s)$, scalar plant $\dot{x} = u$ ($g(x, t) = 1$, $F = \{0\}$), and smooth
autonomous feedback $\pi_0(\xi, t) = \xi_1 (\xi_1^2 - 1) / (\xi_1^2 + 1)$:
1. the closed-loop normal-form system `(1)` is globally uniformly Lyapunov stable
   (`IsTimeScaleUniformlyLyapunovStable`) and the transformed system `(14)` is globally uniformly
   Lyapunov stable (`IsTransformedUniformlyLyapunovStable`);
2. yet the transformed trajectory $\xi(t) = (e^t + \sqrt{e^{2t} + 4}) / 2$ starting at
   $\xi(0) = (1 + \sqrt{5}) / 2$ satisfies $\lim_{t \to \infty} \|\mathfrak{B}_1[\mu(t)]\xi(t)\| =
   \infty$, refuting $\forall \xi_0, \exists \sigma > 0, \forall t \ge t_0,
   \|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le \sigma$ even in dimension $n = 1$. -/
theorem erratum_corollary3_globalBound_counterexample :
    let hn : 0 < 1 := Nat.one_pos
    let sys : NormalFormSystem 1 := {
      f := fun _ _ _ ↦ 0
      g := fun _ _ ↦ 1
      F := fun _ _ _ ↦ {0}
      gain_ne_zero := fun _ _ _ ↦ one_ne_zero
      f_mem_F := fun _ _ _ _ ↦ Set.mem_singleton 0
    }
    let pair := expTimeScalePair 1 1 1 zero_lt_one zero_lt_one
    let π₀ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun ξ _ ↦
      ξ 0 * ((ξ 0) ^ 2 - 1) / ((ξ 0) ^ 2 + 1)
    IsTimeScaleUniformlyLyapunovStable hn sys (fun _ ↦ pair.κ) π₀ {1} ∧
    IsTransformedUniformlyLyapunovStable hn sys (fun _ ↦ pair.μ) π₀ {1} ∧
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTransformedSolution hn pair.μ π₀ (fun _ _ ↦ 0) 0 ξ (Set.Ici 0) ∧
      ∀ σ : ℝ, ∃ t ∈ Set.Ici (0 : ℝ), σ < ‖associatedState 1 pair.μ 0 (ξ t) t‖ := by
  intro hn sys pair π₀
  have hTransUnif : IsTransformedUniformlyLyapunovStable hn sys (fun _ ↦ pair.μ) π₀ {1} := by
    rw [isTransformedUniformlyLyapunovStable_def]
    intro τ hτ ε hε
    obtain rfl := Set.mem_singleton_iff.mp hτ
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun t₀ ht₀ fμ hfμ ξ hξ_lt hξ t ht ↦ ?_⟩
    have hδ_le_ε : min ε (1 / 2) ≤ ε := min_le_left _ _
    have hδ_le_half : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
    let V : ℝ → ℝ := fun s ↦ (ξ s 0) ^ 2
    have hV_deriv : ∀ s ∈ Set.Ici t₀,
        HasDerivWithinAt V (2 * (ξ s 0) ^ 2 * ((ξ s 0) ^ 2 - 1) / ((ξ s 0) ^ 2 + 1))
          (Set.Ici t₀) s := by
      intro s hs
      have hfz : fμ (ξ s) s = 0 := Set.mem_singleton_iff.mp (hfμ (ξ s) s hs)
      have hd_ξ : HasDerivWithinAt (fun r ↦ ξ r 0) (π₀ (ξ s) s) (Set.Ici t₀) s := by
        simpa [hfz] using hξ.2 s hs
      convert (hd_ξ.pow 2) using 1
      dsimp only [π₀]
      ring
    have hV0_lt_one : V t₀ < 1 := by
      have h0 : |ξ t₀ 0| < 1 / 2 := by
        have hnorm : ‖ξ t₀‖ = |ξ t₀ 0| := by
          rw [EuclideanSpace.norm_eq, Finset.univ_unique]
          simp [Real.sqrt_sq_eq_abs]
        linarith
      dsimp only [V]
      rw [← sq_abs (ξ t₀ 0)]
      nlinarith [abs_nonneg (ξ t₀ 0)]
    have hV_lt_one : ∀ s ∈ Set.Ici t₀, V s < 1 := by
      intro s hs
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := {r ∈ Set.Icc t₀ s | 1 ≤ V r}
      have hV_cont : ContinuousOn V (Set.Ici t₀) :=
        fun r hr ↦ (hV_deriv r hr).continuousWithinAt
      have hS_closed : IsClosed S :=
        (hV_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ hr ↦ hr.1)
      obtain ⟨tStar, htStar_mem, htStar_least⟩ := hS_comp.exists_isLeast ⟨s, ⟨hs, le_rfl⟩, hnot⟩
      have htStar_gt : t₀ < tStar := by
        rcases eq_or_lt_of_le htStar_mem.1.1 with h0 | hgt
        · rw [← h0] at htStar_mem
          linarith [htStar_mem.2]
        · exact hgt
      have hlt_before : ∀ r ∈ Set.Ico t₀ tStar, V r < 1 := by
        intro r hr
        by_contra hge
        push Not at hge
        have hle : tStar ≤ r := htStar_least ⟨⟨hr.1, hr.2.le.trans htStar_mem.1.2⟩, hge⟩
        linarith [hr.2]
      have hV_anti : AntitoneOn V (Set.Icc t₀ tStar) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ tStar)
          (f' := fun r ↦ 2 * (ξ r 0) ^ 2 * ((ξ r 0) ^ 2 - 1) / ((ξ r 0) ^ 2 + 1))
          (hV_cont.mono (fun r hr ↦ hr.1)) ?_ ?_
        · rw [interior_Icc]
          intro r hr
          exact (hV_deriv r hr.1.le).mono (fun _ hu ↦ hu.1.le)
        · rw [interior_Icc]
          intro r hr
          have hr_lt : V r < 1 := hlt_before r ⟨hr.1.le, hr.2⟩
          dsimp only [V] at hr_lt
          have hnum : 2 * (ξ r 0) ^ 2 * ((ξ r 0) ^ 2 - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
      have hle := hV_anti ⟨le_rfl, htStar_gt.le⟩ ⟨htStar_gt.le, le_rfl⟩ htStar_gt.le
      linarith [htStar_mem.2]
    have hV_anti_all : AntitoneOn V (Set.Ici t₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
        (f' := fun r ↦ 2 * (ξ r 0) ^ 2 * ((ξ r 0) ^ 2 - 1) / ((ξ r 0) ^ 2 + 1))
        (fun r hr ↦ (hV_deriv r hr).continuousWithinAt) ?_ ?_
      · rw [interior_Ici]
        intro r hr
        exact (hV_deriv r hr.out.le).mono Set.Ioi_subset_Ici_self
      · rw [interior_Ici]
        intro r hr
        have hr_lt : V r < 1 := hV_lt_one r hr.out.le
        dsimp only [V] at hr_lt
        have hnum : 2 * (ξ r 0) ^ 2 * ((ξ r 0) ^ 2 - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
    have hVt_le : V t ≤ V t₀ := hV_anti_all self_mem_Ici ht ht
    have hnorm_eq : ∀ r : ℝ, ‖ξ r‖ ^ 2 = V r := fun r ↦ by
      rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique]
      simp [V, Real.norm_eq_abs, sq_abs]
    have hsq_lt : ‖ξ t‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_eq t]
      calc
        V t ≤ V t₀ := hVt_le
        _ = ‖ξ t₀‖ ^ 2 := (hnorm_eq t₀).symm
        _ < (min ε (1 / 2)) ^ 2 := pow_lt_pow_left₀ hξ_lt (norm_nonneg _) (by decide)
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hδ_le_ε 2
    nlinarith [norm_nonneg (ξ t)]
  have hNormUnif : IsTimeScaleUniformlyLyapunovStable hn sys (fun _ ↦ pair.κ) π₀ {1} := by
    rw [corollary3_item1_scalar_iff sys {1} (fun _ ↦ pair.μ) (fun _ ↦ pair.κ)
      (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.isClassM_μ)
      (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.isClassK_κ)
      (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.κ_comp_μ)
      (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.μ_comp_κ) π₀]
    exact hTransUnif
  let y : ℝ → ℝ := fun t ↦ (Real.exp t + Real.sqrt (Real.exp (2 * t) + 4)) / 2
  let ξ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ y t
  have hy_pos : ∀ t : ℝ, 0 < y t := fun t ↦ by
    have h1 : 0 < Real.exp t := Real.exp_pos t
    have h2 : 0 ≤ Real.sqrt (Real.exp (2 * t) + 4) := Real.sqrt_nonneg _
    dsimp only [y]
    linarith
  have hy_quad : ∀ t : ℝ, y t ^ 2 - Real.exp t * y t - 1 = 0 := by
    intro t
    have hsq : Real.sqrt (Real.exp (2 * t) + 4) ^ 2 = Real.exp (2 * t) + 4 :=
      Real.sq_sqrt (by positivity)
    have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
      rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add, sq]
    dsimp only [y]
    nlinarith
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (π₀ (ξ t) t) t := by
    intro t
    have hD_pos : 0 < Real.exp (2 * t) + 4 := by positivity
    have hD_d : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s) + 4) (2 * Real.exp (2 * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (2 : ℝ)).exp
      exact h1.add_const 4
    have hsqrt_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (Real.exp (2 * s) + 4))
        (2 * Real.exp (2 * t) / (2 * Real.sqrt (Real.exp (2 * t) + 4))) t := by
      simpa [Function.comp_def, one_div, div_eq_inv_mul] using
        (Real.hasDerivAt_sqrt hD_pos.ne').comp t hD_d
    have hyd : HasDerivAt y
        ((Real.exp t + 2 * Real.exp (2 * t) / (2 * Real.sqrt (Real.exp (2 * t) + 4))) / 2) t :=
      ((Real.hasDerivAt_exp t).add hsqrt_d).div_const 2
    convert hyd using 1
    have hsqrt_ne : Real.sqrt (Real.exp (2 * t) + 4) ≠ 0 := Real.sqrt_ne_zero'.mpr hD_pos
    have hsq_D : Real.sqrt (Real.exp (2 * t) + 4) ^ 2 = Real.exp (2 * t) + 4 :=
      Real.sq_sqrt hD_pos.le
    have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
      rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add, sq]
    have hξ0 : ξ t 0 = y t := rfl
    dsimp only [π₀]
    rw [hξ0]
    have hq := hy_quad t
    have hy_ne : y t ≠ 0 := (hy_pos t).ne'
    have hy2_ne : y t ^ 2 + 1 ≠ 0 := by positivity
    have h2y_sub : 2 * y t - Real.exp t = Real.sqrt (Real.exp (2 * t) + 4) := by
      dsimp only [y]
      ring
    have h2y_ne : 2 * y t - Real.exp t ≠ 0 := by
      rw [h2y_sub]
      exact hsqrt_ne
    have h2y_ne' : y t * 2 - Real.exp t ≠ 0 := by
      intro h
      apply h2y_ne
      linear_combination h
    have halg :
        y t * (y t ^ 2 - 1) / (y t ^ 2 + 1) =
          (Real.exp t + 2 * Real.exp (2 * t) / (2 * Real.sqrt (Real.exp (2 * t) + 4))) / 2 := by
      rw [← h2y_sub]
      field_simp
      nlinarith [hq, hexp2]
    exact halg
  refine ⟨hNormUnif, hTransUnif, ξ, ?_, ?_⟩
  · rw [isTransformedSolution_def]
    refine ⟨fun _ _ i ↦ Fin.elim0 i, fun t _ ↦ ?_⟩
    simp only [mul_zero, zero_add]
    exact (hy_deriv t).hasDerivWithinAt
  · intro σ
    obtain ⟨t, hgt⟩ := eventually_atTop.mp
      ((tendsto_atTop.mp Real.tendsto_exp_atTop) (2 * max σ 0 + 1))
    let t' : ℝ := max t 0
    have ht'_nn : t' ∈ Set.Ici (0 : ℝ) := le_max_right t 0
    have hexp_ge : 2 * max σ 0 + 1 ≤ Real.exp t' := hgt t' (le_max_left t 0)
    have hassoc : ‖associatedState 1 pair.μ 0 (ξ t') t'‖ = y t' := by
      have ha_eq : associatedState 1 pair.μ 0 (ξ t') t' = ξ t' := by
        ext i
        fin_cases i
        rw [associatedState_def]
        simp [Matrix.mulVec, dotProduct, bellTransformMatrix_apply]
      rw [ha_eq, EuclideanSpace.norm_eq, Finset.univ_unique]
      simp [ξ, Real.sqrt_sq (hy_pos t').le]
    refine ⟨t', ht'_nn, ?_⟩
    rw [hassoc]
    have hsqrt_nn : 0 ≤ Real.sqrt (Real.exp (2 * t') + 4) := Real.sqrt_nonneg _
    have hmax : σ ≤ max σ 0 := le_max_left σ 0
    dsimp only [y]
    linarith

/-- Existence of a preimage $t \ge 0$ with `unboundedSpikeClassM t = s` for every $s \in [0, 1)$. -/
theorem exists_unboundedSpike_inv (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ∃ t : ℝ, 0 ≤ t ∧ unboundedSpikeClassM t = s := by
  obtain ⟨b, hb_gt⟩ := eventually_atTop.mp
    ((tendsto_order.1 unboundedSpikeClassM_tendsto_one).1 s hs.2)
  let b' : ℝ := max b 0
  have hb'_nn : 0 ≤ b' := le_max_right b 0
  have hs_mem : s ∈ Set.Icc (unboundedSpikeClassM 0) (unboundedSpikeClassM b') := by
    rw [unboundedSpikeClassM_zero]
    exact ⟨hs.1, (hb_gt b le_rfl).le.trans
      (unboundedSpikeClassM_strictMono.monotone (le_max_left b 0))⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hb'_nn
    (unboundedSpikeClassM_contDiff 0).continuous.continuousOn hs_mem
  exact ⟨t, ht_mem.1, ht_eq⟩

/-- Inverse $\kappa : [0, 1) \to [0, \infty)$ of `unboundedSpikeClassM`, constructed via the
intermediate value theorem on $[0, \infty)$ and extended by $0$ outside $[0, 1)$. -/
noncomputable def unboundedSpikeInv (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Ico (0 : ℝ) 1 then Classical.choose (exists_unboundedSpike_inv s hs) else 0

private lemma unboundedSpikeInv_nonneg {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ unboundedSpikeInv s := by
  dsimp only [unboundedSpikeInv]
  simp only [hs, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unboundedSpike_inv s hs)).1

private lemma unboundedSpikeClassM_comp_inv {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    unboundedSpikeClassM (unboundedSpikeInv s) = s := by
  dsimp only [unboundedSpikeInv]
  simp only [hs, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unboundedSpike_inv s hs)).2

private lemma unboundedSpikeInv_comp_classM {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    unboundedSpikeInv (unboundedSpikeClassM t) = t := by
  have hmem : unboundedSpikeClassM t ∈ Set.Ico (0 : ℝ) 1 :=
    (unboundedSpikeClassM_isClassM_and_spike_bound 2).1.2.2.2.2.1 t ht
  exact unboundedSpikeClassM_strictMono.injective (unboundedSpikeClassM_comp_inv hmem)

private lemma unboundedSpikeInv_isClassK : IsClassK 2 1 unboundedSpikeInv := by
  have hM := (unboundedSpikeClassM_isClassM_and_spike_bound 2).1
  have hcd : ContDiffOn ℝ 2 unboundedSpikeInv (Set.Ico (0 : ℝ) 1) := by
    intro s hs
    let a : ℝ := unboundedSpikeInv s
    have ha_eq : unboundedSpikeClassM a = s := unboundedSpikeClassM_comp_inv hs
    have hf_cd : ContDiffAt ℝ 2 unboundedSpikeClassM a :=
      (unboundedSpikeClassM_contDiff 2).contDiffAt
    have hd_pos : 0 < deriv unboundedSpikeClassM a := unboundedSpikeClassM_deriv_pos a
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd_pos.ne')
    have hf' : HasFDerivAt unboundedSpikeClassM (f' : ℝ →L[ℝ] ℝ) a := by
      convert (differentiableAt_of_deriv_ne_zero hd_pos.ne').hasDerivAt.hasFDerivAt using 1
      ext
      simp [f', ContinuousLinearEquiv.unitsEquivAut_apply]
    have hloc_cd : ContDiffAt ℝ 2 (ContDiffAt.localInverse hf_cd hf' (by decide)) s := by
      rw [← ha_eq]
      exact ContDiffAt.to_localInverse hf_cd hf' (by decide)
    have hloc_eq :
        ∀ᶠ y in 𝓝 s,
          unboundedSpikeClassM (ContDiffAt.localInverse hf_cd hf' (by decide) y) = y := by
      rw [← ha_eq]
      exact (hf_cd.hasStrictFDerivAt hf' (by decide)).eventually_right_inverse
    refine hloc_cd.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hloc_eq, self_mem_nhdsWithin] with y hy_eq hy_mem
      exact unboundedSpikeClassM_strictMono.injective
        ((unboundedSpikeClassM_comp_inv hy_mem).trans hy_eq.symm)
    · have happ := ContDiffAt.localInverse_apply_image hf_cd hf' (by decide)
      rw [ha_eq] at happ
      exact happ.symm
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      0 < derivWithin unboundedSpikeInv (Set.Ico 0 1) s := by
    intro s hs
    let a : ℝ := unboundedSpikeInv s
    have ha_eq : unboundedSpikeClassM a = s := unboundedSpikeClassM_comp_inv hs
    have hf_cd : ContDiffAt ℝ 2 unboundedSpikeClassM a :=
      (unboundedSpikeClassM_contDiff 2).contDiffAt
    have hd_pos : 0 < deriv unboundedSpikeClassM a := unboundedSpikeClassM_deriv_pos a
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd_pos.ne')
    have hf' : HasFDerivAt unboundedSpikeClassM (f' : ℝ →L[ℝ] ℝ) a := by
      convert (differentiableAt_of_deriv_ne_zero hd_pos.ne').hasDerivAt.hasFDerivAt using 1
      ext
      simp [f', ContinuousLinearEquiv.unitsEquivAut_apply]
    let g : ℝ → ℝ := ContDiffAt.localInverse hf_cd hf' (by decide)
    have hloc_cd : ContDiffAt ℝ 2 g s := by
      dsimp only [g]; rw [← ha_eq]; exact ContDiffAt.to_localInverse hf_cd hf' (by decide)
    have hloc_eq : ∀ᶠ y in 𝓝 s, unboundedSpikeClassM (g y) = y := by
      dsimp only [g]
      rw [← ha_eq]
      exact (hf_cd.hasStrictFDerivAt hf' (by decide)).eventually_right_inverse
    have hgs : g s = a := by
      have happ := ContDiffAt.localInverse_apply_image hf_cd hf' (by decide)
      rw [ha_eq] at happ
      exact happ
    have hg_d : HasDerivAt g (deriv g s) s :=
      (hloc_cd.differentiableAt (by decide)).hasDerivAt
    have hf_d : HasDerivAt unboundedSpikeClassM (deriv unboundedSpikeClassM a) (g s) := by
      rw [hgs]
      exact ((unboundedSpikeClassM_contDiff 2).differentiable (by decide) a).hasDerivAt
    have hcomp : HasDerivAt (fun y ↦ unboundedSpikeClassM (g y))
        (deriv unboundedSpikeClassM a * deriv g s) s := hf_d.comp s hg_d
    have hid : HasDerivAt (fun y : ℝ ↦ y) (deriv unboundedSpikeClassM a * deriv g s) s :=
      hcomp.congr_of_eventuallyEq (hloc_eq.mono fun _ hy ↦ hy.symm)
    have hmul1 : deriv unboundedSpikeClassM a * deriv g s = 1 :=
      hid.unique (hasDerivAt_id s)
    have hdg_pos : 0 < deriv g s := by
      have hdg_eq : deriv g s = (deriv unboundedSpikeClassM a)⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul1
      rw [hdg_eq]
      exact inv_pos.mpr hd_pos
    have hev_inv : unboundedSpikeInv =ᶠ[𝓝[Set.Ico 0 1] s] g := by
      filter_upwards [nhdsWithin_le_nhds hloc_eq, self_mem_nhdsWithin] with y hy_eq hy_mem
      exact unboundedSpikeClassM_strictMono.injective
        ((unboundedSpikeClassM_comp_inv hy_mem).trans hy_eq.symm)
    have hinv_d : HasDerivWithinAt unboundedSpikeInv (deriv g s) (Set.Ico 0 1) s :=
      hg_d.hasDerivWithinAt.congr_of_eventuallyEq hev_inv hgs.symm
    rwa [hinv_d.derivWithin ((uniqueDiffOn_Ico 0 1) s hs)]
  have hzero : unboundedSpikeInv 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have heq := unboundedSpikeInv_comp_classM h0
    rwa [unboundedSpikeClassM_zero] at heq
  have htend : Tendsto unboundedSpikeInv (nhdsWithin 1 (Set.Iio 1)) atTop := by
    rw [tendsto_atTop]
    intro B
    let b : ℝ := max B 0
    have hb_nn : b ∈ Set.Ici (0 : ℝ) := le_max_right B 0
    have hμb_lt : unboundedSpikeClassM b < 1 := (hM.2.2.2.2.1 b hb_nn).2
    filter_upwards [Ioo_mem_nhdsLT hμb_lt] with s hs
    have hs_ico : s ∈ Set.Ico (0 : ℝ) 1 := ⟨(hM.2.2.2.2.1 b hb_nn).1.trans hs.1.le, hs.2⟩
    have hmono : b ≤ unboundedSpikeInv s := by
      by_contra hlt
      push Not at hlt
      have h1 := unboundedSpikeClassM_strictMono hlt
      rw [unboundedSpikeClassM_comp_inv hs_ico] at h1
      linarith [hs.1]
    exact (le_max_left B 0).trans hmono
  rw [isClassK_def]
  exact ⟨zero_lt_one, hcd, hderiv, hzero, htend⟩

/-- **Erratum 4c (higher-order necessity without bounded derivatives) counterexample**
(`\label{corollary:1}`, item 1):
for $n = 2$, $T = \{1\}$, double integrator $\dot{x}_1 = x_2, \dot{x}_2 = u$ ($g = 1$, $F = \{0\}$),
the smooth unbounded-derivative class $\mathcal{M}(2, 1)$ map $\mu = \text{unboundedSpikeClassM}$
with inverse $\kappa = \text{unboundedSpikeInv} \in \mathcal{K}(2, 1)$, and smooth feedback
$$\pi_0(\xi, t) = \frac{\ddot{\mu}(t)}{\dot{\mu}(t)}\,\xi_2 - \dot{\mu}(t)^2 \xi_1:$$
1. every closed-loop solution $x$ of `(1)` at $t_0 = 0$ satisfies
   $\dot{x}_1 = x_2, \dot{x}_2 = -x_1$, so `(1)` is globally Lyapunov stable at $t_0 = 0$
   (`IsLyapunovStableAt`);
2. yet the transformed system `(14)` admits unbounded oscillatory solutions
   $\xi(t) = (r \sin \mu(t), r \dot{\mu}(t) \cos \mu(t))$ with arbitrarily small initial norm
   $\|\xi(0)\| = r \dot{\mu}(0)$ and $\limsup_{t \to \infty} \|\xi(t)\| = \infty$, so `(14)` is
   neither Lyapunov stable at $t_0 = 0$ nor uniformly Lyapunov stable. -/
theorem erratum_corollary3_necessity_counterexample :
    let hn : 0 < 2 := by decide
    let sys : NormalFormSystem 2 := {
      f := fun _ _ _ ↦ 0
      g := fun _ _ ↦ 1
      F := fun _ _ _ ↦ {0}
      gain_ne_zero := fun _ _ _ ↦ one_ne_zero
      f_mem_F := fun _ _ _ _ ↦ Set.mem_singleton 0
    }
    let μ := unboundedSpikeClassM
    let κ := unboundedSpikeInv
    let π₀ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun ξ t ↦
      (iteratedDerivWithin 2 μ (Set.Ici 0) t / derivWithin μ (Set.Ici 0) t) * ξ 1 -
        (derivWithin μ (Set.Ici 0) t) ^ 2 * ξ 0
    IsClassM 2 1 μ ∧
    IsClassK 2 1 κ ∧
    IsLyapunovStableAt hn sys 0 (timeScaleController sys.g (fun _ ↦ κ) π₀ 0) {1} ∧
    ¬ IsTransformedLyapunovStableAt hn sys (fun _ ↦ μ) π₀ 0 {1} ∧
    ¬ IsTransformedUniformlyLyapunovStable hn sys (fun _ ↦ μ) π₀ {1} := by
  intro hn sys μ κ π₀
  obtain ⟨hM, c, hc_pos, hspike⟩ := unboundedSpikeClassM_isClassM_and_spike_bound 2
  have hK : IsClassK 2 1 κ := unboundedSpikeInv_isClassK
  let pair : TimeScalePair 2 1 :=
    ⟨μ, κ, hM, hK, fun _ ht ↦ unboundedSpikeInv_comp_classM ht,
      fun _ hs ↦ unboundedSpikeClassM_comp_inv hs⟩
  have hAt0 : IsLyapunovStableAt hn sys 0 (timeScaleController sys.g (fun _ ↦ κ) π₀ 0) {1} := by
    rw [isLyapunovStableAt_def]
    intro τ hτ ε hε
    obtain rfl := Set.mem_singleton_iff.mp hτ
    refine ⟨ε, hε, fun f' hf' x hx0_lt hx s hs ↦ ?_⟩
    have hs' : s ∈ Set.Ico (0 : ℝ) 1 := by simpa using hs
    have hctrl_all : ∀ u ∈ Set.Ico (0 : ℝ) 1,
        timeScaleController sys.g (fun _ ↦ κ) π₀ 0 (x u) u 1 = -x u 0 := by
      intro u hu
      have hκ_pos : 0 < derivWithin κ (Set.Ico 0 1) u := hK.2.2.1 u hu
      have hκ_ne : derivWithin κ (Set.Ico 0 1) u ≠ 0 := hκ_pos.ne'
      have hμκ : μ (κ u) = u := unboundedSpikeClassM_comp_inv hu
      have hμ_ne : derivWithin μ (Set.Ici 0) (κ u) ≠ 0 :=
        (hM.2.2.1 (κ u) (unboundedSpikeInv_nonneg hu)).ne'
      have hμ_inv : derivWithin μ (Set.Ici 0) (κ u) = (derivWithin κ (Set.Ico 0 1) u)⁻¹ := by
        have h1 := iteratedDerivWithin_timeScalePair_inv pair
          (unboundedSpikeInv_nonneg hu) 1 (by decide) (by decide)
        rw [iteratedDerivWithin_one] at h1
        change derivWithin μ (Set.Ici 0) (κ u) =
          invDerivCoeff 1 (derivWithinSeq κ (Set.Ico 0 1) (μ (κ u))) at h1
        rw [hμκ] at h1
        simpa [invDerivCoeff_def, invDerivBlockPoly_def,
          derivWithinSeq_def, iteratedDerivWithin_one] using h1
      have hμ_d2 := iteratedDerivWithin_timeScalePair_inv pair
        (unboundedSpikeInv_nonneg hu) 2 (by decide) le_rfl
      rw [timeScaleController_def]
      simp only [sub_zero, add_zero]
      have hxκ0 : transformedState 2 κ 0 1 (x u) u 0 = x u 0 := by
        rw [transformedState_def]
        simp [Matrix.mulVec, dotProduct, bellTransformMatrix_apply]
      have hxκ1 :
          transformedState 2 κ 0 1 (x u) u 1 = (derivWithin κ (Set.Ico 0 1) u)⁻¹ * x u 1 := by
        rw [transformedState_def]
        simp [Matrix.mulVec, dotProduct, bellTransformMatrix_apply,
          invDerivCoeff_def, invDerivBlockPoly_def, derivWithinSeq_def, iteratedDerivWithin_one]
      have hb_eq :
          @inner ℝ _ _ (bellTransformVec 2 (derivWithinSeq κ (Set.Ico 0 1) u)) (x u) =
            invDerivCoeff 2 (derivWithinSeq κ (Set.Ico 0 1) u) * x u 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [bellTransformVec_apply, Fin.isValue, Combinatorics.incompleteBellPoly_two_one,
          mul_comm]
      have hseq1 : derivWithinSeq κ (Set.Ico 0 1) u 1 = derivWithin κ (Set.Ico 0 1) u := by
        rw [derivWithinSeq_def, iteratedDerivWithin_one]
      have hr2 :
          invDerivCoeff 2 (derivWithinSeq κ (Set.Ico 0 1) u) =
            iteratedDerivWithin 2 μ (Set.Ici 0) (κ u) := by
        have h2 :
            iteratedDerivWithin 2 μ (Set.Ici 0) (κ u) =
              invDerivCoeff 2 (derivWithinSeq κ (Set.Ico 0 1) (μ (κ u))) := hμ_d2
        rw [hμκ] at h2
        exact h2.symm
      rw [hb_eq, hr2, hseq1]
      dsimp only [sys, π₀]
      rw [hxκ0, hxκ1, hμ_inv]
      field_simp
      ring
    let E : ℝ → ℝ := fun r ↦ (x r 0) ^ 2 + (x r 1) ^ 2
    have hE_deriv : ∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt E 0 (Set.Ico 0 1) r := by
      intro r hr
      have hr' : r ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hr
      have hr0 : HasDerivWithinAt (fun u ↦ x u 0) (x r 1) (Set.Ico 0 1) r := by
        have h0 := hx.1 r hr' ⟨0, by decide⟩
        simp only [zero_add] at h0
        exact h0
      have hr1 : HasDerivWithinAt (fun u ↦ x u 1) (-x r 0) (Set.Ico 0 1) r := by
        have h := hx.2 r hr'
        simp only [zero_add, NormalFormSystem.withDynamics_f, NormalFormSystem.withDynamics_g] at h
        dsimp only [sys] at h
        have hf0' : f' (x r) (timeScaleController sys.g (fun _ ↦ κ) π₀ 0 (x r) r 1) r = 0 :=
          Set.mem_singleton_iff.mp (hf' _ _ _ hr.1)
        rw [hf0', hctrl_all r hr] at h
        simpa using h
      convert (hr0.pow 2).add (hr1.pow 2) using 1
      ring
    have hE_diff : DifferentiableOn ℝ E (Set.Ico 0 1) :=
      fun r hr ↦ (hE_deriv r hr).differentiableWithinAt
    have hE_fderiv : ∀ r ∈ Set.Ico (0 : ℝ) 1, fderivWithin ℝ E (Set.Ico 0 1) r = 0 := by
      intro r hr
      rw [← toSpanSingleton_derivWithin, (hE_deriv r hr).derivWithin ((uniqueDiffOn_Ico 0 1) r hr)]
      simp
    have hE_const := (convex_Ico 0 1).is_const_of_fderivWithin_eq_zero hE_diff hE_fderiv hs'
      (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Set.Ico 0 1)
    have hnorm_eq : ‖x s‖ ^ 2 = ‖x 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      exact hE_const
    have hsq_lt : ‖x s‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_eq]
      exact pow_lt_pow_left₀ hx0_lt (norm_nonneg _) (by decide)
    nlinarith [norm_nonneg (x s)]
  have hNotAt0 : ¬ IsTransformedLyapunovStableAt hn sys (fun _ ↦ μ) π₀ 0 {1} := by
    intro hStab
    obtain ⟨δ, hδ_pos, hξStab⟩ := hStab 1 (Set.mem_singleton 1) 1 zero_lt_one
    have hd0_pos : 0 < derivWithin μ (Set.Ici 0) 0 := hM.2.2.1 0 self_mem_Ici
    let r : ℝ := min (δ / (2 * derivWithin μ (Set.Ici 0) 0)) 1
    have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
    let ξ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i : Fin 2 ↦
        if i.1 = 0 then r * Real.sin (μ t) else r * derivWithin μ (Set.Ici 0) t * Real.cos (μ t)
    have hμ_d1 : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt μ (derivWithin μ (Set.Ici 0) t) t := by
      intro t ht
      have hd := ((unboundedSpikeClassM_contDiff 2).differentiable (by decide) t).hasDerivAt
      rwa [hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)]
    have hμ_d2 : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ derivWithin μ (Set.Ici 0) u)
          (iteratedDerivWithin 2 μ (Set.Ici 0) t) (Set.Ici 0) t := by
      intro t ht
      have hcd1 : ContDiffOn ℝ 1 (derivWithin μ (Set.Ici 0)) (Set.Ici 0) := by
        have h := hM.2.1
        rw [show (2 : ℕ) = (1 : ℕ) + 1 from rfl, Nat.cast_add, Nat.cast_one,
          contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)] at h
        exact h.2.2
      have hd := (hcd1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      rwa [iteratedDerivWithin_succ', iteratedDerivWithin_one]
    have hξ_sol : IsTransformedSolution hn μ π₀ (fun _ _ ↦ 0) 0 ξ (Set.Ici 0) := by
      rw [isTransformedSolution_def]
      refine ⟨fun t ht i ↦ ?_, fun t ht ↦ ?_⟩
      · fin_cases i
        have hd_sin : HasDerivWithinAt (fun u ↦ Real.sin (μ u))
            (Real.cos (μ t) * derivWithin μ (Set.Ici 0) t) (Set.Ici 0) t :=
          ((Real.hasDerivAt_sin (μ t)).comp t (hμ_d1 t ht)).hasDerivWithinAt
        convert hd_sin.const_mul r using 1
        · ext y; rfl
        · change r * derivWithin μ (Set.Ici 0) t * Real.cos (μ t) =
            r * (Real.cos (μ t) * derivWithin μ (Set.Ici 0) t)
          ring
      · simp only [mul_zero, zero_add]
        have hd_dμ := hμ_d2 t ht
        have hd_cos : HasDerivWithinAt (fun u ↦ Real.cos (μ u))
            (-Real.sin (μ t) * derivWithin μ (Set.Ici 0) t) (Set.Ici 0) t :=
          ((Real.hasDerivAt_cos (μ t)).comp t (hμ_d1 t ht)).hasDerivWithinAt
        have hprod := (hd_dμ.const_mul r).mul hd_cos
        have hξ1 : (fun u ↦ ξ u ⟨2 - 1, by decide⟩) =
            fun u ↦ r * derivWithin μ (Set.Ici 0) u * Real.cos (μ u) := by
          ext u; rfl
        change HasDerivWithinAt (fun u ↦ ξ u ⟨2 - 1, by decide⟩) (π₀ (ξ t) t) (Set.Ici 0) t
        rw [hξ1]
        convert hprod using 1
        have hξt0 : ξ t 0 = r * Real.sin (μ t) := rfl
        have hξt1 : ξ t 1 = r * derivWithin μ (Set.Ici 0) t * Real.cos (μ t) := rfl
        dsimp only [π₀]
        rw [hξt0, hξt1]
        have hdμ_ne : derivWithin μ (Set.Ici 0) t ≠ 0 := (hM.2.2.1 t ht).ne'
        field_simp
        ring
    have hξ0_lt : ‖ξ 0‖ < δ := by
      have h0 : ξ 0 0 = 0 := by simp [ξ, μ, unboundedSpikeClassM_zero]
      have h1 : ξ 0 1 = r * derivWithin μ (Set.Ici 0) 0 := by
        simp [ξ, μ, unboundedSpikeClassM_zero]
      have hnorm : ‖ξ 0‖ = r * derivWithin μ (Set.Ici 0) 0 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
        simp [Real.norm_eq_abs, abs_of_pos hr_pos, abs_of_pos hd0_pos,
          Real.sqrt_sq (by positivity : 0 ≤ r * derivWithin μ (Set.Ici 0) 0)]
      rw [hnorm]
      have hr_le : r ≤ δ / (2 * derivWithin μ (Set.Ici 0) 0) := min_le_left _ _
      calc
        r * derivWithin μ (Set.Ici 0) 0
          ≤ (δ / (2 * derivWithin μ (Set.Ici 0) 0)) * derivWithin μ (Set.Ici 0) 0 :=
              mul_le_mul_of_nonneg_right hr_le hd0_pos.le
        _ = δ / 2 := by field_simp
        _ < δ := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.sqrt (2 / (r * c)))
    let t : ℝ := (k : ℝ)
    have ht_nn : t ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg k
    have hxb := hξStab (fun _ _ ↦ 0) (fun _ _ _ ↦ Set.mem_singleton 0) ξ hξ0_lt hξ_sol t ht_nn
    have hμ_range := hM.2.2.2.2.1 t ht_nn
    have hcos_ge : 1 / 2 ≤ Real.cos (μ t) := by
      have hpi3 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
      have hle_pi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
      have hanti := Real.antitoneOn_cos
      have h1 := hanti ⟨hμ_range.1, hμ_range.2.le.trans (hpi3.trans hle_pi)⟩
        ⟨by positivity, hle_pi⟩ (hμ_range.2.le.trans hpi3)
      rwa [Real.cos_pi_div_three] at h1
    have hξ1_ge : 1 < ξ t 1 := by
      have hk_pos : 0 < t := lt_of_le_of_lt (Real.sqrt_nonneg _) hk
      have hk_sq : 2 / (r * c) < t ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 / (r * c))]
        exact pow_lt_pow_left₀ hk (Real.sqrt_nonneg _) (by decide)
      have h2_lt : 2 < r * (c * t ^ 2) := by
        have h1 := (div_lt_iff₀ (by positivity : 0 < r * c)).mp hk_sq
        linarith
      have hsp := hspike k
      have hprod :
          r * (c * t ^ 2) * (1 / 2) ≤ r * derivWithin μ (Set.Ici 0) t * Real.cos (μ t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsp hr_pos.le) hcos_ge (by norm_num)
          (mul_nonneg hr_pos.le (hM.2.2.1 t ht_nn).le)
      exact show 1 < r * derivWithin μ (Set.Ici 0) t * Real.cos (μ t) from by linarith
    have hnorm_ge : ξ t 1 ≤ ‖ξ t‖ := by
      have hle := PiLp.norm_apply_le (ξ t) (1 : Fin 2)
      exact (le_abs_self _).trans (by simpa using hle)
    linarith
  have hNotUnif : ¬ IsTransformedUniformlyLyapunovStable hn sys (fun _ ↦ μ) π₀ {1} := by
    intro hU
    apply hNotAt0
    rw [isTransformedUniformlyLyapunovStable_def] at hU
    intro τ hτ ε hε
    obtain ⟨δ, hδ_pos, hU'⟩ := hU τ hτ ε hε
    exact ⟨δ, hδ_pos, fun fμ hfμ ξ hξ_lt hξ t ht ↦ hU' 0 le_rfl fμ hfμ ξ hξ_lt hξ t ht⟩
  exact ⟨hM, hK, hAt0, hNotAt0, hNotUnif⟩

end Corollary3GlobalAndNecessityErrata

end Papers.arxiv_2112_08496

end
