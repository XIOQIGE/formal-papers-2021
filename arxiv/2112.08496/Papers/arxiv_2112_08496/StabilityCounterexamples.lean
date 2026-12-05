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

public import Papers.arxiv_2112_08496.BellTables
public import Papers.arxiv_2112_08496.Examples

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability Errata Counterexamples (`README.md#formalization-notes`, Erratum 4a)

This module constructs explicit, compiling Lean 4 counterexamples on genuine mathematical carriers
satisfying all standing hypotheses of Shakouri and Assadian (`arXiv:2112.08496v1`), witnessing
Erratum 4a in `README.md#formalization-notes`. (Errata 1–3 are formalized in
`Papers/arxiv_2112_08496/Counterexamples.lean`, Errata 4b–4c in
`Papers/arxiv_2112_08496/Corollary3Counterexamples.lean`, and Erratum 5 in
`Papers/arxiv_2112_08496/Lemma1Counterexamples.lean` and
`Papers/arxiv_2112_08496/Lemma1LimitCounterexamples.lean`.)

## Main declarations

- `Papers.arxiv_2112_08496.erratum_corollary3_posDef_counterexample`: refutes symmetry and
  positive definiteness of $\mathfrak{B}_n[\kappa(0)]$ for $n = 3$ on the convex class
  $\mathcal{K}(3, 1)$ map $\kappa(t) = \frac{t}{1 - t} + \frac{3}{2} t^2$
  (`(2, 1)` entry $-5 \ne 0$, quadratic form at $[0, 1, 1]^T$ equal to $-3 < 0$).
- `Papers.arxiv_2112_08496.erratum_corollary3_lyapunov_counterexample`: proves for $n = 2$,
  $T = \{1\}$, $\mu(t) = 1 - e^{-t}$, $\kappa(s) = -\ln(1 - s)$, unit-gain plant $\dot{x}_1 = x_2$,
  $\dot{x}_2 = u$, and smooth feedback $\pi_0(\xi, t) = -\frac{1}{2}\xi_2(1 + e^{2t}\xi_2^2)$ that
  the transformed system `\eqref{eq:th:1-4}` is globally uniformly Lyapunov stable and satisfies
  $\|\mathfrak{B}_2[\mu(\Delta t)]\xi(t)\| \le \sqrt{9\|\xi(t_0)\|^2 + 1}$, yet the closed-loop
  prescribed-time system `\eqref{eq:1}` is not Lyapunov stable even at $t_0 = 0$.

## Source correspondence

Corresponds to Erratum 4a in `README.md#formalization-notes` for
`root.tex` (`arXiv:2112.08496v1`, item 1).

## Formalization Notes

Theorem-level counterexamples on genuine carriers for Erratum 4a.
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix MeasureTheory Set
open scoped ContDiff Topology

section Corollary3StabilityErrata

/-- **Erratum 4a counterexample** (`\label{corollary:1}`, proof line 358):
for $n = 3$ and the convex class $\mathcal{K}(3, 1)$ map $\kappa(t) = \frac{t}{1 - t} +
\frac{3}{2} t^2$, the initial-time matrix $\mathfrak{B}_3[\kappa(0)]$ has $(2, 1)$ entry $-5$ and
$(1, 2)$ entry $0$ (not symmetric), and for $v = [0, 1, 1]^T$ satisfies
$v^T \mathfrak{B}_3[\kappa(0)] v = -3 < 0$ (not positive-definite). -/
theorem erratum_corollary3_posDef_counterexample :
    let κ : ℝ → ℝ := fun t ↦ t / (1 - t) + (3 / 2 : ℝ) * t ^ 2
    let B := bellTransformMatrix 3 (derivWithinSeq κ (Set.Ico 0 1) 0)
    let v : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then 0 else 1
    IsClassK 3 1 κ ∧
    B 2 1 ≠ B 1 2 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, v i * B i j * v j) < 0 := by
  intro κ B v
  have hderiv1 : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt κ ((1 - t)⁻¹ ^ 2 + 3 * t) t := by
    intro t ht
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / (1 - s))
        ((1 * (1 - t) - t * (-1)) / (1 - t) ^ 2) t := by
      convert (hasDerivAt_id' t).div
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)) hne using 1
      dsimp
      ring
    have hpoly : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s ^ 2) (3 * t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul (3 / 2 : ℝ) using 1
      ring
    convert hdiv.add hpoly using 1
    field_simp
    ring
  have hK : IsClassK 3 1 κ := by
    rw [isClassK_def]
    refine ⟨zero_lt_one, ?_, fun t ht ↦ ?_, by simp [κ], ?_⟩
    · intro t ht
      have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
      have hcd1 : ContDiffAt ℝ 3 (fun s : ℝ ↦ s / (1 - s)) t :=
        contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) hne
      have hcd2 : ContDiffAt ℝ 3 (fun s : ℝ ↦ (3 / 2 : ℝ) * s ^ 2) t := by fun_prop
      exact (hcd1.add hcd2).contDiffWithinAt
    · rw [(hderiv1 t ht).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) t ht)]
      have hsq : 0 < (1 - t)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr ht.2))
      linarith [ht.1]
    · have hinv_top :
          Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (nhdsWithin 1 (Set.Iio 1)) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp ?_
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont : ContinuousAt (fun t : ℝ ↦ 1 - t) 1 :=
            continuousAt_const.sub continuousAt_id
          have hlim : Tendsto (fun t : ℝ ↦ 1 - t) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - 1)) :=
            hcont.continuousWithinAt.tendsto
          simpa using hlim
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact sub_pos.mpr ht.out
      have hκ_lower : ∀ t : ℝ, (1 - t)⁻¹ + (-1 : ℝ) ≤ κ t := by
        intro t
        have hsq : (0 : ℝ) ≤ (3 / 2 : ℝ) * t ^ 2 := by positivity
        by_cases ht1 : t = 1
        · dsimp [κ]
          rw [ht1, sub_self, div_zero, _root_.inv_zero, zero_add]
          linarith
        · have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
          have hrat : t / (1 - t) = (1 - t)⁻¹ - 1 := by
            field_simp
            ring
          dsimp [κ]
          rw [hrat]
          linarith
      exact tendsto_atTop_mono hκ_lower (hinv_top.atTop_add tendsto_const_nhds)
  set d := derivWithinSeq κ (Set.Ico 0 1) 0
  have hd1 : d 1 = 1 := by
    dsimp [d]
    rw [derivWithinSeq_def, iteratedDerivWithin_one]
    have hd := (hderiv1 0 ⟨le_rfl, zero_lt_one⟩).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ico 0 1) 0 ⟨le_rfl, zero_lt_one⟩)
    simpa using hd
  have hd2 : d 2 = 5 := by
    dsimp [d]
    rw [derivWithinSeq_def, show (2 : ℕ) = Nat.succ 1 from rfl, iteratedDerivWithin_succ,
      iteratedDerivWithin_one]
    have hcongr :
        derivWithin (derivWithin κ (Set.Ico 0 1)) (Set.Ico 0 1) 0 =
          derivWithin (fun t : ℝ ↦ (1 - t)⁻¹ ^ 2 + 3 * t) (Set.Ico 0 1) 0 := by
      refine derivWithin_congr (fun t ht ↦ ?_) ?_
      · exact (hderiv1 t ht).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) t ht)
      · exact (hderiv1 0 ⟨le_rfl, zero_lt_one⟩).hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Ico 0 1) 0 ⟨le_rfl, zero_lt_one⟩)
    rw [hcongr]
    have hsub_d : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
        convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 0) using 1
        ring
      convert h1.inv (by norm_num) using 1
      norm_num
    have hsq_d : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹ ^ 2 + 3 * t) 5 0 := by
      have hp1 : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹ ^ 2) 2 0 := by
        convert hsub_d.pow 2 using 1
        norm_num
      have hp2 : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) * t) 3 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (3 : ℝ)
      convert hp1.add hp2 using 1
      norm_num
    exact hsq_d.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) 0 ⟨le_rfl, zero_lt_one⟩)
  have hB := bellTransform_three d (by rw [hd1]; norm_num)
  have hB11 : B 1 1 = 1 := by
    change bellTransformMatrix 3 d 1 1 = 1
    rw [hB.2.2.2.2.1, hd1, div_one]
  have hB12 : B 1 2 = 0 := hB.2.2.2.2.2.1
  have hB21 : B 2 1 = -5 := by
    change bellTransformMatrix 3 d 2 1 = -5
    rw [hB.2.2.2.2.2.2.2.1, hd2, hd1]
    norm_num
  have hB22 : B 2 2 = 1 := by
    change bellTransformMatrix 3 d 2 2 = 1
    rw [hB.2.2.2.2.2.2.2.2.1, hd1]
    norm_num
  refine ⟨hK, by rw [hB21, hB12]; norm_num, ?_⟩
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [v, Fin.isValue]
  rw [hB11, hB12, hB21, hB22]
  norm_num

private lemma counterexample_ode_unique
    (pair : TimeScalePair 2 1)
    (π₀ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (hπ₀ : ∀ ξ t, π₀ ξ t = -(1 / 2 : ℝ) * ξ 1 * (1 + Real.exp (2 * t) * (ξ 1) ^ 2))
    (t₀ : ℝ) (fμ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (hfμ : ∀ ξ' t, t ∈ Set.Ici t₀ → fμ ξ' t = 0)
    (ξ₁ ξ₂ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hξ₁ : IsTransformedSolution (by decide : 0 < 2) pair.μ π₀ fμ t₀ ξ₁ (Set.Ici t₀))
    (hξ₂ : IsTransformedSolution (by decide : 0 < 2) pair.μ π₀ fμ t₀ ξ₂ (Set.Ici t₀))
    (h0 : ξ₁ t₀ = ξ₂ t₀) :
    ∀ t ∈ Set.Ici t₀, ξ₁ t = ξ₂ t := by
  let z₁ : ℝ → ℝ := fun t ↦ Real.exp (t / 2) * ξ₁ t 1
  let z₂ : ℝ → ℝ := fun t ↦ Real.exp (t / 2) * ξ₂ t 1
  have hz_deriv : ∀ (ξ : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsTransformedSolution (by decide : 0 < 2) pair.μ π₀ fμ t₀ ξ (Set.Ici t₀) →
      ∀ t ∈ Set.Ici t₀,
        HasDerivWithinAt (fun s ↦ Real.exp (s / 2) * ξ s 1)
          (-(1 / 2 : ℝ) * Real.exp t * (Real.exp (t / 2) * ξ t 1) ^ 3) (Set.Ici t₀) t := by
    intro ξ hξ t ht
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (s / 2))
        ((1 / 2 : ℝ) * Real.exp (t / 2)) (Set.Ici t₀) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
        convert ((hasDerivAt_id' t).div_const 2).exp using 1
        ring
      exact hd.hasDerivWithinAt
    have htop : HasDerivWithinAt (fun s ↦ ξ s 1) (π₀ (ξ t) t) (Set.Ici t₀) t := by
      simpa [hfμ (ξ t) t ht] using hξ.2 t ht
    rw [hπ₀] at htop
    have hmul := hexp.mul htop
    have hexp_eq : Real.exp (t / 2) * Real.exp (2 * t) =
        Real.exp t * (Real.exp (t / 2)) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hcalc :
        -(1 / 2 : ℝ) * Real.exp t * (Real.exp (t / 2) * ξ t 1) ^ 3 =
          1 / 2 * Real.exp (t / 2) * ξ t 1 +
            Real.exp (t / 2) * (-(1 / 2 : ℝ) * ξ t 1 * (1 + Real.exp (2 * t) * ξ t 1 ^ 2)) := by
      calc
        -(1 / 2 : ℝ) * Real.exp t * (Real.exp (t / 2) * ξ t 1) ^ 3
          = -(1 / 2 : ℝ) * (Real.exp t * (Real.exp (t / 2)) ^ 3) * (ξ t 1) ^ 3 := by ring
        _ = -(1 / 2 : ℝ) * (Real.exp (t / 2) * Real.exp (2 * t)) * (ξ t 1) ^ 3 := by rw [hexp_eq]
        _ = (1 / 2 : ℝ) * Real.exp (t / 2) * ξ t 1 +
              Real.exp (t / 2) * (-(1 / 2 : ℝ) * ξ t 1 * (1 + Real.exp (2 * t) * ξ t 1 ^ 2)) := by
            ring
    have hmul' :
        HasDerivWithinAt (fun s ↦ Real.exp (s / 2) * ξ s 1)
          (1 / 2 * Real.exp (t / 2) * ξ t 1 +
            Real.exp (t / 2) * (-(1 / 2 : ℝ) * ξ t 1 * (1 + Real.exp (2 * t) * ξ t 1 ^ 2)))
          (Set.Ici t₀) t := by
      convert hmul using 1
    rwa [hcalc]
  let w : ℝ → ℝ := fun t ↦ (z₁ t - z₂ t) ^ 2
  have hw_deriv : ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt w
        (-Real.exp t * (z₁ t - z₂ t) ^ 2 * ((z₁ t) ^ 2 + z₁ t * z₂ t + (z₂ t) ^ 2))
        (Set.Ici t₀) t := by
    intro t ht
    have hd := ((hz_deriv ξ₁ hξ₁ t ht).sub (hz_deriv ξ₂ hξ₂ t ht)).pow 2
    convert hd using 1
    dsimp [z₁, z₂]
    ring
  have hw_cont : ContinuousOn w (Set.Ici t₀) :=
    fun t ht ↦ (hw_deriv t ht).continuousWithinAt
  have hw_anti : AntitoneOn w (Set.Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) hw_cont
      (fun t ht ↦ (hw_deriv t (interior_subset ht)).mono interior_subset) (fun t _ ↦ ?_)
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hsq1 : 0 ≤ (z₁ t - z₂ t) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (z₁ t) ^ 2 + z₁ t * z₂ t + (z₂ t) ^ 2 := by
      nlinarith [sq_nonneg (z₁ t + z₂ t / 2), sq_nonneg (z₂ t)]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hexp_pos.le) hsq1) hsq2
  have h1_eq : ∀ t ∈ Set.Ici t₀, ξ₁ t 1 = ξ₂ t 1 := by
    intro t ht
    have hle : w t ≤ w t₀ := hw_anti self_mem_Ici ht ht
    have hw0 : w t₀ = 0 := by simp [w, z₁, z₂, h0]
    have hge : 0 ≤ w t := sq_nonneg _
    have hwt0 : w t = 0 := le_antisymm (hle.trans_eq hw0) hge
    have hz_eq : z₁ t = z₂ t := sub_eq_zero.mp (sq_eq_zero_iff.mp hwt0)
    exact mul_left_cancel₀ (Real.exp_ne_zero _) hz_eq
  let u : ℝ → ℝ := fun t ↦ ξ₁ t 0 - ξ₂ t 0
  have hu_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt u 0 (Set.Ici t₀) t := by
    intro t ht
    have hd := (hξ₁.1 t ht ⟨0, by decide⟩).sub (hξ₂.1 t ht ⟨0, by decide⟩)
    convert hd using 1
    · ext s; rfl
    · simp [h1_eq t ht]
  have hu_cont : ContinuousOn u (Set.Ici t₀) :=
    fun t ht ↦ (hu_deriv t ht).continuousWithinAt
  have hu_anti : AntitoneOn u (Set.Ici t₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) hu_cont
      (fun t ht ↦ (hu_deriv t (interior_subset ht)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hu_mono : MonotoneOn u (Set.Ici t₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀) hu_cont
      (fun t ht ↦ (hu_deriv t (interior_subset ht)).mono interior_subset) (fun _ _ ↦ le_rfl)
  intro t ht
  have hu0 : u t₀ = 0 := by simp [u, h0]
  have hle : u t ≤ 0 := (hu_anti self_mem_Ici ht ht).trans_eq hu0
  have hge : 0 ≤ u t := hu0.symm.trans_le (hu_mono self_mem_Ici ht ht)
  have h0_eq : ξ₁ t 0 = ξ₂ t 0 := sub_eq_zero.mp (le_antisymm hle hge)
  ext i
  fin_cases i
  · exact h0_eq
  · exact h1_eq t ht

private lemma counterexample_explicit_sol
    (pair : TimeScalePair 2 1)
    (hpair_μ : ∀ t, pair.μ t = 1 - Real.exp (-t))
    (π₀ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (hπ₀ : ∀ ξ t, π₀ ξ t = -(1 / 2 : ℝ) * ξ 1 * (1 + Real.exp (2 * t) * (ξ 1) ^ 2))
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
      ξ t₀ = x₀ ∧
      IsTransformedSolution (by decide : 0 < 2) pair.μ π₀ (fun _ _ ↦ 0) t₀ ξ (Set.Ici t₀) ∧
      (∀ t ∈ Set.Ici t₀, ‖ξ t‖ ≤ Real.sqrt 6 * ‖x₀‖) ∧
      (∀ t ∈ Set.Ici t₀,
        ‖associatedState 2 pair.μ t₀ (ξ t) t‖ ≤ Real.sqrt (9 * ‖x₀‖ ^ 2 + 1)) ∧
      (∀ t ∈ Set.Ici t₀,
        ξ t 1 = x₀ 1 * Real.exp (-(t - t₀) / 2) /
          Real.sqrt (1 + (x₀ 1) ^ 2 * Real.exp (2 * t₀) * (Real.exp (t - t₀) - 1))) := by
  let c : ℝ := x₀ 1
  let D : ℝ → ℝ := fun t ↦ 1 + c ^ 2 * Real.exp (2 * t₀) * (Real.exp (t - t₀) - 1)
  let ξ₂ : ℝ → ℝ := fun t ↦ c * Real.exp (-(t - t₀) / 2) / Real.sqrt (D t)
  let ξ₁ : ℝ → ℝ := fun t ↦ x₀ 0 + ∫ s in t₀..t, ξ₂ s
  let ξ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i : Fin 2 ↦ if i.1 = 0 then ξ₁ t else ξ₂ t
  have hD_ge : ∀ t ∈ Set.Ici t₀, 1 ≤ D t := fun t ht ↦ by
    have hexp : 1 ≤ Real.exp (t - t₀) := Real.one_le_exp (sub_nonneg.mpr ht)
    have hnn : 0 ≤ c ^ 2 * Real.exp (2 * t₀) * (Real.exp (t - t₀) - 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg c) (Real.exp_pos (2 * t₀)).le) (sub_nonneg.mpr hexp)
    dsimp [D]
    linarith
  have hD_pos : ∀ t ∈ Set.Ici t₀, 0 < D t := fun t ht ↦ lt_of_lt_of_le zero_lt_one (hD_ge t ht)
  have hξ₂_deriv : ∀ t ∈ Set.Ici t₀,
      HasDerivAt ξ₂ (-(1 / 2 : ℝ) * ξ₂ t * (1 + Real.exp (2 * t) * (ξ₂ t) ^ 2)) t := by
    intro t ht
    have hDp := hD_pos t ht
    have hD_d : HasDerivAt D (c ^ 2 * Real.exp (t + t₀)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s - t₀) - 1) (Real.exp (t - t₀)) t := by
        simpa using ((hasDerivAt_id' t).sub_const t₀).exp.sub_const 1
      have h2 := h1.const_mul (c ^ 2 * Real.exp (2 * t₀))
      convert h2.const_add 1 using 1
      have hexp_add : Real.exp (2 * t₀) * Real.exp (t - t₀) = Real.exp (t + t₀) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hexp_add]
      ring
    have hsqrt_d : HasDerivAt (fun s ↦ Real.sqrt (D s))
        (c ^ 2 * Real.exp (t + t₀) / (2 * Real.sqrt (D t))) t :=
      hD_d.sqrt hDp.ne'
    have hnum_d : HasDerivAt (fun s ↦ c * Real.exp (-(s - t₀) / 2))
        (-(1 / 2 : ℝ) * c * Real.exp (-(t - t₀) / 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s - t₀) / 2) (-(1 / 2 : ℝ)) t := by
        convert (((hasDerivAt_id' t).sub_const t₀).neg).div_const 2 using 1
        ring
      convert h1.exp.const_mul c using 1
      ring
    have hq := hnum_d.div hsqrt_d (Real.sqrt_ne_zero'.mpr hDp)
    convert hq using 1
    have hsq_D : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hDp.le
    have hsqrt_ne : Real.sqrt (D t) ≠ 0 := Real.sqrt_ne_zero'.mpr hDp
    have hD_ne : D t ≠ 0 := hDp.ne'
    have hexp_sq : Real.exp (2 * t) * Real.exp (-(t - t₀) / 2) ^ 2 = Real.exp (t + t₀) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    dsimp [ξ₂]
    rw [div_pow, hsq_D, mul_pow]
    have hterm : Real.exp (2 * t) * (c ^ 2 * Real.exp (-(t - t₀) / 2) ^ 2 / D t) =
        c ^ 2 * Real.exp (t + t₀) / D t := by
      rw [← hexp_sq]
      ring
    rw [hterm]
    field_simp
    rw [hsq_D]
    ring
  have hξ₂_cont : ContinuousOn ξ₂ (Set.Ici t₀) :=
    fun t ht ↦ (hξ₂_deriv t ht).continuousAt.continuousWithinAt
  have hξ₂_meas : AEStronglyMeasurable ξ₂ volume := by
    have h1 : Measurable fun s : ℝ ↦ c * Real.exp (-(s - t₀) / 2) := by fun_prop
    have h2 : Measurable fun s : ℝ ↦ Real.sqrt (D s) := (by fun_prop : Measurable D).sqrt
    exact (h1.div h2).aestronglyMeasurable
  have hξ₁_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt ξ₁ (ξ₂ t) (Set.Ici t₀) t := by
    intro t ht
    have hint : IntervalIntegrable ξ₂ volume t₀ t :=
      (hξ₂_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hcontAt : ContinuousAt ξ₂ t := (hξ₂_deriv t ht).continuousAt
    have hmeas_nhds : StronglyMeasurableAtFilter ξ₂ (𝓝 t) :=
      ⟨Set.univ, Filter.univ_mem, hξ₂_meas.restrict⟩
    have hint_deriv : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, ξ₂ s) (ξ₂ t) (Set.Ici t₀) t := by
      rcases eq_or_lt_of_le ht with rfl | ht_lt
      · have hmeas_gt : StronglyMeasurableAtFilter ξ₂ (𝓝[>] t₀) :=
          hmeas_nhds.filter_mono nhdsWithin_le_nhds
        exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas_gt
          hcontAt.continuousWithinAt
      · exact (intervalIntegral.integral_hasDerivAt_right hint hmeas_nhds
          hcontAt).hasDerivWithinAt
    simpa [ξ₁] using hint_deriv.const_add (x₀ 0)
  have hξ_sol :
      IsTransformedSolution (by decide : 0 < 2) pair.μ π₀ (fun _ _ ↦ 0) t₀ ξ (Set.Ici t₀) := by
    rw [isTransformedSolution_def]
    refine ⟨fun t ht i ↦ ?_, fun t ht ↦ ?_⟩
    · fin_cases i
      exact hξ₁_deriv t ht
    · simp only [mul_zero, zero_add]
      have hξ1 : (fun s ↦ ξ s ⟨2 - 1, by decide⟩) = ξ₂ := by
        ext s
        simp [ξ]
      change HasDerivWithinAt (fun s ↦ ξ s ⟨2 - 1, by decide⟩) (π₀ (ξ t) t) (Set.Ici t₀) t
      rw [hξ1, show π₀ (ξ t) t = π₀ (WithLp.equiv 2 (Fin 2 → ℝ) |>.symm fun i : Fin 2 ↦
        if i.1 = 0 then ξ₁ t else ξ₂ t) t from rfl, hπ₀]
      simpa using (hξ₂_deriv t ht).hasDerivWithinAt
  have hξ₂_abs : ∀ t ∈ Set.Ici t₀, |ξ t 1| ≤ |c| * Real.exp (-(t - t₀) / 2) := by
    intro t ht
    have hsqrt_ge : 1 ≤ Real.sqrt (D t) := by
      simpa using Real.sqrt_le_sqrt (hD_ge t ht)
    change |c * Real.exp (-(t - t₀) / 2) / Real.sqrt (D t)| ≤ |c| * Real.exp (-(t - t₀) / 2)
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.sqrt_pos.mpr (hD_pos t ht))]
    exact div_le_self (by positivity) hsqrt_ge
  have hξ₁_abs : ∀ t ∈ Set.Ici t₀, |ξ t 0 - x₀ 0| ≤ 2 * |c| := by
    intro t ht
    change |(x₀ 0 + ∫ s in t₀..t, ξ₂ s) - x₀ 0| ≤ 2 * |c|
    rw [add_sub_cancel_left]
    have h1 : |∫ s in t₀..t, ξ₂ s| ≤ ∫ s in t₀..t, |ξ₂ s| :=
      intervalIntegral.abs_integral_le_integral_abs ht
    have h2 : ∫ s in t₀..t, |ξ₂ s| ≤ ∫ s in t₀..t, |c| * Real.exp (-(s - t₀) / 2) := by
      refine intervalIntegral.integral_mono_on ht ?_ ?_ (fun s hs ↦ hξ₂_abs s hs.1)
      · exact (hξ₂_cont.abs.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
      · exact Continuous.intervalIntegrable (by fun_prop) t₀ t
    have h3 : ∫ s in t₀..t, |c| * Real.exp (-(s - t₀) / 2) =
        2 * |c| * (1 - Real.exp (-(t - t₀) / 2)) := by
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ -2 * |c| * Real.exp (-(s - t₀) / 2))
        (f' := fun s : ℝ ↦ |c| * Real.exp (-(s - t₀) / 2))
        (fun s _ ↦ by
          have h1 : HasDerivAt (fun u : ℝ ↦ -(u - t₀) / 2) (-(1 / 2 : ℝ)) s := by
            convert (((hasDerivAt_id' s).sub_const t₀).neg).div_const 2 using 1
            ring
          convert h1.exp.const_mul (-2 * |c|) using 1
          ring)
        (Continuous.intervalIntegrable (by fun_prop) t₀ t)
      rw [hint_eq]
      simp only [sub_self, zero_div, neg_zero, Real.exp_zero, mul_one]
      ring
    have hexp_pos : 0 < Real.exp (-(t - t₀) / 2) := Real.exp_pos _
    nlinarith [abs_nonneg c]
  have hx₀_sq : ‖x₀‖ ^ 2 = (x₀ 0) ^ 2 + c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [c]
  have hξ_norm : ∀ t ∈ Set.Ici t₀, ‖ξ t‖ ≤ Real.sqrt 6 * ‖x₀‖ := by
    intro t ht
    have hrhs : Real.sqrt 6 * ‖x₀‖ = Real.sqrt (6 * ‖x₀‖ ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg x₀)]
    rw [← Real.sqrt_sq (norm_nonneg _), hrhs]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx₀_sq]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0_bound : (ξ t 0) ^ 2 ≤ 5 * (x₀ 0) ^ 2 + 5 * c ^ 2 := by
      have ha : |ξ t 0| ≤ |x₀ 0| + 2 * |c| := by
        have htri := abs_add_le (ξ t 0 - x₀ 0) (x₀ 0)
        have h1 := hξ₁_abs t ht
        have hadd : (ξ t 0 - x₀ 0) + x₀ 0 = ξ t 0 := sub_add_cancel _ _
        rw [hadd] at htri
        linarith
      have hsq : (ξ t 0) ^ 2 ≤ (|x₀ 0| + 2 * |c|) ^ 2 := by
        rw [← sq_abs (ξ t 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      have hcross : 2 * |x₀ 0| * (2 * |c|) ≤ 4 * (x₀ 0) ^ 2 + c ^ 2 := by
        nlinarith [sq_nonneg (2 * |x₀ 0| - |c|), sq_abs (x₀ 0), sq_abs c]
      nlinarith [sq_abs (x₀ 0), sq_abs c]
    have h1_bound : (ξ t 1) ^ 2 ≤ c ^ 2 := by
      have ha : |ξ t 1| ≤ |c| := by
        have hexp1 : Real.exp (-(t - t₀) / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [ht.out])
        exact (hξ₂_abs t ht).trans (mul_le_of_le_one_right (abs_nonneg c) hexp1)
      rw [← sq_abs (ξ t 1), ← sq_abs c]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    linarith [h0_bound, h1_bound, sq_nonneg (x₀ 0)]
  have hassoc_norm : ∀ t ∈ Set.Ici t₀,
      ‖associatedState 2 pair.μ t₀ (ξ t) t‖ ≤ Real.sqrt (9 * ‖x₀‖ ^ 2 + 1) := by
    intro t ht
    have hdμ : derivWithin pair.μ (Set.Ici 0) (t - t₀) = Real.exp (-(t - t₀)) := by
      have hd : HasDerivAt pair.μ (Real.exp (-(t - t₀))) (t - t₀) := by
        have hd1 : HasDerivAt (fun s : ℝ ↦ -(s - 0)) (-1) (t - t₀) := by
          convert ((hasDerivAt_id' (t - t₀)).sub_const 0).neg using 1
        have hd2 := (hd1.exp.const_sub 1).const_mul (1 : ℝ)
        convert hd2 using 1
        · ext s; rw [hpair_μ s]; simp
        · simp
      exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) (t - t₀) (sub_nonneg.mpr ht))
    have ha0 : associatedState 2 pair.μ t₀ (ξ t) t 0 = ξ t 0 := by
      rw [associatedState_def]
      simp [Matrix.mulVec, dotProduct, bellTransformMatrix_apply]
    have ha1 : associatedState 2 pair.μ t₀ (ξ t) t 1 = Real.exp (t - t₀) * ξ t 1 := by
      rw [associatedState_def]
      simp only [WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        bellTransformMatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      simp only [Nat.zero_le, le_rfl, ↓reduceIte, zero_add,
        Combinatorics.incompleteBellPoly_succ_zero, Combinatorics.incompleteBellPoly_self,
        zero_mul, pow_one, invDerivCoeff_def, Finset.range_one, Finset.sum_singleton, pow_zero,
        mul_one, invDerivBlockPoly_def, derivWithinSeq_def, iteratedDerivWithin_one, hdμ]
      rw [Real.exp_neg, _root_.inv_inv]
    have h0_bound : (ξ t 0) ^ 2 ≤ 8 * ‖x₀‖ ^ 2 := by
      have ha : |ξ t 0| ≤ |x₀ 0| + 2 * |c| := by
        have htri := abs_add_le (ξ t 0 - x₀ 0) (x₀ 0)
        have h1 := hξ₁_abs t ht
        have hadd : (ξ t 0 - x₀ 0) + x₀ 0 = ξ t 0 := sub_add_cancel _ _
        rw [hadd] at htri
        linarith
      have hsq : (ξ t 0) ^ 2 ≤ (|x₀ 0| + 2 * |c|) ^ 2 := by
        rw [← sq_abs (ξ t 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      have hcross : 2 * |x₀ 0| * (2 * |c|) ≤ 2 * (x₀ 0) ^ 2 + 2 * c ^ 2 := by
        nlinarith [sq_nonneg (|x₀ 0| - |c|), sq_abs (x₀ 0), sq_abs c]
      rw [hx₀_sq]
      nlinarith [sq_abs (x₀ 0), sq_abs c]
    have h1_bound : (Real.exp (t - t₀) * ξ t 1) ^ 2 ≤ c ^ 2 + 1 := by
      have hDp := hD_pos t ht
      have hsq_D : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hDp.le
      have hexp_eq : Real.exp (t - t₀) ^ 2 * Real.exp (-(t - t₀) / 2) ^ 2 = Real.exp (t - t₀) := by
        rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      change (Real.exp (t - t₀) * (c * Real.exp (-(t - t₀) / 2) / Real.sqrt (D t))) ^ 2 ≤ c ^ 2 + 1
      have hnum_eq :
          (Real.exp (t - t₀) * (c * Real.exp (-(t - t₀) / 2) / Real.sqrt (D t))) ^ 2 =
            c ^ 2 * Real.exp (t - t₀) / D t := by
        rw [mul_div_assoc', div_pow, hsq_D]
        have hmul4 :
            (Real.exp (t - t₀) * (c * Real.exp (-(t - t₀) / 2))) ^ 2 =
              c ^ 2 * (Real.exp (t - t₀) ^ 2 * Real.exp (-(t - t₀) / 2) ^ 2) := by
          ring
        rw [hmul4, hexp_eq]
      rw [hnum_eq, div_le_iff₀ hDp]
      have hexp_t₀ : 1 ≤ Real.exp (2 * t₀) := Real.one_le_exp (by linarith)
      have hexp_dt : 1 ≤ Real.exp (t - t₀) := Real.one_le_exp (sub_nonneg.mpr ht)
      have hD_lower : 1 + c ^ 2 * (Real.exp (t - t₀) - 1) ≤ D t := by
        dsimp [D]
        have hnonneg : 0 ≤ c ^ 2 * (Real.exp (t - t₀) - 1) :=
          mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hexp_dt)
        nlinarith
      rcases le_or_gt (c ^ 2) 1 with hc1 | hc1
      · have h1 : c ^ 2 * Real.exp (t - t₀) ≤ 1 + c ^ 2 * (Real.exp (t - t₀) - 1) := by linarith
        have h2 : D t ≤ (c ^ 2 + 1) * D t := by
          nlinarith [sq_nonneg c]
        exact h1.trans (hD_lower.trans h2)
      · have h1 : Real.exp (t - t₀) ≤ 1 + c ^ 2 * (Real.exp (t - t₀) - 1) := by
          nlinarith [sub_nonneg.mpr hexp_dt]
        have h2 : c ^ 2 * Real.exp (t - t₀) ≤ c ^ 2 * D t :=
          mul_le_mul_of_nonneg_left (h1.trans hD_lower) (sq_nonneg c)
        nlinarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ha0, ha1]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hx₀_sq] at h0_bound
    linarith [sq_nonneg (x₀ 0)]
  refine ⟨ξ, ?_, hξ_sol, hξ_norm, hassoc_norm, fun _ _ ↦ rfl⟩
  ext i
  fin_cases i
  · simp [ξ, ξ₁]
  · simp [ξ, ξ₂, D, c]

/-- **Erratum 4b counterexample** (`\label{corollary:1}`, item 1):
for $n = 2$, $T = \{1\}$, exponential time-scale pair $\mu(t) = 1 - e^{-t}$,
$\kappa(s) = -\ln(1 - s)$, unit-gain zero-uncertainty plant $\dot{x}_1 = x_2, \dot{x}_2 = u$
($g(x, t) = 1$, $F = \{0\}$), and smooth feedback
$$\pi_0(\xi, t) = -\frac{1}{2} \xi_2 \big(1 + e^{2t} \xi_2^2\big):$$
1. the transformed infinite-time system `\eqref{eq:th:1-4}` is globally uniformly Lyapunov stable
   (`IsTransformedUniformlyLyapunovStable`, hence also `IsTransformedLyapunovStableAt` at
   $t_0 = 0$);
2. every trajectory $\xi$ of `\eqref{eq:th:1-4}` satisfies the pointwise-in-initial-state bound
   $\|\mathfrak{B}_2[\mu(\Delta t)]\xi(t)\| \le \sigma(\xi(t_0))$ for all $t \ge t_0 \ge 0$ with
   $\sigma(\xi(t_0)) = \sqrt{9 \|\xi(t_0)\|^2 + 1} > 0$;
3. yet the closed-loop prescribed-time system `\eqref{eq:1}` is NOT Lyapunov stable even at
   $t_0 = 0$ (`¬ IsLyapunovStableAt` and `¬ IsTimeScaleUniformlyLyapunovStable`). -/
theorem erratum_corollary3_lyapunov_counterexample :
    let hn : 0 < 2 := by decide
    let sys : NormalFormSystem 2 := {
      f := fun _ _ _ ↦ 0
      g := fun _ _ ↦ 1
      F := fun _ _ _ ↦ {0}
      gain_ne_zero := fun _ _ _ ↦ one_ne_zero
      f_mem_F := fun _ _ _ _ ↦ Set.mem_singleton 0
    }
    let pair := expTimeScalePair 2 1 1 zero_lt_one zero_lt_one
    let π₀ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun ξ t ↦
      -(1 / 2 : ℝ) * ξ 1 * (1 + Real.exp (2 * t) * (ξ 1) ^ 2)
    IsTransformedUniformlyLyapunovStable hn sys (fun _ ↦ pair.μ) π₀ {1} ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ ξ₀ : EuclideanSpace ℝ (Fin 2), ∃ σ > (0 : ℝ),
      ∀ fμ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
        (∀ ξ' t, t ∈ Set.Ici t₀ →
          fμ ξ' t ∈ sys.F (associatedState 2 pair.μ t₀ ξ' t)
            (associatedControl sys.g pair.μ π₀ t₀ ξ' t) (pair.μ (t - t₀) + t₀)) →
        ∀ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
          ξ t₀ = ξ₀ →
          IsTransformedSolution hn pair.μ π₀ fμ t₀ ξ (Set.Ici t₀) →
          ∀ t ∈ Set.Ici t₀, ‖associatedState 2 pair.μ t₀ (ξ t) t‖ ≤ σ) ∧
    ¬ IsLyapunovStableAt hn sys 0 (timeScaleController sys.g (fun _ ↦ pair.κ) π₀ 0) {1} ∧
    ¬ IsTimeScaleUniformlyLyapunovStable hn sys (fun _ ↦ pair.κ) π₀ {1} := by
  intro hn sys pair π₀
  have hpair_μ : ∀ t, pair.μ t = 1 - Real.exp (-t) := fun t ↦ by simp [pair]
  have hπ₀ : ∀ ξ t, π₀ ξ t = -(1 / 2 : ℝ) * ξ 1 * (1 + Real.exp (2 * t) * (ξ 1) ^ 2) :=
    fun _ _ ↦ rfl
  have hfμ_zero : ∀ t₀ : ℝ, ∀ fμ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState 2 pair.μ t₀ ξ' t)
          (associatedControl sys.g pair.μ π₀ t₀ ξ' t) (pair.μ (t - t₀) + t₀)) →
      ∀ ξ' t, t ∈ Set.Ici t₀ → fμ ξ' t = 0 :=
    fun _ _ hfμ ξ' t ht ↦ Set.mem_singleton_iff.mp (hfμ ξ' t ht)
  have hUnif : IsTransformedUniformlyLyapunovStable hn sys (fun _ ↦ pair.μ) π₀ {1} := by
    rw [isTransformedUniformlyLyapunovStable_def]
    intro τ hτ ε hε
    obtain rfl := Set.mem_singleton_iff.mp hτ
    have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨ε / Real.sqrt 6, div_pos hε hs6, fun t₀ ht₀ fμ hfμ ξ hξ_lt hξ t ht ↦ ?_⟩
    obtain ⟨ξ', hξ'0, hξ'_sol, hξ'_norm, _, _⟩ :=
      counterexample_explicit_sol pair hpair_μ π₀ hπ₀ t₀ ht₀ (ξ t₀)
    have hfz := hfμ_zero t₀ fμ hfμ
    have hξ_sol0 : IsTransformedSolution hn pair.μ π₀ (fun _ _ ↦ 0) t₀ ξ (Set.Ici t₀) := by
      rw [isTransformedSolution_def] at hξ ⊢
      exact ⟨hξ.1, fun s hs ↦ by simpa [hfz (ξ s) s hs] using hξ.2 s hs⟩
    have heq := counterexample_ode_unique pair π₀ hπ₀ t₀ (fun _ _ ↦ 0)
      (fun _ _ _ ↦ rfl) ξ ξ' hξ_sol0 hξ'_sol hξ'0.symm t ht
    rw [heq]
    calc
      ‖ξ' t‖ ≤ Real.sqrt 6 * ‖ξ t₀‖ := hξ'_norm t ht
      _ < Real.sqrt 6 * (ε / Real.sqrt 6) := mul_lt_mul_of_pos_left hξ_lt hs6
      _ = ε := mul_div_cancel₀ ε hs6.ne'
  have hBdd : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ ξ₀ : EuclideanSpace ℝ (Fin 2), ∃ σ > (0 : ℝ),
      ∀ fμ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
        (∀ ξ' t, t ∈ Set.Ici t₀ →
          fμ ξ' t ∈ sys.F (associatedState 2 pair.μ t₀ ξ' t)
            (associatedControl sys.g pair.μ π₀ t₀ ξ' t) (pair.μ (t - t₀) + t₀)) →
        ∀ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
          ξ t₀ = ξ₀ →
          IsTransformedSolution hn pair.μ π₀ fμ t₀ ξ (Set.Ici t₀) →
          ∀ t ∈ Set.Ici t₀, ‖associatedState 2 pair.μ t₀ (ξ t) t‖ ≤ σ := by
    intro t₀ ht₀ ξ₀
    obtain ⟨ξ', hξ'0, hξ'_sol, _, hassoc_norm, _⟩ :=
      counterexample_explicit_sol pair hpair_μ π₀ hπ₀ t₀ ht₀ ξ₀
    refine ⟨Real.sqrt (9 * ‖ξ₀‖ ^ 2 + 1), Real.sqrt_pos.mpr (by positivity),
      fun fμ hfμ ξ hξ0 hξ t ht ↦ ?_⟩
    have hfz := hfμ_zero t₀ fμ hfμ
    have hξ_sol0 : IsTransformedSolution hn pair.μ π₀ (fun _ _ ↦ 0) t₀ ξ (Set.Ici t₀) := by
      rw [isTransformedSolution_def] at hξ ⊢
      exact ⟨hξ.1, fun s hs ↦ by simpa [hfz (ξ s) s hs] using hξ.2 s hs⟩
    have heq := counterexample_ode_unique pair π₀ hπ₀ t₀ (fun _ _ ↦ 0)
      (fun _ _ _ ↦ rfl) ξ ξ' hξ_sol0 hξ'_sol (hξ0.trans hξ'0.symm) t ht
    rw [heq]
    exact hassoc_norm t ht
  have hNotAt0 :
      ¬ IsLyapunovStableAt hn sys 0 (timeScaleController sys.g (fun _ ↦ pair.κ) π₀ 0) {1} := by
    intro hStab
    rw [isLyapunovStableAt_def] at hStab
    obtain ⟨δ, hδ_pos, hxStab⟩ := hStab 1 (Set.mem_singleton 1) (1 / 2) (by norm_num)
    set r : ℝ := min (δ / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
    have hr_le : r ≤ 1 / 2 := min_le_right _ _
    have hr_lt : r < δ := (min_le_left _ _).trans_lt (by linarith)
    let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i : Fin 2 ↦
      if i.1 = 0 then 0 else r
    have hx₀_norm : ‖x₀‖ = r := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [x₀, Real.sqrt_sq hr_pos.le]
    obtain ⟨ξ, hξ0, hξ_sol, _, _, hξ2_eq⟩ :=
      counterexample_explicit_sol pair hpair_μ π₀ hπ₀ 0 le_rfl x₀
    have hfμ0 : ∀ ξ' t, t ∈ Set.Ici (0 : ℝ) →
        (0 : ℝ) ∈ sys.F (associatedState 2 pair.μ 0 ξ' t)
          (associatedControl sys.g pair.μ π₀ 0 ξ' t) (pair.μ (t - 0) + 0) :=
      fun _ _ _ ↦ Set.mem_singleton 0
    obtain ⟨f', hf', x, hx0_eq, hx_sol, hstate, _⟩ :=
      exists_normalFormSolution_of_transformedSolution hn sys 0 le_rfl pair π₀
        (fun _ _ ↦ 0) hfμ0 ξ hξ_sol
    have hx0' : x 0 = x₀ := by
      rw [hx0_eq, hξ0]
      have hdμ0 : derivWithin pair.μ (Set.Ici 0) (0 - 0) = 1 := by
        have hd : HasDerivAt pair.μ (Real.exp (-0)) 0 := by
          have hd1 : HasDerivAt (fun s : ℝ ↦ -(s - 0)) (-1) 0 := by
            convert ((hasDerivAt_id' (0 : ℝ)).sub_const 0).neg using 1
          have hd2 := (hd1.exp.const_sub 1).const_mul (1 : ℝ)
          convert hd2 using 1
          · ext s; simp only [hpair_μ s]; ring_nf
          · simp
        simpa using hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) 0 self_mem_Ici)
      ext i
      fin_cases i
      · rw [associatedState_def]
        simp [Matrix.mulVec, dotProduct, bellTransformMatrix_apply]
      · rw [associatedState_def]
        simp only [WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          bellTransformMatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
        simp only [Nat.zero_le, le_rfl, ↓reduceIte, zero_add,
          Combinatorics.incompleteBellPoly_succ_zero, Combinatorics.incompleteBellPoly_self,
          zero_mul, pow_one, invDerivCoeff_def, Finset.range_one, Finset.sum_singleton, pow_zero,
          mul_one, invDerivBlockPoly_def, derivWithinSeq_def, iteratedDerivWithin_one, hdμ0,
          _root_.inv_one, one_mul]
        rfl
    set tStar : ℝ := 2 * Real.log (1 / r)
    have htStar_nn : 0 ≤ tStar := by
      have h1r : 1 ≤ 1 / r := (one_le_div hr_pos).mpr (by linarith)
      exact mul_nonneg (by norm_num) (Real.log_nonneg h1r)
    set sStar : ℝ := shiftedForward pair.μ 0 tStar
    have hsStar_mem : sStar ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      shiftedForward_mapsTo pair.isClassM_μ 0 htStar_nn
    have hx0_lt : ‖x 0‖ < δ := by rwa [hx0', hx₀_norm]
    have hxb := hxStab f' hf' x hx0_lt hx_sol sStar hsStar_mem
    have hdμ_star : derivWithin pair.μ (Set.Ici 0) (tStar - 0) = Real.exp (-tStar) := by
      have hd : HasDerivAt pair.μ (Real.exp (-tStar)) tStar := by
        have hd1 : HasDerivAt (fun s : ℝ ↦ -(s - 0)) (-1) tStar := by
          convert ((hasDerivAt_id' tStar).sub_const 0).neg using 1
        have hd2 := (hd1.exp.const_sub 1).const_mul (1 : ℝ)
        convert hd2 using 1
        · ext s; simp only [hpair_μ s]; ring_nf
        · simp
      simpa using hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) tStar htStar_nn)
    have hx_star1 : x sStar 1 = Real.exp tStar * ξ tStar 1 := by
      rw [hstate tStar htStar_nn, associatedState_def]
      simp only [WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        bellTransformMatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      simp only [Nat.zero_le, le_rfl, ↓reduceIte, zero_add,
        Combinatorics.incompleteBellPoly_succ_zero, Combinatorics.incompleteBellPoly_self,
        zero_mul, pow_one, invDerivCoeff_def, Finset.range_one, Finset.sum_singleton, pow_zero,
        mul_one, invDerivBlockPoly_def, derivWithinSeq_def, iteratedDerivWithin_one, hdμ_star]
      rw [Real.exp_neg, _root_.inv_inv]
    have hexp_star : Real.exp tStar = 1 / r ^ 2 := by
      dsimp [tStar]
      rw [show (2 : ℝ) * Real.log (1 / r) = Real.log ((1 / r) ^ 2) by
        rw [Real.log_pow]; ring]
      rw [Real.exp_log (by positivity), one_div, inv_pow, one_div]
    have hexp_half : Real.exp (-(tStar - 0) / 2) = r := by
      dsimp [tStar]
      rw [show -(2 * Real.log (1 / r) - 0) / 2 = Real.log r by
        rw [one_div, Real.log_inv]; ring]
      exact Real.exp_log hr_pos
    have hdenom_eq : 1 + (x₀ 1) ^ 2 * Real.exp (2 * 0) * (Real.exp (tStar - 0) - 1) =
        2 - r ^ 2 := by
      have hx01 : x₀ 1 = r := by simp [x₀]
      rw [hx01, mul_zero, Real.exp_zero, mul_one, sub_zero, hexp_star]
      have hr0 : r ≠ 0 := hr_pos.ne'
      field_simp
      ring
    have hx_val : x sStar 1 = 1 / Real.sqrt (2 - r ^ 2) := by
      rw [hx_star1, hξ2_eq tStar htStar_nn, hexp_star, hexp_half, hdenom_eq]
      have hx01 : x₀ 1 = r := by simp [x₀]
      rw [hx01]
      have hr0 : r ≠ 0 := hr_pos.ne'
      field_simp
    have hhalf_lt : (1 / 2 : ℝ) < x sStar 1 := by
      rw [hx_val]
      have hpos : 0 < 2 - r ^ 2 := by nlinarith
      have hlt4 : 2 - r ^ 2 < 4 := by nlinarith
      have h4eq : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt_lt : Real.sqrt (2 - r ^ 2) < 2 := by
        calc
          Real.sqrt (2 - r ^ 2) < Real.sqrt 4 := Real.sqrt_lt_sqrt hpos.le hlt4
          _ = 2 := h4eq
      exact (one_div_lt_one_div (by norm_num) (Real.sqrt_pos.mpr hpos)).mpr hsqrt_lt
    have hnorm_ge : x sStar 1 ≤ ‖x sStar‖ := by
      have hle := PiLp.norm_apply_le (x sStar) (1 : Fin 2)
      exact (le_abs_self _).trans (by simpa using hle)
    linarith
  have hNotUnif :
      ¬ IsTimeScaleUniformlyLyapunovStable hn sys (fun _ ↦ pair.κ) π₀ {1} := by
    intro hU
    apply hNotAt0
    rw [isTimeScaleUniformlyLyapunovStable_def] at hU
    rw [isLyapunovStableAt_def]
    intro τ hτ ε hε
    obtain ⟨δ, hδ_pos, hxU⟩ := hU τ hτ ε hε
    exact ⟨δ, hδ_pos, fun f' hf' x hx_lt hx_sol t ht ↦
      hxU 0 le_rfl f' hf' x hx_lt hx_sol t ht⟩
  exact ⟨hUnif, hBdd, hNotAt0, hNotUnif⟩

end Corollary3StabilityErrata

end Papers.arxiv_2112_08496

end
