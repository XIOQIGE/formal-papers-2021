module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, Yu. Petrova, N.
   Rastegaev, "Impact of dissipation ratio on vanishing viscosity solutions of the Riemann
   problem for chemical flooding model", arXiv:2111.15001, https://arxiv.org/abs/2111.15001,
   DOI: https://doi.org/10.1142/S0219891623500121. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15001.TrajectoryFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concentration Parameterization, Orbit Representation, and Slope Monotonicity

Formalizes parts B, D, and E of Proposition 1 (`\label{prop1}` in `04-Dyn-system.tex` §4.3)
together with `Remark \label{remark_difference_between_systems}` (`06-Appendix.tex`):

1. **Scaled concentration time `cTimeScaled` & graph representation `orbitS`**: every orbit in
   `Ω = (0, 1) × (c⁺, c⁻)` has strictly decreasing `c(ξ)` spanning `(c⁺, c⁻)` and therefore
   parameterizes globally as a `C¹` graph `c ↦ orbitS ... s₀ c₀ c`, continuous jointly in
   `(κ, v, s₀, c₀, c)` and strictly monotone in initial saturation `s₀` (non-intersection).
2. **Slope formula `sSlope` & monotonicity (`\label{prop1}` E)**: differentiates `c ↦ orbitS ...
c` via
   `HasDerivAt.of_local_left_inverse` to obtain `\eqref{eq:s_c_derivative}` for both `.nonEq` and
   `.diff`, and proves strict increase of positive slopes with respect to both `κ` and `v`.

## Main declarations

* `Papers.arxiv_2111_15001.cTimeScaled`, `orbitS`, `traj_cTimeScaled_snd`, `orbitS_semigroup`:
  scaled concentration time and graph representation of trajectories.
* `Papers.arxiv_2111_15001.continuousOn_cTimeScaled`, `continuousOn_orbitS`: joint parameter
  continuity of `cTimeScaled` and `orbitS`.
* `Papers.arxiv_2111_15001.orbitS_strictMono_init`: non-intersection / strict order preservation
  of trajectories (Proposition 1 B).
* `Papers.arxiv_2111_15001.sSlope`, `hasDerivAt_orbitS_of_mem_Icc`, `prop1_E`,
  `remark_difference_between_systems`: explicit derivative `s'(c)` and strict monotonicity in
  `(κ, v)` (Proposition 1 D–E).

## Source correspondence

* `04-Dyn-system.tex` §4.3 (`\label{prop1}` parts B, D, E).
* `05-Proof.tex` (`\eqref{eq:s_c_derivative}`).
* `06-Appendix.tex` (`\label{ap:A}` parts B, D, E; `\label{remark_difference_between_systems}`).

## Formalization Notes

None in Proposition 1 B, D, E.
-/

open Filter Metric Set Topology

noncomputable section

namespace Papers.arxiv_2111_15001

section ConcentrationTimeAndOrbits

public section

/-- Scaled ODE time `cTimeScaled` at which `traj ... (s₀, c₀) ξ` hits concentration `c`. -/
@[expose] def cTimeScaled (sys : SystemKind) (a : ℝ → ℝ) (ha : AdsorptionAssumptions a)
    (cMinus cPlus κ v c₀ c : ℝ) : ℝ :=
  (κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v)⁻¹ *
    cTime a ha cMinus cPlus c₀ c

theorem cTimeScaled_def (sys : SystemKind) (a : ℝ → ℝ) (ha : AdsorptionAssumptions a)
    (cMinus cPlus κ v c₀ c : ℝ) :
    cTimeScaled sys a ha cMinus cPlus κ v c₀ c =
      (κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v)⁻¹ *
        cTime a ha cMinus cPlus c₀ c := rfl

/-- Orbit graph `c ↦ orbitS ... s₀ c₀ c`: saturation `s` on the trajectory through `(s₀, c₀)`
when the concentration coordinate equals `c`. -/
@[expose] def orbitS (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus κ v s₀ c₀ c : ℝ) : ℝ :=
  (traj sys hf ha hA cMinus cPlus κ v (s₀, c₀)
    (cTimeScaled sys a ha cMinus cPlus κ v c₀ c)).1

theorem orbitS_def (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus κ v s₀ c₀ c : ℝ) :
    orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c =
      (traj sys hf ha hA cMinus cPlus κ v (s₀, c₀)
        (cTimeScaled sys a ha cMinus cPlus κ v c₀ c)).1 := rfl

private lemma alpha_pos (sys : SystemKind) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv : 0 < v) :
    0 < κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  exact mul_pos (inv_pos.mpr hκ) (cFactor_pos sys hd1 hv)

theorem traj_snd_strictAnti (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv : 0 < v) {p₀ : ℝ × ℝ} (hp₀ : p₀.2 ∈ Ioo cPlus cMinus) :
    StrictAnti (fun ξ ↦ (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).2) := by
  have hcPM : cPlus < cMinus := hp₀.1.trans hp₀.2
  have hα : 0 < κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v :=
    alpha_pos sys ha hcP0 hcPM hcM1 hκ hv
  have hanti := cFlow_strictAnti ha hcP0 hcM1 hp₀
  intro ξ₁ ξ₂ hlt
  dsimp only
  rw [traj_snd_eq_cFlow, traj_snd_eq_cFlow]
  exact hanti (mul_lt_mul_of_pos_left hlt hα)

theorem traj_snd_mem_Ioo (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (κ v : ℝ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀.2 ∈ Ioo cPlus cMinus) (ξ : ℝ) :
    (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).2 ∈ Ioo cPlus cMinus := by
  rw [traj_snd_eq_cFlow]
  exact cFlow_mem_Ioo ha hcP0 hcM1 hp₀ _

theorem traj_snd_tendsto_atTop (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    {p₀ : ℝ × ℝ} (hp₀ : p₀.2 ∈ Ioo cPlus cMinus) :
    Tendsto (fun ξ ↦ (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).2) atTop (𝓝 cPlus) := by
  have hcPM : cPlus < cMinus := hp₀.1.trans hp₀.2
  have hα := alpha_pos sys ha hcP0 hcPM hcM1 hκ hv
  have hlim : Tendsto (fun ξ ↦ cFlow a ha cMinus cPlus p₀.2
      (κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v * ξ)) atTop (𝓝 cPlus) :=
    (cFlow_tendsto_atTop ha hcP0 hcM1 hp₀).comp (tendsto_id.const_mul_atTop hα)
  exact hlim.congr fun ξ ↦ (traj_snd_eq_cFlow sys hf ha hA cMinus cPlus κ v p₀ ξ).symm

theorem traj_snd_tendsto_atBot (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    {p₀ : ℝ × ℝ} (hp₀ : p₀.2 ∈ Ioo cPlus cMinus) :
    Tendsto (fun ξ ↦ (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).2) atBot (𝓝 cMinus) := by
  have hcPM : cPlus < cMinus := hp₀.1.trans hp₀.2
  have hα := alpha_pos sys ha hcP0 hcPM hcM1 hκ hv
  have hlim : Tendsto (fun ξ ↦ cFlow a ha cMinus cPlus p₀.2
      (κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v * ξ)) atBot (𝓝 cMinus) :=
    (cFlow_tendsto_atBot ha hcP0 hcM1 hp₀).comp (tendsto_id.const_mul_atBot hα)
  exact hlim.congr fun ξ ↦ (traj_snd_eq_cFlow sys hf ha hA cMinus cPlus κ v p₀ ξ).symm

theorem traj_cTimeScaled_snd (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (s₀ : ℝ) {c₀ c : ℝ} (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc : c ∈ Ioo cPlus cMinus) :
    (traj sys hf ha hA cMinus cPlus κ v (s₀, c₀)
      (cTimeScaled sys a ha cMinus cPlus κ v c₀ c)).2 = c := by
  have hcPM : cPlus < cMinus := hc₀.1.trans hc₀.2
  have hα := alpha_pos sys ha hcP0 hcPM hcM1 hκ hv
  rw [traj_snd_eq_cFlow, cTimeScaled_def]
  dsimp only
  rw [mul_inv_cancel_left₀ hα.ne', (cTime_spec ha hcP0 hcM1 hc₀ hc).1]

theorem traj_snd_eq_iff (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    {p₀ : ℝ × ℝ} (hp₀ : p₀.2 ∈ Ioo cPlus cMinus) {c : ℝ} (hc : c ∈ Ioo cPlus cMinus) (ξ : ℝ) :
    (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).2 = c ↔
      ξ = cTimeScaled sys a ha cMinus cPlus κ v p₀.2 c := by
  have hcPM : cPlus < cMinus := hp₀.1.trans hp₀.2
  have hα := alpha_pos sys ha hcP0 hcPM hcM1 hκ hv
  rw [traj_snd_eq_cFlow, (cTime_spec ha hcP0 hcM1 hp₀ hc).2, cTimeScaled_def,
    eq_inv_mul_iff_mul_eq₀ hα.ne']

theorem orbitS_self (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (κ v s₀ : ℝ)
    {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c₀ = s₀ := by
  rw [orbitS_def, cTimeScaled_def, cTime_self ha hcP0 hcM1 hc₀, mul_zero, traj_zero]

theorem orbitS_semigroup (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (s₀ : ℝ) {c₀ c₁ c₂ : ℝ}
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc₁ : c₁ ∈ Ioo cPlus cMinus) (hc₂ : c₂ ∈ Ioo cPlus cMinus) :
    orbitS sys hf ha hA cMinus cPlus κ v
        (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c₁) c₁ c₂ =
      orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c₂ := by
  have hpt : traj sys hf ha hA cMinus cPlus κ v (s₀, c₀)
      (cTimeScaled sys a ha cMinus cPlus κ v c₀ c₁) =
      (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c₁, c₁) :=
    Prod.ext rfl (traj_cTimeScaled_snd sys hf ha hA hcP0 hcM1 hκ hv s₀ hc₀ hc₁)
  have hsum : cTimeScaled sys a ha cMinus cPlus κ v c₀ c₁ +
      cTimeScaled sys a ha cMinus cPlus κ v c₁ c₂ =
      cTimeScaled sys a ha cMinus cPlus κ v c₀ c₂ := by
    simp only [cTimeScaled_def, ← mul_add, cTime_add ha hcP0 hcM1 hc₀ hc₁ hc₂]
  rw [orbitS_def, ← hpt, ← traj_add, hsum, orbitS_def]

theorem orbitS_eq_of_traj (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    {p₀ : ℝ × ℝ} (hp₀ : p₀.2 ∈ Ioo cPlus cMinus) {c : ℝ} (hc : c ∈ Ioo cPlus cMinus)
    {ξ : ℝ} (hξ : (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).2 = c) :
    (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).1 =
      orbitS sys hf ha hA cMinus cPlus κ v p₀.1 p₀.2 c := by
  have hτ := (traj_snd_eq_iff sys hf ha hA hcP0 hcM1 hκ hv hp₀ hc ξ).mp hξ
  rw [orbitS_def, ← hτ, Prod.mk.eta]

theorem continuousOn_cTimeScaled (sys : SystemKind) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) :
    ContinuousOn
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ cTimeScaled sys a ha cMinus cPlus q.1.1 q.1.2 q.2.1 q.2.2)
      ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioo cPlus cMinus ×ˢ Ioo cPlus cMinus)) := by
  have hd1 : 0 < adsorptionChordSlope a cMinus cPlus :=
    (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcFactor : ContinuousOn
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (q.1.1⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) q.1.2)⁻¹)
      ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioo cPlus cMinus ×ˢ Ioo cPlus cMinus)) := by
    refine ContinuousOn.inv₀ (ContinuousOn.mul
      (ContinuousOn.inv₀ (continuous_fst.comp continuous_fst).continuousOn
        fun q hq ↦ ne_of_gt (by change 0 < q.1.1; exact hq.1.1)) ?_)
      fun q hq ↦ ne_of_gt (alpha_pos sys ha hcP0 hcPM hcM1 hq.1.1 hq.1.2)
    cases sys with
    | nonEq =>
        simp only [cFactor_nonEq]
        exact ContinuousOn.inv₀
          ((continuous_snd.comp continuous_fst).continuousOn.mul continuousOn_const)
          fun q hq ↦ mul_ne_zero (ne_of_gt (by change 0 < q.1.2; exact hq.1.2)) hd1.ne'
    | diff =>
        simp only [cFactor_diff]
        exact (continuous_snd.comp continuous_fst).continuousOn
  have hcT : ContinuousOn
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ cTime a ha cMinus cPlus q.2.1 q.2.2)
      ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioo cPlus cMinus ×ˢ Ioo cPlus cMinus)) :=
    (continuousOn_cTime ha hcP0 hcM1).comp continuous_snd.continuousOn fun q hq ↦ hq.2
  simp only [cTimeScaled_def]
  exact hcFactor.mul hcT

theorem continuousOn_orbitS (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) :
    ContinuousOn
      (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
        orbitS sys hf ha hA cMinus cPlus q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (univ ×ˢ (Ioo cPlus cMinus ×ˢ Ioo cPlus cMinus))) := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (univ ×ˢ (Ioo cPlus cMinus ×ˢ Ioo cPlus cMinus))
  have hτ : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      cTimeScaled sys a ha cMinus cPlus q.1.1 q.1.2 q.2.2.1 q.2.2.2) S :=
    (continuousOn_cTimeScaled sys ha hcP0 hcPM hcM1).comp
      (continuous_fst.continuousOn.prodMk (continuous_snd.comp continuous_snd).continuousOn)
      fun q hq ↦ ⟨hq.1, hq.2.2⟩
  have harg : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      ((q.1.1, q.1.2), ((q.2.1, q.2.2.1),
        cTimeScaled sys a ha cMinus cPlus q.1.1 q.1.2 q.2.2.1 q.2.2.2))) S :=
    continuous_fst.continuousOn.prodMk
      (((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn.prodMk hτ)
  have htraj := (continuousOn_traj sys hf ha hA cMinus cPlus).comp harg
    fun q hq ↦ ⟨hq.1, trivial, trivial⟩
  exact continuous_fst.comp_continuousOn htraj

/-- **Proposition 1 B**: orbits in `Ω` do not intersect; strictly larger initial saturation at `c₀`
yields strictly larger saturation at every `c ∈ (c⁺, c⁻)`. -/
theorem orbitS_strictMono_init (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ)
    {s₁ s₂ : ℝ} (hs : s₁ < s₂) (c₀ c : ℝ) :
    orbitS sys hf ha hA cMinus cPlus κ v s₁ c₀ c <
      orbitS sys hf ha hA cMinus cPlus κ v s₂ c₀ c := by
  by_contra hle
  push Not at hle
  set ξ := cTimeScaled sys a ha cMinus cPlus κ v c₀ c
  let g : ℝ → ℝ := fun t ↦
    (traj sys hf ha hA cMinus cPlus κ v (s₂, c₀) t).1 -
      (traj sys hf ha hA cMinus cPlus κ v (s₁, c₀) t).1
  have hg_cont : Continuous g :=
    (continuous_fst.comp ((continuous_traj_arg sys hf ha hA cMinus cPlus κ v).comp
      (continuous_const.prodMk continuous_id))).sub
      (continuous_fst.comp ((continuous_traj_arg sys hf ha hA cMinus cPlus κ v).comp
        (continuous_const.prodMk continuous_id)))
  have hg0 : 0 < g 0 := by simp [g, hs]
  have hgξ : g ξ ≤ 0 := by simpa [g, orbitS_def, ξ] using hle
  have hconn : IsConnected (Icc (min ξ 0) (max ξ 0)) := isConnected_Icc min_le_max
  obtain ⟨t₁, _, ht₁⟩ := (hconn.image g hg_cont.continuousOn).Icc_subset
    (mem_image_of_mem g (by cases le_total ξ 0 <;> simp [*]))
    (mem_image_of_mem g (by cases le_total ξ 0 <;> simp [*])) ⟨hgξ, hg0.le⟩
  have hfst : (traj sys hf ha hA cMinus cPlus κ v (s₁, c₀) t₁).1 =
      (traj sys hf ha hA cMinus cPlus κ v (s₂, c₀) t₁).1 := by
    dsimp only [g] at ht₁; linarith
  have hsnd : (traj sys hf ha hA cMinus cPlus κ v (s₁, c₀) t₁).2 =
      (traj sys hf ha hA cMinus cPlus κ v (s₂, c₀) t₁).2 := by
    rw [traj_snd_eq_cFlow, traj_snd_eq_cFlow]
  have hpair : traj sys hf ha hA cMinus cPlus κ v (s₁, c₀) t₁ =
      traj sys hf ha hA cMinus cPlus κ v (s₂, c₀) t₁ := Prod.ext hfst hsnd
  have hback : (s₁, c₀) = (s₂, c₀) := by
    calc (s₁, c₀) = traj sys hf ha hA cMinus cPlus κ v
          (traj sys hf ha hA cMinus cPlus κ v (s₁, c₀) t₁) (-t₁) := by
          rw [← traj_add, add_neg_cancel, traj_zero]
      _ = traj sys hf ha hA cMinus cPlus κ v
          (traj sys hf ha hA cMinus cPlus κ v (s₂, c₀) t₁) (-t₁) := by rw [hpair]
      _ = (s₂, c₀) := by rw [← traj_add, add_neg_cancel, traj_zero]
  exact hs.ne (congrArg Prod.fst hback)

end

end ConcentrationTimeAndOrbits

/-! ### 2. Slope Formula `\eqref{eq:s_c_derivative}` and Proposition 1 E -/

section SlopeAndProp1E

public section

/-- Orbital slope `s_ξ / c_ξ` from `\eqref{eq:s_c_derivative}` on `(0, 1) × (c⁺, c⁻)`
for both `.nonEq` and `.diff`. -/
@[expose] def sSlope (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v : ℝ) (p : ℝ × ℝ) : ℝ :=
  let d₁ := adsorptionChordSlope a cMinus cPlus
  let d₂ := adsorptionIntercept a cMinus cPlus
  κ * ((f p - v * (p.1 + d₁)) / (A p * cFactor sys d₁ v * (d₁ * p.2 - d₂ - a p.2)))

theorem sSlope_def (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v : ℝ) (p : ℝ × ℝ) :
    sSlope sys f a A cMinus cPlus κ v p =
      κ * ((f p - v * (p.1 + adsorptionChordSlope a cMinus cPlus)) /
        (A p * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
          (adsorptionChordSlope a cMinus cPlus * p.2 -
            adsorptionIntercept a cMinus cPlus - a p.2))) := rfl

theorem sSlope_pos_iff (sys : SystemKind) {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv : 0 < v) {p : ℝ × ℝ} (hp1 : p.1 ∈ Icc (0 : ℝ) 1)
    (hp2 : p.2 ∈ Ioo cPlus cMinus) :
    0 < sSlope sys f a A cMinus cPlus κ v p ↔
      f p < v * (p.1 + adsorptionChordSlope a cMinus cPlus) := by
  obtain ⟨hd1, hchord, _⟩ := adsorption_chord_inequalities ha hcP0 hcPM hcM1
  have hAp : 0 < A p := hA.2 p ⟨hp1, ⟨hcP0.trans hp2.1.le, hp2.2.le.trans hcM1⟩⟩
  have hcf := cFactor_pos sys hd1 hv
  have hden_neg : A p * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
      (adsorptionChordSlope a cMinus cPlus * p.2 -
        adsorptionIntercept a cMinus cPlus - a p.2) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hAp hcf) (hchord p.2 hp2)
  rw [sSlope_def, mul_pos_iff_of_pos_left hκ, div_pos_iff]
  constructor
  · rintro (⟨_, hpos⟩ | ⟨hneg, _⟩)
    · exact absurd hpos hden_neg.not_gt
    · linarith
  · intro hlt
    exact Or.inr ⟨sub_neg.mpr hlt, hden_neg⟩

theorem sSlope_neg_iff (sys : SystemKind) {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv : 0 < v) {p : ℝ × ℝ} (hp1 : p.1 ∈ Icc (0 : ℝ) 1)
    (hp2 : p.2 ∈ Ioo cPlus cMinus) :
    sSlope sys f a A cMinus cPlus κ v p < 0 ↔
      v * (p.1 + adsorptionChordSlope a cMinus cPlus) < f p := by
  obtain ⟨hd1, hchord, _⟩ := adsorption_chord_inequalities ha hcP0 hcPM hcM1
  have hAp : 0 < A p := hA.2 p ⟨hp1, ⟨hcP0.trans hp2.1.le, hp2.2.le.trans hcM1⟩⟩
  have hcf := cFactor_pos sys hd1 hv
  have hden_neg : A p * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
      (adsorptionChordSlope a cMinus cPlus * p.2 -
        adsorptionIntercept a cMinus cPlus - a p.2) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hAp hcf) (hchord p.2 hp2)
  rw [sSlope_def, mul_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · rw [div_neg_iff] at hneg
      rcases hneg with ⟨hpos, _⟩ | ⟨_, hden⟩
      · linarith
      · exact absurd hden hden_neg.not_gt
    · linarith
  · intro hlt
    exact Or.inl ⟨hκ, div_neg_of_pos_of_neg (sub_pos.mpr hlt) hden_neg⟩

theorem hasDerivAt_cTimeScaled (sys : SystemKind) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv : 0 < v) {c₀ c : ℝ} (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc : c ∈ Ioo cPlus cMinus) :
    HasDerivAt (fun x ↦ cTimeScaled sys a ha cMinus cPlus κ v c₀ x)
      ((κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
        (adsorptionChordSlope a cMinus cPlus * c -
          adsorptionIntercept a cMinus cPlus - a c))⁻¹) c := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set d₂ := adsorptionIntercept a cMinus cPlus
  set α := κ⁻¹ * cFactor sys d₁ v
  have hα := alpha_pos sys ha hcP0 hcPM hcM1 hκ hv
  let τfun : ℝ → ℝ := fun x ↦ cTimeScaled sys a ha cMinus cPlus κ v c₀ x
  let φ : ℝ → ℝ := fun τ ↦ cFlow a ha cMinus cPlus c₀ (α * τ)
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (α * extCField a cMinus cPlus (φ τ)) τ := fun τ ↦ by
    simpa [φ, Function.comp_def, smul_eq_mul, mul_comm] using
      (hasDerivAt_cFlow a ha cMinus cPlus c₀ (α * τ)).scomp τ ((hasDerivAt_id τ).const_mul α)
  have hφτ : φ (τfun c) = c := by
    simp only [φ, τfun, cTimeScaled_def, d₁, α]
    rw [mul_inv_cancel_left₀ hα.ne', (cTime_spec ha hcP0 hcM1 hc₀ hc).1]
  have hchord_neg := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).2.1 c hc
  have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hc.1.le, hc.2.le.trans hcM1⟩
  have hderiv_val : α * extCField a cMinus cPlus (φ (τfun c)) = α * (d₁ * c - d₂ - a c) := by
    rw [hφτ, extCField_eq_on hc_Icc]
  have hderiv_ne : α * (d₁ * c - d₂ - a c) ≠ 0 := mul_ne_zero hα.ne' hchord_neg.ne
  have hcont_c : ContinuousAt τfun c := by
    have hcontOn : ContinuousOn τfun (Ioo cPlus cMinus) := by
      have hpair : ContinuousOn (fun x ↦ ((κ, v), (c₀, x))) (Ioo cPlus cMinus) :=
        continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)
      exact (continuousOn_cTimeScaled sys ha hcP0 hcPM hcM1).comp hpair
        fun x hx ↦ ⟨⟨hκ, hv⟩, ⟨hc₀, hx⟩⟩
    exact (hcontOn.continuousWithinAt hc).continuousAt (isOpen_Ioo.mem_nhds hc)
  have hinv_ev : ∀ᶠ y in 𝓝 c, φ (τfun y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with y hy
    simp only [φ, τfun, cTimeScaled_def, d₁, α]
    rw [mul_inv_cancel_left₀ hα.ne', (cTime_spec ha hcP0 hcM1 hc₀ hy).1]
  have hspec := (hφ_deriv (τfun c))
  rw [hderiv_val] at hspec
  exact hspec.of_local_left_inverse hcont_c hderiv_ne hinv_ev

/-- **Proposition 1 D**: along any orbit segment inside `[0, 1] × (c⁺, c⁻)`, `c ↦ orbitS ... c`
is differentiable with derivative equal to `sSlope` (`\eqref{eq:s_c_derivative}`). -/
theorem hasDerivAt_orbitS_of_mem_Icc (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv : 0 < v) (s₀ : ℝ) {c₀ c : ℝ}
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc : c ∈ Ioo cPlus cMinus)
    (hs_mem : orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ x)
      (sSlope sys f a A cMinus cPlus κ v (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c, c)) c := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set d₂ := adsorptionIntercept a cMinus cPlus
  set τ₀ := cTimeScaled sys a ha cMinus cPlus κ v c₀ c
  have hτ_deriv := hasDerivAt_cTimeScaled sys ha hcP0 hcPM hcM1 hκ hv hc₀ hc
  have htraj_fst : HasDerivAt (fun τ ↦ (traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) τ).1)
      ((extVectorField sys f a A hA cMinus cPlus κ v
        (traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) τ₀)).1) τ₀ := by
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ₀
      (hasDerivAt_traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) τ₀)
    convert hcomp <;> rfl
  have hcomp := htraj_fst.scomp c hτ_deriv
  have hpt : traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) τ₀ =
      (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c, c) :=
    Prod.ext rfl (traj_cTimeScaled_snd sys hf ha hA hcP0 hcM1 hκ hv s₀ hc₀ hc)
  have hpt_mem : (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c, c) ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hs_mem, hcP0.trans hc.1.le, hc.2.le.trans hcM1⟩
  have hext : (extVectorField sys f a A hA cMinus cPlus κ v
      (traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) τ₀)).1 =
      (f (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c, c) -
        v * (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c + d₁)) /
        A (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c, c) := by
    rw [hpt, extVectorField_eq_systemField_of_mem sys f a hA cMinus cPlus κ v hpt_mem,
      systemField_def]
  rw [hext] at hcomp
  refine hcomp.congr_deriv ?_
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcf := cFactor_pos sys hd1 hv
  have hAp := hA.2 _ hpt_mem
  have hch := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).2.1 c hc
  rw [sSlope_def, smul_eq_mul]
  change ((κ⁻¹ * cFactor sys d₁ v * (d₁ * c - d₂ - a c))⁻¹) *
      ((f (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c, c) -
        v * (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c + d₁)) /
        A (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c, c)) =
    κ * ((f (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c, c) -
        v * (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c + d₁)) /
        (A (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c, c) * cFactor sys d₁ v *
          (d₁ * c - d₂ - a c)))
  field_simp [hκ.ne', hcf.ne', hAp.ne', hch.ne]

theorem f_pos_of_mem_Ioo {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {s c : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) : 0 < f (s, c) := by
  have hcont : ContinuousOn (fun x ↦ f (x, c)) (Icc 0 s) :=
    (hf.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨⟨hx.1, hx.2.trans hs.2.le⟩, hc⟩)
  have hmono : StrictMonoOn (fun x ↦ f (x, c)) (Icc 0 s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hs.2⟩
    have hdiff : HasDerivAt (fun t ↦ f (t, c)) (partialS f x c) x := by
      rw [partialS_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)]
      have hc01 : ContDiffOn ℝ 1 (fun t ↦ f (t, c)) (Icc 0 1) :=
        (hf.1.comp ((contDiffOn_id : ContDiffOn ℝ 2 id (Icc (0 : ℝ) 1)).prodMk
          contDiffOn_const) fun t ht ↦ ⟨ht, hc⟩).of_le (by decide)
      exact ((hc01.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx_Ioo)).differentiableAt
        (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)).hasDerivAt
    rw [hdiff.deriv]
    exact hf.2.2.1 x hx_Ioo c hc
  have h0 : f (0, c) = 0 := (hf.2.1 c hc).1
  simpa [h0] using hmono (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1

theorem sSlope_strictMono_kappa (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ12 : κ₁ < κ₂) (v : ℝ) (p : ℝ × ℝ)
    (hpos : 0 < sSlope sys f a A cMinus cPlus κ₁ v p) :
    sSlope sys f a A cMinus cPlus κ₁ v p < sSlope sys f a A cMinus cPlus κ₂ v p := by
  have hq : 0 < (f p - v * (p.1 + adsorptionChordSlope a cMinus cPlus)) /
      (A p * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
        (adsorptionChordSlope a cMinus cPlus * p.2 -
          adsorptionIntercept a cMinus cPlus - a p.2)) := by
    rw [sSlope_def] at hpos
    exact (mul_pos_iff_of_pos_left hκ₁).mp hpos
  rw [sSlope_def, sSlope_def]
  exact mul_lt_mul_of_pos_right hκ12 hq

theorem sSlope_strictMono_v (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v₁ v₂ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv₁ : 0 < v₁) (hv12 : v₁ < v₂)
    {p : ℝ × ℝ} (hp : p ∈ omega cPlus cMinus)
    (hpos : 0 < sSlope sys f a A cMinus cPlus κ v₁ p) :
    sSlope sys f a A cMinus cPlus κ v₁ p < sSlope sys f a A cMinus cPlus κ v₂ p := by
  have hcPM : cPlus < cMinus := hp.2.1.trans hp.2.2
  have hp_Icc : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨Ioo_subset_Icc_self hp.1, ⟨hcP0.trans hp.2.1.le, hp.2.2.le.trans hcM1⟩⟩
  have hlt_v₁ : f p < v₁ * (p.1 + adsorptionChordSlope a cMinus cPlus) :=
    (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv₁ (Ioo_subset_Icc_self hp.1) hp.2).mp hpos
  obtain ⟨hd1, hchord, _⟩ := adsorption_chord_inequalities ha hcP0 hcPM hcM1
  have hAp : 0 < A p := hA.2 p hp_Icc
  have hf_pos : 0 < f (p.1, p.2) := f_pos_of_mem_Ioo hf hp.1 hp_Icc.2
  have hneg_denom : a p.2 - adsorptionChordSlope a cMinus cPlus * p.2 +
      adsorptionIntercept a cMinus cPlus =
      -(adsorptionChordSlope a cMinus cPlus * p.2 -
        adsorptionIntercept a cMinus cPlus - a p.2) := by ring
  have hD : 0 < A p * (a p.2 - adsorptionChordSlope a cMinus cPlus * p.2 +
      adsorptionIntercept a cMinus cPlus) :=
    mul_pos hAp (by linarith [hchord p.2 hp.2])
  have hv₂ : 0 < v₂ := hv₁.trans hv12
  rw [sSlope_def, sSlope_def]
  refine mul_lt_mul_of_pos_left ?_ hκ
  cases sys with
  | nonEq =>
      have h1 : (f p - v₁ * (p.1 + adsorptionChordSlope a cMinus cPlus)) /
          (A p * cFactor .nonEq (adsorptionChordSlope a cMinus cPlus) v₁ *
            (adsorptionChordSlope a cMinus cPlus * p.2 -
              adsorptionIntercept a cMinus cPlus - a p.2)) =
          (adsorptionChordSlope a cMinus cPlus *
            (v₁ ^ 2 * (p.1 + adsorptionChordSlope a cMinus cPlus) - v₁ * f p)) /
          (A p * (a p.2 - adsorptionChordSlope a cMinus cPlus * p.2 +
            adsorptionIntercept a cMinus cPlus)) := by
        simp only [cFactor_nonEq]
        rw [hneg_denom]
        field_simp [hv₁.ne', hd1.ne', hAp.ne', (hchord p.2 hp.2).ne]
        ring
      have h2 : (f p - v₂ * (p.1 + adsorptionChordSlope a cMinus cPlus)) /
          (A p * cFactor .nonEq (adsorptionChordSlope a cMinus cPlus) v₂ *
            (adsorptionChordSlope a cMinus cPlus * p.2 -
              adsorptionIntercept a cMinus cPlus - a p.2)) =
          (adsorptionChordSlope a cMinus cPlus *
            (v₂ ^ 2 * (p.1 + adsorptionChordSlope a cMinus cPlus) - v₂ * f p)) /
          (A p * (a p.2 - adsorptionChordSlope a cMinus cPlus * p.2 +
            adsorptionIntercept a cMinus cPlus)) := by
        simp only [cFactor_nonEq]
        rw [hneg_denom]
        field_simp [hv₂.ne', hd1.ne', hAp.ne', (hchord p.2 hp.2).ne]
        ring
      rw [h1, h2]
      refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ hd1) hD
      have hdiff : v₂ ^ 2 * (p.1 + adsorptionChordSlope a cMinus cPlus) - v₂ * f p -
          (v₁ ^ 2 * (p.1 + adsorptionChordSlope a cMinus cPlus) - v₁ * f p) =
          (v₂ - v₁) * ((v₁ + v₂) * (p.1 + adsorptionChordSlope a cMinus cPlus) - f p) := by
        ring
      have hcomb : f p < (v₁ + v₂) * (p.1 + adsorptionChordSlope a cMinus cPlus) := by
        nlinarith [hp.1.1]
      linarith [mul_pos (sub_pos.mpr hv12) (sub_pos.mpr hcomb)]
  | diff =>
      have h1 : (f p - v₁ * (p.1 + adsorptionChordSlope a cMinus cPlus)) /
          (A p * cFactor .diff (adsorptionChordSlope a cMinus cPlus) v₁ *
            (adsorptionChordSlope a cMinus cPlus * p.2 -
              adsorptionIntercept a cMinus cPlus - a p.2)) =
          ((p.1 + adsorptionChordSlope a cMinus cPlus) - v₁⁻¹ * f p) /
          (A p * (a p.2 - adsorptionChordSlope a cMinus cPlus * p.2 +
            adsorptionIntercept a cMinus cPlus)) := by
        simp only [cFactor_diff]
        rw [hneg_denom]
        field_simp [hv₁.ne', hAp.ne', (hchord p.2 hp.2).ne]
        ring
      have h2 : (f p - v₂ * (p.1 + adsorptionChordSlope a cMinus cPlus)) /
          (A p * cFactor .diff (adsorptionChordSlope a cMinus cPlus) v₂ *
            (adsorptionChordSlope a cMinus cPlus * p.2 -
              adsorptionIntercept a cMinus cPlus - a p.2)) =
          ((p.1 + adsorptionChordSlope a cMinus cPlus) - v₂⁻¹ * f p) /
          (A p * (a p.2 - adsorptionChordSlope a cMinus cPlus * p.2 +
            adsorptionIntercept a cMinus cPlus)) := by
        simp only [cFactor_diff]
        rw [hneg_denom]
        field_simp [hv₂.ne', hAp.ne', (hchord p.2 hp.2).ne]
        ring
      rw [h1, h2]
      refine div_lt_div_of_pos_right ?_ hD
      have hinv : v₂⁻¹ < v₁⁻¹ := inv_strictAnti₀ hv₁ hv12
      nlinarith [hf_pos]

/-- **Proposition 1 E** & **Remark**:
for both `\eqref{eq:dyn_sys_cap_non-eq}` and `\eqref{eq:dyn_sys_cap_diff}`, wherever the orbital
slope `s_ξ / c_ξ` is positive inside `Ω`, it strictly increases whenever either `κ` or `v`
strictly increases (and the other does not decrease). -/
theorem prop1_E (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus κ₁ κ₂ v₁ v₂ : ℝ} (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1)
    (hκ₁ : 0 < κ₁) (hκ_le : κ₁ ≤ κ₂) (hv₁ : 0 < v₁) (hv_le : v₁ ≤ v₂)
    (hne : κ₁ < κ₂ ∨ v₁ < v₂) {p : ℝ × ℝ} (hp : p ∈ omega cPlus cMinus)
    (hpos : 0 < sSlope sys f a A cMinus cPlus κ₁ v₁ p) :
    sSlope sys f a A cMinus cPlus κ₁ v₁ p < sSlope sys f a A cMinus cPlus κ₂ v₂ p := by
  rcases hne with hκ_lt | hv_lt
  · have hstep1 := sSlope_strictMono_kappa sys f a A cMinus cPlus hκ₁ hκ_lt v₁ p hpos
    rcases eq_or_lt_of_le hv_le with rfl | hv_lt
    · exact hstep1
    · exact hstep1.trans (sSlope_strictMono_v sys hf ha hA hcP0 hcM1 (hκ₁.trans hκ_lt) hv₁ hv_lt
        hp (hpos.trans hstep1))
  · have hstep1 := sSlope_strictMono_v sys hf ha hA hcP0 hcM1 hκ₁ hv₁ hv_lt hp hpos
    rcases eq_or_lt_of_le hκ_le with rfl | hκ_lt
    · exact hstep1
    · exact hstep1.trans (sSlope_strictMono_kappa sys f a A cMinus cPlus hκ₁ hκ_lt
        v₂ p (hpos.trans hstep1))

/-- Explicit confirmation of `Remark \label{remark_difference_between_systems}`: in system
`\eqref{eq:dyn_sys_cap_diff}`, the numerator `(s + d₁) - v⁻¹ f(s, c)` of `s_ξ / c_ξ` strictly
increases in `v > 0` for all `s ∈ (0, 1)`, `c ∈ [0, 1]`. -/
theorem remark_difference_between_systems {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    (a : ℝ → ℝ) {cPlus cMinus v₁ v₂ s c : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1)
    (hv₁ : 0 < v₁) (hv12 : v₁ < v₂) (hs : s ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Icc cPlus cMinus) :
    (s + adsorptionChordSlope a cMinus cPlus) - v₁⁻¹ * f (s, c) <
      (s + adsorptionChordSlope a cMinus cPlus) - v₂⁻¹ * f (s, c) := by
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hc.1, hc.2.trans hcM1⟩
  have hf_pos : 0 < f (s, c) := f_pos_of_mem_Ioo hf hs hc01
  nlinarith [inv_strictAnti₀ hv₁ hv12]

end

end SlopeAndProp1E

end Papers.arxiv_2111_15001

end
