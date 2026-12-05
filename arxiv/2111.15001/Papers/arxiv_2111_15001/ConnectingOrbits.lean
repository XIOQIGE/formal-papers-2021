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

public import Papers.arxiv_2111_15001.OrbitAndSlope

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connecting Orbits, Phase-Portrait Obstructions, and Monotonicity

Formalizes the concentration-parameterized connecting-orbit formulation of traveling waves,
Lemma 1 (`\label{lm:TypeI-III-no-trajectory}` in `05-Proof.tex` together with borderline portraits
`Type 0-I`, `Type I-II`, `Type II-III`, and `Type III-IV`), and part D of Proposition 2
(`\label{prop_half_trajectories}` in `04-Dyn-system.tex` §4.3 and `06-Appendix.tex`).

## Main declarations

* `Papers.arxiv_2111_15001.IsConnectingOrbit`, `HasSaddleConnection`,
  `isConnectingOrbit_equilibria`, `exists_isConnectingOrbit_iff_isTravelingWaveODE`.
* `Papers.arxiv_2111_15001.lemma1_type0_typeIV_no_saddle_pair`, `lemma1_typeI_no_connection`,
  `orbitS_lt_sTan_of_tendsto_sLower`, `sTan_lt_orbitS_of_tendsto_sUpper`, `typeI_II_no_connection`,
  `lemma1_typeIII_no_connection`, `typeII_III_no_connection`.
* `Papers.arxiv_2111_15001.prop2_D`.

## Source correspondence

* `04-Dyn-system.tex` §4.3 (`\label{prop_half_trajectories}` part D).
* `05-Proof.tex` (`\label{lm:TypeI-III-no-trajectory}`, lines 18--33).
* `06-Appendix.tex` (`\label{prop_half_trajectories}` part D proof, lines 196--210).

## Formalization Notes

None in Lemma 1 or Proposition 2 D.
-/

open Filter Metric Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2111_15001

/-! ### 1. Connecting Orbits and Equivalence with Planar Traveling-Wave ODEs -/

section ConnectingOrbitEquivalence

public section

/-- An orbit in `Ω = (0, 1) × (c⁺, c⁻)` through `(s₀, c₀)` connecting `u⁻ = (s⁻, c⁻)` at `c⁻⁻`
(`ξ → -∞`) to `u⁺ = (s⁺, c⁺)` at `c⁺⁺` (`ξ → +∞`). -/
@[expose] def IsConnectingOrbit (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus κ v sMinus sPlus s₀ c₀ : ℝ) : Prop :=
  c₀ ∈ Ioo cPlus cMinus ∧ s₀ ∈ Ioo (0 : ℝ) 1 ∧
    (∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Ioo (0 : ℝ) 1) ∧
    Tendsto (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (𝓝[>] cPlus) (𝓝 sPlus) ∧
    Tendsto (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (𝓝[<] cMinus) (𝓝 sMinus)

theorem isConnectingOrbit_def (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus κ v sMinus sPlus s₀ c₀ : ℝ) :
    IsConnectingOrbit sys hf ha hA cMinus cPlus κ v sMinus sPlus s₀ c₀ =
      (c₀ ∈ Ioo cPlus cMinus ∧ s₀ ∈ Ioo (0 : ℝ) 1 ∧
        (∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (𝓝[>] cPlus) (𝓝 sPlus) ∧
        Tendsto (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (𝓝[<] cMinus) (𝓝 sMinus)) := rfl

@[simp]
theorem isConnectingOrbit_iff {sys : SystemKind} {f : ℝ × ℝ → ℝ}
    {hf : FractionalFlowAssumptions f} {a : ℝ → ℝ} {ha : AdsorptionAssumptions a}
    {A : ℝ × ℝ → ℝ} {hA : CapillaryAssumptions A} {cMinus cPlus κ v sMinus sPlus s₀ c₀ : ℝ} :
    IsConnectingOrbit sys hf ha hA cMinus cPlus κ v sMinus sPlus s₀ c₀ ↔
      c₀ ∈ Ioo cPlus cMinus ∧ s₀ ∈ Ioo (0 : ℝ) 1 ∧
        (∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (𝓝[>] cPlus) (𝓝 sPlus) ∧
        Tendsto (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (𝓝[<] cMinus) (𝓝 sMinus) := Iff.rfl

/-- Existence of a trajectory in `Ω` from `u⁻₂(v)` at `c⁻` to `u⁺₁(v)` at `c⁺`. -/
@[expose] def HasSaddleConnection (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ) : Prop :=
  ∃ s₀ c₀ : ℝ, IsConnectingOrbit sys hf ha hA cMinus cPlus κ v
    (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v)
    (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v) s₀ c₀

theorem hasSaddleConnection_def (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ) :
    HasSaddleConnection sys hf ha hA cMinus cPlus κ v =
      (∃ s₀ c₀ : ℝ, IsConnectingOrbit sys hf ha hA cMinus cPlus κ v
        (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v)
        (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v) s₀ c₀) := rfl

@[simp]
theorem hasSaddleConnection_iff {sys : SystemKind} {f : ℝ × ℝ → ℝ}
    {hf : FractionalFlowAssumptions f} {a : ℝ → ℝ} {ha : AdsorptionAssumptions a}
    {A : ℝ × ℝ → ℝ} {hA : CapillaryAssumptions A} {cMinus cPlus κ v : ℝ} :
    HasSaddleConnection sys hf ha hA cMinus cPlus κ v ↔
      ∃ s₀ c₀ : ℝ, IsConnectingOrbit sys hf ha hA cMinus cPlus κ v
        (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v)
        (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v) s₀ c₀ := Iff.rfl

end

private lemma tendsto_cTimeScaled_ends (sys : SystemKind) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {cPlus cMinus κ v c₀ : ℝ} (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    Tendsto (fun x ↦ cTimeScaled sys a ha cMinus cPlus κ v c₀ x) (𝓝[>] cPlus) atTop ∧
    Tendsto (fun x ↦ cTimeScaled sys a ha cMinus cPlus κ v c₀ x) (𝓝[<] cMinus) atBot := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 (hc₀.1.trans hc₀.2) hcM1).1
  have hpos : 0 < (κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v)⁻¹ :=
    inv_pos.mpr (mul_pos (inv_pos.mpr hκ) (cFactor_pos sys hd1 hv))
  have hanti := (cFlow_strictAnti ha hcP0 hcM1 hc₀).antitone
  refine ⟨(Filter.tendsto_atTop.mpr fun B ↦ ?_).const_mul_atTop hpos |>.congr
      fun x ↦ (cTimeScaled_def sys a ha cMinus cPlus κ v c₀ x).symm,
    (Filter.tendsto_atBot.mpr fun B ↦ ?_).const_mul_atBot hpos |>.congr
      fun x ↦ (cTimeScaled_def sys a ha cMinus cPlus κ v c₀ x).symm⟩
  · have hyB := cFlow_mem_Ioo ha hcP0 hcM1 hc₀ B
    filter_upwards [Ioo_mem_nhdsGT hyB.1] with x hx
    exact le_of_not_gt fun hlt ↦ hx.2.not_ge
      ((cTime_spec ha hcP0 hcM1 hc₀ ⟨hx.1, hx.2.trans hyB.2⟩).1 ▸ hanti hlt.le)
  · have hyB := cFlow_mem_Ioo ha hcP0 hcM1 hc₀ B
    filter_upwards [Ioo_mem_nhdsLT hyB.2] with x hx
    exact le_of_not_gt fun hgt ↦ hx.1.not_ge
      ((cTime_spec ha hcP0 hcM1 hc₀ ⟨hyB.1.trans hx.1, hx.2⟩).1 ▸ hanti hgt.le)

private lemma deriv_eq_zero_of_tendsto_atTop {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {L₁ L₂ : ℝ} (h1 : Tendsto g atTop (𝓝 L₁)) (h2 : Tendsto (deriv g) atTop (𝓝 L₂)) :
    L₂ = 0 := by
  have hdiff : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1) - g (n : ℝ)) atTop (𝓝 0) := by
    simpa using (h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
      (h1.comp tendsto_natCast_atTop_atTop)
  have hmvt : ∀ n : ℕ, ∃ ξ : ℝ, (n : ℝ) < ξ ∧ g ((n : ℝ) + 1) - g (n : ℝ) = deriv g ξ := fun n ↦ by
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope g (deriv g) (by linarith : (n : ℝ) < n + 1)
      hg.continuous.continuousOn fun x _ ↦ (hg x).hasDerivAt
    rw [add_sub_cancel_left, div_one] at heq; exact ⟨ξ, hξ.1, heq.symm⟩
  choose ξ hξ_gt hξ_eq using hmvt
  exact tendsto_nhds_unique ((h2.comp (tendsto_atTop_mono (fun n ↦ (hξ_gt n).le)
    tendsto_natCast_atTop_atTop)).congr fun n ↦ (hξ_eq n).symm) hdiff

private lemma isConnectingOrbit_to_ode (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cMinus cPlus κ v sMinus sPlus s₀ c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hconn : IsConnectingOrbit sys hf ha hA cMinus cPlus κ v sMinus sPlus s₀ c₀) :
    ∃ s c : ℝ → ℝ, ContDiff ℝ 1 s ∧ ContDiff ℝ 1 c ∧
      (∀ ξ : ℝ, (s ξ, c ξ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      sMinus ∈ Icc (0 : ℝ) 1 ∧ sPlus ∈ Icc (0 : ℝ) 1 ∧
      Tendsto s atBot (𝓝 sMinus) ∧ Tendsto s atTop (𝓝 sPlus) ∧
      Tendsto c atBot (𝓝 cMinus) ∧ Tendsto c atTop (𝓝 cPlus) ∧
      (∀ ξ : ℝ, A (s ξ, c ξ) * deriv s ξ =
        f (s ξ, c ξ) - v * (s ξ + adsorptionChordSlope a cMinus cPlus)) ∧
      (∀ ξ : ℝ, κ * deriv c ξ = cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
        (adsorptionChordSlope a cMinus cPlus * c ξ -
          adsorptionIntercept a cMinus cPlus - a (c ξ))) := by
  rcases hconn with ⟨hc₀, _, hIoo, hPlus, hMinus⟩
  let γ := traj sys hf ha hA cMinus cPlus κ v (s₀, c₀)
  have hdiff : Differentiable ℝ γ :=
    fun ξ ↦ (hasDerivAt_traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) ξ).differentiableAt
  have hγ_cd : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.mpr ⟨hdiff, by
    rw [show deriv γ = fun ξ ↦ extVectorField sys f a A hA cMinus cPlus κ v (γ ξ) from
      funext fun ξ ↦ (hasDerivAt_traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) ξ).deriv]
    exact (contDiff_extVectorField sys hf ha hA cMinus cPlus κ v).continuous.comp hdiff.continuous⟩
  let s : ℝ → ℝ := fun ξ ↦ (γ ξ).1
  let c : ℝ → ℝ := fun ξ ↦ (γ ξ).2
  have hc_Ioo : ∀ ξ : ℝ, c ξ ∈ Ioo cPlus cMinus :=
    fun ξ ↦ traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v (p₀ := (s₀, c₀)) hc₀ ξ
  have hs_eq : ∀ ξ : ℝ, s ξ = orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ (c ξ) :=
    fun ξ ↦ orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (s₀, c₀)) hc₀ (hc_Ioo ξ) rfl
  have hmem : ∀ ξ : ℝ, (s ξ, c ξ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun ξ ↦
    ⟨Ioo_subset_Icc_self (hs_eq ξ ▸ hIoo (c ξ) (hc_Ioo ξ)),
      ⟨hcP0.trans (hc_Ioo ξ).1.le, (hc_Ioo ξ).2.le.trans hcM1⟩⟩
  have hcT := traj_snd_tendsto_atTop sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (s₀, c₀)) hc₀
  have hcB := traj_snd_tendsto_atBot sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (s₀, c₀)) hc₀
  have hsT : Tendsto s atTop (𝓝 sPlus) := (hPlus.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hcT, Eventually.of_forall fun ξ ↦ (hc_Ioo ξ).1⟩)).congr fun ξ ↦ (hs_eq ξ).symm
  have hsB : Tendsto s atBot (𝓝 sMinus) := (hMinus.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hcB, Eventually.of_forall fun ξ ↦ (hc_Ioo ξ).2⟩)).congr fun ξ ↦ (hs_eq ξ).symm
  refine ⟨s, c, contDiff_fst.comp hγ_cd, contDiff_snd.comp hγ_cd, hmem,
    ⟨ge_of_tendsto hsB (Eventually.of_forall fun ξ ↦ (hmem ξ).1.1),
      le_of_tendsto hsB (Eventually.of_forall fun ξ ↦ (hmem ξ).1.2)⟩,
    ⟨ge_of_tendsto hsT (Eventually.of_forall fun ξ ↦ (hmem ξ).1.1),
      le_of_tendsto hsT (Eventually.of_forall fun ξ ↦ (hmem ξ).1.2)⟩,
    hsB, hsT, hcB, hcT, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · have hd : HasDerivAt s ((extVectorField sys f a A hA cMinus cPlus κ v (γ ξ)).1) ξ := by
      convert (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ
        (hasDerivAt_traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) ξ) <;> rfl
    rw [hd.deriv, show γ ξ = (s ξ, c ξ) from rfl,
      extVectorField_eq_systemField_of_mem sys f a hA cMinus cPlus κ v (hmem ξ),
      systemField_def, mul_div_cancel₀ _ (hA.2 _ (hmem ξ)).ne']
  · have hd : HasDerivAt c ((extVectorField sys f a A hA cMinus cPlus κ v (γ ξ)).2) ξ := by
      convert (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ
        (hasDerivAt_traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) ξ) <;> rfl
    rw [hd.deriv, show γ ξ = (s ξ, c ξ) from rfl,
      extVectorField_eq_systemField_of_mem sys f a hA cMinus cPlus κ v (hmem ξ), systemField_def]
    dsimp only; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]

public section

/-- Any connecting orbit forces the Rankine--Hugoniot equilibrium equations
`f(s⁺, c⁺) = v(s⁺ + d₁)` and `f(s⁻, c⁻) = v(s⁻ + d₁)` at its endpoints. -/
theorem isConnectingOrbit_equilibria (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cMinus cPlus κ v sMinus sPlus s₀ c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hconn : IsConnectingOrbit sys hf ha hA cMinus cPlus κ v sMinus sPlus s₀ c₀) :
    sMinus ∈ Icc (0 : ℝ) 1 ∧ sPlus ∈ Icc (0 : ℝ) 1 ∧
      f (sPlus, cPlus) = v * (sPlus + adsorptionChordSlope a cMinus cPlus) ∧
      f (sMinus, cMinus) = v * (sMinus + adsorptionChordSlope a cMinus cPlus) := by
  have hcPM : cPlus < cMinus := hconn.1.1.trans hconn.1.2
  obtain ⟨s, c, hs_cd, _, hmem, hsM_mem, hsP_mem, hsB, hsT, hcB, hcT, hode1, _⟩ :=
    isConnectingOrbit_to_ode sys hf ha hA hcP0 hcM1 hκ hv hconn
  let d₁ := adsorptionChordSlope a cMinus cPlus
  have hds_eq : deriv s = fun r ↦ (f (s r, c r) - v * (s r + d₁)) / A (s r, c r) := funext fun r ↦
    eq_div_of_mul_eq (hA.2 _ (hmem r)).ne' (by rw [mul_comm]; exact hode1 r)
  have hlim : ∀ {l : Filter ℝ} {u : ℝ × ℝ} (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      Tendsto s l (𝓝 u.1) → Tendsto c l (𝓝 u.2) →
      Tendsto (deriv s) l (𝓝 ((f u - v * (u.1 + d₁)) / A u)) := fun hu hsl hcl ↦ by
    have hγ := tendsto_nhdsWithin_iff.mpr ⟨hsl.prodMk_nhds hcl, Eventually.of_forall hmem⟩
    rw [hds_eq]; exact (((hf.1.continuousOn.continuousWithinAt hu).tendsto.comp hγ).sub
      ((hsl.add_const d₁).const_mul v)).div
      ((hA.1.continuousOn.continuousWithinAt hu).tendsto.comp hγ) (hA.2 _ hu).ne'
  have huP : (sPlus, cPlus) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hsP_mem, hcP0, hcPM.le.trans hcM1⟩
  have huM : (sMinus, cMinus) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hsM_mem, hcP0.trans hcPM.le, hcM1⟩
  have hqP := deriv_eq_zero_of_tendsto_atTop (hs_cd.differentiable one_ne_zero) hsT
    (hlim huP hsT hcT)
  have hdsRev : deriv (fun r ↦ s (-r)) = fun r ↦ -deriv s (-r) := funext fun r ↦ by
    simpa [Function.comp_def] using
      (((hs_cd.differentiable one_ne_zero) (-r)).hasDerivAt.comp r (hasDerivAt_neg r)).deriv
  have hqM := deriv_eq_zero_of_tendsto_atTop
    ((hs_cd.differentiable one_ne_zero).comp differentiable_neg)
    (hsB.comp tendsto_neg_atTop_atBot)
    (hdsRev ▸ ((hlim huM hsB hcB).comp tendsto_neg_atTop_atBot).neg)
  exact ⟨hsM_mem, hsP_mem,
    sub_eq_zero.mp ((div_eq_zero_iff.mp hqP).resolve_right (hA.2 _ huP).ne'),
    sub_eq_zero.mp ((div_eq_zero_iff.mp (neg_eq_zero.mp hqM)).resolve_right (hA.2 _ huM).ne')⟩

end

private lemma ode_to_exists_isConnectingOrbit (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cMinus cPlus κ v sMinus sPlus : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hv_or_sP : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v ∨ sPlus < 1)
    {s c : ℝ → ℝ} (hs_cd : ContDiff ℝ 1 s) (hc_cd : ContDiff ℝ 1 c)
    (hmem : ∀ ξ : ℝ, (s ξ, c ξ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hsB : Tendsto s atBot (𝓝 sMinus)) (hsT : Tendsto s atTop (𝓝 sPlus))
    (hcB : Tendsto c atBot (𝓝 cMinus)) (hcT : Tendsto c atTop (𝓝 cPlus))
    (hode1 : ∀ ξ : ℝ, A (s ξ, c ξ) * deriv s ξ =
      f (s ξ, c ξ) - v * (s ξ + adsorptionChordSlope a cMinus cPlus))
    (hode2 : ∀ ξ : ℝ, κ * deriv c ξ = cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
      (adsorptionChordSlope a cMinus cPlus * c ξ -
        adsorptionIntercept a cMinus cPlus - a (c ξ))) :
    ∃ s₀ c₀ : ℝ, IsConnectingOrbit sys hf ha hA cMinus cPlus κ v sMinus sPlus s₀ c₀ := by
  let d₁ := adsorptionChordSlope a cMinus cPlus
  let d₂ := adsorptionIntercept a cMinus cPlus
  have hd1 : 0 < d₁ := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcMid : (cPlus + cMinus) / 2 ∈ Ioo cPlus cMinus := ⟨by linarith, by linarith⟩
  obtain ⟨ξ₁, hξ₁⟩ := (hcB.eventually (Ioi_mem_nhds hcMid.2)).exists
  obtain ⟨ξ₂, hξ₂_lt, hξ12⟩ :=
    ((hcT.eventually (Iio_mem_nhds hcMid.1)).and (eventually_ge_atTop ξ₁)).exists
  obtain ⟨ξ₀, _, hξ₀_eq⟩ := intermediate_value_Icc' hξ12 hc_cd.continuous.continuousOn
    ⟨hξ₂_lt.le, hξ₁.le⟩
  have hc₀ : c ξ₀ ∈ Ioo cPlus cMinus := hξ₀_eq.symm ▸ hcMid
  let γ : ℝ → ℝ × ℝ := fun ξ ↦ (s ξ, c ξ)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (systemField sys f a A cMinus cPlus κ v (γ t)) t :=
    fun t ↦ by
      have heqs : deriv s t = (f (s t, c t) - v * (s t + d₁)) / A (s t, c t) :=
        eq_div_of_mul_eq (hA.2 _ (hmem t)).ne' (by rw [mul_comm]; exact hode1 t)
      have heqc : deriv c t = κ⁻¹ * cFactor sys d₁ v * (d₁ * c t - d₂ - a (c t)) := by
        calc deriv c t = κ⁻¹ * (κ * deriv c t) := by rw [inv_mul_cancel_left₀ hκ.ne']
          _ = κ⁻¹ * cFactor sys d₁ v * (d₁ * c t - d₂ - a (c t)) := by rw [hode2 t, mul_assoc]
      exact (heqs ▸ ((hs_cd.differentiable one_ne_zero) t).hasDerivAt).prodMk
        (heqc ▸ ((hc_cd.differentiable one_ne_zero) t).hasDerivAt)
  have hγ_traj : ∀ ξ t₀ : ℝ, γ ξ = traj sys hf ha hA cMinus cPlus κ v (γ t₀) (ξ - t₀) :=
    fun ξ t₀ ↦ eq_traj_of_mem_Icc sys hf ha hA ⟨min_le_right ξ t₀, le_max_right ξ t₀⟩
      (fun t _ ↦ hmem t) (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt)
      ⟨min_le_left ξ t₀, le_max_left ξ t₀⟩
  have hs_Ioo : ∀ ξ : ℝ, s ξ ∈ Ioo (0 : ℝ) 1 := fun ξ₁' ↦
    ⟨lt_of_le_of_ne (hmem ξ₁').1.1 fun h0 ↦ by
      have hmin : IsLocalMin s ξ₁' := Eventually.of_forall fun x ↦ h0 ▸ (hmem x).1.1
      have hode := hode1 ξ₁'
      rw [← h0, IsLocalMin.deriv_eq_zero hmin, mul_zero,
        (hf.2.1 (c ξ₁') (hmem ξ₁').2).1, zero_add] at hode
      nlinarith,
    lt_of_le_of_ne (hmem ξ₁').1.2 fun h1 ↦ by
      have hmax : IsLocalMax s ξ₁' := Eventually.of_forall fun x ↦ h1.symm ▸ (hmem x).1.2
      have hode := hode1 ξ₁'
      rw [h1, IsLocalMax.deriv_eq_zero hmax, mul_zero, (hf.2.1 (c ξ₁') (hmem ξ₁').2).2] at hode
      rcases hv_or_sP with hv_gt | hsP_lt
      · linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + d₁)).mp hv_gt]
      · let γ₁ : ℝ → ℝ × ℝ := fun t ↦ (1, c t)
        have hγ₁_deriv : ∀ t : ℝ,
            HasDerivAt γ₁ (systemField sys f a A cMinus cPlus κ v (γ₁ t)) t := fun t ↦ by
          have hs1 : (systemField sys f a A cMinus cPlus κ v (1, c t)).1 = 0 := by
            rw [systemField_def]; dsimp only
            rw [(hf.2.1 (c t) (hmem t).2).2, show (1 : ℝ) - v * (1 + d₁) = 0 by linarith, zero_div]
          exact ((hasDerivAt_const t (1 : ℝ)).congr_deriv hs1.symm).prodMk (hγ_deriv t).snd
        have hs_one : ∀ t : ℝ, s t = 1 := fun t ↦ by
          have heq2 := eq_traj_of_mem_Icc sys hf ha hA (γ := γ₁)
            ⟨min_le_right t ξ₁', le_max_right t ξ₁'⟩
            (fun r _ ↦ ⟨right_mem_Icc.mpr zero_le_one, (hmem r).2⟩)
            (fun r _ ↦ (hγ₁_deriv r).hasDerivWithinAt) ⟨min_le_left t ξ₁', le_max_left t ξ₁'⟩
          exact congrArg Prod.fst
            ((hγ_traj t ξ₁').trans ((Prod.ext h1 rfl : γ ξ₁' = γ₁ ξ₁') ▸ heq2.symm))
        exact hsP_lt.ne
          (tendsto_nhds_unique hsT (tendsto_const_nhds.congr fun t ↦ (hs_one t).symm))⟩
  have horb_eq : ∀ x : ℝ, orbitS sys hf ha hA cMinus cPlus κ v (s ξ₀) (c ξ₀) x =
      s (cTimeScaled sys a ha cMinus cPlus κ v (c ξ₀) x + ξ₀) := fun x ↦ by
    have htr := hγ_traj (cTimeScaled sys a ha cMinus cPlus κ v (c ξ₀) x + ξ₀) ξ₀
    rw [add_sub_cancel_right] at htr; rw [orbitS_def, ← htr]
  obtain ⟨htGT, htLT⟩ := tendsto_cTimeScaled_ends sys ha hcP0 hcM1 hκ hv hc₀
  exact ⟨s ξ₀, c ξ₀, hc₀, hs_Ioo ξ₀, fun x _ ↦ horb_eq x ▸ hs_Ioo _,
    (hsT.comp (htGT.atTop_add tendsto_const_nhds)).congr fun x ↦ (horb_eq x).symm,
    (hsB.comp (htLT.atBot_add tendsto_const_nhds)).congr fun x ↦ (horb_eq x).symm⟩

public section

/-- Equivalence between `IsConnectingOrbit` and the planar traveling-wave ODEs
`IsTravelingWaveODENonEq` (`sys = .nonEq`) and `IsTravelingWaveODEDiff` (`sys = .diff`). -/
theorem exists_isConnectingOrbit_iff_isTravelingWaveODE (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus sMinus sPlus κ v : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hv_or_sP : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v ∨ sPlus < 1) :
    (∃ s₀ c₀ : ℝ, IsConnectingOrbit sys hf ha hA cMinus cPlus κ v sMinus sPlus s₀ c₀) ↔
      match sys with
      | .nonEq => IsTravelingWaveODENonEq f a A (sMinus, cMinus) (sPlus, cPlus) v κ
      | .diff => IsTravelingWaveODEDiff f a A (sMinus, cMinus) (sPlus, cPlus) v κ := by
  cases sys <;> refine ⟨fun ⟨s₀, c₀, hconn⟩ ↦ ?_,
    fun ⟨s, c, hs, hc, hm, hsB, hsT, hcB, hcT, h1, h2⟩ ↦
      ode_to_exists_isConnectingOrbit _ hf ha hA hcP0 hcPM hcM1 hκ hv hv_or_sP
        hs hc hm hsB hsT hcB hcT h1 h2⟩
  · obtain ⟨s, c, hs, hc, hm, _, _, hsB, hsT, hcB, hcT, h1, h2⟩ :=
      isConnectingOrbit_to_ode .nonEq hf ha hA hcP0 hcM1 hκ hv hconn
    exact ⟨s, c, hs, hc, hm, hsB, hsT, hcB, hcT, h1, h2⟩
  · obtain ⟨s, c, hs, hc, hm, _, _, hsB, hsT, hcB, hcT, h1, h2⟩ :=
      isConnectingOrbit_to_ode .diff hf ha hA hcP0 hcM1 hκ hv hconn
    exact ⟨s, c, hs, hc, hm, hsB, hsT, hcB, hcT, h1, h2⟩

end

end ConnectingOrbitEquivalence

/-! ### 2. Crossing Helpers and Lemma 1 -/

section Lemma1AndBorders

private lemma exists_first_crossing_up {S : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn S (Icc a b)) (ha : S a < L) (hb : L ≤ S b) :
    ∃ c₁ ∈ Ioc a b, S c₁ = L ∧ (∀ c ∈ Ico a c₁, S c < L) ∧
      ∀ d : ℝ, HasDerivAt S d c₁ → 0 ≤ d := by
  let E : Set ℝ := Icc a b ∩ S ⁻¹' Ici L
  have hE_bdd : BddBelow E := bddBelow_Icc.mono inter_subset_left
  let c₁ := sInf E
  have hc₁_mem : c₁ ∈ E := (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨b, right_mem_Icc.mpr hab.le, hb⟩ hE_bdd
  have ha_lt_c₁ : a < c₁ := lt_of_le_of_ne hc₁_mem.1.1 fun heq ↦ ha.not_ge (heq ▸ hc₁_mem.2)
  have hlt_before : ∀ c ∈ Ico a c₁, S c < L := fun c hc ↦
    lt_of_not_ge fun hge ↦ hc.2.not_ge (csInf_le hE_bdd ⟨⟨hc.1, hc.2.le.trans hc₁_mem.1.2⟩, hge⟩)
  have hSc₁ : S c₁ = L := le_antisymm (le_of_not_gt fun hgt ↦ by
    obtain ⟨x, hx_Icc, hx_eq⟩ := intermediate_value_Icc ha_lt_c₁.le
      (hcont.mono (Icc_subset_Icc_right hc₁_mem.1.2)) ⟨ha.le, hgt.le⟩
    exact (hlt_before x ⟨hx_Icc.1, lt_of_le_of_ne hx_Icc.2 fun heq ↦
      (heq ▸ hx_eq).not_gt hgt⟩).ne hx_eq) hc₁_mem.2
  refine ⟨c₁, ⟨ha_lt_c₁, hc₁_mem.1.2⟩, hSc₁, hlt_before, fun d hd ↦
    ge_of_tendsto hd.tendsto_slope_zero_left ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ha_lt_c₁)] with t ht
  rw [smul_eq_mul, hSc₁]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le)
    (sub_nonpos.mpr (hlt_before (c₁ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le)

private lemma exists_first_crossing_down {S : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn S (Icc a b)) (ha : L < S a) (hb : S b ≤ L) :
    ∃ c₁ ∈ Ioc a b, S c₁ = L ∧ (∀ c ∈ Ico a c₁, L < S c) ∧
      ∀ d : ℝ, HasDerivAt S d c₁ → d ≤ 0 := by
  obtain ⟨c₁, hc₁, heq, hlt, hd⟩ := exists_first_crossing_up hab hcont.neg
    (neg_lt_neg ha) (neg_le_neg hb)
  exact ⟨c₁, hc₁, neg_inj.mp heq, fun c hc ↦ neg_lt_neg_iff.mp (hlt c hc),
    fun d h ↦ neg_nonneg.mp (hd (-d) h.neg)⟩

private lemma exists_last_crossing_up {S : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn S (Icc a b)) (ha : S a ≤ L) (hb : L < S b) :
    ∃ c₁ ∈ Ico a b, S c₁ = L ∧ (∀ c ∈ Ioc c₁ b, L < S c) ∧
      ∀ d : ℝ, HasDerivAt S d c₁ → 0 ≤ d := by
  let R : ℝ → ℝ := fun x ↦ S (a + b - x)
  obtain ⟨x₁, hx₁, heq, hgt, hd⟩ := exists_first_crossing_down (S := R) hab
    (hcont.comp (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (by dsimp only [R]; simpa using hb) (by dsimp only [R]; simpa using ha)
  refine ⟨a + b - x₁, ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩, heq, fun c hc ↦ ?_, fun d h ↦ ?_⟩
  · simpa only [R, sub_sub_cancel] using hgt (a + b - c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
  · have hcomp : HasDerivAt R (-d) x₁ := by
      simpa [R, Function.comp_def, smul_eq_mul] using
        h.scomp x₁ ((hasDerivAt_const x₁ (a + b)).sub (hasDerivAt_id x₁))
    exact neg_nonpos.mp (hd (-d) hcomp)

private lemma exists_strip_of_slice_pos {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {cPlus cMinus lo hi s₀ : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hs₀ : s₀ ∈ Ioo lo hi)
    (hpos : ∀ c ∈ Icc cPlus cMinus, 0 < G (s₀, c)) :
    ∃ s₁ s₂ : ℝ, lo < s₁ ∧ s₁ < s₀ ∧ s₀ < s₂ ∧ s₂ < hi ∧
      ∀ s ∈ Ioo s₁ s₂, ∀ c ∈ Icc cPlus cMinus, 0 < G (s, c) := by
  have hs₀_Icc : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hlo.trans hs₀.1.le, hs₀.2.le.trans hhi⟩
  obtain ⟨cmin, hcmin, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcPM.le)
    (hG.comp (continuousOn_const.prodMk continuousOn_id)
      fun c hc ↦ ⟨hs₀_Icc, hcP0.trans hc.1, hc.2.trans hcM1⟩)
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG)
    (G (s₀, cmin) / 2) (half_pos (hpos cmin hcmin))
  let r := min (δ / 2) (min ((s₀ - lo) / 2) ((hi - s₀) / 2))
  have hr_pos : 0 < r := lt_min (half_pos hδ)
    (lt_min (half_pos (sub_pos.mpr hs₀.1)) (half_pos (sub_pos.mpr hs₀.2)))
  have hr_δ : r ≤ δ / 2 := min_le_left _ _
  have hr_L : r ≤ (s₀ - lo) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_U : r ≤ (hi - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s₀ - r, s₀ + r, by linarith, by linarith, by linarith, by linarith, fun s hs c hc ↦ ?_⟩
  have hd_lt : dist (s, c) (s₀, c) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hcl := hunif (s, c) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
    hcP0.trans hc.1, hc.2.trans hcM1⟩ (s₀, c) ⟨hs₀_Icc, hcP0.trans hc.1, hc.2.trans hcM1⟩ hd_lt
  have hmc : G (s₀, cmin) ≤ G (s₀, c) := hmin hc
  rw [Real.dist_eq, abs_sub_lt_iff] at hcl; linarith [hcl.2]

private lemma cSlice_turning_point {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ cₛ ∈ Ioo (0 : ℝ) 1, (∀ c ∈ Ioo 0 cₛ, partialC f s c < 0) ∧
      (∀ c ∈ Ioo cₛ 1, 0 < partialC f s c) ∧ StrictAntiOn (fun c ↦ f (s, c)) (Icc 0 cₛ) ∧
      StrictMonoOn (fun c ↦ f (s, c)) (Icc cₛ 1) ∧ ∀ c ∈ Icc (0 : ℝ) 1, f (s, cₛ) ≤ f (s, c) := by
  obtain ⟨cₛ, hcₛ_mem, hcₛ_neg, hcₛ_pos⟩ := hf.2.2.2.2.2 s hs
  have hcd : ContDiffOn ℝ 2 (fun c ↦ f (s, c)) (Icc 0 1) :=
    hf.1.comp (contDiffOn_const.prodMk (contDiffOn_id : ContDiffOn ℝ 2 id (Icc (0 : ℝ) 1)))
      fun _ hc ↦ ⟨Ioo_subset_Icc_self hs, hc⟩
  have hder : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ f (s, y)) (partialC f s c) c := fun c hc ↦ by
    rw [partialC_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2)]
    exact ((hcd.differentiableOn (by decide) c
      (Ioo_subset_Icc_self hc)).differentiableAt (Icc_mem_nhds hc.1 hc.2)).hasDerivAt
  have hanti : StrictAntiOn (fun c ↦ f (s, c)) (Icc 0 cₛ) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 cₛ)
      (hcd.continuousOn.mono (Icc_subset_Icc_right hcₛ_mem.2.le)) fun c hc ↦ by
        rw [interior_Icc] at hc; rw [(hder c ⟨hc.1, hc.2.trans hcₛ_mem.2⟩).deriv]
        exact hcₛ_neg c hc
  have hmono : StrictMonoOn (fun c ↦ f (s, c)) (Icc cₛ 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc cₛ 1)
      (hcd.continuousOn.mono (Icc_subset_Icc_left hcₛ_mem.1.le)) fun c hc ↦ by
        rw [interior_Icc] at hc; rw [(hder c ⟨hcₛ_mem.1.trans hc.1, hc.2⟩).deriv]
        exact hcₛ_pos c hc
  refine ⟨cₛ, hcₛ_mem, hcₛ_neg, hcₛ_pos, hanti, hmono, fun c hc ↦ ?_⟩
  rcases le_total c cₛ with hle | hge
  · exact hanti.antitoneOn ⟨hc.1, hle⟩ (right_mem_Icc.mpr hcₛ_mem.1.le) hle
  · exact hmono.monotoneOn (left_mem_Icc.mpr hcₛ_mem.2.le) ⟨hge, hc.2⟩ hge

private lemma f_lt_max_of_lt {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {s c₁ c₂ c₃ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hc₁ : 0 ≤ c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃) (hc₃ : c₃ ≤ 1) :
    f (s, c₂) < max (f (s, c₁)) (f (s, c₃)) := by
  obtain ⟨cₛ, _, _, _, hanti, hmono, _⟩ := cSlice_turning_point hf hs
  rcases le_or_gt c₂ cₛ with hle | hgt
  · exact lt_max_of_lt_left (hanti ⟨hc₁, h12.le.trans hle⟩ ⟨hc₁.trans h12.le, hle⟩ h12)
  · exact lt_max_of_lt_right (hmono ⟨hgt.le, h23.le.trans hc₃⟩ ⟨hgt.le.trans h23.le, hc₃⟩ h23)

private lemma f_cStar_eq_and_lt {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) :
    let c₀ := cStar f d₁
    let s₀ := sTan f d₁ c₀
    s₀ ∈ Ioo (0 : ℝ) 1 ∧ f (s₀, c₀) = vMin f d₁ * (s₀ + d₁) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, vMin f d₁ * (s₀ + d₁) ≤ f (s₀, c)) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, c ≠ c₀ → vMin f d₁ * (s₀ + d₁) < f (s₀, c)) := by
  obtain ⟨hc₀_mem, hvTan₀, _, hpc₀, _⟩ := vMin_and_cStar_spec hf hd1
  obtain ⟨hs₀_mem, _, _, _, _, _, hvTan_eq⟩ :=
    raySlope_unimodal hf hd1 (Ioo_subset_Icc_self hc₀_mem)
  let c₀ := cStar f d₁
  let s₀ := sTan f d₁ c₀
  have hfeq : f (s₀, c₀) = vMin f d₁ * (s₀ + d₁) := by
    have h := hvTan₀.symm.trans hvTan_eq; rw [raySlope_apply] at h
    exact ((eq_div_iff (by linarith [hs₀_mem.1] : s₀ + d₁ ≠ 0)).mp h).symm
  obtain ⟨cₛ, hcₛ_mem, hcₛ_neg, hcₛ_pos, hanti, hmono, hmin⟩ := cSlice_turning_point hf hs₀_mem
  have hc₀_eq : c₀ = cₛ := by
    rcases lt_trichotomy c₀ cₛ with hlt | heq | hgt
    · exact absurd hpc₀ (hcₛ_neg c₀ ⟨hc₀_mem.1, hlt⟩).ne
    · exact heq
    · exact absurd hpc₀ (hcₛ_pos c₀ ⟨hgt, hc₀_mem.2⟩).ne'
  refine ⟨hs₀_mem, hfeq, fun c hc ↦ hfeq ▸ hc₀_eq ▸ hmin c hc, fun c hc hne ↦ ?_⟩
  rw [← hfeq, hc₀_eq]
  rcases lt_or_gt_of_ne (hc₀_eq ▸ hne : c ≠ cₛ) with hlt | hgt
  · exact hanti ⟨hc.1, hlt.le⟩ (right_mem_Icc.mpr hcₛ_mem.1.le) hlt
  · exact hmono (left_mem_Icc.mpr hcₛ_mem.2.le) ⟨hgt.le, hc.2⟩ hgt

public section

/-- **Lemma 1 (`\label{lm:TypeI-III-no-trajectory}`, Type 0 & Type IV)**:
in `Type 0` (`v < 1 / (1 + d₁)`), every nullcline root on `c = c⁻` has `v < f_s(s, c⁻)`; in
`Type IV` (`min(vTan c⁺, vTan c⁻) < v`), at least one of `c = c⁺` or `c = c⁻` has no equilibrium. -/
theorem lemma1_type0_typeIV_no_saddle_pair {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ cPlus cMinus v : ℝ} (hd1 : 0 < d₁) (hcP0 : 0 ≤ cPlus) (hcPM : cPlus ≤ cMinus)
    (hcM1 : cMinus ≤ 1) (hv : 0 < v) :
    (v < 1 / (1 + d₁) →
      ∀ s ∈ Icc (0 : ℝ) 1, f (s, cMinus) = v * (s + d₁) → v < partialS f s cMinus) ∧
    (min (vTan f d₁ cPlus) (vTan f d₁ cMinus) < v →
      (¬ ∃ s ∈ Icc (0 : ℝ) 1, f (s, cPlus) = v * (s + d₁)) ∨
        (¬ ∃ s ∈ Icc (0 : ℝ) 1, f (s, cMinus) = v * (s + d₁))) := by
  have hcP_mem : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.trans hcM1⟩
  have hcM_mem : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM, hcM1⟩
  refine ⟨fun hv_lt1 s hs heq ↦ ?_, fun hv_gt ↦ ?_⟩
  · have hv_lt_tan : v < vTan f d₁ cMinus := hv_lt1.trans (one_div_one_add_lt_vTan hf hd1 hcM_mem)
    rcases nullcline_slice_dichotomy hf hd1 hcM_mem hv hs heq with
      ⟨rfl, _⟩ | ⟨hge1, _⟩ | ⟨_, rfl⟩
    · exact absurd hv_lt_tan (lt_irrefl _)
    · linarith
    · exact ((sLower_spec hf hd1 hcM_mem hv hv_lt_tan.le).2.2.2.2.1 hv_lt_tan).2
  · rcases min_lt_iff.mp hv_gt with hP | hM
    · refine Or.inl fun ⟨s, hs, heq⟩ ↦ ?_
      have hle := raySlope_le_vTan hf hd1 hcP_mem hs
      rw [raySlope_apply, heq, mul_div_cancel_right₀ _ (by linarith [hs.1])] at hle; linarith
    · refine Or.inr fun ⟨s, hs, heq⟩ ↦ ?_
      have hle := raySlope_le_vTan hf hd1 hcM_mem hs
      rw [raySlope_apply, heq, mul_div_cancel_right₀ _ (by linarith [hs.1])] at hle; linarith

/-- **Lemma 1 (`\label{lm:TypeI-III-no-trajectory}`, Type 0-I & Type I)**:
for `1 / (1 + d₁) ≤ v < vMin f d₁`, there exists a horizontal strip `(s₁, s₂) ⊂ (s⁺₁(v), s⁻₂(v))`
on which `sSlope < 0` across `(c⁺, c⁻)`, and consequently no saddle connection exists. -/
theorem lemma1_typeI_no_connection (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv_ge : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v)
    (hv_lt : v < vMin f (adsorptionChordSlope a cMinus cPlus)) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    (∃ s₁ s₂ : ℝ, sLower f d₁ cPlus v < s₁ ∧ s₁ < s₂ ∧ s₂ < sUpper f d₁ cMinus v ∧
      ∀ s ∈ Ioo s₁ s₂, ∀ c ∈ Ioo cPlus cMinus, sSlope sys f a A cMinus cPlus κ v (s, c) < 0) ∧
    ¬ HasSaddleConnection sys hf ha hA cMinus cPlus κ v := by
  let d₁ := adsorptionChordSlope a cMinus cPlus
  have hcPM : cPlus < cMinus := hcP_lt.trans hcM_gt
  have hd1 : 0 < d₁ := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have hcP_mem : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  have hcM_mem : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  obtain ⟨_, _, hvMin_gt1, _, hcStar_rest⟩ := vMin_and_cStar_spec hf hd1
  obtain ⟨hs₀_mem, _, hf_ge_cStar, _⟩ := f_cStar_eq_and_lt hf hd1
  let s₀ := sTan f d₁ (cStar f d₁)
  obtain ⟨hvP_gt, hsLP_min, _⟩ := hcStar_rest cPlus hcP_mem hcP_lt.ne
  obtain ⟨hvM_gt, _, hsUM_min⟩ := hcStar_rest cMinus hcM_mem hcM_gt.ne'
  have hsL_lt : sLower f d₁ cPlus v < s₀ :=
    ((strictMonoOn_sLower hf hd1 hcP_mem) ⟨hv, (hv_lt.trans hvP_gt).le⟩
      ⟨hv.trans hv_lt, hvP_gt.le⟩ hv_lt).trans hsLP_min
  have hsU_gt : s₀ < sUpper f d₁ cMinus v :=
    hsUM_min.trans ((strictAntiOn_sUpper hf hd1 hcM_mem) ⟨hv_ge, (hv_lt.trans hvM_gt).le⟩
      ⟨hvMin_gt1.le, hvM_gt.le⟩ hv_lt)
  have hsL_pos : 0 < sLower f d₁ cPlus v :=
    (sLower_spec hf hd1 hcP_mem hv (hv_lt.trans hvP_gt).le).1.1
  have hsU_le1 : sUpper f d₁ cMinus v ≤ 1 :=
    (sUpper_spec hf hd1 hcM_mem hv_ge (hv_lt.trans hvM_gt).le).1.2
  obtain ⟨s₁, s₂, hs₁_gt, hs₁_lt, hs₂_gt, hs₂_lt, hG⟩ := exists_strip_of_slice_pos
    (G := fun p ↦ f p - v * (p.1 + d₁))
    (hf.1.continuousOn.sub (continuousOn_const.mul (continuous_fst.continuousOn.add
      continuousOn_const))) hcP0 hcPM hcM1 hsL_pos.le hsU_le1 ⟨hsL_lt, hsU_gt⟩ fun c hc ↦ by
      dsimp only
      linarith [hf_ge_cStar c ⟨hcP0.trans hc.1, hc.2.trans hcM1⟩,
        mul_pos (sub_pos.mpr hv_lt) (by linarith [hs₀_mem.1] : 0 < s₀ + d₁)]
  have hstrip : ∀ s ∈ Ioo s₁ s₂, ∀ c ∈ Ioo cPlus cMinus,
      sSlope sys f a A cMinus cPlus κ v (s, c) < 0 := fun s hs c hc ↦
    (sSlope_neg_iff sys ha hA hcP0 hcPM hcM1 hκ hv
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ hc).mpr
      (sub_pos.mp (hG s hs c (Ioo_subset_Icc_self hc)))
  refine ⟨⟨s₁, s₂, hs₁_gt, hs₁_lt.trans hs₂_gt, hs₂_lt, hstrip⟩, ?_⟩
  rintro ⟨sInit, cInit, hcInit, _, hIoo, hPlus, hMinus⟩
  let S := orbitS sys hf ha hA cMinus cPlus κ v sInit cInit
  obtain ⟨c₁, hc₁_lt, hc₁_mem⟩ :=
    ((hPlus.eventually (Iio_mem_nhds hsL_lt)).and (Ioo_mem_nhdsGT hcPM)).exists
  obtain ⟨c₂, hc₂_gt, hc₂_mem⟩ :=
    ((hMinus.eventually (Ioi_mem_nhds hsU_gt)).and (Ioo_mem_nhdsLT hc₁_mem.2)).exists
  have hS_der : ∀ x ∈ Icc c₁ c₂, HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S x, x)) x :=
    fun x hx ↦ hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hv sInit hcInit
      ⟨hc₁_mem.1.trans_le hx.1, hx.2.trans_lt hc₂_mem.2⟩
      (Ioo_subset_Icc_self (hIoo x ⟨hc₁_mem.1.trans_le hx.1, hx.2.trans_lt hc₂_mem.2⟩))
  obtain ⟨cCross, hcCross, hScCross, _, hnonneg⟩ := exists_first_crossing_up hc₂_mem.1
    (fun x hx ↦ (hS_der x hx).continuousAt.continuousWithinAt) hc₁_lt hc₂_gt.le
  have hge := hnonneg _ (hS_der cCross (Ioc_subset_Icc_self hcCross))
  rw [hScCross] at hge
  exact (hstrip s₀ ⟨hs₁_lt, hs₂_gt⟩ cCross
    ⟨hc₁_mem.1.trans hcCross.1, hcCross.2.trans_lt hc₂_mem.2⟩).not_ge hge

end

private lemma exists_sSlope_vMin_bound (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ a₁ b₁ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (ha₁ : cPlus < a₁) (hab : a₁ ≤ b₁) (hb₁ : b₁ < cMinus) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    ∃ K > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc a₁ b₁,
      sSlope sys f a A cMinus cPlus κ (vMin f d₁) (s, c) ≤ K * |s - sTan f d₁ (cStar f d₁)| := by
  let d₁ := adsorptionChordSlope a cMinus cPlus
  let d₂ := adsorptionIntercept a cMinus cPlus
  let vm := vMin f d₁
  let s₀ := sTan f d₁ (cStar f d₁)
  obtain ⟨hd1, hchord, _⟩ := adsorption_chord_inequalities ha hcP0 hcPM hcM1
  obtain ⟨_, _, hvMin_gt1, _, _⟩ := vMin_and_cStar_spec hf hd1
  have hvm_pos : 0 < vm := lt_trans (by positivity) hvMin_gt1
  obtain ⟨hs₀_mem, _, hf_ge_cStar, _⟩ := f_cStar_eq_and_lt hf hd1
  have hF_cd : ContDiff ℝ 1 (extendFlux f) := (contDiff_extendFlux hf.1).of_le (by decide)
  obtain ⟨pmax, _, hpmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
    (hF_cd.continuous_fderiv one_ne_zero).norm.continuousOn
  let L₀ := ‖fderiv ℝ (extendFlux f) pmax‖
  have hL₀_nn : 0 ≤ L₀ := norm_nonneg _
  have hf_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      |f (s₀, c) - f (s, c)| ≤ L₀ * |s - s₀| := fun s hs c hc ↦ by
    have hconv :=
      (convex_Icc (0 : ℝ) 1 |>.prod (convex_Icc (0 : ℝ) 1)).norm_image_sub_le_of_norm_fderiv_le
        (fun q _ ↦ hF_cd.differentiable one_ne_zero q) (fun q hq ↦ hpmax hq)
        (x := (s₀, c)) ⟨Ioo_subset_Icc_self hs₀_mem, hc⟩ (y := (s, c)) ⟨hs, hc⟩
    rw [extendFlux_eq_on ⟨hs, hc⟩, extendFlux_eq_on ⟨Ioo_subset_Icc_self hs₀_mem, hc⟩] at hconv
    have hnorm : ‖(s, c) - (s₀, c)‖ = |s - s₀| := by
      change max ‖s - s₀‖ ‖c - c‖ = |s - s₀|; simp [Real.norm_eq_abs]
    rw [hnorm, Real.norm_eq_abs, abs_sub_comm] at hconv; exact hconv
  let D : ℝ × ℝ → ℝ := fun p ↦ A p * cFactor sys d₁ vm * (a p.2 + d₂ - d₁ * p.2)
  let Kset : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc a₁ b₁
  have hK_sub : Kset ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Subset.rfl (Icc_subset_Icc (hcP0.trans ha₁.le) (hb₁.le.trans hcM1))
  obtain ⟨qmin, hqmin, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(0, a₁), left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr hab⟩
    (((hA.1.continuousOn.mono hK_sub).mul continuousOn_const).mul
      (((ha.1.continuousOn.comp continuous_snd.continuousOn fun _ hq ↦ (hK_sub hq).2).add
        continuousOn_const).sub (continuousOn_const.mul continuous_snd.continuousOn)))
  have hmD : 0 < D qmin :=
    mul_pos (mul_pos (hA.2 qmin (hK_sub hqmin)) (cFactor_pos sys hd1 hvm_pos))
      (by linarith [hchord qmin.2 ⟨ha₁.trans_le hqmin.2.1, hqmin.2.2.trans_lt hb₁⟩])
  refine ⟨κ * (vm + L₀) / D qmin, div_pos (mul_pos hκ (by linarith)) hmD, fun s hs c hc ↦ ?_⟩
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans (ha₁.le.trans hc.1), hc.2.trans (hb₁.le.trans hcM1)⟩
  have hDq : D qmin ≤ D (s, c) := hmin ⟨hs, hc⟩
  have hnum_le : vm * (s + d₁) - f (s, c) ≤ (vm + L₀) * |s - s₀| := by
    have h2 : vm * (s - s₀) ≤ vm * |s - s₀| := mul_le_mul_of_nonneg_left (le_abs_self _) hvm_pos.le
    linarith [hf_ge_cStar c hc01, (le_abs_self _).trans (hf_lip s hs c hc01)]
  have hdiv_le : (vm * (s + d₁) - f (s, c)) / D (s, c) ≤ ((vm + L₀) * |s - s₀|) / D qmin :=
    (div_le_div_of_nonneg_right hnum_le (lt_of_lt_of_le hmD hDq).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (by linarith) (abs_nonneg _)) hmD hDq)
  rw [sSlope_def, show A (s, c) * cFactor sys d₁ vm * (d₁ * c - d₂ - a c) = -D (s, c) by
    dsimp [D]; ring, div_neg, ← neg_div, neg_sub]
  calc κ * ((vm * (s + d₁) - f (s, c)) / D (s, c))
      ≤ κ * (((vm + L₀) * |s - s₀|) / D qmin) := mul_le_mul_of_nonneg_left hdiv_le hκ.le
    _ = (κ * (vm + L₀) / D qmin) * |s - s₀| := by ring

private lemma gronwall_nonpos_of_deriv_le {h h' : ℝ → ℝ} {δ K : ℝ} (hδ : 0 < δ) (h0 : h 0 = 0)
    (hder : ∀ t ∈ Icc 0 δ, HasDerivAt h (h' t) t) (hbd : ∀ t ∈ Ioo 0 δ, h' t ≤ K * h t) :
    h δ ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * h t
  have hg : ∀ t ∈ Icc 0 δ, HasDerivAt g (Real.exp (-K * t) * (h' t - K * h t)) t := fun t ht ↦ by
    refine (((hasDerivAt_id' t).const_mul (-K)).exp.mul (hder t ht)).congr_deriv ?_
    ring
  have hanti : AntitoneOn g (Icc 0 δ) := antitoneOn_of_deriv_nonpos (convex_Icc 0 δ)
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hg t (Ioo_subset_Icc_self ht)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hbd t ht))
  have hle := hanti (left_mem_Icc.mpr hδ.le) (right_mem_Icc.mpr hδ.le) hδ.le
  dsimp only [g] at hle; rw [h0, mul_zero] at hle
  exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)

public section

/-- At `v = vMin f d₁` (`Type I-II`), any orbit in `[0, 1]` tending to `sLower c⁺ vMin` at `c⁺⁺`
passes strictly below `sTan(cStar)` at `c = cStar`. -/
theorem orbitS_lt_sTan_of_tendsto_sLower (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ s₀ c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hc₀ : c₀ ∈ Ioo cPlus cMinus)
    (hIcc : ∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ
      (vMin f (adsorptionChordSlope a cMinus cPlus)) s₀ c₀ c ∈ Icc (0 : ℝ) 1)
    (hPlus : Tendsto (orbitS sys hf ha hA cMinus cPlus κ
      (vMin f (adsorptionChordSlope a cMinus cPlus)) s₀ c₀) (𝓝[>] cPlus)
      (𝓝 (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus
        (vMin f (adsorptionChordSlope a cMinus cPlus))))) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    orbitS sys hf ha hA cMinus cPlus κ (vMin f d₁) s₀ c₀ (cStar f d₁) <
      sTan f d₁ (cStar f d₁) := by
  intro d₁
  let vm := vMin f d₁
  let cStarVal := cStar f d₁
  let sStarVal := sTan f d₁ cStarVal
  let S := orbitS sys hf ha hA cMinus cPlus κ vm s₀ c₀
  have hcPM : cPlus < cMinus := hcP_lt.trans hcM_gt
  have hd1 : 0 < d₁ := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  obtain ⟨_, _, hvMin_gt1, _, hcStar_rest⟩ := vMin_and_cStar_spec hf hd1
  have hvm_pos : 0 < vm := lt_trans (by positivity) hvMin_gt1
  obtain ⟨hsStar_mem, _, _, hf_gt_cStar⟩ := f_cStar_eq_and_lt hf hd1
  have hsLP_lt : sLower f d₁ cPlus vm < sStarVal :=
    (hcStar_rest cPlus ⟨hcP0, hcPM.le.trans hcM1⟩ hcP_lt.ne).2.1
  by_contra hge; push Not at hge
  obtain ⟨a₀, ha₀_lt, ha₀_mem⟩ :=
    ((hPlus.eventually (Iio_mem_nhds hsLP_lt)).and (Ioo_mem_nhdsGT hcP_lt)).exists
  have hS_der : ∀ x ∈ Icc a₀ cStarVal,
      HasDerivAt S (sSlope sys f a A cMinus cPlus κ vm (S x, x)) x :=
    fun x hx ↦ hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hvm_pos s₀ hc₀
      ⟨ha₀_mem.1.trans_le hx.1, hx.2.trans_lt hcM_gt⟩
      (hIcc x ⟨ha₀_mem.1.trans_le hx.1, hx.2.trans_lt hcM_gt⟩)
  obtain ⟨c₁, hc₁, hSc₁, hlt_before, hnonneg⟩ := exists_first_crossing_up ha₀_mem.2
    (fun x hx ↦ (hS_der x hx).continuousAt.continuousWithinAt) ha₀_lt hge
  have hc₁_eq : c₁ = cStarVal := le_antisymm hc₁.2 (le_of_not_gt fun hlt_c ↦ by
    have hneg := (sSlope_neg_iff sys ha hA hcP0 hcPM hcM1 hκ hvm_pos
      (p := (sStarVal, c₁)) (Ioo_subset_Icc_self hsStar_mem)
      ⟨ha₀_mem.1.trans hc₁.1, hlt_c.trans hcM_gt⟩).mpr
      (hf_gt_cStar c₁ ⟨hcP0.trans (ha₀_mem.1.trans hc₁.1).le, (hlt_c.trans hcM_gt).le.trans hcM1⟩
        hlt_c.ne)
    have hge0 := hnonneg _ (hS_der c₁ (Ioc_subset_Icc_self hc₁))
    rw [hSc₁] at hge0; exact hneg.not_ge hge0)
  rw [hc₁_eq] at hSc₁ hlt_before
  let δ := (cStarVal - a₀) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr ha₀_mem.2)
  obtain ⟨K, _, hK_bd⟩ := exists_sSlope_vMin_bound sys hf ha hA hcP0 hcPM hcM1 hκ
    (by dsimp only [δ]; linarith [ha₀_mem.1, ha₀_mem.2] : cPlus < cStarVal - δ)
    (by linarith : cStarVal - δ ≤ cStarVal) hcM_gt
  have hle_end := gronwall_nonpos_of_deriv_le (h := fun t ↦ sStarVal - S (cStarVal - t))
    (h' := fun t ↦ sSlope sys f a A cMinus cPlus κ vm (S (cStarVal - t), cStarVal - t))
    hδ (by rw [sub_zero, hSc₁, sub_self])
    (fun t ht ↦ by
      have hc_sub : HasDerivAt (fun y ↦ cStarVal - y) (-1) t :=
        ((hasDerivAt_const t cStarVal).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hcomp := (hS_der (cStarVal - t) ⟨by dsimp only [δ] at ht; linarith [ht.2],
        by linarith [ht.1]⟩).comp t hc_sub
      exact ((hasDerivAt_const t sStarVal).sub hcomp).congr_deriv (by ring))
    (fun t ht ↦ by
      have hlt_s := hlt_before (cStarVal - t) ⟨by dsimp only [δ] at ht; linarith [ht.2],
        by linarith [ht.1]⟩
      have hbd := hK_bd (S (cStarVal - t)) (hIcc (cStarVal - t)
        ⟨by dsimp only [δ] at ht; linarith [ha₀_mem.1, ht.2], by linarith [ht.1, hcM_gt]⟩)
        (cStarVal - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rwa [abs_of_nonpos (sub_nonpos.mpr hlt_s.le), neg_sub] at hbd)
  linarith [hlt_before (cStarVal - δ) ⟨by dsimp only [δ]; linarith [ha₀_mem.2], by linarith⟩]

/-- At `v = vMin f d₁` (`Type I-II`), any orbit in `[0, 1]` tending to `sUpper c⁻ vMin` at `c⁻⁻`
passes strictly above `sTan(cStar)` at `c = cStar`. -/
theorem sTan_lt_orbitS_of_tendsto_sUpper (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ s₀ c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hc₀ : c₀ ∈ Ioo cPlus cMinus)
    (hIcc : ∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ
      (vMin f (adsorptionChordSlope a cMinus cPlus)) s₀ c₀ c ∈ Icc (0 : ℝ) 1)
    (hMinus : Tendsto (orbitS sys hf ha hA cMinus cPlus κ
      (vMin f (adsorptionChordSlope a cMinus cPlus)) s₀ c₀) (𝓝[<] cMinus)
      (𝓝 (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus
        (vMin f (adsorptionChordSlope a cMinus cPlus))))) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    sTan f d₁ (cStar f d₁) <
      orbitS sys hf ha hA cMinus cPlus κ (vMin f d₁) s₀ c₀ (cStar f d₁) := by
  intro d₁
  let vm := vMin f d₁
  let cStarVal := cStar f d₁
  let sStarVal := sTan f d₁ cStarVal
  let S := orbitS sys hf ha hA cMinus cPlus κ vm s₀ c₀
  have hcPM : cPlus < cMinus := hcP_lt.trans hcM_gt
  have hd1 : 0 < d₁ := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  obtain ⟨_, _, hvMin_gt1, _, hcStar_rest⟩ := vMin_and_cStar_spec hf hd1
  have hvm_pos : 0 < vm := lt_trans (by positivity) hvMin_gt1
  obtain ⟨hsStar_mem, _, _, hf_gt_cStar⟩ := f_cStar_eq_and_lt hf hd1
  have hsUM_gt : sStarVal < sUpper f d₁ cMinus vm :=
    (hcStar_rest cMinus ⟨hcP0.trans hcPM.le, hcM1⟩ hcM_gt.ne').2.2
  by_contra hle; push Not at hle
  obtain ⟨b₀, hb₀_gt, hb₀_mem⟩ :=
    ((hMinus.eventually (Ioi_mem_nhds hsUM_gt)).and (Ioo_mem_nhdsLT hcM_gt)).exists
  have hS_der : ∀ x ∈ Icc cStarVal b₀,
      HasDerivAt S (sSlope sys f a A cMinus cPlus κ vm (S x, x)) x :=
    fun x hx ↦ hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hvm_pos s₀ hc₀
      ⟨hcP_lt.trans_le hx.1, hx.2.trans_lt hb₀_mem.2⟩
      (hIcc x ⟨hcP_lt.trans_le hx.1, hx.2.trans_lt hb₀_mem.2⟩)
  obtain ⟨c₁, hc₁, hSc₁, hgt_after, hnonneg⟩ := exists_last_crossing_up hb₀_mem.1
    (fun x hx ↦ (hS_der x hx).continuousAt.continuousWithinAt) hle hb₀_gt
  have hc₁_eq : c₁ = cStarVal := le_antisymm (le_of_not_gt fun hgt_c ↦ by
    have hneg := (sSlope_neg_iff sys ha hA hcP0 hcPM hcM1 hκ hvm_pos
      (p := (sStarVal, c₁)) (Ioo_subset_Icc_self hsStar_mem)
      ⟨hcP_lt.trans hgt_c, hc₁.2.trans hb₀_mem.2⟩).mpr
      (hf_gt_cStar c₁ ⟨hcP0.trans (hcP_lt.trans hgt_c).le, (hc₁.2.trans hb₀_mem.2).le.trans hcM1⟩
        hgt_c.ne')
    have hge0 := hnonneg _ (hS_der c₁ (Ico_subset_Icc_self hc₁))
    rw [hSc₁] at hge0; exact hneg.not_ge hge0) hc₁.1
  rw [hc₁_eq] at hSc₁ hgt_after
  let δ := (b₀ - cStarVal) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hb₀_mem.1)
  obtain ⟨K, _, hK_bd⟩ := exists_sSlope_vMin_bound sys hf ha hA hcP0 hcPM hcM1 hκ
    hcP_lt (by linarith : cStarVal ≤ cStarVal + δ)
    (by dsimp only [δ]; linarith [hb₀_mem.1, hb₀_mem.2])
  have hle_end := gronwall_nonpos_of_deriv_le (h := fun t ↦ S (cStarVal + t) - sStarVal)
    (h' := fun t ↦ sSlope sys f a A cMinus cPlus κ vm (S (cStarVal + t), cStarVal + t))
    hδ (by rw [add_zero, hSc₁, sub_self])
    (fun t ht ↦ by
      have hc_add : HasDerivAt (fun y ↦ cStarVal + y) 1 t :=
        ((hasDerivAt_const t cStarVal).add (hasDerivAt_id' t)).congr_deriv (by ring)
      have hcomp := (hS_der (cStarVal + t) ⟨by linarith [ht.1],
        by dsimp only [δ] at ht; linarith [ht.2]⟩).comp t hc_add
      exact (hcomp.sub (hasDerivAt_const t sStarVal)).congr_deriv (by ring))
    (fun t ht ↦ by
      have hgt_s := hgt_after (cStarVal + t) ⟨by linarith [ht.1],
        by dsimp only [δ] at ht; linarith [ht.2]⟩
      have hbd := hK_bd (S (cStarVal + t)) (hIcc (cStarVal + t)
        ⟨by linarith [hcP_lt, ht.1], by dsimp only [δ] at ht; linarith [ht.2, hb₀_mem.2]⟩)
        (cStarVal + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rwa [abs_of_nonneg (sub_nonneg.mpr hgt_s.le)] at hbd)
  linarith [hgt_after (cStarVal + δ) ⟨by linarith, by dsimp only [δ]; linarith [hb₀_mem.1]⟩]

/-- **Borderline Portrait `Type I-II` (`v = vMin f d₁`)**:
strict separation `S(c_*) < sTan(c_*)` for orbits entering `u⁺₁(vMin)` and `sTan(c_*) < S(c_*)`
for orbits leaving `u⁻₂(vMin)`, ruling out any saddle connection at `v = vMin`. -/
theorem typeI_II_no_connection (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    let vm := vMin f d₁
    (∀ s₀ c₀ : ℝ, c₀ ∈ Ioo cPlus cMinus →
      (∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ vm s₀ c₀ c ∈ Ioo (0 : ℝ) 1) →
      Tendsto (orbitS sys hf ha hA cMinus cPlus κ vm s₀ c₀) (𝓝[>] cPlus)
        (𝓝 (sLower f d₁ cPlus vm)) →
      orbitS sys hf ha hA cMinus cPlus κ vm s₀ c₀ (cStar f d₁) < sTan f d₁ (cStar f d₁)) ∧
    (∀ s₀ c₀ : ℝ, c₀ ∈ Ioo cPlus cMinus →
      (∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ vm s₀ c₀ c ∈ Ioo (0 : ℝ) 1) →
      Tendsto (orbitS sys hf ha hA cMinus cPlus κ vm s₀ c₀) (𝓝[<] cMinus)
        (𝓝 (sUpper f d₁ cMinus vm)) →
      sTan f d₁ (cStar f d₁) < orbitS sys hf ha hA cMinus cPlus κ vm s₀ c₀ (cStar f d₁)) ∧
    ¬ HasSaddleConnection sys hf ha hA cMinus cPlus κ vm := by
  refine ⟨fun s₀ c₀ hc₀ hIoo hP ↦ orbitS_lt_sTan_of_tendsto_sLower sys hf ha hA
      hcP0 hcP_lt hcM_gt hcM1 hκ hc₀ (fun c hc ↦ Ioo_subset_Icc_self (hIoo c hc)) hP,
    fun s₀ c₀ hc₀ hIoo hM ↦ sTan_lt_orbitS_of_tendsto_sUpper sys hf ha hA
      hcP0 hcP_lt hcM_gt hcM1 hκ hc₀ (fun c hc ↦ Ioo_subset_Icc_self (hIoo c hc)) hM, ?_⟩
  rintro ⟨s₀, c₀, hc₀, _, hIoo, hP, hM⟩
  exact ((orbitS_lt_sTan_of_tendsto_sLower sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hc₀
    (fun c hc ↦ Ioo_subset_Icc_self (hIoo c hc)) hP).trans
    (sTan_lt_orbitS_of_tendsto_sUpper sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hc₀
      (fun c hc ↦ Ioo_subset_Icc_self (hIoo c hc)) hM)).false

/-- **Lemma 1 (`\label{lm:TypeI-III-no-trajectory}`, Type III & Type III-IV)**:
whenever `sUpper f d₁ c⁻ v < sLower f d₁ c⁺ v` with `1 / (1 + d₁) ≤ v ≤ min(vTan c⁺, vTan c⁻)`,
there exists a horizontal strip `(s₁, s₂) ⊂ (s⁻₂(v), s⁺₁(v))` on which `0 < sSlope` across
`(c⁺, c⁻)`, and consequently no saddle connection exists. -/
theorem lemma1_typeIII_no_connection (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv_ge : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v)
    (hv_le : v ≤ min (vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
      (vTan f (adsorptionChordSlope a cMinus cPlus) cMinus))
    (hUL : sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v <
      sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    (∃ s₁ s₂ : ℝ, sUpper f d₁ cMinus v < s₁ ∧ s₁ < s₂ ∧ s₂ < sLower f d₁ cPlus v ∧
      ∀ s ∈ Ioo s₁ s₂, ∀ c ∈ Ioo cPlus cMinus, 0 < sSlope sys f a A cMinus cPlus κ v (s, c)) ∧
    ¬ HasSaddleConnection sys hf ha hA cMinus cPlus κ v := by
  let d₁ := adsorptionChordSlope a cMinus cPlus
  have hd1 : 0 < d₁ := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have hcP_mem : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  have hcM_mem : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  have hLP := sLower_spec hf hd1 hcP_mem hv (hv_le.trans (min_le_left _ _))
  have hUM := sUpper_spec hf hd1 hcM_mem hv_ge (hv_le.trans (min_le_right _ _))
  have hsUM_pos : 0 < sUpper f d₁ cMinus v :=
    (raySlope_unimodal hf hd1 hcM_mem).1.1.trans_le hUM.1.1
  have hsLP_lt1 : sLower f d₁ cPlus v < 1 :=
    hLP.1.2.trans_lt (raySlope_unimodal hf hd1 hcP_mem).1.2
  let sMid := (sUpper f d₁ cMinus v + sLower f d₁ cPlus v) / 2
  have hsMid_bet : sMid ∈ Ioo (sUpper f d₁ cMinus v) (sLower f d₁ cPlus v) :=
    ⟨by dsimp only [sMid]; linarith, by dsimp only [sMid]; linarith⟩
  have hsMid_Ioo : sMid ∈ Ioo (0 : ℝ) 1 := ⟨hsUM_pos.trans hsMid_bet.1, hsMid_bet.2.trans hsLP_lt1⟩
  have hfP : f (sMid, cPlus) < v * (sMid + d₁) := hLP.2.2.2.1 sMid ⟨hsMid_Ioo.1.le, hsMid_bet.2⟩
  have hfM : f (sMid, cMinus) < v * (sMid + d₁) := hUM.2.2.2.1 sMid ⟨hsMid_bet.1, hsMid_Ioo.2.le⟩
  obtain ⟨s₁, s₂, hs₁_gt, hs₁_lt, hs₂_gt, hs₂_lt, hG⟩ := exists_strip_of_slice_pos
    (G := fun p ↦ v * (p.1 + d₁) - f p)
    ((continuousOn_const.mul (continuous_fst.continuousOn.add continuousOn_const)).sub
      hf.1.continuousOn) hcP0 hcPM hcM1 hsUM_pos.le hsLP_lt1.le hsMid_bet fun c hc ↦ by
      dsimp only
      rcases eq_or_lt_of_le hc.1 with rfl | hgt
      · exact sub_pos.mpr hfP
      · rcases eq_or_lt_of_le hc.2 with rfl | hlt
        · exact sub_pos.mpr hfM
        · exact sub_pos.mpr ((f_lt_max_of_lt hf hsMid_Ioo hcP0 hgt hlt hcM1).trans (max_lt hfP hfM))
  have hstrip : ∀ s ∈ Ioo s₁ s₂, ∀ c ∈ Ioo cPlus cMinus,
      0 < sSlope sys f a A cMinus cPlus κ v (s, c) := fun s hs c hc ↦
    (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ hc).mpr
      (sub_pos.mp (hG s hs c (Ioo_subset_Icc_self hc)))
  refine ⟨⟨s₁, s₂, hs₁_gt, hs₁_lt.trans hs₂_gt, hs₂_lt, hstrip⟩, ?_⟩
  rintro ⟨sInit, cInit, hcInit, _, hIoo, hPlus, hMinus⟩
  let S := orbitS sys hf ha hA cMinus cPlus κ v sInit cInit
  obtain ⟨c₁, hc₁_gt, hc₁_mem⟩ :=
    ((hPlus.eventually (Ioi_mem_nhds hsMid_bet.2)).and (Ioo_mem_nhdsGT hcPM)).exists
  obtain ⟨c₂, hc₂_lt, hc₂_mem⟩ :=
    ((hMinus.eventually (Iio_mem_nhds hsMid_bet.1)).and (Ioo_mem_nhdsLT hc₁_mem.2)).exists
  have hS_der : ∀ x ∈ Icc c₁ c₂, HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S x, x)) x :=
    fun x hx ↦ hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hv sInit hcInit
      ⟨hc₁_mem.1.trans_le hx.1, hx.2.trans_lt hc₂_mem.2⟩
      (Ioo_subset_Icc_self (hIoo x ⟨hc₁_mem.1.trans_le hx.1, hx.2.trans_lt hc₂_mem.2⟩))
  obtain ⟨cCross, hcCross, hScCross, _, hnonpos⟩ := exists_first_crossing_down hc₂_mem.1
    (fun x hx ↦ (hS_der x hx).continuousAt.continuousWithinAt) hc₁_gt hc₂_lt.le
  have hle := hnonpos _ (hS_der cCross (Ioc_subset_Icc_self hcCross))
  rw [hScCross] at hle
  exact (hstrip sMid ⟨hs₁_lt, hs₂_gt⟩ cCross
    ⟨hc₁_mem.1.trans hcCross.1, hcCross.2.trans_lt hc₂_mem.2⟩).not_ge hle

end

end Lemma1AndBorders

/-! ### 3. Proposition 2 D (`\label{prop_half_trajectories}` D) and `Type II-III` Non-Existence -/

section Prop2D

private lemma exists_left_gt_of_hasDerivAt_neg {g : ℝ → ℝ} {a x₀ d : ℝ}
    (ha : a < x₀) (hd : HasDerivAt g d x₀) (hneg : d < 0) :
    ∃ x ∈ Ioo a x₀, g x₀ < g x := by
  obtain ⟨t, ht_sl, ht_Ioo⟩ := ((hd.tendsto_slope_zero_left.eventually (Iio_mem_nhds hneg)).and
    (Ioo_mem_nhdsLT (sub_neg.mpr ha))).exists
  rw [smul_eq_mul, mul_neg_iff] at ht_sl
  rcases ht_sl with ⟨hpos, _⟩ | ⟨_, hsub⟩
  · exact absurd hpos (inv_neg''.mpr ht_Ioo.2).not_gt
  · exact ⟨x₀ + t, ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩, by linarith⟩

private lemma exists_right_gt_of_hasDerivAt_pos {g : ℝ → ℝ} {x₀ b d : ℝ}
    (hb : x₀ < b) (hd : HasDerivAt g d x₀) (hpos : 0 < d) :
    ∃ x ∈ Ioo x₀ b, g x₀ < g x := by
  obtain ⟨t, ht_sl, ht_Ioo⟩ := ((hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)).and
    (Ioo_mem_nhdsGT (sub_pos.mpr hb))).exists
  rw [smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr ht_Ioo.1)] at ht_sl
  exact ⟨x₀ + t, ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩, by linarith⟩

public section

/-- **Proposition 2 D (`\label{prop_half_trajectories}` D)**:
any trajectory in `Ω` connecting `u⁻₂(v)` to `u⁺₁(v)` forces `vMin f d₁ < v` and
`sLower f d₁ c⁺ v < sUpper f d₁ c⁻ v`, has strictly positive orbital slope `s'(c) > 0` on
`(c⁺, c⁻)`, is strictly increasing on `(c⁺, c⁻)`, and stays in `(sLower c⁺ v, sUpper c⁻ v)`. -/
theorem prop2_D (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v s₀ c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv_ge : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v)
    (hv_le : v ≤ min (vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
      (vTan f (adsorptionChordSlope a cMinus cPlus) cMinus))
    (hconn : IsConnectingOrbit sys hf ha hA cMinus cPlus κ v
      (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v)
      (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v) s₀ c₀) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    let S := orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀
    (vMin f d₁ < v ∧ sLower f d₁ cPlus v < sUpper f d₁ cMinus v) ∧
    (∀ c ∈ Ioo cPlus cMinus, 0 < sSlope sys f a A cMinus cPlus κ v (S c, c)) ∧
    StrictMonoOn S (Ioo cPlus cMinus) ∧
    (∀ c ∈ Ioo cPlus cMinus, S c ∈ Ioo (sLower f d₁ cPlus v) (sUpper f d₁ cMinus v)) := by
  let d₁ := adsorptionChordSlope a cMinus cPlus
  let sMinus := sUpper f d₁ cMinus v
  let sPlus := sLower f d₁ cPlus v
  let S := orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀
  have hcPM : cPlus < cMinus := hcP_lt.trans hcM_gt
  have hd1 : 0 < d₁ := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have hcP_mem : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  have hcM_mem : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  have hhas : HasSaddleConnection sys hf ha hA cMinus cPlus κ v := ⟨s₀, c₀, hconn⟩
  rcases hconn with ⟨hc₀, _, hIoo, hPlus, hMinus⟩
  have hv_gt_min : vMin f d₁ < v := by
    rcases lt_trichotomy v (vMin f d₁) with hlt | rfl | hgt
    · exact False.elim
        ((lemma1_typeI_no_connection sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hv_ge hlt).2 hhas)
    · exact False.elim
        ((typeI_II_no_connection sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ).2.2 hhas)
    · exact hgt
  have hsPM_le : sPlus ≤ sMinus := le_of_not_gt fun hgt ↦
    (lemma1_typeIII_no_connection sys hf ha hA hcP0 hcPM hcM1 hκ hv_ge hv_le hgt).2 hhas
  have hLP := sLower_spec hf hd1 hcP_mem hv (hv_le.trans (min_le_left _ _))
  have hUM := sUpper_spec hf hd1 hcM_mem hv_ge (hv_le.trans (min_le_right _ _))
  have hS_der : ∀ x ∈ Ioo cPlus cMinus,
      HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S x, x)) x :=
    fun x hx ↦ hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hv s₀ hc₀ hx
      (Ioo_subset_Icc_self (hIoo x hx))
  have hf_le_sl : ∀ {s x : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo cPlus cMinus),
      0 ≤ sSlope sys f a A cMinus cPlus κ v (s, x) → f (s, x) ≤ v * (s + d₁) :=
    fun {s x} hs hx hge ↦ le_of_not_gt fun h ↦ ((sSlope_neg_iff sys ha hA hcP0 hcPM hcM1 hκ hv
      (p := (s, x)) (Ioo_subset_Icc_self hs) hx).mpr h).not_ge hge
  have hf_ge_sl : ∀ {s x : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo cPlus cMinus),
      sSlope sys f a A cMinus cPlus κ v (s, x) ≤ 0 → v * (s + d₁) ≤ f (s, x) :=
    fun {s x} hs hx hle ↦ le_of_not_gt fun h ↦ ((sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv
      (p := (s, x)) (Ioo_subset_Icc_self hs) hx).mpr h).not_ge hle
  have hcross_L_up : ∀ {L c₁ : ℝ} (hL : L ∈ Ioo (0 : ℝ) 1) (hc₁ : c₁ ∈ Ioo cPlus cMinus),
      sPlus < L → L < S c₁ → ∃ x ∈ Ioo cPlus c₁, f (L, x) ≤ v * (L + d₁) :=
    fun {L c₁} hL hc₁ hPL hLc ↦ by
      obtain ⟨a₀, ha₀_lt, ha₀_mem⟩ :=
        ((hPlus.eventually (Iio_mem_nhds hPL)).and (Ioo_mem_nhdsGT hc₁.1)).exists
      obtain ⟨x, hx, hSx, _, hd⟩ := exists_first_crossing_up ha₀_mem.2 (fun x hx ↦
        (hS_der x ⟨ha₀_mem.1.trans_le hx.1, hx.2.trans_lt hc₁.2⟩).continuousAt.continuousWithinAt)
        ha₀_lt hLc.le
      have hx_lt : x < c₁ := lt_of_le_of_ne hx.2 fun e ↦ hLc.ne (e ▸ hSx).symm
      have hx_Ioo : x ∈ Ioo cPlus cMinus := ⟨ha₀_mem.1.trans hx.1, hx_lt.trans hc₁.2⟩
      have hd' := hd _ (hS_der x hx_Ioo); rw [hSx] at hd'
      exact ⟨x, ⟨hx_Ioo.1, hx_lt⟩, hf_le_sl hL hx_Ioo hd'⟩
  have hcross_R_up : ∀ {L c₁ : ℝ} (hL : L ∈ Ioo (0 : ℝ) 1) (hc₁ : c₁ ∈ Ioo cPlus cMinus),
      L < sMinus → S c₁ < L → ∃ x ∈ Ioo c₁ cMinus, f (L, x) ≤ v * (L + d₁) :=
    fun {L c₁} hL hc₁ hLM hcL ↦ by
      obtain ⟨b₀, hb₀_gt, hb₀_mem⟩ :=
        ((hMinus.eventually (Ioi_mem_nhds hLM)).and (Ioo_mem_nhdsLT hc₁.2)).exists
      obtain ⟨x, hx, hSx, _, hd⟩ := exists_first_crossing_up hb₀_mem.1 (fun x hx ↦
        (hS_der x ⟨hc₁.1.trans_le hx.1, hx.2.trans_lt hb₀_mem.2⟩).continuousAt.continuousWithinAt)
        hcL hb₀_gt.le
      have hx_Ioo : x ∈ Ioo cPlus cMinus := ⟨hc₁.1.trans hx.1, hx.2.trans_lt hb₀_mem.2⟩
      have hd' := hd _ (hS_der x hx_Ioo); rw [hSx] at hd'
      exact ⟨x, ⟨hx.1, hx_Ioo.2⟩, hf_le_sl hL hx_Ioo hd'⟩
  have hS_le_sMinus : ∀ c ∈ Ioo cPlus cMinus, S c ≤ sMinus := fun c₁ hc₁ ↦
    le_of_not_gt fun hgt ↦ by
      let s₁ := (sMinus + S c₁) / 2
      have hs₁ : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [s₁]; linarith [hLP.1.1, hsPM_le],
        by dsimp only [s₁]; linarith [(hIoo c₁ hc₁).2]⟩
      obtain ⟨x₁, hx₁, hf1⟩ := hcross_L_up hs₁ hc₁ (by dsimp only [s₁]; linarith)
        (by dsimp only [s₁]; linarith)
      obtain ⟨b₀, hb₀_lt, hb₀_mem⟩ := ((hMinus.eventually
        (Iio_mem_nhds (by dsimp only [s₁]; linarith : sMinus < s₁))).and
        (Ioo_mem_nhdsLT hc₁.2)).exists
      obtain ⟨x₂, hx₂, hSx₂, _, hd₂⟩ := exists_first_crossing_down hb₀_mem.1 (fun x hx ↦
        (hS_der x ⟨hc₁.1.trans_le hx.1, hx.2.trans_lt hb₀_mem.2⟩).continuousAt.continuousWithinAt)
        (by dsimp only [s₁]; linarith) hb₀_lt.le
      have hx₂_Ioo : x₂ ∈ Ioo cPlus cMinus := ⟨hc₁.1.trans hx₂.1, hx₂.2.trans_lt hb₀_mem.2⟩
      have hd2' := hd₂ _ (hS_der x₂ hx₂_Ioo); rw [hSx₂] at hd2'
      linarith [hf_ge_sl hs₁ hx₂_Ioo hd2', f_lt_max_of_lt hf hs₁ (hcP0.trans hx₁.1.le)
        (hx₁.2.trans hx₂.1) hx₂_Ioo.2 hcM1,
        max_le hf1 (hUM.2.2.2.1 s₁ ⟨by dsimp only [s₁]; linarith, hs₁.2.le⟩).le]
  have hsPlus_le_S : ∀ c ∈ Ioo cPlus cMinus, sPlus ≤ S c := fun c₁ hc₁ ↦
    le_of_not_gt fun hlt ↦ by
      let s₁ := (S c₁ + sPlus) / 2
      have hs₁ : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [s₁]; linarith [(hIoo c₁ hc₁).1],
        by dsimp only [s₁]; linarith [hLP.1.2, (raySlope_unimodal hf hd1 hcP_mem).1.2]⟩
      obtain ⟨x₂, hx₂, hf2⟩ := hcross_R_up hs₁ hc₁ (by dsimp only [s₁]; linarith)
        (by dsimp only [s₁]; linarith)
      obtain ⟨a₀, ha₀_gt, ha₀_mem⟩ := ((hPlus.eventually
        (Ioi_mem_nhds (by dsimp only [s₁]; linarith : s₁ < sPlus))).and
        (Ioo_mem_nhdsGT hc₁.1)).exists
      obtain ⟨x₁, hx₁, hSx₁, _, hd₁⟩ := exists_first_crossing_down ha₀_mem.2 (fun x hx ↦
        (hS_der x ⟨ha₀_mem.1.trans_le hx.1, hx.2.trans_lt hc₁.2⟩).continuousAt.continuousWithinAt)
        ha₀_gt (by dsimp only [s₁]; linarith)
      have hx₁_lt : x₁ < c₁ := lt_of_le_of_ne hx₁.2 fun e ↦
        (by dsimp only [s₁]; linarith : S c₁ < s₁).ne (e ▸ hSx₁)
      have hx₁_Ioo : x₁ ∈ Ioo cPlus cMinus := ⟨ha₀_mem.1.trans hx₁.1, hx₁_lt.trans hc₁.2⟩
      have hd1' := hd₁ _ (hS_der x₁ hx₁_Ioo); rw [hSx₁] at hd1'
      linarith [hf_ge_sl hs₁ hx₁_Ioo hd1', f_lt_max_of_lt hf hs₁ hcP0 hx₁_Ioo.1
        (hx₁_lt.trans hx₂.1) (hx₂.2.le.trans hcM1),
        max_le (hLP.2.2.2.1 s₁ ⟨hs₁.1.le, by dsimp only [s₁]; linarith⟩).le hf2]
  have hsl_nonneg : ∀ c ∈ Ioo cPlus cMinus, 0 ≤ sSlope sys f a A cMinus cPlus κ v (S c, c) :=
    fun c₁ hc₁ ↦ le_of_not_gt fun hneg ↦ by
      let y₁ := S c₁
      have hy₁ : y₁ ∈ Ioo (0 : ℝ) 1 := hIoo c₁ hc₁
      obtain ⟨a₀, ha₀_mem, ha₀_gt⟩ := exists_left_gt_of_hasDerivAt_neg hc₁.1 (hS_der c₁ hc₁) hneg
      obtain ⟨b₀, hb₀_mem, hb₀_lt⟩ :=
        exists_right_gt_of_hasDerivAt_pos hc₁.2 (hS_der c₁ hc₁).neg (neg_pos.mpr hneg)
      have hSb : S b₀ < y₁ := neg_lt_neg_iff.mp hb₀_lt
      obtain ⟨x₁, hx₁, hf1⟩ := hcross_L_up hy₁ ⟨ha₀_mem.1, ha₀_mem.2.trans hc₁.2⟩
        ((hsPlus_le_S b₀ ⟨hc₁.1.trans hb₀_mem.1, hb₀_mem.2⟩).trans_lt hSb) ha₀_gt
      obtain ⟨x₂, hx₂, hf2⟩ := hcross_R_up hy₁ ⟨hc₁.1.trans hb₀_mem.1, hb₀_mem.2⟩
        (ha₀_gt.trans_le (hS_le_sMinus a₀ ⟨ha₀_mem.1, ha₀_mem.2.trans hc₁.2⟩)) hSb
      linarith [(sSlope_neg_iff sys ha hA hcP0 hcPM hcM1 hκ hv (p := (y₁, c₁))
          (Ioo_subset_Icc_self hy₁) hc₁).mp hneg,
        f_lt_max_of_lt hf hy₁ (hcP0.trans hx₁.1.le) (hx₁.2.trans ha₀_mem.2)
          (hb₀_mem.1.trans hx₂.1) (hx₂.2.le.trans hcM1), max_le hf1 hf2]
  have hsl_pos : ∀ c ∈ Ioo cPlus cMinus, 0 < sSlope sys f a A cMinus cPlus κ v (S c, c) :=
    fun c₁ hc₁ ↦ lt_of_le_of_ne (hsl_nonneg c₁ hc₁) fun heq0 ↦ by
      let y₁ := S c₁
      have hy₁ : y₁ ∈ Ioo (0 : ℝ) 1 := hIoo c₁ hc₁
      have hc₁_Ioo : c₁ ∈ Ioo (0 : ℝ) 1 := ⟨hcP0.trans_lt hc₁.1, hc₁.2.trans_le hcM1⟩
      have hf_eq : f (y₁, c₁) = v * (y₁ + d₁) :=
        le_antisymm (hf_le_sl hy₁ hc₁ heq0.le) (hf_ge_sl hy₁ hc₁ heq0.ge)
      obtain ⟨cₛ, _, hcₛ_neg, hcₛ_pos, _, _, hmin_c⟩ := cSlice_turning_point hf hy₁
      obtain ⟨hcStar_Ioo, hvTan_cStar, _, _, _⟩ := vMin_and_cStar_spec hf hd1
      have hf_cStar_le : f (y₁, cStar f d₁) ≤ vMin f d₁ * (y₁ + d₁) := by
        have hle := raySlope_le_vTan hf hd1 (Ioo_subset_Icc_self hcStar_Ioo)
          (Ioo_subset_Icc_self hy₁)
        rwa [hvTan_cStar, raySlope_apply, div_le_iff₀ (by linarith [hy₁.1])] at hle
      have hc₁_ne_cₛ : c₁ ≠ cₛ := fun heq_cs ↦ by
        have h1 := hmin_c (cStar f d₁) (Ioo_subset_Icc_self hcStar_Ioo)
        rw [← heq_cs] at h1
        linarith [mul_lt_mul_of_pos_right hv_gt_min (by linarith [hy₁.1] : 0 < y₁ + d₁)]
      have hS0 : HasDerivAt S 0 c₁ := heq0 ▸ hS_der c₁ hc₁
      have hf_diff : DifferentiableAt ℝ f (S c₁, c₁) :=
        (hf.1.differentiableOn (by decide) (S c₁, c₁)
          ⟨Ioo_subset_Icc_self hy₁, Ioo_subset_Icc_self hc₁_Ioo⟩).differentiableAt
          (prod_mem_nhds (Icc_mem_nhds hy₁.1 hy₁.2) (Icc_mem_nhds hc₁_Ioo.1 hc₁_Ioo.2))
      have hpc_eq : fderiv ℝ f (S c₁, c₁) (0, 1) = partialC f y₁ c₁ := by
        have hslice := HasFDerivAt.comp_hasDerivAt (f := fun y ↦ (S c₁, y)) c₁ hf_diff.hasFDerivAt
          ((hasDerivAt_const c₁ (S c₁)).prodMk (hasDerivAt_id' c₁))
        rw [partialC_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hc₁_Ioo.1 hc₁_Ioo.2)]
        exact hslice.deriv.symm
      let G : ℝ → ℝ := fun x ↦ f (S x, x) - v * (S x + d₁)
      have hG_der : HasDerivAt G (partialC f y₁ c₁) c₁ := by
        have h1 : HasDerivAt (fun x ↦ f (S x, x)) (partialC f y₁ c₁) c₁ := hpc_eq ▸
          HasFDerivAt.comp_hasDerivAt (f := fun x ↦ (S x, x)) c₁ hf_diff.hasFDerivAt
            (hS0.prodMk (hasDerivAt_id' c₁))
        refine (h1.sub ((hS0.add (hasDerivAt_const c₁ d₁)).const_mul v)).congr_deriv ?_
        ring
      have hGc₁ : G c₁ = 0 := sub_eq_zero.mpr hf_eq
      rcases lt_or_gt_of_ne hc₁_ne_cₛ with hlt_cs | hgt_cs
      · obtain ⟨x, hx, hGx⟩ := exists_left_gt_of_hasDerivAt_neg hc₁.1 hG_der
          (hcₛ_neg c₁ ⟨hc₁_Ioo.1, hlt_cs⟩)
        rw [hGc₁] at hGx
        exact (hf_le_sl (hIoo x ⟨hx.1, hx.2.trans hc₁.2⟩) ⟨hx.1, hx.2.trans hc₁.2⟩
          (hsl_nonneg x ⟨hx.1, hx.2.trans hc₁.2⟩)).not_gt (sub_pos.mp hGx)
      · obtain ⟨x, hx, hGx⟩ := exists_right_gt_of_hasDerivAt_pos hc₁.2 hG_der
          (hcₛ_pos c₁ ⟨hgt_cs, hc₁_Ioo.2⟩)
        rw [hGc₁] at hGx
        exact (hf_le_sl (hIoo x ⟨hc₁.1.trans hx.1, hx.2⟩) ⟨hc₁.1.trans hx.1, hx.2⟩
          (hsl_nonneg x ⟨hc₁.1.trans hx.1, hx.2⟩)).not_gt (sub_pos.mp hGx)
  have hS_mono : StrictMonoOn S (Ioo cPlus cMinus) :=
    strictMonoOn_of_deriv_pos (convex_Ioo cPlus cMinus)
      (fun x hx ↦ (hS_der x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ioo] at hx; rw [(hS_der x hx).deriv]; exact hsl_pos x hx
  have hS_bounds : ∀ c ∈ Ioo cPlus cMinus, S c ∈ Ioo sPlus sMinus := fun c hc ↦ by
    have h1 : (cPlus + c) / 2 ∈ Ioo cPlus c := ⟨by linarith [hc.1], by linarith [hc.1]⟩
    have h2 : (c + cMinus) / 2 ∈ Ioo c cMinus := ⟨by linarith [hc.2], by linarith [hc.2]⟩
    exact ⟨(hsPlus_le_S _ ⟨h1.1, h1.2.trans hc.2⟩).trans_lt
        (hS_mono ⟨h1.1, h1.2.trans hc.2⟩ hc h1.2),
      (hS_mono hc ⟨hc.1.trans h2.1, h2.2⟩ h2.1).trans_le (hS_le_sMinus _ ⟨hc.1.trans h2.1, h2.2⟩)⟩
  exact ⟨⟨hv_gt_min, (hS_bounds c₀ hc₀).1.trans (hS_bounds c₀ hc₀).2⟩, hsl_pos, hS_mono, hS_bounds⟩

/-- **Borderline Portrait `Type II-III` (`sLower f d₁ c⁺ v = sUpper f d₁ c⁻ v`)**:
no saddle connection exists when the lower equilibrium at `c⁺` and upper equilibrium at `c⁻`
have equal saturations. -/
theorem typeII_III_no_connection (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv_ge : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v)
    (hv_le : v ≤ min (vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
      (vTan f (adsorptionChordSlope a cMinus cPlus) cMinus))
    (heq : sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v =
      sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v) :
    ¬ HasSaddleConnection sys hf ha hA cMinus cPlus κ v :=
  fun ⟨_, _, hconn⟩ ↦ heq.not_lt
    (prop2_D sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hv_ge hv_le hconn).1.2

end

end Prop2D

end Papers.arxiv_2111_15001

end
