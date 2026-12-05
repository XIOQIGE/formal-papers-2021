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

public import Papers.arxiv_2111_15001.BoundaryLimits
public import Papers.arxiv_2111_15001.RiemannAndBoomerang

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Main Theorems: Inverse Wave-Speed Curve, Theorem 2, Theorem 1, and Model Witnesses

Formalizes the main theorems of `arXiv:2111.15001v1` (`03-Formulation-result.tex` and
`05-Proof.tex`) for both the capillary non-equilibrium adsorption system
`\eqref{eq:main_system_smooth_cap_non-eq}` (`SystemKind.nonEq`) and the capillary-diffusion system
`\eqref{eq:main_system_smooth_cap_diff}` (`SystemKind.diff`):

1. **Theorem 2 (`theorem2_typeII`)**: bundles existence, uniqueness,
   strict antitonicity, continuity on `(v_min, v_max)`, blowup at `v_min⁺`, and finite limit
   `κ_crit ≥ 0` at `v_max⁻` of `kappaOfV` for arbitrary `0 ≤ c⁺ < c_* < c⁻ ≤ 1`.
2. **Inverse wave-speed map (`vOfKappa`, `sMinusOfKappa`, `sPlusOfKappa`)**: global branch
   inversion on `(0, ∞)` (equal to `v_max` on `(0, κ_crit]`), proved antitone and continuous on
   `(0, ∞)`, strictly antitone on `(κ_crit, ∞)`, with limits `v_min` at `+∞` and `v_max` at `0⁺`.
3. **Theorem 1 (`theorem1_system`, `theorem1_nonEq`, `theorem1_diff`)**:
   unconditional unique existence, vanishing-viscosity admissibility, speed compatibility in the
   three-wave Riemann sequence, monotonicity, continuity, and asymptotic limits for all `κ > 0`.
4. **Model Witnesses & Lemma 8 Counterexample**:
   - `lemma8_erratum_boomerang_typeII_IV_counterexample`: proves that symmetric `boomerangFlux`
     with `modelAdsorption` and `constOneCapillary` produces a `Type II-IV` portrait at `v_max`
     yet has `sLower 0 v_max = sUpper 1 v_max`, `κ_crit = 0`, no saddle connection at `v_max`, and
     `v(κ) < v_max` with strict saturation jump `s⁺(κ) < s⁻(κ)` for every `κ > 0`.
   - `theorem1_asymBoomerang_witness`: proves that `asymBoomerangFlux` satisfies `0 < κ_crit`,
     achieves `v(κ) = v_max` for all `κ ∈ (0, κ_crit]`, and maintains `s⁺(κ) < s⁻(κ)` for all
     `κ > 0`.

## Main declarations

* `Papers.arxiv_2111_15001.theorem2_typeII`: complete Type II theorem.
* `Papers.arxiv_2111_15001.vOfKappa`, `sMinusOfKappa`, `sPlusOfKappa`: inverse wave speed and
  `c`-shock states parametrized by `κ > 0`.
* `Papers.arxiv_2111_15001.theorem1_system`, `theorem1_nonEq`, `theorem1_diff`:
  main Riemann uniqueness and vanishing-viscosity theorem.
* `Papers.arxiv_2111_15001.lemma8_erratum_boomerang_typeII_IV_counterexample`:
  symmetric boomerang counterexample to unguarded Lemma 8.
* `Papers.arxiv_2111_15001.theorem1_asymBoomerang_witness`:
  joint non-vacuity and non-degenerate `Type II-IV` witness for Theorem 1.

## Source correspondence

* `03-Formulation-result.tex` lines 40--69 (`\label{Theorem1}` and boomerang discussion).
* `05-Proof.tex` lines 51--53 and lines 286--290 (proof of Theorem 1).

## Formalization Notes

* `05-Proof.tex` lines 279--285: formalized by
  `lemma8_erratum_boomerang_typeII_IV_counterexample` and repaired by
  `lemma8_vMax_nondegenerate` in `BoundaryLimits.lean`.
-/

open Filter Metric Set Topology

noncomputable section

namespace Papers.arxiv_2111_15001

section Helpers

private lemma chord_bounds'' {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    cPlus < cMinus ∧ 0 < d₁ ∧ cPlus ∈ Icc (0 : ℝ) 1 ∧ cMinus ∈ Icc (0 : ℝ) 1 ∧
      1 / (1 + d₁) < vMin f d₁ ∧ vMin f d₁ < vMax f d₁ cPlus cMinus ∧
      vMax f d₁ cPlus cMinus ≤ min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := by
  have hcPM := hcP_lt.trans hcM_gt
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcP : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  have hcM : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  have hvm := (vMin_and_cStar_spec hf hd1).2.2.1
  have hvM := vMax_spec hf hd1 hcP hcM hcP_lt hcM_gt
  exact ⟨hcPM, hd1, hcP, hcM, hvm, hvM.1, hvM.2.1⟩

private lemma one_zero_chord_bounds {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) :
    let d₁ := adsorptionChordSlope a 1 0
    0 < d₁ ∧ 0 < cStar f d₁ ∧ cStar f d₁ < 1 ∧ 1 / (1 + d₁) < vMin f d₁ ∧
      vMin f d₁ < vMax f d₁ 0 1 ∧ vMax f d₁ 0 1 ≤ min (vTan f d₁ 0) (vTan f d₁ 1) := by
  have hd1 : 0 < adsorptionChordSlope a 1 0 :=
    (adsorption_chord_inequalities ha le_rfl zero_lt_one le_rfl).1
  have hvm := vMin_and_cStar_spec hf hd1
  have hvM := vMax_spec hf hd1 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    hvm.1.1 hvm.1.2
  exact ⟨hd1, hvm.1.1, hvm.1.2, hvm.2.2.1, hvM.1, hvM.2.1⟩

private lemma sWaveRightStateSpeed_zero_one_pos {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) :
    0 < sWaveRightStateSpeed f 1 0 1 := by
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  let g : ℝ → ℝ := fun s ↦ f (s, 1)
  let U : ℝ → ℝ := upperConcaveEnvelope g 0 1
  have hg_cd1 : ContDiffOn ℝ 1 g (Icc 0 1) :=
    (hf.1.comp ((contDiffOn_id : ContDiffOn ℝ 2 id (Icc (0 : ℝ) 1)).prodMk contDiffOn_const)
      fun _ hs ↦ ⟨hs, hc1⟩).of_le (by decide)
  have hU_end := upperConcaveEnvelope_endpoints hg_cd1 le_rfl zero_le_one le_rfl
  have hU0 : U 0 = 0 := hU_end.1.trans (hf.2.1 1 hc1).1
  obtain ⟨K, hLip⟩ := hf.1.exists_lipschitzOnWith (by decide)
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) (isCompact_Icc.prod isCompact_Icc)
  let S : Set ℝ := {m : ℝ | ∃ x ∈ Ioo (0 : ℝ) 1, m = (U x - U 0) / (x - 0)}
  have hS_bdd : BddAbove S := by
    refine ⟨(K : ℝ), ?_⟩
    rintro m ⟨x, hx, rfl⟩
    let H : ℝ → ℝ := fun s ↦ (K : ℝ) * s
    have hH_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) H := ⟨convex_Icc 0 1, fun a _ b _ p q _ _ _ ↦ by
      dsimp only [H, smul_eq_mul]
      linarith⟩
    have hmaj : ∀ s ∈ Icc (0 : ℝ) 1, g s ≤ H s := fun s hs ↦ by
      have hdist := lipschitzOnWith_iff_dist_le_mul.mp hLip
        (s, 1) ⟨hs, hc1⟩ (0, 1) ⟨left_mem_Icc.mpr zero_le_one, hc1⟩
      have hpdist : dist (s, (1 : ℝ)) (0, 1) = s := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs.1,
          max_eq_left hs.1]
      have hf0 : f (0, 1) = 0 := (hf.2.1 1 hc1).1
      rw [Real.dist_eq, hf0, sub_zero, hpdist] at hdist
      exact (le_abs_self _).trans hdist
    have hUx : U x ≤ H x := upperConcaveEnvelope_le hH_conc hmaj (Ioo_subset_Icc_self hx)
    rw [hU0, sub_zero, sub_zero]
    exact (div_le_iff₀ hx.1).mpr (by dsimp only [H] at hUx; linarith)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf_half : 0 < f (1 / 2, 1) := f_pos_of_mem_Ioo hf hhalf_mem hc1
  have hU_half : f (1 / 2, 1) ≤ U (1 / 2) :=
    le_upperConcaveEnvelope zero_le_one hg_cd1.continuousOn (Ioo_subset_Icc_self hhalf_mem)
  have hm_pos : 0 < (U (1 / 2) - U 0) / ((1 / 2 : ℝ) - 0) := by
    rw [hU0, sub_zero, sub_zero]
    exact div_pos (hf_half.trans_le hU_half) (by norm_num)
  have hspeed_eq : sWaveRightStateSpeed f 1 0 1 = sSup S :=
    ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_one h
  rw [hspeed_eq]
  exact hm_pos.trans_le (le_csSup hS_bdd ⟨1 / 2, hhalf_mem, rfl⟩)

end Helpers

section Theorem2AndInverse

variable (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
  {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)

public section

/-- **Theorem 2**: for every Type II phase portrait velocity
`v ∈ (v_min, v_max)` and boundary concentrations `0 ≤ c⁺ < c_* < c⁻ ≤ 1`, there exists a unique
`κ = κ(v) > 0` admitting a saddle-to-saddle connecting orbit in `Ω`; `kappaOfV` is strictly
decreasing and continuous on `(v_min, v_max)`, diverges to `+∞` as `v → v_min⁺`, and approaches
a finite threshold `κ_crit ≥ 0` from above as `v → v_max⁻`. -/
theorem theorem2_typeII {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    let vm := vMin f d₁
    let vM := vMax f d₁ cPlus cMinus
    let κ_c := kappaCrit sys hf ha hA cMinus cPlus
    0 < 1 / (1 + d₁) ∧ 1 / (1 + d₁) < vm ∧ vm < vM ∧
      vM ≤ min (vTan f d₁ cPlus) (vTan f d₁ cMinus) ∧
      (∀ v ∈ Ioo vm vM, ∃! κ : ℝ, 0 < κ ∧ HasSaddleConnection sys hf ha hA cMinus cPlus κ v) ∧
      (∀ v ∈ Ioo vm vM,
        0 < kappaOfV sys hf ha hA cMinus cPlus v ∧
        HasSaddleConnection sys hf ha hA cMinus cPlus (kappaOfV sys hf ha hA cMinus cPlus v) v ∧
        (∀ ⦃κ : ℝ⦄, 0 < κ → HasSaddleConnection sys hf ha hA cMinus cPlus κ v →
          κ = kappaOfV sys hf ha hA cMinus cPlus v)) ∧
      StrictAntiOn (kappaOfV sys hf ha hA cMinus cPlus) (Ioo vm vM) ∧
      ContinuousOn (kappaOfV sys hf ha hA cMinus cPlus) (Ioo vm vM) ∧
      Tendsto (kappaOfV sys hf ha hA cMinus cPlus) (𝓝[>] vm) atTop ∧
      0 ≤ κ_c ∧
      Tendsto (kappaOfV sys hf ha hA cMinus cPlus) (𝓝[<] vM) (𝓝[>] κ_c) := by
  dsimp only
  obtain ⟨_, hd1, _, _, hvm_gt1, hvm_lt_vM, hvM_le⟩ :=
    chord_bounds'' hf ha hcP0 hcP_lt hcM_gt hcM1
  refine ⟨by positivity, hvm_gt1, hvm_lt_vM, hvM_le, fun v hv ↦ ?_, fun v hv ↦
      kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv,
    lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1,
    lemma5_continuousOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1,
    lemma6_kappa_tendsto_atTop_at_vMin sys hf ha hA hcP0 hcP_lt hcM_gt hcM1,
    kappaCrit_nonneg sys hf ha hA hcP0 hcP_lt hcM_gt hcM1,
    tendsto_kappaOfV_at_vMax sys hf ha hA hcP0 hcP_lt hcM_gt hcM1⟩
  have hsp := kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv
  exact ⟨kappaOfV sys hf ha hA cMinus cPlus v, ⟨hsp.1, hsp.2.1⟩,
    fun κ ⟨hκ_pos, hconn⟩ ↦ hsp.2.2 hκ_pos hconn⟩

/-- Inverse wave-speed function `v(κ)` defined for `κ > 0`: the unique `v ∈ (v_min, v_max)` with
`kappaOfV v = κ` when `κ > κ_crit`, and `v_max` when `0 < κ ≤ κ_crit` (returning `0` outside the
admissible domain). -/
def vOfKappa (cMinus cPlus κ : ℝ) : ℝ :=
  if h : 0 ≤ cPlus ∧
      cPlus < cStar f (adsorptionChordSlope a cMinus cPlus) ∧
      cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus ∧
      cMinus ≤ 1 ∧
      0 < κ then
    if hgt : kappaCrit sys hf ha hA cMinus cPlus < κ then
      (exists_unique_v_of_kappa_gt_kappaCrit sys hf ha hA h.1 h.2.1 h.2.2.1 h.2.2.2.1 hgt).choose
    else vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus
  else 0

/-- Left `c`-shock saturation `s⁻(κ) = sUpper c⁻ (v(κ))` associated with `vOfKappa`. -/
@[expose] def sMinusOfKappa (cMinus cPlus κ : ℝ) : ℝ :=
  sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus (vOfKappa sys hf ha hA cMinus cPlus κ)

theorem sMinusOfKappa_def (cMinus cPlus κ : ℝ) :
    sMinusOfKappa sys hf ha hA cMinus cPlus κ =
      sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus
        (vOfKappa sys hf ha hA cMinus cPlus κ) := rfl

/-- Right `c`-shock saturation `s⁺(κ) = sLower c⁺ (v(κ))` associated with `vOfKappa`. -/
@[expose] def sPlusOfKappa (cMinus cPlus κ : ℝ) : ℝ :=
  sLower f (adsorptionChordSlope a cMinus cPlus) cPlus (vOfKappa sys hf ha hA cMinus cPlus κ)

theorem sPlusOfKappa_def (cMinus cPlus κ : ℝ) :
    sPlusOfKappa sys hf ha hA cMinus cPlus κ =
      sLower f (adsorptionChordSlope a cMinus cPlus) cPlus
        (vOfKappa sys hf ha hA cMinus cPlus κ) := rfl

/-- Outside the valid parameter domain (`κ ≤ 0` or invalid `c±`), `vOfKappa` returns `0`. -/
theorem vOfKappa_eq_zero_of_not_mem {cPlus cMinus κ : ℝ}
    (hnot : ¬ (0 ≤ cPlus ∧
      cPlus < cStar f (adsorptionChordSlope a cMinus cPlus) ∧
      cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus ∧
      cMinus ≤ 1 ∧
      0 < κ)) :
    vOfKappa sys hf ha hA cMinus cPlus κ = 0 := by
  rw [vOfKappa, dite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- On `0 < κ ≤ kappaCrit`, `vOfKappa` takes the constant value `vMax`. -/
theorem vOfKappa_eq_vMax_of_le_kappaCrit {cPlus cMinus κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hκ_le : κ ≤ kappaCrit sys hf ha hA cMinus cPlus) :
    vOfKappa sys hf ha hA cMinus cPlus κ =
      vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus := by
  have hmem : 0 ≤ cPlus ∧ cPlus < cStar f (adsorptionChordSlope a cMinus cPlus) ∧
      cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus ∧ cMinus ≤ 1 ∧ 0 < κ :=
    ⟨hcP0, hcP_lt, hcM_gt, hcM1, hκ⟩
  rw [vOfKappa, dite_eq_left_of_eq_true (eq_true hmem),
    dite_eq_right_iff.mpr fun hgt ↦ absurd hgt hκ_le.not_gt]

/-- For `kappaCrit < κ`, `vOfKappa` lies in `(vMin, vMax)` and inverts `kappaOfV`. -/
theorem vOfKappa_spec_of_kappaCrit_lt {cPlus cMinus κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : kappaCrit sys hf ha hA cMinus cPlus < κ) :
    vOfKappa sys hf ha hA cMinus cPlus κ ∈
        Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
          (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) ∧
      kappaOfV sys hf ha hA cMinus cPlus (vOfKappa sys hf ha hA cMinus cPlus κ) = κ := by
  have hκ_pos : 0 < κ := (kappaCrit_nonneg sys hf ha hA hcP0 hcP_lt hcM_gt hcM1).trans_lt hκ
  have hmem : 0 ≤ cPlus ∧ cPlus < cStar f (adsorptionChordSlope a cMinus cPlus) ∧
      cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus ∧ cMinus ≤ 1 ∧ 0 < κ :=
    ⟨hcP0, hcP_lt, hcM_gt, hcM1, hκ_pos⟩
  have heq : vOfKappa sys hf ha hA cMinus cPlus κ =
      (exists_unique_v_of_kappa_gt_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ).choose := by
    rw [vOfKappa, dite_eq_left_of_eq_true (eq_true hmem), dite_eq_left_of_eq_true (eq_true hκ)]
  rw [heq]
  exact
    (exists_unique_v_of_kappa_gt_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ).choose_spec.1

/-- Left inverse relation: `vOfKappa (kappaOfV v) = v` for every `v ∈ (vMin, vMax)`. -/
theorem vOfKappa_kappaOfV {cPlus cMinus v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hv : v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    vOfKappa sys hf ha hA cMinus cPlus (kappaOfV sys hf ha hA cMinus cPlus v) = v := by
  have hgt := kappaCrit_lt_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv
  have hsp := vOfKappa_spec_of_kappaCrit_lt sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hsp.1 hv hlt).ne
      hsp.2.symm
  · exact (lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv hsp.1 hlt).ne
      hsp.2

/-- For every `κ > 0`, `vOfKappa κ ∈ (vMin, vMax]`. -/
theorem vOfKappa_mem_Ioc {cPlus cMinus κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) :
    vOfKappa sys hf ha hA cMinus cPlus κ ∈
      Ioc (vMin f (adsorptionChordSlope a cMinus cPlus))
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) := by
  obtain ⟨_, _, _, _, _, hvm_lt_vM, _⟩ := chord_bounds'' hf ha hcP0 hcP_lt hcM_gt hcM1
  rcases le_or_gt κ (kappaCrit sys hf ha hA cMinus cPlus) with hle | hgt
  · rw [vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hle]
    exact ⟨hvm_lt_vM, le_rfl⟩
  · exact Ioo_subset_Ioc_self
      (vOfKappa_spec_of_kappaCrit_lt sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgt).1

/-- For every `κ > 0`, `vOfKappa κ` realizes a saddle-to-saddle connecting orbit in `Ω`. -/
theorem vOfKappa_hasSaddleConnection {cPlus cMinus κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) :
    HasSaddleConnection sys hf ha hA cMinus cPlus κ (vOfKappa sys hf ha hA cMinus cPlus κ) := by
  rcases le_or_gt κ (kappaCrit sys hf ha hA cMinus cPlus) with hle | hgt
  · set d₁ := adsorptionChordSlope a cMinus cPlus
    obtain ⟨_, hd1, hcP_m, hcM_m, _, _, _⟩ := chord_bounds'' hf ha hcP0 hcP_lt hcM_gt hcM1
    have hle_LU := (vMax_spec hf hd1 hcP_m hcM_m hcP_lt hcM_gt).2.2.1
    have hgap : sLower f d₁ cPlus (vMax f d₁ cPlus cMinus) <
        sUpper f d₁ cMinus (vMax f d₁ cPlus cMinus) := by
      refine lt_of_le_of_ne hle_LU fun heq ↦ ?_
      have h7 := lemma7_tendsto_zero_of_sLower_eq_sUpper sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 heq
      linarith [h7.2.1]
    rw [vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hle]
    exact (lemma8_vMax_nondegenerate sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgap).2.2.2.1 ⟨hκ, hle⟩
  · have hsp := vOfKappa_spec_of_kappaCrit_lt sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgt
    simpa only [hsp.2] using
      (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hsp.1).2.1

/-- `κ ↦ vOfKappa κ` is non-increasing (`AntitoneOn`) on `(0, ∞)` and strictly decreasing
(`StrictAntiOn`) on `(kappaCrit, ∞)`. -/
theorem vOfKappa_antitoneOn {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    AntitoneOn (vOfKappa sys hf ha hA cMinus cPlus) (Ioi 0) ∧
      StrictAntiOn (vOfKappa sys hf ha hA cMinus cPlus)
        (Ioi (kappaCrit sys hf ha hA cMinus cPlus)) := by
  have hstrict : StrictAntiOn (vOfKappa sys hf ha hA cMinus cPlus)
      (Ioi (kappaCrit sys hf ha hA cMinus cPlus)) := by
    intro κ₁ hκ₁ κ₂ hκ₂ h12
    have hsp₁ := vOfKappa_spec_of_kappaCrit_lt sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ₁
    have hsp₂ := vOfKappa_spec_of_kappaCrit_lt sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ₂
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hceq := congrArg (kappaOfV sys hf ha hA cMinus cPlus) heq
      rw [hsp₁.2, hsp₂.2] at hceq; exact h12.ne hceq
    · have hanti := lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
        hsp₁.1 hsp₂.1 hlt
      rw [hsp₁.2, hsp₂.2] at hanti; exact h12.not_gt hanti
  refine ⟨fun κ₁ hκ₁ κ₂ hκ₂ h12 ↦ ?_, hstrict⟩
  rcases eq_or_lt_of_le h12 with rfl | h12_lt
  · exact le_rfl
  · rcases le_or_gt κ₂ (kappaCrit sys hf ha hA cMinus cPlus) with h2_le | h2_gt
    · rw [vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ₁
          (h12.trans h2_le),
        vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ₂ h2_le]
    · rcases le_or_gt κ₁ (kappaCrit sys hf ha hA cMinus cPlus) with h1_le | h1_gt
      · rw [vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ₁ h1_le]
        exact (vOfKappa_spec_of_kappaCrit_lt sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 h2_gt).1.2.le
      · exact (hstrict h1_gt h2_gt h12_lt).le

/-- Continuity of `κ ↦ vOfKappa κ` on `(0, ∞)`. -/
theorem vOfKappa_continuousOn {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    ContinuousOn (vOfKappa sys hf ha hA cMinus cPlus) (Ioi 0) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  set κ_c := kappaCrit sys hf ha hA cMinus cPlus
  obtain ⟨_, _, _, _, _, hvm_lt_vM, _⟩ := chord_bounds'' hf ha hcP0 hcP_lt hcM_gt hcM1
  obtain ⟨hanti, _⟩ := vOfKappa_antitoneOn sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
  rw [Metric.continuousOn_iff]
  intro κ₀ hκ₀ ε hε
  change 0 < κ₀ at hκ₀
  rcases lt_trichotomy κ₀ κ_c with hlt_c | rfl | hgt_c
  · refine ⟨κ_c - κ₀, sub_pos.mpr hlt_c, fun κ hκ hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hκ_le : κ ≤ κ_c := by linarith [hdist.2]
    rw [vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hκ_le,
      vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ₀ hlt_c.le, dist_self]
    exact hε
  · set v_lo := max ((vm + vM) / 2) (vM - ε / 2)
    have hv_lo_Ioo : v_lo ∈ Ioo vm vM :=
      ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
    set κ_hi := kappaOfV sys hf ha hA cMinus cPlus v_lo
    have hκ_hi_gt : κ_c < κ_hi := kappaCrit_lt_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
      hv_lo_Ioo
    refine ⟨κ_hi - κ_c, sub_pos.mpr hκ_hi_gt, fun κ hκ hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hκ_lt : κ < κ_hi := by linarith [hdist.2]
    have hv₀ : vOfKappa sys hf ha hA cMinus cPlus κ_c = vM :=
      vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ₀ le_rfl
    have hv_hi_eq : vOfKappa sys hf ha hA cMinus cPlus κ_hi = v_lo :=
      vOfKappa_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv_lo_Ioo
    have hv_le : vOfKappa sys hf ha hA cMinus cPlus κ ≤ vM :=
      (vOfKappa_mem_Ioc sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ).2
    have hv_ge : v_lo ≤ vOfKappa sys hf ha hA cMinus cPlus κ :=
      hv_hi_eq ▸ hanti hκ (hκ₀.trans hκ_hi_gt) hκ_lt.le
    have hv_lo_ge : vM - ε / 2 ≤ v_lo := le_max_right _ _
    rw [hv₀, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hsp := vOfKappa_spec_of_kappaCrit_lt sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgt_c
    set v₀ := vOfKappa sys hf ha hA cMinus cPlus κ₀
    set v_lo := max ((vm + v₀) / 2) (v₀ - ε / 2)
    set v_hi := min ((v₀ + vM) / 2) (v₀ + ε / 2)
    have hv_lo_Ioo : v_lo ∈ Ioo vm vM :=
      ⟨lt_max_of_lt_left (by linarith [hsp.1.1]),
        max_lt (by linarith [hsp.1.2]) (by linarith [hsp.1.2])⟩
    have hv_hi_Ioo : v_hi ∈ Ioo vm vM :=
      ⟨lt_min (by linarith [hsp.1.1]) (by linarith [hsp.1.1]),
        min_lt_of_left_lt (by linarith [hsp.1.2])⟩
    have hv_lo_lt : v_lo < v₀ := max_lt (by linarith [hsp.1.1]) (by linarith)
    have hv₀_lt_hi : v₀ < v_hi := lt_min (by linarith [hsp.1.2]) (by linarith)
    set κ_hi := kappaOfV sys hf ha hA cMinus cPlus v_lo
    set κ_lo := kappaOfV sys hf ha hA cMinus cPlus v_hi
    have hκ_lo_pos : 0 < κ_lo := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv_hi_Ioo).1
    have hκ_lo_lt : κ_lo < κ₀ := by
      simpa only [hsp.2] using
        lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hsp.1 hv_hi_Ioo hv₀_lt_hi
    have hκ₀_lt_hi : κ₀ < κ_hi := by
      simpa only [hsp.2] using
        lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv_lo_Ioo hsp.1 hv_lo_lt
    have hκ_hi_pos : 0 < κ_hi := hκ_lo_pos.trans (hκ_lo_lt.trans hκ₀_lt_hi)
    refine ⟨min (κ₀ - κ_lo) (κ_hi - κ₀), lt_min (sub_pos.mpr hκ_lo_lt) (sub_pos.mpr hκ₀_lt_hi),
      fun κ hκ hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hlo_le : κ_lo ≤ κ := by linarith [hdist.1, min_le_left (κ₀ - κ_lo) (κ_hi - κ₀)]
    have hle_hi : κ ≤ κ_hi := by linarith [hdist.2, min_le_right (κ₀ - κ_lo) (κ_hi - κ₀)]
    have h1 := vOfKappa_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv_hi_Ioo ▸
      hanti hκ_lo_pos hκ hlo_le
    have h2 := vOfKappa_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv_lo_Ioo ▸
      hanti hκ hκ_hi_pos hle_hi
    have hv_lo_ge : v₀ - ε / 2 ≤ v_lo := le_max_right _ _
    have hv_hi_le : v_hi ≤ v₀ + ε / 2 := min_le_right _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Asymptotic limit `vOfKappa κ → v_min` as `κ → +∞`. -/
theorem tendsto_vOfKappa_atTop {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    Tendsto (vOfKappa sys hf ha hA cMinus cPlus) atTop
      (𝓝 (vMin f (adsorptionChordSlope a cMinus cPlus))) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  obtain ⟨_, _, _, _, _, hvm_lt_vM, _⟩ := chord_bounds'' hf ha hcP0 hcP_lt hcM_gt hcM1
  obtain ⟨hanti, _⟩ := vOfKappa_antitoneOn sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  set v₁ := min ((vm + vM) / 2) (vm + ε / 2)
  have hv₁_Ioo : v₁ ∈ Ioo vm vM :=
    ⟨lt_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith)⟩
  set K := kappaOfV sys hf ha hA cMinus cPlus v₁
  have hK_pos : 0 < K := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv₁_Ioo).1
  refine ⟨K, fun κ hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := hK_pos.trans_le hκ
  have hmem := vOfKappa_mem_Ioc sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ_pos
  have hle : vOfKappa sys hf ha hA cMinus cPlus κ ≤ v₁ :=
    vOfKappa_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv₁_Ioo ▸
      hanti hK_pos hκ_pos hκ
  have hv₁_le : v₁ ≤ vm + ε / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hmem.1)]
  linarith

/-- Asymptotic limit `vOfKappa κ → v_max` as `κ → 0⁺`. -/
theorem tendsto_vOfKappa_nhdsGT_zero {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    Tendsto (vOfKappa sys hf ha hA cMinus cPlus) (𝓝[>] 0)
      (𝓝 (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  set κ_c := kappaCrit sys hf ha hA cMinus cPlus
  obtain ⟨_, _, _, _, _, hvm_lt_vM, _⟩ := chord_bounds'' hf ha hcP0 hcP_lt hcM_gt hcM1
  rcases eq_or_lt_of_le (kappaCrit_nonneg sys hf ha hA hcP0 hcP_lt hcM_gt hcM1) with
    hcrit0 | hcrit_pos
  · obtain ⟨hanti, _⟩ := vOfKappa_antitoneOn sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
    set v₁ := max ((vm + vM) / 2) (vM - ε / 2)
    have hv₁_Ioo : v₁ ∈ Ioo vm vM :=
      ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
    set δ := kappaOfV sys hf ha hA cMinus cPlus v₁
    have hδ_pos : 0 < δ := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv₁_Ioo).1
    refine ⟨δ, hδ_pos, fun {κ} hκ hdist ↦ ?_⟩
    change 0 < κ at hκ
    rw [Real.dist_eq, sub_zero, abs_of_pos hκ] at hdist
    have hmem := vOfKappa_mem_Ioc sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ
    have hge : v₁ ≤ vOfKappa sys hf ha hA cMinus cPlus κ :=
      vOfKappa_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv₁_Ioo ▸
        hanti hκ hδ_pos hdist.le
    have hv₁_ge : vM - ε / 2 ≤ v₁ := le_max_right _ _
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmem.2)]
    linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hcrit_pos] with κ hκ
    exact (vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
      hκ.1 hκ.2.le).symm

/-- Strict saturation jump `s⁺(κ) < s⁻(κ)` for `κ > kappaCrit`, and `s⁺(κ) ≤ s⁻(κ)` for all
`κ > 0`. -/
theorem sPlusOfKappa_le_sMinusOfKappa {cPlus cMinus κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) :
    sPlusOfKappa sys hf ha hA cMinus cPlus κ ≤ sMinusOfKappa sys hf ha hA cMinus cPlus κ ∧
      (kappaCrit sys hf ha hA cMinus cPlus < κ →
        sPlusOfKappa sys hf ha hA cMinus cPlus κ < sMinusOfKappa sys hf ha hA cMinus cPlus κ) := by
  obtain ⟨_, hd1, hcP_m, hcM_m, _, _, _⟩ := chord_bounds'' hf ha hcP0 hcP_lt hcM_gt hcM1
  have hvM_spec := vMax_spec hf hd1 hcP_m hcM_m hcP_lt hcM_gt
  have hmem := vOfKappa_mem_Ioc sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ
  refine ⟨?_, fun hgt ↦ ?_⟩
  · rcases eq_or_lt_of_le hmem.2 with heq | hlt
    · simp only [sPlusOfKappa_def, sMinusOfKappa_def, heq]
      exact hvM_spec.2.2.1
    · exact (hvM_spec.2.2.2.1 _ ⟨hmem.1.le, hlt⟩).le
  · have hlt := (vOfKappa_spec_of_kappaCrit_lt sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgt).1
    exact hvM_spec.2.2.2.1 _ ⟨hlt.1.le, hlt.2⟩

end

end Theorem2AndInverse

section Theorem1

private def IsAdmissibleCShockSystem (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ)
    (A : ℝ × ℝ → ℝ) (uMinus uPlus : ℝ × ℝ) (v κ : ℝ) : Prop :=
  match sys with
  | .nonEq => IsAdmissibleCShockNonEq f a A uMinus uPlus v κ
  | .diff => IsAdmissibleCShockDiff f a A uMinus uPlus v κ

private lemma isAdmissibleCShockSystem_iff_nonEq {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    {A : ℝ × ℝ → ℝ} {uMinus uPlus : ℝ × ℝ} {v κ : ℝ} :
    IsAdmissibleCShockSystem .nonEq f a A uMinus uPlus v κ ↔
      IsAdmissibleCShockNonEq f a A uMinus uPlus v κ := Iff.rfl

private lemma isAdmissibleCShockSystem_iff_diff {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    {A : ℝ × ℝ → ℝ} {uMinus uPlus : ℝ × ℝ} {v κ : ℝ} :
    IsAdmissibleCShockSystem .diff f a A uMinus uPlus v κ ↔
      IsAdmissibleCShockDiff f a A uMinus uPlus v κ := Iff.rfl

private lemma isAdmissibleCShockSystem_to_ode (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {sMinus sPlus v κ : ℝ}
    (hsM : sMinus ∈ Icc (0 : ℝ) 1) (hsP : sPlus ∈ Icc (0 : ℝ) 1) (hκ : 0 < κ) (hv : 0 < v)
    (hd1 : 0 < adsorptionChordSlope a 1 0) :
    IsAdmissibleCShockSystem sys f a A (sMinus, 1) (sPlus, 0) v κ →
      match sys with
      | .nonEq => IsTravelingWaveODENonEq f a A (sMinus, 1) (sPlus, 0) v κ
      | .diff => IsTravelingWaveODEDiff f a A (sMinus, 1) (sPlus, 0) v κ := by
  intro hadm
  have huM : ((sMinus, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hsM, right_mem_Icc.mpr zero_le_one⟩
  have huP : ((sPlus, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hsP, left_mem_Icc.mpr zero_le_one⟩
  cases sys with
  | nonEq =>
    rw [isAdmissibleCShockSystem_iff_nonEq] at hadm
    exact (travelingWave_pde_to_ode_nonEq hf ha hA huM huP
      one_ne_zero hv.ne' hd1.ne').mp hadm.2
  | diff =>
    rw [isAdmissibleCShockSystem_iff_diff] at hadm
    exact (travelingWave_pde_to_ode_diff hf ha hA huM huP
      one_ne_zero hκ.ne').mp hadm.2

private lemma exists_admissible_compatible_of_vOfKappa (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {κ : ℝ} (hκ : 0 < κ) :
    let sMinus := sMinusOfKappa sys hf ha hA 1 0 κ
    let sPlus := sPlusOfKappa sys hf ha hA 1 0 κ
    let v := vOfKappa sys hf ha hA 1 0 κ
    sMinus ∈ Icc (0 : ℝ) 1 ∧ sPlus ∈ Icc (0 : ℝ) 1 ∧
      v ∈ Ioc (vMin f (adsorptionChordSlope a 1 0))
        (vMax f (adsorptionChordSlope a 1 0) 0 1) ∧
      IsSWave (1, 1) (sMinus, 1) ∧
      IsAdmissibleCShockSystem sys f a A (sMinus, 1) (sPlus, 0) v κ ∧
      IsSWave (sPlus, 0) (0, 0) ∧
      IsRiemannTripleCompatible f a sMinus sPlus v := by
  set d₁ := adsorptionChordSlope a 1 0
  set sMinus := sMinusOfKappa sys hf ha hA 1 0 κ
  set sPlus := sPlusOfKappa sys hf ha hA 1 0 κ
  set v := vOfKappa sys hf ha hA 1 0 κ
  obtain ⟨hd1, hcStar_gt, hcStar_lt, hvm_gt1, _, hvM_le⟩ := one_zero_chord_bounds hf ha
  have hv_mem := vOfKappa_mem_Ioc sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl hκ
  have hv_gt1 : 1 / (1 + d₁) < v := hvm_gt1.trans hv_mem.1
  have hv_pos : 0 < v := lt_trans (by positivity) hv_gt1
  have hv_le_end : v ≤ min (vTan f d₁ 0) (vTan f d₁ 1) := hv_mem.2.trans hvM_le
  have hconn := vOfKappa_hasSaddleConnection sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl hκ
  have hconn_ex : ∃ s₀ c₀ : ℝ, IsConnectingOrbit sys hf ha hA 1 0 κ v sMinus sPlus s₀ c₀ := by
    simpa [hasSaddleConnection_iff, sMinus, sPlus, sMinusOfKappa_def, sPlusOfKappa_def, d₁]
      using hconn
  have hode := (exists_isConnectingOrbit_iff_isTravelingWaveODE sys hf ha hA le_rfl zero_lt_one
    le_rfl hκ hv_pos (Or.inl hv_gt1)).mp hconn_ex
  have hrp := prop_solution_RP_general_c hf ha le_rfl zero_lt_one le_rfl ⟨hv_gt1.le, hv_le_end⟩
  dsimp only at hrp
  change IsSWave (1, 1) (sMinus, 1) ∧ IsCShock f a (sMinus, 1) (sPlus, 0) v ∧
    IsSWave (sPlus, 0) (0, 0) ∧ sWaveRightStateSpeed f 1 sMinus 1 ≤ v ∧
    v ≤ sWaveLeftStateSpeed f 0 0 sPlus at hrp
  have hsM_01 : sMinus ∈ Icc (0 : ℝ) 1 := hrp.2.1.1.1.1
  have hsP_01 : sPlus ∈ Icc (0 : ℝ) 1 := hrp.2.1.1.2.1.1
  have huM : ((sMinus, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hsM_01, right_mem_Icc.mpr zero_le_one⟩
  have huP : ((sPlus, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hsP_01, left_mem_Icc.mpr zero_le_one⟩
  have hadm : IsAdmissibleCShockSystem sys f a A (sMinus, 1) (sPlus, 0) v κ := by
    cases sys with
    | nonEq =>
      refine ⟨hrp.2.1, (travelingWave_pde_to_ode_nonEq hf ha hA huM huP
        one_ne_zero hv_pos.ne' hd1.ne').mpr hode⟩
    | diff =>
      refine ⟨hrp.2.1, (travelingWave_pde_to_ode_diff hf ha hA huM huP
        one_ne_zero hκ.ne').mpr hode⟩
  exact ⟨hsM_01, hsP_01, hv_mem, hrp.1, hadm, hrp.2.2.1,
    ⟨hsM_01, hsP_01, hrp.2.1, hrp.2.2.2.1, hrp.2.2.2.2⟩⟩

private lemma unique_of_admissible_compatible (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {κ sMinus sPlus v : ℝ} (hκ : 0 < κ)
    (hadm : IsAdmissibleCShockSystem sys f a A (sMinus, 1) (sPlus, 0) v κ)
    (hcomp : IsRiemannTripleCompatible f a sMinus sPlus v) :
    sMinus = sMinusOfKappa sys hf ha hA 1 0 κ ∧
      sPlus = sPlusOfKappa sys hf ha hA 1 0 κ ∧
      v = vOfKappa sys hf ha hA 1 0 κ := by
  set d₁ := adsorptionChordSlope a 1 0
  obtain ⟨hd1, hcStar_gt, hcStar_lt, hvm_gt1, _, hvM_le⟩ := one_zero_chord_bounds hf ha
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hsM_Icc : sMinus ∈ Icc (0 : ℝ) 1 := hcomp.1
  have hsP_Icc : sPlus ∈ Icc (0 : ℝ) 1 := hcomp.2.1
  have hcshock := hcomp.2.2.1
  obtain ⟨hRH1, hRH0⟩ := (rankineHugoniot_iff_of_c_ne f a one_ne_zero v).mp hcshock.1.2.2
  dsimp only at hRH1 hRH0
  have hv_nonneg : 0 ≤ v := by
    by_contra hlt; push Not at hlt
    have hf_nonneg : 0 ≤ f (sMinus, 1) := by
      rcases eq_or_lt_of_le hsM_Icc.1 with rfl | hpos
      · simp [(hf.2.1 1 hc1).1]
      · rcases eq_or_lt_of_le hsM_Icc.2 with rfl | hlt1
        · simp [(hf.2.1 1 hc1).2]
        · exact (f_pos_of_mem_Ioo hf ⟨hpos, hlt1⟩ hc1).le
    have hmul_neg : v * (sMinus + d₁) < 0 := mul_neg_of_neg_of_pos hlt (by linarith [hsM_Icc.1])
    linarith
  have hv_pos : 0 < v := by
    refine lt_of_le_of_ne hv_nonneg fun hv0 ↦ ?_
    rw [← hv0, zero_mul] at hRH1
    have hsM0 : sMinus = 0 := by
      by_contra hne
      have hpos : 0 < sMinus := lt_of_le_of_ne hsM_Icc.1 (Ne.symm hne)
      rcases eq_or_lt_of_le hsM_Icc.2 with hsM1 | hlt1
      · rw [hsM1, (hf.2.1 1 hc1).2] at hRH1; norm_num at hRH1
      · exact (f_pos_of_mem_Ioo hf ⟨hpos, hlt1⟩ hc1).ne' hRH1
    have hsp := hcomp.2.2.2.1
    rw [hsM0, ← hv0] at hsp
    exact (sWaveRightStateSpeed_zero_one_pos hf).not_ge hsp
  have hv_le_tan0 : v ≤ vTan f d₁ 0 := by
    have hR := raySlope_le_vTan hf hd1 hc0 hsP_Icc
    rwa [raySlope_apply, hRH0, mul_div_cancel_right₀ _ (by linarith [hsP_Icc.1])] at hR
  have hv_le_tan1 : v ≤ vTan f d₁ 1 := by
    have hR := raySlope_le_vTan hf hd1 hc1 hsM_Icc
    rwa [raySlope_apply, hRH1, mul_div_cancel_right₀ _ (by linarith [hsM_Icc.1])] at hR
  have hv_le_end : v ≤ min (vTan f d₁ 0) (vTan f d₁ 1) := le_min hv_le_tan0 hv_le_tan1
  have hsP_lt1 : sPlus < 1 := by
    refine lt_of_le_of_ne hsP_Icc.2 fun hsP1 ↦ ?_
    have hsp := hcomp.2.2.2.2
    rw [hsP1] at hsp
    have hbd := (sWaveLeftStateSpeed_bounds hf hc0 le_rfl zero_lt_one le_rfl).1
    rw [(hf.2.2.2.1 0 hc0).2] at hbd
    linarith
  have hv_ge1 : 1 / (1 + d₁) ≤ v := by
    by_contra hlt; push Not at hlt
    have hv_ltP : v < vTan f d₁ 0 := hlt.trans (one_div_one_add_lt_vTan hf hd1 hc0)
    have hv_ltM : v < vTan f d₁ 1 := hlt.trans (one_div_one_add_lt_vTan hf hd1 hc1)
    have hsM_eq : sMinus = sLower f d₁ 1 v := by
      rcases nullcline_slice_dichotomy hf hd1 hc1 hv_pos hsM_Icc hRH1 with
        ⟨heq, _⟩ | ⟨hge1, _, _⟩ | ⟨_, hs⟩
      · exact absurd heq hv_ltM.ne
      · exact absurd hge1 hlt.not_ge
      · exact hs
    have hsP_eq : sPlus = sLower f d₁ 0 v := by
      rcases nullcline_slice_dichotomy hf hd1 hc0 hv_pos hsP_Icc hRH0 with
        ⟨heq, _⟩ | ⟨hge1, _, _⟩ | ⟨_, hs⟩
      · exact absurd heq hv_ltP.ne
      · exact absurd hge1 hlt.not_ge
      · exact hs
    have hLM := sLower_spec hf hd1 hc1 hv_pos hv_ltM.le
    have hLP := sLower_spec hf hd1 hc0 hv_pos hv_ltP.le
    have hsM_lt1 : sMinus < 1 := hsM_eq ▸
      hLM.1.2.trans_lt (raySlope_unimodal hf hd1 hc1).1.2
    have hsP_pos : 0 < sPlus := hsP_eq ▸ hLP.1.1
    have hrm1 := remark1_velocity_admissibility hf hcomp hsM_lt1 hsP_pos
    have hps_gt := (hLM.2.2.2.2.1 hv_ltM).2
    rw [← hsM_eq] at hps_gt
    linarith [hrm1.1]
  have hv_gt1 : 1 / (1 + d₁) < v := by
    refine lt_of_le_of_ne hv_ge1 fun hv1 ↦ ?_
    have hv_eq : v = 1 / (1 + d₁) := hv1.symm
    have hv_ltP : v < vTan f d₁ 0 := hv_eq ▸ one_div_one_add_lt_vTan hf hd1 hc0
    have hv_ltM : v < vTan f d₁ 1 := hv_eq ▸ one_div_one_add_lt_vTan hf hd1 hc1
    have hUP1 : sUpper f d₁ 0 v = 1 := by
      have hU0 := sUpper_spec hf hd1 hc0 hv_ge1 hv_ltP.le
      exact ((hU0.2.2.1 1 ⟨(raySlope_unimodal hf hd1 hc0).1.2.le, le_rfl⟩).mp (by
        rw [(hf.2.1 0 hc0).2, hv_eq, one_div_mul_cancel (by linarith)])).symm
    have hLP := sLower_spec hf hd1 hc0 hv_pos hv_ltP.le
    have hsP_eq : sPlus = sLower f d₁ 0 v := by
      rcases nullcline_slice_dichotomy hf hd1 hc0 hv_pos hsP_Icc hRH0 with
        ⟨heq, _⟩ | ⟨_, _, hs | hs⟩ | ⟨hlt1, _⟩
      · exact absurd heq hv_ltP.ne
      · exact hs
      · rw [hs, hUP1] at hsP_lt1; exact absurd hsP_lt1 (lt_irrefl _)
      · exact absurd hlt1 hv_ge1.not_gt
    have hsP_pos : 0 < sPlus := hsP_eq ▸ hLP.1.1
    have hLM := sLower_spec hf hd1 hc1 hv_pos hv_ltM.le
    rcases nullcline_slice_dichotomy hf hd1 hc1 hv_pos hsM_Icc hRH1 with
      ⟨heq, _⟩ | ⟨_, _, hsM_eq | hsM_eq⟩ | ⟨hlt1, _⟩
    · exact absurd heq hv_ltM.ne
    · have hsM_lt1 : sMinus < 1 := hsM_eq ▸
        hLM.1.2.trans_lt (raySlope_unimodal hf hd1 hc1).1.2
      have hrm1 := remark1_velocity_admissibility hf hcomp hsM_lt1 hsP_pos
      have hps_gt := (hLM.2.2.2.2.1 hv_ltM).2
      rw [← hsM_eq] at hps_gt
      linarith [hrm1.1]
    · have hc0_ex := prop2_A_counterexample_type0_I sys hf ha hA le_rfl zero_lt_one le_rfl hκ hv_eq
      have hode := isAdmissibleCShockSystem_to_ode sys hf ha hA hsM_Icc hsP_Icc hκ hv_pos hd1 hadm
      obtain ⟨s₀, c₀, hconn⟩ := (exists_isConnectingOrbit_iff_isTravelingWaveODE sys hf ha hA
        (sMinus := sMinus) (sPlus := sPlus) le_rfl zero_lt_one le_rfl hκ hv_pos
        (Or.inr hsP_lt1)).mpr hode
      have hbad := hc0_ex.2.2
      refine hbad ⟨(s₀, c₀), ⟨hconn.2.1, hconn.1⟩, ?_⟩
      have hcξ := traj_snd_mem_Ioo sys hf ha hA le_rfl le_rfl κ v (p₀ := (s₀, c₀)) hconn.1
      have hcB := traj_snd_tendsto_atBot sys hf ha hA le_rfl le_rfl hκ hv_pos
        (p₀ := (s₀, c₀)) hconn.1
      have hsB := (hconn.2.2.2.2.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hcB, Eventually.of_forall fun ξ ↦ (hcξ ξ).2⟩)).congr fun ξ ↦
        (orbitS_eq_of_traj sys hf ha hA le_rfl le_rfl hκ hv_pos (p₀ := (s₀, c₀)) hconn.1
          (hcξ ξ) rfl).symm
      exact (hsM_eq ▸ hsB).prodMk_nhds hcB
    · exact absurd hlt1 hv_ge1.not_gt
  have hLM := sLower_spec hf hd1 hc1 hv_pos hv_le_tan1
  have hUM := sUpper_spec hf hd1 hc1 hv_gt1.le hv_le_tan1
  have hLP := sLower_spec hf hd1 hc0 hv_pos hv_le_tan0
  have hUP := sUpper_spec hf hd1 hc0 hv_gt1.le hv_le_tan0
  have hsM_mem_Ioo : sMinus ∈ Ioo (0 : ℝ) 1 := by
    rcases nullcline_slice_dichotomy hf hd1 hc1 hv_pos hsM_Icc hRH1 with
      ⟨_, hs⟩ | ⟨_, _, hs | hs⟩ | ⟨hlt1, _⟩
    · exact hs ▸ (raySlope_unimodal hf hd1 hc1).1
    · exact ⟨hs ▸ hLM.1.1, hs ▸ hLM.1.2.trans_lt (raySlope_unimodal hf hd1 hc1).1.2⟩
    · exact ⟨hs ▸ (raySlope_unimodal hf hd1 hc1).1.1.trans_le hUM.1.1,
        hs ▸ hUM.2.2.2.2.1 hv_gt1⟩
    · exact absurd hlt1 hv_gt1.not_gt
  have hsP_mem_Ioo : sPlus ∈ Ioo (0 : ℝ) 1 := by
    rcases nullcline_slice_dichotomy hf hd1 hc0 hv_pos hsP_Icc hRH0 with
      ⟨_, hs⟩ | ⟨_, _, hs | hs⟩ | ⟨hlt1, _⟩
    · exact hs ▸ (raySlope_unimodal hf hd1 hc0).1
    · exact ⟨hs ▸ hLP.1.1, hs ▸ hLP.1.2.trans_lt (raySlope_unimodal hf hd1 hc0).1.2⟩
    · exact ⟨hs ▸ (raySlope_unimodal hf hd1 hc0).1.1.trans_le hUP.1.1,
        hs ▸ hUP.2.2.2.2.1 hv_gt1⟩
    · exact absurd hlt1 hv_gt1.not_gt
  have hrm1 := remark1_velocity_admissibility hf hcomp hsM_mem_Ioo.2 hsP_mem_Ioo.1
  have hsM_eq : sMinus = sUpper f d₁ 1 v := by
    rcases eq_or_lt_of_le hv_le_tan1 with rfl | hv_ltM
    · rcases nullcline_slice_dichotomy hf hd1 hc1 hv_pos hsM_Icc hRH1 with
        ⟨_, hs⟩ | ⟨_, hlt, _⟩ | ⟨hlt, _⟩
      · exact hs.trans (hUM.2.2.2.2.2.2 rfl).symm
      · exact absurd hlt (lt_irrefl _)
      · exact absurd hlt hv_gt1.not_gt
    · rcases nullcline_slice_dichotomy hf hd1 hc1 hv_pos hsM_Icc hRH1 with
        ⟨heq, _⟩ | ⟨_, _, hs | hs⟩ | ⟨hlt, _⟩
      · exact absurd heq hv_ltM.ne
      · have hps := (hLM.2.2.2.2.1 hv_ltM).2
        rw [← hs] at hps; exact absurd hrm1.1 hps.not_ge
      · exact hs
      · exact absurd hlt hv_gt1.not_gt
  have hsP_eq : sPlus = sLower f d₁ 0 v := by
    rcases eq_or_lt_of_le hv_le_tan0 with rfl | hv_ltP
    · rcases nullcline_slice_dichotomy hf hd1 hc0 hv_pos hsP_Icc hRH0 with
        ⟨_, hs⟩ | ⟨_, hlt, _⟩ | ⟨hlt, _⟩
      · exact hs.trans (hLP.2.2.2.2.2 rfl).symm
      · exact absurd hlt (lt_irrefl _)
      · exact absurd hlt hv_gt1.not_gt
    · rcases nullcline_slice_dichotomy hf hd1 hc0 hv_pos hsP_Icc hRH0 with
        ⟨heq, _⟩ | ⟨_, _, hs | hs⟩ | ⟨hlt, _⟩
      · exact absurd heq hv_ltP.ne
      · exact hs
      · have hps := (hUP.2.2.2.2.2.1 hv_ltP).2
        rw [← hs] at hps; exact absurd hrm1.2 hps.not_ge
      · exact absurd hlt hv_gt1.not_gt
  have hode := isAdmissibleCShockSystem_to_ode sys hf ha hA hsM_Icc hsP_Icc hκ hv_pos hd1 hadm
  obtain ⟨s₀, c₀, hconn⟩ := (exists_isConnectingOrbit_iff_isTravelingWaveODE sys hf ha hA
    (sMinus := sMinus) (sPlus := sPlus) le_rfl zero_lt_one le_rfl hκ hv_pos
    (Or.inl hv_gt1)).mpr hode
  have hhas : HasSaddleConnection sys hf ha hA 1 0 κ v := by
    rw [hasSaddleConnection_iff, ← hsM_eq, ← hsP_eq]
    exact ⟨s₀, c₀, hconn⟩
  have hv_opt := vOfKappa_mem_Ioc sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl hκ
  have hhas_opt := vOfKappa_hasSaddleConnection sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl hκ
  have hv_eq : v = vOfKappa sys hf ha hA 1 0 κ :=
    lemma4_unique_v_of_hasSaddleConnection sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl hκ
      ⟨hv_gt1.le, hv_le_end⟩ ⟨(hvm_gt1.trans hv_opt.1).le, hv_opt.2.trans hvM_le⟩ hhas hhas_opt
  exact ⟨hsM_eq.trans (hv_eq ▸ rfl), hsP_eq.trans (hv_eq ▸ rfl), hv_eq⟩

public section

/-- **Theorem 1 (unified across `.nonEq` and `.diff`)**:
under standing assumptions `(F1)`--`(F4)`, `(A1)`--`(A3)`, and capillary positivity, for every
`κ ∈ (0, ∞)` there exist unique `s⁻(κ), s⁺(κ) ∈ [0, 1]` and `v(κ) ∈ (v_min, v_max] ⊂ [v_min, v_max]`
such that `(1, 1) →^s (s⁻(κ), 1) →^{c-shock} (s⁺(κ), 0) →^s (0, 0)` is vanishing-viscosity
admissible and speed-compatible. Moreover, `v` is non-increasing and continuous on `(0, ∞)`,
strictly decreasing on `(κ_crit, ∞)`, `v(κ) → v_min` as `κ → +∞`, and `v(κ) → v_max` as `κ → 0⁺`.
-/
theorem theorem1_system (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) :
    let d₁ := adsorptionChordSlope a 1 0
    let vm := vMin f d₁
    let vM := vMax f d₁ 0 1
    0 < vm ∧ vm < vM ∧ vM ≤ min (vTan f d₁ 0) (vTan f d₁ 1) ∧
      (∀ ⦃κ : ℝ⦄, 0 < κ →
        let sMinus := sMinusOfKappa sys hf ha hA 1 0 κ
        let sPlus := sPlusOfKappa sys hf ha hA 1 0 κ
        let v := vOfKappa sys hf ha hA 1 0 κ
        sMinus ∈ Icc (0 : ℝ) 1 ∧ sPlus ∈ Icc (0 : ℝ) 1 ∧ v ∈ Icc vm vM ∧ v ∈ Ioc vm vM ∧
          IsSWave (1, 1) (sMinus, 1) ∧
          (match sys with
            | .nonEq => IsAdmissibleCShockNonEq f a A (sMinus, 1) (sPlus, 0) v κ
            | .diff => IsAdmissibleCShockDiff f a A (sMinus, 1) (sPlus, 0) v κ) ∧
          IsSWave (sPlus, 0) (0, 0) ∧
          IsRiemannTripleCompatible f a sMinus sPlus v ∧
          (∀ sMinus' sPlus' v' : ℝ,
            (match sys with
              | .nonEq => IsAdmissibleCShockNonEq f a A (sMinus', 1) (sPlus', 0) v' κ
              | .diff => IsAdmissibleCShockDiff f a A (sMinus', 1) (sPlus', 0) v' κ) →
            IsRiemannTripleCompatible f a sMinus' sPlus' v' →
            sMinus' = sMinus ∧ sPlus' = sPlus ∧ v' = v)) ∧
      AntitoneOn (vOfKappa sys hf ha hA 1 0) (Ioi 0) ∧
      StrictAntiOn (vOfKappa sys hf ha hA 1 0) (Ioi (kappaCrit sys hf ha hA 1 0)) ∧
      ContinuousOn (vOfKappa sys hf ha hA 1 0) (Ioi 0) ∧
      Tendsto (vOfKappa sys hf ha hA 1 0) atTop (𝓝 vm) ∧
      Tendsto (vOfKappa sys hf ha hA 1 0) (𝓝[>] 0) (𝓝 vM) := by
  dsimp only
  obtain ⟨_, hcStar_gt, hcStar_lt, hvm_gt1, hvm_lt_vM, hvM_le⟩ := one_zero_chord_bounds hf ha
  have hvm_pos : 0 < vMin f (adsorptionChordSlope a 1 0) := lt_trans (by positivity) hvm_gt1
  refine ⟨hvm_pos, hvm_lt_vM, hvM_le, fun κ hκ ↦ ?_,
    (vOfKappa_antitoneOn sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl).1,
    (vOfKappa_antitoneOn sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl).2,
    vOfKappa_continuousOn sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl,
    tendsto_vOfKappa_atTop sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl,
    tendsto_vOfKappa_nhdsGT_zero sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl⟩
  have hex := exists_admissible_compatible_of_vOfKappa sys hf ha hA hκ
  refine ⟨hex.1, hex.2.1, Ioc_subset_Icc_self hex.2.2.1, hex.2.2.1, hex.2.2.2.1, ?_,
    hex.2.2.2.2.2.1, hex.2.2.2.2.2.2, fun sM' sP' v' hadm' hcomp' ↦ ?_⟩
  · cases sys <;> exact hex.2.2.2.2.1
  · refine unique_of_admissible_compatible sys hf ha hA hκ ?_ hcomp'
    cases sys <;> exact hadm'

/-- **Theorem 1 (`\label{Theorem1}`, non-equilibrium adsorption system
`\eqref{eq:main_system_smooth_cap_non-eq}`)**:
under `(F1)`--`(F4)`, `(A1)`--`(A3)`, and capillary positivity, for every `κ = ε_r / ε_c ∈ (0, ∞)`
there exist unique `s⁻(κ), s⁺(κ) ∈ [0, 1]` and `v(κ) ∈ [v_min, v_max]` such that the `c`-shock
`(s⁻(κ), 1) → (s⁺(κ), 0)` with speed `v(κ)` is admissible and speed-compatible in
`(1, 1) →^s (s⁻, 1) →^{c-shock} (s⁺, 0) →^s (0, 0)`. Moreover, `v` is antitone and continuous on
`(0, ∞)`, `v(κ) → v_min` as `κ → +∞`, and `v(κ) → v_max` as `κ → 0⁺`. -/
theorem theorem1_nonEq {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) :
    let d₁ := adsorptionChordSlope a 1 0
    let vm := vMin f d₁
    let vM := vMax f d₁ 0 1
    0 < vm ∧ vm < vM ∧
      (∀ ⦃κ : ℝ⦄, 0 < κ →
        let sMinus := sMinusOfKappa .nonEq hf ha hA 1 0 κ
        let sPlus := sPlusOfKappa .nonEq hf ha hA 1 0 κ
        let v := vOfKappa .nonEq hf ha hA 1 0 κ
        sMinus ∈ Icc (0 : ℝ) 1 ∧ sPlus ∈ Icc (0 : ℝ) 1 ∧ v ∈ Icc vm vM ∧
          IsSWave (1, 1) (sMinus, 1) ∧
          IsAdmissibleCShockNonEq f a A (sMinus, 1) (sPlus, 0) v κ ∧
          IsSWave (sPlus, 0) (0, 0) ∧
          IsRiemannTripleCompatible f a sMinus sPlus v ∧
          (∀ sMinus' sPlus' v' : ℝ,
            IsAdmissibleCShockNonEq f a A (sMinus', 1) (sPlus', 0) v' κ →
            IsRiemannTripleCompatible f a sMinus' sPlus' v' →
            sMinus' = sMinus ∧ sPlus' = sPlus ∧ v' = v)) ∧
      AntitoneOn (vOfKappa .nonEq hf ha hA 1 0) (Ioi 0) ∧
      StrictAntiOn (vOfKappa .nonEq hf ha hA 1 0) (Ioi (kappaCrit .nonEq hf ha hA 1 0)) ∧
      ContinuousOn (vOfKappa .nonEq hf ha hA 1 0) (Ioi 0) ∧
      Tendsto (vOfKappa .nonEq hf ha hA 1 0) atTop (𝓝 vm) ∧
      Tendsto (vOfKappa .nonEq hf ha hA 1 0) (𝓝[>] 0) (𝓝 vM) := by
  have h := theorem1_system .nonEq hf ha hA
  refine ⟨h.1, h.2.1, fun κ hκ ↦ ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  have hk := h.2.2.2.1 hκ
  exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1,
    hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2⟩

/-- **Theorem 1 (`\label{Theorem1}`, capillary-diffusion system
`\eqref{eq:main_system_smooth_cap_diff}`)**:
for every `κ = ε_d / ε_c ∈ (0, ∞)` there exist unique `s⁻(κ), s⁺(κ) ∈ [0, 1]` and
`v(κ) ∈ [v_min, v_max]` realizing an admissible, speed-compatible `c`-shock for the diffusion
regularization `\eqref{eq:main_system_smooth_cap_diff}`. -/
theorem theorem1_diff {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) :
    let d₁ := adsorptionChordSlope a 1 0
    let vm := vMin f d₁
    let vM := vMax f d₁ 0 1
    0 < vm ∧ vm < vM ∧
      (∀ ⦃κ : ℝ⦄, 0 < κ →
        let sMinus := sMinusOfKappa .diff hf ha hA 1 0 κ
        let sPlus := sPlusOfKappa .diff hf ha hA 1 0 κ
        let v := vOfKappa .diff hf ha hA 1 0 κ
        sMinus ∈ Icc (0 : ℝ) 1 ∧ sPlus ∈ Icc (0 : ℝ) 1 ∧ v ∈ Icc vm vM ∧
          IsSWave (1, 1) (sMinus, 1) ∧
          IsAdmissibleCShockDiff f a A (sMinus, 1) (sPlus, 0) v κ ∧
          IsSWave (sPlus, 0) (0, 0) ∧
          IsRiemannTripleCompatible f a sMinus sPlus v ∧
          (∀ sMinus' sPlus' v' : ℝ,
            IsAdmissibleCShockDiff f a A (sMinus', 1) (sPlus', 0) v' κ →
            IsRiemannTripleCompatible f a sMinus' sPlus' v' →
            sMinus' = sMinus ∧ sPlus' = sPlus ∧ v' = v)) ∧
      AntitoneOn (vOfKappa .diff hf ha hA 1 0) (Ioi 0) ∧
      StrictAntiOn (vOfKappa .diff hf ha hA 1 0) (Ioi (kappaCrit .diff hf ha hA 1 0)) ∧
      ContinuousOn (vOfKappa .diff hf ha hA 1 0) (Ioi 0) ∧
      Tendsto (vOfKappa .diff hf ha hA 1 0) atTop (𝓝 vm) ∧
      Tendsto (vOfKappa .diff hf ha hA 1 0) (𝓝[>] 0) (𝓝 vM) := by
  have h := theorem1_system .diff hf ha hA
  refine ⟨h.1, h.2.1, fun κ hκ ↦ ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  have hk := h.2.2.2.1 hκ
  exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1,
    hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2⟩

end

end Theorem1

section ConcreteWitnessesAndErratum

public section

/-- **Lemma 8 Erratum Counterexample (`05-Proof.tex` `\label{lm:v_max_type-2-3}`)**:
for the paper's motivating symmetric `boomerangFlux`, `modelAdsorption`, and `constOneCapillary`
(satisfying all standing hypotheses `(F1)`--`(F4)`, `(A1)`--`(A3)`, and `A > 0`), the phase
portrait at `v_max` is `PortraitType.typeII_IV` (`sLower 1 = sUpper 1` and `sLower 0 = sUpper 0`),
yet `sLower 0 v_max = sUpper 1 v_max`, so `kappaCrit = 0`, no saddle connection exists at `v_max`
for any `κ > 0`, and `vOfKappa κ < v_max` with strict saturation jump `s⁺(κ) < s⁻(κ)` for every
`κ > 0` (even as `vOfKappa κ → v_max` and the Lax limit collapses to `s⁻ = s⁺ = sTan 0`). -/
theorem lemma8_erratum_boomerang_typeII_IV_counterexample (sys : SystemKind) :
    let hf := fractionalFlowAssumptions_boomerangFlux
    let ha := adsorptionAssumptions_modelAdsorption
    let hA := capillaryAssumptions_constOne
    let d₁ := adsorptionChordSlope modelAdsorption 1 0
    let vM := vMax boomerangFlux d₁ 0 1
    classifyPortrait boomerangFlux d₁ 0 1 vM = .typeII_IV ∧
      sLower boomerangFlux d₁ 0 vM = sUpper boomerangFlux d₁ 1 vM ∧
      kappaCrit sys hf ha hA 1 0 = 0 ∧
      (∀ ⦃κ : ℝ⦄, 0 < κ → ¬ HasSaddleConnection sys hf ha hA 1 0 κ vM) ∧
      (∀ ⦃κ : ℝ⦄, 0 < κ →
        vOfKappa sys hf ha hA 1 0 κ < vM ∧
          sPlusOfKappa sys hf ha hA 1 0 κ < sMinusOfKappa sys hf ha hA 1 0 κ) := by
  have hf := fractionalFlowAssumptions_boomerangFlux
  have ha := adsorptionAssumptions_modelAdsorption
  have hA := capillaryAssumptions_constOne
  obtain ⟨hd1, hcStar_gt, hcStar_lt, _, _, _⟩ := one_zero_chord_bounds hf ha
  obtain ⟨_, _, hpt, _, _, heq_end⟩ := boomerangFlux_lax_degeneracy hd1
  have h7 := lemma7_tendsto_zero_of_sLower_eq_sUpper sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl
    heq_end
  refine ⟨hpt, heq_end, h7.2.1, h7.2.2, fun κ hκ ↦ ?_⟩
  have hκ_gt : kappaCrit sys hf ha hA 1 0 < κ := h7.2.1.symm ▸ hκ
  have hsp := vOfKappa_spec_of_kappaCrit_lt sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl hκ_gt
  have hjmp := (sPlusOfKappa_le_sMinusOfKappa sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl
    hκ).2 hκ_gt
  exact ⟨hsp.1.2, hjmp⟩

/-- **Non-degenerate `Type II-IV` & Theorem 1 witness**: for `asymBoomerangFlux`,
`modelAdsorption`, and `constOneCapillary`, the portrait at `v_max` is `PortraitType.typeII_IV`
with `sLower 0 v_max < sUpper 1 v_max`, `0 < kappaCrit`, `vOfKappa κ = v_max` on `(0, kappaCrit]`,
and `s⁺(κ) < s⁻(κ)` for every `κ > 0`. -/
theorem theorem1_asymBoomerang_witness (sys : SystemKind) :
    let hf := fractionalFlowAssumptions_asymBoomerangFlux
    let ha := adsorptionAssumptions_modelAdsorption
    let hA := capillaryAssumptions_constOne
    let d₁ := adsorptionChordSlope modelAdsorption 1 0
    let vM := vMax asymBoomerangFlux d₁ 0 1
    let κ_c := kappaCrit sys hf ha hA 1 0
    classifyPortrait asymBoomerangFlux d₁ 0 1 vM = .typeII_IV ∧
      0 < κ_c ∧
      (∀ ⦃κ : ℝ⦄, κ ∈ Ioc 0 κ_c → vOfKappa sys hf ha hA 1 0 κ = vM) ∧
      (∀ ⦃κ : ℝ⦄, 0 < κ →
        sPlusOfKappa sys hf ha hA 1 0 κ < sMinusOfKappa sys hf ha hA 1 0 κ) := by
  have hf := fractionalFlowAssumptions_asymBoomerangFlux
  have ha := adsorptionAssumptions_modelAdsorption
  have hA := capillaryAssumptions_constOne
  obtain ⟨hd1, hcStar_gt, hcStar_lt, _, _, _⟩ := one_zero_chord_bounds hf ha
  obtain ⟨_, hpt, hgap⟩ := asymBoomerangFlux_nondegenerate_typeII_IV hd1
  have h8 := lemma8_vMax_nondegenerate sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl hgap
  refine ⟨hpt, h8.1, fun κ hκ ↦ vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA le_rfl hcStar_gt
      hcStar_lt le_rfl hκ.1 hκ.2, fun κ hκ ↦ ?_⟩
  rcases le_or_gt κ (kappaCrit sys hf ha hA 1 0) with hle | hgt
  · simpa only [sPlusOfKappa_def, sMinusOfKappa_def,
      vOfKappa_eq_vMax_of_le_kappaCrit sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl hκ hle]
      using hgap
  · exact (sPlusOfKappa_le_sMinusOfKappa sys hf ha hA le_rfl hcStar_gt hcStar_lt le_rfl hκ).2 hgt

end

end ConcreteWitnessesAndErratum

end Papers.arxiv_2111_15001

end
