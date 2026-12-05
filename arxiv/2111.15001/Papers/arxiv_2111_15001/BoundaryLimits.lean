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

public import Papers.arxiv_2111_15001.ShootingAndMonotonicity

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Boundary Behavior of `κ(v)` at `v_min` and `v_max` (Lemmas 6--8)

Formalizes the asymptotic limits and boundary saddle-connection classification (`05-Proof.tex`
lines 234--290 of `arXiv:2111.15001v1`) for arbitrary `0 ≤ c⁺ < c_* < c⁻ ≤ 1` and both systems
`SystemKind.nonEq` and `SystemKind.diff`:

1. **Critical threshold `kappaCrit`**: `sInf (kappaOfV '' Ioo vMin vMax)` and convergence
   `Tendsto (kappaOfV ...) (𝓝[<] vMax) (𝓝[>] kappaCrit)`.
2. **Lemma 6 (`lemma6_kappa_tendsto_atTop_at_vMin`)**:
   `Tendsto (kappaOfV ...) (𝓝[>] vMin) atTop`, proved by ruling out a finite limit `κ_hat > 0`
   via parameter continuity of `sStable` / `sUnstable` at `(κ_hat, vMin)` and
   `typeI_II_no_connection`.
3. **Lemma 7 (`lemma7_tendsto_zero_of_sLower_eq_sUpper`)**: whenever
   `sLower f d₁ c⁺ vMax = sUpper f d₁ c⁻ vMax` (all `Type II-III` portraits and degenerate
   `Type II-IV` portraits such as `boomerangFlux`), `kappaOfV v → 0⁺` as `v → vMax⁻`,
   `kappaCrit = 0`, and no saddle connection exists at `vMax` for any `κ > 0`.
4. **Lemma 8 (`lemma8_vMax_nondegenerate`)**: whenever
   `sLower f d₁ c⁺ vMax < sUpper f d₁ c⁻ vMax`, `kappaCrit > 0`, a saddle connection at `vMax`
   exists for every `κ ∈ (0, kappaCrit]` (handling all three endpoint tangency cases
   `vMax < vTan c⁺`, `vMax < vTan c⁻`, and `vMax = vTan c⁺ = vTan c⁻`), and none exists for
   `κ > kappaCrit`.
5. **Existence and uniqueness of `v(κ)` for `κ > kappaCrit`**:
   `exists_unique_v_of_kappa_gt_kappaCrit`.

## Main declarations

* `Papers.arxiv_2111_15001.kappaCrit`, `kappaCrit_nonneg`, `tendsto_kappaOfV_at_vMax`.
* `Papers.arxiv_2111_15001.lemma6_kappa_tendsto_atTop_at_vMin`.
* `Papers.arxiv_2111_15001.lemma7_tendsto_zero_of_sLower_eq_sUpper`.
* `Papers.arxiv_2111_15001.lemma8_vMax_nondegenerate`.
* `Papers.arxiv_2111_15001.exists_unique_v_of_kappa_gt_kappaCrit`.

## Source correspondence

* `05-Proof.tex` lines 234--290 (`\label{lm:kappa_infinity}`, Lemma 7,
  and Proposition/Theorem 2 boundary behavior).
-/

open Filter Metric Set Topology

noncomputable section

namespace Papers.arxiv_2111_15001

section Helpers

private lemma chord_bounds' {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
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

private lemma exists_last_crossing_le' {S : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn S (Icc a b)) (ha : S a ≤ L) (hb : L < S b) :
    ∃ c₁ ∈ Ico a b, S c₁ = L ∧ ∀ c ∈ Ioc c₁ b, L < S c := by
  let E : Set ℝ := Icc a b ∩ S ⁻¹' Iic L
  have hE : BddAbove E := bddAbove_Icc.mono inter_subset_left
  have hc₁ : sSup E ∈ E := (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
    ⟨a, left_mem_Icc.mpr hab.le, ha⟩ hE
  have hlt : sSup E < b := lt_of_le_of_ne hc₁.1.2 fun h ↦ hb.not_ge (h ▸ hc₁.2)
  have hgt : ∀ c ∈ Ioc (sSup E) b, L < S c := fun c hc ↦
    lt_of_not_ge fun hle ↦ hc.1.not_ge (le_csSup hE ⟨⟨hc₁.1.1.trans hc.1.le, hc.2⟩, hle⟩)
  refine ⟨sSup E, ⟨hc₁.1.1, hlt⟩, le_antisymm hc₁.2 (le_of_not_gt fun h ↦ ?_), hgt⟩
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hlt.le (hcont.mono (Icc_subset_Icc_left hc₁.1.1))
    ⟨h.le, hb.le⟩
  exact (hgt x ⟨lt_of_le_of_ne hx.1 fun e ↦ (e ▸ heq).not_lt h, hx.2⟩).ne' heq

private lemma exists_first_crossing_ge' {S : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn S (Icc a b)) (ha : S a < L) (hb : L ≤ S b) :
    ∃ c₁ ∈ Ioc a b, S c₁ = L ∧ ∀ c ∈ Ico a c₁, S c < L := by
  let R : ℝ → ℝ := fun x ↦ -S (a + b - x)
  have hR : ContinuousOn R (Icc a b) := (hcont.comp (continuous_const.sub
    continuous_id).continuousOn fun x hx ↦ ⟨by change a ≤ a + b - x; linarith [hx.2],
      by change a + b - x ≤ b; linarith [hx.1]⟩).neg
  obtain ⟨x₁, hx₁, heq, hgt⟩ := exists_last_crossing_le' (L := -L) hab hR
    (by dsimp only [R]; rw [show a + b - a = b by ring]; linarith)
    (by dsimp only [R]; rw [show a + b - b = a by ring]; linarith)
  refine ⟨a + b - x₁, ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩,
    by dsimp only [R] at heq; linarith, fun c hc ↦ ?_⟩
  have h1 := hgt (a + b - c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
  dsimp only [R] at h1; rw [show a + b - (a + b - c) = c by ring] at h1; linarith

private lemma nhds_sign_of_hasDerivAt_pos' {g : ℝ → ℝ} {x₀ d : ℝ} (hx₀ : g x₀ = 0)
    (hd : HasDerivAt g d x₀) (hpos : 0 < d) :
    (∀ᶠ x in 𝓝[<] x₀, g x < 0) ∧ (∀ᶠ x in 𝓝[>] x₀, 0 < g x) := by
  refine ⟨mem_nhdsLT_iff_exists_Ioo_subset.mpr ?_, mem_nhdsGT_iff_exists_Ioo_subset.mpr ?_⟩
  · obtain ⟨a, ha0, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hd.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hpos))
    exact ⟨x₀ + a, add_lt_iff_neg_left x₀ |>.mpr ha0, fun x hx ↦ neg_of_mul_pos_right
      (by simpa [smul_eq_mul, hx₀] using ha ⟨by linarith [hx.1], sub_neg.mpr hx.2⟩)
      (inv_lt_zero.mpr (sub_neg.mpr hx.2)).le⟩
  · obtain ⟨b, hb0, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos))
    exact ⟨x₀ + b, lt_add_of_pos_right x₀ hb0, fun x hx ↦ pos_of_mul_pos_right
      (by simpa [smul_eq_mul, hx₀] using hb ⟨sub_pos.mpr hx.1, by linarith [hx.2]⟩)
      (inv_pos.mpr (sub_pos.mpr hx.1)).le⟩

end Helpers

section CriticalKappaAndLimits

variable (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
  {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)

public section

/-- Critical dissipation ratio `κ_crit = inf_{v ∈ (v_min, v_max)} κ(v)` (`Theorem 2` / Lemma 8). -/
def kappaCrit (cMinus cPlus : ℝ) : ℝ :=
  sInf (kappaOfV sys hf ha hA cMinus cPlus ''
    Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus))

/-- Nonnegativity of `kappaCrit` whenever `0 ≤ c⁺ < c_* < c⁻ ≤ 1`. -/
theorem kappaCrit_nonneg {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    0 ≤ kappaCrit sys hf ha hA cMinus cPlus := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).1.le

/-- Strict lower bound `kappaCrit < kappaOfV v` for every `v ∈ (vMin, vMax)`. -/
theorem kappaCrit_lt_kappaOfV {cPlus cMinus v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hv : v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    kappaCrit sys hf ha hA cMinus cPlus < kappaOfV sys hf ha hA cMinus cPlus v := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vM := vMax f d₁ cPlus cMinus
  set v' := (v + vM) / 2
  have hv' : v' ∈ Ioo (vMin f d₁) vM :=
    ⟨by dsimp [v']; linarith [hv.1, hv.2], by dsimp [v']; linarith [hv.2]⟩
  have hbdd : BddBelow (kappaOfV sys hf ha hA cMinus cPlus '' Ioo (vMin f d₁) vM) :=
    ⟨0, by rintro _ ⟨w, hw, rfl⟩
           exact (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hw).1.le⟩
  have hle : kappaCrit sys hf ha hA cMinus cPlus ≤ kappaOfV sys hf ha hA cMinus cPlus v' :=
    csInf_le hbdd ⟨v', hv', rfl⟩
  have hlt := lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv hv'
    (by dsimp [v']; linarith [hv.2])
  exact hle.trans_lt hlt

/-- Right-hand endpoint limit `kappaOfV v → (kappaCrit)⁺` as `v → (vMax)⁻`. -/
theorem tendsto_kappaOfV_at_vMax {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    Tendsto (kappaOfV sys hf ha hA cMinus cPlus)
      (𝓝[<] (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus))
      (𝓝[>] (kappaCrit sys hf ha hA cMinus cPlus)) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  obtain ⟨_, _, _, _, _, hvm_lt_vM, _⟩ := chord_bounds' hf ha hcP0 hcP_lt hcM_gt hcM1
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_, ?_⟩
  · have hne : (kappaOfV sys hf ha hA cMinus cPlus '' Ioo vm vM).Nonempty :=
      ⟨_, (vm + vM) / 2, ⟨by linarith, by linarith⟩, rfl⟩
    obtain ⟨_, ⟨v₀, hv₀, rfl⟩, hv₀_lt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (kappaCrit sys hf ha hA cMinus cPlus) hε)
    refine ⟨vM - v₀, sub_pos.mpr hv₀.2, fun {v} hv hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hv)] at hdist
    have hv_mem : v ∈ Ioo vm vM := ⟨hv₀.1.trans (by linarith), hv⟩
    have hgt := kappaCrit_lt_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv_mem
    have hlt := lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv₀ hv_mem
      (by linarith)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
    linarith
  · filter_upwards [Ioo_mem_nhdsLT hvm_lt_vM] with v hv
    exact kappaCrit_lt_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv

/-- **Lemma 6**: `kappaOfV ... v → +∞` as `v → (vMin)⁺`. -/
theorem lemma6_kappa_tendsto_atTop_at_vMin {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    Tendsto (kappaOfV sys hf ha hA cMinus cPlus)
      (𝓝[>] (vMin f (adsorptionChordSlope a cMinus cPlus))) atTop := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  obtain ⟨hcPM, hd1, hcP_m, hcM_m, hvm_gt1, hvm_lt_vM, hvM_le⟩ :=
    chord_bounds' hf ha hcP0 hcP_lt hcM_gt hcM1
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  suffices hex : ∃ v₀ ∈ Ioo vm vM, B < kappaOfV sys hf ha hA cMinus cPlus v₀ by
    obtain ⟨v₀, hv₀, hB⟩ := hex
    filter_upwards [Ioo_mem_nhdsGT hv₀.1] with v hv
    have hv_mem : v ∈ Ioo vm vM := ⟨hv.1, hv.2.trans hv₀.2⟩
    exact (hB.trans (lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
      hv_mem hv₀ hv.2)).le
  by_contra hno; push Not at hno
  let S := kappaOfV sys hf ha hA cMinus cPlus '' Ioo vm vM
  have hS_ne : S.Nonempty := ⟨_, (vm + vM) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨B, by rintro _ ⟨v, hv, rfl⟩; exact hno v hv⟩
  set κ_hat := sSup S
  have hκ_hat_pos : 0 < κ_hat :=
    (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
      (v := (vm + vM) / 2) ⟨by linarith, by linarith⟩).1.trans_le
      (le_csSup hS_bdd ⟨(vm + vM) / 2, ⟨by linarith, by linarith⟩, rfl⟩)
  set c₀ := cStar f d₁
  have hc₀ : c₀ ∈ Ioo cPlus cMinus := ⟨hcP_lt, hcM_gt⟩
  have hvm_ltP : vm < vTan f d₁ cPlus :=
    ((vMin_and_cStar_spec hf hd1).2.2.2.2 cPlus hcP_m hcP_lt.ne).1
  have hvm_ltM : vm < vTan f d₁ cMinus :=
    ((vMin_and_cStar_spec hf hd1).2.2.2.2 cMinus hcM_m hcM_gt.ne').1
  let Δ : ℝ × ℝ → ℝ := fun p ↦
    sStable sys hf ha hA cMinus cPlus p.1 p.2 c₀ - sUnstable sys hf ha hA cMinus cPlus p.1 p.2 c₀
  let U : Set (ℝ × ℝ) :=
    Ioi (0 : ℝ) ×ˢ Ioo (1 / (1 + d₁)) (min (vTan f d₁ cPlus) (vTan f d₁ cMinus))
  have hΔ_cont : ContinuousWithinAt Δ U (κ_hat, vm) := by
    have hcS := ((continuousOn_sStable_param sys hf ha hA hcP0 hcPM hcM1 hc₀).continuousWithinAt
      (x := (κ_hat, vm)) ⟨hκ_hat_pos, hvm_gt1.le, hvm_ltP⟩).mono
      (fun (_ : ℝ × ℝ) (hp : _ ∈ U) ↦ ⟨hp.1, hp.2.1.le, hp.2.2.trans_le (min_le_left _ _)⟩)
    have hcU := ((continuousOn_sUnstable_param sys hf ha hA hcP0 hcPM hcM1 hc₀).continuousWithinAt
      (x := (κ_hat, vm)) ⟨hκ_hat_pos, hvm_gt1, hvm_ltM⟩).mono
      (fun (_ : ℝ × ℝ) (hp : _ ∈ U) ↦ ⟨hp.1, hp.2.1, hp.2.2.trans_le (min_le_right _ _)⟩)
    exact hcS.sub hcU
  have hκ_tend : Tendsto (kappaOfV sys hf ha hA cMinus cPlus) (𝓝[Ioo vm vM] vm) (𝓝 κ_hat) := by
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨_, ⟨v₁, hv₁, rfl⟩, hv₁_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self κ_hat hε)
    refine ⟨v₁ - vm, sub_pos.mpr hv₁.1, fun {v} hv hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hv.1)] at hdist
    have hlt :=
      lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv hv₁ (by linarith)
    have hle := le_csSup hS_bdd ⟨v, hv, rfl⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith
  have hv_tend : Tendsto id (𝓝[Ioo vm vM] vm) (𝓝 vm) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp_tend : Tendsto (fun v ↦ (kappaOfV sys hf ha hA cMinus cPlus v, v)) (𝓝[Ioo vm vM] vm)
      (𝓝[Ioi 0 ×ˢ Ioo (1 / (1 + d₁)) (min (vTan f d₁ cPlus) (vTan f d₁ cMinus))] (κ_hat, vm)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hκ_tend.prodMk_nhds hv_tend,
      Eventually.mono self_mem_nhdsWithin fun v hv ↦
        ⟨(kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).1, hvm_gt1.trans hv.1,
          hv.2.trans_le hvM_le⟩⟩
  have hΔ_eq0 : (fun v ↦ Δ (kappaOfV sys hf ha hA cMinus cPlus v, v)) =ᶠ[𝓝[Ioo vm vM] vm] 0 := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hconn := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).2.1
    have hκ_pos := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).1
    exact sub_eq_zero.mpr ((hasSaddleConnection_iff_sStable_eq_sUnstable sys hf ha hA hcP0 hcPM
      hcM1 hκ_pos (hvm_gt1.trans hv.1) (hv.2.trans_le hvM_le) hc₀).mp hconn)
  have hneBot : (𝓝[Ioo vm vM] vm).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hvm_lt_vM.ne]
    exact left_mem_Icc.mpr hvm_lt_vM.le
  have hΔ_hat : Δ (κ_hat, vm) = 0 :=
    tendsto_nhds_unique ((hΔ_cont.tendsto.comp hp_tend).congr' hΔ_eq0) tendsto_const_nhds
  exact (typeI_II_no_connection sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ_hat_pos).2.2
    ((hasSaddleConnection_iff_sStable_eq_sUnstable sys hf ha hA hcP0 hcPM hcM1 hκ_hat_pos
      hvm_gt1 (lt_min hvm_ltP hvm_ltM) hc₀).mpr (sub_eq_zero.mp hΔ_hat))

/-- **Lemma 7 (`05-Proof.tex` lines 267--277)**: whenever `sLower c⁺ vMax = sUpper c⁻ vMax`
(covering every `Type II-III` portrait and degenerate `Type II-IV` cases such as `boomerangFlux`),
`kappaOfV v → 0⁺` as `v → vMax⁻`, `kappaCrit = 0`, and no saddle connection exists at `vMax`. -/
theorem lemma7_tendsto_zero_of_sLower_eq_sUpper {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (heq_end : sLower f (adsorptionChordSlope a cMinus cPlus) cPlus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) =
      sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    let vM := vMax f d₁ cPlus cMinus
    Tendsto (kappaOfV sys hf ha hA cMinus cPlus) (𝓝[<] vM) (𝓝[>] 0) ∧
      kappaCrit sys hf ha hA cMinus cPlus = 0 ∧
      ∀ ⦃κ : ℝ⦄, 0 < κ → ¬ HasSaddleConnection sys hf ha hA cMinus cPlus κ vM := by
  dsimp only
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  obtain ⟨_, hd1, hcP_m, hcM_m, hvm_gt1, hvm_lt_vM, hvM_le⟩ :=
    chord_bounds' hf ha hcP0 hcP_lt hcM_gt hcM1
  set v₀ := (vm + vM) / 2
  have hv₀ : v₀ ∈ Ioo vm vM := ⟨by dsimp [v₀]; linarith, by dsimp [v₀]; linarith⟩
  obtain ⟨C, _, hC⟩ := exists_kappa_le_mul_gap_of_hasSaddleConnection sys hf ha hA
    hcP0 hcP_lt hcM_gt hcM1 hv₀
  have hvM_pos : 0 < vM := lt_trans (by positivity) (hvm_gt1.trans hvm_lt_vM)
  have hle_P : 𝓝[<] vM ≤ 𝓝[Ioc 0 (vTan f d₁ cPlus)] vM := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Eventually.mono (Ioo_mem_nhdsLT hvM_pos) fun _ hv ↦
      ⟨hv.1, hv.2.le.trans (hvM_le.trans (min_le_left _ _))⟩))
  have hle_M : 𝓝[<] vM ≤ 𝓝[Icc (1 / (1 + d₁)) (vTan f d₁ cMinus)] vM := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Eventually.mono (Ioo_mem_nhdsLT (hvm_gt1.trans hvm_lt_vM))
      fun _ hv ↦ ⟨hv.1.le, hv.2.le.trans (hvM_le.trans (min_le_right _ _))⟩))
  have htL := ((continuousOn_sLower hf hd1 hcP_m).continuousWithinAt
    ⟨hvM_pos, hvM_le.trans (min_le_left _ _)⟩).mono_left hle_P
  have htU := ((continuousOn_sUpper hf hd1 hcM_m).continuousWithinAt
    ⟨(hvm_gt1.trans hvm_lt_vM).le, hvM_le.trans (min_le_right _ _)⟩).mono_left hle_M
  have ht_gap : Tendsto (fun v ↦ C * (sUpper f d₁ cMinus v - sLower f d₁ cPlus v))
      (𝓝[<] vM) (𝓝 0) := by
    have hlim := (htU.sub htL).const_mul C
    change Tendsto (fun v ↦ C * (sUpper f d₁ cMinus v - sLower f d₁ cPlus v)) (𝓝[<] vM)
      (𝓝 (C * (sUpper f d₁ cMinus vM - sLower f d₁ cPlus vM))) at hlim
    rwa [← heq_end, sub_self, mul_zero] at hlim
  have ht0 : Tendsto (kappaOfV sys hf ha hA cMinus cPlus) (𝓝[<] vM) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_gap ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT hvm_lt_vM] with v hv
      exact (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).1.le
    · filter_upwards [Ioo_mem_nhdsLT hv₀.2] with v hv
      have hv_mem : v ∈ Ioo vm vM := ⟨hv₀.1.trans hv.1, hv.2⟩
      exact hC ⟨hv.1.le, hv.2.le⟩ (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv_mem).1
        (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv_mem).2.1
  have ht_gt : Tendsto (kappaOfV sys hf ha hA cMinus cPlus) (𝓝[<] vM) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.mono (Ioo_mem_nhdsLT hvm_lt_vM) fun v hv ↦
      (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).1⟩
  have hcrit0 : kappaCrit sys hf ha hA cMinus cPlus = 0 := tendsto_nhds_unique
    ((tendsto_kappaOfV_at_vMax sys hf ha hA hcP0 hcP_lt hcM_gt hcM1).mono_right nhdsWithin_le_nhds)
    ht0
  exact ⟨ht_gt, hcrit0, fun κ hκ ↦ typeII_III_no_connection sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
    hκ (hvm_gt1.trans hvm_lt_vM).le hvM_le heq_end⟩

end

end CriticalKappaAndLimits

section Lemma8AndInverseV

variable (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
  {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)

private lemma kappaCrit_pos_of_gap {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hgap : sLower f (adsorptionChordSlope a cMinus cPlus) cPlus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) <
      sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    0 < kappaCrit sys hf ha hA cMinus cPlus := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  obtain ⟨_, _, _, _, _, hvm_lt_vM, _⟩ := chord_bounds' hf ha hcP0 hcP_lt hcM_gt hcM1
  obtain ⟨κ_lo, hκ_lo_pos, hκ_lo⟩ := exists_pos_kappa_le_of_hasSaddleConnection_typeII_IV
    sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgap
  refine hκ_lo_pos.trans_le (le_csInf ⟨_, (vm + vM) / 2, ⟨by linarith, by linarith⟩, rfl⟩ ?_)
  rintro _ ⟨v, hv, rfl⟩
  by_cases hge : (vm + vM) / 2 ≤ v
  · exact hκ_lo ⟨hge, hv.2⟩ (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).1
      (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).2.1
  · push Not at hge
    set v_r := (vm + vM) / 2
    have hv_r : v_r ∈ Ioo vm vM := ⟨by dsimp [v_r]; linarith, by dsimp [v_r]; linarith⟩
    have hκr := hκ_lo ⟨le_rfl, hv_r.2⟩ (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv_r).1
      (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv_r).2.1
    exact hκr.trans (lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
      hv hv_r hge).le

private lemma exists_connectingOrbit_kappaCrit_vMax {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hgap : sLower f (adsorptionChordSlope a cMinus cPlus) cPlus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) <
      sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    let vM := vMax f d₁ cPlus cMinus
    let κ_c := kappaCrit sys hf ha hA cMinus cPlus
    ∃ s_star ∈ Ioo (0 : ℝ) 1, IsConnectingOrbit sys hf ha hA cMinus cPlus κ_c vM
      (sUpper f d₁ cMinus vM) (sLower f d₁ cPlus vM) s_star ((cPlus + cMinus) / 2) := by
  dsimp only
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  set κ_c := kappaCrit sys hf ha hA cMinus cPlus
  set c₀ := (cPlus + cMinus) / 2
  obtain ⟨hcPM, hd1, hcP_m, hcM_m, hvm_gt1, hvm_lt_vM, hvM_le⟩ :=
    chord_bounds' hf ha hcP0 hcP_lt hcM_gt hcM1
  have hc₀ : c₀ ∈ Ioo cPlus cMinus := ⟨by dsimp [c₀]; linarith, by dsimp [c₀]; linarith⟩
  have hκ_c_pos := kappaCrit_pos_of_gap sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgap
  have hvM_gt1 : 1 / (1 + d₁) < vM := hvm_gt1.trans hvm_lt_vM
  have hvM_pos : 0 < vM := lt_trans (by positivity) hvM_gt1
  have hvm_pos : 0 < vm := lt_trans (by positivity) hvm_gt1
  have hvM_leP : vM ≤ vTan f d₁ cPlus := hvM_le.trans (min_le_left _ _)
  have hvM_leM : vM ≤ vTan f d₁ cMinus := hvM_le.trans (min_le_right _ _)
  let v_seq : ℕ → ℝ := fun n ↦ vM - (vM - vm) / ((n : ℝ) + 2)
  have hv_mem : ∀ n : ℕ, v_seq n ∈ Ioo vm vM := fun n ↦ by
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hdiv_pos : 0 < (vM - vm) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hvm_lt_vM) (by linarith)
    have hdiv_lt : (vM - vm) / ((n : ℝ) + 2) < vM - vm :=
      div_lt_self (sub_pos.mpr hvm_lt_vM) hden
    exact ⟨by dsimp [v_seq]; linarith, by dsimp [v_seq]; linarith⟩
  have hv_tend : Tendsto v_seq atTop (𝓝[<] vM) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hv_mem n).2⟩
    have h0 : Tendsto (fun n : ℕ ↦ (vM - vm) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [v_seq] using tendsto_const_nhds.sub h0
  let κ_seq : ℕ → ℝ := fun n ↦ kappaOfV sys hf ha hA cMinus cPlus (v_seq n)
  have hκ_tend : Tendsto κ_seq atTop (𝓝 κ_c) :=
    ((tendsto_kappaOfV_at_vMax sys hf ha hA hcP0 hcP_lt hcM_gt hcM1).mono_right
      nhdsWithin_le_nhds).comp hv_tend
  let s_seq : ℕ → ℝ := fun n ↦ sStable sys hf ha hA cMinus cPlus (κ_seq n) (v_seq n) c₀
  have hbounds_seq : ∀ n : ℕ, ∀ c ∈ Ioo cPlus cMinus,
      orbitS sys hf ha hA cMinus cPlus (κ_seq n) (v_seq n) (s_seq n) c₀ c ∈
        Ioo (sLower f d₁ cPlus (v_seq n)) (sUpper f d₁ cMinus (v_seq n)) := fun n c hc ↦ by
    have hvn := hv_mem n
    have hκn := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hvn).1
    have hcn := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hvn).2.1
    have hvn_gt1 : 1 / (1 + d₁) < v_seq n := hvm_gt1.trans hvn.1
    have hvn_pos : 0 < v_seq n := lt_trans (by positivity) hvn_gt1
    have hvn_end : v_seq n < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := hvn.2.trans_le hvM_le
    have hvn_ltP := hvn_end.trans_le (min_le_left _ _)
    have hvn_ltM := hvn_end.trans_le (min_le_right _ _)
    have heq_n : ∀ x ∈ Ioo cPlus cMinus, sStable sys hf ha hA cMinus cPlus (κ_seq n) (v_seq n) x =
        sUnstable sys hf ha hA cMinus cPlus (κ_seq n) (v_seq n) x := fun x hx ↦
      (hasSaddleConnection_iff_sStable_eq_sUnstable sys hf ha hA hcP0 hcPM hcM1 hκn hvn_gt1
        hvn_end hx).mp hcn
    have horb_n : ∀ x ∈ Ioo cPlus cMinus,
        orbitS sys hf ha hA cMinus cPlus (κ_seq n) (v_seq n) (s_seq n) c₀ x =
          sStable sys hf ha hA cMinus cPlus (κ_seq n) (v_seq n) x := fun x hx ↦
      sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκn hvn_pos hvn_ltP hc₀ hx
    have h01_n : ∀ x ∈ Ioo cPlus cMinus,
        orbitS sys hf ha hA cMinus cPlus (κ_seq n) (v_seq n) (s_seq n) c₀ x ∈ Ioo (0 : ℝ) 1 :=
      fun x hx ↦ horb_n x hx ▸ ⟨sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκn hvn_pos hvn_ltP x hx,
        heq_n x hx ▸ sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκn hvn_gt1 hvn_ltM x hx⟩
    have hconn_n : IsConnectingOrbit sys hf ha hA cMinus cPlus (κ_seq n) (v_seq n)
        (sUpper f d₁ cMinus (v_seq n)) (sLower f d₁ cPlus (v_seq n)) (s_seq n) c₀ :=
      ⟨hc₀, (orbitS_self sys hf ha hA hcP0 hcM1 (κ_seq n) (v_seq n) (s_seq n) hc₀) ▸ h01_n c₀ hc₀,
        h01_n, (tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hκn hvn_pos hvn_ltP).congr'
          (Eventually.mono (Ioo_mem_nhdsGT hcPM) fun x hx ↦ (horb_n x hx).symm),
        (tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hκn hvn_gt1 hvn_ltM).congr'
          (Eventually.mono (Ioo_mem_nhdsLT hcPM) fun x hx ↦ by rw [← heq_n x hx, horb_n x hx])⟩
    exact (prop2_D sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκn hvn_gt1.le hvn_end.le hconn_n).2.2.2
      c hc
  have hLm := sLower_spec hf hd1 hcP_m hvm_pos (hvm_lt_vM.le.trans hvM_leP)
  have hUm := sUpper_spec hf hd1 hcM_m hvm_gt1.le (hvm_lt_vM.le.trans hvM_leM)
  have hLM := sLower_spec hf hd1 hcP_m hvM_pos hvM_leP
  have hUM := sUpper_spec hf hd1 hcM_m hvM_gt1.le hvM_leM
  have hs_box : ∀ n : ℕ, s_seq n ∈ Icc (sLower f d₁ cPlus vm) (sUpper f d₁ cMinus vm) := fun n ↦ by
    have hvn := hv_mem n
    have hb := hbounds_seq n c₀ hc₀
    rw [orbitS_self sys hf ha hA hcP0 hcM1 (κ_seq n) (v_seq n) (s_seq n) hc₀] at hb
    have hL_le := (strictMonoOn_sLower hf hd1 hcP_m).monotoneOn
      ⟨hvm_pos, hvm_lt_vM.le.trans hvM_leP⟩
      ⟨lt_trans (by positivity) (hvm_gt1.trans hvn.1), hvn.2.le.trans hvM_leP⟩ hvn.1.le
    have hU_le := (strictAntiOn_sUpper hf hd1 hcM_m).antitoneOn
      ⟨hvm_gt1.le, hvm_lt_vM.le.trans hvM_leM⟩
      ⟨(hvm_gt1.trans hvn.1).le, hvn.2.le.trans hvM_leM⟩ hvn.1.le
    exact ⟨hL_le.trans hb.1.le, hb.2.le.trans hU_le⟩
  obtain ⟨s_star, _, φ, hφ_mono, hs_tend⟩ := isCompact_Icc.tendsto_subseq hs_box
  have hv_φ : Tendsto (fun n ↦ v_seq (φ n)) atTop (𝓝[<] vM) := hv_tend.comp hφ_mono.tendsto_atTop
  have hκ_φ : Tendsto (fun n ↦ κ_seq (φ n)) atTop (𝓝 κ_c) := hκ_tend.comp hφ_mono.tendsto_atTop
  set S_star := orbitS sys hf ha hA cMinus cPlus κ_c vM s_star c₀
  have horb_tend : ∀ c ∈ Ioo cPlus cMinus,
      Tendsto (fun n ↦ orbitS sys hf ha hA cMinus cPlus (κ_seq (φ n)) (v_seq (φ n))
        (s_seq (φ n)) c₀ c) atTop (𝓝 (S_star c)) := fun c hc ↦ by
    have hcont := (continuousOn_orbitS sys hf ha hA hcP0 hcPM hcM1).continuousWithinAt
      (x := ((κ_c, vM), (s_star, (c₀, c)))) ⟨⟨hκ_c_pos, hvM_pos⟩, trivial, hc₀, hc⟩
    have harg : Tendsto (fun n ↦ ((κ_seq (φ n), v_seq (φ n)), (s_seq (φ n), (c₀, c)))) atTop
        (𝓝[(Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (univ ×ˢ (Ioo cPlus cMinus ×ˢ Ioo cPlus cMinus))]
          ((κ_c, vM), (s_star, (c₀, c)))) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(hκ_φ.prodMk_nhds (hv_φ.mono_right nhdsWithin_le_nhds)).prodMk_nhds
          (hs_tend.prodMk_nhds tendsto_const_nhds), Eventually.of_forall fun n ↦
            ⟨⟨(kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 (hv_mem (φ n))).1,
              lt_trans (by positivity) (hvm_gt1.trans (hv_mem (φ n)).1)⟩, trivial, hc₀, hc⟩⟩
    exact hcont.tendsto.comp harg
  have hL_φ : Tendsto (fun n ↦ sLower f d₁ cPlus (v_seq (φ n))) atTop (𝓝 (sLower f d₁ cPlus vM)) :=
    ((continuousOn_sLower hf hd1 hcP_m).continuousWithinAt ⟨hvM_pos, hvM_leP⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hv_φ.mono_right nhdsWithin_le_nhds,
        Eventually.of_forall fun n ↦ ⟨lt_trans (by positivity) (hvm_gt1.trans (hv_mem (φ n)).1),
          (hv_mem (φ n)).2.le.trans hvM_leP⟩⟩)
  have hU_φ : Tendsto (fun n ↦ sUpper f d₁ cMinus (v_seq (φ n))) atTop
      (𝓝 (sUpper f d₁ cMinus vM)) :=
    ((continuousOn_sUpper hf hd1 hcM_m).continuousWithinAt ⟨hvM_gt1.le, hvM_leM⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hv_φ.mono_right nhdsWithin_le_nhds,
        Eventually.of_forall fun n ↦ ⟨(hvm_gt1.trans (hv_mem (φ n)).1).le,
          (hv_mem (φ n)).2.le.trans hvM_leM⟩⟩)
  have hS_bounds : ∀ c ∈ Ioo cPlus cMinus,
      S_star c ∈ Icc (sLower f d₁ cPlus vM) (sUpper f d₁ cMinus vM) := fun c hc ↦
    ⟨le_of_tendsto_of_tendsto hL_φ (horb_tend c hc)
        (Eventually.of_forall fun n ↦ (hbounds_seq (φ n) c hc).1.le),
      le_of_tendsto_of_tendsto (horb_tend c hc) hU_φ
        (Eventually.of_forall fun n ↦ (hbounds_seq (φ n) c hc).2.le)⟩
  have hS_Ioo : ∀ c ∈ Ioo cPlus cMinus, S_star c ∈ Ioo (0 : ℝ) 1 := fun c hc ↦
    ⟨hLM.1.1.trans_le (hS_bounds c hc).1, (hS_bounds c hc).2.trans_lt (hUM.2.2.2.2.1 hvM_gt1)⟩
  have hs_star_Ioo : s_star ∈ Ioo (0 : ℝ) 1 := by
    have h := hS_Ioo c₀ hc₀
    rwa [show S_star c₀ = s_star from orbitS_self sys hf ha hA hcP0 hcM1 κ_c vM s_star hc₀] at h
  have hPlus_tend : Tendsto S_star (𝓝[>] cPlus) (𝓝 (sLower f d₁ cPlus vM)) := by
    rcases eq_or_lt_of_le hvM_leP with hvM_eq | hvM_lt
    · rcases prop1_C_orbitS_forward sys hf ha hA hcP0 hcPM hcM1 hκ_c_pos hvM_gt1.le
        hs_star_Ioo hc₀ with ⟨c₁, hc₁, hSc₁, _⟩ | ⟨_, sPlus, hsP_Icc, hsP_eq, hStend⟩
      · exact False.elim ((hS_Ioo c₁ ⟨hc₁.1, hc₁.2.trans hc₀.2⟩).1.ne' hSc₁)
      · rcases nullcline_slice_dichotomy hf hd1 hcP_m hvM_pos hsP_Icc hsP_eq with
          ⟨_, hs_tan⟩ | ⟨_, hlt, _⟩ | ⟨hlt, _⟩
        · rwa [hs_tan, ← hLM.2.2.2.2.2 hvM_eq] at hStend
        · exact False.elim (hvM_eq.not_lt hlt)
        · exact False.elim (hvM_gt1.not_gt hlt)
    · have hst_tend : Tendsto (fun n ↦ sStable sys hf ha hA cMinus cPlus (κ_seq (φ n))
          (v_seq (φ n)) c₀) atTop (𝓝 (sStable sys hf ha hA cMinus cPlus κ_c vM c₀)) :=
        ((continuousOn_sStable_param sys hf ha hA hcP0 hcPM hcM1 hc₀).continuousWithinAt
          (x := (κ_c, vM)) ⟨hκ_c_pos, hvM_gt1.le, hvM_lt⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨hκ_φ.prodMk_nhds (hv_φ.mono_right nhdsWithin_le_nhds), Eventually.of_forall fun n ↦
              ⟨(kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 (hv_mem (φ n))).1,
                (hvm_gt1.trans (hv_mem (φ n)).1).le,
                (hv_mem (φ n)).2.trans hvM_lt⟩⟩)
      have hs_eq_st : s_star = sStable sys hf ha hA cMinus cPlus κ_c vM c₀ :=
        tendsto_nhds_unique hs_tend hst_tend
      have hS_eq : ∀ c ∈ Ioo cPlus cMinus, S_star c = sStable sys hf ha hA cMinus cPlus κ_c vM c :=
        fun c hc ↦ by
          dsimp [S_star]; rw [hs_eq_st]
          exact sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_c_pos hvM_pos hvM_lt hc₀ hc
      exact (tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ_c_pos hvM_pos hvM_lt).congr'
        (Eventually.mono (Ioo_mem_nhdsGT hcPM) fun c hc ↦ (hS_eq c hc).symm)
  have hMinus_tend : Tendsto S_star (𝓝[<] cMinus) (𝓝 (sUpper f d₁ cMinus vM)) := by
    rcases eq_or_lt_of_le hvM_leM with hvM_eq | hvM_lt
    · rcases prop1_C_orbitS_backward sys hf ha hA hcP0 hcPM hcM1 hκ_c_pos hvM_pos
        hs_star_Ioo hc₀ with ⟨c₁, hc₁, hSc₁, _⟩ | ⟨_, sMinus, hsM_Icc, hsM_eq, hStend⟩
      · exact False.elim ((hS_Ioo c₁ ⟨hc₀.1.trans hc₁.1, hc₁.2⟩).2.ne hSc₁)
      · rcases nullcline_slice_dichotomy hf hd1 hcM_m hvM_pos hsM_Icc hsM_eq with
          ⟨_, hs_tan⟩ | ⟨_, hlt, _⟩ | ⟨hlt, _⟩
        · rwa [hs_tan, ← hUM.2.2.2.2.2.2 hvM_eq] at hStend
        · exact False.elim (hvM_eq.not_lt hlt)
        · exact False.elim (hvM_gt1.not_gt hlt)
    · have hun_tend : Tendsto (fun n ↦ sUnstable sys hf ha hA cMinus cPlus (κ_seq (φ n))
          (v_seq (φ n)) c₀) atTop (𝓝 (sUnstable sys hf ha hA cMinus cPlus κ_c vM c₀)) :=
        ((continuousOn_sUnstable_param sys hf ha hA hcP0 hcPM hcM1 hc₀).continuousWithinAt
          (x := (κ_c, vM)) ⟨hκ_c_pos, hvM_gt1, hvM_lt⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨hκ_φ.prodMk_nhds (hv_φ.mono_right nhdsWithin_le_nhds), Eventually.of_forall fun n ↦
              ⟨(kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 (hv_mem (φ n))).1,
                hvm_gt1.trans (hv_mem (φ n)).1,
                (hv_mem (φ n)).2.trans hvM_lt⟩⟩)
      have hs_eq_un : s_star = sUnstable sys hf ha hA cMinus cPlus κ_c vM c₀ := by
        have hs_un : ∀ n : ℕ, s_seq n =
            sUnstable sys hf ha hA cMinus cPlus (κ_seq n) (v_seq n) c₀ := fun n ↦ by
          have hvn := hv_mem n
          exact (hasSaddleConnection_iff_sStable_eq_sUnstable sys hf ha hA hcP0 hcPM hcM1
            (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hvn).1 (hvm_gt1.trans hvn.1)
            (hvn.2.trans_le hvM_le) hc₀).mp
            (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hvn).2.1
        exact tendsto_nhds_unique (hs_tend.congr fun n ↦ hs_un (φ n)) hun_tend
      have hS_eq : ∀ c ∈ Ioo cPlus cMinus,
          S_star c = sUnstable sys hf ha hA cMinus cPlus κ_c vM c := fun c hc ↦ by
        dsimp [S_star]; rw [hs_eq_un]
        exact sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_c_pos hvM_gt1 hvM_lt hc₀ hc
      exact (tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ_c_pos hvM_gt1 hvM_lt).congr'
        (Eventually.mono (Ioo_mem_nhdsLT hcPM) fun c hc ↦ (hS_eq c hc).symm)
  exact ⟨s_star, hs_star_Ioo, hc₀, hs_star_Ioo, hS_Ioo, hPlus_tend, hMinus_tend⟩

include hf ha hA in
private lemma no_cross_first_ge_crit {cPlus cMinus κ_c κ vM a₀ b₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hκ_lt : κ < κ_c) (hv : 0 < vM)
    (hab : a₀ < b₀) (hsub : Icc a₀ b₀ ⊆ Ioo cPlus cMinus)
    (S S_crit : ℝ → ℝ)
    (hS_cont : ContinuousOn S (Icc a₀ b₀)) (hSc_cont : ContinuousOn S_crit (Icc a₀ b₀))
    (hS_der : ∀ c ∈ Ioc a₀ b₀, S c ∈ Icc (0 : ℝ) 1 →
      HasDerivAt S (sSlope sys f a A cMinus cPlus κ vM (S c, c)) c)
    (hSc_der : ∀ c ∈ Ioc a₀ b₀,
      HasDerivAt S_crit (sSlope sys f a A cMinus cPlus κ_c vM (S_crit c, c)) c)
    (hSc_Ioo : ∀ c ∈ Ioc a₀ b₀, S_crit c ∈ Ioo (0 : ℝ) 1)
    (hSc_pos : ∀ c ∈ Ioc a₀ b₀, 0 < sSlope sys f a A cMinus cPlus κ_c vM (S_crit c, c))
    (hSa : S a₀ < S_crit a₀) (hSb : S_crit b₀ ≤ S b₀) : False := by
  obtain ⟨x, hx, heq, hlt_before⟩ := exists_first_crossing_ge' hab (hS_cont.sub hSc_cont)
    (sub_neg.mpr hSa) (sub_nonneg.mpr hSb)
  have hx_eq : S x = S_crit x := sub_eq_zero.mp heq
  have hx_Ioo : S_crit x ∈ Ioo (0 : ℝ) 1 := hSc_Ioo x hx
  have hx_om : x ∈ Ioo cPlus cMinus := hsub (Ioc_subset_Icc_self hx)
  have hg_der : HasDerivAt (fun c ↦ S c - S_crit c)
      (sSlope sys f a A cMinus cPlus κ vM (S x, x) -
        sSlope sys f a A cMinus cPlus κ_c vM (S_crit x, x)) x :=
    (hS_der x hx (Ioo_subset_Icc_self (hx_eq ▸ hx_Ioo))).sub (hSc_der x hx)
  have heq' : S x - S_crit x = 0 := sub_eq_zero.mpr hx_eq
  have hge0 : 0 ≤ sSlope sys f a A cMinus cPlus κ vM (S x, x) -
      sSlope sys f a A cMinus cPlus κ_c vM (S_crit x, x) := by
    refine ge_of_tendsto hg_der.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hx.1)] with t ht
    rw [smul_eq_mul, heq', sub_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le)
      (hlt_before (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
  have hκ_c : 0 < κ_c := hκ.trans hκ_lt
  have hpos_κ : 0 < sSlope sys f a A cMinus cPlus κ vM (S_crit x, x) :=
    (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv (Ioo_subset_Icc_self hx_Ioo) hx_om).mpr
      ((sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ_c hv (Ioo_subset_Icc_self hx_Ioo) hx_om).mp
        (hSc_pos x hx))
  have hsl_lt := prop1_E sys hf ha hA hcP0 hcM1 hκ hκ_lt.le hv le_rfl (Or.inl hκ_lt)
    ⟨hx_Ioo, hx_om⟩ hpos_κ
  rw [hx_eq] at hge0
  linarith

include hf ha hA in
private lemma no_cross_last_le_crit {cPlus cMinus κ_c κ vM a₀ b₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hκ_lt : κ < κ_c) (hv : 0 < vM)
    (hab : a₀ < b₀) (hsub : Icc a₀ b₀ ⊆ Ioo cPlus cMinus)
    (S S_crit : ℝ → ℝ)
    (hS_cont : ContinuousOn S (Icc a₀ b₀)) (hSc_cont : ContinuousOn S_crit (Icc a₀ b₀))
    (hS_der : ∀ c ∈ Ico a₀ b₀, S c ∈ Icc (0 : ℝ) 1 →
      HasDerivAt S (sSlope sys f a A cMinus cPlus κ vM (S c, c)) c)
    (hSc_der : ∀ c ∈ Ico a₀ b₀,
      HasDerivAt S_crit (sSlope sys f a A cMinus cPlus κ_c vM (S_crit c, c)) c)
    (hSc_Ioo : ∀ c ∈ Ico a₀ b₀, S_crit c ∈ Ioo (0 : ℝ) 1)
    (hSc_pos : ∀ c ∈ Ico a₀ b₀, 0 < sSlope sys f a A cMinus cPlus κ_c vM (S_crit c, c))
    (hSa : S a₀ ≤ S_crit a₀) (hSb : S_crit b₀ < S b₀) : False := by
  obtain ⟨x, hx, heq, hgt_after⟩ := exists_last_crossing_le' hab (hS_cont.sub hSc_cont)
    (sub_nonpos.mpr hSa) (sub_pos.mpr hSb)
  have hx_eq : S x = S_crit x := sub_eq_zero.mp heq
  have hx_Ioo : S_crit x ∈ Ioo (0 : ℝ) 1 := hSc_Ioo x hx
  have hx_om : x ∈ Ioo cPlus cMinus := hsub (Ico_subset_Icc_self hx)
  have hg_der : HasDerivAt (fun c ↦ S c - S_crit c)
      (sSlope sys f a A cMinus cPlus κ vM (S x, x) -
        sSlope sys f a A cMinus cPlus κ_c vM (S_crit x, x)) x :=
    (hS_der x hx (Ioo_subset_Icc_self (hx_eq ▸ hx_Ioo))).sub (hSc_der x hx)
  have heq' : S x - S_crit x = 0 := sub_eq_zero.mpr hx_eq
  have hge0 : 0 ≤ sSlope sys f a A cMinus cPlus κ vM (S x, x) -
      sSlope sys f a A cMinus cPlus κ_c vM (S_crit x, x) := by
    refine ge_of_tendsto hg_der.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with t ht
    rw [smul_eq_mul, heq', sub_zero]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le)
      (hgt_after (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
  have hκ_c : 0 < κ_c := hκ.trans hκ_lt
  have hpos_κ : 0 < sSlope sys f a A cMinus cPlus κ vM (S_crit x, x) :=
    (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv (Ioo_subset_Icc_self hx_Ioo) hx_om).mpr
      ((sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ_c hv (Ioo_subset_Icc_self hx_Ioo) hx_om).mp
        (hSc_pos x hx))
  have hsl_lt := prop1_E sys hf ha hA hcP0 hcM1 hκ hκ_lt.le hv le_rfl (Or.inl hκ_lt)
    ⟨hx_Ioo, hx_om⟩ hpos_κ
  rw [hx_eq] at hge0
  linarith

private lemma orbitS_graph_cont_and_deriv {cPlus cMinus κ v s₀ c₀ a₀ b₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hsub : Icc a₀ b₀ ⊆ Ioo cPlus cMinus) :
    ContinuousOn (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (Icc a₀ b₀) ∧
      ∀ c ∈ Icc a₀ b₀, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Icc (0 : ℝ) 1 →
        HasDerivAt (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀)
          (sSlope sys f a A cMinus cPlus κ v
            (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c, c)) c := by
  have harg : ContinuousOn (fun x : ℝ ↦ ((κ, v), (s₀, (c₀, x)))) (Icc a₀ b₀) :=
    continuousOn_const.prodMk
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
  refine ⟨(continuousOn_orbitS sys hf ha hA hcP0 hcPM hcM1).comp harg
      fun x hx ↦ ⟨⟨hκ, hv⟩, trivial, hc₀, hsub hx⟩,
    fun c hc hmem ↦ hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hv
      s₀ hc₀ (hsub hc) hmem⟩

private lemma hasSaddleConnection_of_lt_kappaCrit {cPlus cMinus κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hgap : sLower f (adsorptionChordSlope a cMinus cPlus) cPlus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) <
      sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus))
    (hκ : 0 < κ) (hκ_lt : κ < kappaCrit sys hf ha hA cMinus cPlus) :
    HasSaddleConnection sys hf ha hA cMinus cPlus κ
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vM := vMax f d₁ cPlus cMinus
  set κ_c := kappaCrit sys hf ha hA cMinus cPlus
  set c₀ := (cPlus + cMinus) / 2
  obtain ⟨hcPM, hd1, hcP_m, hcM_m, hvm_gt1, hvm_lt_vM, hvM_le⟩ :=
    chord_bounds' hf ha hcP0 hcP_lt hcM_gt hcM1
  have hc₀ : c₀ ∈ Ioo cPlus cMinus := ⟨by dsimp [c₀]; linarith, by dsimp [c₀]; linarith⟩
  have hvM_gt1 : 1 / (1 + d₁) < vM := hvm_gt1.trans hvm_lt_vM
  have hvM_pos : 0 < vM := lt_trans (by positivity) hvM_gt1
  have hvM_leP : vM ≤ vTan f d₁ cPlus := hvM_le.trans (min_le_left _ _)
  have hvM_leM : vM ≤ vTan f d₁ cMinus := hvM_le.trans (min_le_right _ _)
  have hκ_c : 0 < κ_c := hκ.trans hκ_lt
  have hvM_eq_min : vM = min (vTan f d₁ cPlus) (vTan f d₁ cMinus) :=
    le_antisymm hvM_le (not_lt.mp fun hlt ↦
      hgap.ne ((vMax_spec hf hd1 hcP_m hcM_m hcP_lt hcM_gt).2.2.2.2.1 hlt).1)
  obtain ⟨s_star, hs_star_Ioo, hconn_c⟩ :=
    exists_connectingOrbit_kappaCrit_vMax sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgap
  set S_crit := orbitS sys hf ha hA cMinus cPlus κ_c vM s_star c₀
  have hP2D := prop2_D sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ_c hvM_gt1.le hvM_le hconn_c
  have hSc_Ioo : ∀ c ∈ Ioo cPlus cMinus, S_crit c ∈ Ioo (0 : ℝ) 1 := hconn_c.2.2.1
  have hSc_pos : ∀ c ∈ Ioo cPlus cMinus,
      0 < sSlope sys f a A cMinus cPlus κ_c vM (S_crit c, c) := hP2D.2.1
  rcases eq_or_lt_of_le hvM_leP with hvM_eqP | hvM_ltP <;>
    rcases eq_or_lt_of_le hvM_leM with hvM_eqM | hvM_ltM
  · -- Case 3: vM = vTan cPlus ∧ vM = vTan cMinus
    set S := orbitS sys hf ha hA cMinus cPlus κ vM s_star c₀
    have hS_0 : S c₀ = s_star := orbitS_self sys hf ha hA hcP0 hcM1 κ vM s_star hc₀
    have hSc_0 : S_crit c₀ = s_star := orbitS_self sys hf ha hA hcP0 hcM1 κ_c vM s_star hc₀
    have hS_der0 : HasDerivAt S (sSlope sys f a A cMinus cPlus κ vM (s_star, c₀)) c₀ := by
      have hmemS : orbitS sys hf ha hA cMinus cPlus κ vM s_star c₀ c₀ ∈ Icc (0 : ℝ) 1 := by
        rw [orbitS_self sys hf ha hA hcP0 hcM1 κ vM s_star hc₀]
        exact Ioo_subset_Icc_self hs_star_Ioo
      have h := hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hvM_pos
        s_star hc₀ hc₀ hmemS
      rwa [orbitS_self sys hf ha hA hcP0 hcM1 κ vM s_star hc₀] at h
    have hSc_der0 : HasDerivAt S_crit (sSlope sys f a A cMinus cPlus κ_c vM (s_star, c₀)) c₀ := by
      have hmemSc : orbitS sys hf ha hA cMinus cPlus κ_c vM s_star c₀ c₀ ∈ Icc (0 : ℝ) 1 := by
        rw [orbitS_self sys hf ha hA hcP0 hcM1 κ_c vM s_star hc₀]
        exact Ioo_subset_Icc_self hs_star_Ioo
      have h := hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ_c hvM_pos
        s_star hc₀ hc₀ hmemSc
      rwa [orbitS_self sys hf ha hA hcP0 hcM1 κ_c vM s_star hc₀] at h
    have hpos_κ0 : 0 < sSlope sys f a A cMinus cPlus κ vM (s_star, c₀) :=
      (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hvM_pos (Ioo_subset_Icc_self hs_star_Ioo)
        hc₀).mpr ((sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ_c hvM_pos
          (Ioo_subset_Icc_self hs_star_Ioo) hc₀).mp (by simpa [hSc_0] using hSc_pos c₀ hc₀))
    have hsl_lt0 := prop1_E sys hf ha hA hcP0 hcM1 hκ hκ_lt.le hvM_pos le_rfl (Or.inl hκ_lt)
      ⟨hs_star_Ioo, hc₀⟩ hpos_κ0
    obtain ⟨h_left_neg, h_right_pos⟩ := nhds_sign_of_hasDerivAt_pos' (g := fun c ↦ S_crit c - S c)
      (by simp [hS_0, hSc_0]) (hSc_der0.sub hS_der0) (sub_pos.mpr hsl_lt0)
    have hS_lt_after : ∀ c ∈ Ioo c₀ cMinus, S c < S_crit c := fun c hc ↦ by
      obtain ⟨b, hb_gt, hb_sign⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h_right_pos
      have hb_gt' : c₀ < b := hb_gt
      set a₁ := (c₀ + min b c) / 2
      have ha₁_gt : c₀ < a₁ := by dsimp [a₁]; linarith [lt_min hb_gt' hc.1]
      have ha₁_ltc : a₁ < c := by dsimp [a₁]; linarith [min_le_right b c, hc.1]
      have ha₁_ltb : a₁ < b := by dsimp [a₁]; linarith [min_le_left b c, hb_gt']
      have hSa₁ : S a₁ < S_crit a₁ := sub_pos.mp (hb_sign ⟨ha₁_gt, ha₁_ltb⟩)
      by_contra hge; push Not at hge
      have hsub : Icc a₁ c ⊆ Ioo cPlus cMinus :=
        fun _ hx ↦ ⟨hc₀.1.trans (ha₁_gt.trans_le hx.1), hx.2.trans_lt hc.2⟩
      obtain ⟨hS_c, hS_d⟩ := orbitS_graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1
        hκ hvM_pos hc₀ hsub
      obtain ⟨hSc_c, hSc_d⟩ := orbitS_graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1
        hκ_c hvM_pos hc₀ hsub
      exact no_cross_first_ge_crit sys hf ha hA hcP0 hcPM hcM1 hκ hκ_lt hvM_pos ha₁_ltc hsub
        S S_crit hS_c hSc_c (fun x hx hm ↦ hS_d x (Ioc_subset_Icc_self hx) hm)
        (fun x hx ↦ hSc_d x (Ioc_subset_Icc_self hx)
          (Ioo_subset_Icc_self (hSc_Ioo x (hsub (Ioc_subset_Icc_self hx)))))
        (fun x hx ↦ hSc_Ioo x (hsub (Ioc_subset_Icc_self hx)))
        (fun x hx ↦ hSc_pos x (hsub (Ioc_subset_Icc_self hx))) hSa₁ hge
    have hSc_lt_before : ∀ c ∈ Ioo cPlus c₀, S_crit c < S c := fun c hc ↦ by
      obtain ⟨a, ha_lt, ha_sign⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h_left_neg
      have ha_lt' : a < c₀ := ha_lt
      set b₁ := (max a c + c₀) / 2
      have hb₁_lt : b₁ < c₀ := by dsimp [b₁]; linarith [max_lt ha_lt' hc.2]
      have hc_lt_b₁ : c < b₁ := by dsimp [b₁]; linarith [le_max_right a c, hc.2]
      have ha_lt_b₁ : a < b₁ := by dsimp [b₁]; linarith [le_max_left a c, ha_lt']
      have hSb₁ : S_crit b₁ < S b₁ := sub_neg.mp (ha_sign ⟨ha_lt_b₁, hb₁_lt⟩)
      by_contra hle; push Not at hle
      have hsub : Icc c b₁ ⊆ Ioo cPlus cMinus :=
        fun _ hx ↦ ⟨hc.1.trans_le hx.1, (hx.2.trans_lt hb₁_lt).trans hc₀.2⟩
      obtain ⟨hS_c, hS_d⟩ := orbitS_graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1
        hκ hvM_pos hc₀ hsub
      obtain ⟨hSc_c, hSc_d⟩ := orbitS_graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1
        hκ_c hvM_pos hc₀ hsub
      exact no_cross_last_le_crit sys hf ha hA hcP0 hcPM hcM1 hκ hκ_lt hvM_pos hc_lt_b₁ hsub
        S S_crit hS_c hSc_c (fun x hx hm ↦ hS_d x (Ico_subset_Icc_self hx) hm)
        (fun x hx ↦ hSc_d x (Ico_subset_Icc_self hx)
          (Ioo_subset_Icc_self (hSc_Ioo x (hsub (Ico_subset_Icc_self hx)))))
        (fun x hx ↦ hSc_Ioo x (hsub (Ico_subset_Icc_self hx)))
        (fun x hx ↦ hSc_pos x (hsub (Ico_subset_Icc_self hx))) hle hSb₁
    obtain ⟨hIoo_L, hPlus⟩ : (∀ c ∈ Ioc cPlus c₀, S c ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto S (𝓝[>] cPlus) (𝓝 (sLower f d₁ cPlus vM)) := by
      rcases prop1_C_orbitS_forward sys hf ha hA hcP0 hcPM hcM1 hκ hvM_gt1.le
          hs_star_Ioo hc₀ with ⟨c₁, hc₁, hSc₁, _⟩ | ⟨hIoo, sPlus, hsP_Icc, hsP_eq, hStend⟩
      · exact False.elim (((hSc_Ioo c₁ ⟨hc₁.1, hc₁.2.trans hc₀.2⟩).1.trans
          (hSc_lt_before c₁ hc₁)).ne' hSc₁)
      · refine ⟨hIoo, ?_⟩
        rcases nullcline_slice_dichotomy hf hd1 hcP_m hvM_pos hsP_Icc hsP_eq with
          ⟨_, hs_tan⟩ | ⟨_, hlt, _⟩ | ⟨hlt, _⟩
        · have hLM := (sLower_spec hf hd1 hcP_m hvM_pos hvM_leP).2.2.2.2.2 hvM_eqP
          rwa [hs_tan, ← hLM] at hStend
        · exact False.elim (hvM_eqP.not_lt hlt)
        · exact False.elim (hvM_gt1.not_gt hlt)
    obtain ⟨hIoo_R, hMinus⟩ : (∀ c ∈ Ico c₀ cMinus, S c ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto S (𝓝[<] cMinus) (𝓝 (sUpper f d₁ cMinus vM)) := by
      rcases prop1_C_orbitS_backward sys hf ha hA hcP0 hcPM hcM1 hκ hvM_pos
          hs_star_Ioo hc₀ with ⟨c₁, hc₁, hSc₁, _⟩ | ⟨hIoo, sMinus, hsM_Icc, hsM_eq, hStend⟩
      · exact False.elim (((hS_lt_after c₁ hc₁).trans
          (hSc_Ioo c₁ ⟨hc₀.1.trans hc₁.1, hc₁.2⟩).2).ne hSc₁)
      · refine ⟨hIoo, ?_⟩
        rcases nullcline_slice_dichotomy hf hd1 hcM_m hvM_pos hsM_Icc hsM_eq with
          ⟨_, hs_tan⟩ | ⟨_, hlt, _⟩ | ⟨hlt, _⟩
        · have hUM := (sUpper_spec hf hd1 hcM_m hvM_gt1.le hvM_leM).2.2.2.2.2.2 hvM_eqM
          rwa [hs_tan, ← hUM] at hStend
        · exact False.elim (hvM_eqM.not_lt hlt)
        · exact False.elim (hvM_gt1.not_gt hlt)
    refine ⟨s_star, c₀, hc₀, hS_0 ▸ hs_star_Ioo, fun c hc ↦ ?_, hPlus, hMinus⟩
    rcases le_or_gt c c₀ with hle | hgt
    · exact hIoo_L c ⟨hc.1, hle⟩
    · exact hIoo_R c ⟨hgt.le, hc.2⟩
  · -- Case 2: vM = vTan cPlus ∧ vM < vTan cMinus
    have hcM_turn := exists_partialC_pos_at_sUpper_of_hasSaddleConnection sys hf ha hA hcP0
      hcP_lt hcM_gt hcM1 hκ_c hvM_gt1 hvM_eqP.le hvM_ltM ⟨s_star, c₀, hconn_c⟩
    obtain ⟨c_R, hc_R, hanti_R⟩ := prop2_C_sUnstable_strictAnti_param sys hf ha hA hcP0 hcPM hcM1
      hκ hκ_lt.le hvM_gt1 le_rfl hvM_ltM (Or.inl hκ_lt) hcM_turn
    have hcξ := traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ_c vM (p₀ := (s_star, c₀)) hc₀
    have hcB := traj_snd_tendsto_atBot sys hf ha hA hcP0 hcM1 hκ_c hvM_pos (p₀ := (s_star, c₀)) hc₀
    have hsB := (hconn_c.2.2.2.2.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hcB, Eventually.of_forall fun ξ ↦ (hcξ ξ).2⟩)).congr fun ξ ↦
      (orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ_c hvM_pos (p₀ := (s_star, c₀))
        hc₀ (hcξ ξ) rfl).symm
    have hSc_eq_un : ∀ c ∈ Ioo cPlus cMinus,
        S_crit c = sUnstable sys hf ha hA cMinus cPlus κ_c vM c :=
      ((prop2_A sys hf ha hA hcP0 hcPM hcM1 hκ_c hvM_gt1 hvM_ltM).2 (s_star, c₀) hc₀
        (hsB.prodMk_nhds hcB)).2
    set S := sUnstable sys hf ha hA cMinus cPlus κ vM
    have hS_orb : ∀ c ∈ Ioo cPlus cMinus,
        orbitS sys hf ha hA cMinus cPlus κ vM (S c₀) c₀ c = S c := fun c hc ↦
      sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hvM_gt1 hvM_ltM hc₀ hc
    have hSc_lt_S : ∀ c ∈ Ioo cPlus cMinus, S_crit c < S c := fun c hc ↦ by
      set b₀ := (max c c_R + cMinus) / 2
      have hcb₀ : c < b₀ := by dsimp [b₀]; linarith [le_max_left c c_R, hc.2]
      have hb₀_R : b₀ ∈ Ioo c_R cMinus :=
        ⟨by dsimp [b₀]; linarith [le_max_right c c_R, max_lt hc.2 hc_R.2],
          by dsimp [b₀]; linarith [max_lt hc.2 hc_R.2]⟩
      have hSb₀ : S_crit b₀ < S b₀ := by
        rw [hSc_eq_un b₀ ⟨hc_R.1.trans hb₀_R.1, hb₀_R.2⟩]
        exact hanti_R b₀ hb₀_R
      by_contra hle; push Not at hle
      have hsub : Icc c b₀ ⊆ Ioo cPlus cMinus :=
        fun _ hx ↦ ⟨hc.1.trans_le hx.1, hx.2.trans_lt hb₀_R.2⟩
      obtain ⟨hS_c, hS_d⟩ := orbitS_graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1
        hκ hvM_pos hc₀ hsub
      obtain ⟨hSc_c, hSc_d⟩ := orbitS_graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1
        hκ_c hvM_pos hc₀ hsub
      have hS_cont : ContinuousOn S (Icc c b₀) :=
        hS_c.congr fun x hx ↦ (hS_orb x (hsub hx)).symm
      have hS_der : ∀ x ∈ Ico c b₀, S x ∈ Icc (0 : ℝ) 1 →
          HasDerivAt S (sSlope sys f a A cMinus cPlus κ vM (S x, x)) x := fun x hx hm ↦ by
        have hxm := hsub (Ico_subset_Icc_self hx)
        have hd := hS_d x (Ico_subset_Icc_self hx) (by rwa [hS_orb x hxm])
        rw [hS_orb x hxm] at hd
        exact hd.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hxm)
          fun y hy ↦ (hS_orb y hy).symm)
      exact no_cross_last_le_crit sys hf ha hA hcP0 hcPM hcM1 hκ hκ_lt hvM_pos hcb₀ hsub
        S S_crit hS_cont hSc_c hS_der
        (fun x hx ↦ hSc_d x (Ico_subset_Icc_self hx)
          (Ioo_subset_Icc_self (hSc_Ioo x (hsub (Ico_subset_Icc_self hx)))))
        (fun x hx ↦ hSc_Ioo x (hsub (Ico_subset_Icc_self hx)))
        (fun x hx ↦ hSc_pos x (hsub (Ico_subset_Icc_self hx))) hle hSb₀
    have hS_Ioo : ∀ c ∈ Ioo cPlus cMinus,
        orbitS sys hf ha hA cMinus cPlus κ vM (S c₀) c₀ c ∈ Ioo (0 : ℝ) 1 := fun c hc ↦ by
      rw [hS_orb c hc]
      exact ⟨(hSc_Ioo c hc).1.trans (hSc_lt_S c hc),
        sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ hvM_gt1 hvM_ltM c hc⟩
    have hPlus : Tendsto (orbitS sys hf ha hA cMinus cPlus κ vM (S c₀) c₀)
        (𝓝[>] cPlus) (𝓝 (sLower f d₁ cPlus vM)) := by
      rcases prop1_C_orbitS_forward sys hf ha hA hcP0 hcPM hcM1 hκ hvM_gt1.le
          (orbitS_self sys hf ha hA hcP0 hcM1 κ vM (S c₀) hc₀ ▸ hS_Ioo c₀ hc₀) hc₀ with
          ⟨c₁, hc₁, hSc₁, _⟩ | ⟨_, sPlus, hsP_Icc, hsP_eq, hStend⟩
      · exact False.elim ((hS_Ioo c₁ ⟨hc₁.1, hc₁.2.trans hc₀.2⟩).1.ne' hSc₁)
      · rcases nullcline_slice_dichotomy hf hd1 hcP_m hvM_pos hsP_Icc hsP_eq with
          ⟨_, hs_tan⟩ | ⟨_, hlt, _⟩ | ⟨hlt, _⟩
        · have hLM := (sLower_spec hf hd1 hcP_m hvM_pos hvM_leP).2.2.2.2.2 hvM_eqP
          rwa [hs_tan, ← hLM] at hStend
        · exact False.elim (hvM_eqP.not_lt hlt)
        · exact False.elim (hvM_gt1.not_gt hlt)
    have hMinus : Tendsto (orbitS sys hf ha hA cMinus cPlus κ vM (S c₀) c₀)
        (𝓝[<] cMinus) (𝓝 (sUpper f d₁ cMinus vM)) :=
      (tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ hvM_gt1 hvM_ltM).congr'
        (Eventually.mono (Ioo_mem_nhdsLT hcPM) fun c hc ↦ (hS_orb c hc).symm)
    exact ⟨S c₀, c₀, hc₀, orbitS_self sys hf ha hA hcP0 hcM1 κ vM (S c₀) hc₀ ▸ hS_Ioo c₀ hc₀,
      hS_Ioo, hPlus, hMinus⟩
  · -- Case 1: vM < vTan cPlus ∧ vM = vTan cMinus
    have hcP_turn := exists_partialC_neg_at_sLower_of_hasSaddleConnection sys hf ha hA hcP0
      hcP_lt hcM_gt hcM1 hκ_c hvM_gt1.le hvM_ltP hvM_eqM.le ⟨s_star, c₀, hconn_c⟩
    obtain ⟨c_L, hc_L, hmono_L⟩ := prop2_C_sStable_strictMono_param sys hf ha hA hcP0 hcPM hcM1
      hκ hκ_lt.le hvM_gt1.le le_rfl hvM_ltP (Or.inl hκ_lt) hcP_turn
    have hcξ := traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ_c vM (p₀ := (s_star, c₀)) hc₀
    have hcT := traj_snd_tendsto_atTop sys hf ha hA hcP0 hcM1 hκ_c hvM_pos (p₀ := (s_star, c₀)) hc₀
    have hsT := (hconn_c.2.2.2.1.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hcT, Eventually.of_forall fun ξ ↦ (hcξ ξ).1⟩)).congr fun ξ ↦
      (orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ_c hvM_pos (p₀ := (s_star, c₀))
        hc₀ (hcξ ξ) rfl).symm
    have hSc_eq_st : ∀ c ∈ Ioo cPlus cMinus,
        S_crit c = sStable sys hf ha hA cMinus cPlus κ_c vM c :=
      ((prop2_B sys hf ha hA hcP0 hcPM hcM1 hκ_c hvM_pos hvM_ltP).2 (s_star, c₀) hc₀
        (hsT.prodMk_nhds hcT)).2
    set S := sStable sys hf ha hA cMinus cPlus κ vM
    have hS_orb : ∀ c ∈ Ioo cPlus cMinus,
        orbitS sys hf ha hA cMinus cPlus κ vM (S c₀) c₀ c = S c := fun c hc ↦
      sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ hvM_pos hvM_ltP hc₀ hc
    have hS_lt_Sc : ∀ c ∈ Ioo cPlus cMinus, S c < S_crit c := fun c hc ↦ by
      set a₀ := (cPlus + min c_L c) / 2
      have ha₀_c : a₀ < c := by dsimp [a₀]; linarith [min_le_right c_L c, hc.1]
      have ha₀_L : a₀ ∈ Ioo cPlus c_L :=
        ⟨by dsimp [a₀]; linarith [lt_min hc_L.1 hc.1],
          by dsimp [a₀]; linarith [min_le_left c_L c, hc_L.1]⟩
      have hSa₀ : S a₀ < S_crit a₀ := by
        rw [hSc_eq_st a₀ ⟨ha₀_L.1, ha₀_L.2.trans hc_L.2⟩]
        exact hmono_L a₀ ha₀_L
      by_contra hge; push Not at hge
      have hsub : Icc a₀ c ⊆ Ioo cPlus cMinus :=
        fun _ hx ↦ ⟨ha₀_L.1.trans_le hx.1, hx.2.trans_lt hc.2⟩
      obtain ⟨hS_c, hS_d⟩ := orbitS_graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1
        hκ hvM_pos hc₀ hsub
      obtain ⟨hSc_c, hSc_d⟩ := orbitS_graph_cont_and_deriv sys hf ha hA hcP0 hcPM hcM1
        hκ_c hvM_pos hc₀ hsub
      have hS_cont : ContinuousOn S (Icc a₀ c) :=
        hS_c.congr fun x hx ↦ (hS_orb x (hsub hx)).symm
      have hS_der : ∀ x ∈ Ioc a₀ c, S x ∈ Icc (0 : ℝ) 1 →
          HasDerivAt S (sSlope sys f a A cMinus cPlus κ vM (S x, x)) x := fun x hx hm ↦ by
        have hxm := hsub (Ioc_subset_Icc_self hx)
        have hd := hS_d x (Ioc_subset_Icc_self hx) (by rwa [hS_orb x hxm])
        rw [hS_orb x hxm] at hd
        exact hd.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hxm)
          fun y hy ↦ (hS_orb y hy).symm)
      exact no_cross_first_ge_crit sys hf ha hA hcP0 hcPM hcM1 hκ hκ_lt hvM_pos ha₀_c hsub
        S S_crit hS_cont hSc_c hS_der
        (fun x hx ↦ hSc_d x (Ioc_subset_Icc_self hx)
          (Ioo_subset_Icc_self (hSc_Ioo x (hsub (Ioc_subset_Icc_self hx)))))
        (fun x hx ↦ hSc_Ioo x (hsub (Ioc_subset_Icc_self hx)))
        (fun x hx ↦ hSc_pos x (hsub (Ioc_subset_Icc_self hx))) hSa₀ hge
    have hS_Ioo : ∀ c ∈ Ioo cPlus cMinus,
        orbitS sys hf ha hA cMinus cPlus κ vM (S c₀) c₀ c ∈ Ioo (0 : ℝ) 1 := fun c hc ↦ by
      rw [hS_orb c hc]
      exact ⟨sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ hvM_pos hvM_ltP c hc,
        (hS_lt_Sc c hc).trans (hSc_Ioo c hc).2⟩
    have hPlus : Tendsto (orbitS sys hf ha hA cMinus cPlus κ vM (S c₀) c₀)
        (𝓝[>] cPlus) (𝓝 (sLower f d₁ cPlus vM)) :=
      (tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ hvM_pos hvM_ltP).congr'
        (Eventually.mono (Ioo_mem_nhdsGT hcPM) fun c hc ↦ (hS_orb c hc).symm)
    have hMinus : Tendsto (orbitS sys hf ha hA cMinus cPlus κ vM (S c₀) c₀)
        (𝓝[<] cMinus) (𝓝 (sUpper f d₁ cMinus vM)) := by
      rcases prop1_C_orbitS_backward sys hf ha hA hcP0 hcPM hcM1 hκ hvM_pos
          (orbitS_self sys hf ha hA hcP0 hcM1 κ vM (S c₀) hc₀ ▸ hS_Ioo c₀ hc₀) hc₀ with
          ⟨c₁, hc₁, hSc₁, _⟩ | ⟨_, sMinus, hsM_Icc, hsM_eq, hStend⟩
      · exact False.elim ((hS_Ioo c₁ ⟨hc₀.1.trans hc₁.1, hc₁.2⟩).2.ne hSc₁)
      · rcases nullcline_slice_dichotomy hf hd1 hcM_m hvM_pos hsM_Icc hsM_eq with
          ⟨_, hs_tan⟩ | ⟨_, hlt, _⟩ | ⟨hlt, _⟩
        · have hUM := (sUpper_spec hf hd1 hcM_m hvM_gt1.le hvM_leM).2.2.2.2.2.2 hvM_eqM
          rwa [hs_tan, ← hUM] at hStend
        · exact False.elim (hvM_eqM.not_lt hlt)
        · exact False.elim (hvM_gt1.not_gt hlt)
    exact ⟨S c₀, c₀, hc₀, orbitS_self sys hf ha hA hcP0 hcM1 κ vM (S c₀) hc₀ ▸ hS_Ioo c₀ hc₀,
      hS_Ioo, hPlus, hMinus⟩
  · -- Impossible: vM < min (vTan cPlus) (vTan cMinus) contradicts hvM_eq_min
    exact False.elim (hvM_eq_min.not_lt (lt_min hvM_ltP hvM_ltM))

private lemma exists_v_kappaOfV_eq_of_kappaCrit_lt {cPlus cMinus κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : kappaCrit sys hf ha hA cMinus cPlus < κ) :
    ∃ v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus),
      kappaOfV sys hf ha hA cMinus cPlus v = κ := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  obtain ⟨_, _, _, _, _, hvm_lt_vM, _⟩ := chord_bounds' hf ha hcP0 hcP_lt hcM_gt hcM1
  obtain ⟨v₂, hv₂_lt, hv₂_mem⟩ :=
    ((((tendsto_kappaOfV_at_vMax sys hf ha hA hcP0 hcP_lt hcM_gt hcM1).mono_right
      nhdsWithin_le_nhds).eventually (Iio_mem_nhds hκ)).and (Ioo_mem_nhdsLT hvm_lt_vM)).exists
  have hvm_lt_v₂ : vm < v₂ := hv₂_mem.1
  obtain ⟨v₁, hv₁_gt, hv₁_mem⟩ :=
    (((lemma6_kappa_tendsto_atTop_at_vMin sys hf ha hA hcP0 hcP_lt hcM_gt hcM1).eventually
      (eventually_gt_atTop κ)).and (Ioo_mem_nhdsGT hvm_lt_v₂)).exists
  have hv₁₂ : v₁ ≤ v₂ := hv₁_mem.2.le
  have hsub : Icc v₁ v₂ ⊆ Ioo vm vM :=
    fun _ hv ↦ ⟨hv₁_mem.1.trans_le hv.1, hv.2.trans_lt hv₂_mem.2⟩
  have hcont := (lemma5_continuousOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1).mono hsub
  obtain ⟨v, hv_Icc, hv_eq⟩ := intermediate_value_Icc' hv₁₂ hcont ⟨hv₂_lt.le, hv₁_gt.le⟩
  exact ⟨v, hsub hv_Icc, hv_eq⟩

private lemma not_hasSaddleConnection_of_kappaCrit_lt {cPlus cMinus κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : kappaCrit sys hf ha hA cMinus cPlus < κ) :
    ¬ HasSaddleConnection sys hf ha hA cMinus cPlus κ
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vM := vMax f d₁ cPlus cMinus
  obtain ⟨_, _, _, _, hvm_gt1, hvm_lt_vM, hvM_le⟩ :=
    chord_bounds' hf ha hcP0 hcP_lt hcM_gt hcM1
  have hκ_pos : 0 < κ := (kappaCrit_nonneg sys hf ha hA hcP0 hcP_lt hcM_gt hcM1).trans_lt hκ
  obtain ⟨v, hv, hv_eq⟩ := exists_v_kappaOfV_eq_of_kappaCrit_lt sys hf ha hA
    hcP0 hcP_lt hcM_gt hcM1 hκ
  have hconn := hv_eq ▸ (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).2.1
  intro hconnM
  have heq := lemma4_unique_v_of_hasSaddleConnection sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ_pos
    ⟨(hvm_gt1.trans hv.1).le, hv.2.le.trans hvM_le⟩
    ⟨(hvm_gt1.trans hvm_lt_vM).le, hvM_le⟩ hconn hconnM
  exact hv.2.ne heq

public section

/-- **Lemma 8**: whenever
`sLower f d₁ c⁺ vMax < sUpper f d₁ c⁻ vMax` (every non-degenerate `Type II-IV` boundary),
`0 < kappaCrit`, `kappaOfV v → (kappaCrit)⁺` as `v → vMax⁻`, `vMax = min(vTan c⁺, vTan c⁻)`,
a saddle connection at `vMax` exists for every `κ ∈ (0, kappaCrit]`, and none exists for
`κ > kappaCrit`. -/
theorem lemma8_vMax_nondegenerate {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hgap : sLower f (adsorptionChordSlope a cMinus cPlus) cPlus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) <
      sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    let vM := vMax f d₁ cPlus cMinus
    let κ_c := kappaCrit sys hf ha hA cMinus cPlus
    0 < κ_c ∧
      Tendsto (kappaOfV sys hf ha hA cMinus cPlus) (𝓝[<] vM) (𝓝[>] κ_c) ∧
      vM = min (vTan f d₁ cPlus) (vTan f d₁ cMinus) ∧
      (∀ ⦃κ : ℝ⦄, κ ∈ Ioc 0 κ_c → HasSaddleConnection sys hf ha hA cMinus cPlus κ vM) ∧
      (∀ ⦃κ : ℝ⦄, κ_c < κ → ¬ HasSaddleConnection sys hf ha hA cMinus cPlus κ vM) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vM := vMax f d₁ cPlus cMinus
  obtain ⟨_, hd1, hcP_m, hcM_m, _, _, hvM_le⟩ := chord_bounds' hf ha hcP0 hcP_lt hcM_gt hcM1
  refine ⟨kappaCrit_pos_of_gap sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgap,
    tendsto_kappaOfV_at_vMax sys hf ha hA hcP0 hcP_lt hcM_gt hcM1,
    le_antisymm hvM_le (not_lt.mp fun hlt ↦
      hgap.ne ((vMax_spec hf hd1 hcP_m hcM_m hcP_lt hcM_gt).2.2.2.2.1 hlt).1),
    fun κ hκ ↦ ?_, fun κ hκ ↦ not_hasSaddleConnection_of_kappaCrit_lt sys hf ha hA
      hcP0 hcP_lt hcM_gt hcM1 hκ⟩
  rcases eq_or_lt_of_le hκ.2 with rfl | hlt
  · obtain ⟨s_star, _, hconn⟩ := exists_connectingOrbit_kappaCrit_vMax sys hf ha hA
      hcP0 hcP_lt hcM_gt hcM1 hgap
    exact ⟨s_star, (cPlus + cMinus) / 2, hconn⟩
  · exact hasSaddleConnection_of_lt_kappaCrit sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hgap hκ.1 hlt

/-- For every `κ > kappaCrit`, there exists a unique wave speed `v ∈ (vMin, vMax)` with
`kappaOfV sys hf ha hA cMinus cPlus v = κ`. -/
theorem exists_unique_v_of_kappa_gt_kappaCrit {cPlus cMinus κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : kappaCrit sys hf ha hA cMinus cPlus < κ) :
    ∃! v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus),
      kappaOfV sys hf ha hA cMinus cPlus v = κ := by
  obtain ⟨v, hv, hv_eq⟩ := exists_v_kappaOfV_eq_of_kappaCrit_lt sys hf ha hA
    hcP0 hcP_lt hcM_gt hcM1 hκ
  refine ⟨v, ⟨hv, hv_eq⟩, fun v' ⟨hv', hv'_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv' hv hlt).ne
      (hv_eq.trans hv'_eq.symm)
  · exact (lemma4_strictAntiOn_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv hv' hgt).ne
      (hv'_eq.trans hv_eq.symm)

end

end Lemma8AndInverseV

end Papers.arxiv_2111_15001

end
