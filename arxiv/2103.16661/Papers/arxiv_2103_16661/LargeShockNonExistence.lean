module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Non-Existence and
   Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model", arXiv:2103.16661,
   https://arxiv.org/abs/2103.16661, DOI: https://doi.org/10.1103/PhysRevD.103.124045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16661.RankineHugoniot
public import Papers.arxiv_2103_16661.CausalityAppendix
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.RouthHurwitz

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.Observability
import PaperLib.Dynamics.CenterManifoldReduction.Localization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Large-Shock Non-Existence and Upstream Stability Analysis (Lemma 2 and Theorem 1(ii))

Formalization of Lemma 2 and Theorem 1(ii) of Heinrich Freistühler's *"Non-Existence and
Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model"* (`arXiv:2103.16661`,
Phys. Rev. D 103, 124045 (2021)), in both 1+1D and 3+1D:

* **Generic Hurwitz obstruction to heteroclinic orbits**
  (`not_exists_heteroclinic_of_hurwitz_equilibrium`): a `C¹` vector field on an open subset
  `Ω ⊆ Fin d → ℝ` cannot admit a heteroclinic trajectory originating at a Hurwitz-stable
  equilibrium `x₀ ∈ Ω` and terminating at `x₁ ≠ x₀`.
* **`2 × 2` symmetric matrix Hurwitz criterion** (`B2_inv_mul_A2_hurwitz`): if `B` and `A` are
  symmetric `2 × 2` real matrices with `B.trace < 0`, `0 < B.det`, `0 < A.trace`, `0 < A.det`,
  then `B⁻¹ * A` is Hurwitz stable.
* **1+1D profile ODE (`profileField2`) & Lemma 2** (`lemma2_i_repaired`,
  `lemma2_i_of_isCausal_not_isSharplyCausal`, `lemma2_ii`, `lemma2_i_literal_disproof`):
  under repaired strict causality `IsStrictlyCausal η μ ν`, `psiMinus qt` becomes locally
  asymptotically stable for `qt` near `1`; under sharp causality `IsSharplyCausal η μ ν`,
  `psiMinus qt` is a hyperbolic saddle for all `qt ∈ (3/4, 1)`; under the literal misprinted
  condition `(1.7)`, `psiMinus qt` fails Lyapunov stability at `(3/4, 1, 1/100)` for all `qt`.
* **1+1D and 3+1D large-shock non-existence** (`theorem1_part_ii_2_repaired`,
  `theorem1_part_ii_2_lax_repaired`, `isDissipationProfile4_pullback`,
  `theorem1_part_ii_4_repaired`): under repaired strict causality, sufficiently strong shocks
  admit no 1+1D or 3+1D dissipation profiles.

## Source correspondence

`TWRFD_v270321.tex` (§1 L175–185, §3 L587–673).

## Formalization Notes

* `(1.7)` `\label{generallycausal}` (L141–143) and `(1.14)` `\label{strictlycausal}` (L180–182)
  reverse `≥` / `>` as `≤` / `<`; `lemma2_i_literal_disproof` refutes literal Lemma 2(i) at
  `(η, μ, ν) = (3/4, 1, 1/100)`, while `lemma2_i_repaired`, `theorem1_part_ii_2_repaired`, and
  `theorem1_part_ii_4_repaired` establish the repaired results under `IsStrictlyCausal`.
-/

public section

namespace Papers.arxiv_2103_16661

open Filter Matrix Metric Set Topology
open scoped NNReal

/-! ### 1. Generic Hurwitz Obstruction to Heteroclinic Orbits -/

section HurwitzObstruction

private lemma norm_sq_le_sum_sq {d : ℕ} (w : Fin d → ℝ) :
    ‖w‖ ^ 2 ≤ ∑ i : Fin d, w i ^ 2 := by
  have hnorm : ‖w‖ ≤ Real.sqrt (∑ i : Fin d, w i ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma sum_sq_le_of_norm_le {d : ℕ} {w : Fin d → ℝ} {r : ℝ} (hw : ‖w‖ ≤ r) :
    ∑ i : Fin d, w i ^ 2 ≤ (d : ℝ) * r ^ 2 := by
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact (sq_abs (w i)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm w i).trans hw) 2

private lemma eq_of_continuousOn_Icc_hasDerivAt_Ioo_zero {d : ℕ} {x : ℝ → Fin d → ℝ}
    {a b : ℝ} (hab : a < b) (hcont : ContinuousOn x (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt x 0 s) : x b = x a := by
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hconst : ∀ s ∈ Ioo a b, x s = x m := fun s hs ↦ by
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := x) (f' := fun _ ↦ 0)
      (C := (0 : ℝ)) (fun u hu ↦ (hderiv u hu).hasDerivWithinAt) (fun _ _ ↦ by simp)
      (convex_Ioo a b) hm hs
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle
  have : (𝓝[Ioo a b] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hab]; infer_instance
  have : (𝓝[Ioo a b] b).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hab]; infer_instance
  have hcm (c : ℝ) : Tendsto x (𝓝[Ioo a b] c) (𝓝 (x m)) := tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with s hs; exact (hconst s hs).symm
  exact (tendsto_nhds_unique
      ((hcont b ⟨hab.le, le_rfl⟩).mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)) (hcm b)).trans
    (tendsto_nhds_unique
      ((hcont a ⟨le_rfl, hab.le⟩).mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)) (hcm a)).symm

/-- **Hurwitz heteroclinic obstruction (partially on `Ω`)**: if `Ω ⊆ Fin d → ℝ` is open,
`f` is `C¹` on `Ω` with equilibrium `f x₀ = 0` (`x₀ ∈ Ω`) whose Jacobian `J` is Hurwitz stable,
and `x₁ ≠ x₀`, then no continuous curve `γ : ℝ → Fin d → ℝ` satisfying `γ' = f(γ)` whenever
`γ s ∈ Ω` can have `γ(-∞) = x₀` and `γ(+∞) = x₁`. -/
theorem not_exists_heteroclinic_of_hurwitz_equilibrium_on {d : ℕ}
    {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {x₀ x₁ : Fin d → ℝ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hx₀ : x₀ ∈ Ω) (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) (hne : x₁ ≠ x₀)
    {γ : ℝ → Fin d → ℝ} (hγ_cont : Continuous γ)
    (hγ_ode : ∀ s : ℝ, γ s ∈ Ω → HasDerivAt γ (f (γ s)) s)
    (hbot : Tendsto γ atBot (𝓝 x₀)) (htop : Tendsto γ atTop (𝓝 x₁)) : False := by
  classical
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let r₁ : ℝ := min (r₀ / 2) (dist x₀ x₁ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀_pos) (half_pos (dist_pos.mpr hne.symm))
  have hcb_sub : closedBall x₀ r₁ ⊆ Ω := fun z hz ↦
    hr₀_sub ((mem_closedBall.mp hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos)))
  let ρ : ℝ := r₁ / 3
  have hρ_pos : 0 < ρ := by positivity
  let sFun : (Fin d → ℝ) → ℝ := fun z ↦ (∑ i : Fin d, (z i - x₀ i) ^ 2) / ρ ^ 2
  have hsFun_cd : ContDiff ℝ 1 sFun := (ContDiff.sum fun i _ ↦
    (((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).sub contDiff_const).pow 2)).div_const _
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun z ↦
    if z ∈ closedBall x₀ r₁ then Dynamics.cubicHermiteCutoff (sFun z) • f z else 0
  have hg_zero_outer : ∀ z : Fin d → ℝ, (2 / 3 : ℝ) * r₁ ≤ ‖z - x₀‖ → g z = 0 := fun z hz ↦ by
    by_cases hmem : z ∈ closedBall x₀ r₁
    · have hs4 : 4 ≤ sFun z := by
        have h2ρ : 2 * ρ = (2 / 3 : ℝ) * r₁ := by dsimp [ρ]; ring
        have hsq := (h2ρ ▸ pow_le_pow_left₀ (by positivity) hz 2).trans (norm_sq_le_sum_sq (z - x₀))
        simp only [Pi.sub_apply] at hsq
        dsimp [sFun]; rw [le_div_iff₀ (sq_pos_of_pos hρ_pos)]; nlinarith
      dsimp only [g]
      simp only [hmem, ↓reduceIte, Dynamics.cubicHermiteCutoff_of_four_le hs4, zero_smul]
    · dsimp only [g]; simp only [hmem, ↓reduceIte]
  have hg_cd : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hgt : (2 / 3 : ℝ) * r₁ < ‖z - x₀‖
    · have hopen : IsOpen {w : Fin d → ℝ | (2 / 3 : ℝ) * r₁ < ‖w - x₀‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      exact (contDiffAt_const (c := (0 : Fin d → ℝ))).congr_of_eventuallyEq <| by
        filter_upwards [hopen.mem_nhds hgt] with w hw; exact hg_zero_outer w hw.le
    · have hlt : z ∈ ball x₀ r₁ := by rw [mem_ball, dist_eq_norm]; linarith [not_lt.mp hgt]
      have hg_on : ContDiffOn ℝ 1 (fun w ↦ Dynamics.cubicHermiteCutoff (sFun w) • f w)
          (ball x₀ r₁) :=
        (Dynamics.contDiff_cubicHermiteCutoff.comp hsFun_cd).contDiffOn.smul
          (hf.mono (ball_subset_closedBall.trans hcb_sub))
      exact (hg_on.contDiffAt (isOpen_ball.mem_nhds hlt)).congr_of_eventuallyEq <| by
        filter_upwards [isOpen_ball.mem_nhds hlt] with w hw
        dsimp only [g]; simp only [ball_subset_closedBall hw, ↓reduceIte]
  have hdl_pos : 0 < (d : ℝ) + 1 := by positivity
  let r₂ : ℝ := ρ / Real.sqrt ((d : ℝ) + 1)
  have hr₂_pos : 0 < r₂ := div_pos hρ_pos (Real.sqrt_pos.mpr hdl_pos)
  have hr₂_le_ρ : r₂ ≤ ρ :=
    div_le_self hρ_pos.le ((Real.one_le_sqrt).mpr (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  have hg_eq_f : ∀ z ∈ closedBall x₀ r₂, g z = f z := fun z hz ↦ by
    have hnorm : ‖z - x₀‖ ≤ r₂ := mem_closedBall_iff_norm.mp hz
    have hz1 : z ∈ closedBall x₀ r₁ :=
      mem_closedBall_iff_norm.mpr (hnorm.trans (hr₂_le_ρ.trans (by dsimp [ρ]; linarith)))
    have hs1 : sFun z ≤ 1 := by
      have hsum := sum_sq_le_of_norm_le hnorm
      have hr₂_sq : r₂ ^ 2 = ρ ^ 2 / ((d : ℝ) + 1) := by
        dsimp [r₂]; rw [div_pow, Real.sq_sqrt hdl_pos.le]
      rw [hr₂_sq] at hsum; dsimp [sFun]; rw [div_le_one (sq_pos_of_pos hρ_pos)]
      refine hsum.trans ?_
      rw [show (d : ℝ) * (ρ ^ 2 / ((d : ℝ) + 1)) = ((d : ℝ) / ((d : ℝ) + 1)) * ρ ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_right ((div_le_one hdl_pos).mpr (by linarith))
        (sq_nonneg _)).trans_eq (one_mul _)
    dsimp only [g]; simp only [hz1, ↓reduceIte, Dynamics.cubicHermiteCutoff_of_le_one hs1, one_smul]
  have hg0 : g x₀ = 0 := by rw [hg_eq_f x₀ (mem_closedBall_self hr₂_pos.le), hf0]
  have hg' : HasFDerivAt g (LinearMap.toContinuousLinearMap J.mulVecLin) x₀ :=
    hf'.congr_of_eventuallyEq <| by
      filter_upwards [closedBall_mem_nhds x₀ hr₂_pos] with z hz; exact hg_eq_f z hz
  obtain ⟨δ, ⟨hδ_pos, hδ_lt_r₂⟩, _, _, _, _, hdecay⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr₂_pos hg0 hg' hJ
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hbot (ball_mem_nhds x₀ hδ_pos))
  let T : ℝ := -M
  let y₀ : Fin d → ℝ := γ (-T)
  have hy₀_δ : ‖y₀ - x₀‖ < δ := by simpa [T, y₀, mem_ball, dist_eq_norm] using hM M le_rfl
  have hg_lip : LocallyLipschitzOn univ g := fun z _ ↦ by
    obtain ⟨K, U, hU, hK⟩ := hg_cd.contDiffAt.exists_lipschitzOnWith
    exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  have htrap : ∀ T' ≥ (0 : ℝ), ∀ x : ℝ → Fin d → ℝ,
      ODE.IsLocalForwardODESol g univ y₀ T' x → ∀ t ∈ Icc 0 T', x t ∈ closedBall x₀ r₁ := by
    intro T' hT' x hx t ht; rw [mem_closedBall_iff_norm]; by_contra hnot; push Not at hnot
    have hgt23 : (2 / 3 : ℝ) * r₁ < ‖x t - x₀‖ := by linarith
    let A : Set ℝ := {s ∈ Icc 0 t | ‖x s - x₀‖ ≤ (2 / 3 : ℝ) * r₁}
    have h0_mem : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht.1⟩, by
      rw [hx.apply_zero]; exact hy₀_δ.le.trans (by have := hr₂_le_ρ; dsimp [ρ] at this; linarith)⟩
    have hA_closed : IsClosed A :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).comp_continuousOn
        (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
    have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
    let t₀ : ℝ := sSup A
    have ht₀_mem : t₀ ∈ A := hA_closed.csSup_mem ⟨0, h0_mem⟩ hA_bdd
    have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
      rw [heq] at ht₀_mem; linarith [ht₀_mem.2]
    have hderiv_zero : ∀ s ∈ Ioo t₀ t, HasDerivAt x 0 s := fun s hs ↦ by
      have hs_gt : (2 / 3 : ℝ) * r₁ < ‖x s - x₀‖ := by
        by_contra hle
        exact (not_le_of_gt hs.1)
          (le_csSup hA_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩, not_lt.mp hle⟩)
      have hd := hx.hasDerivAt ⟨ht₀_mem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
      rwa [hg_zero_outer (x s) hs_gt.le] at hd
    have heq_x : x t = x t₀ := eq_of_continuousOn_Icc_hasDerivAt_Ioo_zero ht₀_lt
      (hx.continuousOn.mono (fun s hs ↦ ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans ht.2⟩)) hderiv_zero
    rw [heq_x] at hgt23; linarith [ht₀_mem.2]
  have hy₀_cb : y₀ ∈ closedBall x₀ r₁ := mem_closedBall_iff_norm.mpr
    ((hy₀_δ.trans hδ_lt_r₂).le.trans (hr₂_le_ρ.trans (by dsimp [ρ]; linarith)))
  obtain ⟨y, hy_sol, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ hg_lip
    (isCompact_closedBall x₀ r₁) (subset_univ _) hy₀_cb htrap
  have hy_bound : ∀ t ≥ (0 : ℝ), ‖y t - x₀‖ < r₂ := fun t ht ↦
    (hdecay y hy_sol.continuousOn (fun s hs ↦ hy_sol.hasDerivWithinAt hs)
      (by simpa [hy_sol.apply_zero] using hy₀_δ) t ht).1
  let z : ℝ → Fin d → ℝ := fun t ↦ γ (t - T)
  have hz_bound : ∀ t ≥ (0 : ℝ), ‖z t - x₀‖ < r₂ := by
    intro t_bad ht_bad; by_contra hnot; push Not at hnot
    let B : Set ℝ := {s ∈ Icc 0 t_bad | r₂ ≤ ‖z s - x₀‖}
    have hz_cont : Continuous z := hγ_cont.comp (continuous_id.sub continuous_const)
    have hB_closed : IsClosed B := isClosed_Icc.inter
      (isClosed_Ici.preimage (continuous_norm.comp (hz_cont.sub continuous_const)))
    have hB_bdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf B
    have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem ⟨t_bad, ⟨ht_bad, le_rfl⟩, hnot⟩ hB_bdd
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
      have hz0 : ‖z 0 - x₀‖ < r₂ := by simpa [z, y₀] using hy₀_δ.trans hδ_lt_r₂
      rw [← heq] at ht₁_mem; linarith [ht₁_mem.2]
    have hz_ball : ∀ s ∈ Icc 0 t₁, z s ∈ closedBall x₀ r₂ := fun s hs ↦ by
      rw [mem_closedBall_iff_norm]
      rcases hs.2.eq_or_lt with rfl | hslt
      · have : (𝓝[Ioo 0 t₁] t₁).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT ht₁_pos]; infer_instance
        refine le_of_tendsto ((hz_cont.sub continuous_const).norm.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioo 0 t₁))) (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
        exact (not_le.mp fun hle ↦ (not_le_of_gt hu.2)
          (csInf_le hB_bdd ⟨⟨hu.1.le, hu.2.le.trans ht₁_mem.1.2⟩, hle⟩)).le
      · exact (not_le.mp fun hle ↦ (not_le_of_gt hslt)
          (csInf_le hB_bdd ⟨⟨hs.1, hslt.le.trans ht₁_mem.1.2⟩, hle⟩)).le
    have hz_sol : ODE.IsLocalForwardODESol g univ y₀ t₁ z := by
      refine ⟨ht₁_pos.le, by simp [z, y₀], fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
      have hsΩ : z s ∈ Ω := hcb_sub <| mem_closedBall_iff_norm.mpr
        ((mem_closedBall_iff_norm.mp (hz_ball s hs)).trans
          (hr₂_le_ρ.trans (by dsimp [ρ]; linarith)))
      have hcomp : HasDerivAt z (f (z s)) s :=
        ((hγ_ode (s - T) hsΩ).scomp s ((hasDerivAt_id' s).sub_const T)).congr_deriv (one_smul _ _)
      rw [← hg_eq_f (z s) (hz_ball s hs)] at hcomp; exact hcomp.hasDerivWithinAt
    have hzy : z t₁ = y t₁ := (ODE.eqOn_Icc_of_locallyLipschitzOn hg_lip hz_sol
      (hy_sol.restrict_Icc ht₁_pos.le)) ⟨ht₁_pos.le, le_rfl⟩
    have hy_lt : ‖y t₁ - x₀‖ < r₂ := hy_bound t₁ ht₁_pos.le
    rw [← hzy] at hy_lt; linarith [ht₁_mem.2]
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((htop.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)) (ball_mem_nhds x₁ hr₁_pos))
  have h1 : dist x₀ (z (max R 0)) < r₂ := by
    rw [dist_comm, dist_eq_norm]; exact hz_bound _ (le_max_right R 0)
  have h2 : dist (z (max R 0)) x₁ < r₁ := hR _ (le_max_left R 0)
  have hr₂_lt_half : r₂ < dist x₀ x₁ / 2 := by
    have := hr₂_le_ρ; dsimp [ρ] at this; linarith [hr₁_pos, min_le_right (r₀ / 2) (dist x₀ x₁ / 2)]
  linarith [dist_triangle x₀ (z (max R 0)) x₁, min_le_right (r₀ / 2) (dist x₀ x₁ / 2)]

/-- **Hurwitz heteroclinic obstruction**: if `Ω ⊆ Fin d → ℝ` is open, `f` is `C¹` on `Ω` with
equilibrium `f x₀ = 0` (`x₀ ∈ Ω`) whose Jacobian `J` is Hurwitz stable, and `x₁ ≠ x₀`, then no
continuous curve `γ : ℝ → Fin d → ℝ` mapping into `Ω` with `HasDerivAt γ (f (γ s)) s` for all
`s : ℝ` can satisfy `γ(-∞) = x₀` and `γ(+∞) = x₁`. -/
theorem not_exists_heteroclinic_of_hurwitz_equilibrium {d : ℕ}
    {Ω : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {x₀ x₁ : Fin d → ℝ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hx₀ : x₀ ∈ Ω) (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) (hne : x₁ ≠ x₀)
    {γ : ℝ → Fin d → ℝ} (hγ_cont : Continuous γ)
    (_hγ_mem : ∀ s : ℝ, γ s ∈ Ω)
    (hγ_ode : ∀ s : ℝ, HasDerivAt γ (f (γ s)) s)
    (hbot : Tendsto γ atBot (𝓝 x₀)) (htop : Tendsto γ atTop (𝓝 x₁)) : False :=
  not_exists_heteroclinic_of_hurwitz_equilibrium_on hΩ hf hx₀ hf0 hf' hJ hne
    hγ_cont (fun s _ ↦ hγ_ode s) hbot htop

end HurwitzObstruction

/-! ### 2. `2 × 2` Symmetric Matrix Hurwitz Lemma -/

section PlanarSymmetricHurwitz

/-- **`2 × 2` symmetric matrix Hurwitz lemma**: if `B` and `A` are `2 × 2` symmetric real matrices
with `B.trace < 0`, `0 < B.det`, `0 < A.trace`, and `0 < A.det`, then `(B⁻¹ * A).trace < 0`,
`0 < (B⁻¹ * A).det`, and `(B⁻¹ * A).IsHurwitzStable`. -/
theorem B2_inv_mul_A2_hurwitz {B A : Matrix (Fin 2) (Fin 2) ℝ}
    (hBsym : B.IsSymm) (hAsym : A.IsSymm)
    (hBtr : B.trace < 0) (hBdet : 0 < B.det)
    (hAtr : 0 < A.trace) (hAdet : 0 < A.det) :
    (B⁻¹ * A).trace < 0 ∧ 0 < (B⁻¹ * A).det ∧ (B⁻¹ * A).IsHurwitzStable := by
  have hB10 : B 1 0 = B 0 1 := (congrFun (congrFun hBsym 1) 0).symm
  have hA10 : A 1 0 = A 0 1 := (congrFun (congrFun hAsym 1) 0).symm
  set p := -B 0 0; set q := -B 1 1; set r := -B 0 1
  set a := A 0 0; set b := A 1 1; set c := A 0 1
  have hpq_sum : 0 < p + q := by rw [Matrix.trace_fin_two] at hBtr; dsimp [p, q]; linarith
  have hpq_det : 0 < p * q - r ^ 2 := by
    rw [Matrix.det_fin_two, hB10] at hBdet; dsimp [p, q, r]; linarith
  have hp_pos : 0 < p := by nlinarith [sq_nonneg r]
  have hq_pos : 0 < q := by nlinarith [sq_nonneg r]
  have hab_sum : 0 < a + b := by rw [Matrix.trace_fin_two] at hAtr; dsimp [a, b]; linarith
  have hab_det : 0 < a * b - c ^ 2 := by
    rw [Matrix.det_fin_two, hA10] at hAdet; dsimp [a, b, c]; linarith
  have ha_pos : 0 < a := by nlinarith [sq_nonneg c]
  have hb_pos : 0 < b := by nlinarith [sq_nonneg c]
  have hBinv : B⁻¹ = (B.det)⁻¹ • Matrix.of ![![B 1 1, -B 0 1], ![-B 1 0, B 0 0]] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  have htr_eq : (B⁻¹ * A).trace = -(p * b + q * a - 2 * r * c) / B.det := by
    rw [Matrix.trace_fin_two, hBinv, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    rw [hB10, hA10]; dsimp [p, q, r, a, b, c]; ring
  have hprod_gt : r ^ 2 * c ^ 2 < (p * q) * (a * b) := by
    nlinarith [mul_pos hpq_det (mul_pos ha_pos hb_pos), mul_nonneg (sq_nonneg r) hab_det.le]
  have hpbqa_pos : 0 < p * b + q * a := add_pos (mul_pos hp_pos hb_pos) (mul_pos hq_pos ha_pos)
  have hsq_gt : (2 * r * c) ^ 2 < (p * b + q * a) ^ 2 := by
    linarith [sq_nonneg (p * b - q * a), show (p * b + q * a) ^ 2 - (2 * r * c) ^ 2 =
      (p * b - q * a) ^ 2 + 4 * ((p * q) * (a * b) - r ^ 2 * c ^ 2) by ring]
  have hnum_pos : 0 < p * b + q * a - 2 * r * c := by nlinarith
  have htr_neg : (B⁻¹ * A).trace < 0 :=
    htr_eq ▸ div_neg_of_neg_of_pos (neg_neg_of_pos hnum_pos) hBdet
  have hdet_pos : 0 < (B⁻¹ * A).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (inv_pos.mpr hBdet) hAdet
  exact ⟨htr_neg, hdet_pos, (Matrix.isHurwitzStable_fin_two_iff _).mpr ⟨htr_neg, hdet_pos⟩⟩

end PlanarSymmetricHurwitz

/-! ### 3. Matrix Calculus Helpers, 1+1D Profile ODE, and Lemma 2 -/

section MatrixCalculusHelpers

private lemma contDiffOn_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (u : Finset ι) {f : ι → E → ℝ} {s : Set E}
    (hf : ∀ i ∈ u, ContDiffOn ℝ 1 (f i) s) :
    ContDiffOn ℝ 1 (fun x ↦ ∏ i ∈ u, f i x) s := by classical
  induction u using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | @insert a u ha ih =>
    exact (show (fun x ↦ ∏ i ∈ insert a u, f i x) = fun x ↦ f a x * ∏ i ∈ u, f i x from
      funext fun _ ↦ Finset.prod_insert ha) ▸ (hf a (Finset.mem_insert_self a u)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Set E} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ M x i j) s) :
    ContDiffOn ℝ 1 (fun x ↦ (M x).det) s := by
  refine (show (fun x ↦ (M x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M x (σ i) i from funext fun x ↦ by
    rw [Matrix.det_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Units.smul_def, zsmul_eq_mul]) ▸ ContDiffOn.sum fun σ _ ↦
    contDiffOn_const.mul (contDiffOn_finset_prod Finset.univ fun i _ ↦ hM (σ i) i)

private lemma contDiffOn_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Set E} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ M x i j) s) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun x ↦ (M x).adjugate i j) s := by
  refine (show (fun x ↦ (M x).adjugate i j) = fun x ↦ ((M x).updateRow j (Pi.single i 1)).det
    from funext fun x ↦ Matrix.adjugate_apply (M x) i j) ▸ contDiffOn_matrix_det fun r c ↦ ?_
  by_cases hrj : r = j
  · subst hrj; simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne hrj] using hM r c

private lemma contDiffOn_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Set E} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ M x i j) s) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun x ↦ (M x)⁻¹ i j) {x ∈ s | IsUnit (M x)} := by
  have hsub : {x ∈ s | IsUnit (M x)} ⊆ s := fun _ hx ↦ hx.1
  refine (((contDiffOn_matrix_det hM).mono hsub).inv (fun x hx ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp hx.2).ne_zero)).mul
      ((contDiffOn_matrix_adjugate hM i j).mono hsub) |>.congr fun x _ ↦ ?_
  have hinv := Matrix.inv_def (M x); rw [Ring.inverse_eq_inv'] at hinv
  exact congrFun (congrFun hinv i) j

private lemma isOpen_inter_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Set E} (hs : IsOpen s) {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ M x i j) s) :
    IsOpen {x ∈ s | IsUnit (M x)} := by
  refine (show {x ∈ s | IsUnit (M x)} = s ∩ (fun x ↦ (M x).det) ⁻¹' ({0}ᶜ) by
    ext x; simp [Matrix.isUnit_iff_isUnit_det]) ▸
    (contDiffOn_matrix_det hM).continuousOn.isOpen_inter_preimage hs isOpen_compl_singleton

private lemma hasFDerivAt_continuousAt_mul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : E → ℝ} {Db : E →L[ℝ] ℝ} {x₀ : E}
    (ha : ContinuousAt a x₀) (hb0 : b x₀ = 0) (hb' : HasFDerivAt b Db x₀) :
    HasFDerivAt (fun x ↦ a x * b x) (a x₀ • Db) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hb' ⊢
  intro ε hε
  have hc1 : 0 < 1 + ‖Db‖ := by positivity
  have hc2 : 0 < |a x₀| + 1 := by positivity
  have ha_ev : ∀ᶠ h in 𝓝 (0 : E), |a (x₀ + h) - a x₀| ≤ ε / (2 * (1 + ‖Db‖)) := by
    have hcont := ha.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero x₀)
    filter_upwards [(Metric.tendsto_nhds.mp hcont.tendsto)
      (ε / (2 * (1 + ‖Db‖))) (by positivity)] with h hh
    simpa [Real.dist_eq] using hh.le
  filter_upwards [ha_ev, hb' one_pos, hb' (show 0 < ε / (2 * (|a x₀| + 1)) by positivity)]
    with h ha_h hb1 hb2
  have hb_bd : |b (x₀ + h) - b x₀| ≤ (1 + ‖Db‖) * ‖h‖ := by
    have h1 := norm_add_le (b (x₀ + h) - b x₀ - Db h) (Db h)
    rw [sub_add_cancel, Real.norm_eq_abs] at h1; linarith [Db.le_opNorm h]
  have hdiff : ‖a (x₀ + h) * b (x₀ + h) - a x₀ * b x₀ - (a x₀ • Db) h‖ ≤
      |a (x₀ + h) - a x₀| * |b (x₀ + h) - b x₀| + |a x₀| * ‖b (x₀ + h) - b x₀ - Db h‖ := by
    rw [Real.norm_eq_abs, hb0, mul_zero, sub_zero, smul_apply, smul_eq_mul,
      show a (x₀ + h) * b (x₀ + h) - a x₀ * Db h =
        (a (x₀ + h) - a x₀) * (b (x₀ + h) - b x₀) + a x₀ * (b (x₀ + h) - b x₀ - Db h) by
        rw [hb0]; ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, Real.norm_eq_abs, hb0]
  have ht1 : |a (x₀ + h) - a x₀| * |b (x₀ + h) - b x₀| ≤ (ε / 2) * ‖h‖ :=
    (mul_le_mul ha_h hb_bd (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hc1.ne'])
  have ht2 : |a x₀| * ‖b (x₀ + h) - b x₀ - Db h‖ ≤ (ε / 2) * ‖h‖ :=
    (mul_le_mul (by linarith) hb2 (norm_nonneg _) hc2.le).trans_eq (by field_simp [hc2.ne'])
  linarith

private lemma hasFDerivAt_matrix_mulVec_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {M : E → Matrix (Fin n) (Fin n) ℝ} {F : E → (Fin n → ℝ)}
    {DF : E →L[ℝ] (Fin n → ℝ)} {x₀ : E}
    (hM : ∀ i j, ContinuousAt (fun x ↦ M x i j) x₀)
    (hF0 : F x₀ = 0) (hF' : HasFDerivAt F DF x₀) :
    HasFDerivAt (fun x ↦ M x *ᵥ F x)
      ((LinearMap.toContinuousLinearMap (M x₀).mulVecLin).comp DF) x₀ := by
  have hfun : (fun x ↦ M x *ᵥ F x) = fun x i ↦ ∑ j : Fin n, M x i j * F x j := by
    ext x i; simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  have hFi : ∀ j, HasFDerivAt (fun x ↦ F x j) ((ContinuousLinearMap.proj j).comp DF) x₀ :=
    fun j ↦ (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x₀ hF'
  suffices h : ∀ i : Fin n, HasFDerivAt (fun x ↦ ∑ j : Fin n, M x i j * F x j)
      ((ContinuousLinearMap.proj i).comp
        ((LinearMap.toContinuousLinearMap (M x₀).mulVecLin).comp DF)) x₀ from
    hasFDerivAt_pi.mpr h
  intro i
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    hasFDerivAt_continuousAt_mul_eq_zero (hM i j) (congrFun hF0 j) (hFi j)
  exact hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [Matrix.mulVec, dotProduct])

end MatrixCalculusHelpers

section Lemma2Section

/-- Normalized 1+1D dissipation-profile vector field `B2(ψ)⁻¹ F2(ψ, q̃)` (`(3.1)`). -/
noncomputable def profileField2 (η μ ν qt : ℝ) (ψ : ℝ × ℝ) : ℝ × ℝ :=
  let w := (B2 η μ ν ψ)⁻¹ *ᵥ ![(F2Qtilde ψ qt).1, (F2Qtilde ψ qt).2]
  (w 0, w 1)

theorem profileField2_def (η μ ν qt : ℝ) (ψ : ℝ × ℝ) :
    profileField2 η μ ν qt ψ =
      let w := (B2 η μ ν ψ)⁻¹ *ᵥ ![(F2Qtilde ψ qt).1, (F2Qtilde ψ qt).2]; (w 0, w 1) := by rfl

@[simp] theorem profileField2_apply (η μ ν qt : ℝ) (ψ : ℝ × ℝ) :
    profileField2 η μ ν qt ψ =
      let w := (B2 η μ ν ψ)⁻¹ *ᵥ ![(F2Qtilde ψ qt).1, (F2Qtilde ψ qt).2]; (w 0, w 1) := by rfl

theorem F2Qtilde_psiMinus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    F2Qtilde (psiMinus qt) qt = 0 := by
  ext <;> simp [F2Qtilde_fst, F2Qtilde_snd, stressFlux2_psiMinus hqt]

theorem profileField2_psiMinus (η μ ν : ℝ) {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    profileField2 η μ ν qt (psiMinus qt) = 0 := by
  have h0 : ![(0 : ℝ), 0] = 0 := by ext i; fin_cases i <;> rfl
  rw [profileField2_apply, F2Qtilde_psiMinus hqt]; simp [h0]

private lemma isOpen_domain2 (η μ ν : ℝ) :
    IsOpen {ψ : ℝ × ℝ | ψ ∈ TauCeti.futureCone ℝ ∧ IsUnit (B2 η μ ν ψ)} :=
  isOpen_inter_isUnit isOpen_futureCone_real fun i j ↦ contDiffOn_B2_entry η μ ν i j

theorem contDiffOn_profileField2 (η μ ν qt : ℝ) :
    ContDiffOn ℝ 1 (profileField2 η μ ν qt)
      {ψ : ℝ × ℝ | ψ ∈ TauCeti.futureCone ℝ ∧ IsUnit (B2 η μ ν ψ)} := by
  let Ω := {ψ : ℝ × ℝ | ψ ∈ TauCeti.futureCone ℝ ∧ IsUnit (B2 η μ ν ψ)}
  have hBinv (i j : Fin 2) : ContDiffOn ℝ 1 (fun ψ ↦ (B2 η μ ν ψ)⁻¹ i j) Ω :=
    contDiffOn_matrix_inv (fun a b ↦ contDiffOn_B2_entry η μ ν a b) i j
  have hF : ContDiffOn ℝ 1 (fun ψ ↦ F2Qtilde ψ qt) Ω := by
    simp_rw [F2Qtilde_def]; exact (contDiffOn_F2 ((Real.sqrt qt)⁻¹) 1).mono fun _ h ↦ h.1
  have hw0 := ((hBinv 0 0).mul (contDiff_fst.comp_contDiffOn hF)).add
    ((hBinv 0 1).mul (contDiff_snd.comp_contDiffOn hF))
  have hw1 := ((hBinv 1 0).mul (contDiff_fst.comp_contDiffOn hF)).add
    ((hBinv 1 1).mul (contDiff_snd.comp_contDiffOn hF))
  refine (hw0.prodMk hw1).congr fun ψ _ ↦ ?_
  rw [profileField2_apply]; ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem hasFDerivAt_profileField2 {η μ ν qt : ℝ} {ψ₀ : ℝ × ℝ}
    (hψ₀ : ψ₀ ∈ TauCeti.futureCone ℝ) (hB : IsUnit (B2 η μ ν ψ₀))
    (hF0 : F2Qtilde ψ₀ qt = 0) :
    HasFDerivAt (profileField2 η μ ν qt)
      (ODE.prodMatrixCLM
        (((4 / 3 : ℝ) * theta2 ψ₀ ^ 5) • ((B2 η μ ν ψ₀)⁻¹ * A2 ψ₀))) ψ₀ := by
  have hBinv_cont : ∀ i j : Fin 2, ContinuousAt (fun ψ ↦ (B2 η μ ν ψ)⁻¹ i j) ψ₀ :=
    fun i j ↦ (contDiffOn_matrix_inv (fun a b ↦ contDiffOn_B2_entry η μ ν a b) i j).continuousOn
      |>.continuousAt ((isOpen_domain2 η μ ν).mem_nhds ⟨hψ₀, hB⟩)
  have hF_deriv : HasFDerivAt (fun ψ ↦ F2Qtilde ψ qt)
      (ODE.prodMatrixCLM (((4 / 3 : ℝ) * theta2 ψ₀ ^ 5) • A2 ψ₀)) ψ₀ := by
    simpa only [F2Qtilde_def] using hasFDerivAt_F2 hψ₀ ((Real.sqrt qt)⁻¹) 1
  have hF1_deriv := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp ψ₀ hF_deriv
  have hF2_deriv := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp ψ₀ hF_deriv
  have hw0 := (hasFDerivAt_continuousAt_mul_eq_zero (hBinv_cont 0 0)
      (congrArg Prod.fst hF0) hF1_deriv).add
    (hasFDerivAt_continuousAt_mul_eq_zero (hBinv_cont 0 1) (congrArg Prod.snd hF0) hF2_deriv)
  have hw1 := (hasFDerivAt_continuousAt_mul_eq_zero (hBinv_cont 1 0)
      (congrArg Prod.fst hF0) hF1_deriv).add
    (hasFDerivAt_continuousAt_mul_eq_zero (hBinv_cont 1 1) (congrArg Prod.snd hF0) hF2_deriv)
  have hev : (fun ψ ↦ ((B2 η μ ν ψ)⁻¹ 0 0 * (F2Qtilde ψ qt).1 +
        (B2 η μ ν ψ)⁻¹ 0 1 * (F2Qtilde ψ qt).2,
      (B2 η μ ν ψ)⁻¹ 1 0 * (F2Qtilde ψ qt).1 +
        (B2 η μ ν ψ)⁻¹ 1 1 * (F2Qtilde ψ qt).2)) =ᶠ[𝓝 ψ₀] profileField2 η μ ν qt :=
    Eventually.of_forall fun ψ ↦ by
      rw [profileField2_apply]; ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ((hw0.prodMk hw1).congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;>
    (simp [ODE.prodMatrixCLM_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]; ring)

private lemma exists_qt_lt_one_of_tendsto_vMinus (V : ℝ) :
    ∃ q₁ < (1 : ℝ), ∀ qt, q₁ < qt → qt < 1 → V < vMinus qt := by
  have hev := eventually_nhdsWithin_iff.mp (tendsto_vMinus_one_atTop (eventually_gt_atTop V))
  obtain ⟨ε, hε, hε_prop⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨1 - ε, sub_lt_self 1 hε, fun qt hqt1 hqt2 ↦ hε_prop (mem_ball.mpr ?_) hqt2⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hqt2), neg_sub]; linarith

private lemma profileField2_hurwitz_of_det_pos {η μ ν qt : ℝ}
    (hη : 0 < η) (hμ : (4 / 3 : ℝ) * η ≤ μ) (hν : 0 < ν)
    (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) (hBdet : 0 < (B2 η μ ν (psiMinus qt)).det) :
    let J := ((4 / 3 : ℝ) * theta2 (psiMinus qt) ^ 5) •
      ((B2 η μ ν (psiMinus qt))⁻¹ * A2 (psiMinus qt))
    J.trace < 0 ∧ 0 < J.det ∧ J.IsHurwitzStable ∧
      ODE.IsLocallyAsymptoticallyStable (profileField2 η μ ν qt) (psiMinus qt) := by
  intro J
  have hψm := psiMinus_mem_futureCone qt
  have hBunit : IsUnit (B2 η μ ν (psiMinus qt)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hBdet.ne'.isUnit
  have hhurw0 := B2_inv_mul_A2_hurwitz (B2_isSymm η μ ν (psiMinus qt))
    (A2_isSymm (psiMinus qt)) (B2_trace_neg hη hμ hν hψm) hBdet
    (A2_psiMinus_trace_pos hqt) (A2_psiMinus_det_pos hqt)
  let c : ℝ := (4 / 3 : ℝ) * theta2 (psiMinus qt) ^ 5
  have hc : 0 < c := mul_pos (by norm_num) (pow_pos (theta2_pos hψm) 5)
  have htr : J.trace < 0 := by
    dsimp [J]; rw [Matrix.trace_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg hc hhurw0.1
  have hdet : 0 < J.det := by
    dsimp [J]; rw [Matrix.det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hc 2) hhurw0.2.1
  exact ⟨htr, hdet, (Matrix.isHurwitzStable_smul_iff hc _).mpr hhurw0.2.2,
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (profileField2_psiMinus η μ ν hqt)
      (hasFDerivAt_profileField2 hψm hBunit (F2Qtilde_psiMinus hqt)) htr hdet⟩

/-- **Lemma 2(i) (repaired)**: under `0 < η` and repaired strict causality `IsStrictlyCausal η μ ν`,
for all `qt < 1` sufficiently close to `1`, `0 < det B2(psiMinus qt)` and `psiMinus qt` is a
locally asymptotically stable equilibrium of `profileField2 η μ ν qt` (`(3.1)`). -/
theorem lemma2_i_repaired {η μ ν : ℝ} (hη : 0 < η) (hsc : IsStrictlyCausal η μ ν) :
    ∃ qt₀ ∈ Ioo (3 / 4 : ℝ) 1, ∀ qt ∈ Ioo qt₀ 1,
      0 < (B2 η μ ν (psiMinus qt)).det ∧
        ODE.IsLocallyAsymptoticallyStable (profileField2 η μ ν qt) (psiMinus qt) := by
  obtain ⟨hμ, hνgt⟩ := isStrictlyCausal_iff.mp hsc
  have hν : 0 < ν := (nuStar_pos hη hμ).trans hνgt
  obtain ⟨V₀, _, hV₀⟩ := B2_det_pos_of_large_v hη hsc
  obtain ⟨q₁, hq₁, hq₁_prop⟩ := exists_qt_lt_one_of_tendsto_vMinus V₀
  let qt₀ : ℝ := max (7 / 8 : ℝ) q₁
  have hqt₀_mem : qt₀ ∈ Ioo (3 / 4 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) hq₁⟩
  refine ⟨qt₀, hqt₀_mem, fun qt hqt ↦ ?_⟩
  have hqt34 : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hqt₀_mem.1.trans hqt.1, hqt.2⟩
  have hBdet : 0 < (B2 η μ ν (psiMinus qt)).det := by
    refine hV₀ (psiMinus qt) (psiMinus_mem_futureCone qt) ?_
    rw [velUV_psiMinus_snd, abs_of_pos (vMinus_pos hqt34)]
    exact hq₁_prop qt (lt_of_le_of_lt (le_max_right _ _) hqt.1) hqt.2
  exact ⟨hBdet, (profileField2_hurwitz_of_det_pos hη hμ hν hqt34 hBdet).2.2.2⟩

/-- **Lemma 2(i) (negated sharp-causality phrasing)**: under `0 < η`, `IsCausal η μ ν`, and
`¬ IsSharplyCausal η μ ν`, `psiMinus qt` is locally asymptotically stable for `qt` near `1`. -/
theorem lemma2_i_of_isCausal_not_isSharplyCausal {η μ ν : ℝ} (hη : 0 < η)
    (hc : IsCausal η μ ν) (hns : ¬ IsSharplyCausal η μ ν) :
    ∃ qt₀ ∈ Ioo (3 / 4 : ℝ) 1, ∀ qt ∈ Ioo qt₀ 1,
      0 < (B2 η μ ν (psiMinus qt)).det ∧
        ODE.IsLocallyAsymptoticallyStable (profileField2 η μ ν qt) (psiMinus qt) := by
  obtain ⟨hμ, hν⟩ := isCausal_iff.mp hc
  have hne : ν ≠ nuStar η μ := fun heq ↦ hns (isSharplyCausal_iff.mpr ⟨hμ, heq⟩)
  exact lemma2_i_repaired hη (isStrictlyCausal_iff.mpr ⟨hμ, lt_of_le_of_ne hν hne.symm⟩)

private lemma exists_saddle_eigenvalues_of_det_neg (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : M.det < 0) :
    ∃ lam₁ lam₂ : ℝ, lam₂ < 0 ∧ 0 < lam₁ ∧
      ∀ μc : ℂ, (M.map Complex.ofReal).charpoly.eval μc = 0 ↔
        μc = (lam₁ : ℂ) ∨ μc = (lam₂ : ℂ) := by
  have hdisc : 0 < M.trace ^ 2 - 4 * M.det := by nlinarith [sq_nonneg M.trace]
  set s : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
  have hs_sq : s ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt hdisc.le
  have hs_gt : |M.trace| < s :=
    (Real.sqrt_sq_eq_abs M.trace) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨(M.trace + s) / 2, (M.trace - s) / 2,
    by linarith [le_abs_self M.trace], by linarith [neg_le_abs M.trace], fun μc ↦ ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two]
  have h1 : (((M.trace + s) / 2 : ℝ) : ℂ) + (((M.trace - s) / 2 : ℝ) : ℂ) = (M.trace : ℂ) := by
    exact_mod_cast (show (M.trace + s) / 2 + (M.trace - s) / 2 = M.trace by ring)
  have h2 : (((M.trace + s) / 2 : ℝ) : ℂ) * (((M.trace - s) / 2 : ℝ) : ℂ) = (M.det : ℂ) := by
    exact_mod_cast (show ((M.trace + s) / 2) * ((M.trace - s) / 2) = M.det by
      linear_combination -(1 / 4 : ℝ) * hs_sq)
  rw [show μc ^ 2 - (M.trace : ℂ) * μc + (M.det : ℂ) =
      (μc - (((M.trace + s) / 2 : ℝ) : ℂ)) * (μc - (((M.trace - s) / 2 : ℝ) : ℂ)) by
    rw [← h1, ← h2]; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma not_isLyapunovStable_profileField2_of_B2_det_neg {η μ ν qt : ℝ}
    (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) (hBdet : (B2 η μ ν (psiMinus qt)).det < 0) :
    let J := ((4 / 3 : ℝ) * theta2 (psiMinus qt) ^ 5) •
      ((B2 η μ ν (psiMinus qt))⁻¹ * A2 (psiMinus qt))
    ((B2 η μ ν (psiMinus qt))⁻¹ * A2 (psiMinus qt)).det < 0 ∧
      J.det < 0 ∧ ¬ ODE.IsLyapunovStable (profileField2 η μ ν qt) (psiMinus qt) := by
  intro J
  have hψm := psiMinus_mem_futureCone qt
  have hBunit : IsUnit (B2 η μ ν (psiMinus qt)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hBdet.ne.isUnit
  have hMdet : ((B2 η μ ν (psiMinus qt))⁻¹ * A2 (psiMinus qt)).det < 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr hBdet) (A2_psiMinus_det_pos hqt)
  have hc : 0 < (4 / 3 : ℝ) * theta2 (psiMinus qt) ^ 5 :=
    mul_pos (by norm_num) (pow_pos (theta2_pos hψm) 5)
  have hJdet : J.det < 0 := by
    dsimp [J]; rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_neg_of_pos_of_neg (pow_pos hc 2) hMdet
  exact ⟨hMdet, hJdet, ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (profileField2_psiMinus η μ ν hqt)
    ((contDiffOn_profileField2 η μ ν qt).contDiffAt ((isOpen_domain2 η μ ν).mem_nhds ⟨hψm, hBunit⟩))
    (hasFDerivAt_profileField2 hψm hBunit (F2Qtilde_psiMinus hqt)) hJdet⟩

/-- **Lemma 2(ii)**: under `0 < η` and sharp causality `IsSharplyCausal η μ ν`, for every
`qt ∈ (3/4, 1)`, `det B2(psiMinus qt) < 0`, `det(B2(psiMinus qt)⁻¹ * A2(psiMinus qt)) < 0`,
`psiMinus qt` is a hyperbolic saddle (one positive and one negative real eigenvalue), and
`psiMinus qt` is not Lyapunov stable for `profileField2 η μ ν qt`. -/
theorem lemma2_ii {η μ ν : ℝ} (hη : 0 < η) (hsc : IsSharplyCausal η μ ν) :
    ∀ qt ∈ Ioo (3 / 4 : ℝ) 1,
      (B2 η μ ν (psiMinus qt)).det < 0 ∧
      ((B2 η μ ν (psiMinus qt))⁻¹ * A2 (psiMinus qt)).det < 0 ∧
      ¬ ODE.IsLyapunovStable (profileField2 η μ ν qt) (psiMinus qt) ∧
      ∃ lam₁ lam₂ : ℝ, lam₂ < 0 ∧ 0 < lam₁ ∧
        ∀ μc : ℂ,
          ((((4 / 3 : ℝ) * theta2 (psiMinus qt) ^ 5) •
              ((B2 η μ ν (psiMinus qt))⁻¹ * A2 (psiMinus qt))).map
              Complex.ofReal).charpoly.eval μc =
            0 ↔ μc = (lam₁ : ℂ) ∨ μc = (lam₂ : ℂ) := by
  intro qt hqt
  have hv_gt : (1 / 8 : ℝ) < (velUV (psiMinus qt)).2 ^ 2 := by
    rw [velUV_psiMinus_snd, vMinus_sq hqt]; linarith [half_lt_vMinusSq hqt]
  have hBdet : (B2 η μ ν (psiMinus qt)).det < 0 :=
    B2_det_nuStar_neg hη hsc (psiMinus_mem_futureCone qt) hv_gt
  obtain ⟨hMdet, hJdet, hnot_lyap⟩ := not_isLyapunovStable_profileField2_of_B2_det_neg hqt hBdet
  exact ⟨hBdet, hMdet, hnot_lyap, exists_saddle_eigenvalues_of_det_neg _ hJdet⟩

/-- **Disproof of literal Lemma 2(i)**: at `(η, μ, ν) = (3/4, 1, 1/100)`, all positivity
assumptions and the literal misprinted causality condition `IsLiteralCausal` (`(1.7)`) hold while
`¬ IsSharplyCausal`, yet for every `qt ∈ (3/4, 1)`, `det B2(psiMinus qt) < 0` and `psiMinus qt`
is neither Lyapunov stable nor locally asymptotically stable for `profileField2`. -/
theorem lemma2_i_literal_disproof :
    let η : ℝ := 3 / 4
    let μ : ℝ := 1
    let ν : ℝ := 1 / 100
    0 < η ∧ 0 < μ ∧ 0 < ν ∧ IsLiteralCausal η μ ν ∧ ¬ IsSharplyCausal η μ ν ∧
      ∀ qt ∈ Ioo (3 / 4 : ℝ) 1,
        (B2 η μ ν (psiMinus qt)).det < 0 ∧
        ¬ ODE.IsLyapunovStable (profileField2 η μ ν qt) (psiMinus qt) ∧
        ¬ ODE.IsLocallyAsymptoticallyStable (profileField2 η μ ν qt) (psiMinus qt) := by
  intro η μ ν
  have hnu : nuStar η μ = 3 := by rw [nuStar_eq_div (by norm_num) (by norm_num)]; norm_num [η, μ]
  have hlsc : IsLiteralStrictlyCausal η μ ν := by
    rw [isLiteralStrictlyCausal_iff, hnu]; norm_num [η, μ, ν]
  refine ⟨by norm_num, by norm_num, by norm_num,
    by rw [isLiteralCausal_iff, hnu]; norm_num [η, μ, ν],
    by rw [isSharplyCausal_iff, hnu]; norm_num [η, μ, ν], fun qt hqt ↦ ?_⟩
  have hv_gt : (1 / 8 : ℝ) < (velUV (psiMinus qt)).2 ^ 2 := by
    rw [velUV_psiMinus_snd, vMinus_sq hqt]; linarith [half_lt_vMinusSq hqt]
  have hBdet : (B2 η μ ν (psiMinus qt)).det < 0 :=
    B2_det_neg_of_literalStrictlyCausal (by norm_num) hlsc (by norm_num)
      (psiMinus_mem_futureCone qt) hv_gt
  obtain ⟨_, _, hnot_lyap⟩ := not_isLyapunovStable_profileField2_of_B2_det_neg hqt hBdet
  exact ⟨hBdet, hnot_lyap, fun h ↦ hnot_lyap h.isLyapunovStable⟩

end Lemma2Section

/-! ### 4. 1+1D Large-Shock Non-Existence (Theorem 1(ii)) -/

section NonExistence1D

private def prodFin2CLE : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2)))
    (fun ⟨_, _⟩ ↦ rfl) (fun y ↦ by ext i; fin_cases i <;> rfl)

private lemma not_exists_heteroclinic_prod_of_hurwitz_on
    {Ω : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → (ℝ × ℝ)}
    {x₀ x₁ : ℝ × ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hx₀ : x₀ ∈ Ω) (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (ODE.prodMatrixCLM J) x₀)
    (hJ : J.IsHurwitzStable) (hne : x₁ ≠ x₀)
    {γ : ℝ → ℝ × ℝ} (hγ_cont : Continuous γ)
    (hγ_ode : ∀ s : ℝ, γ s ∈ Ω → HasDerivAt γ (f (γ s)) s)
    (hbot : Tendsto γ atBot (𝓝 x₀)) (htop : Tendsto γ atTop (𝓝 x₁)) : False := by
  let Ω' : Set (Fin 2 → ℝ) := prodFin2CLE.symm ⁻¹' Ω
  let f' : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ prodFin2CLE (f (prodFin2CLE.symm y))
  let x₀' : Fin 2 → ℝ := prodFin2CLE x₀
  have hclm : (prodFin2CLE : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ)).comp
      ((ODE.prodMatrixCLM J).comp (prodFin2CLE.symm : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ))) =
      LinearMap.toContinuousLinearMap J.mulVecLin := by
    refine ContinuousLinearMap.ext fun y ↦ ?_; ext i
    fin_cases i <;> simp [prodFin2CLE, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hf_at : HasFDerivAt f (ODE.prodMatrixCLM J) (prodFin2CLE.symm x₀') := by
    simpa only [x₀', ContinuousLinearEquiv.symm_apply_apply] using hf'
  have hf'_deriv : HasFDerivAt f' (LinearMap.toContinuousLinearMap J.mulVecLin) x₀' :=
    hclm ▸ prodFin2CLE.hasFDerivAt.comp x₀' (hf_at.comp x₀' prodFin2CLE.symm.hasFDerivAt)
  exact not_exists_heteroclinic_of_hurwitz_equilibrium_on (hΩ.preimage prodFin2CLE.symm.continuous)
    (prodFin2CLE.contDiff.comp_contDiffOn
      (hf.comp prodFin2CLE.symm.contDiff.contDiffOn (mapsTo_preimage _ _)))
    (by simpa [Ω', x₀'] using hx₀)
    (by dsimp [f', x₀']; rw [ContinuousLinearEquiv.symm_apply_apply, hf0, map_zero]) hf'_deriv hJ
    (prodFin2CLE.injective.ne hne) (prodFin2CLE.continuous.comp hγ_cont)
    (fun s hs ↦ by
      simpa [f'] using prodFin2CLE.hasFDerivAt.comp_hasDerivAt s
        (hγ_ode s (by simpa [Ω'] using hs)))
    ((prodFin2CLE.continuous.tendsto x₀).comp hbot) ((prodFin2CLE.continuous.tendsto x₁).comp htop)

/-- **1+1D Theorem 1(ii) (repaired, normalized `qt` family)**: under `0 < η` and repaired strict
causality `IsStrictlyCausal η μ ν`, for all `qt < 1` sufficiently close to `1`, the shock pair
`(psiMinus qt, psiPlus qt)` admits no 1+1D dissipation profile (`(1.12)`–`(1.13)`). -/
theorem theorem1_part_ii_2_repaired {η μ ν : ℝ} (hη : 0 < η) (hsc : IsStrictlyCausal η μ ν) :
    ∃ qt₀ ∈ Ioo (3 / 4 : ℝ) 1, ∀ qt ∈ Ioo qt₀ 1,
      ∀ ψhat : ℝ → ℝ × ℝ, ¬ IsDissipationProfile2 η μ ν (psiMinus qt) (psiPlus qt) ψhat := by
  obtain ⟨qt₀, hqt₀, hlem⟩ := lemma2_i_repaired hη hsc
  obtain ⟨hμ, hνgt⟩ := isStrictlyCausal_iff.mp hsc
  have hν : 0 < ν := (nuStar_pos hη hμ).trans hνgt
  refine ⟨qt₀, hqt₀, fun qt hqt ψhat hprof ↦ ?_⟩
  have hqt34 : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hqt₀.1.trans hqt.1, hqt.2⟩
  obtain ⟨hBdet, _⟩ := hlem qt hqt
  obtain ⟨_, _, hJ, _⟩ := profileField2_hurwitz_of_det_pos hη hμ hν hqt34 hBdet
  have hBunit : IsUnit (B2 η μ ν (psiMinus qt)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hBdet.ne'.isUnit
  rw [isDissipationProfile2_def] at hprof
  rcases hprof with ⟨hcd, _, hode, hbot, htop⟩
  refine not_exists_heteroclinic_prod_of_hurwitz_on (isOpen_domain2 η μ ν)
    (contDiffOn_profileField2 η μ ν qt) ⟨psiMinus_mem_futureCone qt, hBunit⟩
    (profileField2_psiMinus η μ ν hqt34)
    (hasFDerivAt_profileField2 (psiMinus_mem_futureCone qt) hBunit (F2Qtilde_psiMinus hqt34))
    hJ (psiMinus_ne_psiPlus hqt34).symm hcd.continuous (fun s hs ↦ ?_) hbot htop
  have h1 : HasDerivAt (fun t ↦ (ψhat t).1) (deriv (fun t ↦ (ψhat t).1) s) s :=
    (((contDiff_fst.comp hcd).differentiable one_ne_zero).differentiableAt).hasDerivAt
  have h2 : HasDerivAt (fun t ↦ (ψhat t).2) (deriv (fun t ↦ (ψhat t).2) s) s :=
    (((contDiff_snd.comp hcd).differentiable one_ne_zero).differentiableAt).hasDerivAt
  have hmul := congrArg ((B2 η μ ν (ψhat s))⁻¹ *ᵥ ·) (hode s)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hs.2),
    Matrix.one_mulVec, stressFlux2_psiMinus hqt34] at hmul
  have heq1 : deriv (fun t ↦ (ψhat t).1) s = (profileField2 η μ ν qt (ψhat s)).1 := by
    rw [profileField2_apply]; simpa [F2Qtilde_def] using congrFun hmul 0
  have heq2 : deriv (fun t ↦ (ψhat t).2) s = (profileField2 η μ ν qt (ψhat s)).2 := by
    rw [profileField2_apply]; simpa [F2Qtilde_def] using congrFun hmul 1
  have hp : HasFDerivAt (fun t ↦ ((ψhat t).1, (ψhat t).2))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun t ↦ (ψhat t).1) s)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun t ↦ (ψhat t).2) s))) s :=
    h1.prodMk h2
  refine hp.congr_fderiv (ContinuousLinearMap.ext fun c ↦ ?_)
  ext <;> simp [heq1, heq2, smul_eq_mul]

private lemma qt_gt_of_jump_gt {qt₀ qt : ℝ} (hqt₀ : qt₀ < 1) (hqt : qt < 1)
    (hS : max 1 ((Real.sqrt (1 - qt₀))⁻¹ - 2) < (Real.sqrt (1 - qt))⁻¹ - 2) :
    qt₀ < qt := by
  have hle : (Real.sqrt (1 - qt₀))⁻¹ ≤ max 1 ((Real.sqrt (1 - qt₀))⁻¹ - 2) + 2 := by
    linarith [le_max_right (1 : ℝ) ((Real.sqrt (1 - qt₀))⁻¹ - 2)]
  have hlt_inv : (Real.sqrt (1 - qt₀))⁻¹ < (Real.sqrt (1 - qt))⁻¹ := by linarith
  have hrt_lt : Real.sqrt (1 - qt) < Real.sqrt (1 - qt₀) :=
    (inv_lt_inv₀ (Real.sqrt_pos.mpr (sub_pos.mpr hqt₀))
      (Real.sqrt_pos.mpr (sub_pos.mpr hqt))).mp hlt_inv
  have hsq := pow_lt_pow_left₀ hrt_lt (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt (sub_pos.mpr hqt).le, Real.sq_sqrt (sub_pos.mpr hqt₀).le] at hsq
  linarith

/-- **1+1D Theorem 1(ii) (repaired, invariant shock-strength form)**: under `0 < η` and
`IsStrictlyCausal η μ ν`, every right-moving Lax shock `(ψm, ψp)` whose invariant velocity jump
`shockVelocityJumpSq` exceeds a threshold `S₀ > 0` admits no 1+1D dissipation profile. -/
theorem theorem1_part_ii_2_lax_repaired {η μ ν : ℝ} (hη : 0 < η) (hsc : IsStrictlyCausal η μ ν) :
    ∃ S₀ > 0, ∀ {ψm ψp : ℝ × ℝ}, IsRightMovingLaxShock2 ψm ψp →
      S₀ < shockVelocityJumpSq ![ψm.1, ψm.2, 0, 0] ![ψp.1, ψp.2, 0, 0] →
      ∀ ψhat : ℝ → ℝ × ℝ, ¬ IsDissipationProfile2 η μ ν ψm ψp ψhat := by
  obtain ⟨qt₀, hqt₀, hnon⟩ := theorem1_part_ii_2_repaired hη hsc
  refine ⟨max 1 ((Real.sqrt (1 - qt₀))⁻¹ - 2), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun {ψm ψp} hshock hS ψhat hprof ↦ ?_⟩
  obtain ⟨qt, a, hqt, ha, rfl, rfl, hjump⟩ := exists_qtilde_of_isRightMovingLaxShock2 hshock
  have hscaled := isDissipationProfile2_smul (inv_pos.mpr ha) hprof
  rw [inv_smul_smul₀ ha.ne', inv_smul_smul₀ ha.ne'] at hscaled
  exact hnon qt ⟨qt_gt_of_jump_gt hqt₀.2 hqt.2 (hjump ▸ hS), hqt.2⟩ _ hscaled

/-- **1+1D Theorem 1(ii) (repaired, general standing Lax shocks)**: for both right-moving and
left-moving standing 1+1D Lax shocks `(ψm, ψp)` above `S₀ > 0`, no 1+1D dissipation profile
exists. -/
theorem theorem1_part_ii_2_standing_repaired {η μ ν : ℝ} (hη : 0 < η)
    (hsc : IsStrictlyCausal η μ ν) :
    ∃ S₀ > 0, ∀ {ψm ψp : ℝ × ℝ}, IsStandingLaxShock2 ψm ψp →
      S₀ < shockVelocityJumpSq ![ψm.1, ψm.2, 0, 0] ![ψp.1, ψp.2, 0, 0] →
      ∀ ψhat : ℝ → ℝ × ℝ, ¬ IsDissipationProfile2 η μ ν ψm ψp ψhat := by
  obtain ⟨S₀, hS₀, hnon⟩ := theorem1_part_ii_2_lax_repaired hη hsc
  refine ⟨S₀, hS₀, fun {ψm ψp} hstand hS ψhat hprof ↦ ?_⟩
  rcases isStandingLaxShock2_iff.mp hstand with hr | hl
  · exact hnon hr hS ψhat hprof
  · have hrlax : IsRightMovingLaxShock2 (reflect2 ψp) (reflect2 ψm) := by
      rw [isLeftMovingLaxShock2_iff] at hl; simpa only [reflect2_def] using hl
    have hjump : shockVelocityJumpSq ![(reflect2 ψp).1, (reflect2 ψp).2, 0, 0]
        ![(reflect2 ψm).1, (reflect2 ψm).2, 0, 0] =
        shockVelocityJumpSq ![ψm.1, ψm.2, 0, 0] ![ψp.1, ψp.2, 0, 0] := by
      rw [shockVelocityJumpSq_def, shockVelocityJumpSq_def, fourVel4_embed (reflect2 ψp),
        fourVel4_embed (reflect2 ψm), fourVel4_embed ψm, fourVel4_embed ψp,
        velUV_reflect2, velUV_reflect2]
      simp [PseudoEuclidean.minkowskiInner_apply]
      ring
    have hfl := (isRightMovingLaxShock2_iff.mp hrlax).2.2.1
    rw [stressFlux2_reflect2, stressFlux2_reflect2] at hfl
    exact hnon hrlax (hjump ▸ hS) _ (isDissipationProfile2_leftMoving_of_rightMoving hprof
      (Prod.ext (by linarith [congrArg Prod.fst hfl]) (congrArg Prod.snd hfl).symm))

end NonExistence1D

/-! ### 5. 3+1D Large-Shock Non-Existence (Theorem 1(ii)) -/

section NonExistence4D

/-- 3+1D matrix coefficient `M4(ψ)_{αγ} = B4(ψ)^{α1γ1} g^{γγ}` (`(1.12)` along `ξ = e₁`). -/
noncomputable def M4 (η μ ν : ℝ) (ψ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α γ ↦ B4 η μ ν ψ α 1 γ 1 * g4 γ

theorem M4_def (η μ ν : ℝ) (ψ : Fin 4 → ℝ) :
    M4 η μ ν ψ = Matrix.of fun α γ ↦ B4 η μ ν ψ α 1 γ 1 * g4 γ := by rfl

@[simp] theorem M4_apply (η μ ν : ℝ) (ψ : Fin 4 → ℝ) (α γ : Fin 4) :
    M4 η μ ν ψ α γ = B4 η μ ν ψ α 1 γ 1 * g4 γ := by rfl

/-- 3+1D Rankine–Hugoniot flux residual `F4(ψ_-, ψ)_α = T^{α1}(ψ) - T^{α1}(ψ_-)` (`(1.12)`). -/
noncomputable def F4 (ψm ψ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun α ↦ stressEnergy4 ψ α 1 - stressEnergy4 ψm α 1

theorem F4_def (ψm ψ : Fin 4 → ℝ) :
    F4 ψm ψ = fun α ↦ stressEnergy4 ψ α 1 - stressEnergy4 ψm α 1 := by rfl

@[simp] theorem F4_apply (ψm ψ : Fin 4 → ℝ) (α : Fin 4) :
    F4 ψm ψ α = stressEnergy4 ψ α 1 - stressEnergy4 ψm α 1 := by rfl

/-- Normalized 3+1D dissipation-profile vector field `(M4(ψ))⁻¹ *ᵥ F4(ψ_-, ψ)`. -/
noncomputable def profileField4 (η μ ν : ℝ) (ψm ψ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (M4 η μ ν ψ)⁻¹ *ᵥ F4 ψm ψ

theorem profileField4_def (η μ ν : ℝ) (ψm ψ : Fin 4 → ℝ) :
    profileField4 η μ ν ψm ψ = (M4 η μ ν ψ)⁻¹ *ᵥ F4 ψm ψ := by rfl

@[simp] theorem profileField4_apply (η μ ν : ℝ) (ψm ψ : Fin 4 → ℝ) :
    profileField4 η μ ν ψm ψ = (M4 η μ ν ψ)⁻¹ *ᵥ F4 ψm ψ := by rfl

theorem profileField4_self (η μ ν : ℝ) (ψm : Fin 4 → ℝ) : profileField4 η μ ν ψm ψm = 0 := by
  rw [profileField4_apply, show F4 ψm ψm = 0 from funext fun _ ↦ sub_self _, Matrix.mulVec_zero]

private lemma minkowskiSq4_smul (a : ℝ) (ψ : Fin 4 → ℝ) :
    minkowskiSq4 (a • ψ) = a ^ 2 * minkowskiSq4 ψ := by
  simp only [minkowskiSq4_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma smul_mem_stateCone4 {a : ℝ} (ha : 0 < a) {ψ : Fin 4 → ℝ}
    (hψ : ψ ∈ stateCone4) : a • ψ ∈ stateCone4 := by
  rw [mem_stateCone4_iff] at hψ ⊢
  exact ⟨mul_pos ha hψ.1, (minkowskiSq4_smul a ψ).symm ▸ mul_pos (sq_pos_of_pos ha) hψ.2⟩

private lemma theta4_smul' {a : ℝ} (ha : 0 < a) (ψ : Fin 4 → ℝ) :
    theta4 (a • ψ) = a⁻¹ * theta4 ψ := by
  rw [theta4_def, theta4_def, minkowskiSq4_smul, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha.le, mul_inv]

private lemma fourVel4_smul' {a : ℝ} (ha : 0 < a) (ψ : Fin 4 → ℝ) :
    fourVel4 (a • ψ) = fourVel4 ψ := by
  ext α
  simp only [fourVel4_apply, Pi.smul_apply, smul_eq_mul, theta4_smul' ha]; field_simp [ha.ne']

private lemma stressEnergy4_smul {a : ℝ} (ha : 0 < a) (ψ : Fin 4 → ℝ) (α β : Fin 4) :
    stressEnergy4 (a • ψ) α β = a⁻¹ ^ 4 * stressEnergy4 ψ α β := by
  simp only [stressEnergy4_def, radiationPressure_apply, theta4_smul' ha, fourVel4_smul' ha]; ring

private lemma B4_smul (η μ ν : ℝ) {a : ℝ} (ha : 0 < a) (ψ : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    B4 η μ ν (a • ψ) α β γ δ = B4 η μ ν ψ α β γ δ := by
  simp only [B4_def, fourVel4_smul' ha]

/-- Homothety invariance `ψ ↦ a • ψ (a⁻⁵ ·)` (`a > 0`) for 3+1D dissipation profiles. -/
theorem isDissipationProfile4_smul {η μ ν a : ℝ} (ha : 0 < a) {ξ ψm ψp : Fin 4 → ℝ}
    {ψhat : ℝ → Fin 4 → ℝ} (hprof : IsDissipationProfile4 η μ ν ξ ψm ψp ψhat) :
    IsDissipationProfile4 η μ ν ξ (a • ψm) (a • ψp)
      (fun s ↦ a • ψhat (a ^ (-5 : ℝ) * s)) := by
  rw [isDissipationProfile4_def] at hprof ⊢
  rcases hprof with ⟨hcd, hcone, hode, hbot, htop⟩
  let c : ℝ := a ^ (-5 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ha _
  have hc_eq : a * c = a⁻¹ ^ 4 := by
    calc a * c = a ^ (1 : ℝ) * a ^ (-5 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ (-((4 : ℕ) : ℝ)) := by rw [← Real.rpow_add ha]; norm_num
      _ = a⁻¹ ^ 4 := by rw [Real.rpow_neg ha.le, Real.rpow_natCast, inv_pow]
  refine ⟨(hcd.comp (contDiff_const.mul contDiff_id)).const_smul a,
    fun s ↦ smul_mem_stateCone4 ha (hcone (c * s)), fun s α ↦ ?_,
    (tendsto_const_nhds.smul hbot).comp (Tendsto.const_mul_atBot hc_pos tendsto_id),
    (tendsto_const_nhds.smul htop).comp (Tendsto.const_mul_atTop hc_pos tendsto_id)⟩
  have hd (γ : Fin 4) :
      deriv (fun t ↦ (a • ψhat (c * t)) γ) s = a⁻¹ ^ 4 * deriv (fun t ↦ ψhat t γ) (c * s) := by
    have h0 : HasDerivAt (fun t ↦ ψhat t γ) (deriv (fun t ↦ ψhat t γ) (c * s)) (c * s) :=
      ((((contDiff_pi.mp hcd) γ).differentiable one_ne_zero).differentiableAt).hasDerivAt
    have hderiv : deriv (fun t ↦ a * ψhat (c * t) γ) s =
        a * (deriv (fun t ↦ ψhat t γ) (c * s) * c) :=
      ((h0.comp s (by simpa using (hasDerivAt_id s).const_mul c)).const_mul a).deriv
    change deriv (fun t ↦ a * ψhat (c * t) γ) s = _
    rw [hderiv, show a * (deriv (fun t ↦ ψhat t γ) (c * s) * c) =
      (a * c) * deriv (fun t ↦ ψhat t γ) (c * s) by ring, hc_eq]
  have hLHS : (∑ β, ∑ γ, ∑ δ, ξ β * ξ δ * B4 η μ ν (a • ψhat (c * s)) α β γ δ *
        (g4 γ * deriv (fun t ↦ (a • ψhat (c * t)) γ) s)) =
      a⁻¹ ^ 4 * ∑ β, ∑ γ, ∑ δ, ξ β * ξ δ * B4 η μ ν (ψhat (c * s)) α β γ δ *
        (g4 γ * deriv (fun t ↦ ψhat t γ) (c * s)) := by
    simp_rw [B4_smul η μ ν ha, hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRHS : (∑ β, ξ β * stressEnergy4 (a • ψhat (c * s)) α β) -
        (∑ β, ξ β * stressEnergy4 (a • ψm) α β) =
      a⁻¹ ^ 4 * ((∑ β, ξ β * stressEnergy4 (ψhat (c * s)) α β) -
        (∑ β, ξ β * stressEnergy4 ψm α β)) := by
    simp_rw [stressEnergy4_smul ha, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLHS, hRHS, hode (c * s) α]

private lemma sum_swap_univ {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, f a b) = ∑ b : β, ∑ a : α, f a b := Finset.sum_comm

private lemma transpose_mul_g4Mat_mul_entry' {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsOrthochronousLorentz4 Λ) (i j : Fin 4) :
    (∑ k : Fin 4, g4 k * Λ k i * Λ k j) = g4Mat i j := by
  have h := congrFun (congrFun hΛ.transpose_mul_g4Mat_mul i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, g4Mat_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [g4Mat_apply, ← h]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Orthochronous Lorentz pullback of a 3+1D dissipation profile onto standard normal `e₁`. -/
theorem isDissipationProfile4_lorentz_pullback {η μ ν c : ℝ}
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ) (hc : 0 < c)
    {ξ ψm0 ψp0 : Fin 4 → ℝ} (hξ : ∀ β : Fin 4, ξ β = c * g4 β * Λ β 1)
    {ψhat : ℝ → Fin 4 → ℝ}
    (hprof : IsDissipationProfile4 η μ ν ξ (Λ *ᵥ ψm0) (Λ *ᵥ ψp0) ψhat) :
    IsDissipationProfile4 η μ ν ![0, 1, 0, 0] ψm0 ψp0
      (fun s ↦ (g4Mat * Λᵀ * g4Mat) *ᵥ ψhat (c * s)) := by
  rw [isDissipationProfile4_def] at hprof ⊢
  rcases hprof with ⟨hcd, hcone, hode, hbot, htop⟩
  let Λ' : Matrix (Fin 4) (Fin 4) ℝ := g4Mat * Λᵀ * g4Mat
  have hΛ' : IsOrthochronousLorentz4 Λ' := hΛ.g4Mat_mul_transpose_g4Mat
  have hmul : Λ' * Λ = 1 := hΛ.g4Mat_mul_transpose_mul_left
  let χhat : ℝ → Fin 4 → ℝ := fun s ↦ Λ' *ᵥ ψhat (c * s)
  have hcd_out : ContDiff ℝ 1 χhat := contDiff_pi.mpr fun α ↦ by
    rw [show (fun s ↦ χhat s α) = fun s ↦ ∑ γ : Fin 4, Λ' α γ * ψhat (c * s) γ from
      funext fun s ↦ by simp [χhat, Matrix.mulVec, dotProduct]]
    exact ContDiff.sum fun γ _ ↦
      contDiff_const.mul ((contDiff_pi.mp (hcd.comp (contDiff_const.mul contDiff_id))) γ)
  have hcont_mv : Continuous (fun v : Fin 4 → ℝ ↦ Λ' *ᵥ v) := continuous_pi_iff.mpr fun _ ↦ by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hm0 : Λ' *ᵥ (Λ *ᵥ ψm0) = ψm0 := by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hp0 : Λ' *ᵥ (Λ *ᵥ ψp0) = ψp0 := by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  refine ⟨hcd_out, fun s ↦ mulVec_mem_stateCone4 hΛ' (hcone (c * s)), fun s α ↦ ?_,
    hm0 ▸ (hcont_mv.tendsto _).comp (hbot.comp (Tendsto.const_mul_atBot hc tendsto_id)),
    hp0 ▸ (hcont_mv.tendsto _).comp (htop.comp (Tendsto.const_mul_atTop hc tendsto_id))⟩
  let dψ : Fin 4 → ℝ := fun γ' ↦ deriv (fun u ↦ ψhat u γ') (c * s)
  let dχ : Fin 4 → ℝ := fun γ ↦ deriv (fun t ↦ χhat t γ) s
  have hdχ (γ : Fin 4) : dχ γ = c * ∑ γ', Λ' γ γ' * dψ γ' := by
    have hterm (γ' : Fin 4) :
        HasDerivAt (fun t ↦ Λ' γ γ' * ψhat (c * t) γ') (Λ' γ γ' * (dψ γ' * c)) s := by
      have h0 : HasDerivAt (fun u ↦ ψhat u γ') (dψ γ') (c * s) :=
        ((((contDiff_pi.mp hcd) γ').differentiable one_ne_zero).differentiableAt).hasDerivAt
      exact (h0.comp s (by simpa using (hasDerivAt_id s).const_mul c)).const_mul (Λ' γ γ')
    have heq : (fun t ↦ χhat t γ) = fun t ↦ ∑ γ', Λ' γ γ' * ψhat (c * t) γ' :=
      funext fun t ↦ by simp [χhat, Matrix.mulVec, dotProduct]
    change deriv (fun t ↦ χhat t γ) s = _
    rw [heq, (HasDerivAt.fun_sum (u := Finset.univ) fun γ' _ ↦ hterm γ').deriv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgsum (γ' : Fin 4) : (∑ γ : Fin 4, Λ' γ γ' * (g4 γ * dχ γ)) = c * (g4 γ' * dψ γ') := by
    have hgd (γ : Fin 4) : g4 γ * dχ γ = c * ∑ γ'', g4 γ * Λ' γ γ'' * dψ γ'' := by
      rw [hdχ γ, mul_left_comm, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hgd, Finset.mul_sum]; rw [sum_swap_univ]
    calc _ = c * ∑ γ'', (∑ γ, g4 γ * Λ' γ γ' * Λ' γ γ'') * dψ γ'' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c * (g4 γ' * dψ γ') := by simp_rw [transpose_mul_g4Mat_mul_entry' hΛ', g4Mat_apply]; simp
  have hL1 (β' : Fin 4) : c * Λ' 1 β' = ξ β' := by
    rw [hξ β']; dsimp [Λ']; fin_cases β' <;> simp [Matrix.mul_apply]
  have hcLHS : c * (∑ β, ∑ γ, ∑ δ, ![(0 : ℝ), 1, 0, 0] β * ![(0 : ℝ), 1, 0, 0] δ *
        B4 η μ ν (χhat s) α β γ δ * (g4 γ * dχ γ)) =
      ∑ α', Λ' α α' * ∑ β', ∑ γ', ∑ δ',
        ξ β' * ξ δ' * B4 η μ ν (ψhat (c * s)) α' β' γ' δ' * (g4 γ' * dψ γ') := by
    have hB_exp : (∑ γ, B4 η μ ν (χhat s) α 1 γ 1 * (g4 γ * dχ γ)) =
        ∑ α', Λ' α α' * ∑ β', ∑ γ', ∑ δ', Λ' 1 β' * Λ' 1 δ' *
          B4 η μ ν (ψhat (c * s)) α' β' γ' δ' * (∑ γ, Λ' γ γ' * (g4 γ * dχ γ)) := by
      have hterm (γ : Fin 4) : B4 η μ ν (χhat s) α 1 γ 1 * (g4 γ * dχ γ) =
          ∑ α', Λ' α α' * ∑ β', ∑ γ', ∑ δ',
            (Λ' 1 β' * Λ' 1 δ' * B4 η μ ν (ψhat (c * s)) α' β' γ' δ') *
              (Λ' γ γ' * (g4 γ * dχ γ)) := by
        dsimp [χhat]; rw [B4_lorentz η μ ν hΛ']; simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hterm]; rw [sum_swap_univ]; refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [← Finset.mul_sum]; refine congrArg (Λ' α α' * ·) ?_
      rw [sum_swap_univ]; refine Finset.sum_congr rfl fun β' _ ↦ ?_
      rw [sum_swap_univ]; refine Finset.sum_congr rfl fun γ' _ ↦ ?_
      rw [sum_swap_univ]; refine Finset.sum_congr rfl fun δ' _ ↦ (Finset.mul_sum _ _ _).symm
    have h4 : (∑ β, ∑ γ, ∑ δ, ![(0 : ℝ), 1, 0, 0] β * ![(0 : ℝ), 1, 0, 0] δ *
          B4 η μ ν (χhat s) α β γ δ * (g4 γ * dχ γ)) =
        ∑ γ, B4 η μ ν (χhat s) α 1 γ 1 * (g4 γ * dχ γ) := by simp [Fin.sum_univ_four]
    rw [h4, hB_exp]; simp_rw [hgsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦
      Finset.sum_congr rfl fun γ' _ ↦ Finset.sum_congr rfl fun δ' _ ↦ ?_
    rw [← hL1 β', ← hL1 δ']; ring
  have hcRHS_term (u : Fin 4 → ℝ) :
      c * stressEnergy4 (Λ' *ᵥ u) α 1 = ∑ α', Λ' α α' * ∑ β', ξ β' * stressEnergy4 u α' β' := by
    rw [stressEnergy4_lorentz hΛ', Finset.mul_sum]; refine Finset.sum_congr rfl fun α' _ ↦ ?_
    simp_rw [Finset.mul_sum, ← hL1]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcRHS : c * ((∑ β, ![(0 : ℝ), 1, 0, 0] β * stressEnergy4 (χhat s) α β) -
        (∑ β, ![(0 : ℝ), 1, 0, 0] β * stressEnergy4 ψm0 α β)) =
      ∑ α', Λ' α α' * ((∑ β', ξ β' * stressEnergy4 (ψhat (c * s)) α' β') -
        (∑ β', ξ β' * stressEnergy4 (Λ *ᵥ ψm0) α' β')) := by
    have h4 (u : Fin 4 → ℝ) : (∑ β, ![(0 : ℝ), 1, 0, 0] β * stressEnergy4 u α β) =
        stressEnergy4 u α 1 := by simp [Fin.sum_univ_four]
    rw [h4, h4]; conv_lhs => rw [← hm0]
    rw [mul_sub, hcRHS_term (ψhat (c * s)), hcRHS_term (Λ *ᵥ ψm0), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_sub]
  refine mul_left_cancel₀ hc.ne' ?_
  change c * (∑ β, ∑ γ, ∑ δ, ![(0 : ℝ), 1, 0, 0] β * ![(0 : ℝ), 1, 0, 0] δ *
    B4 η μ ν (χhat s) α β γ δ * (g4 γ * dχ γ)) = _
  rw [hcLHS, hcRHS]
  exact Finset.sum_congr rfl fun α' _ ↦ congrArg (Λ' α α' * ·) (hode (c * s) α')

/-- Combined Lorentz + homothety pullback reducing any `IsLaxShock4` profile to a normalized
embedded shock `(![0, 1, 0, 0], psiMinus qt, psiPlus qt)`. -/
theorem isDissipationProfile4_pullback {η μ ν : ℝ} {ξ ψm ψp : Fin 4 → ℝ}
    (hshock : IsLaxShock4 ξ ψm ψp) {ψhat : ℝ → Fin 4 → ℝ}
    (hprof : IsDissipationProfile4 η μ ν ξ ψm ψp ψhat) :
    ∃ qt ∈ Ioo (3 / 4 : ℝ) 1, ∃ χhat : ℝ → Fin 4 → ℝ,
      shockVelocityJumpSq ψm ψp = (Real.sqrt (1 - qt))⁻¹ - 2 ∧
      IsDissipationProfile4 η μ ν ![0, 1, 0, 0]
        ![(psiMinus qt).1, (psiMinus qt).2, 0, 0]
        ![(psiPlus qt).1, (psiPlus qt).2, 0, 0] χhat := by
  rw [isLaxShock4_def] at hshock
  rcases hshock with ⟨Λ, c, φm, φp, hΛ, hc, hξ, rfl, rfl, hrlax⟩
  obtain ⟨qt, a, hqt, ha, rfl, rfl, hjump⟩ := exists_qtilde_of_isRightMovingLaxShock2 hrlax
  have h2 := isDissipationProfile4_smul (inv_pos.mpr ha)
    (isDissipationProfile4_lorentz_pullback hΛ hc hξ hprof)
  have hsm (φ : ℝ × ℝ) : a⁻¹ • ![(a • φ).1, (a • φ).2, 0, 0] = ![φ.1, φ.2, 0, 0] := by
    ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ ha.ne']
  rw [hsm, hsm] at h2
  exact ⟨qt, hqt, _, by rw [shockVelocityJumpSq_lorentz hΛ, hjump], h2⟩

private lemma contDiffOn_theta4 : ContDiffOn ℝ 1 theta4 stateCone4 := by
  have hQ : ContDiff ℝ 1 minkowskiSq4 := (show minkowskiSq4 =
    fun ψ : Fin 4 → ℝ ↦ ψ 0 ^ 2 - ψ 1 ^ 2 - ψ 2 ^ 2 - ψ 3 ^ 2 from funext minkowskiSq4_apply) ▸
      by fun_prop
  exact ((hQ.contDiffOn.sqrt (fun _ hψ ↦ (mem_stateCone4_iff.mp hψ).2.ne')).inv fun _ hψ ↦
    (Real.sqrt_pos.mpr (mem_stateCone4_iff.mp hψ).2).ne').congr fun ψ _ ↦ theta4_def ψ

private lemma contDiffOn_fourVel4 (α : Fin 4) :
    ContDiffOn ℝ 1 (fun ψ ↦ fourVel4 ψ α) stateCone4 := by
  simpa only [fourVel4_apply] using
    contDiffOn_theta4.mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) α).contDiffOn

private lemma contDiffOn_stressEnergy4 (α β : Fin 4) :
    ContDiffOn ℝ 1 (fun ψ ↦ stressEnergy4 ψ α β) stateCone4 := by
  simp_rw [stressEnergy4_def, radiationPressure_apply]
  exact (((contDiffOn_const.mul (contDiffOn_theta4.pow 4)).mul
    (contDiffOn_fourVel4 α)).mul (contDiffOn_fourVel4 β)).add
      ((contDiffOn_const.mul (contDiffOn_theta4.pow 4)).mul contDiffOn_const)

private lemma contDiffOn_B4 (η μ ν : ℝ) (α β γ δ : Fin 4) :
    ContDiffOn ℝ 1 (fun ψ ↦ B4 η μ ν ψ α β γ δ) stateCone4 := by
  have hpi (a b : Fin 4) : ContDiffOn ℝ 1 (fun ψ ↦ projPi4 (fourVel4 ψ) a b) stateCone4 :=
    (show (fun ψ ↦ projPi4 (fourVel4 ψ) a b) =
        fun ψ ↦ (if a = b then g4 a else 0) + fourVel4 ψ a * fourVel4 ψ b
      from funext fun _ ↦ projPi4_def _ _ _) ▸
        contDiffOn_const.add ((contDiffOn_fourVel4 a).mul (contDiffOn_fourVel4 b))
  have hvisc : ContDiffOn ℝ 1 (fun ψ ↦ Bvisc4 (fourVel4 ψ) α β γ δ) stateCone4 := by
    simp_rw [Bvisc4_def]
    exact (((hpi α γ).mul (hpi β δ)).add ((hpi α δ).mul (hpi β γ))).sub
      ((contDiffOn_const.mul (hpi α β)).mul (hpi γ δ))
  have ht (a b : Fin 4) : ContDiffOn ℝ 1
      (fun ψ ↦ 3 * fourVel4 ψ a * fourVel4 ψ b + projPi4 (fourVel4 ψ) a b) stateCone4 :=
    ((contDiffOn_const.mul (contDiffOn_fourVel4 a)).mul (contDiffOn_fourVel4 b)).add (hpi a b)
  have hther : ContDiffOn ℝ 1 (fun ψ ↦ Bther4 (fourVel4 ψ) α β γ δ) stateCone4 := by
    simp_rw [Bther4_def]; exact (ht α β).mul (ht γ δ)
  have hvelo : ContDiffOn ℝ 1 (fun ψ ↦ Bvelo4 (fourVel4 ψ) α β γ δ) stateCone4 := by
    simp_rw [Bvelo4_def]
    refine ContDiffOn.sum fun ε _ ↦ (contDiffOn_const.mul ?_).mul ?_ <;> exact
      ((contDiffOn_fourVel4 _).mul (hpi _ ε)).add ((contDiffOn_fourVel4 _).mul (hpi _ ε))
  simp_rw [B4_def]
  exact ((contDiffOn_const.mul hvisc).sub (contDiffOn_const.mul hther)).sub
    (contDiffOn_const.mul hvelo)

private lemma contDiffOn_M4_entry (η μ ν : ℝ) (α γ : Fin 4) :
    ContDiffOn ℝ 1 (fun ψ ↦ M4 η μ ν ψ α γ) stateCone4 :=
  (show (fun ψ ↦ M4 η μ ν ψ α γ) = fun ψ ↦ B4 η μ ν ψ α 1 γ 1 * g4 γ from
    funext fun _ ↦ M4_apply _ _ _ _ _ _) ▸ (contDiffOn_B4 η μ ν α 1 γ 1).mul contDiffOn_const

private lemma contDiffOn_F4_entry (ψm : Fin 4 → ℝ) (α : Fin 4) :
    ContDiffOn ℝ 1 (fun ψ ↦ F4 ψm ψ α) stateCone4 :=
  (show (fun ψ ↦ F4 ψm ψ α) = fun ψ ↦ stressEnergy4 ψ α 1 - stressEnergy4 ψm α 1 from
    funext fun _ ↦ F4_apply _ _ _) ▸ (contDiffOn_stressEnergy4 α 1).sub contDiffOn_const

private lemma isOpen_domain4 (η μ ν : ℝ) :
    IsOpen {ψ : Fin 4 → ℝ | ψ ∈ stateCone4 ∧ IsUnit (M4 η μ ν ψ)} :=
  isOpen_inter_isUnit isOpen_stateCone4 (contDiffOn_M4_entry η μ ν)

private lemma contDiffOn_profileField4 (η μ ν : ℝ) (ψm : Fin 4 → ℝ) :
    ContDiffOn ℝ 1 (profileField4 η μ ν ψm)
      {ψ : Fin 4 → ℝ | ψ ∈ stateCone4 ∧ IsUnit (M4 η μ ν ψ)} :=
  contDiffOn_pi.mpr fun α ↦ (ContDiffOn.sum (s := Finset.univ) fun γ _ ↦
    (contDiffOn_matrix_inv (contDiffOn_M4_entry η μ ν) α γ).mul
      ((contDiffOn_F4_entry ψm γ).mono fun _ h ↦ h.1)).congr fun ψ _ ↦ by
        simp [profileField4_apply, Matrix.mulVec, dotProduct]

private def blockDiag2 (P Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => P 0 0 | 0, 1 => P 0 1 | 1, 0 => P 1 0 | 1, 1 => P 1 1
    | 2, 2 => Q 0 0 | 2, 3 => Q 0 1 | 3, 2 => Q 1 0 | 3, 3 => Q 1 1
    | _, _ => 0

private lemma blockDiag2_mul (P₁ P₂ Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2 P₁ Q₁ * blockDiag2 P₂ Q₂ = blockDiag2 (P₁ * P₂) (Q₁ * Q₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private lemma blockDiag2_one : blockDiag2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]

private lemma M4_embed_eq_blockDiag2 (η μ ν : ℝ) {φ : ℝ × ℝ}
    (hφ : φ ∈ TauCeti.futureCone ℝ) :
    M4 η μ ν ![φ.1, φ.2, 0, 0] =
      blockDiag2 (g2Mat * B2 η μ ν φ) ((η * (velUV φ).1 ^ 2 - ν * (velUV φ).2 ^ 2) • 1) := by
  have hB : Matrix.of (fun α γ : Fin 2 ↦
      B4 η μ ν ![φ.1, φ.2, 0, 0] (Fin.castAdd 2 α) 1 (Fin.castAdd 2 γ) 1) =
      g2Mat * B2 η μ ν φ * g2Mat := by
    rw [B2_eq_g2Mat_mul_B4 (η := η) (μ := μ) (ν := ν) hφ, Matrix.mul_assoc, Matrix.mul_assoc,
      g2Mat_mul_g2Mat, Matrix.mul_one, ← Matrix.mul_assoc, g2Mat_mul_g2Mat, Matrix.one_mul]
  have htr := B4_embed_transverse_block η μ ν hφ
  have hsub (a b : Fin 2) : B4 η μ ν ![φ.1, φ.2, 0, 0] (Fin.castAdd 2 a) 1
      (Fin.castAdd 2 b) 1 = (g2Mat * B2 η μ ν φ * g2Mat) a b := by
    simpa using congrFun (congrFun hB a) b
  have h00 : B4 η μ ν ![φ.1, φ.2, 0, 0] 0 1 0 1 = (g2Mat * B2 η μ ν φ * g2Mat) 0 0 := hsub 0 0
  have h01 : B4 η μ ν ![φ.1, φ.2, 0, 0] 0 1 1 1 = (g2Mat * B2 η μ ν φ * g2Mat) 0 1 := hsub 0 1
  have h10 : B4 η μ ν ![φ.1, φ.2, 0, 0] 1 1 0 1 = (g2Mat * B2 η μ ν φ * g2Mat) 1 0 := hsub 1 0
  have h11 : B4 η μ ν ![φ.1, φ.2, 0, 0] 1 1 1 1 = (g2Mat * B2 η μ ν φ * g2Mat) 1 1 := hsub 1 1
  have h02 : B4 η μ ν ![φ.1, φ.2, 0, 0] 0 1 2 1 = 0 := htr.1 0 0
  have h03 : B4 η μ ν ![φ.1, φ.2, 0, 0] 0 1 3 1 = 0 := htr.1 0 1
  have h12 : B4 η μ ν ![φ.1, φ.2, 0, 0] 1 1 2 1 = 0 := htr.1 1 0
  have h13 : B4 η μ ν ![φ.1, φ.2, 0, 0] 1 1 3 1 = 0 := htr.1 1 1
  have h20 : B4 η μ ν ![φ.1, φ.2, 0, 0] 2 1 0 1 = 0 := htr.2.1 0 0
  have h21 : B4 η μ ν ![φ.1, φ.2, 0, 0] 2 1 1 1 = 0 := htr.2.1 0 1
  have h30 : B4 η μ ν ![φ.1, φ.2, 0, 0] 3 1 0 1 = 0 := htr.2.1 1 0
  have h31 : B4 η μ ν ![φ.1, φ.2, 0, 0] 3 1 1 1 = 0 := htr.2.1 1 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, M4_apply, blockDiag2, Matrix.of_apply,
      h00, h01, h10, h11, h02, h03, h12, h13, h20, h21, h30, h31,
      htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, g4_zero, g4_one, g4_two, g4_three,
      Matrix.mul_apply, Fin.sum_univ_two, g2Mat_apply, g2_zero, g2_one, ite_true, ite_false,
      zero_ne_one, one_ne_zero]
  all_goals ring

private lemma isUnit_and_inv_M4_embed {η μ ν : ℝ} {φ : ℝ × ℝ}
    (hφ : φ ∈ TauCeti.futureCone ℝ) (hB : IsUnit (B2 η μ ν φ))
    (hs : η * (velUV φ).1 ^ 2 - ν * (velUV φ).2 ^ 2 ≠ 0) :
    IsUnit (M4 η μ ν ![φ.1, φ.2, 0, 0]) ∧
      (M4 η μ ν ![φ.1, φ.2, 0, 0])⁻¹ = blockDiag2 ((B2 η μ ν φ)⁻¹ * g2Mat)
        ((η * (velUV φ).1 ^ 2 - ν * (velUV φ).2 ^ 2)⁻¹ • 1) := by
  have hmul : blockDiag2 ((B2 η μ ν φ)⁻¹ * g2Mat)
        ((η * (velUV φ).1 ^ 2 - ν * (velUV φ).2 ^ 2)⁻¹ • 1) *
      M4 η μ ν ![φ.1, φ.2, 0, 0] = 1 := by
    rw [M4_embed_eq_blockDiag2 η μ ν hφ, blockDiag2_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc g2Mat g2Mat, g2Mat_mul_g2Mat, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB), Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hs, one_smul, blockDiag2_one]
  have hdet : (M4 η μ ν ![φ.1, φ.2, 0, 0]).det ≠ 0 := right_ne_zero_of_mul_eq_one <| by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit, Matrix.inv_eq_left_inv hmul⟩

private lemma hasFDerivAt_F4_embed {φ : ℝ × ℝ} (hφ : φ ∈ TauCeti.futureCone ℝ)
    (ψm₀ : Fin 4 → ℝ) :
    let ψ₀ : Fin 4 → ℝ := ![φ.1, φ.2, 0, 0]
    let cθ : ℝ := (4 / 3 : ℝ) * theta2 φ ^ 5
    let DF4 : Matrix (Fin 4) (Fin 4) ℝ := blockDiag2 (cθ • (g2Mat * A2 φ)) ((cθ * (velUV φ).2) • 1)
    HasFDerivAt (F4 ψm₀) (LinearMap.toContinuousLinearMap DF4.mulVecLin) ψ₀ := by
  intro ψ₀ cθ DF4
  have hψ₀ : ψ₀ ∈ stateCone4 := embed_mem_stateCone4_iff.mpr hφ
  have hQ4_at : minkowskiSq4 ψ₀ = φ.1 ^ 2 - φ.2 ^ 2 := by
    rw [minkowskiSq4_embed, TauCeti.minkowskiNormSq_def, Real.norm_eq_abs, sq_abs]
  have hQ4_pos : 0 < φ.1 ^ 2 - φ.2 ^ 2 := hQ4_at ▸ (mem_stateCone4_iff.mp hψ₀).2
  let p_i (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hQ4_deriv : HasFDerivAt minkowskiSq4 ((2 * φ.1) • p_i 0 - (2 * φ.2) • p_i 1) ψ₀ := by
    have hpow := (((((p_i 0).hasFDerivAt (x := ψ₀)).pow 2).sub
      (((p_i 1).hasFDerivAt (x := ψ₀)).pow 2)).sub
      (((p_i 2).hasFDerivAt (x := ψ₀)).pow 2)).sub (((p_i 3).hasFDerivAt (x := ψ₀)).pow 2)
    refine (hpow.congr_of_eventuallyEq (Eventually.of_forall fun ψ ↦
      minkowskiSq4_apply ψ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [p_i, ψ₀, smul_eq_mul]
  let pi2 : (Fin 4 → ℝ) →L[ℝ] (ℝ × ℝ) := (p_i 0).prod (p_i 1)
  let Phi4 : (Fin 4 → ℝ) → ℝ × ℝ × ℝ := fun ψ ↦ (ψ 0, ψ 1, minkowskiSq4 ψ)
  let Phi2 : (ℝ × ℝ) → ℝ × ℝ × ℝ := fun p ↦ (p.1, p.2, p.1 ^ 2 - p.2 ^ 2)
  let dPhi2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((2 * φ.1) • ContinuousLinearMap.fst ℝ ℝ ℝ - (2 * φ.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hPhi2 : HasFDerivAt Phi2 dPhi2 φ := by
    have hsub := ((hasFDerivAt_fst (𝕜 := ℝ) (p := φ)).pow 2).sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := φ)).pow 2)
    refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hsub)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [dPhi2, smul_eq_mul])
  have hPhi4 : HasFDerivAt Phi4 (dPhi2.comp pi2) ψ₀ := by
    refine ((p_i 0).hasFDerivAt.prodMk ((p_i 1).hasFDerivAt.prodMk hQ4_deriv)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [dPhi2, pi2, p_i, smul_eq_mul])
  let c0 : ℝ := stressEnergy4 ψm₀ 0 1
  let c1 : ℝ := stressEnergy4 ψm₀ 1 1
  let H0 : (ℝ × ℝ × ℝ) → ℝ := fun v ↦ (4 / 3 : ℝ) * v.1 * v.2.1 * (v.2.2 ^ 3)⁻¹ - c0
  let H1 : (ℝ × ℝ × ℝ) → ℝ :=
    fun v ↦ (4 / 3 : ℝ) * v.2.1 ^ 2 * (v.2.2 ^ 3)⁻¹ + (1 / 3 : ℝ) * (v.2.2 ^ 2)⁻¹ - c1
  have hdv3 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ ↦ v.2.2) (Phi2 φ) :=
    differentiableAt_snd.comp _ differentiableAt_snd
  have hH0_diff : DifferentiableAt ℝ H0 (Phi2 φ) :=
    (((differentiableAt_fst.const_mul (4 / 3)).mul
      (differentiableAt_fst.comp _ differentiableAt_snd)).mul
      ((hdv3.pow 3).inv (pow_ne_zero 3 hQ4_pos.ne'))).sub_const c0
  have hH1_diff : DifferentiableAt ℝ H1 (Phi2 φ) :=
    (((((differentiableAt_fst.comp _ differentiableAt_snd).pow 2).const_mul (4 / 3)).mul
      ((hdv3.pow 3).inv (pow_ne_zero 3 hQ4_pos.ne'))).add
      (((hdv3.pow 2).inv (pow_ne_zero 2 hQ4_pos.ne')).const_mul (1 / 3))).sub_const c1
  have hF2_ev : (fun p ↦ H0 (Phi2 p)) =ᶠ[𝓝 φ] fun p ↦ -(F2 p c0 c1).1 := by
    filter_upwards [isOpen_futureCone_real.mem_nhds hφ] with p hp
    simp only [H0, Phi2, F2_fst, stressFlux2_rational hp, _root_.zpow_neg, zpow_ofNat]; ring
  have hF2_ev1 : (fun p ↦ H1 (Phi2 p)) =ᶠ[𝓝 φ] fun p ↦ (F2 p c0 c1).2 := by
    filter_upwards [isOpen_futureCone_real.mem_nhds hφ] with p hp
    simp only [H1, Phi2, F2_snd, stressFlux2_rational hp, _root_.zpow_neg, zpow_ofNat]
  have hF2d := hasFDerivAt_F2 hφ c0 c1
  have h0_eq : (fderiv ℝ H0 (Phi2 φ)).comp dPhi2 =
      -((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ODE.prodMatrixCLM (cθ • A2 φ))) :=
    (hH0_diff.hasFDerivAt.comp φ hPhi2).unique
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp φ hF2d).neg.congr_of_eventuallyEq
        hF2_ev)
  have h1_eq : (fderiv ℝ H1 (Phi2 φ)).comp dPhi2 =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ODE.prodMatrixCLM (cθ • A2 φ)) :=
    (hH1_diff.hasFDerivAt.comp φ hPhi2).unique
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp φ hF2d).congr_of_eventuallyEq hF2_ev1)
  have hPhi4_eq : Phi4 ψ₀ = Phi2 φ := Prod.ext rfl (Prod.ext rfl hQ4_at)
  have hth2 {ψ : Fin 4 → ℝ} (hψ : ψ ∈ stateCone4) : theta4 ψ ^ 2 = (minkowskiSq4 ψ)⁻¹ := by
    rw [← inv_inv (theta4 ψ ^ 2), ← inv_pow, theta4_sq_inv hψ]
  have hth6 {ψ : Fin 4 → ℝ} (hψ : ψ ∈ stateCone4) : theta4 ψ ^ 6 = (minkowskiSq4 ψ ^ 3)⁻¹ := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hth2 hψ, inv_pow]
  have ha_cont : ContinuousAt (fun ψ : Fin 4 → ℝ ↦ (4 / 3 : ℝ) * ψ 1 * (minkowskiSq4 ψ ^ 3)⁻¹)
      ψ₀ := by
    have hQc : Continuous minkowskiSq4 := (show minkowskiSq4 =
      fun ψ : Fin 4 → ℝ ↦ ψ 0 ^ 2 - ψ 1 ^ 2 - ψ 2 ^ 2 - ψ 3 ^ 2 from funext minkowskiSq4_apply) ▸
        by fun_prop
    exact (continuousAt_const.mul (continuous_apply 1).continuousAt).mul
      ((hQc.pow 3).continuousAt.inv₀ (pow_ne_zero 3 (mem_stateCone4_iff.mp hψ₀).2.ne'))
  suffices h : ∀ α : Fin 4, HasFDerivAt (fun ψ ↦ F4 ψm₀ ψ α)
      ((p_i α).comp (LinearMap.toContinuousLinearMap DF4.mulVecLin)) ψ₀ from
    hasFDerivAt_pi.mpr h
  intro α
  have hα : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> decide
  rcases hα with rfl | rfl | h23
  · have hF4_0 : (fun ψ ↦ F4 ψm₀ ψ 0) =ᶠ[𝓝 ψ₀] fun ψ ↦ H0 (Phi4 ψ) := by
      filter_upwards [isOpen_stateCone4.mem_nhds hψ₀] with ψ hψ
      simp only [F4_apply, stressEnergy4_def, fourVel4_apply, H0, Phi4, c0]
      rw [show (4 / 3 : ℝ) * theta4 ψ ^ 4 * (theta4 ψ * ψ 0) * (theta4 ψ * ψ 1) =
        (4 / 3 : ℝ) * ψ 0 * ψ 1 * theta4 ψ ^ 6 by ring, hth6 hψ]
      simp only [Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, add_zero]
    have hd0 := ((hPhi4_eq ▸ hH0_diff.hasFDerivAt).comp ψ₀ hPhi4).congr_of_eventuallyEq hF4_0
    rw [← ContinuousLinearMap.comp_assoc, hPhi4_eq, h0_eq] at hd0
    refine hd0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, pi2, p_i,
      ODE.prodMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      DF4, blockDiag2, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, g2Mat_apply,
      g2_zero, ite_true, ite_false, zero_ne_one, one_ne_zero, smul_eq_mul, Fin.isValue]; ring
  · have hF4_1 : (fun ψ ↦ F4 ψm₀ ψ 1) =ᶠ[𝓝 ψ₀] fun ψ ↦ H1 (Phi4 ψ) := by
      filter_upwards [isOpen_stateCone4.mem_nhds hψ₀] with ψ hψ
      simp only [F4_apply, stressEnergy4_def, fourVel4_apply, radiationPressure_apply, H1, Phi4, c1]
      rw [show (4 / 3 : ℝ) * theta4 ψ ^ 4 * (theta4 ψ * ψ 1) * (theta4 ψ * ψ 1) =
        (4 / 3 : ℝ) * ψ 1 ^ 2 * theta4 ψ ^ 6 by ring, hth6 hψ,
        show theta4 ψ ^ 4 = (theta4 ψ ^ 2) ^ 2 by ring, hth2 hψ, inv_pow]
      simp only [Fin.isValue, ↓reduceIte, g4_one, mul_one]
    have hd1 := ((hPhi4_eq ▸ hH1_diff.hasFDerivAt).comp ψ₀ hPhi4).congr_of_eventuallyEq hF4_1
    rw [← ContinuousLinearMap.comp_assoc, hPhi4_eq, h1_eq] at hd1
    refine hd1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, pi2, p_i,
      ODE.prodMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      DF4, blockDiag2, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, g2Mat_apply,
      g2_one, ite_true, ite_false, zero_ne_one, one_ne_zero, smul_eq_mul, Fin.isValue]; ring
  · have hne1 : α ≠ 1 := by rcases h23 with rfl | rfl <;> decide
    have hF4_k : (fun ψ ↦ F4 ψm₀ ψ α) =ᶠ[𝓝 ψ₀]
        fun ψ ↦ ((4 / 3 : ℝ) * ψ 1 * (minkowskiSq4 ψ ^ 3)⁻¹) * ψ α -
          stressEnergy4 ψm₀ α 1 := by
      filter_upwards [isOpen_stateCone4.mem_nhds hψ₀] with ψ hψ
      simp only [F4_apply, stressEnergy4_def, fourVel4_apply, hne1, ↓reduceIte, mul_zero, add_zero]
      rw [show (4 / 3 : ℝ) * theta4 ψ ^ 4 * (theta4 ψ * ψ α) * (theta4 ψ * ψ 1) =
        (4 / 3 : ℝ) * ψ 1 * theta4 ψ ^ 6 * ψ α by ring, hth6 hψ]
    have hψ0_k : ψ₀ α = 0 := by rcases h23 with rfl | rfl <;> rfl
    have hdk := ((hasFDerivAt_continuousAt_mul_eq_zero ha_cont hψ0_k
      (p_i α).hasFDerivAt).sub_const (stressEnergy4 ψm₀ α 1)).congr_of_eventuallyEq hF4_k
    refine hdk.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have h60 : (minkowskiSq4 ψ₀ ^ 3)⁻¹ = theta2 φ ^ 6 := by rw [← hth6 hψ₀, theta4_embed]
    rcases h23 with rfl | rfl <;>
      (simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, p_i, DF4, blockDiag2,
        Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, cθ, ψ₀, h60, velUV_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, ite_true, ite_false, zero_ne_one, one_ne_zero, smul_eq_mul,
        zero_mul, mul_zero, zero_add, add_zero]; ring)

private lemma isHurwitzStable_blockDiag2_smul_one {P : Matrix (Fin 2) (Fin 2) ℝ} {α : ℝ}
    (hP : P.IsHurwitzStable) (hα : α < 0) :
    (blockDiag2 P (α • (1 : Matrix (Fin 2) (Fin 2) ℝ))).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hP ⊢
  intro z v hv hmv
  by_cases hv12 : (![v 0, v 1] : Fin 2 → ℂ) ≠ 0
  · refine hP z ![v 0, v 1] hv12 ?_; ext i; have hi := congrFun hmv (Fin.castAdd 2 i)
    fin_cases i <;>
      simpa [blockDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using hi
  · push Not at hv12
    have h2 : (α : ℂ) * v 2 = z * v 2 := by
      simpa [blockDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hmv 2
    have h3 : (α : ℂ) * v 3 = z * v 3 := by
      simpa [blockDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hmv 3
    have hv23 : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
      by_contra hnot; push Not at hnot
      exact hv (funext fun i ↦ by fin_cases i <;>
        first | exact congrFun hv12 0 | exact congrFun hv12 1 | exact hnot.1 | exact hnot.2)
    have hz : z = (α : ℂ) := by
      rcases hv23 with h2ne | h3ne
      · exact ((mul_left_inj' h2ne).mp h2).symm
      · exact ((mul_left_inj' h3ne).mp h3).symm
    simpa [hz] using hα

private lemma exists_qt₀_no_profile4_embed {η μ ν : ℝ}
    (hη : 0 < η) (hsc : IsStrictlyCausal η μ ν) :
    ∃ qt₀ ∈ Ioo (3 / 4 : ℝ) 1, ∀ qt ∈ Ioo qt₀ 1, ∀ χhat : ℝ → Fin 4 → ℝ,
      ¬ IsDissipationProfile4 η μ ν ![0, 1, 0, 0] ![(psiMinus qt).1, (psiMinus qt).2, 0, 0]
          ![(psiPlus qt).1, (psiPlus qt).2, 0, 0] χhat := by
  obtain ⟨hμ, hνgt⟩ := isStrictlyCausal_iff.mp hsc
  have hν : 0 < ν := (nuStar_pos hη hμ).trans hνgt
  have hsub_pos : 0 < ν - η := by linarith [(three_mul_lt_nuStar hη hμ).trans hνgt]
  obtain ⟨V₀, _, hV₀⟩ := B2_det_pos_of_large_v hη hsc
  obtain ⟨q₁, hq₁, hq₁_prop⟩ := exists_qt_lt_one_of_tendsto_vMinus (max V₀ (1 + η / (ν - η)))
  let qt₀ : ℝ := max (7 / 8 : ℝ) q₁
  have hqt₀_mem : qt₀ ∈ Ioo (3 / 4 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) hq₁⟩
  refine ⟨qt₀, hqt₀_mem, fun qt hqt χhat hprof ↦ ?_⟩
  have hqt34 : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hqt₀_mem.1.trans hqt.1, hqt.2⟩
  have hv_gt : max V₀ (1 + η / (ν - η)) < vMinus qt :=
    hq₁_prop qt (lt_of_le_of_lt (le_max_right _ _) hqt.1) hqt.2
  have hψm := psiMinus_mem_futureCone qt
  have hBdet : 0 < (B2 η μ ν (psiMinus qt)).det := hV₀ _ hψm <| by
    rw [velUV_psiMinus_snd, abs_of_pos (vMinus_pos hqt34)]; exact (le_max_left _ _).trans_lt hv_gt
  have hBunit : IsUnit (B2 η μ ν (psiMinus qt)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hBdet.ne'.isUnit
  have hs_neg : η * (velUV (psiMinus qt)).1 ^ 2 - ν * (velUV (psiMinus qt)).2 ^ 2 < 0 := by
    have hvsq_gt : η / (ν - η) < vMinus qt ^ 2 :=
      by nlinarith [(le_max_right V₀ _).trans_lt hv_gt, div_nonneg hη.le hsub_pos.le]
    have hmul_gt : η < vMinus qt ^ 2 * (ν - η) := (div_lt_iff₀ hsub_pos).mp hvsq_gt
    rw [show (velUV (psiMinus qt)).1 ^ 2 = 1 + (velUV (psiMinus qt)).2 ^ 2 by
      linarith [velUV_sq_sub hψm], velUV_psiMinus_snd]
    linarith [show vMinus qt ^ 2 * (ν - η) = ν * vMinus qt ^ 2 - η * vMinus qt ^ 2 by ring]
  obtain ⟨hMunit, hMinv⟩ := isUnit_and_inv_M4_embed hψm hBunit hs_neg.ne
  let ψm₀ : Fin 4 → ℝ := ![(psiMinus qt).1, (psiMinus qt).2, 0, 0]
  let ψp₀ : Fin 4 → ℝ := ![(psiPlus qt).1, (psiPlus qt).2, 0, 0]
  have hMinv_cont : ∀ i j : Fin 4, ContinuousAt (fun ψ ↦ (M4 η μ ν ψ)⁻¹ i j) ψm₀ := fun i j ↦
    (contDiffOn_matrix_inv (contDiffOn_M4_entry η μ ν) i j).continuousOn.continuousAt
      ((isOpen_domain4 η μ ν).mem_nhds ⟨embed_mem_stateCone4_iff.mpr hψm, hMunit⟩)
  have hf4' := hasFDerivAt_matrix_mulVec_eq_zero hMinv_cont
    (by ext α; simp) (hasFDerivAt_F4_embed hψm ψm₀)
  let cθ : ℝ := (4 / 3 : ℝ) * theta2 (psiMinus qt) ^ 5
  have hcθ : 0 < cθ := mul_pos (by norm_num) (pow_pos (theta2_pos hψm) 5)
  let P2 : Matrix (Fin 2) (Fin 2) ℝ := cθ • ((B2 η μ ν (psiMinus qt))⁻¹ * A2 (psiMinus qt))
  have hP2 : P2.IsHurwitzStable := (profileField2_hurwitz_of_det_pos hη hμ hν hqt34 hBdet).2.2.1
  let s_tr : ℝ := η * (velUV (psiMinus qt)).1 ^ 2 - ν * (velUV (psiMinus qt)).2 ^ 2
  let J4 : Matrix (Fin 4) (Fin 4) ℝ := blockDiag2 P2 ((cθ * (velUV (psiMinus qt)).2 * s_tr⁻¹) • 1)
  have hclm_eq : (LinearMap.toContinuousLinearMap (M4 η μ ν ψm₀)⁻¹.mulVecLin).comp
      (LinearMap.toContinuousLinearMap (blockDiag2 (cθ • (g2Mat * A2 (psiMinus qt)))
        ((cθ * (velUV (psiMinus qt)).2) • 1)).mulVecLin) =
      LinearMap.toContinuousLinearMap J4.mulVecLin := ContinuousLinearMap.ext fun v ↦ by
    change (M4 η μ ν ψm₀)⁻¹ *ᵥ (_ *ᵥ v) = J4 *ᵥ v; rw [Matrix.mulVec_mulVec]
    congr 1; rw [hMinv, blockDiag2_mul, Matrix.mul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc g2Mat g2Mat, g2Mat_mul_g2Mat, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_comm s_tr⁻¹]
  rw [hclm_eq] at hf4'
  have htr_neg : cθ * (velUV (psiMinus qt)).2 * s_tr⁻¹ < 0 := mul_neg_of_pos_of_neg
    (mul_pos hcθ (by rw [velUV_psiMinus_snd]; exact vMinus_pos hqt34)) (inv_lt_zero.mpr hs_neg)
  have hne4 : ψp₀ ≠ ψm₀ := fun heq ↦ psiMinus_ne_psiPlus hqt34 <| Prod.ext
    (by simpa [ψp₀, ψm₀] using (congrFun heq 0).symm)
    (by simpa [ψp₀, ψm₀] using (congrFun heq 1).symm)
  rw [isDissipationProfile4_def] at hprof
  rcases hprof with ⟨hcd, _, hode, hbot, htop⟩
  refine not_exists_heteroclinic_of_hurwitz_equilibrium_on (isOpen_domain4 η μ ν)
    (contDiffOn_profileField4 η μ ν ψm₀) ⟨embed_mem_stateCone4_iff.mpr hψm, hMunit⟩
    (profileField4_self η μ ν ψm₀) hf4' (isHurwitzStable_blockDiag2_smul_one hP2 htr_neg) hne4
    hcd.continuous (fun s hs ↦ ?_) hbot htop
  have hd : HasDerivAt χhat (fun γ ↦ deriv (fun t ↦ χhat t γ) s) s :=
    ((hasFDerivAt_pi.mpr fun γ ↦ (((contDiff_pi.mp hcd) γ).differentiable
      one_ne_zero).differentiableAt.hasDerivAt.hasFDerivAt).hasDerivAt).congr_deriv
        (funext fun γ ↦ by simp)
  have he1 : ![(0 : ℝ), 1, 0, 0] 0 = 0 ∧ ![(0 : ℝ), 1, 0, 0] 1 = 1 ∧
      ![(0 : ℝ), 1, 0, 0] 2 = 0 ∧ ![(0 : ℝ), 1, 0, 0] 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hM_ode : M4 η μ ν (χhat s) *ᵥ (fun γ ↦ deriv (fun t ↦ χhat t γ) s) = F4 ψm₀ (χhat s) := by
    ext α; have h := hode s α
    have hL : (∑ β, ∑ γ, ∑ δ, ![(0 : ℝ), 1, 0, 0] β * ![(0 : ℝ), 1, 0, 0] δ *
          B4 η μ ν (χhat s) α β γ δ * (g4 γ * deriv (fun t ↦ χhat t γ) s)) =
        (M4 η μ ν (χhat s) *ᵥ (fun γ ↦ deriv (fun t ↦ χhat t γ) s)) α := by
      simp only [M4_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, he1.1,
        he1.2.1, he1.2.2.1, he1.2.2.2, zero_mul, one_mul, zero_add, add_zero, mul_assoc]
    have hR : (∑ β, ![(0 : ℝ), 1, 0, 0] β * stressEnergy4 (χhat s) α β) -
          (∑ β, ![(0 : ℝ), 1, 0, 0] β * stressEnergy4 ψm₀ α β) = F4 ψm₀ (χhat s) α := by
      simp only [F4_apply, Fin.sum_univ_four, Fin.isValue, he1.1, he1.2.1, he1.2.2.1, he1.2.2.2,
        zero_mul, one_mul, zero_add, add_zero]
    rw [hL, hR] at h; exact h
  have hmul := congrArg ((M4 η μ ν (χhat s))⁻¹ *ᵥ ·) hM_ode
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hs.2),
    Matrix.one_mulVec] at hmul; rwa [hmul] at hd

private lemma isRankineHugoniot4_embed_psiMinus_psiPlus {qt : ℝ}
    (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    IsRankineHugoniot4 ![0, 1, 0, 0] ![(psiMinus qt).1, (psiMinus qt).2, 0, 0]
      ![(psiPlus qt).1, (psiPlus qt).2, 0, 0] := by
  rw [isRankineHugoniot4_def]
  refine ⟨embed_mem_stateCone4_iff.mpr (psiMinus_mem_futureCone qt),
    embed_mem_stateCone4_iff.mpr (psiPlus_mem_futureCone qt), fun heq ↦ psiMinus_ne_psiPlus hqt
      (Prod.ext (by simpa using congrFun heq 0) (by simpa using congrFun heq 1)), fun α ↦ ?_⟩
  have hfl : stressFlux2 (psiMinus qt) = stressFlux2 (psiPlus qt) :=
    (stressFlux2_psiMinus hqt).trans (stressFlux2_psiPlus hqt).symm
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, zero_mul, zero_add, one_mul]
  fin_cases α <;> simp [stressEnergy4_embed_0_1, stressEnergy4_embed_1_1,
    stressEnergy4_embed_2_1, stressEnergy4_embed_3_1, hfl]

private lemma isLaxShock4_embed_psiMinus_psiPlus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    IsLaxShock4 ![0, 1, 0, 0] ![(psiMinus qt).1, (psiMinus qt).2, 0, 0]
      ![(psiPlus qt).1, (psiPlus qt).2, 0, 0] :=
  isLaxShock4_def _ _ _ ▸ ⟨1, 1, psiMinus qt, psiPlus qt, isOrthochronousLorentz4_one, one_pos,
    fun β ↦ by fin_cases β <;> simp [Matrix.one_apply], (Matrix.one_mulVec _).symm,
    (Matrix.one_mulVec _).symm, isRightMovingLaxShock2_psiMinus_psiPlus hqt⟩

/-- **3+1D Theorem 1(ii) (repaired)**: under `0 < η` and repaired strict causality
`IsStrictlyCausal η μ ν`, every 3+1D Lax shock `(ξ, ψ_-, ψ_+)` whose invariant velocity jump
`shockVelocityJumpSq ψ_- ψ_+` exceeds a threshold `S₀ > 0` admits no 3+1D dissipation profile, and
in particular there exist 3+1D Rankine–Hugoniot Lax shocks admitting no dissipation profile. -/
theorem theorem1_part_ii_4_repaired {η μ ν : ℝ} (hη : 0 < η) (hsc : IsStrictlyCausal η μ ν) :
    (∃ S₀ > 0, ∀ {ξ ψm ψp : Fin 4 → ℝ}, IsLaxShock4 ξ ψm ψp →
      S₀ < shockVelocityJumpSq ψm ψp →
      ∀ ψhat : ℝ → Fin 4 → ℝ, ¬ IsDissipationProfile4 η μ ν ξ ψm ψp ψhat) ∧
    (∃ ξ ψm ψp : Fin 4 → ℝ, IsRankineHugoniot4 ξ ψm ψp ∧ IsLaxShock4 ξ ψm ψp ∧
      ∀ ψhat : ℝ → Fin 4 → ℝ, ¬ IsDissipationProfile4 η μ ν ξ ψm ψp ψhat) := by
  obtain ⟨qt₀, hqt₀, hnon⟩ := exists_qt₀_no_profile4_embed hη hsc
  refine ⟨⟨max 1 ((Real.sqrt (1 - qt₀))⁻¹ - 2), lt_of_lt_of_le one_pos (le_max_left _ _),
      fun {ξ ψm ψp} hshock hS ψhat hprof ↦ ?_⟩, ?_⟩
  · obtain ⟨qt, hqt, χhat, hjump, hχ⟩ := isDissipationProfile4_pullback hshock hprof
    exact hnon qt ⟨qt_gt_of_jump_gt hqt₀.2 hqt.2 (hjump ▸ hS), hqt.2⟩ χhat hχ
  · let qt : ℝ := (qt₀ + 1) / 2
    have hqt_mem : qt ∈ Ioo qt₀ 1 :=
      ⟨by dsimp [qt]; linarith [hqt₀.2], by dsimp [qt]; linarith [hqt₀.2]⟩
    have hqt34 : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hqt₀.1.trans hqt_mem.1, hqt_mem.2⟩
    exact ⟨![0, 1, 0, 0], ![(psiMinus qt).1, (psiMinus qt).2, 0, 0],
      ![(psiPlus qt).1, (psiPlus qt).2, 0, 0],
      isRankineHugoniot4_embed_psiMinus_psiPlus hqt34,
      isLaxShock4_embed_psiMinus_psiPlus hqt34, hnon qt hqt_mem⟩

end NonExistence4D

end Papers.arxiv_2103_16661
