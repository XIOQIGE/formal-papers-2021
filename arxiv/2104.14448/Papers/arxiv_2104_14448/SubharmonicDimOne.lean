module

/- Source paper attribution (adapted work):
   Adapted from: Tobias Harz, "On smoothing of plurisubharmonic functions on
   unbounded domains", arXiv:2104.14448, https://arxiv.org/abs/2104.14448
   (DOI: https://doi.org/10.1090/proc/16237). Copyright (c) Tobias Harz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties (Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# One-Dimensional Subharmonic Obstruction Lemma

This module formalizes Lemma 1 (``) and the accompanying open-disc
observation from Section 3 of Tobias Harz, "On smoothing of plurisubharmonic functions on
unbounded domains" (`arXiv:2104.14448`).

For a sequence of angles `θ : ℕ → ℝ` and the points
`a j = (1 + (j + 1)⁻¹) * exp (I * θ j)` approaching the unit circle from outside:

1. **Continuous subharmonic construction with open-disc plateaus**
   (`Papers.arxiv_2104_14448.exists_continuous_subharmonic_eq_one_on_discs`): there exist a
   continuous entire subharmonic function `u : ℂ → ℝ` and radii `ρ : ℕ → ℝ` in `(0, 1)` such that
   `u z = ‖z‖ ^ 2` on `closedBall 0 1`, `0 ≤ u z ≤ ‖z‖ ^ 2` on `ℂ`, each closed disc
   `closedBall (a j) (ρ j)` is disjoint from `closedBall 0 1`, and `u` is identically `1` on every
   open disc `ball (a j) (ρ j)`.
2. **`C¹` subharmonic rigidity**
   (`Papers.arxiv_2104_14448.eq_one_on_closedBall_of_contDiffOn_one_subharmonic`): when
   `Set.range θ` is dense in `[0, 2π]`, any `C¹` subharmonic function `v : ℂ → ℝ` on an open
   neighborhood `U` of `closedBall 0 1` satisfying `v (a j) = 1` whenever `a j ∈ U` must be
   identically `1` on `closedBall 0 1`.
3. **Combined one-dimensional lemma** (`Papers.arxiv_2104_14448.lemma_shdimension1`): packages
   both parts in the form of Lemma 1 (``).

## Main declarations

* `Papers.arxiv_2104_14448.exists_continuous_subharmonic_eq_one_on_discs`: continuous entire
  subharmonic function agreeing with `‖z‖ ^ 2` on the closed unit disc and equal to `1` on open
  discs around each `a j`.
* `Papers.arxiv_2104_14448.eq_one_on_closedBall_of_contDiffOn_one_subharmonic`: `C¹` subharmonic
  rigidity on the closed unit disc via the strong maximum principle and planar Hopf lemma.
* `Papers.arxiv_2104_14448.lemma_shdimension1`: combined statement of Lemma 1
  (``).

## Source correspondence

In `main.tex` (Section 3, lines 312–351):

* `` part (1) and the open-disc remark (line 351):
  `Papers.arxiv_2104_14448.exists_continuous_subharmonic_eq_one_on_discs`.
* `` part (2):
  `Papers.arxiv_2104_14448.eq_one_on_closedBall_of_contDiffOn_one_subharmonic`.
* ``: `Papers.arxiv_2104_14448.lemma_shdimension1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14448

open Complex Filter Metric Set
open scoped ContDiff ENNReal Topology

/-! ### Centers and pairwise disjoint radii -/

section DisjointDiscs

private noncomputable def seqPt (θ : ℕ → ℝ) (j : ℕ) : ℂ :=
  ((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))

private noncomputable def discRad (j : ℕ) : ℝ :=
  (3 * ((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹

private lemma norm_seqPt (θ : ℕ → ℝ) (j : ℕ) :
    ‖seqPt θ j‖ = 1 + ((j : ℝ) + 1)⁻¹ := by
  rw [seqPt, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    Complex.norm_of_nonneg (by positivity)]

private lemma norm_seqPt_sub_exp (θ : ℕ → ℝ) (j : ℕ) :
    ‖seqPt θ j - Complex.exp (Complex.I * (θ j : ℂ))‖ = ((j : ℝ) + 1)⁻¹ := by
  have heq : seqPt θ j - Complex.exp (Complex.I * (θ j : ℂ)) =
      ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) := by
    dsimp only [seqPt]; push_cast; ring
  rw [heq, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    Complex.norm_of_nonneg (by positivity)]

private lemma discRad_pos (j : ℕ) : 0 < discRad j := by unfold discRad; positivity

private lemma discRad_lt_one (j : ℕ) : discRad j < 1 := by
  unfold discRad; rw [inv_lt_one_iff₀]; right; nlinarith [Nat.cast_nonneg (α := ℝ) j]

private lemma discRad_lt_inv_succ (j : ℕ) : discRad j < ((j : ℝ) + 1)⁻¹ := by
  unfold discRad; exact inv_strictAnti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])

private lemma one_lt_norm_of_mem_closedBall_seqPt (θ : ℕ → ℝ) (j : ℕ) {z : ℂ}
    (hz : z ∈ closedBall (seqPt θ j) (discRad j)) : 1 < ‖z‖ := by
  have hdist : ‖seqPt θ j - z‖ ≤ discRad j := by simpa [mem_closedBall, dist_eq_norm'] using hz
  have htri : ‖seqPt θ j‖ - ‖z‖ ≤ ‖seqPt θ j - z‖ := norm_sub_norm_le _ _
  rw [norm_seqPt] at htri
  linarith [discRad_lt_inv_succ j]

private lemma disjoint_closedBall_seqPt_unit (θ : ℕ → ℝ) (j : ℕ) :
    Disjoint (closedBall (seqPt θ j) (discRad j)) (closedBall (0 : ℂ) 1) :=
  Set.disjoint_left.2 fun _ hz hunit ↦ by
    linarith [one_lt_norm_of_mem_closedBall_seqPt θ j hz, mem_closedBall_zero_iff.1 hunit]

private lemma disjoint_closedBall_seqPt_of_lt (θ : ℕ → ℝ) {j k : ℕ} (hjk : j < k) :
    Disjoint (closedBall (seqPt θ j) (discRad j)) (closedBall (seqPt θ k) (discRad k)) := by
  rw [Set.disjoint_left]; intro z hzj hzk
  have hjk_r : (j : ℝ) + 2 ≤ (k : ℝ) + 1 := by exact_mod_cast (show j + 2 ≤ k + 1 by omega)
  have hpos1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ ((j : ℝ) + 2)⁻¹ := inv_anti₀ hpos2 hjk_r
  have hrad_lt : discRad k < discRad j := by
    unfold discRad; exact inv_strictAnti₀ (by positivity) (by nlinarith)
  have hgap : 3 * discRad j ≤ ‖seqPt θ j‖ - ‖seqPt θ k‖ := by
    rw [norm_seqPt, norm_seqPt]
    have hdiff : ((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹ = 3 * discRad j := by
      unfold discRad; field_simp [hpos1.ne', hpos2.ne']; ring
    linarith
  have htri : ‖seqPt θ j‖ - ‖seqPt θ k‖ ≤ dist (seqPt θ j) (seqPt θ k) := by
    rw [dist_eq_norm]; exact norm_sub_norm_le _ _
  have hdist : dist (seqPt θ j) (seqPt θ k) ≤ discRad j + discRad k :=
    (dist_triangle (seqPt θ j) z (seqPt θ k)).trans
      (add_le_add (by simpa [mem_closedBall, dist_comm] using hzj)
        (by simpa [mem_closedBall] using hzk))
  linarith [discRad_pos j]

private lemma pairwise_disjoint_closedBall_seqPt (θ : ℕ → ℝ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (closedBall (seqPt θ j) (discRad j)) (closedBall (seqPt θ k) (discRad k)) :=
  hjk.lt_or_gt.elim (disjoint_closedBall_seqPt_of_lt θ)
    fun h ↦ (disjoint_closedBall_seqPt_of_lt θ h).symm

end DisjointDiscs

/-! ### Local subharmonic logarithmic dip on a single disc -/

section LocalDip

private noncomputable def radialBump (w : ℂ) : ℝ :=
  Real.smoothTransition ((1 / 4 - ‖w‖ ^ 2) / (3 / 16))

private lemma contDiff_radialBump {n : ℕ∞} : ContDiff ℝ n radialBump :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℂ)).div_const _)

private lemma radialBump_nonneg (w : ℂ) : 0 ≤ radialBump w :=
  Real.smoothTransition.nonneg _

private lemma radialBump_eq_one {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) : radialBump w = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])

private lemma radialBump_eq_zero {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) : radialBump w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

private lemma isPlurisubharmonicOn_norm_sq {U : Set ℂ} (hU : IsOpen U) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) U :=
  (isPlurisubharmonicOn_norm_rpow hU differentiableOn_id two_pos).congr fun z _ ↦ by simp

private lemma contDiffAt_log_norm_sub {c z : ℂ} (hz : z ≠ c) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w - c‖) z := by
  have heq : (fun w : ℂ ↦ Real.log ‖w - c‖) = fun w ↦ (2 : ℝ)⁻¹ * Real.log (‖w - c‖ ^ 2) :=
    funext fun w ↦ by rw [Real.log_pow]; ring
  rw [heq]
  have hsq_ne : ‖z - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
  have hsq_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w - c‖ ^ 2) z :=
    ((contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  exact contDiffAt_const.mul (hsq_c2.log hsq_ne)

private lemma scaledBump_eq_one {c : ℂ} {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ closedBall c (R / 4)) : radialBump ((R⁻¹ : ℝ) • (z - c)) = 1 := by
  apply radialBump_eq_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_iff₀ hR]
  have hle : ‖z - c‖ ≤ R / 4 := by simpa [mem_closedBall, dist_eq_norm] using hz
  linarith

private lemma scaledBump_eq_zero {c : ℂ} {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∉ ball c (R / 2)) : radialBump ((R⁻¹ : ℝ) • (z - c)) = 0 := by
  apply radialBump_eq_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), le_inv_mul_iff₀ hR]
  have hge : R / 2 ≤ ‖z - c‖ := not_lt.1 (by simpa [mem_ball, dist_eq_norm] using hz)
  linarith

private lemma exists_eps_psh_log_cutoff (c : ℂ) {R : ℝ} (hR_pos : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧
      IsPlurisubharmonicOn (fun z : ℂ ↦
        ((‖z‖ ^ 2 : ℝ) : EReal) +
          ((ε * radialBump ((R⁻¹ : ℝ) • (z - c)) : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal ‖z - c‖)) univ := by
  let ψ : ℂ → ℝ := fun z ↦ radialBump ((R⁻¹ : ℝ) • (z - c))
  have hψ_sm : ContDiff ℝ 2 ψ :=
    (contDiff_radialBump (n := 2)).comp ((contDiff_id.sub contDiff_const).const_smul R⁻¹)
  let h : ℂ → ℝ := fun z ↦ ψ z * Real.log ‖z - c‖
  have hh_c2_at : ∀ z : ℂ, z ≠ c → ContDiffAt ℝ 2 h z := fun z hz ↦
    hψ_sm.contDiffAt.mul (contDiffAt_log_norm_sub hz)
  have hh_d2_cont : ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ h) z) {z : ℂ | z ≠ c} :=
    ((show ContDiffOn ℝ 2 h {z : ℂ | z ≠ c} from fun z hz ↦
      (hh_c2_at z hz).contDiffWithinAt).fderiv_of_isOpen isOpen_ne (by norm_num)
    ).continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  have hφ_cont : ContinuousOn (fun z ↦ (TauCeti.leviForm h z 1 1).re) {z : ℂ | z ≠ c} := by
    simp_rw [TauCeti.re_leviForm_apply]
    exact (((hh_d2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hh_d2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const)).div_const 4
  let K : Set ℂ := closedBall c R \ ball c (R / 8)
  have hK_cpt : IsCompact K := (isCompact_closedBall c R).diff isOpen_ball
  have hK_sub : K ⊆ {z : ℂ | z ≠ c} := fun z ⟨_, hnot⟩ heq ↦ by
    subst heq; exact hnot (mem_ball_self (by positivity : 0 < R / 8))
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn (hφ_cont.mono hK_sub)
  let M₀ : ℝ := max M 0
  let ε : ℝ := (M₀ + 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  let f : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2 + ε * h z
  have hf_c2_out : ContDiffOn ℝ 2 f (closedBall c (R / 8))ᶜ := fun z hz ↦ by
    have hne : z ≠ c := fun heq ↦ by
      subst heq; exact hz (mem_closedBall_self (by positivity : 0 ≤ R / 8))
    exact (((contDiff_norm_sq ℂ).contDiffAt).add
      (contDiffAt_const.mul (hh_c2_at z hne))).contDiffWithinAt
  have hf_levi_out : ∀ z ∈ (closedBall c (R / 8))ᶜ, ∀ v : ℂ,
      0 ≤ (TauCeti.leviForm f z v v).re := by
    intro z hz v
    by_cases hzR : z ∈ closedBall c R
    · have hzK : z ∈ K := ⟨hzR, fun hmem ↦ hz (ball_subset_closedBall hmem)⟩
      have hf_add : f = (fun w : ℂ ↦ ‖w‖ ^ 2) + ε • h := rfl
      have hsq_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℂ).contDiffAt
      have heh_c2 : ContDiffAt ℝ 2 (ε • h) z := (hh_c2_at z (hK_sub hzK)).const_smul ε
      have hre_eq : (TauCeti.leviForm f z v v).re =
          ‖v‖ ^ 2 + ε * (TauCeti.leviForm h z v v).re := by
        have hlevi : TauCeti.leviForm f z v v =
            ((‖v‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * TauCeti.leviForm h z v v := by
          rw [hf_add, TauCeti.leviForm_add hsq_c2 heh_c2, TauCeti.leviForm_smul,
            TauCeti.leviForm_norm_sq]
          simp [inner_self_eq_norm_sq_to_K, ← ofReal_pow]
        rw [hlevi, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have hscale : (TauCeti.leviForm h z v v).re =
          ‖v‖ ^ 2 * (TauCeti.leviForm h z 1 1).re := by
        have h1 : TauCeti.leviForm h z (v • (1 : ℂ)) (v • (1 : ℂ)) =
            ((‖v‖ ^ 2 : ℝ) : ℂ) * TauCeti.leviForm h z 1 1 := by
          rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            Complex.mul_conj', ← ofReal_pow]
        have h2 : TauCeti.leviForm h z v v = ((‖v‖ ^ 2 : ℝ) : ℂ) * TauCeti.leviForm h z 1 1 := by
          simpa only [smul_eq_mul, mul_one] using h1
        rw [h2, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have hneg : -M₀ ≤ (TauCeti.leviForm h z 1 1).re := by
        have hbd : |(TauCeti.leviForm h z 1 1).re| ≤ M₀ :=
          ((Real.norm_eq_abs _).symm.trans_le (hM z hzK)).trans (le_max_left M 0)
        linarith [(abs_le.1 hbd).1]
      have hεM : ε * M₀ < 1 := by
        dsimp only [ε]; rw [inv_mul_lt_iff₀ (by positivity)]; linarith [le_max_right M 0]
      rw [hre_eq, hscale]
      have hfactor : 0 ≤ 1 + ε * (TauCeti.leviForm h z 1 1).re := by nlinarith
      nlinarith [sq_nonneg ‖v‖]
    · have hz_half : z ∈ (closedBall c (R / 2))ᶜ := fun hmem ↦
        hzR (closedBall_subset_closedBall (by linarith) hmem)
      have hev : f =ᶠ[𝓝 z] fun w : ℂ ↦ ‖w‖ ^ 2 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_half] with w hw
        dsimp only [f, h, ψ]
        rw [scaledBump_eq_zero hR_pos fun hb ↦ hw (ball_subset_closedBall hb)]
        ring
      rw [TauCeti.leviForm_congr_of_eventuallyEq hev, TauCeti.leviForm_norm_sq]
      simp [inner_self_eq_norm_sq_to_K, ← ofReal_pow]
  refine ⟨ε, hε_pos, isPlurisubharmonicOn_of_locally isOpen_univ fun z _ ↦ ?_⟩
  by_cases hz4 : z ∈ ball c (R / 4)
  · refine ⟨ball c (R / 4), isOpen_ball, hz4, subset_univ _, ?_⟩
    have h1 := isPlurisubharmonicOn_norm_sq (U := ball c (R / 4)) isOpen_ball
    have h2 := (isPlurisubharmonicOn_log_ofReal_norm (U := ball c (R / 4)) isOpen_ball
      (differentiable_id.sub_const c).differentiableOn).const_mul hε_pos.le
    exact (h1.add h2).congr fun w hw ↦ by
      simp only [Pi.add_apply, id_eq, scaledBump_eq_one hR_pos (ball_subset_closedBall hw), mul_one]
  · have hz8 : z ∈ (closedBall c (R / 8))ᶜ := fun hmem ↦
      hz4 (closedBall_subset_ball (by linarith) hmem)
    refine ⟨(closedBall c (R / 8))ᶜ, isClosed_closedBall.isOpen_compl, hz8, subset_univ _, ?_⟩
    have hf_psh := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg
      isClosed_closedBall.isOpen_compl hf_c2_out).2 hf_levi_out
    exact hf_psh.congr fun w hw ↦ by
      have hne : w ≠ c := fun heq ↦ by
        subst heq; exact hw (mem_closedBall_self (by positivity : 0 ≤ R / 8))
      have hpos : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      dsimp only [f, h, ψ]; ring

private lemma exists_local_psh_dip {c : ℂ} {R : ℝ}
    (hR_pos : 0 < R) (hR_lt : R < 1) (hnorm : ∀ z ∈ closedBall c R, 1 < ‖z‖) :
    ∃ (p : ℂ → ℝ) (ρ : ℝ),
      Continuous p ∧
      IsPlurisubharmonicOn (fun z ↦ (p z : EReal)) univ ∧
      (∀ z : ℂ, p z ≤ ‖z‖ ^ 2) ∧
      (∀ z : ℂ, z ∉ closedBall c (R / 2) → p z = ‖z‖ ^ 2) ∧
      (∀ z ∈ ball c R, 1 ≤ p z) ∧
      0 < ρ ∧ ρ < R ∧
      ∀ z ∈ ball c ρ, p z = 1 := by
  classical
  obtain ⟨ε, hε_pos, hg_psh⟩ := exists_eps_psh_log_cutoff c hR_pos
  let ψ : ℂ → ℝ := fun z ↦ radialBump ((R⁻¹ : ℝ) • (z - c))
  let f : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2 + ε * (ψ z * Real.log ‖z - c‖)
  let g : ℂ → EReal := fun z ↦
    ((‖z‖ ^ 2 : ℝ) : EReal) +
      ((ε * ψ z : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖z - c‖)
  have hg_eq_f : ∀ z : ℂ, z ≠ c → g z = (f z : EReal) := fun z hz ↦ by
    have hpos : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    dsimp only [g, f]
    rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1; ring
  have hg_c : g c = ⊥ := by
    have hψc : ψ c = 1 := scaledBump_eq_one hR_pos (mem_closedBall_self (by positivity))
    simp only [g, sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.log_zero, hψc, mul_one,
      EReal.coe_mul_bot_of_pos hε_pos, EReal.add_bot]
  let p : ℂ → ℝ := fun z ↦ if z ∈ ball c R then (max (g z) (1 : EReal)).toReal else ‖z‖ ^ 2
  have hp_coe_ball : ∀ z ∈ ball c R, (p z : EReal) = max (g z) (1 : EReal) := fun z hz ↦ by
    dsimp only [p]; rw [ite_eq_left hz]
    exact EReal.coe_toReal
      (max_lt_iff.2 ⟨hg_psh.lt_top (mem_univ z), EReal.coe_lt_top 1⟩).ne
      ((EReal.bot_lt_coe (1 : ℝ)).trans_le (le_max_right _ _)).ne'
  have hp_out : ∀ z : ℂ, z ∉ closedBall c (R / 2) → p z = ‖z‖ ^ 2 := fun z hz ↦ by
    dsimp only [p]; split_ifs with hzR
    · have hne : z ≠ c := fun heq ↦ by
        subst heq; exact hz (mem_closedBall_self (by positivity : 0 ≤ R / 2))
      have hgz : g z = ((‖z‖ ^ 2 : ℝ) : EReal) := by
        rw [hg_eq_f z hne, EReal.coe_eq_coe_iff]
        dsimp only [f, ψ]
        rw [scaledBump_eq_zero hR_pos fun hb ↦ hz (ball_subset_closedBall hb)]
        ring
      have h1_lt : (1 : ℝ) < ‖z‖ ^ 2 := by
        have hz1 := hnorm z (ball_subset_closedBall hzR); nlinarith
      rw [hgz, ← EReal.coe_one, max_eq_left (EReal.coe_le_coe_iff.2 h1_lt.le), EReal.toReal_coe]
    · rfl
  let ρ : ℝ := min (R / 4) (Real.exp (-((‖c‖ + R) ^ 2 / ε)))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (Real.exp_pos _)
  have hρ_lt : ρ < R := (min_le_left _ _).trans_lt (by linarith)
  have hp_eq1 : ∀ z ∈ ball c ρ, p z = 1 := fun z hz ↦ by
    have hz_dist : ‖z - c‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz
    have hz4 : z ∈ closedBall c (R / 4) := by
      rw [mem_closedBall, dist_eq_norm]; exact hz_dist.le.trans (min_le_left _ _)
    have hzR : z ∈ ball c R := by rw [mem_ball, dist_eq_norm]; exact hz_dist.trans hρ_lt
    have hgz_le : g z ≤ (1 : EReal) := by
      by_cases hzc : z = c
      · rw [hzc, hg_c]; exact bot_le
      · rw [hg_eq_f z hzc, ← EReal.coe_one, EReal.coe_le_coe_iff]
        have hpos : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
        have hlog_lt : Real.log ‖z - c‖ < -((‖c‖ + R) ^ 2 / ε) :=
          (Real.log_lt_iff_lt_exp hpos).2 (hz_dist.trans_le (min_le_right _ _))
        have hmul_lt : ε * Real.log ‖z - c‖ < -(‖c‖ + R) ^ 2 := by
          have h1 := mul_lt_mul_of_pos_left hlog_lt hε_pos
          have h2 : ε * -((‖c‖ + R) ^ 2 / ε) = -(‖c‖ + R) ^ 2 := by field_simp [hε_pos.ne']
          linarith
        have hnorm_z : ‖z‖ ≤ ‖c‖ + R := by
          linarith [norm_le_insert' z c, hz_dist.trans hρ_lt]
        have hsq_le : ‖z‖ ^ 2 ≤ (‖c‖ + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hnorm_z 2
        dsimp only [f, ψ]; rw [scaledBump_eq_one hR_pos hz4, one_mul]; linarith
    dsimp only [p]; rw [ite_eq_left hzR, max_eq_right hgz_le]; rfl
  have hp_cont : Continuous p := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hzρ : z ∈ ball c ρ
    · exact continuousAt_const.congr
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hzρ) fun w hw ↦ (hp_eq1 w hw).symm)
    · by_cases hzR : z ∈ ball c R
      · have hne : z ≠ c := fun heq ↦ by subst heq; exact hzρ (mem_ball_self hρ_pos)
        have hev : (fun w : ℂ ↦ max (f w) 1) =ᶠ[𝓝 z] p := by
          filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨hzR, hne⟩] with w ⟨hwR, hwne⟩
          dsimp only [p]; rw [ite_eq_left hwR, hg_eq_f w hwne, ← EReal.coe_one]
          rcases le_total (f w) 1 with hle | hle
          · rw [max_eq_right hle, max_eq_right (EReal.coe_le_coe_iff.2 hle), EReal.toReal_coe]
          · rw [max_eq_left hle, max_eq_left (EReal.coe_le_coe_iff.2 hle), EReal.toReal_coe]
        have hψ_cont : Continuous ψ :=
          (contDiff_radialBump (n := 0)).continuous.comp (by fun_prop)
        have hf_cont_z : ContinuousAt f z :=
          ((by fun_prop : Continuous fun w : ℂ ↦ ‖w‖ ^ 2).continuousAt).add
            (continuousAt_const.mul
              (hψ_cont.continuousAt.mul (contDiffAt_log_norm_sub hne).continuousAt))
        exact ContinuousAt.congr (hf_cont_z.max continuousAt_const) hev
      · have hz_out : z ∈ (closedBall c (R / 2))ᶜ := fun hmem ↦
          hzR (closedBall_subset_ball (by linarith) hmem)
        have hev : (fun w : ℂ ↦ ‖w‖ ^ 2) =ᶠ[𝓝 z] p := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_out] with w hw
          exact (hp_out w hw).symm
        exact ((by fun_prop : Continuous fun w : ℂ ↦ ‖w‖ ^ 2).continuousAt).congr hev
  have hp_psh : IsPlurisubharmonicOn (fun z ↦ (p z : EReal)) univ := by
    refine isPlurisubharmonicOn_of_locally isOpen_univ fun z _ ↦ ?_
    by_cases hzR : z ∈ ball c R
    · refine ⟨ball c R, isOpen_ball, hzR, subset_univ _, ?_⟩
      exact ((hg_psh.mono (subset_univ _)).max (isPlurisubharmonicOn_coe_const 1 _)).congr
        fun w hw ↦ (hp_coe_ball w hw).symm
    · have hz_out : z ∈ (closedBall c (R / 2))ᶜ := fun hmem ↦
        hzR (closedBall_subset_ball (by linarith) hmem)
      refine ⟨(closedBall c (R / 2))ᶜ, isClosed_closedBall.isOpen_compl, hz_out, subset_univ _, ?_⟩
      exact (isPlurisubharmonicOn_norm_sq isClosed_closedBall.isOpen_compl).congr fun w hw ↦ by
        rw [hp_out w hw]
  have hp_le : ∀ z : ℂ, p z ≤ ‖z‖ ^ 2 := fun z ↦ by
    by_cases hzR : z ∈ ball c R
    · rw [← EReal.coe_le_coe_iff, hp_coe_ball z hzR]
      refine max_le ?_ (by
        rw [← EReal.coe_one, EReal.coe_le_coe_iff]
        have hz1 := hnorm z (ball_subset_closedBall hzR); nlinarith)
      by_cases hzc : z = c
      · rw [hzc, hg_c]; exact bot_le
      · rw [hg_eq_f z hzc, EReal.coe_le_coe_iff]
        have hpos : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
        have hlt1 : ‖z - c‖ < 1 :=
          (by simpa [mem_ball, dist_eq_norm] using hzR : ‖z - c‖ < R).trans hR_lt
        have hterm : ε * (ψ z * Real.log ‖z - c‖) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hε_pos.le
            (mul_nonpos_of_nonneg_of_nonpos (radialBump_nonneg _) (Real.log_neg hpos hlt1).le)
        dsimp only [f]; linarith
    · rw [hp_out z (fun hmem ↦ hzR (closedBall_subset_ball (by linarith) hmem))]
  exact ⟨p, ρ, hp_cont, hp_psh, hp_le, hp_out,
    fun z hz ↦ EReal.coe_le_coe_iff.1 ((hp_coe_ball z hz).symm ▸ le_max_right _ _),
    hρ_pos, hρ_lt, hp_eq1⟩

end LocalDip

/-! ### Part (1): continuous subharmonic function with open-disc plateaus -/

section ContinuousSubharmonic

private lemma continuous_disjoint_dip_limit {θ : ℕ → ℝ} {p : ℕ → ℂ → ℝ} {u : ℂ → ℝ}
    {uSeq : ℕ → ℂ → ℝ}
    (huSeq_cont : ∀ m, Continuous (uSeq m))
    (huSeq_in : ∀ {m k : ℕ}, k < m → ∀ {z : ℂ},
      z ∈ ball (seqPt θ k) (discRad k) → uSeq m z = p k z)
    (huSeq_out : ∀ {m : ℕ} {z : ℂ},
      (∀ j < m, z ∉ closedBall (seqPt θ j) (discRad j / 2)) → uSeq m z = ‖z‖ ^ 2)
    (hu_in : ∀ {k : ℕ} {z : ℂ}, z ∈ ball (seqPt θ k) (discRad k) → u z = p k z)
    (hu_out : ∀ {z : ℂ}, (∀ j : ℕ, z ∉ ball (seqPt θ j) (discRad j)) → u z = ‖z‖ ^ 2)
    (hp_ge1 : ∀ j, ∀ z ∈ ball (seqPt θ j) (discRad j), 1 ≤ p j z)
    (hu_cb : ∀ z ∈ closedBall (0 : ℂ) 1, u z = ‖z‖ ^ 2)
    (hu_le : ∀ z : ℂ, u z ≤ ‖z‖ ^ 2) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy ‖z‖ 1 with hz_lt | hz_eq | hz_gt
  · have hev : (fun w : ℂ ↦ ‖w‖ ^ 2) =ᶠ[𝓝 z] u := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz_lt)] with w hw
      exact (hu_cb w (ball_subset_closedBall hw)).symm
    exact ((by fun_prop : Continuous fun w : ℂ ↦ ‖w‖ ^ 2).continuousAt).congr hev
  · have huz : u z = 1 := by
      rw [hu_cb z (mem_closedBall_zero_iff.2 hz_eq.le), hz_eq, one_pow]
    have hlo : ∀ w : ℂ, min 1 (‖w‖ ^ 2) ≤ u w := fun w ↦ by
      by_cases hex : ∃ k : ℕ, w ∈ ball (seqPt θ k) (discRad k)
      · obtain ⟨k, hwk⟩ := hex
        rw [hu_in hwk]
        exact (min_le_left _ _).trans (hp_ge1 k w hwk)
      · push Not at hex
        rw [hu_out hex]
        exact min_le_right _ _
    have hhi : ∀ w : ℂ, u w ≤ max 1 (‖w‖ ^ 2) := fun w ↦ (hu_le w).trans (le_max_right _ _)
    have ht_lo : Tendsto (fun w : ℂ ↦ min 1 (‖w‖ ^ 2)) (𝓝 z) (𝓝 (u z)) := by
      have hc : Continuous fun w : ℂ ↦ min (1 : ℝ) (‖w‖ ^ 2) :=
        continuous_const.min (by fun_prop)
      simpa [huz, hz_eq] using (hc.continuousAt (x := z)).tendsto
    have ht_hi : Tendsto (fun w : ℂ ↦ max 1 (‖w‖ ^ 2)) (𝓝 z) (𝓝 (u z)) := by
      have hc : Continuous fun w : ℂ ↦ max (1 : ℝ) (‖w‖ ^ 2) :=
        continuous_const.max (by fun_prop)
      simpa [huz, hz_eq] using (hc.continuousAt (x := z)).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_lo ht_hi hlo hhi
  · let δ : ℝ := (‖z‖ - 1) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.2 hz_gt)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ_pos)
    have hev : uSeq N =ᶠ[𝓝 z] u := by
      filter_upwards [ball_mem_nhds z hδ_pos] with w hw
      have hw_norm : 1 + δ < ‖w‖ := by
        have htri : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
        have hdist : ‖z - w‖ < δ := by simpa [mem_ball, dist_eq_norm'] using hw
        dsimp only [δ] at hdist ⊢
        linarith
      have hnot_ge : ∀ j ≥ N, w ∉ ball (seqPt θ j) (discRad j) := fun j hj hmem ↦ by
        have hj_le : ((j : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)
        have hinv_lt : ((j : ℝ) + 1)⁻¹ < δ / 2 :=
          hj_le.trans_lt (by simpa [one_div] using hN)
        have htri : ‖w‖ ≤ ‖seqPt θ j‖ + ‖w - seqPt θ j‖ := norm_le_insert' w (seqPt θ j)
        have hdist : ‖w - seqPt θ j‖ < discRad j := by simpa [mem_ball, dist_eq_norm] using hmem
        rw [norm_seqPt] at htri
        linarith [discRad_lt_inv_succ j]
      by_cases hex : ∃ k : ℕ, w ∈ ball (seqPt θ k) (discRad k)
      · obtain ⟨k, hwk⟩ := hex
        have hkm : k < N := by
          by_contra hge
          exact hnot_ge k (not_lt.1 hge) hwk
        rw [huSeq_in hkm hwk, hu_in hwk]
      · push Not at hex
        rw [hu_out hex, huSeq_out]
        intro j _ hmem
        exact hex j (closedBall_subset_ball (half_lt_self (discRad_pos j)) hmem)
    exact (huSeq_cont N).continuousAt.congr hev

/-- **One-dimensional continuous subharmonic construction with open-disc plateaus.** For any
sequence of angles `θ : ℕ → ℝ`, setting `a j = (1 + (j + 1)⁻¹) * exp (I * θ j)`, there exist a
continuous subharmonic function `u : ℂ → ℝ` on `ℂ` and radii `ρ : ℕ → ℝ` in `(0, 1)` such that
`u z = ‖z‖ ^ 2` on `closedBall 0 1`, `0 ≤ u z ≤ ‖z‖ ^ 2` everywhere on `ℂ`, each closed disc
`closedBall (a j) (ρ j)` is disjoint from `closedBall 0 1`, and `u` is identically `1` on every
open disc `ball (a j) (ρ j)`. -/
theorem exists_continuous_subharmonic_eq_one_on_discs {θ : ℕ → ℝ} :
    ∃ (u : ℂ → ℝ) (ρ : ℕ → ℝ),
      Continuous u ∧
      IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, u z = ‖z‖ ^ 2) ∧
      (∀ z : ℂ, 0 ≤ u z ∧ u z ≤ ‖z‖ ^ 2) ∧
      (∀ j : ℕ, 0 < ρ j ∧ ρ j < 1 ∧
        Disjoint
          (closedBall (((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)))
            (ρ j))
          (closedBall (0 : ℂ) 1) ∧
        ∀ z ∈ ball (((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)))
          (ρ j), u z = 1) := by
  classical
  choose p ρ hp_cont hp_psh hp_le hp_out hp_ge1 hρ_pos hρ_lt hρ_eq1 using fun j ↦
    exists_local_psh_dip (discRad_pos j) (discRad_lt_one j)
      (fun _ hz ↦ one_lt_norm_of_mem_closedBall_seqPt θ j hz)
  have hdisj_ball : ∀ {j k : ℕ}, j ≠ k →
      Disjoint (ball (seqPt θ j) (discRad j)) (ball (seqPt θ k) (discRad k)) :=
    fun hjk ↦ (pairwise_disjoint_closedBall_seqPt θ hjk).mono
      ball_subset_closedBall ball_subset_closedBall
  have hp_out_ball : ∀ j z, z ∉ ball (seqPt θ j) (discRad j) → p j z = ‖z‖ ^ 2 :=
    fun j z hz ↦ hp_out j z fun hmem ↦
      hz (closedBall_subset_ball (half_lt_self (discRad_pos j)) hmem)
  let uSeq : ℕ → ℂ → ℝ := fun m z ↦
    ‖z‖ ^ 2 + ∑ j ∈ Finset.range m, (p j z - ‖z‖ ^ 2)
  have huSeq_cont : ∀ m, Continuous (uSeq m) := by
    intro m
    induction m with
    | zero => simpa [uSeq] using (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2)
    | succ m ih =>
      have hstep : uSeq (m + 1) = fun z ↦ uSeq m z + (p m z - ‖z‖ ^ 2) := by
        funext z; dsimp only [uSeq]; rw [Finset.sum_range_succ]; ring
      rw [hstep]
      exact ih.add ((hp_cont m).sub (by fun_prop))
  have huSeq_in : ∀ {m k : ℕ}, k < m → ∀ {z : ℂ},
      z ∈ ball (seqPt θ k) (discRad k) → uSeq m z = p k z := fun {_ _} hkm {_} hz ↦ by
    dsimp only [uSeq]; rw [Finset.sum_eq_single _
      (fun j _ hjk ↦ by rw [hp_out_ball j _ (Set.disjoint_left.1 (hdisj_ball hjk.symm) hz),
        sub_self])
      (fun hk ↦ absurd (Finset.mem_range.2 hkm) hk)]; ring
  have huSeq_out : ∀ {m : ℕ} {z : ℂ},
      (∀ j < m, z ∉ closedBall (seqPt θ j) (discRad j / 2)) → uSeq m z = ‖z‖ ^ 2 := fun hz ↦ by
    dsimp only [uSeq]
    rw [Finset.sum_eq_zero fun j hj ↦ by rw [hp_out j _ (hz j (Finset.mem_range.1 hj)), sub_self]]
    ring
  have huSeq_psh : ∀ m, IsPlurisubharmonicOn (fun z ↦ (uSeq m z : EReal)) univ := fun m ↦ by
    refine isPlurisubharmonicOn_of_locally isOpen_univ fun z _ ↦ ?_
    by_cases hex : ∃ k < m, z ∈ ball (seqPt θ k) (discRad k)
    · obtain ⟨k, hkm, hzk⟩ := hex
      exact ⟨ball (seqPt θ k) (discRad k), isOpen_ball, hzk, subset_univ _,
        ((hp_psh k).mono (subset_univ _)).congr fun w hw ↦ by rw [huSeq_in hkm hw]⟩
    · push Not at hex
      let W : Set ℂ := (⋃ j ∈ Finset.range m, closedBall (seqPt θ j) (discRad j / 2))ᶜ
      have hW_open : IsOpen W :=
        ((Finset.finite_toSet (Finset.range m)).isClosed_biUnion fun _ _ ↦
          isClosed_closedBall).isOpen_compl
      have hzW : z ∈ W := by
        simp only [W, mem_compl_iff, mem_iUnion, exists_prop, Finset.mem_range, not_exists, not_and]
        exact fun j hjm hmem ↦
          hex j hjm (closedBall_subset_ball (half_lt_self (discRad_pos j)) hmem)
      exact ⟨W, hW_open, hzW, subset_univ _, (isPlurisubharmonicOn_norm_sq hW_open).congr
        fun w hw ↦ by
          rw [huSeq_out fun j hjm hmem ↦ hw (mem_biUnion (Finset.mem_range.2 hjm) hmem)]⟩
  let u : ℂ → ℝ := fun z ↦
    if h : ∃ j : ℕ, z ∈ ball (seqPt θ j) (discRad j) then p (Classical.choose h) z else ‖z‖ ^ 2
  have hu_in : ∀ {k : ℕ} {z : ℂ}, z ∈ ball (seqPt θ k) (discRad k) → u z = p k z := by
    intro k z hzk
    have hex : ∃ j : ℕ, z ∈ ball (seqPt θ j) (discRad j) := ⟨k, hzk⟩
    dsimp only [u]; rw [dite_eq_left hex]
    by_cases heq : Classical.choose hex = k
    · rw [heq]
    · exact absurd hzk (Set.disjoint_left.1 (hdisj_ball heq) (Classical.choose_spec hex))
  have hu_out : ∀ {z : ℂ}, (∀ j : ℕ, z ∉ ball (seqPt θ j) (discRad j)) → u z = ‖z‖ ^ 2 := by
    intro z hz; dsimp only [u]; rw [dite_eq_right (by push Not; exact hz)]
  have hu_eq_iInf : ∀ z : ℂ, (⨅ m : ℕ, (uSeq m z : EReal)) = (u z : EReal) := fun z ↦ by
    by_cases hex : ∃ k : ℕ, z ∈ ball (seqPt θ k) (discRad k)
    · obtain ⟨k, hzk⟩ := hex
      refine le_antisymm ((iInf_le (fun m ↦ (uSeq m z : EReal)) (k + 1)).trans_eq
        (by rw [huSeq_in (Nat.lt_succ_self k) hzk, hu_in hzk])) (le_iInf fun m ↦ ?_)
      rw [EReal.coe_le_coe_iff, hu_in hzk]
      by_cases hkm : k < m
      · rw [huSeq_in hkm hzk]
      · rw [huSeq_out fun j hjm hmem ↦ Set.disjoint_left.1 (hdisj_ball (show j ≠ k by omega))
          (closedBall_subset_ball (half_lt_self (discRad_pos j)) hmem) hzk]
        exact hp_le k z
    · push Not at hex
      refine le_antisymm ((iInf_le (fun m ↦ (uSeq m z : EReal)) 0).trans_eq
        (by rw [hu_out hex]; simp [uSeq])) (le_iInf fun m ↦ ?_)
      rw [EReal.coe_le_coe_iff, hu_out hex, huSeq_out fun j _ hmem ↦
        hex j (closedBall_subset_ball (half_lt_self (discRad_pos j)) hmem)]
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ :=
    (isPlurisubharmonicOn_iInf_of_antitone huSeq_psh fun m z _ ↦ EReal.coe_le_coe_iff.2 (by
      dsimp only [uSeq]; rw [Finset.sum_range_succ]; linarith [hp_le m z])).congr
      fun z _ ↦ hu_eq_iInf z
  have hu_cb : ∀ z ∈ closedBall (0 : ℂ) 1, u z = ‖z‖ ^ 2 := fun z hz ↦
    hu_out fun j hmem ↦ Set.disjoint_left.1 (disjoint_closedBall_seqPt_unit θ j)
      (ball_subset_closedBall hmem) hz
  have hu_bounds : ∀ z : ℂ, 0 ≤ u z ∧ u z ≤ ‖z‖ ^ 2 := fun z ↦ by
    by_cases hex : ∃ k : ℕ, z ∈ ball (seqPt θ k) (discRad k)
    · obtain ⟨k, hzk⟩ := hex
      rw [hu_in hzk]; exact ⟨zero_le_one.trans (hp_ge1 k z hzk), hp_le k z⟩
    · push Not at hex
      rw [hu_out hex]; exact ⟨sq_nonneg _, le_rfl⟩
  have hu_cont : Continuous u :=
    continuous_disjoint_dip_limit huSeq_cont huSeq_in huSeq_out hu_in hu_out hp_ge1 hu_cb
      (fun z ↦ (hu_bounds z).2)
  refine ⟨u, ρ, hu_cont, hu_psh, hu_cb, hu_bounds, fun j ↦
    ⟨hρ_pos j, (hρ_lt j).trans (discRad_lt_one j),
      (disjoint_closedBall_seqPt_unit θ j).mono_left (closedBall_subset_closedBall (hρ_lt j).le),
      fun z hz ↦ by rw [hu_in (ball_subset_ball (hρ_lt j).le hz)]; exact hρ_eq1 j z hz⟩⟩

end ContinuousSubharmonic

/-! ### Part (2): `C¹` subharmonic rigidity and combined Lemma 1 -/

section SmoothRigidity

private lemma sphere_subset_closure_tail_seqPt {θ : ℕ → ℝ}
    (hθ_dense : Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ)) (N : ℕ) :
    sphere (0 : ℂ) 1 ⊆ closure {z : ℂ | ∃ j : ℕ, N ≤ j ∧ z = seqPt θ j} := by
  intro z hz
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  obtain ⟨φ, hφ_mem, hφ_eq⟩ :
      ∃ φ ∈ Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (φ : ℂ)) = z := by
    have harg := arg_mem_Ioc z
    by_cases hnonneg : 0 ≤ arg z
    · refine ⟨arg z, ⟨hnonneg, by linarith [harg.2, Real.pi_pos]⟩, ?_⟩
      simpa [mul_comm, hz_norm] using norm_mul_exp_arg_mul_I z
    · push Not at hnonneg
      refine ⟨arg z + 2 * Real.pi, ⟨by linarith [harg.1, Real.pi_pos], by linarith⟩, ?_⟩
      have hexp : Complex.exp (Complex.I * ((arg z + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp ((arg z : ℂ) * Complex.I) := by
        push_cast
        rw [mul_add, exp_add, show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by
          ring, exp_two_pi_mul_I, mul_one, mul_comm]
      rw [hexp]; simpa [hz_norm] using norm_mul_exp_arg_mul_I z
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) := by fun_prop
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (half_pos hε)
  let N' : ℕ := max N N₀
  let a₀ : ℝ := max 0 (φ - η)
  let b₀ : ℝ := min (2 * Real.pi) (φ + η)
  have hab : a₀ < b₀ := by
    dsimp only [a₀, b₀]
    exact max_lt (lt_min Real.two_pi_pos (by linarith [hφ_mem.1]))
      (lt_min (by linarith [hφ_mem.2]) (by linarith))
  let F : Set ℝ := (Finset.image θ (Finset.range N') : Set ℝ)
  let W : Set ℝ := Ioo a₀ b₀ \ F
  have hW_open : IsOpen W := isOpen_Ioo.sdiff (Finset.finite_toSet _).isClosed
  obtain ⟨x, hxW⟩ := ((Set.Ioo_infinite hab).sdiff (Finset.finite_toSet _)).nonempty
  have hx_icc : x ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨(le_max_left 0 (φ - η)).trans hxW.1.1.le, hxW.1.2.le.trans (min_le_left _ _)⟩
  obtain ⟨y, hyW, j, rfl⟩ := mem_closure_iff.1 (hθ_dense hx_icc) W hW_open hxW
  have hj_ge' : N' ≤ j := by
    by_contra hlt
    exact hyW.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (not_le.1 hlt), rfl⟩))
  refine ⟨seqPt θ j, ⟨j, (le_max_left N N₀).trans hj_ge', rfl⟩, ?_⟩
  have hθ_dist : dist (θ j) φ < η := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right 0 (φ - η)).trans_lt hyW.1.1],
      by linarith [hyW.1.2.trans_le (min_le_right _ _)]⟩
  have hexp_dist : ‖Complex.exp (Complex.I * (θ j : ℂ)) - z‖ < ε / 2 := by
    rw [← hφ_eq, ← dist_eq_norm]; exact hη hθ_dist
  have hrad_lt : ((j : ℝ) + 1)⁻¹ < ε / 2 := by
    have hle : ((j : ℝ) + 1)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.succ_le_succ ((le_max_right N N₀).trans hj_ge'))
    exact hle.trans_lt (by simpa [one_div] using hN₀)
  rw [dist_comm, dist_eq_norm]
  calc ‖seqPt θ j - z‖
      = ‖(seqPt θ j - Complex.exp (Complex.I * (θ j : ℂ))) +
          (Complex.exp (Complex.I * (θ j : ℂ)) - z)‖ := by ring_nf
    _ ≤ ‖seqPt θ j - Complex.exp (Complex.I * (θ j : ℂ))‖ +
          ‖Complex.exp (Complex.I * (θ j : ℂ)) - z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by rw [norm_seqPt_sub_exp]; linarith
    _ = ε := add_halves ε

/-- **`C¹` subharmonic rigidity on the closed unit disc.** Let `θ : ℕ → ℝ` have range dense in
`[0, 2π]` and set `a j = (1 + (j + 1)⁻¹) * exp (I * θ j)`. If `v : ℂ → ℝ` is `C¹` and
subharmonic on an open neighborhood `U` of `closedBall 0 1` and satisfies `v (a j) = 1` whenever
`a j ∈ U`, then `v z = 1` for every `z ∈ closedBall 0 1`. -/
theorem eq_one_on_closedBall_of_contDiffOn_one_subharmonic {θ : ℕ → ℝ}
    (hθ_dense : Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ))
    {U : Set ℂ} (hU : IsOpen U) (hcb : closedBall (0 : ℂ) 1 ⊆ U)
    {v : ℂ → ℝ} (hv_c1 : ContDiffOn ℝ 1 v U)
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) U)
    (hv_pts : ∀ j : ℕ,
      ((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) ∈ U →
      v (((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) = 1) :
    ∀ z ∈ closedBall (0 : ℂ) 1, v z = 1 := by
  obtain ⟨δ_U, hδ_U_pos, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU hcb
  have hmem_U : ∀ j : ℕ, ((j : ℝ) + 1)⁻¹ < δ_U → seqPt θ j ∈ U := fun j hj ↦ by
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨Complex.exp (Complex.I * (θ j : ℂ)),
      by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal], ?_⟩
    rw [dist_eq_norm, norm_seqPt_sub_exp]
    exact hj
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_U_pos
  have hv_tail : ∀ j : ℕ, N ≤ j → v (seqPt θ j) = 1 := fun j hj ↦ by
    have hle : ((j : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)
    exact hv_pts j (hmem_U j (hle.trans_lt (by simpa [one_div] using hN)))
  have hv_sph : ∀ z ∈ sphere (0 : ℂ) 1, v z = 1 := fun z hz ↦ by
    let S : Set ℂ := {w : ℂ | ∃ j : ℕ, N ≤ j ∧ w = seqPt θ j}
    have : (𝓝[S] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (sphere_subset_closure_tail_seqPt hθ_dense N hz)
    have hv_at : ContinuousAt v z :=
      hv_c1.continuousOn.continuousAt (hU.mem_nhds (hcb (sphere_subset_closedBall hz)))
    have ht1 : Tendsto v (𝓝[S] z) (𝓝 (v z)) := hv_at.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto v (𝓝[S] z) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w ⟨j, hj, hw⟩ ↦ by
        rw [hw, hv_tail j hj])
    exact tendsto_nhds_unique ht1 ht2
  have hv_psh_ball : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) (ball 0 1) :=
    hv_psh.mono (ball_subset_closedBall.trans hcb)
  have hv_le_one : ∀ z ∈ closedBall (0 : ℂ) 1, v z ≤ 1 := by
    have hv_usc : UpperSemicontinuousOn (fun z ↦ (v z : EReal)) (closedBall 0 1) :=
      ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
        (hv_c1.continuousOn.mono hcb)).upperSemicontinuousOn
    obtain ⟨z₀, hz₀_fr, hz₀_max⟩ :=
      (hv_psh.mono (interior_subset.trans hcb)).exists_mem_frontier_forall_le
        (isCompact_closedBall (0 : ℂ) 1) (nonempty_closedBall.2 zero_le_one) hv_usc
    intro z hz
    have hle := EReal.coe_le_coe_iff.1 (hz₀_max z hz)
    rwa [hv_sph z₀ (frontier_closedBall_subset_sphere hz₀_fr)] at hle
  have hv_ball : ∀ z ∈ ball (0 : ℂ) 1, v z = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨z₀, hz₀_b, hz₀_ne⟩ := hnot
    have hz₀_lt : v z₀ < 1 := lt_of_le_of_ne (hv_le_one z₀ (ball_subset_closedBall hz₀_b)) hz₀_ne
    have hv_lt : ∀ z ∈ ball (0 : ℂ) 1, v z < 1 := fun z hz ↦ by
      by_contra hge
      push Not at hge
      have hvz : v z = 1 := le_antisymm (hv_le_one z (ball_subset_closedBall hz)) hge
      have hconn : IsConnected (ball (0 : ℂ) 1) :=
        ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
      have heq := hv_psh_ball.eq_of_le_of_isConnected isOpen_ball hconn hz
        (fun w hw ↦ EReal.coe_le_coe_iff.2
          ((hv_le_one w (ball_subset_closedBall hw)).trans_eq hvz.symm)) z₀ hz₀_b
      exact hz₀_lt.ne ((EReal.coe_eq_coe_iff.1 heq).trans hvz)
    obtain ⟨δ, hδ_pos, houter⟩ :=
      hv_psh_ball.exists_gt_on_outer_annulus_of_contDiffOn_one hU hcb hv_c1 hv_sph hv_lt
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min hδ_pos hδ_U_pos)
    have hj' : ((j : ℝ) + 1)⁻¹ < min δ δ_U := by simpa [one_div] using hj
    have hgt : 1 < v (seqPt θ j) := houter (seqPt θ j)
      (by rw [norm_seqPt]; linarith [inv_pos.2 (by positivity : (0 : ℝ) < (j : ℝ) + 1)])
      (by rw [norm_seqPt]; linarith [hj'.trans_le (min_le_left _ _)])
    have heq : v (seqPt θ j) = 1 := hv_pts j (hmem_U j (hj'.trans_le (min_le_right _ _)))
    linarith
  intro z hz
  rw [← ball_union_sphere] at hz
  exact hz.elim (hv_ball z) (hv_sph z)

/-- **Lemma 1 (one-dimensional subharmonic obstruction).** Let `θ : ℕ → ℝ` have range dense in
`[0, 2π]` and set `a j = (1 + (j + 1)⁻¹) * exp (I * θ j)`. Then:
1. There exists a continuous entire subharmonic function `u : ℂ → ℝ` with `u (a j) = 1` for all
   `j : ℕ` and `u z = ‖z‖ ^ 2` on `closedBall 0 1`.
2. Every `C¹` subharmonic function `v : ℂ → ℝ` on an open neighborhood `U` of `closedBall 0 1`
   satisfying `v (a j) = 1` whenever `a j ∈ U` is identically `1` on `closedBall 0 1`. -/
theorem lemma_shdimension1 {θ : ℕ → ℝ}
    (hθ_dense : Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ)) :
    (∃ u : ℂ → ℝ,
      Continuous u ∧
      IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ ∧
      (∀ j : ℕ,
        u (((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) = 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, u z = ‖z‖ ^ 2)) ∧
    (∀ (U : Set ℂ) (v : ℂ → ℝ),
      IsOpen U → closedBall (0 : ℂ) 1 ⊆ U → ContDiffOn ℝ 1 v U →
      IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) U →
      (∀ j : ℕ,
        ((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) ∈ U →
        v (((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) = 1) →
      ∀ z ∈ closedBall (0 : ℂ) 1, v z = 1) := by
  refine ⟨?_, fun U v hU hcb hv_c1 hv_psh hv_pts ↦
    eq_one_on_closedBall_of_contDiffOn_one_subharmonic hθ_dense hU hcb hv_c1 hv_psh hv_pts⟩
  obtain ⟨u, ρ, hu_cont, hu_psh, hu_cb, _, hdiscs⟩ :=
    exists_continuous_subharmonic_eq_one_on_discs (θ := θ)
  exact ⟨u, hu_cont, hu_psh, fun j ↦ (hdiscs j).2.2.2 _ (mem_ball_self (hdiscs j).1), hu_cb⟩

end SmoothRigidity

end Papers.arxiv_2104_14448
