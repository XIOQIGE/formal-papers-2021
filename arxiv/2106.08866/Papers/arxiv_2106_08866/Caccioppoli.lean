module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii V. Kurta, "A Liouville comparison
   principle for solutions of semilinear elliptic second-order partial differential
   inequalities", arXiv:2106.08866 (v1), https://arxiv.org/abs/2106.08866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08866.CaccioppoliBase

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Caccioppoli-Type Energy and Capacity Inequalities

This module derives all exported Caccioppoli-type energy, Lebesgue, two-scale, and measure
capacity estimates of `arXiv:2106.08866v1` from `lipschitz_caccioppoli_step`.

## Main declarations

* `Papers.arxiv_2106_08866.caccioppoli_q_gt_zero`: Caccioppoli estimates `(30)` and
  `(31)` for `q > 0`.
* `Papers.arxiv_2106_08866.caccioppoli_q_gt_one`: Caccioppoli estimates `(45)` and
  `(46)` for `q > 1`.
* `Papers.arxiv_2106_08866.caccioppoli_two_scale`: two-scale Caccioppoli estimates
  `(60)` and `(61)` for `q > 1`.
* `Papers.arxiv_2106_08866.caccioppoli_q_eq_one_measure`,
  `Papers.arxiv_2106_08866.caccioppoli_q_eq_one_measure_of_ae_lt`: measure estimates
  `(70)`--`(72)` for `q = 1`.
* `Papers.arxiv_2106_08866.caccioppoli_q_eq_one_sublinear`: sublinear `q = 1` estimate for
  `0 < \nu < 1` and `p = 2 / \nu`.

## Source correspondence

* `main.tex` (`arXiv:2106.08866v1`), Section 3 (Proofs of
  Theorems 1, 3, 5, 7, and 8).
-/

public section
noncomputable section
open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder NNReal Topology
namespace Papers.arxiv_2106_08866

private abbrev B0 {n : ℕ} (r : ℝ) : Set (E n) := ball (0 : E n) r
private abbrev C0 {n : ℕ} (r : ℝ) : Set (E n) := closedBall (0 : E n) r
private abbrev Ann {n : ℕ} (r R : ℝ) : Set (E n) := ball (0 : E n) R \ ball (0 : E n) r
private abbrev eS (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
private abbrev wgf := @weightedGradFun
private abbrev srp := @signedRpow
private abbrev rC := @Real.continuous_rpow_const
private abbrev r0 := @Real.rpow_nonneg
private abbrev nA := @Real.norm_of_nonneg
private abbrev eF := @Eventually.of_forall
private abbrev aW := @aestronglyMeasurable_weightedGradFun
private abbrev tC := @tendsto_const_nhds
private abbrev rM := @Real.rpow_mul
private abbrev m0 := @mul_nonneg
private abbrev mV {n : ℕ} (S : Set (E n)) : Measure (E n) := volume.restrict S
private abbrev rZ := @Real.rpow_zero
private abbrev rO := @Real.rpow_one
private abbrev rT := @Real.rpow_two
private abbrev asm := @AEStronglyMeasurable
private abbrev cA := @IsCapAdmissible
private abbrev mrr := @mul_le_mul_of_nonneg_right
private abbrev mrl := @mul_le_mul_of_nonneg_left
private abbrev rpLE := @Real.rpow_le_rpow
private abbrev rpNP := @Real.rpow_le_rpow_of_nonpos
private abbrev tId := @tendsto_integral_of_dominated_convergence
private abbrev rnA := @Real.norm_eq_abs
private abbrev rmR := @Real.mul_rpow
private abbrev rzR := @Real.zero_rpow
private abbrev iCa := @integral_congr_ae
private abbrev eSi {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j (1 : ℝ)
private abbrev cAM := @Continuous.comp_aestronglyMeasurable
private abbrev rLE1 := @Real.rpow_le_one
private abbrev rA := @Real.rpow_add
private abbrev inLe := @abs_real_inner_le_norm
private abbrev wgd := @wLqLocWeightedGrad
private abbrev wed := @wLqLocEnergyDensity
private abbrev wedD := @wLqLocEnergyDensity_def
private abbrev wed0 := @wLqLocEnergyDensity_nonneg
private abbrev asmW := @aestronglyMeasurable_wLqLocWeightedGrad
private abbrev Wpos {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q) (x : E n) : ℝ :=
  max (u x - v x) 0
private abbrev asm_wLq := @aestronglyMeasurable_wLqLoc
private abbrev asm_Wpos := @aestronglyMeasurable_posDiff
private abbrev asm_ps := @aestronglyMeasurable_posDiff_add_rpow
private abbrev asm_sr := @aestronglyMeasurable_signedRpow_sub
private abbrev holder_pair := @holder_pair_le
private abbrev int_wed_ps := @integrableOn_energyDensity_mul_shift
private abbrev int_srp_ps := @integrableOn_signedRpow_sub_mul_shift
private abbrev cap_cont := @continuous_of_isCapAdmissible_concentric
private abbrev wgf_zero_ae_compl_ann := @weightedGradFun_zero_ae_compl_annulus
private abbrev int_Wpos_rpow := @integrableOn_posDiff_rpow
private abbrev int_mul_cap := @integrable_mul_cap_rpow
private abbrev sBmc := @setIntegral_ball_le_mul_cap
private abbrev setInt_ann_eq_int := @setIntegral_annulus_eq_integral

private theorem rCt {s x : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ ↦ t ^ s) (𝓝 x) (𝓝 (x ^ s)) :=
  (rC hs).continuousAt.tendsto

private theorem eP (m : ℕ) : 0 < eS m := by positivity

private theorem eT : Tendsto eS atTop (𝓝 0) :=
  tC.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tC)

private theorem aM {n : ℕ} (r R : ℝ) : MeasurableSet (Ann (n := n) r R) :=
  measurableSet_ball.diff measurableSet_ball

private theorem cp0 {n : ℕ} {D G : Set (E n)} {φ : E n → ℝ} (hφ : cA D G φ) (x : E n)
    (s : ℝ) : 0 ≤ (φ x) ^ s :=
  r0 (hφ.nonneg x) _

private theorem nr0 {E F : Type*} [NormedAddCommGroup F] (f : E → F) (p : ℝ) (x : E) :
    0 ≤ ‖f x‖ ^ p :=
  r0 (norm_nonneg _) _

private theorem iR0 {n : ℕ} (f : E n → E n) (p : ℝ) : 0 ≤ ∫ x, ‖f x‖ ^ p :=
  integral_nonneg (nr0 f p)

private theorem bNN {n : ℕ} {f : E n → ℝ} {r : ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ ∫ x in B0 r, f x :=
  setIntegral_nonneg measurableSet_ball fun x _ ↦ h x

private theorem aNN {n : ℕ} {f : E n → ℝ} {r R : ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ ∫ x in Ann r R, f x :=
  setIntegral_nonneg (aM r R) fun x _ ↦ h x

section
variable {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ} {ha : IsNonnegEllipticCoeff a} {q : ℝ}

private theorem wp0 (u v : WLqLoc a ha q) (x : E n) (α : ℝ) : 0 ≤ (Wpos u v x) ^ α :=
  r0 (le_max_right _ _) _

private theorem ps_pos (u v : WLqLoc a ha q) {ε : ℝ} (hε : 0 < ε) (x : E n) :
    0 < Wpos u v x + ε := by linarith [le_max_right (u x - v x) 0]

private theorem ps0 (u v : WLqLoc a ha q) {ε : ℝ} (hε : 0 < ε) (x : E n) (α : ℝ) :
    0 ≤ (Wpos u v x + ε) ^ α := r0 (ps_pos u v hε x).le _

private theorem ps_rpow_le (u v : WLqLoc a ha q) {ε α : ℝ} (hε : 0 < ε) (hα : α ≤ 0) (x : E n) :
    (Wpos u v x + ε) ^ α ≤ ε ^ α := rpNP hε (by linarith [le_max_right (u x - v x) 0]) hα

private theorem int_ps_pos (u v : WLqLoc a ha q) {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α)
    (hαq : α ≤ max 1 q) (r : ℝ) :
    IntegrableOn (fun x ↦ (Wpos u v x + ε) ^ α) (B0 r) volume := by
  have hfin : Fact (volume (B0 r : Set (E n)) < ⊤) := ⟨measure_ball_lt_top⟩
  refine (((int_Wpos_rpow u v hα0 hαq r).add (integrable_const (ε ^ α))).const_mul (2 ^ α)).mono'
    (asm_ps u v ε α).restrict (eF fun x ↦ ?_); rw [nA (ps0 u v hε x _), Pi.add_apply]
  refine (rpLE (ps_pos u v hε x).le (show Wpos u v x + ε ≤ 2 * max (Wpos u v x) ε by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)) hα0).trans ?_
  rw [rmR zero_le_two (le_max_of_le_right hε.le)]; refine mrl ?_ (by positivity)
  rcases le_total (Wpos u v x) ε with hle | hle
  · rw [max_eq_right hle]; exact le_add_of_nonneg_left (wp0 u v x α)
  · rw [max_eq_left hle]; exact le_add_of_nonneg_right (r0 hε.le α)

private theorem int_Wpos_ps_cap (u v : WLqLoc a ha q) {α ν ε s r R : ℝ} (hα0 : 0 ≤ α)
    (hαq : α ≤ max 1 q) (hε : 0 < ε) (hν : ν ≤ 0) (hs : 0 < s)
    {φ : E n → ℝ} (hφ : cA (C0 r) (B0 R)ᶜ φ) :
    Integrable (fun x ↦ (Wpos u v x) ^ α * (Wpos u v x + ε) ^ ν * (φ x) ^ s) volume :=
  int_mul_cap hs hφ (((int_Wpos_rpow u v hα0 hαq R).const_mul (ε ^ ν)).mono'
    ((cAM (rC hα0) (asm_Wpos u v)).mul (asm_ps u v ε ν)).restrict (eF fun x ↦ by
    rw [norm_mul, nA (wp0 u v x _), nA (ps0 u v hε x _), mul_comm]
    exact mrr (ps_rpow_le u v hε hν x) (wp0 u v x _)))

private theorem int_ann_wgf_ps (ha : IsNonnegEllipticCoeff a) (u v : WLqLoc a ha q)
    {ε α s r R : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hαq : α ≤ max 1 q) (hs : 0 ≤ s) {φ : E n → ℝ}
    (hφ : cA (C0 r) (B0 R)ᶜ φ) : IntegrableOn
      (fun x ↦ ‖wgf a φ x‖ ^ 2 * (Wpos u v x + ε) ^ α * (φ x) ^ s) (Ann r R) volume := by
  obtain ⟨_, Cg, _, _, _, _, _, _, hbound_seq, hgrad_ae⟩ := mollify_concentric_props ha hφ
  refine (((int_ps_pos u v hε hα0 hαq R).mono_set sdiff_subset).const_mul (Cg ^ 2)).mono'
    ((((aW ha φ).norm.pow 2).mul (asm_ps u v ε α)).mul ((rC hs).comp (cap_cont
      hφ)).aestronglyMeasurable).restrict (ae_restrict_of_ae (hgrad_ae.mono fun x hx ↦
      le_of_tendsto hx.norm (eF fun m ↦ hbound_seq m x)) |>.mono fun x hb ↦ by
      rw [nA (m0 (m0 (sq_nonneg _) (ps0 u v hε x _)) (cp0 hφ x _)), mul_assoc]
      exact (mrl (mul_le_of_le_one_right (ps0 u v hε x _)
        (rLE1 (hφ.nonneg x) (hφ.le_one x) hs)) (sq_nonneg _)).trans
        ((mrr (pow_le_pow_left₀ (norm_nonneg _) hb 2) (ps0 u v hε x _)).trans_eq (by ring)))

private theorem lipschitz_young_step (ha : IsNonnegEllipticCoeff a) {q : ℝ} (hq : 0 < q)
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v) (huv : (v : E n → ℝ) ≤ᵐ[volume] u)
    {ν s ε r R : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hs : 2 ≤ s) (hε : 0 < ε) (hr : 0 < r)
    (hrR : r < R) {φ : E n → ℝ} (hφ : cA (C0 r) (B0 R)ᶜ φ) :
    (ν / 2) * (∫ x, wed (u - v) x * (Wpos u v x + ε) ^ (-ν - 1) * (φ x) ^ s) +
      (∫ x, (srp q (u x) - srp q (v x)) * (Wpos u v x + ε) ^ (-ν) * (φ x) ^ s) ≤
      (s ^ 2 / (2 * ν)) * ∫ x in Ann r R,
        ‖wgf a φ x‖ ^ 2 * (Wpos u v x + ε) ^ (1 - ν) * (φ x) ^ (s - 2) := by
  have hint_E := int_mul_cap (by linarith : 0 < s) hφ (int_wed_ps u v hε (α := -ν - 1)
    (by linarith) R)
  have hB0 : ∀ᵐ x ∂volume, x ∉ Ann r R →
      ‖wgf a φ x‖ ^ 2 * (Wpos u v x + ε) ^ (1 - ν) * (φ x) ^ (s - 2) = 0 :=
    (wgf_zero_ae_compl_ann a hr hrR hφ).mono fun x hx hn ↦ by simp [hx hn]
  have hint_B := ((integrable_indicator_iff (aM r R)).2 (int_ann_wgf_ps ha u v hε (α := 1 - ν)
    (s := s - 2) (by linarith) (by linarith [le_max_left (1 : ℝ) q]) (by linarith) hφ)).congr
    (hB0.mono fun x hx ↦ by
      by_cases hm : x ∈ Ann r R
      · exact indicator_of_mem hm _
      · exact (indicator_of_notMem hm _).trans (hx hm).symm)
  have hint_dom := (hint_E.const_mul (ν / 2)).add (hint_B.const_mul (s ^ 2 / (2 * ν)))
  have hpt (x : E n) : |s * (⟪wgd (u - v) x, wgf a φ x⟫_ℝ * (Wpos u v x + ε) ^ (-ν) *
      (φ x) ^ (s - 1))| ≤ (ν / 2) * (wed (u - v) x * (Wpos u v x + ε) ^ (-ν - 1) * (φ x) ^ s) +
      (s ^ 2 / (2 * ν)) * (‖wgf a φ x‖ ^ 2 * (Wpos u v x + ε) ^ (1 - ν) * (φ x) ^ (s - 2)) := by
    have hwp := ps_pos u v hε x; rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s), abs_mul,
      abs_mul, abs_of_nonneg (r0 hwp.le _), abs_of_nonneg (cp0 hφ x _)]
    refine (mrl (mrr (mrr (inLe _ _) (r0 hwp.le _)) (cp0 hφ x _)) (by linarith)).trans ?_
    let X := ‖wgd (u - v) x‖ * (Wpos u v x + ε) ^ ((-ν - 1) / 2) * (φ x) ^ (s / 2)
    let Y := ‖wgf a φ x‖ * (Wpos u v x + ε) ^ ((1 - ν) / 2) * (φ x) ^ ((s - 2) / 2)
    have hX2 : X ^ 2 = wed (u - v) x * (Wpos u v x + ε) ^ (-ν - 1) * (φ x) ^ s := by
      dsimp only [X, wed]; rw [wedD, mul_pow, mul_pow, ← Real.rpow_natCast ((_ + ε) ^ _),
        ← rM hwp.le, ← Real.rpow_natCast (φ x ^ _), ← rM (hφ.nonneg x)]; norm_num
    have hY2 : Y ^ 2 = ‖wgf a φ x‖ ^ 2 * (Wpos u v x + ε) ^ (1 - ν) * (φ x) ^ (s - 2) := by
      dsimp only [Y]; rw [mul_pow, mul_pow, ← Real.rpow_natCast ((_ + ε) ^ _), ← rM hwp.le,
        ← Real.rpow_natCast (φ x ^ _), ← rM (hφ.nonneg x)]; norm_num
    have h2 : φ x ^ (s / 2) * φ x ^ ((s - 2) / 2) = φ x ^ (s - 1) := by
      rcases eq_or_lt_of_le (hφ.nonneg x) with hp | hp
      · rw [← hp, rzR (by linarith), zero_mul, rzR (by linarith)]
      · rw [← rA hp]; congr 1; ring
    have hXY : X * Y =
        ‖wgd (u - v) x‖ * ‖wgf a φ x‖ * (Wpos u v x + ε) ^ (-ν) * φ x ^ (s - 1) := by
      calc X * Y = (‖wgd (u - v) x‖ * ‖wgf a φ x‖) * ((Wpos u v x + ε) ^ ((-ν - 1) / 2) *
            (Wpos u v x + ε) ^ ((1 - ν) / 2)) * (φ x ^ (s / 2) * φ x ^ ((s - 2) / 2)) := by
              dsimp only [X, Y]; ring
        _ = _ := by rw [← rA hwp, show (-ν - 1) / 2 + (1 - ν) / 2 = -ν by ring, h2]
    have hv2 := half_pos hν; have hsq := sq_nonneg
      (Real.sqrt (ν / 2) * X - (s / (2 * Real.sqrt (ν / 2))) * Y)
    have hid : (Real.sqrt (ν / 2) * X - (s / (2 * Real.sqrt (ν / 2))) * Y) ^ 2 =
        (ν / 2) * X ^ 2 - s * (X * Y) + (s ^ 2 / (2 * ν)) * Y ^ 2 := by
      field_simp [(Real.sqrt_pos.2 hv2).ne', hν.ne']; rw [Real.sq_sqrt hv2.le]; ring
    rw [hid, hX2, hY2, hXY] at hsq; linarith
  have hint_rhs := hint_dom.mono' (aestronglyMeasurable_const.mul
    ((((asmW (u - v)).inner (aW ha φ)).mul (asm_ps u v ε (-ν))).mul
      ((rC (by linarith : (0 : ℝ) ≤ s - 1)).comp (cap_cont hφ)).aestronglyMeasurable))
    (eF fun x ↦ by simpa [rnA] using hpt x)
  have hrhs_le : s * ∫ x, ⟪wgd (u - v) x, wgf a φ x⟫_ℝ * (Wpos u v x + ε) ^ (-ν) *
        (φ x) ^ (s - 1) ≤ (ν / 2) * (∫ x, wed (u - v) x * (Wpos u v x + ε) ^ (-ν - 1) *
        (φ x) ^ s) + (s ^ 2 / (2 * ν)) * (∫ x, ‖wgf a φ x‖ ^ 2 * (Wpos u v x + ε) ^ (1 - ν) *
        (φ x) ^ (s - 2)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_E.const_mul (ν / 2)) (hint_B.const_mul (s ^ 2 / (2 * ν)))]
    exact integral_mono hint_rhs hint_dom fun x ↦ (le_abs_self _).trans (hpt x)
  rw [setInt_ann_eq_int hB0]; linarith [lipschitz_caccioppoli_step ha hq hsol huv hν.le hs hε hφ]

private theorem tendsto_setInt_ps_cap (u v : WLqLoc a ha q) {α s r R : ℝ} (hα0 : 0 ≤ α)
    (hαq : α ≤ max 1 q) (hs : 0 < s) {φ : E n → ℝ} (hφ : cA (C0 r) (B0 R)ᶜ φ) (S : Set (E n)) :
    Tendsto (fun m : ℕ ↦ ∫ x in S, (Wpos u v x + eS m) ^ α * (φ x) ^ s)
      atTop (𝓝 (∫ x in S, (Wpos u v x) ^ α * (φ x) ^ s)) :=
  tId (fun x ↦ (Wpos u v x + 1) ^ α * (φ x) ^ s) (fun m ↦ ((asm_ps u v (eS m) α).mul
      ((rC hs.le).comp (cap_cont hφ)).aestronglyMeasurable).restrict)
    ((int_mul_cap hs hφ (int_ps_pos u v one_pos hα0 hαq R)).restrict (s := S))
    (fun m ↦ eF fun x ↦ by
      have he1 : eS m ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [nA (m0 (ps0 u v (eP m) x _) (cp0 hφ x _))]
      exact mrr (rpLE (ps_pos u v (eP m) x).le (by linarith) hα0) (cp0 hφ x _))
    (eF fun x ↦ by simpa only [Function.comp_def, add_zero] using
      ((rCt hα0).comp (tC.add eT)).mul tC)

private theorem annulus_inner_holder (ha : IsNonnegEllipticCoeff a) (u v : WLqLoc a ha q)
    {ε α₁ β s r R : ℝ} (hε : 0 < ε) (hα₁ : 2 * α₁ ≤ 0) (hr : 0 < r) (hrR : r < R)
    {φ U₂ F : E n → ℝ} (hφ : cA (C0 r) (B0 R)ᶜ φ) (hU₂0 : ∀ x, 0 ≤ U₂ x)
    (hU₂_int : Integrable (fun x ↦ U₂ x ^ (2 : ℝ)) (mV (Ann r R)))
    (hF_eq : ∀ x, F x = ⟪wgd (u - v) x, wgf a φ x⟫_ℝ * (Wpos u v x + ε) ^ β * (φ x) ^ (s - 1))
    (hF_meas : asm F (mV (Ann r R)))
    (hpt : ∀ x, ‖F x‖ ≤ (‖wgd (u - v) x‖ * (Wpos u v x + ε) ^ α₁) * U₂ x) :
    ∫ x, F x ≤ (∫ x in Ann r R, wed (u - v) x * (Wpos u v x + ε) ^ (2 * α₁)) ^ (1 / 2 : ℝ) *
      (∫ x in Ann r R, U₂ x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  let U₁ := fun x ↦ ‖wgd (u - v) x‖ * (Wpos u v x + ε) ^ α₁
  have hU₁_sq : (fun x ↦ U₁ x ^ (2 : ℝ)) =
      fun x ↦ wed (u - v) x * (Wpos u v x + ε) ^ (2 * α₁) := by
    ext x; dsimp only [U₁]
    rw [rmR (norm_nonneg _) (ps0 u v hε x _), rT, ← wedD, ← rM (ps_pos u v hε x).le]
    congr 2; ring
  have hhol := holder_pair (μ := mV (Ann r R)) (f := U₁) (g := U₂) one_lt_two one_lt_two
    (by norm_num) (eF fun x ↦ m0 (norm_nonneg _) (ps0 u v hε x _)) (eF hU₂0)
    (by rw [hU₁_sq]; exact (int_wed_ps u v hε hα₁ R).mono_set sdiff_subset) hU₂_int
  rw [← setInt_ann_eq_int ((wgf_zero_ae_compl_ann a hr hrR hφ).mono fun x hx hnot ↦ by
    simp [hF_eq x, hx hnot])]
  exact (integral_mono (hhol.1.mono' hF_meas (eF hpt)) hhol.1 fun x ↦
    (le_abs_self _).trans (by simpa [rnA] using hpt x)).trans (hhol.2.trans_eq (by rw [hU₁_sq]))
end

/-! ### Exported Caccioppoli inequalities (`q > 0`, `q > 1`, two-scale, and `q = 1`) -/

private theorem le_cap_rpow {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {p α B : ℝ} (hp : 0 < p) (hα : 0 ≤ α) {D G : Set (E n)}
    (hfin : eCondenserCap a p D G < ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ φ : E n → ℝ, cA D G φ → Integrable (fun x ↦ ‖wgf a φ x‖ ^ p) volume →
      B ≤ C * (∫ x, ‖wgf a φ x‖ ^ p) ^ α) : B ≤ C * (condenserCap a p D G) ^ α := by
  have ht : Tendsto (fun m : ℕ ↦ C * (condenserCap a p D G + eS m) ^ α) atTop
      (𝓝 (C * (condenserCap a p D G + 0) ^ α)) := tC.mul ((rCt hα).comp (tC.add eT))
  rw [add_zero] at ht; refine ge_of_tendsto ht (eF fun m ↦ ?_)
  have hlt : eCondenserCap a p D G < ENNReal.ofReal (condenserCap a p D G + eS m) := by
    rw [← ENNReal.ofReal_toReal hfin.ne, ← condenserCap_def]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos (condenserCap_nonneg a p D G)
      (eP m))).2 (lt_add_of_pos_right _ (eP m))
  rw [eCondenserCap_def, iInf_lt_iff] at hlt; obtain ⟨φ, hφ⟩ := hlt; rw [iInf_lt_iff] at hφ
  obtain ⟨hadm, hint_lt⟩ := hφ
  have hae_cap : (fun x ↦ ENNReal.ofReal (‖wgf a φ x‖ ^ p)) =ᵐ[volume] capIntegrand a p φ := by
    filter_upwards [norm_sq_toEuclideanCLM_sqrtCoeff_ae ha] with x hx
    rw [capIntegrand_def, energyDensity_def]
    have hsq : ‖wgf a φ x‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, a x i j *
        (fderiv ℝ φ x (eSi i)) * (fderiv ℝ φ x (eSi j)) := by
      simpa only [weightedGradFun_def, gradVec_apply] using hx (gradVec φ x)
    rw [← hsq, ← Real.rpow_natCast, ← rM (norm_nonneg _)]; congr 2; norm_num; ring
  have hlint_lt : ∫⁻ x, ENNReal.ofReal (‖wgf a φ x‖ ^ p) <
      ENNReal.ofReal (condenserCap a p D G + eS m) := by rwa [lintegral_congr_ae hae_cap]
  have hint_φ := (lintegral_ofReal_ne_top_iff_integrable (cAM (rC hp.le) (aW ha φ).norm)
    (eF (nr0 _ _))).1 (hlint_lt.trans_le le_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hint_φ (eF (nr0 _ _))] at hlint_lt
  have hlt_φ := (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos
    (condenserCap_nonneg a p D G) (eP m))).1 hlint_lt
  exact (hstep φ hadm hint_φ).trans (mrl (rpLE (integral_nonneg (nr0 _ _)) hlt_φ.le hα) hC)

/-- Local integrability of the weighted energy term `H(r)` for `q > 0`. -/
theorem caccioppoli_q_gt_zero_integrable_H {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    IntegrableOn (fun x ↦ wLqLocEnergyDensity (u - v) x * (max (u x - v x) 0 + ε) ^ (-2 : ℝ))
      (ball (0 : E n) r) volume := int_wed_ps u v hε (by norm_num) r

/-- Local integrability of the nonlinear difference term `I(r)` for `q > 0`. -/
theorem caccioppoli_q_gt_zero_integrable_I {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (hq : 0 < q) (u v : WLqLoc a ha q)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    IntegrableOn (fun x ↦ (signedRpow q (u x) - signedRpow q (v x)) *
        (max (u x - v x) 0 + ε) ^ (-1 : ℝ)) (ball (0 : E n) r) volume :=
  int_srp_ps hq u v hε (by norm_num) r

private theorem int_ball_young_le_four_cap {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {q : ℝ} (hq : 0 < q) {u v : WLqLoc a ha q}
    (hsol : IsEntireSolution a ha q u v) (huv : (v : E n → ℝ) ≤ᵐ[volume] u) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) (hfin : eCondenserCap a 2 (C0 (R / 2)) (B0 R)ᶜ < ⊤) :
    (1 / 2 : ℝ) * (∫ x in B0 (R / 2), wed (u - v) x * (Wpos u v x + ε) ^ (-2 : ℝ)) +
      (∫ x in B0 (R / 2), (srp q (u x) - srp q (v x)) * (Wpos u v x + ε) ^ (-1 : ℝ)) ≤
      2 * condenserCap a 2 (C0 (R / 2)) (B0 R)ᶜ := by
  refine (le_cap_rpow ha two_pos zero_le_one hfin zero_le_two fun φ hφ hint_φ ↦ ?_).trans_eq
    (by rw [rO])
  have hy := lipschitz_young_step ha hq hsol huv (ν := 1) (s := 2) one_pos le_rfl le_rfl hε
    (half_pos hR) (half_lt_self hR) hφ
  have hE_le := sBmc two_pos hφ (eF fun x ↦ m0 (wed0 _ _) (ps0 u v hε x _))
    (caccioppoli_q_gt_zero_integrable_H u v hε R)
  have hI_le := sBmc two_pos hφ (huv.mono fun x hx ↦
    m0 (sub_nonneg.2 (monotone_signedRpow hq hx)) (ps0 u v hε x _))
    (caccioppoli_q_gt_zero_integrable_I hq u v hε R)
  have hann_le : ∫ x in Ann (R / 2) R, ‖wgf a φ x‖ ^ 2 * (Wpos u v x + ε) ^ ((1 : ℝ) - 1) *
      (φ x) ^ ((2 : ℝ) - 2) ≤ ∫ x, ‖wgf a φ x‖ ^ (2 : ℝ) := by
    rw [show (fun x ↦ ‖wgf a φ x‖ ^ 2 * (Wpos u v x + ε) ^ ((1 : ℝ) - 1) *
        (φ x) ^ ((2 : ℝ) - 2)) = fun x ↦ ‖wgf a φ x‖ ^ (2 : ℝ) from by
      ext x; rw [sub_self, sub_self, rZ, rZ, rT]; ring]
    exact setIntegral_le_integral hint_φ (eF (nr0 _ _))
  rw [show -(1 : ℝ) - 1 = -2 by norm_num, show (2 : ℝ) ^ 2 / (2 * 1) = 2 by norm_num] at hy
  rw [rO]; change (1 / 2 : ℝ) * _ + _ ≤ _ at hy; linarith

/-- Caccioppoli energy and capacity estimates for `q > 0`: energy bound
`\int_{B_{R/2}} \mathcal{E}(u-v)(w+\varepsilon)^{-2} \le 4\,\mathrm{cap}_{L,2}` and nonlinear
difference bound `\int_{B_{R/2}} (|u|^{q-1}u - |v|^{q-1}v)(w+\varepsilon)^{-1} \le 2 (\int_{B_R
\setminus B_{R/2}} \mathcal{E}(u-v)(w+\varepsilon)^{-2})^{1/2} (\mathrm{cap}_{L,2})^{1/2}`
(correcting the typographical exponent `-2` on `(w+\varepsilon)` in `(30)`). -/
theorem caccioppoli_q_gt_zero {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {q : ℝ} (hq : 0 < q)
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hfin : eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ < ⊤) :
    (∫ x in ball (0 : E n) (R / 2),
        wLqLocEnergyDensity (u - v) x * (max (u x - v x) 0 + ε) ^ (-2 : ℝ)) ≤
      4 * condenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ∧
    (∫ x in ball (0 : E n) (R / 2),
        (signedRpow q (u x) - signedRpow q (v x)) * (max (u x - v x) 0 + ε) ^ (-1 : ℝ)) ≤
      2 * (∫ x in ball (0 : E n) R \ ball (0 : E n) (R / 2),
          wLqLocEnergyDensity (u - v) x * (max (u x - v x) 0 + ε) ^ (-2 : ℝ)) ^ (1 / 2 : ℝ) *
        (condenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ) ^ (1 / 2 : ℝ) := by
  have hsi_nonneg : ∀ᵐ x ∂volume, 0 ≤ (srp q (u x) - srp q (v x)) * (Wpos u v x + ε) ^ (-1 : ℝ) :=
    huv.mono fun x hx ↦ m0 (sub_nonneg.2 (monotone_signedRpow hq hx)) (ps0 u v hε x _)
  refine ⟨?_, ?_⟩
  · have hI0 : 0 ≤ ∫ x in B0 (R / 2), (srp q (u x) - srp q (v x)) * (Wpos u v x + ε) ^ (-1 : ℝ) :=
      integral_nonneg_of_ae (ae_restrict_of_ae hsi_nonneg)
    linarith [int_ball_young_le_four_cap ha hq hsol huv hR hε hfin]
  · let E_A := ∫ x in Ann (n := n) (R / 2) R, wed (u - v) x * (Wpos u v x + ε) ^ (-2 : ℝ)
    have hEA0 : 0 ≤ E_A := aNN fun x ↦ m0 (wed0 _ _) (ps0 u v hε x _)
    refine le_cap_rpow ha two_pos (by norm_num) hfin (m0 zero_le_two (r0 hEA0 _))
      fun φ hφ hint_φ ↦ ?_
    have hE0 := m0 zero_le_one (integral_nonneg (μ := volume) fun x ↦ m0
      (m0 (wed0 (u - v) x) (ps0 u v hε x (-(1 : ℝ) - 1))) (cp0 hφ x (2 : ℝ)))
    have hhol := annulus_inner_holder ha u v (α₁ := -1) (β := -1) (s := 2) hε (by norm_num)
      (half_pos hR) (half_lt_self hR) hφ (fun _ ↦ norm_nonneg _)
      (by simpa [rT] using hint_φ.restrict) (fun _ ↦ rfl)
      ((((asmW (u - v)).inner (aW ha φ)).mul (asm_ps u v ε (-1))).mul
        ((rC (by norm_num)).comp (cap_cont hφ)).aestronglyMeasurable).restrict fun x ↦ by
        rw [norm_mul, rnA, abs_mul, abs_of_nonneg (ps0 u v hε x _), nA (cp0 hφ x _)]
        exact (mul_le_of_le_one_right (m0 (abs_nonneg _) (ps0 u v hε x _))
          (rLE1 (hφ.nonneg x) (hφ.le_one x) (by norm_num))).trans
          ((mrr (inLe _ _) (ps0 u v hε x _)).trans_eq (by ring))
    have hrhs_le : ∫ x, ⟪wgd (u - v) x, wgf a φ x⟫_ℝ * (Wpos u v x + ε) ^ (-1 : ℝ) *
        (φ x) ^ ((2 : ℝ) - 1) ≤ E_A ^ (1 / 2 : ℝ) * (∫ x, ‖wgf a φ x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
      (hhol.trans_eq (by rw [show 2 * (-1 : ℝ) = -2 by norm_num])).trans (mrl (rpLE
        (aNN fun _ ↦ nr0 _ _ _) (setIntegral_le_integral hint_φ (eF (nr0 _ _))) (by norm_num))
        (r0 hEA0 _))
    exact (sBmc two_pos hφ hsi_nonneg (caccioppoli_q_gt_zero_integrable_I hq u v hε R)).trans
      ((le_add_of_nonneg_left hE0).trans ((lipschitz_caccioppoli_step ha hq hsol huv (ν := 1)
        (s := 2) zero_le_one le_rfl hε hφ).trans ((mrl hrhs_le zero_le_two).trans_eq
          (mul_assoc _ _ _).symm)))

/-- Local integrability of `w^{p(q-1)/2}` for `q > 1` and `p = 2(q-\nu)/(q-1)`. -/
theorem caccioppoli_q_gt_one_integrable {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q ν : ℝ} (hq : 1 < q) (hν : 0 < ν) (hνq : ν < q - 1)
    (u v : WLqLoc a ha q) (r : ℝ) : let p := 2 * (q - ν) / (q - 1)
    IntegrableOn (fun x ↦ (max (u x - v x) 0) ^ (p * (q - 1) / 2)) (ball (0 : E n) r) volume := by
  intro p; have hpq : p * (q - 1) / 2 = q - ν := by
    dsimp only [p]; field_simp [sub_ne_zero.2 hq.ne']
  rw [hpq]; exact int_Wpos_rpow u v (by linarith) (by linarith [le_max_right (1 : ℝ) q]) r

private theorem tendsto_ps_mul_rpow_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : α → ℝ) {q ν : ℝ} (hq : 0 < q) (hν : 0 < ν) (hqn : 0 < q - ν) (ψ : α → ℝ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hw_meas : asm w μ) (hψ_meas : asm ψ μ)
    (hdom : Integrable (fun x ↦ w x ^ (q - ν) * ψ x) μ) (hw0 : ∀ x, 0 ≤ w x) :
    Tendsto (fun m : ℕ ↦ ∫ x, w x ^ q * (w x + eS m) ^ (-ν) * ψ x ∂μ) atTop
      (𝓝 (∫ x, w x ^ (q - ν) * ψ x ∂μ)) := by
  refine tId (fun x ↦ w x ^ (q - ν) * ψ x) (fun m ↦ ((cAM (rC hq.le) hw_meas).mul
      ((hw_meas.add aestronglyMeasurable_const).aemeasurable.pow_const (-ν)
        ).aestronglyMeasurable).mul hψ_meas)
    hdom (fun m ↦ eF fun x ↦ ?_) (eF fun x ↦ ?_)
  · have hwx0 := hw0 x; have hwp : 0 < w x + eS m := by linarith [eP m]
    rw [nA (m0 (m0 (r0 hwx0 _) (r0 hwp.le _)) (hψ0 x))]; rcases eq_or_lt_of_le hwx0 with h0 | hpos
    · simp [← h0, rzR hq.ne', rzR hqn.ne']
    · exact mrr ((mrl (rpNP hpos (by linarith [eP m]) (by linarith)) (r0 hpos.le _)).trans_eq
        (by rw [← rA hpos, sub_eq_add_neg])) (hψ0 x)
  · rcases eq_or_lt_of_le (hw0 x) with h0 | hpos
    · simp [← h0, rzR hq.ne', rzR hqn.ne']
    · have hpt := (Real.continuousAt_rpow_const (w x + 0) (-ν)
        (Or.inl (by linarith))).tendsto.comp (tC.add eT)
      rw [add_zero] at hpt; have ht_full := ((tC (x := w x ^ q)).mul hpt).mul (tC (x := ψ x))
      rwa [← rA hpos, ← sub_eq_add_neg] at ht_full

section
variable {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}

private theorem holder_wgf_cap_mul {r₁ r₂ p s q₁ α₁ α₂ R : ℝ} (hp1 : 1 < r₁) (hp2 : 1 < r₂)
    (hconj : 1 / r₁ + 1 / r₂ = 1) (hp : 2 * r₁ = p) (hα₁ : q₁ * r₂ = α₁) (hα₂ : α₂ * r₂ = s)
    {φ g : E n → ℝ} (hφ : cA (C0 (R / 2)) (B0 R)ᶜ φ)
    (hint_φ : Integrable (fun x ↦ ‖wgf a φ x‖ ^ p) volume) (hg0 : ∀ x, 0 ≤ g x)
    (hg_int : Integrable (fun x ↦ g x ^ α₁ * (φ x) ^ s) volume) :
    Integrable (fun x ↦ ‖wgf a φ x‖ ^ 2 * g x ^ q₁ * (φ x) ^ α₂) (mV (Ann (R / 2) R)) ∧
    ∫ x in Ann (R / 2) R, ‖wgf a φ x‖ ^ 2 * g x ^ q₁ * (φ x) ^ α₂ ≤ (∫ x, ‖wgf a φ x‖ ^ p) ^
      (1 / r₁) * (∫ x in Ann (R / 2) R, g x ^ α₁ * (φ x) ^ s) ^ (1 / r₂) := by
  let A := Ann (n := n) (R / 2) R
  let G₁ := fun x ↦ ‖wgf a φ x‖ ^ 2; let G₂ := fun x ↦ g x ^ q₁ * (φ x) ^ α₂
  have hG₁ : (fun x ↦ G₁ x ^ r₁) = fun x ↦ ‖wgf a φ x‖ ^ p := by
    ext x; dsimp only [G₁]; rw [← Real.rpow_natCast, ← rM (norm_nonneg _), Nat.cast_ofNat, hp]
  have hG₂ : (fun x ↦ G₂ x ^ r₂) = fun x ↦ g x ^ α₁ * (φ x) ^ s := by
    ext x; dsimp only [G₂]; rw [rmR (r0 (hg0 x) _) (cp0 hφ x _), ← rM (hg0 x), hα₁,
      ← rM (hφ.nonneg x), hα₂]
  have hhol := holder_pair (μ := mV A) hp1 hp2 hconj (eF fun _ ↦ sq_nonneg _)
    (eF fun x ↦ m0 (r0 (hg0 x) _) (cp0 hφ x _)) (by rw [hG₁]; exact hint_φ.restrict)
    (by rw [hG₂]; exact hg_int.restrict)
  refine ⟨hhol.1.congr (eF fun _ ↦ by dsimp only [G₁, G₂]; ring), ?_⟩
  rw [show (fun x ↦ ‖wgf a φ x‖ ^ 2 * g x ^ q₁ * φ x ^ α₂) = fun x ↦ G₁ x * G₂ x from by
    ext x; dsimp only [G₁, G₂]; ring]; refine hhol.2.trans ?_; rw [hG₁, hG₂]
  exact mrr (rpLE (aNN fun _ ↦ nr0 _ _ _) (setIntegral_le_integral hint_φ (eF (nr0 _ _)))
    (by positivity)) (r0 (aNN fun x ↦ m0 (r0 (hg0 x) _) (cp0 hφ x _)) _)

private theorem c₁_mul_Wpos_cap_le {ha : IsNonnegEllipticCoeff a} {q c₁ ν s r R : ℝ} (hq : 0 < q)
    (hν : ν ≤ 0) (hs : 0 < s) {u v : WLqLoc a ha q}
    (hlow : ∀ᵐ x ∂volume, c₁ * (Wpos u v x) ^ q ≤ srp q (u x) - srp q (v x)) {ε : ℝ} (hε : 0 < ε)
    {φ : E n → ℝ} (hφ : cA (C0 r) (B0 R)ᶜ φ) :
    c₁ * ∫ x, (Wpos u v x) ^ q * (Wpos u v x + ε) ^ ν * (φ x) ^ s ≤
      ∫ x, (srp q (u x) - srp q (v x)) * (Wpos u v x + ε) ^ ν * (φ x) ^ s := by
  rw [← integral_const_mul]; exact integral_mono_ae ((int_Wpos_ps_cap u v hq.le (le_max_right 1 q)
    hε hν hs hφ).const_mul c₁) (int_mul_cap hs hφ (int_srp_ps hq u v hε hν R))
    (hlow.mono fun x hx ↦ (by ring : c₁ * (Wpos u v x ^ q * (Wpos u v x + ε) ^ ν * φ x ^ s) =
      (c₁ * Wpos u v x ^ q) * ((Wpos u v x + ε) ^ ν * φ x ^ s)).trans_le
      ((mrr hx (m0 (ps0 u v hε x ν) (cp0 hφ x s))).trans_eq (by ring)))

private theorem setInt_ann_rpow_le {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q)
    {α s r R : ℝ} (hα0 : 0 ≤ α) (hαq : α ≤ max 1 q) (hs : 0 < s) {φ : E n → ℝ}
    (hφ : cA (C0 r) (B0 R)ᶜ φ) :
    ∫ x in Ann r R, (Wpos u v x) ^ α * (φ x) ^ s ≤ ∫ x in Ann r R, (Wpos u v x) ^ α :=
  setIntegral_mono_on (int_mul_cap hs hφ (int_Wpos_rpow u v hα0 hαq R)).integrableOn
    ((int_Wpos_rpow u v hα0 hαq R).mono_set sdiff_subset) (aM r R) fun x _ ↦
      mul_le_of_le_one_right (wp0 u v x _) (rLE1 (hφ.nonneg x) (hφ.le_one x) hs.le)

private theorem cacc_young_holder_lim (ha : IsNonnegEllipticCoeff a) {q ν p β c₁ : ℝ}
    (hq : 0 < q) (hν0 : 0 < ν) (hν1 : ν < 1) (hp2 : 2 < p) (hc₁ : 0 < c₁)
    (hexp : (1 - ν) * (p / (p - 2)) = β) (hβ0 : 0 ≤ β) (hβq : β ≤ max 1 q) (hqn0 : 0 < q - ν)
    (hqν : q - ν ≤ max 1 q) {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u)
    (hlow : ∀ᵐ x ∂volume, c₁ * (Wpos u v x) ^ q ≤ srp q (u x) - srp q (v x)) {R : ℝ} (hR : 0 < R)
    {φ : E n → ℝ} (hφ : cA (C0 (R / 2)) (B0 R)ᶜ φ)
    (hint_φ : Integrable (fun x ↦ ‖wgf a φ x‖ ^ p) volume) :
    ∫ x, (Wpos u v x) ^ (q - ν) * (φ x) ^ p ≤ (p ^ 2 / (2 * ν * c₁)) *
      (∫ x, ‖wgf a φ x‖ ^ p) ^ (2 / p) *
        (∫ x in Ann (R / 2) R, (Wpos u v x) ^ β * (φ x) ^ p) ^ ((p - 2) / p) := by
  have hp0 : 0 < p := by linarith
  have hstep_m (m : ℕ) : ∫ x, Wpos u v x ^ q * (Wpos u v x + eS m) ^ (-ν) * (φ x) ^ p ≤
      (p ^ 2 / (2 * ν * c₁)) * (∫ x, ‖wgf a φ x‖ ^ p) ^ (2 / p) *
        (∫ x in Ann (R / 2) R, (Wpos u v x + eS m) ^ β * (φ x) ^ p) ^ ((p - 2) / p) := by
    have hE0 : 0 ≤ (ν / 2) * ∫ x, wed (u - v) x * (Wpos u v x + eS m) ^ (-ν - 1) * (φ x) ^ p :=
      m0 (by positivity) (integral_nonneg fun x ↦ m0 (m0 (wed0 _ _) (ps0 u v (eP m) x _))
        (cp0 hφ x _))
    have hrhs_le := (holder_wgf_cap_mul (a := a) (g := fun x ↦ Wpos u v x + eS m)
      (r₁ := p / 2) (r₂ := p / (p - 2)) (by linarith) ((one_lt_div (by linarith)).2 (by linarith))
      (by field_simp [(by linarith : p ≠ 0), (by linarith : p - 2 ≠ 0)]; ring) (by ring) hexp
      (mul_div_cancel₀ _ (by linarith)) hφ hint_φ (fun x ↦ (ps_pos u v (eP m) x).le)
      (int_mul_cap hp0 hφ (int_ps_pos u v (eP m) hβ0 hβq R))).2
    rw [show 1 / (p / 2) = 2 / p by ring,
      show 1 / (p / (p - 2)) = (p - 2) / p by field_simp [hp0.ne']] at hrhs_le
    refine le_of_mul_le_mul_left (((c₁_mul_Wpos_cap_le hq (by linarith : -ν ≤ 0) hp0 hlow (eP m)
      hφ).trans ((le_add_of_nonneg_left hE0).trans ((lipschitz_young_step ha hq hsol huv hν0
        hν1.le hp2.le (eP m) (half_pos hR) (half_lt_self hR) hφ).trans
          (mrl hrhs_le (by positivity))))).trans_eq ?_) hc₁
    rw [← mul_assoc c₁, ← mul_assoc c₁, show c₁ * (p ^ 2 / (2 * ν * c₁)) = p ^ 2 / (2 * ν) by
      field_simp [hc₁.ne', hν0.ne'], mul_assoc (p ^ 2 / (2 * ν))]
  exact le_of_tendsto_of_tendsto (tendsto_ps_mul_rpow_neg (Wpos u v) hq hν0 hqn0
      (fun x ↦ (φ x) ^ p) (fun x ↦ cp0 hφ x _) (asm_Wpos u v)
      ((rC hp0.le).comp (cap_cont hφ)).aestronglyMeasurable
      (int_mul_cap hp0 hφ (int_Wpos_rpow u v hqn0.le hqν R)) (fun x ↦ le_max_right _ _))
    (tC.mul ((rCt (by positivity : 0 ≤ (p - 2) / p)).comp
      (tendsto_setInt_ps_cap u v hβ0 hβq hp0 hφ (Ann (R / 2) R)))) (eF hstep_m)

private theorem cacc_annular_lim (ha : IsNonnegEllipticCoeff a) {q ν p β c₁ : ℝ} (hq : 0 < q)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hp2 : 2 < p) (hc₁ : 0 < c₁) (hexp : (1 - ν) * (p / (p - 2)) = β)
    (hβ0 : 0 ≤ β) (hβq : β ≤ max 1 q) (hqn0 : 0 < q - ν) (hqν : q - ν ≤ max 1 q)
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v) (huv : (v : E n → ℝ) ≤ᵐ[volume] u)
    (hlow : ∀ᵐ x ∂volume, c₁ * (Wpos u v x) ^ q ≤ srp q (u x) - srp q (v x)) {R : ℝ} (hR : 0 < R)
    (hfin : eCondenserCap a p (C0 (R / 2)) (B0 R)ᶜ < ⊤) :
    ∫ x in B0 (R / 2), (Wpos u v x) ^ (q - ν) ≤ (p ^ 2 / (2 * ν * c₁)) *
      (condenserCap a p (C0 (R / 2)) (B0 R)ᶜ) ^ (2 / p) *
        (∫ x in Ann (R / 2) R, (Wpos u v x) ^ β) ^ ((p - 2) / p) := by
  let c₃ := p ^ 2 / (2 * ν * c₁); let J_A := ∫ x in Ann (R / 2) R, (Wpos u v x) ^ β
  have hp0 : 0 < p := by linarith
  have hJA0 : 0 ≤ J_A := aNN fun x ↦ wp0 u v x _
  have h_comm (X : ℝ) : c₃ * X * J_A ^ ((p - 2) / p) = (c₃ * J_A ^ ((p - 2) / p)) * X := by ring
  change _ ≤ c₃ * _ * J_A ^ ((p - 2) / p); rw [h_comm]
  refine le_cap_rpow ha hp0 (by positivity) hfin (m0 (by positivity) (r0 hJA0 _))
    fun φ hφ hint_φ ↦ ?_
  refine (sBmc hp0 hφ (eF fun x ↦ wp0 u v x _) (int_Wpos_rpow u v hqn0.le hqν R)).trans
    ((cacc_young_holder_lim ha hq hν0 hν1 hp2 hc₁ hexp hβ0 hβq hqn0 hqν hsol huv hlow hR hφ
      hint_φ).trans ?_); rw [← h_comm]
  exact mrl (rpLE (aNN fun x ↦ m0 (wp0 u v x _) (cp0 hφ x _))
    (setInt_ann_rpow_le u v hβ0 hβq hp0 hφ) (by positivity)) (m0 (by positivity) (r0 (iR0 _ _) _))

private theorem rpow_ball_le_of_fixed {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q)
    {α αq s R C θ₁ θ₂ : ℝ} (hα0 : 0 ≤ α) (hαq : α ≤ αq) (hαm : αq ≤ max 1 q) (hs : 0 < s)
    (hC : 0 ≤ C) (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂) (hθ12 : θ₁ + θ₂ = 1) {φ : E n → ℝ}
    (hφ : cA (C0 (R / 2)) (B0 R)ᶜ φ) (hfixed : ∫ x, (Wpos u v x) ^ α * (φ x) ^ s ≤
      C * (∫ x in Ann (R / 2) R, (Wpos u v x) ^ α * (φ x) ^ s) ^ θ₂) :
    (∫ x in B0 (R / 2), (Wpos u v x) ^ α) ^ θ₁ ≤ C := by
  let I_tot := ∫ x, Wpos u v x ^ α * (φ x) ^ s
  have hint_pos := int_Wpos_rpow u v hα0 (hαq.trans hαm) R
  have hI0 : 0 ≤ I_tot := integral_nonneg fun x ↦ m0 (wp0 u v x _) (cp0 hφ x _)
  have hI_le : I_tot ≤ C * I_tot ^ θ₂ := hfixed.trans (mrl (rpLE (aNN fun x ↦ m0 (wp0 u v x _)
    (cp0 hφ x _)) (setIntegral_le_integral (int_mul_cap hs hφ hint_pos)
    (eF fun x ↦ m0 (wp0 u v x _) (cp0 hφ x _))) hθ₂) hC)
  refine (rpLE (bNN fun x ↦ wp0 u v x _) (sBmc hs hφ (eF fun x ↦ wp0 u v x _) hint_pos)
    hθ₁.le).trans ?_
  rcases eq_or_lt_of_le hI0 with h0 | hIp
  · rw [show ∫ x, Wpos u v x ^ α * (φ x) ^ s = 0 from h0.symm, rzR hθ₁.ne']; exact hC
  · exact le_of_mul_le_mul_right ((by rw [← rA hIp, hθ12, rO]; exact hI_le :
      I_tot ^ θ₁ * I_tot ^ θ₂ ≤ C * I_tot ^ θ₂)) (Real.rpow_pos_of_pos hIp _)
end

/-- Caccioppoli inequalities for `q > 1`: annular decay estimate and uniform capacity bound on
`\int_{B_{R/2}} w^{p(q-1)/2}` with `p = 2(q-\nu)/(q-1)`. -/
theorem caccioppoli_q_gt_one {n : ℕ} {q ν : ℝ} (hq : 1 < q) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hνq : ν < q - 1) : let p := 2 * (q - ν) / (q - 1); ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (a : E n → Matrix (Fin n) (Fin n) ℝ) (ha : IsNonnegEllipticCoeff a) (u v : WLqLoc a ha q),
        IsEntireSolution a ha q u v → (v : E n → ℝ) ≤ᵐ[volume] u → ∀ R : ℝ, 0 < R →
        eCondenserCap a p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ < ⊤ →
        (∫ x in ball (0 : E n) (R / 2), (max (u x - v x) 0) ^ (p * (q - 1) / 2)) ≤
          c₃ * (condenserCap a p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ) ^ (2 / p) *
            (∫ x in ball (0 : E n) R \ ball (0 : E n) (R / 2),
              (max (u x - v x) 0) ^ (p * (q - 1) / 2)) ^ ((p - 2) / p) ∧
        (∫ x in ball (0 : E n) (R / 2), (max (u x - v x) 0) ^ (p * (q - 1) / 2)) ≤
          c₄ * condenserCap a p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ := by
  intro p; have hp2 : 2 < p := by dsimp only [p]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hp0 : 0 < p := by linarith
  have hpq : p * (q - 1) / 2 = q - ν := by dsimp only [p]; field_simp [sub_ne_zero.2 hq.ne']
  have hexp : (1 - ν) * (p / (p - 2)) = q - ν := by
    rw [show p - 2 = 2 * (1 - ν) / (q - 1) by
      dsimp only [p]; field_simp [sub_ne_zero.2 hq.ne']; ring]
    dsimp only [p]; field_simp [sub_ne_zero.2 hq.ne', (by linarith : 1 - ν ≠ 0)]
  let c₁ : ℝ := (2 : ℝ) ^ (1 - q); have hc₁ : 0 < c₁ := by positivity
  let c₃ := p ^ 2 / (2 * ν * c₁); have hc₃ : 0 < c₃ := by positivity
  let c₄ := c₃ ^ (p / 2)
  refine ⟨c₃, c₄, hc₃, by positivity, fun a ha u v hsol huv R hR hfin ↦ ?_⟩
  have hlow : ∀ᵐ x ∂volume, c₁ * Wpos u v x ^ q ≤ srp q (u x) - srp q (v x) :=
    huv.mono fun x hx ↦ by dsimp only [c₁]; rw [Wpos, max_eq_left (sub_nonneg.2 hx)]
                           exact two_pow_one_sub_mul_sub_rpow_le_signedRpow_sub hq.le hx
  have hqν_max : q - ν ≤ max 1 q := by linarith [le_max_right (1 : ℝ) q]
  simp_rw [hpq]; refine ⟨cacc_annular_lim ha (zero_lt_one.trans hq) hν0 hν1 hp2 hc₁ hexp
    (by linarith) hqν_max (by linarith) hqν_max hsol huv hlow hR hfin, (le_cap_rpow ha hp0
      zero_le_one hfin (by positivity : 0 ≤ c₄) fun φ hφ hint_φ ↦ ?_).trans_eq (by rw [rO])⟩
  rw [rO]; have hrp := rpow_ball_le_of_fixed u v (by linarith) le_rfl hqν_max hp0
    (m0 hc₃.le (r0 (iR0 _ _) _)) (by positivity : 0 < 2 / p) (by positivity)
    (by field_simp [hp0.ne']; ring) hφ (cacc_young_holder_lim ha (zero_lt_one.trans hq) hν0 hν1
      hp2 hc₁ hexp (by linarith) hqν_max (by linarith) hqν_max hsol huv hlow hR hφ hint_φ)
  have hball0 : 0 ≤ ∫ x in B0 (R / 2), Wpos u v x ^ (q - ν) := bNN fun x ↦ wp0 u v x _
  have hp2_le := rpLE (r0 hball0 _) hrp (by positivity : 0 ≤ p / 2)
  rwa [← rM hball0, show 2 / p * (p / 2) = 1 by field_simp [hp0.ne'], rO, rmR hc₃.le
    (r0 (iR0 _ _) _), ← rM (iR0 _ _), show 2 / p * (p / 2) = 1 by field_simp [hp0.ne'], rO] at
    hp2_le

/-- Local integrability of `w^q` on Euclidean balls for `q > 1`. -/
theorem caccioppoli_two_scale_integrable {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (hq : 1 < q) (u v : WLqLoc a ha q) (r : ℝ) :
    IntegrableOn (fun x ↦ (max (u x - v x) 0) ^ q) (ball (0 : E n) r) volume :=
  int_Wpos_rpow u v (by linarith) (le_max_right 1 q) r

section
variable {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}

private theorem le_capProduct_of_forall (ha : IsNonnegEllipticCoeff a) {p₁ p₂ R B C : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hC : 0 ≤ C) (hf₁ : eCondenserCap a p₁ (C0 R) (B0 (2 * R))ᶜ < ⊤)
    (hf₂ : eCondenserCap a p₂ (C0 (R / 2)) (B0 R)ᶜ < ⊤)
    (hstep : ∀ {ψ φ : E n → ℝ}, cA (C0 R) (B0 (2 * R))ᶜ ψ → Integrable (fun x ↦ ‖wgf a ψ x‖ ^ p₁)
      volume → cA (C0 (R / 2)) (B0 R)ᶜ φ → Integrable (fun x ↦ ‖wgf a φ x‖ ^ p₂) volume →
      B ≤ C * (∫ x, ‖wgf a ψ x‖ ^ p₁) ^ (1 / 2 : ℝ) * (∫ x, ‖wgf a φ x‖ ^ p₂) ^ (1 / p₂)) :
    B ≤ C * realCondenserCapProduct a p₁ p₂ R := by
  rw [realCondenserCapProduct_def, condenserCapProduct_def, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← condenserCap_def, ← condenserCap_def,
    show ∀ X Y : ℝ, C * (X * Y) = (C * Y) * X from fun _ _ ↦ by ring]
  refine le_cap_rpow ha hp₁ (by norm_num) hf₁ (m0 hC (r0 (condenserCap_nonneg _ _ _ _) _))
    fun ψ hψ hi₁ ↦ ?_
  rw [show ∀ Y : ℝ, (C * Y) * (∫ x, ‖wgf a ψ x‖ ^ p₁) ^ (1 / 2 : ℝ) =
      (C * (∫ x, ‖wgf a ψ x‖ ^ p₁) ^ (1 / 2 : ℝ)) * Y from fun _ ↦ by ring]
  exact le_cap_rpow ha hp₂ (div_nonneg zero_le_one hp₂.le) hf₂ (m0 hC (r0 (iR0 _ _) _))
    fun φ hφ hi₂ ↦ (hstep hψ hi₁ hφ hi₂).trans_eq (by ring)
end

/-- Two-scale Caccioppoli inequalities for `q > 1` with `p_1 = 2(q-\nu)/(q-1)` and
`p_2 = 2q/(q-1-\nu)` in terms of `\mathfrak{C}_{L,p_1,p_2}(R)`. -/
theorem caccioppoli_two_scale {n : ℕ} {q ν : ℝ} (hq : 1 < q) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hνq : ν < q - 1) : let p₁ := 2 * (q - ν) / (q - 1); let p₂ := 2 * q / (q - 1 - ν)
    ∃ c₅ : ℝ, 0 < c₅ ∧
      ∀ (a : E n → Matrix (Fin n) (Fin n) ℝ) (ha : IsNonnegEllipticCoeff a) (u v : WLqLoc a ha q),
        IsEntireSolution a ha q u v → (v : E n → ℝ) ≤ᵐ[volume] u → ∀ R : ℝ, 0 < R →
        eCondenserCap a p₁ (closedBall (0 : E n) R) (ball (0 : E n) (2 * R))ᶜ < ⊤ →
        eCondenserCap a p₂ (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ < ⊤ →
        (∫ x in ball (0 : E n) (R / 2), (max (u x - v x) 0) ^ q) ≤
          c₅ * realCondenserCapProduct a p₁ p₂ R *
            (∫ x in ball (0 : E n) R \ ball (0 : E n) (R / 2),
              (max (u x - v x) 0) ^ q) ^ ((1 + ν) / (2 * q)) ∧
        (∫ x in ball (0 : E n) (R / 2), (max (u x - v x) 0) ^ q) ^
            ((2 * q - 1 - ν) / (2 * q)) ≤ c₅ * realCondenserCapProduct a p₁ p₂ R := by
  intro p₁ p₂; have hq0 := zero_lt_one.trans hq; have hqn : 0 < q - ν := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hp₁ : 0 < p₁ := div_pos (by linarith) (by linarith)
  have hp₂ : 0 < p₂ := div_pos (by linarith) (by linarith)
  have hp₁2 : 2 < p₁ := by dsimp only [p₁]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hp₂2 : 2 < p₂ := by dsimp only [p₂]; rw [lt_div_iff₀ (by linarith)]; linarith
  let c₁ : ℝ := (2 : ℝ) ^ (1 - q); have hc₁ : 0 < c₁ := by positivity
  let θ₁ := (1 - ν) / (q - ν); let θ₂ := (q - 1) / (q - ν); have hθ₁ : 0 ≤ θ₁ := by positivity
  have hθ₂ : 0 < θ₂ := by positivity
  have hθ12 : θ₁ + θ₂ = 1 := by dsimp only [θ₁, θ₂]; field_simp [hqn.ne']; ring
  let K := (p₁ ^ 2 / (2 * ν)) * c₁ ^ (-θ₁)
  have hK0 : 0 < K := mul_pos (by dsimp only [p₁]; positivity) (Real.rpow_pos_of_pos hc₁ _)
  let c₄ := K ^ (1 / θ₂); have hc₄ : 0 < c₄ := Real.rpow_pos_of_pos hK0 _
  have hy_pt {g t ψ : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (hψ0 : 0 ≤ ψ) :
      (p₁ ^ 2 / (2 * ν)) * (g ^ 2 * t ^ (1 - ν) * ψ ^ (p₁ - 2)) ≤
        c₁ * (t ^ (q - ν) * ψ ^ p₁) + c₄ * g ^ p₁ := by
    let A := c₁ * (t ^ (q - ν) * ψ ^ p₁); let B := c₄ * g ^ p₁
    have hA0 := m0 hc₁.le (m0 (r0 ht (q - ν)) (r0 hψ0 p₁)); have hB0 := m0 hc₄.le (r0 hg p₁)
    have hA_pow : A ^ θ₁ = c₁ ^ θ₁ * t ^ (1 - ν) * ψ ^ (p₁ - 2) := by
      dsimp only [A]; rw [rmR hc₁.le (m0 (r0 ht _) (r0 hψ0 _)), rmR (r0 ht _) (r0 hψ0 _),
        ← rM ht, ← rM hψ0, show (q - ν) * θ₁ = 1 - ν by dsimp [θ₁]; field_simp [hqn.ne'],
        show p₁ * θ₁ = p₁ - 2 by dsimp only [p₁, θ₁]; field_simp [hq1.ne', hqn.ne']; ring,
        mul_assoc]
    have hB_pow : B ^ θ₂ = K * g ^ 2 := by
      dsimp only [B, c₄]; rw [rmR hc₄.le (r0 hg _), ← rM hK0.le, one_div_mul_cancel hθ₂.ne', rO,
        ← rM hg, show p₁ * θ₂ = 2 by dsimp only [p₁, θ₂]; field_simp [hq1.ne', hqn.ne'], rT]
    have hgm := (Real.geom_mean_le_arith_mean2_weighted hθ₁ hθ₂.le hA0 hB0 hθ12).trans
      (add_le_add (mul_le_of_le_one_left hA0 (by linarith))
        (mul_le_of_le_one_left hB0 (by linarith)))
    rw [hA_pow, hB_pow] at hgm; refine le_trans (le_of_eq ?_) hgm; dsimp only [K]
    rw [show p₁ ^ 2 / (2 * ν) * (g ^ 2 * t ^ (1 - ν) * ψ ^ (p₁ - 2)) = p₁ ^ 2 / (2 * ν) *
      (c₁ ^ θ₁ * c₁ ^ (-θ₁)) * (g ^ 2 * t ^ (1 - ν) * ψ ^ (p₁ - 2)) by
      rw [← rA hc₁, add_neg_cancel, rZ, mul_one]]; ring
  let c₅ := (2 / c₁) * (2 * c₄ / ν) ^ (1 / 2 : ℝ); have hc₅ : 0 ≤ c₅ := by positivity
  refine ⟨c₅, by dsimp only [c₅]; positivity, fun a ha u v hsol huv R hR hfin₁ hfin₂ ↦ ?_⟩
  have hlow : ∀ᵐ x ∂volume, c₁ * Wpos u v x ^ q ≤ srp q (u x) - srp q (v x) := huv.mono fun x h ↦
    by dsimp only [c₁]; rw [Wpos, max_eq_left (sub_nonneg.2 h)]
       exact two_pow_one_sub_mul_sub_rpow_le_signedRpow_sub hq.le h
  have hfx {ψ φ : E n → ℝ} (hψ : cA (C0 R) (B0 (2 * R))ᶜ ψ)
      (hi₁ : Integrable (fun x ↦ ‖wgf a ψ x‖ ^ p₁) volume) (hφ : cA (C0 (R / 2)) (B0 R)ᶜ φ)
      (hi₂ : Integrable (fun x ↦ ‖wgf a φ x‖ ^ p₂) volume) :
      ∫ x, (Wpos u v x) ^ q * (φ x) ^ (2 : ℝ) ≤
        c₅ * (∫ x, ‖wgf a ψ x‖ ^ p₁) ^ (1 / 2 : ℝ) * (∫ x, ‖wgf a φ x‖ ^ p₂) ^ (1 / p₂) *
          (∫ x in Ann (R / 2) R, (Wpos u v x) ^ q * (φ x) ^ (2 : ℝ)) ^ ((1 + ν) / (2 * q)) := by
    let A := Ann (n := n) (R / 2) R; let w := Wpos u v
    have hstep_m (m : ℕ) : ∫ x, w x ^ q * (φ x) ^ (2 : ℝ) ≤ (2 / c₁) * ((2 * c₁ / ν) *
        (∫ x, ((w x + eS m) ^ (q - ν) - w x ^ q * (w x + eS m) ^ (-ν)) * (ψ x) ^ p₁) +
        (2 * c₄ / ν) * ∫ x, ‖wgf a ψ x‖ ^ p₁) ^ (1 / 2 : ℝ) * (∫ x, ‖wgf a φ x‖ ^ p₂) ^ (1 / p₂) *
        (∫ x in A, (w x + eS m) ^ q * (φ x) ^ (2 : ℝ)) ^ ((1 + ν) / (2 * q)) := by
      let εm := eS m; let U₂ : E n → ℝ := fun x ↦ ‖wgf a φ x‖ * (w x + εm) ^ ((1 + ν) / 2) * φ x
      have hU₂0 (x : E n) := m0 (m0 (norm_nonneg (wgf a φ x))
        (ps0 u v (eP m) x ((1 + ν) / 2))) (hφ.nonneg x)
      have hint_V := holder_wgf_cap_mul (a := a) (g := fun x ↦ w x + εm) (r₁ := p₂ / 2)
        (r₂ := q / (1 + ν)) (by linarith) ((one_lt_div (by linarith)).2 (by linarith))
        (by dsimp only [p₂]; field_simp [hq0.ne', (by linarith : q - 1 - ν ≠ 0),
          (by linarith : 1 + ν ≠ 0)]; ring) (by ring) (mul_div_cancel₀ _ (by linarith))
        (by field_simp [hq0.ne', (by linarith : 1 + ν ≠ 0)] : 2 * (1 + ν) / q * (q / (1 + ν)) = 2)
        hφ hi₂ (fun x ↦ (ps_pos u v (eP m) x).le)
        (int_mul_cap two_pos hφ (int_ps_pos u v (eP m) hq0.le (le_max_right 1 q) R))
      have hU₂_le (x : E n) : U₂ x ^ (2 : ℝ) ≤
          ‖wgf a φ x‖ ^ 2 * (w x + εm) ^ (1 + ν) * (φ x) ^ (2 * (1 + ν) / q) := by
        dsimp only [U₂]; have hwp := (ps_pos u v (eP m) x).le
        rw [rmR (m0 (norm_nonneg _) (r0 hwp _)) (hφ.nonneg x), rmR (norm_nonneg _) (r0 hwp _),
          rT, rT, ← Real.rpow_natCast ((w x + εm) ^ _), ← rM hwp, Nat.cast_ofNat,
          show (1 + ν) / 2 * 2 = 1 + ν by ring]; refine mrl ?_ (m0 (sq_nonneg _) (r0 hwp _))
        rcases eq_or_lt_of_le (hφ.nonneg x) with hx0 | hxpos
        · simp [← hx0, rzR (by positivity : 2 * (1 + ν) / q ≠ 0)]
        · exact Real.rpow_le_rpow_of_exponent_ge hxpos (hφ.le_one x)
            (div_le_of_le_mul₀ hq0.le zero_le_two (by linarith))
      have hint_U₂ : Integrable (fun x ↦ U₂ x ^ (2 : ℝ)) (mV A) := hint_V.1.mono' (cAM (rC
        zero_le_two) (((aW ha φ).norm.mul (asm_ps u v εm ((1 + ν) / 2))).mul (cap_cont
        hφ).aestronglyMeasurable)).restrict
        (eF fun x ↦ by rw [nA (r0 (hU₂0 x) _)]; exact hU₂_le x)
      have hhol := annulus_inner_holder ha u v (α₁ := (-1 - ν) / 2) (β := 0) (s := 2) (eP m)
        (by linarith) (half_pos hR) (half_lt_self hR) hφ hU₂0 hint_U₂
        (F := fun x ↦ ⟪wgd (u - v) x, wgf a φ x⟫_ℝ * φ x)
        (fun x ↦ by simp only [rZ, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, rO])
        ((((asmW (u - v)).inner (aW ha φ)).mul (cap_cont hφ).aestronglyMeasurable).restrict)
        fun x ↦ by
          have hm1 : (w x + εm) ^ ((-1 - ν) / 2) * (w x + εm) ^ ((1 + ν) / 2) = 1 := by
            rw [← rA (ps_pos u v (eP m) x), show (-1 - ν) / 2 + (1 + ν) / 2 = 0 by ring, rZ]
          rw [rnA, abs_mul, abs_of_nonneg (hφ.nonneg x)]
          refine (mrr (inLe _ _) (hφ.nonneg x)).trans_eq ?_
          calc ‖wgd (u - v) x‖ * ‖wgf a φ x‖ * φ x
              = ‖wgd (u - v) x‖ * ‖wgf a φ x‖ * φ x * 1 := (mul_one _).symm
            _ = ‖wgd (u - v) x‖ * ‖wgf a φ x‖ * φ x *
                  ((w x + εm) ^ ((-1 - ν) / 2) * (w x + εm) ^ ((1 + ν) / 2)) :=
                congrArg (‖wgd (u - v) x‖ * ‖wgf a φ x‖ * φ x * ·) hm1.symm
            _ = _ := by ring
      have hv := rpLE (aNN fun x ↦ r0 (hU₂0 x) (2 : ℝ))
        ((integral_mono hint_U₂ hint_V.1 hU₂_le).trans hint_V.2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hnn_int := aNN (r := R / 2) (R := R) fun x ↦ m0 (ps0 u v (eP m) x q) (cp0 hφ x (2 : ℝ))
      rw [rmR (r0 (iR0 _ _) _) (r0 hnn_int _), ← rM (iR0 _ _), ← rM hnn_int,
        show 1 / (p₂ / 2) * (1 / 2) = 1 / p₂ by field_simp [hp₂.ne'],
        show 1 / (q / (1 + ν)) * (1 / 2) = (1 + ν) / (2 * q) by field_simp [hq0.ne']] at hv
      have h2 : (∫ x in A, wed (u - v) x * (w x + εm) ^ (2 * ((-1 - ν) / 2))) ^ (1 / 2 : ℝ) ≤
          (∫ x in B0 R, wed (u - v) x * (w x + εm) ^ (-ν - 1)) ^ (1 / 2 : ℝ) := by
        rw [show 2 * ((-1 - ν) / 2) = -ν - 1 by ring]
        exact rpLE (aNN fun x ↦ m0 (wed0 _ _) (ps0 u v (eP m) x _)) (setIntegral_mono_set
          (int_wed_ps u v (eP m) (by linarith) R) (eF fun x ↦ m0 (wed0 _ _) (ps0 u v (eP m) x _))
          sdiff_subset.eventuallySubset) (by norm_num)
      have hebd : ∫ x in B0 R, wed (u - v) x * (w x + εm) ^ (-ν - 1) ≤
          (2 * c₁ / ν) * (∫ x, ((w x + εm) ^ (q - ν) - w x ^ q * (w x + εm) ^ (-ν)) *
            (ψ x) ^ p₁) + (2 * c₄ / ν) * ∫ x, ‖wgf a ψ x‖ ^ p₁ := by
        have hint_wqn_ψ := int_mul_cap hp₁ hψ (int_ps_pos u v (eP m) (α := q - ν) (by linarith)
          (by linarith [le_max_right (1 : ℝ) q]) (2 * R))
        have hdom_ψ := (hint_wqn_ψ.const_mul c₁).add (hi₁.const_mul c₄)
        have h1 : (p₁ ^ 2 / (2 * ν)) * ∫ x in Ann R (2 * R), ‖wgf a ψ x‖ ^ 2 *
              (w x + εm) ^ (1 - ν) * (ψ x) ^ (p₁ - 2) ≤
            ∫ x in Ann R (2 * R), c₁ * ((w x + εm) ^ (q - ν) * (ψ x) ^ p₁) +
              c₄ * ‖wgf a ψ x‖ ^ p₁ := by
          rw [← integral_const_mul]; exact integral_mono ((int_ann_wgf_ps ha u v (eP m)
            (α := 1 - ν) (s := p₁ - 2) (by linarith) (by linarith [le_max_left (1 : ℝ) q])
            (by linarith) hψ).const_mul _) hdom_ψ.restrict fun x ↦ hy_pt (norm_nonneg _)
            (ps_pos u v (eP m) x).le (hψ.nonneg x)
        have h2b := setIntegral_le_integral (s := Ann R (2 * R)) hdom_ψ (eF fun x ↦ add_nonneg
          (m0 hc₁.le (m0 (ps0 u v (eP m) x _) (cp0 hψ x _))) (m0 hc₄.le (nr0 _ _ _)))
        simp only [Pi.add_apply] at h2b; rw [integral_add (hint_wqn_ψ.const_mul c₁)
          (hi₁.const_mul c₄), integral_const_mul, integral_const_mul] at h2b
        have hdiff : (∫ x, (w x + εm) ^ (q - ν) * (ψ x) ^ p₁) -
            (∫ x, w x ^ q * (w x + εm) ^ (-ν) * (ψ x) ^ p₁) =
            ∫ x, ((w x + εm) ^ (q - ν) - w x ^ q * (w x + εm) ^ (-ν)) * (ψ x) ^ p₁ := by
          rw [← integral_sub hint_wqn_ψ (int_Wpos_ps_cap u v hq0.le (le_max_right 1 q) (eP m)
            (by linarith : -ν ≤ 0) hp₁ hψ)]; exact iCa (eF fun _ ↦ by dsimp only [w, εm]; ring)
        have hm1 := mrl (sBmc hp₁ hψ (eF fun x ↦ m0 (wed0 _ _) (ps0 u v (eP m) x _))
          (int_wed_ps u v (eP m) (by linarith : -ν - 1 ≤ 0) (2 * R))) (half_pos hν0).le
        have h2' := le_sub_iff_add_le.2 (lipschitz_young_step ha hq0 hsol huv hν0 hν1.le hp₁2.le
          (eP m) hR (by linarith) hψ)
        have hE_half : (ν / 2) * (∫ x in B0 R, wed (u - v) x * (w x + εm) ^ (-ν - 1)) ≤
            c₁ * (∫ x, ((w x + εm) ^ (q - ν) - w x ^ q * (w x + εm) ^ (-ν)) * (ψ x) ^ p₁) +
              c₄ * ∫ x, ‖wgf a ψ x‖ ^ p₁ := by
          rw [← hdiff]; linarith [h1, h2b, hm1, h2', c₁_mul_Wpos_cap_le hq0 (by linarith : -ν ≤ 0)
            hp₁ hlow (eP m) hψ]
        refine le_of_mul_le_mul_left (hE_half.trans_eq ?_) (half_pos hν0); field_simp [hν0.ne']
      have hlhs : c₁ * ∫ x, w x ^ q * (φ x) ^ (2 : ℝ) ≤
          ∫ x, (srp q (u x) - srp q (v x)) * (φ x) ^ 2 := by
        simpa only [rZ, mul_one, rT] using c₁_mul_Wpos_cap_le hq0 le_rfl two_pos hlow one_pos hφ
      have hsq := lipschitz_caccioppoli_step ha hq0 hsol huv (ν := 0) (s := 2) (ε := 1) le_rfl
        le_rfl one_pos hφ
      simp only [zero_mul, zero_add, neg_zero, rZ, mul_one, rT, show (2 : ℝ) - 1 = 1 by norm_num,
        rO] at hsq
      have hAB := hlhs.trans (hsq.trans (mrl ((hhol.trans (mul_le_mul h2 hv
        (r0 (aNN fun x ↦ r0 (hU₂0 x) _) _) (r0 (bNN fun x ↦ m0 (wed0 _ _) (ps0 u v (eP m) x _))
          _))).trans (mrr (rpLE (bNN fun x ↦ m0 (wed0 _ _) (ps0 u v (eP m) x _)) hebd
        (by norm_num : (0 : ℝ) ≤ 1 / 2)) (m0 (r0 (iR0 _ _) _) (r0 hnn_int _)))) zero_le_two))
      have hinv := mrl hAB (inv_nonneg.2 hc₁.le); rw [inv_mul_cancel_left₀ hc₁.ne'] at hinv
      refine hinv.trans_eq ?_; simp only [← mul_assoc]; rw [mul_comm (c₁⁻¹) 2, ← div_eq_mul_inv]
    have ht_diff : Tendsto (fun m ↦ ∫ x, ((w x + eS m) ^ (q - ν) -
        w x ^ q * (w x + eS m) ^ (-ν)) * (ψ x) ^ p₁) atTop (𝓝 0) := by
      have h1 := tendsto_ps_mul_rpow_neg w hq0 hν0 (by linarith) (fun x ↦ (ψ x) ^ p₁)
        (fun x ↦ cp0 hψ x _) (asm_Wpos u v) ((rC hp₁.le).comp (cap_cont hψ)).aestronglyMeasurable
        (int_mul_cap hp₁ hψ (int_Wpos_rpow u v (by linarith)
          (by linarith [le_max_right (1 : ℝ) q]) (2 * R))) (fun x ↦ le_max_right _ _)
      have h2 := tendsto_setInt_ps_cap u v (α := q - ν) (s := p₁) (by linarith)
        (by linarith [le_max_right (1 : ℝ) q]) hp₁ hψ univ
      simp_rw [Measure.restrict_univ] at h2; have hsub := h2.sub h1; rw [sub_self] at hsub
      refine hsub.congr fun m ↦ ?_
      rw [← integral_sub (int_mul_cap hp₁ hψ (int_ps_pos u v (eP m) (by linarith : 0 ≤ q - ν)
        (by linarith [le_max_right (1 : ℝ) q]) (2 * R))) (int_Wpos_ps_cap u v hq0.le
        (le_max_right 1 q) (eP m) (by linarith : -ν ≤ 0) hp₁ hψ)]
      exact iCa (eF fun _ ↦ by dsimp only [w]; ring)
    have ht_rhs := (((tC (x := 2 / c₁)).mul ((rCt (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
        (((tC (x := 2 * c₁ / ν)).mul ht_diff).add (tC (x := (2 * c₄ / ν) * ∫ x, ‖wgf a ψ x‖ ^
        p₁))))).mul (tC (x := (∫ x, ‖wgf a φ x‖ ^ p₂) ^ (1 / p₂)))).mul
      ((rCt (by positivity : 0 ≤ (1 + ν) / (2 * q))).comp
        (tendsto_setInt_ps_cap u v hq0.le (le_max_right 1 q) two_pos hφ A))
    refine (ge_of_tendsto (ht_rhs.congr fun _ ↦ rfl) (eF hstep_m)).trans_eq ?_
    rw [mul_zero, zero_add, rmR (by positivity) (iR0 _ _), ← mul_assoc]
  refine ⟨?_, le_capProduct_of_forall ha hp₁ hp₂ hc₅ hfin₁ hfin₂ fun hψ hi₁ hφ hi₂ ↦
    rpow_ball_le_of_fixed u v hq0.le le_rfl (le_max_right 1 q) two_pos (m0 (m0 hc₅
      (r0 (iR0 _ _) _)) (r0 (iR0 _ _) _)) (div_pos (by linarith) (by positivity)) (by positivity)
      (by field_simp [hq0.ne']; ring) hφ (hfx hψ hi₁ hφ hi₂)⟩
  rw [show ∀ X : ℝ, c₅ * X * (∫ x in Ann (R / 2) R, Wpos u v x ^ q) ^ ((1 + ν) / (2 * q)) =
    (c₅ * (∫ x in Ann (R / 2) R, Wpos u v x ^ q) ^ ((1 + ν) / (2 * q))) * X by intro; ring]
  refine le_capProduct_of_forall ha hp₁ hp₂ (m0 hc₅ (r0 (aNN fun x ↦ wp0 u v x _) _))
    hfin₁ hfin₂ fun hψ hi₁ hφ hi₂ ↦ (sBmc two_pos hφ (eF fun x ↦ wp0 u v x _)
      (caccioppoli_two_scale_integrable hq u v R)).trans ((hfx hψ hi₁ hφ hi₂).trans
        ((mrl (rpLE (aNN fun x ↦ m0 (wp0 u v x _) (cp0 hφ x _))
          (setInt_ann_rpow_le u v hq0.le (le_max_right 1 q) two_pos hφ) (by positivity))
          (m0 (m0 hc₅ (r0 (iR0 _ _) _)) (r0 (iR0 _ _) _))).trans_eq (by ring)))

/-- Measure estimate for `q = 1`: the Lebesgue measure of `\{x \in B_{R/2} \mid v(x) < u(x)\}` is
bounded by `4\,\mathrm{cap}_{L,2}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R;`
`\mathbb{R}^n)`. -/
theorem caccioppoli_q_eq_one_measure {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {u v : WLqLoc a ha 1} (hsol : IsEntireSolution a ha 1 u v)
    (huv : (v : E n → ℝ) ≤ᵐ[volume] u) {R : ℝ} (hR : 0 < R)
    (hfin : eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ < ⊤) :
    volume {x ∈ ball (0 : E n) (R / 2) | v x < u x} ≤ ENNReal.ofReal
      (4 * condenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ) := by
  let B := B0 (n := n) (R / 2); let S := {x ∈ B | v x < u x}
  let F := fun m ↦ S.indicator fun y ↦
    ENNReal.ofReal (Wpos u v y * (Wpos u v y + eS m) ^ (-1 : ℝ))
  have hS : NullMeasurableSet S volume :=
    measurableSet_ball.nullMeasurableSet.inter ((asm_wLq v).nullMeasurableSet_lt (asm_wLq u))
  have ht_lim := lintegral_tendsto_of_tendsto_of_monotone (F := S.indicator 1) (fun m ↦
    ((asm_Wpos u v).mul (asm_ps u v (eS m) (-1))).aemeasurable.ennreal_ofReal.indicator₀ hS)
    (eF fun x m k hmk ↦ by
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx, Pi.mul_apply]
        have hk : eS k ≤ eS m := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
          (by exact_mod_cast Nat.add_le_add_right hmk 1)
        exact ENNReal.ofReal_le_ofReal (mrl (rpNP (ps_pos u v (eP k) x) (by linarith)
          (by norm_num : (-1 : ℝ) ≤ 0)) (le_max_right _ _))
      · simp only [indicator_of_notMem hx, le_rfl]) (eF fun x ↦ by
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx, Pi.one_apply, Pi.mul_apply]
        have hpos : 0 < u x - v x := sub_pos.2 hx.2
        have ht : Tendsto (fun m ↦ Wpos u v x * (Wpos u v x + eS m) ^ (-1 : ℝ)) atTop
            (𝓝 ((u x - v x) * (u x - v x + 0) ^ (-1 : ℝ))) := by
          simp_rw [Wpos, max_eq_left hpos.le]
          exact tC.mul ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).tendsto.comp
            (tC.add eT))
        rw [add_zero, Real.rpow_neg_one, mul_inv_cancel₀ hpos.ne'] at ht
        simpa only [Function.comp_def, ENNReal.ofReal_one] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
      · simp only [indicator_of_notMem hx, tendsto_const_nhds_iff])
  rw [lintegral_indicator_one₀ hS] at ht_lim; refine le_of_tendsto ht_lim (eF fun m ↦ ?_)
  have hlint : ∫⁻ x, F m x ≤ ∫⁻ x in B, ENNReal.ofReal
      ((srp 1 (u x) - srp 1 (v x)) * (Wpos u v x + eS m) ^ (-1 : ℝ)) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono_ae (huv.mono fun x hx ↦ ?_)
    by_cases hxS : x ∈ S
    · dsimp only [F]; rw [indicator_of_mem hxS, indicator_of_mem (hxS.1 : x ∈ B)]
      simp only [srp, signedRpow_one, Wpos, max_eq_left (sub_nonneg.2 hx), le_rfl]
    · simp only [F, indicator_of_notMem hxS, zero_le]
  rw [← ofReal_integral_eq_lintegral_ofReal ((caccioppoli_q_gt_zero_integrable_I one_pos u v
      (eP m) R).mono_set (ball_subset_ball (half_lt_self hR).le)) (ae_restrict_of_ae
      (huv.mono fun x hx ↦ m0 (sub_nonneg.2 (monotone_signedRpow one_pos hx))
      (ps0 u v (eP m) x _)))] at hlint
  have hE0 := m0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (bNN (r := R / 2) fun x ↦ m0 (wed0 (u - v) x) (ps0 u v (eP m) x (-2 : ℝ)))
  exact hlint.trans (ENNReal.ofReal_le_ofReal (by
    linarith [int_ball_young_le_four_cap ha one_pos hsol huv hR (eP m) hfin,
      condenserCap_nonneg a 2 (C0 (R / 2)) (B0 R)ᶜ]))

/-- When `v < u` almost everywhere, `caccioppoli_q_eq_one_measure` bounds the full ball measure
`\mathrm{vol}(B_{R/2})` (`(71)`--`(72)`). -/
theorem caccioppoli_q_eq_one_measure_of_ae_lt {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {u v : WLqLoc a ha 1}
    (hsol : IsEntireSolution a ha 1 u v) (huv : ∀ᵐ x ∂volume, v x < u x)
    {R : ℝ} (hR : 0 < R)
    (hfin : eCondenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ < ⊤) :
    volume (ball (0 : E n) (R / 2)) ≤ ENNReal.ofReal
      (4 * condenserCap a 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ) := by
  have heq : volume (B0 (n := n) (R / 2)) = volume {x ∈ B0 (n := n) (R / 2) | v x < u x} :=
    measure_congr (ae_eq_set.2 ⟨measure_mono_null (fun _ h ↦ not_lt.1 fun hh ↦ h.2 ⟨h.1, hh⟩)
      (by simpa [ae_iff, not_lt] using huv), by
      rw [show {x ∈ B0 (n := n) (R / 2) | v x < u x} \ B0 (n := n) (R / 2) = ∅ from by
        ext x; simp (config := { contextual := true }), measure_empty]⟩)
  rw [heq]; exact caccioppoli_q_eq_one_measure ha hsol (huv.mono fun _ h ↦ h.le) hR hfin

/-- Local integrability of `w^{1-\nu}` on Euclidean balls for `q = 1` and `0 < \nu < 1`. -/
theorem caccioppoli_q_eq_one_sublinear_integrable {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (u v : WLqLoc a ha 1) (r : ℝ) :
    IntegrableOn (fun x ↦ (max (u x - v x) 0) ^ (1 - ν)) (ball (0 : E n) r) volume :=
  int_Wpos_rpow u v (by linarith) (by linarith [le_max_left (1 : ℝ) 1]) r

/-- Homogeneous sublinear Caccioppoli inequality for `q = 1`, `0 < \nu < 1`, and `p = 2 / \nu`:
`\int_{B_{R/2}} w^{1-\nu} \le (p^2/(2\nu)) (\mathrm{cap}_{L,p})^{\nu}`
`\cdot (\int_{B_R \setminus B_{R/2}} w)^{1-\nu}`. -/
theorem caccioppoli_q_eq_one_sublinear {n : ℕ} {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    let p := 2 / ν; ∃ c : ℝ, 0 < c ∧
      ∀ (a : E n → Matrix (Fin n) (Fin n) ℝ) (ha : IsNonnegEllipticCoeff a) (u v : WLqLoc a ha 1),
        IsEntireSolution a ha 1 u v → (v : E n → ℝ) ≤ᵐ[volume] u → ∀ R : ℝ, 0 < R →
        eCondenserCap a p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ < ⊤ →
        (∫ x in ball (0 : E n) (R / 2), (max (u x - v x) 0) ^ (1 - ν)) ≤
          c * (condenserCap a p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ) ^ ν *
            (∫ x in ball (0 : E n) R \ ball (0 : E n) (R / 2), max (u x - v x) 0) ^ (1 - ν) := by
  intro p; have hp2 : 2 < p := by dsimp only [p]; rw [lt_div_iff₀ hν0]; linarith
  have hexp : (1 - ν) * (p / (p - 2)) = 1 := by
    rw [show p - 2 = 2 * (1 - ν) / ν by dsimp only [p]; field_simp [hν0.ne']]
    dsimp only [p]; field_simp [hν0.ne', (by linarith : 1 - ν ≠ 0)]
  refine ⟨p ^ 2 / (2 * ν * 1), by positivity, fun a ha u v hsol huv R hR hfin ↦ ?_⟩
  have hlow : ∀ᵐ x ∂volume, 1 * (Wpos u v x) ^ (1 : ℝ) ≤ srp 1 (u x) - srp 1 (v x) :=
    huv.mono fun _ h ↦ by
      rw [one_mul, rO, Wpos, max_eq_left (sub_nonneg.2 h), srp, signedRpow_one, signedRpow_one]
  simpa only [show 2 / p = ν by dsimp only [p]; field_simp [hν0.ne'],
    show (p - 2) / p = 1 - ν by dsimp only [p]; field_simp [hν0.ne'], rO] using
    cacc_annular_lim ha one_pos hν0 hν1 hp2 one_pos hexp zero_le_one (le_max_left 1 1)
      (by linarith) (by linarith [le_max_left (1 : ℝ) 1]) hsol huv hlow hR hfin

end Papers.arxiv_2106_08866
