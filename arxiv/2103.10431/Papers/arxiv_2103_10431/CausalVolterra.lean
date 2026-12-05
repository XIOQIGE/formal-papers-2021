module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Klibanov, V. A. Khoa, A. V. Smirnov,
   L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov, "Convexification
   inversion method for nonlinear SAR imaging with experimentally collected data",
   arXiv:2103.10431 (v1), https://arxiv.org/abs/2103.10431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10431.HyperbolicReduction

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Causal Volterra Existence for the Liouville Impulse Wave Equation

This module proves global existence and lightcone continuity of solutions to the causal Volterra
integral equation `IsCausalVolterraSolution p` for any continuous potential `p : ℝ → ℝ` via Picard
iteration on the forward lightcone `{q : ℝ × ℝ | |q.1| ≤ q.2}`, together with non-zero potential
witnesses, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_10431.exists_isCausalVolterraSolution`: existence of a solution `w` to
  `IsCausalVolterraSolution p w` that is continuous on `{q : ℝ × ℝ | |q.1| ≤ q.2}` for every
  continuous `p : ℝ → ℝ`.
* `Papers.arxiv_2103_10431.isCausalVolterraSolution_unit_potential`: non-zero constant potential
  witness `p ≡ 1`.
* `Papers.arxiv_2103_10431.isCausalVolterraSolution_sample_liouville`: non-trivial admissible
  Liouville potential witness from `sampleAdmissibleCoeff1D`.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.1, Remark 5
  (``, lines 676–693).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_10431

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Causal diamond geometry and affine reparametrization -/

private def cone : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| ≤ q.2}

private def subCone (T : ℝ) : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| ≤ q.2 ∧ q.2 ≤ T}

private lemma isClosed_cone : IsClosed cone :=
  isClosed_le continuous_fst.abs continuous_snd

private lemma diamond_bounds {y t ξ : ℝ} (hyt : |y| ≤ t)
    (hξ : ξ ∈ Icc ((y - t) / 2) ((y + t) / 2)) :
    |ξ| ≤ t - |y - ξ| ∧ t - |y - ξ| ≤ t ∧ |ξ| ≤ t := by
  have hy := abs_le.mp hyt
  have h1 : |ξ| + |y - ξ| ≤ t := by
    rcases abs_cases ξ with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (y - ξ) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hy.1, hy.2, hξ.1, hξ.2]
  have h2 : |ξ| ≤ t - |y - ξ| := by linarith
  have h3 : t - |y - ξ| ≤ t := sub_le_self t (abs_nonneg (y - ξ))
  exact ⟨h2, h3, h2.trans h3⟩

private def xiOf (q : ℝ × ℝ) (s : ℝ) : ℝ := (q.1 - q.2) / 2 + q.2 * s

private def innerLen (q : ℝ × ℝ) (ξ : ℝ) : ℝ := q.2 - |q.1 - ξ| - |ξ|

private def tauOf (q : ℝ × ℝ) (ξ r : ℝ) : ℝ := |ξ| + innerLen q ξ * r

private lemma xiOf_mem_Icc {q : ℝ × ℝ} (hq : q ∈ cone) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    xiOf q s ∈ Icc ((q.1 - q.2) / 2) ((q.1 + q.2) / 2) := by
  have ht : 0 ≤ q.2 := le_trans (abs_nonneg q.1) hq
  dsimp [xiOf]
  exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

private lemma tauOf_mem_cone_of_xi {q : ℝ × ℝ} (hq : q ∈ cone)
    {ξ : ℝ} (hξ : ξ ∈ Icc ((q.1 - q.2) / 2) ((q.1 + q.2) / 2))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : (ξ, tauOf q ξ r) ∈ cone := by
  have hlen : 0 ≤ innerLen q ξ := sub_nonneg.mpr (diamond_bounds hq hξ).1
  change |ξ| ≤ tauOf q ξ r
  dsimp [tauOf]
  nlinarith [hr.1]

private lemma intervalIntegral_affine_unit (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in a..b, f x = (b - a) * ∫ s in (0 : ℝ)..1, f (a + (b - a) * s) := by
  have h := intervalIntegral.smul_integral_comp_add_mul (f := f) (a := 0) (b := 1) (b - a) a
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at h
  exact h.symm

private lemma outer_integral_reparam (g : ℝ → ℝ) (q : ℝ × ℝ) :
    ∫ ξ in ((q.1 - q.2) / 2)..((q.1 + q.2) / 2), g ξ =
      q.2 * ∫ s in (0 : ℝ)..1, g (xiOf q s) := by
  rw [intervalIntegral_affine_unit]
  have hlen : (q.1 + q.2) / 2 - (q.1 - q.2) / 2 = q.2 := by ring
  simp [hlen, xiOf]

private lemma inner_integral_reparam (h : ℝ → ℝ) (q : ℝ × ℝ) (ξ : ℝ) :
    ∫ τ in (|ξ|)..(q.2 - |q.1 - ξ|), h τ =
      innerLen q ξ * ∫ r in (0 : ℝ)..1, h (tauOf q ξ r) := by
  rw [intervalIntegral_affine_unit]; rfl

/-! ### Continuity of parametric unit-interval integrals and the Volterra operator -/

private lemma continuousOn_intervalIntegral_unit {X : Type*} [MetricSpace X] [ProperSpace X]
    {S : Set X} (hS : IsClosed S) {f : X → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..1, f x t) S := by
  intro x₀ hx₀
  let K : Set X := S ∩ Metric.closedBall x₀ 1
  have hK : IsCompact K := (isCompact_closedBall x₀ 1).inter_left hS
  have hK_mem : K ∈ 𝓝[S] x₀ := Filter.inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x₀ zero_lt_one))
  obtain ⟨C, hC⟩ := ((hK.prod isCompact_Icc).image_of_continuousOn
    (continuous_norm.comp_continuousOn
      (hf.mono (Set.prod_mono inter_subset_left Subset.rfl)))).bddAbove
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hcont : ContinuousOn (f x) (Icc 0 1) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hx, ht⟩
    rw [uIoc_of_le zero_le_one]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hK_mem] with x hx
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact hC ⟨(x, t), ⟨hx, Ioc_subset_Icc_self ht⟩, rfl⟩
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    exact (hf.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht'⟩) x₀ hx₀

private def volterraOp (p : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.2 < |q.1| then 0
  else (1 / 2) *
    ∫ ξ in ((q.1 - q.2) / 2)..((q.1 + q.2) / 2),
      p ξ * ∫ τ in (|ξ|)..(q.2 - |q.1 - ξ|), v (ξ, τ)

private lemma continuousOn_innerIntegral_fixed {v : ℝ × ℝ → ℝ} (hv : ContinuousOn v cone)
    {q : ℝ × ℝ} (hq : q ∈ cone) :
    ContinuousOn (fun ξ ↦ ∫ τ in (|ξ|)..(q.2 - |q.1 - ξ|), v (ξ, τ))
      (Icc ((q.1 - q.2) / 2) ((q.1 + q.2) / 2)) := by
  let S : Set ℝ := Icc ((q.1 - q.2) / 2) ((q.1 + q.2) / 2)
  let f : ℝ → ℝ → ℝ := fun ξ r ↦ v (ξ, tauOf q ξ r)
  have hmap_cont : Continuous (fun z : ℝ × ℝ ↦ (z.1, tauOf q z.1 z.2)) := by
    dsimp [tauOf, innerLen]; fun_prop
  have hf_cont : ContinuousOn (Function.uncurry f) (S ×ˢ Icc (0 : ℝ) 1) :=
    hv.comp hmap_cont.continuousOn fun ⟨ξ, r⟩ ⟨hξ, hr⟩ ↦ tauOf_mem_cone_of_xi hq hξ hr
  have hint_cont : ContinuousOn (fun ξ ↦ ∫ r in (0 : ℝ)..1, f ξ r) S :=
    continuousOn_intervalIntegral_unit isClosed_Icc hf_cont
  have hlen_cont : Continuous (fun ξ ↦ innerLen q ξ) := by dsimp [innerLen]; fun_prop
  exact (hlen_cont.continuousOn.mul hint_cont).congr fun ξ _ ↦
    inner_integral_reparam (fun τ ↦ v (ξ, τ)) q ξ

private lemma continuousOn_volterraOp (p : ℝ → ℝ) (hp : Continuous p)
    {v : ℝ × ℝ → ℝ} (hv : ContinuousOn v cone) : ContinuousOn (volterraOp p v) cone := by
  let S₁ : Set ((ℝ × ℝ) × ℝ) := cone ×ˢ Icc (0 : ℝ) 1
  let F₁ : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun x r ↦ v (xiOf x.1 x.2, tauOf x.1 (xiOf x.1 x.2) r)
  have hxi_cont : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ xiOf x.1 x.2) := by dsimp [xiOf]; fun_prop
  have hlen_cont : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ innerLen x.1 (xiOf x.1 x.2)) := by
    dsimp [innerLen, xiOf]; fun_prop
  have hmap₁ : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ ↦
      (xiOf z.1.1 z.1.2, tauOf z.1.1 (xiOf z.1.1 z.1.2) z.2)) := by
    dsimp [tauOf, innerLen, xiOf]; fun_prop
  have hF₁_cont : ContinuousOn (Function.uncurry F₁) (S₁ ×ˢ Icc (0 : ℝ) 1) :=
    hv.comp hmap₁.continuousOn fun ⟨⟨q, s⟩, r⟩ ⟨⟨hq, hs⟩, hr⟩ ↦
      tauOf_mem_cone_of_xi hq (xiOf_mem_Icc hq hs) hr
  have hI₁_cont : ContinuousOn (fun x : (ℝ × ℝ) × ℝ ↦ ∫ r in (0 : ℝ)..1, F₁ x r) S₁ :=
    continuousOn_intervalIntegral_unit (isClosed_cone.prod isClosed_Icc) hF₁_cont
  let F₂ : ℝ × ℝ → ℝ → ℝ := fun q s ↦
    p (xiOf q s) * (innerLen q (xiOf q s) * ∫ r in (0 : ℝ)..1, F₁ (q, s) r)
  have hF₂_cont : ContinuousOn (Function.uncurry F₂) (cone ×ˢ Icc (0 : ℝ) 1) :=
    ((hp.comp hxi_cont).continuousOn).mul (hlen_cont.continuousOn.mul hI₁_cont)
  have hI₂_cont : ContinuousOn (fun q ↦ ∫ s in (0 : ℝ)..1, F₂ q s) cone :=
    continuousOn_intervalIntegral_unit isClosed_cone hF₂_cont
  have hprod_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (1 / 2) * q.2 * ∫ s in (0 : ℝ)..1, F₂ q s)
      cone := ((continuous_const.mul continuous_snd).continuousOn).mul hI₂_cont
  refine hprod_cont.congr fun q hq ↦ ?_
  have hnot : ¬ q.2 < |q.1| := not_lt.mpr (show |q.1| ≤ q.2 from hq)
  rw [volterraOp, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, outer_integral_reparam, ← mul_assoc]
  have hint_eq :
      (∫ s in (0 : ℝ)..1,
        p (xiOf q s) * ∫ τ in (|xiOf q s|)..(q.2 - |q.1 - xiOf q s|), v (xiOf q s, τ)) =
      ∫ s in (0 : ℝ)..1, F₂ q s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [F₂, F₁]
    rw [inner_integral_reparam (fun τ ↦ v (xiOf q s, τ)) q (xiOf q s)]
  rw [hint_eq]

/-! ### Picard iteration, factorial bounds, and uniform convergence -/

private def picardTerm (p : ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0, q => if q.2 < |q.1| then 0 else 1 / 2
  | n + 1, q => volterraOp p (picardTerm p n) q

private lemma picardTerm_eq_zero_of_lt_abs (p : ℝ → ℝ) (n : ℕ) {q : ℝ × ℝ}
    (hq : q.2 < |q.1|) : picardTerm p n q = 0 := by
  cases n <;> simp [picardTerm, volterraOp, hq]

private lemma continuousOn_picardTerm (p : ℝ → ℝ) (hp : Continuous p) :
    ∀ n : ℕ, ContinuousOn (picardTerm p n) cone
  | 0 => (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (1 / 2 : ℝ)) cone).congr
      fun q hq ↦ by simp [picardTerm, not_lt.mpr (show |q.1| ≤ q.2 from hq)]
  | n + 1 => continuousOn_volterraOp p hp (continuousOn_picardTerm p hp n)

private lemma intervalIntegral_pow (a b : ℝ) (n : ℕ) :
    ∫ τ in a..b, τ ^ n = (b ^ (n + 1) - a ^ (n + 1)) / (n + 1 : ℝ) := by
  have hderiv : ∀ τ ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / (n + 1 : ℝ)) (τ ^ n) τ := fun τ _ ↦ by
    have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
    convert (hasDerivAt_pow (n + 1) τ).div_const (n + 1 : ℝ) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hpos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderiv ((continuous_pow n).intervalIntegrable a b)]
  ring

private lemma intervalIntegral_pow_le {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (n : ℕ) : ∫ τ in a..b, τ ^ n ≤ t ^ (n + 1) / (n + 1 : ℝ) := by
  rw [intervalIntegral_pow]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (pow_nonneg ha (n + 1))).trans (pow_le_pow_left₀ (ha.trans hab) hbt (n + 1)))
    (by positivity)

private lemma exists_bound_on_Icc {p : ℝ → ℝ} (hp : Continuous p) (T : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ ξ ∈ Icc (-T) T, |p ξ| ≤ P := by
  obtain ⟨P₀, hP₀⟩ := (isCompact_Icc.image hp.abs).bddAbove
  exact ⟨max P₀ 0, le_max_right _ _, fun ξ hξ ↦ le_trans (hP₀ ⟨ξ, hξ, rfl⟩) (le_max_left _ _)⟩

private lemma picardTerm_bound {p : ℝ → ℝ} (hp : Continuous p) {T P : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ ξ ∈ Icc (-T) T, |p ξ| ≤ P) :
    ∀ n : ℕ, ∀ q ∈ subCone T,
      |picardTerm p n q| ≤ (1 / 2) * ((max 1 (P * T / 2)) * q.2) ^ n / (Nat.factorial n : ℝ) := by
  set A := max 1 (P * T / 2)
  have hA : 0 ≤ A := le_trans zero_le_one (le_max_left _ _)
  intro n
  induction n with
  | zero =>
    rintro ⟨y, t⟩ ⟨hyt, _⟩
    simp [picardTerm, not_lt.mpr hyt]
  | succ n ih =>
    rintro ⟨y, t⟩ ⟨hyt, htT⟩
    have ht0 : 0 ≤ t := le_trans (abs_nonneg y) hyt
    have hnot : ¬ t < |y| := not_lt.mpr hyt
    rw [picardTerm, volterraOp, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    set C : ℝ := (1 / 2) * A ^ n / (Nat.factorial n : ℝ)
    have hC : 0 ≤ C := by positivity
    have houter_le : (y - t) / 2 ≤ (y + t) / 2 := by linarith
    have hint_bnd : ∀ ξ ∈ uIoc ((y - t) / 2) ((y + t) / 2),
        ‖p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), picardTerm p n (ξ, τ)‖ ≤
          P * (C * (t ^ (n + 1) / (n + 1 : ℝ))) := fun ξ hξ ↦ by
      rw [uIoc_of_le houter_le] at hξ
      have hd := diamond_bounds hyt ⟨hξ.1.le, hξ.2⟩
      have hξT : ξ ∈ Icc (-T) T := abs_le.mp (hd.2.2.trans htT)
      have hint_τ : IntervalIntegrable (fun τ ↦ picardTerm p n (ξ, τ))
          volume (|ξ|) (t - |y - ξ|) := by
        refine ((continuousOn_picardTerm p hp n).comp
          (continuous_const.prodMk continuous_id).continuousOn ?_).intervalIntegrable
        intro τ hτ
        rw [uIcc_of_le hd.1] at hτ
        exact hτ.1
      have h1 : ‖∫ τ in (|ξ|)..(t - |y - ξ|), picardTerm p n (ξ, τ)‖ ≤
          ∫ τ in (|ξ|)..(t - |y - ξ|), ‖picardTerm p n (ξ, τ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hd.1
      have h2 : (∫ τ in (|ξ|)..(t - |y - ξ|), ‖picardTerm p n (ξ, τ)‖) ≤
          ∫ τ in (|ξ|)..(t - |y - ξ|), C * τ ^ n := by
        refine intervalIntegral.integral_mono_on hd.1 hint_τ.norm
          ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _) fun τ hτ ↦ ?_
        have hτ_sub : (ξ, τ) ∈ subCone T := ⟨hτ.1, hτ.2.trans (hd.2.1.trans htT)⟩
        rw [Real.norm_eq_abs]
        exact (ih (ξ, τ) hτ_sub).trans_eq (by
          dsimp [C]; rw [mul_pow]; ring)
      have h3 : (∫ τ in (|ξ|)..(t - |y - ξ|), C * τ ^ n) ≤
          C * (t ^ (n + 1) / (n + 1 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral_pow_le (abs_nonneg ξ) hd.1 hd.2.1 n) hC
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hP ξ hξT) (h1.trans (h2.trans h3)) (norm_nonneg _) hP0
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const hint_bnd
    have hlen : |(y + t) / 2 - (y - t) / 2| = t := by
      rw [show (y + t) / 2 - (y - t) / 2 = t by ring, abs_of_nonneg ht0]
    rw [hlen] at houter
    have hPT : P * t / 2 ≤ A := by
      have hle : P * t / 2 ≤ P * T / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htT hP0) (by norm_num)
      exact hle.trans (le_max_right _ _)
    have htot : |(1 / 2 : ℝ) * ∫ ξ in ((y - t) / 2)..((y + t) / 2),
        p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), picardTerm p n (ξ, τ)| ≤
        (1 / 2) * (P * (C * (t ^ (n + 1) / (n + 1 : ℝ))) * t) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left houter (by norm_num)
    refine htot.trans ?_
    have hfact : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne_fact : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hne_succ : (n + 1 : ℝ) ≠ 0 := by positivity
    calc
      (1 / 2) * (P * (C * (t ^ (n + 1) / (n + 1 : ℝ))) * t)
          = (1 / 2) * (P * t / 2) *
              (A ^ n * t ^ (n + 1) / ((n + 1 : ℝ) * (Nat.factorial n : ℝ))) := by
            dsimp [C]; field_simp [hne_fact, hne_succ]
      _ ≤ (1 / 2) * A * (A ^ n * t ^ (n + 1) / ((n + 1 : ℝ) * (Nat.factorial n : ℝ))) := by
            gcongr
      _ = (1 / 2) * (A * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
            rw [hfact, mul_pow, pow_succ' A n]; ring

private def picardSum (p : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := ∑' n : ℕ, picardTerm p n q

private lemma continuousOn_picardSum_subCone (p : ℝ → ℝ) (hp : Continuous p) (T : ℝ) :
    ContinuousOn (picardSum p) (subCone T) := by
  obtain ⟨P, hP0, hP⟩ := exists_bound_on_Icc hp T
  set A := max 1 (P * T / 2)
  have hA : 0 ≤ A := le_trans zero_le_one (le_max_left _ _)
  let u : ℕ → ℝ := fun n ↦ (1 / 2) * (A * T) ^ n / (Nat.factorial n : ℝ)
  have hu : Summable u := by
    convert (Real.summable_pow_div_factorial (A * T)).mul_left (1 / 2) using 1
    ext n; dsimp [u]; ring
  refine continuousOn_tsum (fun n ↦ (continuousOn_picardTerm p hp n).mono fun _ hq ↦ hq.1)
    hu fun n q hq ↦ ?_
  rw [Real.norm_eq_abs]
  refine (picardTerm_bound hp hP0 hP n q hq).trans ?_
  have hq0 : 0 ≤ q.2 := le_trans (abs_nonneg q.1) hq.1
  dsimp [u, A]
  gcongr
  exact hq.2

private lemma continuousOn_picardSum (p : ℝ → ℝ) (hp : Continuous p) :
    ContinuousOn (picardSum p) cone := by
  intro q₀ hq₀
  have hsub := continuousOn_picardSum_subCone p hp (q₀.2 + 1)
  have hq₀_sub : q₀ ∈ subCone (q₀.2 + 1) := ⟨hq₀, by linarith⟩
  let U : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iio (q₀.2 + 1)
  have hU_mem : U ∈ 𝓝 q₀ := (isOpen_Iio.preimage continuous_snd).mem_nhds (by simp)
  have hcont_inter : ContinuousWithinAt (picardSum p) (cone ∩ U) q₀ :=
    (hsub q₀ hq₀_sub).mono fun q hq ↦ ⟨hq.1, hq.2.le⟩
  exact (continuousWithinAt_inter' (nhdsWithin_le_nhds hU_mem)).mp hcont_inter

private lemma isCausalVolterraSolution_picardSum (p : ℝ → ℝ) (hp : Continuous p) :
    IsCausalVolterraSolution p (picardSum p) := by
  have hsupp : ∀ q : ℝ × ℝ, q.2 < |q.1| → picardSum p q = 0 := fun q hq ↦ by
    simp [picardSum, picardTerm_eq_zero_of_lt_abs p _ hq]
  rw [isCausalVolterraSolution_iff]
  refine ⟨hsupp, fun y t ↦ ?_⟩
  rcases lt_or_ge t |y| with hlt | hle
  · rw [hsupp (y, t) hlt, heavisideStep_of_neg (sub_neg.mpr hlt), zero_div, zero_add,
      causalVolterra_integral_eq_zero_of_lt_abs p hsupp hlt, mul_zero]
  · obtain ⟨P, hP0, hP⟩ := exists_bound_on_Icc hp t
    set A := max 1 (P * t / 2)
    have hA : 0 ≤ A := le_trans zero_le_one (le_max_left _ _)
    let u : ℕ → ℝ := fun n ↦ (1 / 2) * (A * t) ^ n / (Nat.factorial n : ℝ)
    have hu : Summable u := by
      convert (Real.summable_pow_div_factorial (A * t)).mul_left (1 / 2) using 1
      ext n; dsimp [u]; ring
    have hbnd_sub : ∀ n : ℕ, ∀ q ∈ subCone t, ‖picardTerm p n q‖ ≤ u n := fun n q hq ↦ by
      rw [Real.norm_eq_abs]
      refine (picardTerm_bound hp hP0 hP n q hq).trans ?_
      have hq0 : 0 ≤ q.2 := le_trans (abs_nonneg q.1) hq.1
      dsimp [u, A]
      gcongr
      exact hq.2
    have hsumm_sub : ∀ q ∈ subCone t, Summable (fun n ↦ picardTerm p n q) := fun q hq ↦
      .of_norm_bounded hu fun n ↦ hbnd_sub n q hq
    have houter_le : (y - t) / 2 ≤ (y + t) / 2 := by linarith [abs_nonneg y, hle]
    have hinner_sum : ∀ ξ ∈ Icc ((y - t) / 2) ((y + t) / 2),
        HasSum (fun n ↦ p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), picardTerm p n (ξ, τ))
          (p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), picardSum p (ξ, τ)) := fun ξ hξ ↦ by
      have hd := diamond_bounds hle hξ
      refine HasSum.mul_left (p ξ) ?_
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ ↦ u n) ?_ ?_ (Filter.Eventually.of_forall fun _ _ ↦ hu)
        intervalIntegrable_const ?_
      · intro n
        refine ((continuousOn_picardTerm p hp n).comp
          (continuous_const.prodMk continuous_id).continuousOn ?_).aestronglyMeasurable
          measurableSet_uIoc
        intro τ hτ
        rw [uIoc_of_le hd.1] at hτ
        exact hτ.1.le
      · intro n
        refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
        rw [uIoc_of_le hd.1] at hτ
        exact hbnd_sub n (ξ, τ) ⟨hτ.1.le, hτ.2.trans hd.2.1⟩
      · refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
        rw [uIoc_of_le hd.1] at hτ
        exact (hsumm_sub (ξ, τ) ⟨hτ.1.le, hτ.2.trans hd.2.1⟩).hasSum
    have houter_sum :
        HasSum (fun n ↦ ∫ ξ in ((y - t) / 2)..((y + t) / 2),
            p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), picardTerm p n (ξ, τ))
          (∫ ξ in ((y - t) / 2)..((y + t) / 2),
            p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), picardSum p (ξ, τ)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ ↦ (P * t) * u n) ?_ ?_ (Filter.Eventually.of_forall fun _ _ ↦ hu.mul_left _)
        intervalIntegrable_const ?_
      · intro n
        have hcont_in := continuousOn_innerIntegral_fixed
          (continuousOn_picardTerm p hp n) (show (y, t) ∈ cone from hle)
        have hcont_g := hp.continuousOn.mul hcont_in
        rw [← uIcc_of_le houter_le] at hcont_g
        exact (hcont_g.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · intro n
        refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
        rw [uIoc_of_le houter_le] at hξ
        have hξ_Icc : ξ ∈ Icc ((y - t) / 2) ((y + t) / 2) := ⟨hξ.1.le, hξ.2⟩
        have hd := diamond_bounds hle hξ_Icc
        have hξT : ξ ∈ Icc (-t) t := abs_le.mp hd.2.2
        have hint_le : ‖∫ τ in (|ξ|)..(t - |y - ξ|), picardTerm p n (ξ, τ)‖ ≤ u n * t := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := |ξ|) (b := t - |y - ξ|) (C := u n) fun τ hτ ↦ by
              rw [uIoc_of_le hd.1] at hτ
              exact hbnd_sub n (ξ, τ) ⟨hτ.1.le, hτ.2.trans hd.2.1⟩
          have hlen_in : abs ((t - |y - ξ|) - |ξ|) ≤ t := by
            rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]
            linarith [abs_nonneg ξ, hd.2.1]
          exact h1.trans (mul_le_mul_of_nonneg_left hlen_in (le_trans (norm_nonneg _)
            (hbnd_sub n (y, t) ⟨hle, le_rfl⟩)))
        rw [norm_mul, Real.norm_eq_abs]
        calc
          |p ξ| * ‖∫ τ in (|ξ|)..(t - |y - ξ|), picardTerm p n (ξ, τ)‖
              ≤ P * (u n * t) := mul_le_mul (hP ξ hξT) hint_le (norm_nonneg _) hP0
          _ = (P * t) * u n := by ring
      · refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
        rw [uIoc_of_le houter_le] at hξ
        exact hinner_sum ξ ⟨hξ.1.le, hξ.2⟩
    have hsucc_sum : HasSum (fun n ↦ picardTerm p (n + 1) (y, t))
        ((1 / 2) * ∫ ξ in ((y - t) / 2)..((y + t) / 2),
          p ξ * ∫ τ in (|ξ|)..(t - |y - ξ|), picardSum p (ξ, τ)) := by
      have hmul := houter_sum.mul_left (1 / 2)
      have hnot : ¬ t < |y| := not_lt.mpr hle
      simpa [picardTerm, volterraOp, hnot] using hmul
    rw [picardSum, (hsumm_sub (y, t) ⟨hle, le_rfl⟩).tsum_eq_zero_add, hsucc_sum.tsum_eq,
      heavisideStep_of_nonneg (sub_nonneg.mpr hle)]
    simp [picardTerm, not_lt.mpr hle]

/-! ### Main existence theorem and non-zero potential witnesses -/

/-- Global existence and forward-lightcone continuity of a solution to the causal Volterra
integral equation `IsCausalVolterraSolution p` for any continuous potential `p : ℝ → ℝ`. -/
theorem exists_isCausalVolterraSolution (p : ℝ → ℝ) (hp : Continuous p) :
    ∃ w : ℝ × ℝ → ℝ, IsCausalVolterraSolution p w ∧ ContinuousOn w {q : ℝ × ℝ | |q.1| ≤ q.2} :=
  ⟨picardSum p, isCausalVolterraSolution_picardSum p hp, continuousOn_picardSum p hp⟩

/-- Non-zero constant potential witness `p ≡ 1` for `IsCausalVolterraSolution`. -/
theorem isCausalVolterraSolution_unit_potential :
    ∃ w : ℝ × ℝ → ℝ,
      IsCausalVolterraSolution (fun _ ↦ (1 : ℝ)) w ∧
        ContinuousOn w {q : ℝ × ℝ | |q.1| ≤ q.2} :=
  exists_isCausalVolterraSolution (fun _ ↦ (1 : ℝ)) continuous_const

/-- Non-trivial admissible Liouville potential witness for `IsCausalVolterraSolution`, derived from
`sampleAdmissibleCoeff1D`. -/
theorem isCausalVolterraSolution_sample_liouville :
    ∃ w : ℝ × ℝ → ℝ,
      IsCausalVolterraSolution
        (liouvillePotential sampleAdmissibleCoeff1D
          isAdmissibleCoeff1D_sampleAdmissibleCoeff1D.1) w ∧
        ContinuousOn w {q : ℝ × ℝ | |q.1| ≤ q.2} :=
  exists_isCausalVolterraSolution _
    (contDiff_liouvillePotential sampleAdmissibleCoeff1D
      isAdmissibleCoeff1D_sampleAdmissibleCoeff1D.1).continuous

end Papers.arxiv_2103_10431
