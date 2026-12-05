module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06065.SlabDecay
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted Poincaré Inequalities on the Finite Slab (`l:poincare`)

This module proves Lemma `l:poincare` (`\eqref{e:poincare1}`, `\eqref{e:poincare2}`) of
`arXiv:2102.06065`: weighted Poincaré inequalities bounding `∫ ṽ_x f²` (and `|∫ ṽ_x f²|`) and
`∫ |ṽ| f²` by `(C_K |χ| (1 + σ²) / θ) (∫ u f² + ∫ |f_x|²)` for both `H¹_per([-a, a])`
(`TauCeti.W1p` with matching endpoint traces) and `C¹` periodic test functions on `[-a, a]`.

## Main declarations

- `slab_poincare`, `slab_poincare_abs`: weighted Poincaré inequalities `\eqref{e:poincare1}` and
  `\eqref{e:poincare2}` on `H¹_per([-a, a])` (`TauCeti.W1p` with equal endpoint traces).
- `slab_poincare_c1`, `slab_poincare_c1_abs`: weighted Poincaré inequalities for `C¹` periodic
  functions on `[-a, a]`.

## Source correspondence

- `negative_chemo.tex`: `\label{l:poincare}`,
  `\eqref{e:poincare1}`, `\eqref{e:poincare2}` (`slab_poincare`, `slab_poincare_c1`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter MeasureTheory Metric Real Set Topology

private lemma sq_integral_le_sub_mul_integral_sq_ii {l r : ℝ} (hlr : l ≤ r) {f : ℝ → ℝ}
    (hf1 : IntervalIntegrable f volume l r)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume l r) :
    (∫ x in l..r, f x) ^ 2 ≤ (r - l) * ∫ x in l..r, f x ^ 2 := by
  rcases eq_or_lt_of_le hlr with rfl | hlt
  · simp
  have hrl : 0 < r - l := sub_pos.mpr hlt
  set I : ℝ := ∫ x in l..r, f x; set c : ℝ := I / (r - l)
  have hnn : 0 ≤ ∫ x in l..r, (f x - c) ^ 2 :=
    intervalIntegral.integral_nonneg (μ := volume) hlr fun _ _ ↦ sq_nonneg _
  have hexpand : ∫ x in l..r, (f x - c) ^ 2 =
      (∫ x in l..r, f x ^ 2) - 2 * c * I + c ^ 2 * (r - l) := by
    rw [show (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x ^ 2 - (2 * c) * f x) + c ^ 2 by ext; ring,
      intervalIntegral.integral_add (hf2.sub (hf1.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul, I]; ring
  rw [hexpand] at hnn
  have hident : 2 * c * I - c ^ 2 * (r - l) = I ^ 2 / (r - l) := by
    simp only [c]; field_simp [hrl.ne']; ring
  linarith [(div_le_iff₀ hrl).mp (show I ^ 2 / (r - l) ≤ ∫ x in l..r, f x ^ 2 by linarith)]

private lemma ac_sq_le_two_mul_integral_sq_add_deriv_sq_of_mem {a p q : ℝ}
    (hp1 : p ∈ Icc (-a) a) (hp2 : p + 1 ∈ Icc (-a) a) (hq : q ∈ Icc p (p + 1))
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc (-a) a))
    (hg'_int1 : IntervalIntegrable g' volume (-a) a)
    (hg'_int2 : IntervalIntegrable (fun t ↦ g' t ^ 2) volume (-a) a)
    (hg_ftc : ∀ x y, x ∈ Icc (-a) a → y ∈ Icc (-a) a → ∫ t in x..y, g' t = g y - g x) :
    g q ^ 2 ≤ 2 * (∫ x in p..(p + 1), g x ^ 2) + 2 * (∫ x in p..(p + 1), g' x ^ 2) := by
  have hp : p ≤ p + 1 := by linarith
  have ha : -a ≤ a := hp1.1.trans (hp.trans hp2.2)
  have hsubp : Icc p (p + 1) ⊆ Icc (-a) a := fun _ hx ↦ ⟨hp1.1.trans hx.1, hx.2.trans hp2.2⟩
  have hsub_u : uIcc p (p + 1) ⊆ uIcc (-a) a := by
    rw [uIcc_of_le hp, uIcc_of_le ha]; exact hsubp
  have hg'_int1_p : IntervalIntegrable g' volume p (p + 1) := hg'_int1.mono_set hsub_u
  have hg'_int2_p : IntervalIntegrable (fun t ↦ g' t ^ 2) volume p (p + 1) :=
    hg'_int2.mono_set hsub_u
  have hpt : ∀ x ∈ Icc p (p + 1),
      g q ^ 2 ≤ 2 * g x ^ 2 + 2 * ∫ t in p..(p + 1), g' t ^ 2 := fun x hx ↦ by
    set l : ℝ := min q x; set r : ℝ := max q x
    have hlr : l ≤ r := min_le_max
    have hsub : Icc l r ⊆ Icc p (p + 1) := fun _ ht ↦
      ⟨(le_min hq.1 hx.1).trans ht.1, ht.2.trans (max_le hq.2 hx.2)⟩
    have hsub_u' : uIcc l r ⊆ uIcc p (p + 1) := by rw [uIcc_of_le hlr, uIcc_of_le hp]; exact hsub
    have hftc : ∫ t in l..r, g' t = g r - g l :=
      hg_ftc l r (hsubp ⟨le_min hq.1 hx.1, (min_le_left _ _).trans hq.2⟩)
        (hsubp ⟨hq.1.trans (le_max_left _ _), max_le hq.2 hx.2⟩)
    have hdiff_sq : (g q - g x) ^ 2 = (∫ t in l..r, g' t) ^ 2 := by
      rw [hftc]; rcases le_total q x with hqx | hxq
      · simp only [l, r, min_eq_left hqx, max_eq_right hqx]; ring
      · simp only [l, r, min_eq_right hxq, max_eq_left hxq]
    have hcs := sq_integral_le_sub_mul_integral_sq_ii hlr (hg'_int1_p.mono_set hsub_u')
      (hg'_int2_p.mono_set hsub_u')
    have hrl_le : r - l ≤ 1 := by linarith [le_min hq.1 hx.1, max_le hq.2 hx.2]
    have h1 : 0 ≤ ∫ t in p..l, g' t ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) (le_min hq.1 hx.1) fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ t in r..(p + 1), g' t ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) (max_le hq.2 hx.2) fun _ _ ↦ sq_nonneg _
    have hI1 : IntervalIntegrable (fun t ↦ g' t ^ 2) volume p l := hg'_int2_p.mono_set <| by
      rw [uIcc_of_le (le_min hq.1 hx.1), uIcc_of_le hp]
      exact Icc_subset_Icc_right ((min_le_left q x).trans hq.2)
    have hI2 : IntervalIntegrable (fun t ↦ g' t ^ 2) volume l r := hg'_int2_p.mono_set hsub_u'
    have hI3 : IntervalIntegrable (fun t ↦ g' t ^ 2) volume r (p + 1) := hg'_int2_p.mono_set <| by
      rw [uIcc_of_le (max_le hq.2 hx.2), uIcc_of_le hp]
      exact Icc_subset_Icc_left (hq.1.trans (le_max_left q x))
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) hI1 hI2
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hI1.trans hI2) hI3
    have hint_nn : 0 ≤ ∫ t in l..r, g' t ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) hlr fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (g q - 2 * g x)]
  have hIf2 : IntervalIntegrable (fun x ↦ 2 * g x ^ 2) volume p (p + 1) :=
    (((hg_cont.mono hsubp).pow 2).intervalIntegrable_of_Icc hp).const_mul 2
  have hint := intervalIntegral.integral_mono_on (μ := volume) hp
    intervalIntegrable_const
    (hIf2.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hIf2
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hint
  simp only [smul_eq_mul] at hint
  rw [show p + 1 - p = 1 by ring, one_mul] at hint
  linarith

private lemma slabAdvection_pointwise_decay {K : ℝ → ℝ} {χ σ a θ c μ : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hμ : 0 < μ) (hχσ : |χ| / σ ≤ 1 / 16)
    (hθ_pos : 0 < θ) (hsol : IsSlabSolution K χ σ a 1 θ c u)
    (hdec : ∀ x ∈ Icc 0 a, u x ≤ θ * Real.exp (-μ * x)) {x : ℝ} (hx : x ∈ Icc 0 a) :
    |slabAdvection K χ σ a u x| ≤
      |χ| * ((1 / 2) * θ * Real.exp (-(μ / 2) * x) + 2 * kernelAntideriv K (x / (2 * σ))) := by
  have hχσ_lt : χ / σ < 1 / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self χ) hσ.le).trans_lt (by linarith)
  have hMu : max 1 (1 - χ / σ)⁻¹ ≤ 2 :=
    max_le (by norm_num) ((inv_le_comm₀ (by linarith) two_pos).mpr (by linarith))
  have h_ext_bd : ∀ z, 0 ≤ slabExt a u z ∧ slabExt a u z ≤ 2 := fun z ↦ by
    have h := slabExt_le_upper_bound hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol z
    exact ⟨h.1, h.2.trans hMu⟩
  have hM_abs : ∀ z, |slabExt a u z| ≤ 2 := fun z ↦ by
    rw [abs_of_nonneg (h_ext_bd z).1]; exact (h_ext_bd z).2
  rw [slabAdvection_def, advection_eq_integral_Ioi hK hσ hsol.continuous_slabExt ⟨2, hM_abs⟩ x,
    abs_mul]
  have hint_diff : IntegrableOn
      (fun y ↦ |scaledKernel K σ y * (slabExt a u (x - y) - slabExt a u (x + y))|)
      (Ioi 0) volume :=
    ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const 4).mono'
      (continuous_abs.comp_aestronglyMeasurable
        ((integrable_scaledKernel hK hσ).aestronglyMeasurable.restrict.mul
          ((hsol.continuous_slabExt.comp (continuous_const.sub continuous_id)).sub
            (hsol.continuous_slabExt.comp
              (continuous_const.add continuous_id))).aestronglyMeasurable))
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by linarith [abs_sub (slabExt a u (x - y)) (slabExt a u (x + y)),
            hM_abs (x - y), hM_abs (x + y)]) (abs_nonneg _))
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := x / 2))
    measurableSet_Ioi (hint_diff.mono_set Set.Ioc_subset_Ioi_self)
    (hint_diff.mono_set (Set.Ioi_subset_Ioi (by linarith [hx.1])))
  rw [Set.Ioc_union_Ioi_eq_Ioi (by linarith [hx.1])] at hsplit
  have hE_nn : 0 ≤ θ * Real.exp (-(μ / 2) * x) := by positivity
  have hpart1 : ∫ y in Ioc 0 (x / 2),
      |scaledKernel K σ y * (slabExt a u (x - y) - slabExt a u (x + y))| ≤
      (1 / 2) * θ * Real.exp (-(μ / 2) * x) := by
    have hpt : ∀ y ∈ Ioc 0 (x / 2),
        |scaledKernel K σ y * (slabExt a u (x - y) - slabExt a u (x + y))| ≤
          |scaledKernel K σ y| * (θ * Real.exp (-(μ / 2) * x)) := fun y hy ↦ by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hxy1 : x - y ∈ Icc 0 a := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hxy1_oo : x - y ∈ Ioo (-a) a :=
        ⟨by linarith [hsol.a_pos, hxy1.1], by linarith [hx.2, hy.1]⟩
      have h1 : slabExt a u (x - y) ≤ θ * Real.exp (-(μ / 2) * x) := by
        rw [slabExt_of_mem_Ioo hxy1_oo]
        exact (hdec (x - y) hxy1).trans <| mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hy.2])) hθ_pos.le
      have h2 : slabExt a u (x + y) ≤ θ * Real.exp (-(μ / 2) * x) := by
        by_cases hlt : x + y < a
        · rw [slabExt_of_mem_Ioo ⟨by linarith [hsol.a_pos, hx.1, hy.1], hlt⟩]
          exact (hdec (x + y) ⟨by linarith [hx.1, hy.1], hlt.le⟩).trans <|
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1, hy.1])) hθ_pos.le
        · push Not at hlt; rw [slabExt_of_ge hsol.a_pos hlt]; exact hE_nn
      exact abs_le.mpr ⟨by linarith [(h_ext_bd (x - y)).1], by linarith [(h_ext_bd (x + y)).1]⟩
    calc ∫ y in Ioc 0 (x / 2), |scaledKernel K σ y * (slabExt a u (x - y) - slabExt a u (x + y))|
        ≤ ∫ y in Ioc 0 (x / 2), |scaledKernel K σ y| * (θ * Real.exp (-(μ / 2) * x)) :=
          setIntegral_mono_on (hint_diff.mono_set Set.Ioc_subset_Ioi_self)
            ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const _) measurableSet_Ioc hpt
      _ ≤ ∫ y in Ioi 0, |scaledKernel K σ y| * (θ * Real.exp (-(μ / 2) * x)) :=
          setIntegral_mono_set ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const _)
            (ae_of_all _ fun _ ↦ by positivity) (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      _ = (1 / 2) * θ * Real.exp (-(μ / 2) * x) := by
          rw [integral_mul_const, integral_abs_scaledKernel_Ioi hK hσ]; ring
  have hpart2 : ∫ y in Ioi (x / 2),
      |scaledKernel K σ y * (slabExt a u (x - y) - slabExt a u (x + y))| ≤
      2 * kernelAntideriv K (x / (2 * σ)) := by
    calc ∫ y in Ioi (x / 2), |scaledKernel K σ y * (slabExt a u (x - y) - slabExt a u (x + y))|
        ≤ ∫ y in Ioi (x / 2), |scaledKernel K σ y| * 2 :=
          setIntegral_mono_on (hint_diff.mono_set (Set.Ioi_subset_Ioi (by linarith [hx.1])))
            ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const 2) measurableSet_Ioi
            fun y _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr
                ⟨by linarith [(h_ext_bd (x - y)).1, (h_ext_bd (x + y)).2],
                 by linarith [(h_ext_bd (x + y)).1, (h_ext_bd (x - y)).2]⟩) (abs_nonneg _)
      _ = (∫ y in Ioi (x / 2), |scaledKernel K σ y|) * 2 := integral_mul_const _ _
      _ = 2 * kernelAntideriv K (x / (2 * σ)) := by
          have hEq := integral_abs_scaledKernel_Ioi_mul hK hσ (x := x / (2 * σ))
            (div_nonneg hx.1 (by positivity))
          rw [show x / (2 * σ) * σ = x / 2 by field_simp [hσ.ne']] at hEq
          rw [hEq, mul_comm]
  have htot :
      ∫ y in Ioi 0, |scaledKernel K σ y * (slabExt a u (x - y) - slabExt a u (x + y))| ≤
        (1 / 2) * θ * Real.exp (-(μ / 2) * x) + 2 * kernelAntideriv K (x / (2 * σ)) := by
    linarith [hsplit, hpart1, hpart2]
  exact (mul_le_mul_of_nonneg_left
    (abs_integral_le_integral_abs (μ := volume.restrict (Ioi 0))) (abs_nonneg χ)).trans
    (mul_le_mul_of_nonneg_left htot (abs_nonneg χ))

private lemma integral_one_add_mul_abs_slabAdvection_le {K : ℝ → ℝ} {χ σ a θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (ha1 : 1 ≤ a) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 4))
    (hχσ : |χ| / σ ≤ 1 / 16) (hsol : IsSlabSolution K χ σ a 1 θ c u)
    (hdec : ∀ x ∈ Icc 0 a, u x ≤ θ * Real.exp (-fkppDecayRate * x)) :
    let I_K : ℝ := ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t
    0 ≤ I_K ∧
      ∫ x in (0 : ℝ)..a, (1 + x) * |slabAdvection K χ σ a u x| ≤
        (2 + 2 * (8 / fkppDecayRate ^ 2 + 8 * I_K)) * |χ| * (1 + σ ^ 2) := by
  let μ : ℝ := fkppDecayRate
  have hμ : 0 < μ := fkppDecayRate_pos
  let I_K : ℝ := ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t
  have hIK_nn : 0 ≤ I_K := integral_nonneg fun t ↦
    mul_nonneg (by positivity) (hK.kernelAntideriv_nonneg t)
  refine ⟨hIK_nn, ?_⟩
  have hχσ_lt : χ / σ < 1 / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self χ) hσ.le).trans_lt (by linarith)
  have hMu : max 1 (1 - χ / σ)⁻¹ ≤ 2 :=
    max_le (by norm_num) ((inv_le_comm₀ (by linarith) two_pos).mpr (by linarith))
  have hv_all : ∀ x, |slabAdvection K χ σ a u x| ≤ |χ| := fun x ↦ by
    have := (slab_advection_bounds hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol).1 x
    have := mul_le_mul_of_nonneg_left hMu (by positivity : 0 ≤ |χ| / 2); linarith
  have hV_cont : Continuous (slabAdvection K χ σ a u) := by
    obtain ⟨M, _, hM⟩ := hsol.bounded_slabExt
    rw [slabAdvection_def]
    exact (contDiff_one_advection hK hσ hsol.continuous_slabExt
      ⟨M, fun y ↦ by rw [abs_of_nonneg (hM y).1]; exact (hM y).2⟩).continuous
  have h1xV_cont : Continuous fun x ↦ (1 + x) * |slabAdvection K χ σ a u x| :=
    (continuous_const.add continuous_id).mul hV_cont.abs
  have hxV_cont : Continuous fun x ↦ x * |slabAdvection K χ σ a u x| :=
    continuous_id.mul hV_cont.abs
  have hpart1_bd : ∫ x in (0 : ℝ)..a,
      x * ((1 / 2) * θ * Real.exp (-(μ / 2) * x)) ≤ 8 / μ ^ 2 := by
    have hpt : ∀ x ∈ Icc 0 a,
        x * ((1 / 2) * θ * Real.exp (-(μ / 2) * x)) ≤
          (2 / μ) * Real.exp (-(μ / 4) * x) := fun x hx ↦ by
      have hexp1 : 1 + (μ / 4) * x ≤ Real.exp ((μ / 4) * x) := by
        linarith [Real.add_one_le_exp ((μ / 4) * x)]
      have hexp2 : x * Real.exp (-(μ / 2) * x) ≤ (4 / μ) * Real.exp (-(μ / 4) * x) := by
        have hmul := mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos (-(μ / 2) * x)).le
        rw [add_mul, one_mul, ← Real.exp_add,
          show (μ / 4) * x + -(μ / 2) * x = -(μ / 4) * x by ring] at hmul
        have hle1 : (μ / 4) * x * Real.exp (-(μ / 2) * x) ≤ Real.exp (-(μ / 4) * x) :=
          le_trans (by linarith [Real.exp_pos (-(μ / 2) * x)]) hmul
        calc x * Real.exp (-(μ / 2) * x) =
              (4 / μ) * ((μ / 4) * x * Real.exp (-(μ / 2) * x)) := by field_simp [hμ.ne']
          _ ≤ (4 / μ) * Real.exp (-(μ / 4) * x) := mul_le_mul_of_nonneg_left hle1 (by positivity)
      calc x * ((1 / 2) * θ * Real.exp (-(μ / 2) * x))
          ≤ x * ((1 / 2) * 1 * Real.exp (-(μ / 2) * x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith [hθ.2]) (by norm_num))
              (Real.exp_pos _).le) hx.1
        _ = (1 / 2) * (x * Real.exp (-(μ / 2) * x)) := by ring
        _ ≤ (1 / 2) * ((4 / μ) * Real.exp (-(μ / 4) * x)) :=
            mul_le_mul_of_nonneg_left hexp2 (by norm_num)
        _ = (2 / μ) * Real.exp (-(μ / 4) * x) := by ring
    have hftc : ∫ x in (0 : ℝ)..a, Real.exp (-(μ / 4) * x) =
        (4 / μ) * (1 - Real.exp (-(μ / 4) * a)) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := a)
        (f := fun x ↦ -(4 / μ) * Real.exp (-(μ / 4) * x))
        (f' := fun x ↦ Real.exp (-(μ / 4) * x))
        (fun x _ ↦ by
          have hl : HasDerivAt (fun t ↦ -(μ / 4) * t) (-(μ / 4)) x := by
            simpa using (hasDerivAt_id x).const_mul (-(μ / 4))
          exact (((Real.hasDerivAt_exp (-(μ / 4) * x)).comp x hl).const_mul
            (-(4 / μ))).congr_deriv (by field_simp [hμ.ne']))
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      rw [h]; simp only [mul_zero, Real.exp_zero, mul_one]; ring
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (0 : ℝ) ≤ a)
      ((by fun_prop : Continuous fun x ↦ x * ((1 / 2) * θ * Real.exp (-(μ / 2) * x)))
        |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x ↦ (2 / μ) * Real.exp (-(μ / 4) * x))
        |>.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const_mul, hftc] at hmono
    have hle_exp : 1 - Real.exp (-(μ / 4) * a) ≤ 1 := by linarith [Real.exp_pos (-(μ / 4) * a)]
    calc ∫ x in (0 : ℝ)..a, x * ((1 / 2) * θ * Real.exp (-(μ / 2) * x))
        ≤ (2 / μ) * ((4 / μ) * (1 - Real.exp (-(μ / 4) * a))) := hmono
      _ ≤ (2 / μ) * ((4 / μ) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hle_exp (by positivity)) (by positivity)
      _ = 8 / μ ^ 2 := by ring
  have hpart2_bd : ∫ x in (0 : ℝ)..a, x * (2 * kernelAntideriv K (x / (2 * σ))) ≤
      8 * σ ^ 2 * I_K := by
    have hsub : ∫ x in (0 : ℝ)..a, (x / (2 * σ)) * kernelAntideriv K (x / (2 * σ)) =
        (2 * σ) * ∫ t in (0 : ℝ)..(a / (2 * σ)), t * kernelAntideriv K t := by
      have hcomp := intervalIntegral.integral_comp_div (c := 2 * σ)
        (fun t ↦ t * kernelAntideriv K t) (by positivity : 2 * σ ≠ 0) (a := (0 : ℝ)) (b := a)
      simp only [zero_div, smul_eq_mul] at hcomp
      exact hcomp
    have hEq : ∫ x in (0 : ℝ)..a, x * (2 * kernelAntideriv K (x / (2 * σ))) =
        8 * σ ^ 2 * ∫ t in (0 : ℝ)..(a / (2 * σ)), t * kernelAntideriv K t := by
      calc ∫ x in (0 : ℝ)..a, x * (2 * kernelAntideriv K (x / (2 * σ)))
          = ∫ x in (0 : ℝ)..a, (4 * σ) * ((x / (2 * σ)) * kernelAntideriv K (x / (2 * σ))) :=
            intervalIntegral.integral_congr fun x _ ↦ by field_simp [hσ.ne']; ring
        _ = (4 * σ) * ∫ x in (0 : ℝ)..a, (x / (2 * σ)) * kernelAntideriv K (x / (2 * σ)) :=
            intervalIntegral.integral_const_mul _ _
        _ = (4 * σ) * ((2 * σ) * ∫ t in (0 : ℝ)..(a / (2 * σ)), t * kernelAntideriv K t) := by
            rw [hsub]
        _ = 8 * σ ^ 2 * ∫ t in (0 : ℝ)..(a / (2 * σ)), t * kernelAntideriv K t := by ring
    have ht_le : ∫ t in (0 : ℝ)..(a / (2 * σ)), t * kernelAntideriv K t ≤ I_K := by
      rw [intervalIntegral.integral_of_le (div_nonneg (by linarith) (by positivity))]
      calc ∫ t in Ioc (0 : ℝ) (a / (2 * σ)), t * kernelAntideriv K t
          ≤ ∫ t in Ioc (0 : ℝ) (a / (2 * σ)), (1 + |t|) * kernelAntideriv K t :=
            setIntegral_mono_on
              ((continuous_id.mul hK.continuous_kernelAntideriv).integrableOn_Ioc)
              hK.integrable_weight_antideriv.integrableOn measurableSet_Ioc fun t ht ↦ by
                rw [abs_of_pos ht.1]
                exact mul_le_mul_of_nonneg_right (by linarith) (hK.kernelAntideriv_nonneg t)
        _ ≤ I_K := setIntegral_le_integral hK.integrable_weight_antideriv
            (ae_of_all _ fun t ↦ mul_nonneg (by positivity) (hK.kernelAntideriv_nonneg t))
    rw [hEq]; exact mul_le_mul_of_nonneg_left ht_le (by positivity)
  have hxV_bd : ∫ x in (0 : ℝ)..a, x * |slabAdvection K χ σ a u x| ≤
      |χ| * (8 / μ ^ 2 + 8 * I_K) * (1 + σ ^ 2) := by
    have hcont1 : Continuous fun x ↦ x * ((1 / 2) * θ * Real.exp (-(μ / 2) * x)) := by fun_prop
    have hcont2 : Continuous fun x ↦ x * (2 * kernelAntideriv K (x / (2 * σ))) :=
      continuous_id.mul (continuous_const.mul
        (hK.continuous_kernelAntideriv.comp (continuous_id.div_const (2 * σ))))
    have hmono : ∫ x in (0 : ℝ)..a, x * |slabAdvection K χ σ a u x| ≤
        ∫ x in (0 : ℝ)..a, |χ| * (x * ((1 / 2) * θ * Real.exp (-(μ / 2) * x)) +
          x * (2 * kernelAntideriv K (x / (2 * σ)))) := by
      refine intervalIntegral.integral_mono_on (μ := volume) (by linarith : (0 : ℝ) ≤ a)
        (hxV_cont.intervalIntegrable 0 a)
        ((continuous_const.mul (hcont1.add hcont2)).intervalIntegrable 0 a) fun x hx ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left
        (slabAdvection_pointwise_decay hK hσ hμ hχσ hθ.1 hsol hdec hx) hx.1
      linarith [show x * (|χ| * ((1 / 2) * θ * Real.exp (-(μ / 2) * x) +
          2 * kernelAntideriv K (x / (2 * σ)))) =
        |χ| * (x * ((1 / 2) * θ * Real.exp (-(μ / 2) * x)) +
          x * (2 * kernelAntideriv K (x / (2 * σ)))) by ring]
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hcont1.intervalIntegrable 0 a)
        (hcont2.intervalIntegrable 0 a)]
    have hle_sum : 8 / μ ^ 2 + 8 * σ ^ 2 * I_K ≤ (8 / μ ^ 2 + 8 * I_K) * (1 + σ ^ 2) := by
      have hsq : 0 ≤ σ ^ 2 := sq_nonneg σ
      have h1_le : 1 ≤ 1 + σ ^ 2 := by linarith
      have hs_le : σ ^ 2 ≤ 1 + σ ^ 2 := by linarith
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg μ), hIK_nn]
    calc |χ| * ((∫ x in (0 : ℝ)..a, x * ((1 / 2) * θ * Real.exp (-(μ / 2) * x))) +
          ∫ x in (0 : ℝ)..a, x * (2 * kernelAntideriv K (x / (2 * σ))))
        ≤ |χ| * (8 / μ ^ 2 + 8 * σ ^ 2 * I_K) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart1_bd hpart2_bd) (abs_nonneg χ)
      _ ≤ |χ| * ((8 / μ ^ 2 + 8 * I_K) * (1 + σ ^ 2)) :=
          mul_le_mul_of_nonneg_left hle_sum (abs_nonneg χ)
      _ = |χ| * (8 / μ ^ 2 + 8 * I_K) * (1 + σ ^ 2) := by ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (h1xV_cont.intervalIntegrable 0 1) (h1xV_cont.intervalIntegrable 1 a)
  have hleft1 : ∫ x in (0 : ℝ)..1, (1 + x) * |slabAdvection K χ σ a u x| ≤ 2 * |χ| := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, (1 + x) * |slabAdvection K χ σ a u x| ≤ 2 * |χ| := fun x hx ↦
      mul_le_mul (by linarith [hx.2]) (hv_all x) (abs_nonneg _) (by norm_num)
    calc ∫ x in (0 : ℝ)..1, (1 + x) * |slabAdvection K χ σ a u x|
        ≤ ∫ _ in (0 : ℝ)..1, (2 * |χ|) := intervalIntegral.integral_mono_on (μ := volume)
          zero_le_one (h1xV_cont.intervalIntegrable 0 1) intervalIntegrable_const hpt
      _ = 2 * |χ| := by rw [intervalIntegral.integral_const]; norm_num
  have hright1 : ∫ x in (1 : ℝ)..a, (1 + x) * |slabAdvection K χ σ a u x| ≤
      2 * ∫ x in (0 : ℝ)..a, x * |slabAdvection K χ σ a u x| := by
    have h1 : ∫ x in (1 : ℝ)..a, (1 + x) * |slabAdvection K χ σ a u x| ≤
        ∫ x in (1 : ℝ)..a, 2 * (x * |slabAdvection K χ σ a u x|) :=
      intervalIntegral.integral_mono_on (μ := volume) ha1 (h1xV_cont.intervalIntegrable 1 a)
        ((hxV_cont.const_mul 2).intervalIntegrable 1 a) fun x hx ↦ by
          have : (1 + x) * |slabAdvection K χ σ a u x| ≤ (2 * x) * |slabAdvection K χ σ a u x| :=
            mul_le_mul_of_nonneg_right (by linarith [hx.1]) (abs_nonneg _)
          linarith
    have h2 : ∫ x in (1 : ℝ)..a, x * |slabAdvection K χ σ a u x| ≤
        ∫ x in (0 : ℝ)..a, x * |slabAdvection K χ σ a u x| := by
      have ha0 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hxV_cont.intervalIntegrable 0 1) (hxV_cont.intervalIntegrable 1 a)
      have h01 : 0 ≤ ∫ x in (0 : ℝ)..1, x * |slabAdvection K χ σ a u x| :=
        intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun x hx ↦
          mul_nonneg hx.1 (abs_nonneg _)
      linarith
    rw [intervalIntegral.integral_const_mul] at h1; linarith
  have h1σ : 1 ≤ 1 + σ ^ 2 := by linarith [sq_nonneg σ]
  have hchi : 2 * |χ| ≤ 2 * |χ| * (1 + σ ^ 2) :=
    le_mul_of_one_le_right (by positivity) h1σ
  linarith

private lemma slab_poincare_abs_ac {K : ℝ → ℝ} {χ σ a θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (ha1 : 1 ≤ a) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 4))
    (hχσ : |χ| / σ ≤ 1 / 16) (hsol : IsSlabSolution K χ σ a 1 θ c u)
    (hdec : ∀ x ∈ Icc 0 a, u x ≤ θ * Real.exp (-fkppDecayRate * x))
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc (-a) a))
    (hg'_int1 : IntervalIntegrable g' volume (-a) a)
    (hg'_int2 : IntervalIntegrable (fun t ↦ g' t ^ 2) volume (-a) a)
    (hg_ftc : ∀ x y, x ∈ Icc (-a) a → y ∈ Icc (-a) a → ∫ t in x..y, g' t = g y - g x) :
    let I_K : ℝ := ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t
    let B_v : ℝ := 8 / fkppDecayRate ^ 2 + 8 * I_K
    let J_u : ℝ := ∫ x in (-a)..a, u x * g x ^ 2
    let J_d : ℝ := ∫ x in (-a)..a, g' x ^ 2
    g (-a) ^ 2 ≤ (2 / θ) * (J_u + J_d) ∧
      ∫ x in (-a)..a, |slabAdvection K χ σ a u x| * g x ^ 2 ≤
        (13 + 12 * B_v) * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) := by
  let V := slabAdvection K χ σ a u
  let I_K : ℝ := ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t
  let B_v : ℝ := 8 / fkppDecayRate ^ 2 + 8 * I_K
  let J_u : ℝ := ∫ x in (-a)..a, u x * g x ^ 2
  let J_d : ℝ := ∫ x in (-a)..a, g' x ^ 2
  have hχσ_lt : χ / σ < 1 / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self χ) hσ.le).trans_lt (by linarith)
  have hMu : max 1 (1 - χ / σ)⁻¹ ≤ 2 :=
    max_le (by norm_num) ((inv_le_comm₀ (by linarith) two_pos).mpr (by linarith))
  have hmon : (1 / 4 : ℝ) < monThreshold χ σ := by
    rw [monThreshold_def]; split_ifs with hχ
    · have h1 : -(χ / (2 * σ)) ≤ 1 / 32 := by
        rw [← neg_div, ← abs_of_nonpos hχ]; linarith [show |χ| / (2 * σ) = (|χ| / σ) / 2 by ring]
      have hpos : 0 < 1 - χ / (2 * σ) := by
        linarith [div_nonpos_of_nonpos_of_nonneg hχ (by positivity : (0 : ℝ) ≤ 2 * σ)]
      exact lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 2⁻¹)
        ((inv_le_inv₀ two_pos hpos).mpr (by linarith))
    · push Not at hχ
      have hχσ' : χ / σ ≤ 1 / 16 := by rwa [abs_of_pos hχ] at hχσ
      have hden : (1 - χ / σ) ^ 2 ≤ 1 := by have := div_pos hχ hσ; nlinarith
      rw [lt_div_iff₀ (sq_pos_of_pos (by linarith))]
      linarith [show 2 * χ / σ = 2 * (χ / σ) by ring]
  have hθ_mon : θ < monThreshold χ σ := hθ.2.trans hmon
  have hu_left : ∀ x ∈ Icc (-a) 0, θ ≤ u x :=
    slab_ge_theta_left hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hθ_mon hsol
  have hv_all : ∀ x, |V x| ≤ |χ| := fun x ↦ by
    have := (slab_advection_bounds hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol).1 x
    have := mul_le_mul_of_nonneg_left hMu (by positivity : 0 ≤ |χ| / 2); linarith
  obtain ⟨M_ext, _, hM_ext_bd⟩ := hsol.bounded_slabExt
  have hM_ext_abs : ∃ M, ∀ y, |slabExt a u y| ≤ M :=
    ⟨M_ext, fun y ↦ by rw [abs_of_nonneg (hM_ext_bd y).1]; exact (hM_ext_bd y).2⟩
  have hV_cd : ContDiff ℝ 1 V := by
    dsimp only [V]; rw [slabAdvection_def]
    exact contDiff_one_advection hK hσ hsol.continuous_slabExt hM_ext_abs
  have hug2_cont : ContinuousOn (fun x ↦ u x * g x ^ 2) (Icc (-a) a) :=
    hsol.continuousOn.mul (hg_cont.pow 2)
  have hug2_ii : IntervalIntegrable (fun x ↦ u x * g x ^ 2) volume (-a) a :=
    hug2_cont.intervalIntegrable_of_Icc (by linarith)
  have hVg2_cont : ContinuousOn (fun x ↦ |V x| * g x ^ 2) (Icc (-a) a) :=
    hV_cd.continuous.abs.continuousOn.mul (hg_cont.pow 2)
  have hVg2_ii : IntervalIntegrable (fun x ↦ |V x| * g x ^ 2) volume (-a) a :=
    hVg2_cont.intervalIntegrable_of_Icc (by linarith)
  have hJu_nn : 0 ≤ J_u := intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun x hx ↦
    mul_nonneg (hsol.nonneg hx) (sq_nonneg _)
  have hJd_nn : 0 ≤ J_d :=
    intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun _ _ ↦ sq_nonneg _
  have hsub_u : ∀ {p q : ℝ}, p ∈ Icc (-a) a → q ∈ Icc (-a) a → p ≤ q →
      uIcc p q ⊆ uIcc (-a) a := fun hp hq hpq ↦ by
    rw [uIcc_of_le hpq, uIcc_of_le (by linarith : -a ≤ a)]; exact Icc_subset_Icc hp.1 hq.2
  have hmono_sub : ∀ {f : ℝ → ℝ} {p q : ℝ}, (-a) ≤ p → p ≤ q → q ≤ a →
      IntervalIntegrable f volume (-a) a → (∀ x ∈ Icc (-a) a, 0 ≤ f x) →
      ∫ x in p..q, f x ≤ ∫ x in (-a)..a, f x := fun {f p q} hap hpq hqb hf hnn ↦ by
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.mono_set (hsub_u (p := -a) (q := p) (left_mem_Icc.mpr (by linarith))
        ⟨hap, by linarith⟩ hap))
      (hf.mono_set (hsub_u (p := p) (q := q) ⟨hap, by linarith⟩ ⟨by linarith, hqb⟩ hpq))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hf.mono_set (hsub_u (p := -a) (q := p) (left_mem_Icc.mpr (by linarith))
        ⟨hap, by linarith⟩ hap)).trans
        (hf.mono_set (hsub_u (p := p) (q := q) ⟨hap, by linarith⟩ ⟨by linarith, hqb⟩ hpq)))
      (hf.mono_set (hsub_u (p := q) (q := a) ⟨by linarith, hqb⟩
        (right_mem_Icc.mpr (by linarith)) hqb))
    have h01 : 0 ≤ ∫ x in (-a)..p, f x := intervalIntegral.integral_nonneg (μ := volume) hap
      fun x hx ↦ hnn x ⟨hx.1, hx.2.trans (by linarith)⟩
    have h02 : 0 ≤ ∫ x in q..a, f x := intervalIntegral.integral_nonneg (μ := volume) hqb
      fun x hx ↦ hnn x ⟨hap.trans (hpq.trans hx.1), hx.2⟩
    linarith
  have hInt_ug_mono : ∀ {p q : ℝ}, p ∈ Icc (-a) a → q ∈ Icc (-a) a → p ≤ q → q ≤ 0 →
      ∫ x in p..q, g x ^ 2 ≤ (1 / θ) * J_u := fun {p q} hp hq hpq hq0 ↦ by
    have hsub : Icc p q ⊆ Icc (-a) a := fun _ hx ↦ ⟨hp.1.trans hx.1, hx.2.trans hq.2⟩
    have hg2_p : IntervalIntegrable (fun x ↦ g x ^ 2) volume p q :=
      ((hg_cont.mono hsub).pow 2).intervalIntegrable_of_Icc hpq
    have hu_pos_p : IntervalIntegrable (fun x ↦ (1 / θ) * (u x * g x ^ 2)) volume p q :=
      (hug2_ii.mono_set (hsub_u hp hq hpq)).const_mul (1 / θ)
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hpq hg2_p hu_pos_p fun x hx ↦ by
      have hux : θ ≤ u x := hu_left x ⟨(hsub hx).1, hx.2.trans hq0⟩
      have h1θ : 1 ≤ (1 / θ) * u x := by rw [one_div_mul_eq_div, le_div_iff₀ hθ.1]; linarith
      exact (le_mul_of_one_le_left (sq_nonneg _) h1θ).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 := hmono_sub hp.1 hpq hq.2 hug2_ii
      fun x hx ↦ mul_nonneg (hsol.nonneg hx) (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one hθ.1.le))
  have hInt_gd_mono : ∀ {p q : ℝ}, p ∈ Icc (-a) a → q ∈ Icc (-a) a → p ≤ q →
      ∫ x in p..q, g' x ^ 2 ≤ J_d := fun {p q} hp hq hpq ↦
    hmono_sub hp.1 hpq hq.2 hg'_int2 fun _ _ ↦ sq_nonneg _
  have hθ_inv_ge : 1 ≤ 1 / θ := (one_le_div hθ.1).mpr (by linarith [hθ.2])
  have hJd_le : J_d ≤ (1 / θ) * J_d := le_mul_of_one_le_left hJd_nn hθ_inv_ge
  have hg_left_sq : g (-a) ^ 2 ≤ (2 / θ) * (J_u + J_d) := by
    have htr := ac_sq_le_two_mul_integral_sq_add_deriv_sq_of_mem (a := a) (p := -a) (q := -a)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
      hg_cont hg'_int1 hg'_int2 hg_ftc
    have h1 := hInt_ug_mono (p := -a) (q := -a + 1) ⟨le_rfl, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
    have h2 := hInt_gd_mono (p := -a) (q := -a + 1) ⟨le_rfl, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    linarith [show 2 * (1 / θ * J_u) + 2 * ((1 / θ) * J_d) = (2 / θ) * (J_u + J_d) by ring]
  have hg_zero_sq : g 0 ^ 2 ≤ (2 / θ) * (J_u + J_d) := by
    have htr := ac_sq_le_two_mul_integral_sq_add_deriv_sq_of_mem (a := a) (p := -1) (q := 0)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
      hg_cont hg'_int1 hg'_int2 hg_ftc
    rw [show (-1 : ℝ) + 1 = 0 by norm_num] at htr
    have h1 := hInt_ug_mono (p := -1) (q := 0) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith) le_rfl
    have h2 := hInt_gd_mono (p := -1) (q := 0) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    linarith [show 2 * (1 / θ * J_u) + 2 * ((1 / θ) * J_d) = (2 / θ) * (J_u + J_d) by ring]
  have h1σ : 1 ≤ 1 + σ ^ 2 := by linarith [sq_nonneg σ]
  have hθ_pos : 0 < θ := hθ.1
  refine ⟨hg_left_sq, ?_⟩
  have hleft_int : ∫ x in (-a)..0, |V x| * g x ^ 2 ≤ (|χ| / θ) * J_u := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -a ≤ 0)
      (hVg2_ii.mono_set (hsub_u (p := -a) (q := 0) (left_mem_Icc.mpr (by linarith))
        ⟨by linarith, by linarith⟩ (by linarith)))
      ((hug2_ii.mono_set (hsub_u (p := -a) (q := 0) (left_mem_Icc.mpr (by linarith))
        ⟨by linarith, by linarith⟩ (by linarith))).const_mul (|χ| / θ))
      fun x hx ↦ by
        have hux : θ ≤ u x := hu_left x hx
        have h2 : |V x| ≤ |χ| / θ * u x := by
          have hle1 : |χ| ≤ |χ| / θ * u x := by
            have hdiv : 1 ≤ u x / θ := (one_le_div hθ_pos).mpr hux
            exact (le_mul_of_one_le_right (abs_nonneg χ) hdiv).trans_eq (by ring)
          exact (hv_all x).trans hle1
        exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 := hmono_sub le_rfl (by linarith : -a ≤ 0) (by linarith : (0 : ℝ) ≤ a) hug2_ii
      fun x hx ↦ mul_nonneg (hsol.nonneg hx) (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hV_decay := integral_one_add_mul_abs_slabAdvection_le hK hσ ha1 hθ hχσ hsol hdec
  have hV_cont1x : Continuous fun x ↦ (1 + x) * |V x| :=
    (continuous_const.add continuous_id).mul hV_cd.continuous.abs
  have hpt_right : ∀ x ∈ Icc 0 a, |V x| * g x ^ 2 ≤
      ((6 / θ) * (J_u + J_d)) * ((1 + x) * |V x|) := fun x hx ↦ by
    have hftc_x : g x = g 0 + ∫ t in (0 : ℝ)..x, g' t := by
      have := hg_ftc 0 x ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], hx.2⟩
      linarith
    have hcs : (∫ t in (0 : ℝ)..x, g' t) ^ 2 ≤ x * J_d := by
      have hsub0x := hsub_u (p := 0) (q := x) ⟨by linarith, by linarith⟩
        ⟨by linarith [hx.1], hx.2⟩ hx.1
      have h1 := sq_integral_le_sub_mul_integral_sq_ii hx.1 (hg'_int1.mono_set hsub0x)
        (hg'_int2.mono_set hsub0x)
      rw [sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (hInt_gd_mono ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1) hx.1)
    have hgx_sq : g x ^ 2 ≤ (6 / θ) * (J_u + J_d) * (1 + x) := by
      have hsq2 : g x ^ 2 ≤ 2 * g 0 ^ 2 + 2 * (∫ t in (0 : ℝ)..x, g' t) ^ 2 := by
        rw [hftc_x]; nlinarith [sq_nonneg (g 0 - ∫ t in (0 : ℝ)..x, g' t)]
      have hgd0 : 2 * g 0 ^ 2 + 2 * x * J_d ≤ (6 / θ) * (J_u + J_d) * (1 + x) := by
        have hsum : g 0 ^ 2 + J_d ≤ (3 / θ) * (J_u + J_d) := by
          have : 0 ≤ 1 / θ * J_u := mul_nonneg (div_nonneg zero_le_one hθ_pos.le) hJu_nn
          linarith [show 2 / θ * (J_u + J_d) + 1 / θ * J_d + 1 / θ * J_u =
            3 / θ * (J_u + J_d) by ring]
        calc 2 * g 0 ^ 2 + 2 * x * J_d ≤ 2 * (1 + x) * (g 0 ^ 2 + J_d) := by
              nlinarith [hx.1, sq_nonneg (g 0)]
          _ ≤ 2 * (1 + x) * ((3 / θ) * (J_u + J_d)) :=
              mul_le_mul_of_nonneg_left hsum (by linarith [hx.1])
          _ = (6 / θ) * (J_u + J_d) * (1 + x) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hgx_sq (abs_nonneg _)).trans_eq (by ring)
  have hright_int : ∫ x in (0 : ℝ)..a, |V x| * g x ^ 2 ≤
      (12 + 12 * B_v) * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : 0 ≤ a)
      (hVg2_ii.mono_set (hsub_u (p := 0) (q := a) ⟨by linarith, by linarith⟩
        (right_mem_Icc.mpr (by linarith)) (by linarith)))
      ((hV_cont1x.intervalIntegrable 0 a).const_mul ((6 / θ) * (J_u + J_d))) hpt_right
    rw [intervalIntegral.integral_const_mul] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hV_decay.2 (by positivity : 0 ≤ (6 / θ) * (J_u + J_d))
    exact h2.trans_eq (by dsimp [B_v, I_K]; ring)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hVg2_ii.mono_set (hsub_u (p := -a) (q := 0) (left_mem_Icc.mpr (by linarith))
      ⟨by linarith, by linarith⟩ (by linarith)))
    (hVg2_ii.mono_set (hsub_u (p := 0) (q := a) ⟨by linarith, by linarith⟩
      (right_mem_Icc.mpr (by linarith)) (by linarith)))
  have hleft_le : |χ| / θ * J_u ≤ 1 * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) := by
    have hle : |χ| / θ * J_u ≤ |χ| / θ * (J_u + J_d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hle2 : |χ| / θ * (J_u + J_d) ≤ (|χ| * (1 + σ ^ 2)) / θ * (J_u + J_d) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) h1σ) hθ_pos.le)
        (by linarith)
    exact (hle.trans hle2).trans_eq (by ring)
  have hring : 1 * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) +
      (12 + 12 * B_v) * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) =
      (13 + 12 * B_v) * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) := by ring
  linarith

private lemma slab_poincare_deriv_signed_ac {K : ℝ → ℝ} {χ σ a θ c s : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (ha1 : 1 ≤ a) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 4))
    (hχσ : |χ| / σ ≤ 1 / 16) (hs : |s| = 1) (hsol : IsSlabSolution K χ σ a 1 θ c u)
    (hdec : ∀ x ∈ Icc 0 a, u x ≤ θ * Real.exp (-fkppDecayRate * x))
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc (-a) a))
    (hg_ac : AbsolutelyContinuousOnInterval g (-a) a)
    (hg'_int1 : IntervalIntegrable g' volume (-a) a)
    (hg'_int2 : IntervalIntegrable (fun t ↦ g' t ^ 2) volume (-a) a)
    (hg_deriv : ∀ᵐ t, t ∈ uIoc (-a) a → HasDerivAt g (g' t) t)
    (hg_ftc : ∀ x y, x ∈ Icc (-a) a → y ∈ Icc (-a) a → ∫ t in x..y, g' t = g y - g x)
    (hg_per : g (-a) = g a) :
    let C_K : ℝ := 18 + 12 * (8 / fkppDecayRate ^ 2 + 8 * ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t)
    s * ∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * g x ^ 2 ≤
      C_K * |χ| * (1 + σ ^ 2) / θ *
        ((∫ x in (-a)..a, u x * g x ^ 2) + ∫ x in (-a)..a, g' x ^ 2) := by
  let V := slabAdvection K χ σ a u; let Vx := slabAdvectionDeriv K χ σ a u
  let I_K : ℝ := ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t
  let B_v : ℝ := 8 / fkppDecayRate ^ 2 + 8 * I_K
  let C_K : ℝ := 18 + 12 * B_v
  let J_u : ℝ := ∫ x in (-a)..a, u x * g x ^ 2
  let J_d : ℝ := ∫ x in (-a)..a, g' x ^ 2
  have ⟨hg_left_sq, hpoinc2⟩ := slab_poincare_abs_ac hK hσ ha1 hθ hχσ hsol hdec
    hg_cont hg'_int1 hg'_int2 hg_ftc
  have hχσ_lt : χ / σ < 1 / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self χ) hσ.le).trans_lt (by linarith)
  have hMu : max 1 (1 - χ / σ)⁻¹ ≤ 2 :=
    max_le (by norm_num) ((inv_le_comm₀ (by linarith) two_pos).mpr (by linarith))
  have hv_all : ∀ x, |V x| ≤ |χ| := fun x ↦ by
    have := (slab_advection_bounds hK hσ hχσ_lt ⟨zero_le_one, le_rfl⟩ hsol).1 x
    have := mul_le_mul_of_nonneg_left hMu (by positivity : 0 ≤ |χ| / 2); linarith
  obtain ⟨M_ext, _, hM_ext_bd⟩ := hsol.bounded_slabExt
  have hM_ext_abs : ∃ M, ∀ y, |slabExt a u y| ≤ M :=
    ⟨M_ext, fun y ↦ by rw [abs_of_nonneg (hM_ext_bd y).1]; exact (hM_ext_bd y).2⟩
  have hV_cd : ContDiff ℝ 1 V := by
    dsimp only [V]; rw [slabAdvection_def]
    exact contDiff_one_advection hK hσ hsol.continuous_slabExt hM_ext_abs
  have hV_deriv : ∀ x, HasDerivAt V (Vx x) x := fun x ↦ by
    dsimp only [V, Vx]; rw [slabAdvection_def, slabAdvectionDeriv_def]
    exact hasDerivAt_advection hK hσ hsol.continuous_slabExt hM_ext_abs x
  have hJu_nn : 0 ≤ J_u := intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun x hx ↦
    mul_nonneg (hsol.nonneg hx) (sq_nonneg _)
  have hJd_nn : 0 ≤ J_d :=
    intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun _ _ ↦ sq_nonneg _
  have h1σ : 1 ≤ 1 + σ ^ 2 := by linarith [sq_nonneg σ]
  have hθ_pos : 0 < θ := hθ.1
  have hθ_inv_ge : 1 ≤ 1 / θ := (one_le_div hθ.1).mpr (by linarith [hθ.2])
  have hVg2_ii : IntervalIntegrable (fun x ↦ |V x| * g x ^ 2) volume (-a) a :=
    (hV_cd.continuous.abs.continuousOn.mul (hg_cont.pow 2)).intervalIntegrable_of_Icc (by linarith)
  have hgg_ac : AbsolutelyContinuousOnInterval (fun t ↦ g t * g t) (-a) a := hg_ac.mul hg_ac
  have hg2_ac : AbsolutelyContinuousOnInterval (fun t ↦ g t ^ 2) (-a) a := by
    simpa only [sq] using hgg_ac
  have hV_ac : AbsolutelyContinuousOnInterval V (-a) a :=
    hV_cd.contDiffOn.absolutelyContinuousOnInterval
  have hg2_deriv : ∀ᵐ t, t ∈ uIoc (-a) a → HasDerivAt (fun t ↦ g t ^ 2) (2 * g t * g' t) t := by
    filter_upwards [hg_deriv] with t ht hmem
    convert (ht hmem).pow 2 using 1; ring
  have hibp := hg2_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hV_ac hg2_deriv
    (ae_of_all _ fun t _ ↦ hV_deriv t)
  have hcomm : ∫ x in (-a)..a, Vx x * g x ^ 2 = ∫ x in (-a)..a, g x ^ 2 * Vx x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hbdry : s * (g a ^ 2 * V a - g (-a) ^ 2 * V (-a)) ≤
      4 * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) := by
    have hV_diff : s * (V a - V (-a)) ≤ 2 * |χ| := by
      have h1 : s * (V a - V (-a)) ≤ |s * (V a - V (-a))| := le_abs_self _
      have h2 : |s * (V a - V (-a))| = |V a - V (-a)| := by rw [abs_mul, hs, one_mul]
      have h3 : |V a - V (-a)| ≤ |V a| + |V (-a)| := abs_sub _ _
      linarith [hv_all a, hv_all (-a)]
    have h1 : g (-a) ^ 2 * (s * (V a - V (-a))) ≤ g (-a) ^ 2 * (2 * |χ|) :=
      mul_le_mul_of_nonneg_left hV_diff (sq_nonneg _)
    have h2 : g (-a) ^ 2 * (2 * |χ|) ≤ (2 / θ) * (J_u + J_d) * (2 * |χ|) :=
      mul_le_mul_of_nonneg_right hg_left_sq (by positivity)
    have h3 : (2 / θ) * (J_u + J_d) * (2 * |χ|) ≤ 4 * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) := by
      rw [show (2 / θ) * (J_u + J_d) * (2 * |χ|) = 4 * |χ| / θ * (J_u + J_d) by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) h1σ) hθ_pos.le) (by linarith)
    rw [← hg_per, show s * (g (-a) ^ 2 * V a - g (-a) ^ 2 * V (-a)) =
      g (-a) ^ 2 * (s * (V a - V (-a))) by ring]
    linarith
  have hcross : -(s * ∫ t in (-a)..a, 2 * g t * g' t * V t) ≤
      (∫ t in (-a)..a, |V t| * g t ^ 2) + |χ| * J_d := by
    have hneg : -(s * ∫ t in (-a)..a, 2 * g t * g' t * V t) =
        ∫ t in (-a)..a, -(s * (2 * g t * g' t * V t)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    have hi_cross : IntervalIntegrable (fun t ↦ -(s * (2 * g t * g' t * V t))) volume (-a) a := by
      have hcont_c : ContinuousOn (fun t ↦ -(2 * s * g t * V t)) (uIcc (-a) a) := by
        rw [uIcc_of_le (by linarith)]
        exact (((hg_cont.const_mul (2 * s)).mul hV_cd.continuous.continuousOn).neg)
      rw [show (fun t ↦ -(s * (2 * g t * g' t * V t))) =
        fun t ↦ -(2 * s * g t * V t) * g' t by ext; ring]
      exact hg'_int1.continuousOn_mul hcont_c
    have hi_rhs : IntervalIntegrable (fun t ↦ |V t| * g t ^ 2 + |χ| * g' t ^ 2) volume (-a) a :=
      hVg2_ii.add (hg'_int2.const_mul |χ|)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -a ≤ a)
      hi_cross hi_rhs fun t _ ↦ by
        have h1 : -(s * (2 * g t * g' t * V t)) ≤ 2 * |V t| * |g t| * |g' t| := by
          have hle := le_abs_self (-(s * (2 * g t * g' t * V t)))
          rw [abs_neg, abs_mul, hs, one_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
          linarith
        have h2 : 2 * |V t| * |g t| * |g' t| ≤ |V t| * g t ^ 2 + |V t| * g' t ^ 2 := by
          have hsq := mul_nonneg (abs_nonneg (V t)) (sq_nonneg (|g t| - |g' t|))
          rw [sub_sq, sq_abs, sq_abs] at hsq; linarith
        have h3 : |V t| * g' t ^ 2 ≤ |χ| * g' t ^ 2 :=
          mul_le_mul_of_nonneg_right (hv_all t) (sq_nonneg _)
        linarith
    rw [intervalIntegral.integral_add hVg2_ii (hg'_int2.const_mul |χ|),
      intervalIntegral.integral_const_mul] at hmono
    dsimp only [J_d]; linarith
  have hJd_term : |χ| * J_d ≤ 1 * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) := by
    have h1 : |χ| * J_d ≤ |χ| * (J_u + J_d) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h2 : |χ| * (J_u + J_d) ≤ |χ| / θ * (J_u + J_d) := by
      have : |χ| ≤ |χ| / θ := le_mul_of_one_le_right (abs_nonneg _) hθ_inv_ge |>.trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : |χ| / θ * (J_u + J_d) ≤ 1 * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) := by
      have : |χ| / θ ≤ 1 * |χ| * (1 + σ ^ 2) / θ := by
        rw [one_mul]; exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (abs_nonneg _) h1σ) hθ_pos.le
      exact mul_le_mul_of_nonneg_right this (by linarith)
    linarith
  have hcomb_ring : 4 * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) +
      (13 + 12 * B_v) * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) +
      1 * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) =
      C_K * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) := by dsimp [C_K]; ring
  have hibp_s : s * ∫ x in (-a)..a, Vx x * g x ^ 2 =
      s * (g a ^ 2 * V a - g (-a) ^ 2 * V (-a)) - s * ∫ t in (-a)..a, 2 * g t * g' t * V t := by
    have hs_ibp := congrArg (s * ·) hibp
    simp only [mul_sub] at hs_ibp
    rw [hcomm]; linarith only [hs_ibp]
  linarith

private lemma slab_poincare_ac {K : ℝ → ℝ} {χ σ a θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (ha1 : 1 ≤ a) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 4))
    (hχσ : |χ| / σ ≤ 1 / 16) (hsol : IsSlabSolution K χ σ a 1 θ c u)
    (hdec : ∀ x ∈ Icc 0 a, u x ≤ θ * Real.exp (-fkppDecayRate * x))
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc (-a) a))
    (hg_ac : AbsolutelyContinuousOnInterval g (-a) a)
    (hg'_int1 : IntervalIntegrable g' volume (-a) a)
    (hg'_int2 : IntervalIntegrable (fun t ↦ g' t ^ 2) volume (-a) a)
    (hg_deriv : ∀ᵐ t, t ∈ uIoc (-a) a → HasDerivAt g (g' t) t)
    (hg_ftc : ∀ x y, x ∈ Icc (-a) a → y ∈ Icc (-a) a → ∫ t in x..y, g' t = g y - g x)
    (hg_per : g (-a) = g a) :
    let C_K : ℝ := 18 + 12 * (8 / fkppDecayRate ^ 2 + 8 * ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t)
    |∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * g x ^ 2| ≤
        C_K * |χ| * (1 + σ ^ 2) / θ *
          ((∫ x in (-a)..a, u x * g x ^ 2) + ∫ x in (-a)..a, g' x ^ 2) ∧
      ∫ x in (-a)..a, |slabAdvection K χ σ a u x| * g x ^ 2 ≤
        C_K * |χ| * (1 + σ ^ 2) / θ *
          ((∫ x in (-a)..a, u x * g x ^ 2) + ∫ x in (-a)..a, g' x ^ 2) := by
  let I_K : ℝ := ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t
  let B_v : ℝ := 8 / fkppDecayRate ^ 2 + 8 * I_K
  let C_K : ℝ := 18 + 12 * B_v
  let J_u : ℝ := ∫ x in (-a)..a, u x * g x ^ 2
  let J_d : ℝ := ∫ x in (-a)..a, g' x ^ 2
  have h1 := slab_poincare_deriv_signed_ac (s := 1) hK hσ ha1 hθ hχσ (by norm_num) hsol hdec
    hg_cont hg_ac hg'_int1 hg'_int2 hg_deriv hg_ftc hg_per
  have h2 := slab_poincare_deriv_signed_ac (s := -1) hK hσ ha1 hθ hχσ (by norm_num) hsol hdec
    hg_cont hg_ac hg'_int1 hg'_int2 hg_deriv hg_ftc hg_per
  have hJu_nn : 0 ≤ J_u := intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun x hx ↦
    mul_nonneg (hsol.nonneg hx) (sq_nonneg _)
  have hJd_nn : 0 ≤ J_d :=
    intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun _ _ ↦ sq_nonneg _
  have hpoinc2 := (slab_poincare_abs_ac hK hσ ha1 hθ hχσ hsol hdec
    hg_cont hg'_int1 hg'_int2 hg_ftc).2
  have hpoinc2_fin : ∫ x in (-a)..a, |slabAdvection K χ σ a u x| * g x ^ 2 ≤
      C_K * |χ| * (1 + σ ^ 2) / θ * (J_u + J_d) :=
    hpoinc2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp [C_K]; linarith) (abs_nonneg _)) (by positivity)) hθ.1.le) (by linarith))
  refine ⟨abs_le.mpr ⟨by linarith [h2], by linarith [h1]⟩, hpoinc2_fin⟩

private lemma intervalIntegral_mul_value_sq_eq {a : ℝ} (ha : -a < a) (w : ℝ → ℝ)
    (f : TauCeti.W1p MeasureTheory.volume ⟨Ioo (-a) a, isOpen_Ioo⟩ 2) :
    ∫ x in (-a)..a, w x * TauCeti.W1p.value f x ^ 2 =
      ∫ x in (-a)..a, w x *
        (TauCeti.W1p.intervalRepresentativeL ha f (Set.projIcc (-a) a ha.le x)) ^ 2 := by
  rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL ha f] with x hx
  rw [hx]

/-- Absolute-value weighted Poincaré inequalities on `H¹_per([-a, a])`, giving `|∫ ṽ_x f²|`
together with `∫ |ṽ| f²` for `TauCeti.W1p` functions with matching endpoint traces. -/
theorem slab_poincare_abs {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) :
    ∃ C_K > 0, ∀ θ ∈ Ioo (0 : ℝ) (1 / 4), ∃ δ_θ > 0,
      ∀ χ σ a c : ℝ, ∀ u : ℝ → ℝ,
        0 < σ → |χ| * (1 + σ⁻¹) ≤ δ_θ → 1 / δ_θ < a →
        ∀ (hsol : IsSlabSolution K χ σ a 1 θ c u),
        ∀ f : TauCeti.W1p MeasureTheory.volume ⟨Ioo (-a) a, isOpen_Ioo⟩ 2,
          (TauCeti.W1p.intervalTraceL (by linarith [hsol.a_pos] : -a < a) f).1 =
          (TauCeti.W1p.intervalTraceL (by linarith [hsol.a_pos] : -a < a) f).2 →
          |∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * TauCeti.W1p.value f x ^ 2| ≤
              C_K * |χ| * (1 + σ ^ 2) / θ *
                ((∫ x in (-a)..a, u x * TauCeti.W1p.value f x ^ 2) +
                  ∫ x in (-a)..a, TauCeti.W1p.gradient f x ^ 2) ∧
            ∫ x in (-a)..a, |slabAdvection K χ σ a u x| * TauCeti.W1p.value f x ^ 2 ≤
              C_K * |χ| * (1 + σ ^ 2) / θ *
                ((∫ x in (-a)..a, u x * TauCeti.W1p.value f x ^ 2) +
                  ∫ x in (-a)..a, TauCeti.W1p.gradient f x ^ 2) := by
  let C_K : ℝ := 18 + 12 * (8 / fkppDecayRate ^ 2 + 8 * ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t)
  have hIK_nn : 0 ≤ ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t :=
    integral_nonneg fun t ↦ mul_nonneg (by positivity) (hK.kernelAntideriv_nonneg t)
  have hCK_pos : 0 < C_K := by
    have h1 : 0 < 8 / fkppDecayRate ^ 2 := div_pos (by norm_num) (sq_pos_of_pos fkppDecayRate_pos)
    dsimp [C_K]; linarith
  refine ⟨C_K, hCK_pos, fun θ hθ ↦ ?_⟩
  obtain ⟨δ_θ, hδ_pos, hδ16, hdec⟩ := slab_exponential_decay_at hK hθ
  refine ⟨δ_θ, hδ_pos, fun χ σ a c u hσ hsm ha hsol f hper ↦ ?_⟩
  have ha1 : 1 ≤ a := by
    have h1 : 16 ≤ 1 / δ_θ := (le_div_iff₀ hδ_pos).mpr (by linarith)
    linarith
  have hχσ : |χ| / σ ≤ 1 / 16 := by
    have h1 : |χ| * σ⁻¹ ≤ δ_θ :=
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg χ)).trans hsm
    rw [div_eq_mul_inv]; exact h1.trans hδ16
  have hab : -a < a := by linarith
  let g : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hab f (Set.projIcc (-a) a hab.le t)
  have hfin : IsFiniteMeasure
      (volume.restrict ((⟨Ioo (-a) a, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo (-a) a
  have hgrad1 : IntegrableOn (TauCeti.W1p.gradient f) (Ioo (-a) a) volume :=
    (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient f)).integrable Fact.out
  have hgrad2 : IntegrableOn (fun t ↦ TauCeti.W1p.gradient f t ^ 2) (Ioo (-a) a) volume :=
    MeasureTheory.Integrable.congr
      (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient f)).norm.integrable_sq
      (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hg'_int1 : IntervalIntegrable (TauCeti.W1p.gradient f) volume (-a) a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hgrad1
  have hg'_int2 : IntervalIntegrable (fun t ↦ TauCeti.W1p.gradient f t ^ 2) volume (-a) a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hgrad2
  have hg_per : g (-a) = g a := by
    have hl := TauCeti.W1p.intervalTraceL_apply hab f
    simp only [g, Set.projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le),
      Set.projIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)]
    simpa [hl] using hper
  have hac := slab_poincare_ac hK hσ ha1 hθ hχσ hsol (hdec χ σ a c u hσ hsm ha hsol)
    (g := g) (g' := TauCeti.W1p.gradient f)
    ((TauCeti.W1p.intervalRepresentativeL hab f).continuous.comp continuous_projIcc).continuousOn
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab f)
    hg'_int1 hg'_int2
    (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab f)
    (fun x y hx hy ↦ by
      have hsub :=
        TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab f ⟨x, hx⟩ ⟨y, hy⟩
      simpa only [g, Set.projIcc_of_mem hab.le hx, Set.projIcc_of_mem hab.le hy] using hsub)
    hg_per
  rw [intervalIntegral_mul_value_sq_eq hab (slabAdvectionDeriv K χ σ a u) f,
    intervalIntegral_mul_value_sq_eq hab (fun x ↦ |slabAdvection K χ σ a u x|) f,
    intervalIntegral_mul_value_sq_eq hab u f]
  exact hac

/-- Weighted Poincaré inequalities (`l:poincare`, `\eqref{e:poincare1}`, `\eqref{e:poincare2}`) on
`H¹_per([-a, a])`, formalized directly via `TauCeti.W1p` on `(-a, a)` with matching endpoint
traces. The constant `C_K > 0` depends only on the kernel `K`. -/
theorem slab_poincare {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) :
    ∃ C_K > 0, ∀ θ ∈ Ioo (0 : ℝ) (1 / 4), ∃ δ_θ > 0,
      ∀ χ σ a c : ℝ, ∀ u : ℝ → ℝ,
        0 < σ → |χ| * (1 + σ⁻¹) ≤ δ_θ → 1 / δ_θ < a →
        ∀ (hsol : IsSlabSolution K χ σ a 1 θ c u),
        ∀ f : TauCeti.W1p MeasureTheory.volume ⟨Ioo (-a) a, isOpen_Ioo⟩ 2,
          (TauCeti.W1p.intervalTraceL (by linarith [hsol.a_pos] : -a < a) f).1 =
          (TauCeti.W1p.intervalTraceL (by linarith [hsol.a_pos] : -a < a) f).2 →
          ∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * TauCeti.W1p.value f x ^ 2 ≤
              C_K * |χ| * (1 + σ ^ 2) / θ *
                ((∫ x in (-a)..a, u x * TauCeti.W1p.value f x ^ 2) +
                  ∫ x in (-a)..a, TauCeti.W1p.gradient f x ^ 2) ∧
            ∫ x in (-a)..a, |slabAdvection K χ σ a u x| * TauCeti.W1p.value f x ^ 2 ≤
              C_K * |χ| * (1 + σ ^ 2) / θ *
                ((∫ x in (-a)..a, u x * TauCeti.W1p.value f x ^ 2) +
                  ∫ x in (-a)..a, TauCeti.W1p.gradient f x ^ 2) := by
  obtain ⟨C_K, hCK, h⟩ := slab_poincare_abs hK
  refine ⟨C_K, hCK, fun θ hθ ↦ ?_⟩
  obtain ⟨δ_θ, hδ, h'⟩ := h θ hθ
  refine ⟨δ_θ, hδ, fun χ σ a c u hσ hsm ha hsol f hper ↦ ?_⟩
  have hr := h' χ σ a c u hσ hsm ha hsol f hper
  exact ⟨(le_abs_self _).trans hr.1, hr.2⟩

/-- Absolute-value weighted Poincaré inequalities (`l:poincare`) for `C¹` periodic test functions
on `[-a, a]`, with constant `C_K > 0` depending only on `K`. -/
theorem slab_poincare_c1_abs {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) :
    ∃ C_K > 0, ∀ θ ∈ Ioo (0 : ℝ) (1 / 4), ∃ δ_θ > 0,
      ∀ χ σ a c : ℝ, ∀ u : ℝ → ℝ,
        0 < σ → |χ| * (1 + σ⁻¹) ≤ δ_θ → 1 / δ_θ < a →
        IsSlabSolution K χ σ a 1 θ c u →
        ∀ f : ℝ → ℝ, ContinuousOn f (Icc (-a) a) → ContinuousOn (deriv f) (Icc (-a) a) →
          (∀ x ∈ Ioo (-a) a, HasDerivAt f (deriv f x) x) → f (-a) = f a →
          |∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * f x ^ 2| ≤
              C_K * |χ| * (1 + σ ^ 2) / θ *
                ((∫ x in (-a)..a, u x * f x ^ 2) + ∫ x in (-a)..a, deriv f x ^ 2) ∧
            ∫ x in (-a)..a, |slabAdvection K χ σ a u x| * f x ^ 2 ≤
              C_K * |χ| * (1 + σ ^ 2) / θ *
                ((∫ x in (-a)..a, u x * f x ^ 2) + ∫ x in (-a)..a, deriv f x ^ 2) := by
  let C_K : ℝ := 18 + 12 * (8 / fkppDecayRate ^ 2 + 8 * ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t)
  have hIK_nn : 0 ≤ ∫ t : ℝ, (1 + |t|) * kernelAntideriv K t :=
    integral_nonneg fun t ↦ mul_nonneg (by positivity) (hK.kernelAntideriv_nonneg t)
  have hCK_pos : 0 < C_K := by
    have h1 : 0 < 8 / fkppDecayRate ^ 2 := div_pos (by norm_num) (sq_pos_of_pos fkppDecayRate_pos)
    dsimp [C_K]; linarith
  refine ⟨C_K, hCK_pos, fun θ hθ ↦ ?_⟩
  obtain ⟨δ_θ, hδ_pos, hδ16, hdec⟩ := slab_exponential_decay_at hK hθ
  refine ⟨δ_θ, hδ_pos, fun χ σ a c u hσ hsm ha hsol f hf_cont hf'_cont hf_deriv hf_per ↦ ?_⟩
  have ha1 : 1 ≤ a := by
    have h1 : 16 ≤ 1 / δ_θ := (le_div_iff₀ hδ_pos).mpr (by linarith)
    linarith
  have hχσ : |χ| / σ ≤ 1 / 16 := by
    have h1 : |χ| * σ⁻¹ ≤ δ_θ :=
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg χ)).trans hsm
    rw [div_eq_mul_inv]; exact h1.trans hδ16
  have hab : -a ≤ a := by linarith
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont
  let M : NNReal := ⟨max M' 0, le_max_right _ _⟩
  have hdist_le : ∀ x ∈ Icc (-a) a, ∀ y ∈ Icc (-a) a, |f x - f y| ≤ (M : ℝ) * |x - y| := by
    have hlt : ∀ {u v : ℝ}, u ∈ Icc (-a) a → v ∈ Icc (-a) a → u < v →
        |f v - f u| ≤ (M : ℝ) * |v - u| := by
      intro u v hu hv huv
      obtain ⟨η, hη, hEq⟩ := exists_hasDerivAt_eq_slope f (deriv f) huv
        (hf_cont.mono (Icc_subset_Icc hu.1 hv.2))
        (fun t ht ↦ hf_deriv t ⟨hu.1.trans_lt ht.1, ht.2.trans_le hv.2⟩)
      rw [show |f v - f u| = |deriv f η| * |v - u| by
        rw [hEq, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr huv.ne'))]]
      have hbd : |deriv f η| ≤ (M : ℝ) :=
        (hM' η ⟨hu.1.trans hη.1.le, hη.2.le.trans hv.2⟩).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    intro x hx y hy
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [abs_sub_comm, abs_sub_comm x]; exact hlt hx hy hxy
    · simp
    · exact hlt hy hx hyx
  have hf_lip : LipschitzOnWith M f (uIcc (-a) a) := by
    rw [uIcc_of_le hab]
    intro x hx y hy
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul M.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hdist_le x hx y hy)
  have hderiv_ae : ∀ᵐ t, t ∈ uIoc (-a) a → HasDerivAt f (deriv f t) t := by
    rw [uIoc_of_le hab]
    have hsub : {t : ℝ | ¬ (t ∈ Ioc (-a) a → HasDerivAt f (deriv f t) t)} ⊆ {a} := fun t ht ↦ by
      by_contra hne; apply ht; intro hmem
      exact hf_deriv t ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    exact ae_iff.mpr (measure_mono_null hsub (measure_singleton a))
  exact slab_poincare_ac hK hσ ha1 hθ hχσ hsol (hdec χ σ a c u hσ hsm ha hsol)
    hf_cont hf_lip.absolutelyContinuousOnInterval
    (hf'_cont.intervalIntegrable_of_Icc hab) ((hf'_cont.pow 2).intervalIntegrable_of_Icc hab)
    hderiv_ae
    (fun x y hx hy ↦ by
      rcases le_total x y with hxy | hyx
      · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
          (hf_cont.mono (Icc_subset_Icc hx.1 hy.2))
          (fun t ht ↦ hf_deriv t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩)
          ((hf'_cont.mono (Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy)
      · rw [intervalIntegral.integral_symm]
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx
          (hf_cont.mono (Icc_subset_Icc hy.1 hx.2))
          (fun t ht ↦ hf_deriv t ⟨hy.1.trans_lt ht.1, ht.2.trans_le hx.2⟩)
          ((hf'_cont.mono (Icc_subset_Icc hy.1 hx.2)).intervalIntegrable_of_Icc hyx)
        linarith)
    hf_per

/-- Weighted Poincaré inequalities (`l:poincare`, `\eqref{e:poincare1}`, `\eqref{e:poincare2}`) for
`C¹` periodic test functions on `[-a, a]`, with constant `C_K > 0` depending only on `K`. -/
theorem slab_poincare_c1 {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) :
    ∃ C_K > 0, ∀ θ ∈ Ioo (0 : ℝ) (1 / 4), ∃ δ_θ > 0,
      ∀ χ σ a c : ℝ, ∀ u : ℝ → ℝ,
        0 < σ → |χ| * (1 + σ⁻¹) ≤ δ_θ → 1 / δ_θ < a →
        IsSlabSolution K χ σ a 1 θ c u →
        ∀ f : ℝ → ℝ, ContinuousOn f (Icc (-a) a) → ContinuousOn (deriv f) (Icc (-a) a) →
          (∀ x ∈ Ioo (-a) a, HasDerivAt f (deriv f x) x) → f (-a) = f a →
          ∫ x in (-a)..a, slabAdvectionDeriv K χ σ a u x * f x ^ 2 ≤
              C_K * |χ| * (1 + σ ^ 2) / θ *
                ((∫ x in (-a)..a, u x * f x ^ 2) + ∫ x in (-a)..a, deriv f x ^ 2) ∧
            ∫ x in (-a)..a, |slabAdvection K χ σ a u x| * f x ^ 2 ≤
              C_K * |χ| * (1 + σ ^ 2) / θ *
                ((∫ x in (-a)..a, u x * f x ^ 2) + ∫ x in (-a)..a, deriv f x ^ 2) := by
  obtain ⟨C_K, hCK, h⟩ := slab_poincare_c1_abs hK
  refine ⟨C_K, hCK, fun θ hθ ↦ ?_⟩
  obtain ⟨δ_θ, hδ, h'⟩ := h θ hθ
  refine ⟨δ_θ, hδ, fun χ σ a c u hσ hsm ha hsol f hf_cont hf'_cont hf_deriv hf_per ↦ ?_⟩
  have hr := h' χ σ a c u hσ hsm ha hsol f hf_cont hf'_cont hf_deriv hf_per
  exact ⟨(le_abs_self _).trans hr.1, hr.2⟩

end Papers.arxiv_2102_06065
