module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00729.Preliminaries
public import Papers.arxiv_2110_00729.WeakIntegrability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Local-in-Time Existence of Strictly Positive Weak Solutions

Constructs an explicit, spatially constant, strictly positive weak solution in the sense of
Definition 3.1 (`IsWeakSolutionOn`) of Kirane–Fino–Kerbal (`arXiv:2110.00729v1`) on a short time
interval `(0, T)` for arbitrary parameters $d \ge 0$, $p > 1$, $q > 1$, $0 < \gamma < 1$, and
constant positive initial datum $u_0(x) = c > 0$.

## Main declarations

* `Papers.arxiv_2110_00729.exists_positive_local_weakSolution`: existence of $T > 0$ and a weak
  solution $u$ of (1.1) on $(0, T)$ with initial datum $u_0 \equiv c > 0$ satisfying
  $u(t, x) \ge c$ for all $(t, x) \in [0, T] \times \mathbb{R}^d$.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`): Section 3, Definition 3.1
  (`\label{definitionweak}`, `\label{weaksolution}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

section VolterraFixedPoint

private lemma abs_rpow_sub_rpow_le {q c a b : ℝ} (hq : 1 < q) (hc : 0 < c)
    (ha : a ∈ Set.Icc c (2 * c)) (hb : b ∈ Set.Icc c (2 * c)) :
    |a ^ q - b ^ q| ≤ q * (2 * c) ^ (q - 1) * |a - b| := by
  have hderiv : ∀ x ∈ Set.Icc c (2 * c),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ q) (q * x ^ (q - 1)) (Set.Icc c (2 * c)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hc hx.1).ne'
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hx0)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc c (2 * c), ‖q * x ^ (q - 1)‖ ≤ q * (2 * c) ^ (q - 1) := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans hc.le hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx0 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hx.2 (by linarith)) (by positivity)
  have hmv := (convex_Icc c (2 * c)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hb ha
  simpa only [Real.norm_eq_abs] using hmv

private def extIcc {T : ℝ} (hT : 0 < T) (y : C(Set.Icc (0 : ℝ) T, ℝ)) (t : ℝ) : ℝ :=
  y (Set.projIcc 0 T hT.le t)

private lemma continuous_extIcc {T : ℝ} (hT : 0 < T) (y : C(Set.Icc (0 : ℝ) T, ℝ)) :
    Continuous (extIcc hT y) :=
  y.continuous.comp continuous_projIcc

private lemma extIcc_of_mem {T : ℝ} (hT : 0 < T) (y : C(Set.Icc (0 : ℝ) T, ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    extIcc hT y t = y ⟨t, ht⟩ := by
  simp [extIcc, Set.projIcc_of_mem hT.le ht]

private lemma extIcc_mem_Icc {T c : ℝ} (hT : 0 < T) {y : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hy : ∀ τ : Set.Icc (0 : ℝ) T, y τ ∈ Set.Icc c (2 * c)) (t : ℝ) :
    extIcc hT y t ∈ Set.Icc c (2 * c) :=
  hy (Set.projIcc 0 T hT.le t)

private def volterraOp {T : ℝ} (hT : 0 < T) {q γ : ℝ} (hq : 0 < q) (hγ1 : γ < 1) (c : ℝ)
    (y : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := c + Real.Gamma (1 - γ) *
    MeasureTheory.riemannLiouvilleIntegral (2 - γ) 0 (fun s ↦ extIcc hT y s ^ q) t.1
  continuous_toFun := by
    have hf : ContinuousOn (fun s ↦ extIcc hT y s ^ q) (Set.Icc 0 T) :=
      ((continuous_extIcc hT y).rpow_const fun _ ↦ Or.inr hq.le).continuousOn
    have hrl : ContinuousOn
        (MeasureTheory.riemannLiouvilleIntegral (2 - γ) 0 (fun s ↦ extIcc hT y s ^ q))
        (Set.Icc 0 T) :=
      MeasureTheory.continuousOn_riemannLiouvilleIntegral (by linarith : 0 < 2 - γ) hT.le hf
    exact continuous_const.add
      (continuous_const.mul (hrl.comp_continuous continuous_subtype_val fun t ↦ t.2))

private lemma exists_volterra_fixedPoint {q γ c : ℝ}
    (hq : 1 < q) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) :
    ∃ (T : ℝ) (hT : 0 < T), ∃ y : C(Set.Icc (0 : ℝ) T, ℝ),
      (∀ t : Set.Icc (0 : ℝ) T, y t ∈ Set.Icc c (2 * c)) ∧
        ∀ t : Set.Icc (0 : ℝ) T,
          y t = c + Real.Gamma (1 - γ) *
            MeasureTheory.riemannLiouvilleIntegral (2 - γ) 0 (fun s ↦ extIcc hT y s ^ q) t.1 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h2γ : 1 < 2 - γ := by linarith
  have h3γ : 0 < 3 - γ := by linarith [hγ0]
  have hG1 : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos h1γ
  have hG3 : 0 < Real.Gamma (3 - γ) := Real.Gamma_pos_of_pos h3γ
  let M₁ : ℝ := Real.Gamma (1 - γ) * (2 * c) ^ q / Real.Gamma (3 - γ)
  let M₂ : ℝ := Real.Gamma (1 - γ) * q * (2 * c) ^ (q - 1) / Real.Gamma (3 - γ)
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  let T : ℝ := min 1 (min (c / M₁) ((1 / 2) / M₂))
  have hT : 0 < T := lt_min zero_lt_one (lt_min (div_pos hc hM₁) (div_pos (by norm_num) hM₂))
  have hT1 : T ≤ 1 := min_le_left _ _
  have hTrpow : T ^ (2 - γ) ≤ T := by
    calc T ^ (2 - γ) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hT hT1 (by linarith)
      _ = T := Real.rpow_one T
  have hTM₁ : M₁ * T ^ (2 - γ) ≤ c := by
    calc M₁ * T ^ (2 - γ) ≤ M₁ * T := mul_le_mul_of_nonneg_left hTrpow hM₁.le
      _ ≤ M₁ * (c / M₁) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hM₁.le
      _ = c := mul_div_cancel₀ c hM₁.ne'
  have hTM₂ : M₂ * T ^ (2 - γ) ≤ 1 / 2 := by
    calc M₂ * T ^ (2 - γ) ≤ M₂ * T := mul_le_mul_of_nonneg_left hTrpow hM₂.le
      _ ≤ M₂ * ((1 / 2) / M₂) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hM₂.le
      _ = 1 / 2 := mul_div_cancel₀ (1 / 2) hM₂.ne'
  have hq0 : 0 < q := by linarith
  let I_T := Set.Icc (0 : ℝ) T
  let S : Set C(I_T, ℝ) := {y | ∀ t : I_T, y t ∈ Set.Icc c (2 * c)}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ t : I_T, {y : C(I_T, ℝ) | y t ∈ Set.Icc c (2 * c)} := by
      ext y; simp [S]
    rw [heq]
    exact isClosed_iInter fun t ↦ isClosed_Icc.preimage (continuous_eval_const t)
  have hS_maps : MapsTo (volterraOp hT hq0 hγ1 c) S S := by
    intro y hy t
    have hy_ext := extIcc_mem_Icc hT hy
    have hnn : 0 ≤ MeasureTheory.riemannLiouvilleIntegral (2 - γ) 0
        (fun s ↦ extIcc hT y s ^ q) t.1 :=
      MeasureTheory.riemannLiouvilleIntegral_nonneg (by linarith) fun s _ ↦
        Real.rpow_nonneg (le_trans hc.le (hy_ext s).1) _
    dsimp [volterraOp]
    refine ⟨by linarith [mul_nonneg hG1.le hnn], ?_⟩
    have hbd_f : ∀ s ∈ Set.Ioo (0 : ℝ) t.1, ‖extIcc hT y s ^ q‖ ≤ (2 * c) ^ q := by
      intro s _
      have hs0 : 0 ≤ extIcc hT y s := le_trans hc.le (hy_ext s).1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs0 _)]
      exact Real.rpow_le_rpow hs0 (hy_ext s).2 (by linarith)
    have hrl := MeasureTheory.norm_riemannLiouvilleIntegral_le (by linarith : 0 < 2 - γ) t.2.1 hbd_f
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, sub_zero, show (2 - γ) + 1 = 3 - γ by ring] at hrl
    have htp : t.1 ^ (2 - γ) ≤ T ^ (2 - γ) :=
      Real.rpow_le_rpow t.2.1 t.2.2 (by linarith)
    have hprod : Real.Gamma (1 - γ) *
        MeasureTheory.riemannLiouvilleIntegral (2 - γ) 0 (fun s ↦ extIcc hT y s ^ q) t.1 ≤ c := by
      calc Real.Gamma (1 - γ) *
            MeasureTheory.riemannLiouvilleIntegral (2 - γ) 0 (fun s ↦ extIcc hT y s ^ q) t.1
          ≤ Real.Gamma (1 - γ) * ((2 * c) ^ q * T ^ (2 - γ) / Real.Gamma (3 - γ)) :=
            mul_le_mul_of_nonneg_left
              (hrl.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htp (by positivity))
                hG3.le)) hG1.le
        _ = M₁ * T ^ (2 - γ) := by dsimp [M₁]; ring
        _ ≤ c := hTM₁
    linarith
  have hS_contr :
      ContractingWith (1 / 2 : ℝ≥0) (hS_maps.restrict (volterraOp hT hq0 hγ1 c) S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    change dist (volterraOp hT hq0 hγ1 c y₁.1) (volterraOp hT hq0 hγ1 c y₂.1) ≤
      (1 / 2 : ℝ) * dist y₁.1 y₂.1
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have hf₁ : ContinuousOn (fun s ↦ extIcc hT y₁.1 s ^ q) (Set.Icc 0 t.1) :=
      ((continuous_extIcc hT y₁.1).rpow_const fun _ ↦ Or.inr hq0.le).continuousOn
    have hf₂ : ContinuousOn (fun s ↦ extIcc hT y₂.1 s ^ q) (Set.Icc 0 t.1) :=
      ((continuous_extIcc hT y₂.1).rpow_const fun _ ↦ Or.inr hq0.le).continuousOn
    have hdiff : volterraOp hT hq0 hγ1 c y₁.1 t - volterraOp hT hq0 hγ1 c y₂.1 t =
        Real.Gamma (1 - γ) * MeasureTheory.riemannLiouvilleIntegral (2 - γ) 0
          (fun s ↦ extIcc hT y₁.1 s ^ q - extIcc hT y₂.1 s ^ q) t.1 := by
      dsimp [volterraOp]
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← MeasureTheory.riemannLiouvilleIntegral_sub
        (hf₁.riemannLiouvilleIntegrable (by linarith))
        (hf₂.riemannLiouvilleIntegrable (by linarith))]
      rfl
    have hbd_diff : ∀ s ∈ Set.Ioo (0 : ℝ) t.1,
        ‖extIcc hT y₁.1 s ^ q - extIcc hT y₂.1 s ^ q‖ ≤
          q * (2 * c) ^ (q - 1) * dist y₁.1 y₂.1 := by
      intro s _
      rw [Real.norm_eq_abs]
      refine (abs_rpow_sub_rpow_le hq hc (extIcc_mem_Icc hT y₁.2 s)
        (extIcc_mem_Icc hT y₂.2 s)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [extIcc, Real.dist_eq] using
        ContinuousMap.dist_apply_le_dist (f := y₁.1) (g := y₂.1) (Set.projIcc 0 T hT.le s)
    have hrl :=
      MeasureTheory.norm_riemannLiouvilleIntegral_le (by linarith : 0 < 2 - γ) t.2.1 hbd_diff
    rw [sub_zero, show (2 - γ) + 1 = 3 - γ by ring] at hrl
    have htp : t.1 ^ (2 - γ) ≤ T ^ (2 - γ) :=
      Real.rpow_le_rpow t.2.1 t.2.2 (by linarith)
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hG1, ← Real.norm_eq_abs]
    calc Real.Gamma (1 - γ) * ‖MeasureTheory.riemannLiouvilleIntegral (2 - γ) 0
          (fun s ↦ extIcc hT y₁.1 s ^ q - extIcc hT y₂.1 s ^ q) t.1‖
        ≤ Real.Gamma (1 - γ) *
            ((q * (2 * c) ^ (q - 1) * dist y₁.1 y₂.1) * T ^ (2 - γ) / Real.Gamma (3 - γ)) := by
          refine mul_le_mul_of_nonneg_left (hrl.trans ?_) hG1.le
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htp (by positivity)) hG3.le
      _ = (M₂ * T ^ (2 - γ)) * dist y₁.1 y₂.1 := by dsimp [M₂]; ring
      _ ≤ (1 / 2) * dist y₁.1 y₂.1 :=
          mul_le_mul_of_nonneg_right hTM₂ dist_nonneg
  let y₀ : C(I_T, ℝ) := ContinuousMap.const I_T c
  have hy₀ : y₀ ∈ S := fun _ ↦ ⟨by simp [y₀], by simp [y₀]; linarith⟩
  obtain ⟨y, hyS, hy_fix, _, _⟩ :=
    hS_contr.exists_fixedPoint' hS_closed.isComplete hS_maps hy₀ (edist_ne_top _ _)
  refine ⟨T, hT, y, hyS, fun t ↦ ?_⟩
  exact (DFunLike.congr_fun hy_fix t).symm

end VolterraFixedPoint

section LocalSolution

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn {a b x : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun z ↦ ∫ s in Set.Ioo a z, g s) (g x) x := by
  have hab : a ≤ b := (hx.1.trans hx.2).le
  let gext : ℝ → ℝ := fun s ↦ g (Set.projIcc a b hab s)
  have hgext_cont : Continuous gext :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc a b hab s).2
  have hgext_eq : ∀ s ∈ Set.Icc a b, gext s = g s := fun s hs ↦ by
    simp [gext, Set.projIcc_of_mem hab hs]
  have hd : HasDerivAt (fun z ↦ ∫ s in a..z, gext s) (gext x) x :=
    intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable a x)
      hgext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hgext_cont.continuousAt
  rw [hgext_eq x (Set.Ioo_subset_Icc_self hx)] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  rw [intervalIntegral.integral_of_le hz.1.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  exact (hgext_eq s ⟨hs.1.le, hs.2.le.trans hz.2.le⟩).symm

private lemma contTimeL2Loc_of_continuous_fst {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : Continuous y) :
    ContTimeL2Loc d T (fun z ↦ y z.1) := by
  refine ⟨fun t _ K _ hKc ↦ ?_, fun K hK ↦ ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    exact memLp_const (y t)
  · let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict K
    have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    let U : Set.Icc (0 : ℝ) T → Lp ℝ 2 μ := fun t ↦ MeasureTheory.Lp.const 2 μ (y t.1)
    refine ⟨U, ?_, fun t ↦ MeasureTheory.Lp.coeFn_const 2 μ (y t.1)⟩
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let C : ℝ := ((μ Set.univ) ^ (1 / (2 : ℝ))).toReal
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
    have hcont_y : ContinuousAt (fun t : Set.Icc (0 : ℝ) T ↦ y t.1) t₀ :=
      hy.continuousAt.comp continuous_subtype_val.continuousAt
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont_y (ε / (C + 1)) (by positivity)
    refine ⟨δ, hδ0, fun t ht ↦ ?_⟩
    have hbd : ∀ᵐ x ∂μ, ‖(U t - U t₀) x‖ ≤ |y t.1 - y t₀.1| := by
      filter_upwards [MeasureTheory.Lp.coeFn_sub (U t) (U t₀),
        MeasureTheory.Lp.coeFn_const 2 μ (y t.1),
        MeasureTheory.Lp.coeFn_const 2 μ (y t₀.1)] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Function.const_apply, Function.const_apply, Real.norm_eq_abs]
    have hel : eLpNorm (⇑(U t - U t₀)) 2 μ ≤
        ENNReal.ofReal |y t.1 - y t₀.1| * (μ Set.univ) ^ (1 / (2 : ℝ)) := by
      simpa [one_div, mul_comm] using
        eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable (U t - U t₀)) hbd
    have hnorm : ‖U t - U t₀‖ ≤ |y t.1 - y t₀.1| * C := by
      rw [MeasureTheory.Lp.norm_def]
      calc (eLpNorm (⇑(U t - U t₀)) 2 μ).toReal
          ≤ (ENNReal.ofReal |y t.1 - y t₀.1| * (μ Set.univ) ^ (1 / (2 : ℝ))).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ)).ne) hel
        _ = |y t.1 - y t₀.1| * C := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    rw [dist_eq_norm]
    calc ‖U t - U t₀‖ ≤ |y t.1 - y t₀.1| * C := hnorm
      _ ≤ |y t.1 - y t₀.1| * (C + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (C + 1)) * (C + 1) :=
          mul_lt_mul_of_pos_right (by simpa [Real.dist_eq] using hδ ht) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma memLocalSpaceTimeLp_of_continuous {d : ℕ} {T : ℝ} (r : ℝ≥0∞)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u) :
    MemLocalSpaceTimeLp d r T u := fun _ hK ↦
  hu.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_Icc.prod hK)
    (measurableSet_Ioo.prod hK.measurableSet)
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl) r

/-- **Local-in-time existence of strictly positive weak solutions**: for every $d \ge 0$,
$p \in \mathbb{R}$, $q > 1$, $0 < \gamma < 1$, and constant positive initial datum $u_0(x) = c > 0$,
there exist $T > 0$ and a weak solution $u$ of (1.1) on $(0, T)$ in the sense of Definition 3.1
(`IsWeakSolutionOn`) satisfying $u(t, x) \ge c$ for all $(t, x) \in [0, T] \times \mathbb{R}^d$. -/
theorem exists_positive_local_weakSolution {d : ℕ} {p q γ c : ℝ}
    (hq : 1 < q) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) :
    ∃ T > 0, ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsWeakSolutionOn d p q γ T (fun _ ↦ c) u ∧ ∀ t ∈ Set.Icc 0 T, ∀ x, c ≤ u (t, x) := by
  obtain ⟨T, hT, y, hy_mem, hy_fix⟩ := exists_volterra_fixedPoint hq hγ0 hγ1 hc
  let y_ext : ℝ → ℝ := extIcc hT y
  have hy_cont : Continuous y_ext := continuous_extIcc hT y
  have hy_bounds : ∀ t : ℝ, c ≤ y_ext t ∧ y_ext t ≤ 2 * c := fun t ↦ extIcc_mem_Icc hT hy_mem t
  let f : ℝ → ℝ := fun s ↦ y_ext s ^ q
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    (hy_cont.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
  let g : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 f
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    MeasureTheory.continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hγ1) hT.le hf_cont
  let dy_ext : ℝ → ℝ := fun t ↦ Real.Gamma (1 - γ) * g (Set.projIcc 0 T hT.le t)
  have hdy_cont : Continuous dy_ext :=
    continuous_const.mul (hg_cont.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (Set.projIcc 0 T hT.le t).2)
  have hy_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt y_ext (dy_ext t) t := by
    intro t ht
    have hgt : dy_ext t = Real.Gamma (1 - γ) * g t := by
      simp [dy_ext, Set.projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self ht)]
    rw [hgt]
    have hint_g : HasDerivAt (fun z ↦ ∫ s in Set.Ioo 0 z, g s) (g t) t :=
      hasDerivAt_setIntegral_Ioo_of_continuousOn hg_cont ht
    have hev : y_ext =ᶠ[𝓝 t] fun z ↦ c + Real.Gamma (1 - γ) * ∫ s in Set.Ioo 0 z, g s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
      have hz_icc : z ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hz
      dsimp [y_ext]
      rw [extIcc_of_mem hT y hz_icc, hy_fix ⟨z, hz_icc⟩]
      have hsemi := MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
        one_pos (sub_pos.mpr hγ1) hf_cont hz_icc
      rw [show (1 : ℝ) + (1 - γ) = 2 - γ by ring,
        MeasureTheory.riemannLiouvilleIntegral_one] at hsemi
      rw [← hsemi]
    exact (((hasDerivAt_const t c).add (hint_g.const_mul (Real.Gamma (1 - γ)))).congr_deriv
      (zero_add _)).congr_of_eventuallyEq hev
  let u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ y_ext z.1
  let ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ dy_ext z.1
  have hu_cont : Continuous u := hy_cont.comp continuous_fst
  have hut_cont : Continuous ut := hdy_cont.comp continuous_fst
  have hu_grad : HasSlabWeakGrad T u 0 := Eventually.of_forall fun t ↦
    TauCeti.hasWeakFDerivOn_iff.2 fun _ ↦ by
      simpa [u] using TauCeti.hasWeakLineDerivOn_const (y_ext t)
  have hu_w1p : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u :=
    ⟨memLocalSpaceTimeLp_of_continuous (ENNReal.ofReal p) hu_cont,
      0, hu_grad, fun _ _ ↦ MemLp.zero⟩
  have hu_dt : HasSlabWeakTimeDeriv T u ut := by
    rw [hasSlabWeakTimeDeriv_def, Measure.volume_eq_prod]
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hu_cont.locallyIntegrable.locallyIntegrableOn _)
      (hut_cont.locallyIntegrable.locallyIntegrableOn _) fun z hz ↦ ?_
    change z ∈ spaceTimeSlab d T at hz
    rw [mem_spaceTimeSlab_iff] at hz
    change HasDerivAt (fun s : ℝ ↦ y_ext (z.1 + s * 1)) (dy_ext z.1) 0
    have hlin : (fun s : ℝ ↦ y_ext (z.1 + s * 1)) = fun s : ℝ ↦ y_ext (z.1 + s) := by
      ext s; ring_nf
    rw [hlin]
    exact HasDerivAt.comp_const_add z.1 0 (by simpa using hy_deriv z.1 hz)
  have hu_w12 : MemW12TimeL2Loc d T u :=
    ⟨memLocalSpaceTimeLp_of_continuous 2 hu_cont,
      ut, hu_dt, fun _ hK ↦ memLocalSpaceTimeLp_of_continuous 2 hut_cont _ hK⟩
  have hgrad_ae : slabWeakGrad T u =ᵐ[volume.restrict (spaceTimeSlab d T)] 0 :=
    hu_w1p.slabWeakGrad_ae_eq hu_grad aestronglyMeasurable_const
  have hdt_ae : slabWeakTimeDeriv T u =ᵐ[volume.restrict (spaceTimeSlab d T)] ut :=
    hu_w12.slabWeakTimeDeriv_ae_eq hu_dt
  refine ⟨T, hT, u, ?_, fun t _ x ↦ (hy_bounds t).1⟩
  rw [isWeakSolutionOn_iff]
  refine ⟨contTimeL2Loc_of_continuous_fst hy_cont,
    memLocalSpaceTimeLp_of_continuous (ENNReal.ofReal (2 * q)) hu_cont,
    hu_w1p, hu_w12,
    Eventually.of_forall fun z ↦ le_trans hc.le (hy_bounds z.1).1,
    Eventually.of_forall fun x ↦ ?_,
    fun φ _ ↦ ?_⟩
  · dsimp [u, y_ext]
    rw [extIcc_of_mem hT y ⟨le_rfl, hT.le⟩, hy_fix ⟨0, le_rfl, hT.le⟩,
      MeasureTheory.riemannLiouvilleIntegral_same, mul_zero, add_zero]
  · have hflux : ∫ z in spaceTimeSlab d T,
        inner ℝ (pLaplacianFlux p (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z) ∂volume = 0 := by
      have hzero : (fun z ↦ inner ℝ (pLaplacianFlux p (slabWeakGrad T u z))
          (halfSpaceWeakGrad φ z)) =ᵐ[volume.restrict (spaceTimeSlab d T)] 0 := by
        filter_upwards [hgrad_ae] with z hz
        simp [hz, pLaplacianFlux_zero]
      simp [integral_congr_ae hzero]
    have htime : ∫ z in spaceTimeSlab d T, slabWeakTimeDeriv T u z * φ z ∂volume =
        Real.Gamma (1 - γ) * ∫ z in spaceTimeSlab d T,
          MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
            φ z ∂volume := by
      have heq : (fun z ↦ slabWeakTimeDeriv T u z * φ z) =ᵐ[volume.restrict (spaceTimeSlab d T)]
          fun z ↦ Real.Gamma (1 - γ) *
            (MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
              φ z) := by
        filter_upwards [ae_restrict_mem (measurableSet_spaceTimeSlab d T), hdt_ae] with z hz hdz
        rw [mem_spaceTimeSlab_iff] at hz
        rw [hdz]
        dsimp [ut, dy_ext, g, f, u]
        rw [Set.projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hz), mul_assoc]
      rw [integral_congr_ae heq, integral_const_mul]
    rw [hflux, zero_add, htime]

end LocalSolution

end Papers.arxiv_2110_00729

end
