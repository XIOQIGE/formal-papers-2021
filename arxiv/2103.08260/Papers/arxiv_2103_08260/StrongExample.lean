module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.StrongDegeneracy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

/-!
# Strong-Degeneration Example `a(x) = |x - 1|^(7/4)` and Zero-Flux Transmission `(1.0c)`

This module formalizes the explicit strong-degeneration example from Section 1 (`main.tex:506-532`)
on `Ω = (0, 2)` with `a(x) = |x - 1|^(7/4)` and
`y(x) = |x - 1|^(-1/4) - 1` (`x ∈ (0, 1)`), `|x - 1|^(1/2)` (`x ∈ [1, 2)`), establishing:
* strong interior degeneration `1/a ∉ L¹(Ω)`,
* membership `y ∈ H¹_a(Ω)` (`‖y‖_a < +∞`),
* discontinuity of the second kind `lim_{x ↗ 1} y(x) = +∞`,
* exact weighted flux `a(x) y'(x) = +(1/4)|x - 1|^(1/2)` on `(0, 1)` (noting the corrected `+1/4`
  sign relative to `main.tex:522`) and `+(1/2)|x - 1|^(5/4)` on `(1, 2)`,
* zero-flux transmission conditions `(1.0c)`:
  `lim_{x ↗ 1} a(x) y'(x) = lim_{x ↘ 1} a(x) y'(x) = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

private lemma ite_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by
  simp [hc]

private lemma ite_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := by
  simp [hc]

private lemma exists_h1a_of_bounded_deriv_primitive {D : SpatialDomain} (W : DegenerateWeight D)
    {g : ℝ → ℝ} (K : ℝ) (hg_meas : AEStronglyMeasurable g (volume.restrict D.omega))
    (hg_bd : ∀ x, ‖g x‖ ≤ K) :
    ∃ G : WeightedH1Jet D W, G ∈ h1aSubmodule D W ∧
      (G.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
        (fun x ↦ ∫ s in D.c..(projIcc D.c D.d D.c_le_d x : ℝ), g s) ∧
      (G.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] g := by
  have : IsFiniteMeasure (volume.restrict (D.omegaOpens : Set ℝ)) :=
    isFiniteMeasure_restrict_omega D
  have hg_memLp : MemLp g 2 (volume.restrict (D.omegaOpens : Set ℝ)) :=
    MemLp.of_bound hg_meas K (Eventually.of_forall hg_bd)
  have hg_int : IntervalIntegrable g volume D.c D.d :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le D.c_le_d).2 (hg_memLp.integrable one_le_two)
  let pFun : ℝ → ℝ := fun t ↦ ∫ s in D.c..t, g s
  have hp_cont : ContinuousOn pFun (uIcc D.c D.d) :=
    intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  obtain ⟨x₀, _, hx₀⟩ := isCompact_uIcc.exists_isMaxOn ⟨D.c, left_mem_uIcc⟩ hp_cont.norm
  have hv : MemLp pFun 2 (volume.restrict (D.omegaOpens : Set ℝ)) :=
    MemLp.of_bound
      ((hp_cont.mono (Ioo_subset_Icc_self.trans Icc_subset_uIcc)).aestronglyMeasurable
        measurableSet_Ioo)
      ‖pFun x₀‖
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        hx₀ (Ioo_subset_Icc_self.trans Icc_subset_uIcc <| hx))
  have hw : HasWeakFDerivOn volume D.omegaOpens pFun (fun t ↦ innerSL ℝ (g t)) := by
    apply hasWeakFDerivOn_iff.2
    intro v
    change HasWeakLineDerivOn volume ⟨Ioo D.c D.d, isOpen_Ioo⟩ (fun t ↦ ∫ s in D.c..t, g s) _ v
    simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using
      (hasWeakLineDerivOn_intervalIntegral_left (hg_memLp.integrable one_le_two)).smul_direction v
  have hder_congr :
      (fun t ↦ innerSL ℝ (g t)) =ᵐ[volume.restrict (D.omegaOpens : Set ℝ)]
        (fun t ↦ innerSL ℝ ((hg_memLp.toLp g : ℝ → ℝ) t)) := by
    filter_upwards [hg_memLp.coeFn_toLp] with t ht
    exact congrArg (innerSL ℝ) ht.symm
  let w : W1p volume D.omegaOpens 2 := W1p.mk (hv.toLp pFun) (hg_memLp.toLp g)
    ((hw.congr_ae hv.coeFn_toLp.symm).congr_ae_deriv hder_congr)
  have hval : (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (D.omegaOpens : Set ℝ)] pFun := by
    dsimp only [w]
    simpa only [W1p.value_mk] using hv.coeFn_toLp
  have hgrad : (W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (D.omegaOpens : Set ℝ)] g := by
    dsimp only [w]
    simpa only [W1p.gradient_mk] using hg_memLp.coeFn_toLp
  let G : WeightedH1Jet D W := WeightedH1Jet.ofW1pL D W w
  have hcoe_val :
      ((G.value : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ))) : ℝ → ℝ) =
        (W1p.value w : ℝ → ℝ) :=
    congrArg (fun f : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ)) ↦ (f : ℝ → ℝ))
      (WeightedH1Jet.ofW1pL_value (D := D) (W := W) w)
  refine ⟨G, ofW1pL_mem_h1aSubmodule w, ?_, ?_⟩
  · change ∀ᵐ x ∂volume.restrict (D.omegaOpens : Set ℝ),
      ((G.value : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ))) : ℝ → ℝ) x = _
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hx_om
    rw [hcoe_val, hx]
    dsimp only [pFun]
    have hproj : (projIcc D.c D.d D.c_le_d x : ℝ) = x := by
      rw [projIcc_of_mem D.c_le_d (Ioo_subset_Icc_self hx_om)]
    rw [hproj]
  · exact EventuallyEq.trans
      ((restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
        (WeightedH1Jet.ofW1pL_deriv_ae w))
      hgrad

/-- Complete formalization of the strong-degeneration example (`main.tex:506-532`) on `Ω = (0, 2)`
with `a(x) = |x - 1|^(7/4)` and `y(x) = (1 - x)^(-1/4) - 1` (`x ∈ (0, 1)`),
`(x - 1)^(1/2)` (`x ∈ [1, 2)`), proving `1/a ∉ L¹(Ω)`, `y ∈ H¹_a(Ω)`, second-kind blow-up
`lim_{x ↗ 1} y(x) = +∞`, exact weighted flux `a(x) y'(x) = +(1/4)(1 - x)^(1/2)` on `(0, 1)` and
`+(1/2)(x - 1)^(5/4)` on `(1, 2)`, and the zero-flux transmission limits `(1.0c)`. -/
theorem exists_strong_example_74_flux_and_blowup :
    ∃ (W : DegenerateWeight SpatialDomain.unitSymm),
      (∀ x, W.a x = |x - 1| ^ (7 / 4 : ℝ)) ∧
      W.IsStrongDegeneration ∧
      ∃ (J : WeightedH1Jet SpatialDomain.unitSymm W)
        (hJ : J ∈ h1aSubmodule SpatialDomain.unitSymm W),
        let yW : W1a SpatialDomain.unitSymm W := ⟨J, h1aSubmodule_le_w1aSubmodule hJ⟩
        (J.value : ℝ → ℝ) =ᵐ[volume.restrict SpatialDomain.unitSymm.omega]
          (fun x ↦ if x < 1 then (1 - x) ^ (-(1 / 4 : ℝ)) - 1 else (x - 1) ^ (1 / 2 : ℝ)) ∧
        Tendsto (leftRep SpatialDomain.unitSymm W yW) (𝓝[<] 1) atTop ∧
        (∀ x ∈ Ioo (0 : ℝ) 1,
          W.a x * deriv (leftRep SpatialDomain.unitSymm W yW) x =
            (1 / 4 : ℝ) * |x - 1| ^ (1 / 2 : ℝ)) ∧
        (∀ x ∈ Ioo (1 : ℝ) 2,
          W.a x * deriv (rightRep SpatialDomain.unitSymm W yW) x =
            (1 / 2 : ℝ) * |x - 1| ^ (5 / 4 : ℝ)) ∧
        Tendsto (fun x ↦ W.a x * deriv (leftRep SpatialDomain.unitSymm W yW) x) (𝓝[<] 1) (𝓝 0) ∧
        Tendsto (fun x ↦ W.a x * deriv (rightRep SpatialDomain.unitSymm W yW) x)
          (𝓝[>] 1) (𝓝 0) := by
  let D := SpatialDomain.unitSymm
  obtain ⟨W, hWa, hW_notint, J₀, hJ₀_w1a, hJ₀_val, _, _⟩ :=
    exists_paper_example_w1a_not_literal_w1a
  have hstrong : W.IsStrongDegeneration :=
    (DegenerateWeight.isStrongDegeneration_iff W).2 hW_notint
  let yFun : ℝ → ℝ := fun x ↦
    if x < 1 then (1 - x) ^ (-(1 / 4 : ℝ)) - 1 else (x - 1) ^ (1 / 2 : ℝ)
  let yDer : ℝ → ℝ := fun x ↦
    if x < 1 then (1 / 4 : ℝ) * (1 - x) ^ (-(5 / 4 : ℝ))
    else (1 / 2 : ℝ) * (x - 1) ^ (-(1 / 2 : ℝ))
  have hval_mem : MemLp yFun 2 (volume.restrict D.omega) :=
    (Lp.memLp J₀.value).ae_eq hJ₀_val
  have hL_eq₀ : ∀ {V_W : DegenerateWeight D} (u : W1a D V_W),
      (u.1.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] yFun →
      ∀ x ∈ Ioo (0 : ℝ) 1, leftRep D V_W u x = (1 - x) ^ (-(1 / 4 : ℝ)) - 1 := by
    intro V_W u hu_val x hx
    let b : ℝ := (x + 1) / 2
    have hxb : x < b := by dsimp [b]; linarith [hx.2]
    have hb1 : b < 1 := by dsimp [b]; linarith [hx.2]
    have hae_oo : leftRep D V_W u =ᵐ[volume.restrict (Ioo 0 b)]
        fun t ↦ (1 - t) ^ (-(1 / 4 : ℝ)) - 1 := by
      have hsub1 : Ioo (0 : ℝ) b ⊆ Ioo D.c 1 := by
        dsimp only [D]; rw [SpatialDomain.unitSymm_c]; exact Ioo_subset_Ioo_right hb1.le
      have hsub2 : Ioo (0 : ℝ) b ⊆ D.omega := by
        rw [D.omega_def]; dsimp only [D]
        rw [SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d]
        exact Ioo_subset_Ioo_right (by linarith)
      have h1 := (leftRep_ae_eq_value D V_W u).filter_mono
        (ae_mono (Measure.restrict_mono hsub1 le_rfl))
      have h2 := hu_val.filter_mono (ae_mono (Measure.restrict_mono hsub2 le_rfl))
      filter_upwards [h1.trans h2, ae_restrict_mem measurableSet_Ioo] with t ht ht_oo
      exact ht.trans (ite_pos (ht_oo.2.trans hb1))
    have hae_cc : leftRep D V_W u =ᵐ[volume.restrict (Icc 0 b)]
        fun t ↦ (1 - t) ^ (-(1 / 4 : ℝ)) - 1 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact hae_oo
    have hcl : ContinuousOn (leftRep D V_W u) (Icc 0 b) :=
      (leftRep_continuousOn D V_W u).mono fun t ht ↦
        ⟨by dsimp only [D]; rw [SpatialDomain.unitSymm_c]; exact ht.1, ht.2.trans_lt hb1⟩
    have hcr : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (-(1 / 4 : ℝ)) - 1) (Icc 0 b) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
        Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [ht.2, hb1])).sub continuousOn_const
    exact Measure.eqOn_Icc_of_ae_eq volume (by linarith [hx.1, hxb]) hae_cc hcl hcr
      ⟨hx.1.le, hxb.le⟩
  have hR_eq₀ : ∀ {V_W : DegenerateWeight D} (u : W1a D V_W),
      (u.1.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] yFun →
      ∀ x ∈ Ioo (1 : ℝ) 2, rightRep D V_W u x = (x - 1) ^ (1 / 2 : ℝ) := by
    intro V_W u hu_val x hx
    let a : ℝ := (1 + x) / 2
    have ha1 : 1 < a := by dsimp [a]; linarith [hx.1]
    have hax : a < x := by dsimp [a]; linarith [hx.1]
    have hae_oo : rightRep D V_W u =ᵐ[volume.restrict (Ioo a 2)]
        fun t ↦ (t - 1) ^ (1 / 2 : ℝ) := by
      have hsub1 : Ioo a (2 : ℝ) ⊆ Ioo 1 D.d := by
        dsimp only [D]; rw [SpatialDomain.unitSymm_d]; exact Ioo_subset_Ioo_left ha1.le
      have hsub2 : Ioo a (2 : ℝ) ⊆ D.omega := by
        rw [D.omega_def]; dsimp only [D]
        rw [SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d]
        exact Ioo_subset_Ioo_left (by linarith)
      have h1 := (rightRep_ae_eq_value D V_W u).filter_mono
        (ae_mono (Measure.restrict_mono hsub1 le_rfl))
      have h2 := hu_val.filter_mono (ae_mono (Measure.restrict_mono hsub2 le_rfl))
      filter_upwards [h1.trans h2, ae_restrict_mem measurableSet_Ioo] with t ht ht_oo
      exact ht.trans (ite_neg (not_lt.2 (ha1.trans ht_oo.1).le))
    have hae_cc : rightRep D V_W u =ᵐ[volume.restrict (Icc a 2)]
        fun t ↦ (t - 1) ^ (1 / 2 : ℝ) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact hae_oo
    have hcl : ContinuousOn (rightRep D V_W u) (Icc a 2) :=
      (rightRep_continuousOn D V_W u).mono fun t ht ↦
        ⟨ha1.trans_le ht.1, by dsimp only [D]; rw [SpatialDomain.unitSymm_d]; exact ht.2⟩
    have hcr : ContinuousOn (fun t : ℝ ↦ (t - 1) ^ (1 / 2 : ℝ)) (Icc a 2) :=
      (continuousOn_id.sub continuousOn_const).rpow_const fun t ht ↦
        Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [ht.1, ha1])
    exact Measure.eqOn_Icc_of_ae_eq volume (by linarith [hax, hx.2]) hae_cc hcl hcr
      ⟨hax.le, hx.2.le⟩
  have hJ₀_der_ae : (J₀.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] yDer := by
    let u₀ : W1a D W := ⟨J₀, hJ₀_w1a⟩
    have hsplit : volume.restrict D.omega = volume.restrict (Ioo (0 : ℝ) 1 ∪ Ioo 1 2) := by
      refine Measure.restrict_congr_set ?_
      filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
      rw [D.omega_def]; dsimp only [D]
      rw [SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d]
      exact ⟨fun ⟨h0, h2⟩ ↦ (lt_or_gt_of_ne hx).imp (⟨h0, ·⟩) (⟨·, h2⟩),
        fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)⟩
    have haeL_der : (J₀.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] yDer := by
      let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
      have hb0 : ∀ n : ℕ, 0 < b n := fun n ↦ by
        have : 1 / ((n : ℝ) + 2) < 1 :=
          div_lt_self zero_lt_one (by linarith [n.cast_nonneg (α := ℝ)])
        dsimp [b]; linarith
      have hb1 : ∀ n : ℕ, b n < 1 := fun n ↦ by
        have : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (by positivity)
        dsimp [b]; linarith
      have hU : (⋃ n : ℕ, Ioo (0 : ℝ) (b n)) = Ioo 0 1 := by
        refine Subset.antisymm (iUnion_subset fun n ↦ Ioo_subset_Ioo_right (hb1 n).le) fun t ht ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - t))
        have hlt : 1 / ((n : ℝ) + 2) < 1 - t :=
          (div_lt_comm₀ (by positivity) (sub_pos.2 ht.2)).2 (hn.trans (by linarith))
        exact mem_iUnion.2 ⟨n, ht.1, by dsimp [b]; linarith⟩
      rw [← hU]
      refine (ae_restrict_iUnion_iff (fun n ↦ Ioo (0 : ℝ) (b n)) _).2 fun n ↦ ?_
      have hd_ae := ae_hasDerivAt_leftRep D W (a := 0) (b := b n)
        (by dsimp only [D]; rw [SpatialDomain.unitSymm_c]) (hb0 n) (hb1 n) u₀
      refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
      filter_upwards [hd_ae] with t ht ht_oo
      have ht_ioc : t ∈ uIoc D.c (b n) := by
        dsimp only [D]; rw [SpatialDomain.unitSymm_c, uIoc_of_le (hb0 n).le]
        exact Ioo_subset_Ioc_self ht_oo
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_oo.1, ht_oo.2.trans (hb1 n)⟩
      have hd2 : HasDerivAt (leftRep D W u₀) (yDer t) t := by
        have hp := ((Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ))
          (Or.inl (sub_pos.2 ht01.2).ne')).comp t ((hasDerivAt_id t).const_sub 1)).sub_const 1
        refine (hp.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [Ioo_mem_nhds ht01.1 ht01.2] with s hs
          dsimp only [Function.comp_apply, id_eq]
          exact hL_eq₀ u₀ hJ₀_val s hs
        · dsimp [yDer]; rw [ite_pos ht01.2]; norm_num
      exact (ht ht_ioc).unique hd2
    have haeR_der : (J₀.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 1 2)] yDer := by
      let a : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 2)
      have ha1 : ∀ n : ℕ, 1 < a n := fun n ↦ by
        have : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (by positivity)
        dsimp [a]; linarith
      have ha2 : ∀ n : ℕ, a n < 2 := fun n ↦ by
        have : 1 / ((n : ℝ) + 2) < 1 :=
          div_lt_self zero_lt_one (by linarith [n.cast_nonneg (α := ℝ)])
        dsimp [a]; linarith
      have hU : (⋃ n : ℕ, Ioo (a n) 2) = Ioo 1 2 := by
        refine Subset.antisymm (iUnion_subset fun n ↦ Ioo_subset_Ioo_left (ha1 n).le) fun t ht ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - 1))
        have hlt : 1 / ((n : ℝ) + 2) < t - 1 :=
          (div_lt_comm₀ (by positivity) (sub_pos.2 ht.1)).2 (hn.trans (by linarith))
        exact mem_iUnion.2 ⟨n, by dsimp [a]; linarith, ht.2⟩
      rw [← hU]
      refine (ae_restrict_iUnion_iff (fun n ↦ Ioo (a n) 2) _).2 fun n ↦ ?_
      have hd_ae := ae_hasDerivAt_rightRep D W (a := a n) (b := 2) (ha1 n) (ha2 n)
        (by dsimp only [D]; rw [SpatialDomain.unitSymm_d]) u₀
      refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
      filter_upwards [hd_ae] with t ht ht_oo
      have ht_ioc : t ∈ uIoc (a n) D.d := by
        dsimp only [D]; rw [SpatialDomain.unitSymm_d, uIoc_of_le (ha2 n).le]
        exact Ioo_subset_Ioc_self ht_oo
      have ht12 : t ∈ Ioo (1 : ℝ) 2 := ⟨(ha1 n).trans ht_oo.1, ht_oo.2⟩
      have hd2 : HasDerivAt (rightRep D W u₀) (yDer t) t := by
        have hp := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
          (Or.inl (sub_pos.2 ht12.1).ne')).comp t ((hasDerivAt_id t).sub_const 1)
        refine (hp.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [Ioo_mem_nhds ht12.1 ht12.2] with s hs
          dsimp only [Function.comp_apply, id_eq]
          exact hR_eq₀ u₀ hJ₀_val s hs
        · dsimp [yDer]; rw [ite_neg (not_lt.2 ht12.1.le)]; norm_num
      exact (ht ht_ioc).unique hd2
    change ∀ᵐ x ∂volume.restrict D.omega, J₀.deriv x = yDer x
    rw [hsplit]
    exact (ae_restrict_union_iff _ _ _).2 ⟨haeL_der, haeR_der⟩
  have hder_mem : MemLp yDer 2 (weightedMeasure D W) :=
    (Lp.memLp J₀.deriv).ae_eq ((ae_weightedMeasure_iff W).2 hJ₀_der_ae)
  let J : WeightedH1Jet D W := WeightedH1Jet.mk (hval_mem.toLp yFun) (hder_mem.toLp yDer)
  have hJ_val : (J.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] yFun :=
    WeightedH1Jet.value_mk _ _ ▸ hval_mem.coeFn_toLp
  have hJ_der : (J.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] yDer :=
    WeightedH1Jet.deriv_mk _ _ ▸
      (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le hder_mem.coeFn_toLp
  -- Upgrade `J ∈ H¹_a(Ω)` via bounded-derivative truncation + step function in `H¹_a(Ω)`
  have hJ_h1a : J ∈ h1aSubmodule D W := by
    let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ inv_pos.2 (by positivity)
    have hδ_lt1 : ∀ n : ℕ, δ n < 1 := fun n ↦
      inv_lt_one_of_one_lt₀ (by linarith [n.cast_nonneg (α := ℝ)])
    -- Step function `S` (`0` on `(0, 1)`, `1` on `(1, 2)`) in `H¹_a(Ω)`
    have hstep_h1a : ∃ S ∈ h1aSubmodule D W,
        (S.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] (fun x ↦ if x < 1 then (0 : ℝ) else 1) ∧
        (S.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] 0 := by
      let gS : ℕ → ℝ → ℝ := fun n ↦ (Ioo 1 (1 + δ n)).indicator (fun _ ↦ (δ n)⁻¹)
      have hgS : ∀ n : ℕ, ∃ G : WeightedH1Jet D W, G ∈ h1aSubmodule D W ∧
          (G.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            (fun x ↦ ∫ s in D.c..(projIcc D.c D.d D.c_le_d x : ℝ), gS n s) ∧
          (G.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] gS n := fun n ↦ by
        refine exists_h1a_of_bounded_deriv_primitive W (δ n)⁻¹
          (aestronglyMeasurable_const.indicator measurableSet_Ioo) fun x ↦ ?_
        dsimp only [gS]
        by_cases hx : x ∈ Ioo 1 (1 + δ n)
        · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hδ_pos n))]
        · rw [indicator_of_notMem hx, norm_zero]; exact inv_nonneg.2 (hδ_pos n).le
      choose ws hws_mem hws_val hws_grad using hgS
      have hmem_step : MemLp (fun x : ℝ ↦ if x < 1 then (0 : ℝ) else 1) 2
          (volume.restrict D.omega) := by
        have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
        refine MemLp.of_bound
          (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
          1 (Eventually.of_forall fun x ↦ by split_ifs <;> norm_num)
      let S : WeightedH1Jet D W := WeightedH1Jet.mk (hmem_step.toLp _) 0
      have hS_val : (S.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
          fun x ↦ if x < 1 then (0 : ℝ) else 1 :=
        WeightedH1Jet.value_mk _ _ ▸ hmem_step.coeFn_toLp
      have hS_der : (S.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] 0 :=
        WeightedH1Jet.deriv_mk _ _ ▸
          (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le (Lp.coeFn_zero ℝ 2 _)
      have hprim_eq : ∀ (n : ℕ) {x : ℝ} (hx : x ∈ D.omega),
          (∫ s in D.c..(projIcc D.c D.d D.c_le_d x : ℝ), gS n s) =
            if x ≤ 1 then 0 else if x < 1 + δ n then (x - 1) / δ n else 1 := by
        intro n x hx
        have hx_cl : x ∈ D.omegaClosure := Ioo_subset_Icc_self hx
        have hx_nn : 0 ≤ x := by
          rw [SpatialDomain.omegaClosure_def] at hx_cl; dsimp only [D] at hx_cl
          rw [SpatialDomain.unitSymm_c] at hx_cl; exact hx_cl.1
        have hproj : (projIcc D.c D.d D.c_le_d x : ℝ) = x := by
          rw [projIcc_of_mem D.c_le_d hx_cl]
        rw [hproj, show D.c = 0 from SpatialDomain.unitSymm_c,
          intervalIntegral.integral_of_le hx_nn, integral_Ioc_eq_integral_Ioo]
        dsimp only [gS]
        rw [setIntegral_indicator measurableSet_Ioo]
        by_cases hx1 : x ≤ 1
        · rw [ite_pos hx1]
          have hempty : Ioo 0 x ∩ Ioo 1 (1 + δ n) = ∅ :=
            Set.eq_empty_of_forall_notMem fun s hs ↦ (hs.1.2.trans_le hx1).not_gt hs.2.1
          simp [hempty]
        · rw [ite_neg hx1]
          by_cases hx2 : x < 1 + δ n
          · rw [ite_pos hx2]
            have hinter : Ioo 0 x ∩ Ioo 1 (1 + δ n) = Ioo 1 x := by
              ext s; simp only [mem_inter_iff, mem_Ioo]
              exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨by linarith, h.2⟩, ⟨h.1, h.2.trans hx2⟩⟩⟩
            rw [hinter, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith),
              smul_eq_mul, div_eq_mul_inv]
          · rw [ite_neg hx2]
            have hinter : Ioo 0 x ∩ Ioo 1 (1 + δ n) = Ioo 1 (1 + δ n) := by
              ext s; simp only [mem_inter_iff, mem_Ioo]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith, by linarith⟩, h⟩⟩
            rw [hinter, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [hδ_pos n]),
              smul_eq_mul, add_sub_cancel_left, mul_inv_cancel₀ (hδ_pos n).ne']
      have htend_S : Tendsto ws atTop (𝓝 S) := by
        have hsq_bd : ∀ n : ℕ, ‖ws n - S‖ ^ 2 ≤
            δ n + (δ n) ^ (3 / 4 : ℝ) := by
          intro n
          rw [(ws n - S).norm_sq_eq_integral]
          have hinter : D.omega ∩ Ioo 1 (1 + δ n) = Ioo 1 (1 + δ n) := inter_eq_right.2 (by
            rw [D.omega_def]; dsimp only [D]
            rw [SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d]
            exact Ioo_subset_Ioo zero_le_one (by linarith [hδ_lt1 n]))
          have hv_ae : (((ws n - S).value : ℝ → ℝ)) =ᵐ[
              volume.restrict D.omega]
              fun x ↦ (if x ≤ 1 then 0 else if x < 1 + δ n then (x - 1) / δ n else 1) -
                (if x < 1 then 0 else 1) := by
            filter_upwards [WeightedH1Jet.value_sub _ _ ▸ Lp.coeFn_sub _ _,
              hws_val n, hS_val, ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 hx_om
            simp only [Pi.sub_apply] at h1 ⊢
            rw [h1, h2, hprim_eq n hx_om, h3]
          have hd_ae : (((ws n - S).deriv : ℝ → ℝ)) =ᵐ[
              volume.restrict D.omega] gS n := by
            filter_upwards [(restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
                (WeightedH1Jet.deriv_sub _ _ ▸ Lp.coeFn_sub _ _),
              hws_grad n, hS_der] with x h1 h2 h3
            simp only [Pi.sub_apply, Pi.zero_apply] at h1 h3 ⊢; rw [h1, h2, h3, sub_zero]
          have hval_le : ∫ x in D.omega, ((ws n - S).value x) ^ 2 ≤
              δ n := by
            have hc_eq : ∫ x in D.omega, (Ioo 1 (1 + δ n)).indicator (fun _ : ℝ ↦ (1 : ℝ)) x =
                δ n := by
              rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const,
                Real.volume_real_Ioo_of_le (by linarith [hδ_pos n]), smul_eq_mul, mul_one,
                add_sub_cancel_left]
            rw [← hc_eq]
            refine integral_mono_ae
              ((Lp.memLp (ws n - S).value).integrable_sq.congr
                (Eventually.of_forall fun _ ↦ by simp))
              ((integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
                |>.integrable_indicator measurableSet_Ioo |>.integrableOn) ?_
            filter_upwards [hv_ae, ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))]
              with x hx hx1
            rw [hx]
            rcases lt_or_gt_of_ne hx1 with hlt | hgt
            · simp [hlt.le, hlt]
            · by_cases hlt2 : x < 1 + δ n
              · rw [indicator_of_mem (s := Ioo 1 (1 + δ n)) ⟨hgt, hlt2⟩, ite_neg (not_le.2 hgt),
                  ite_pos hlt2, ite_neg (not_lt.2 hgt.le)]
                have h0 : 0 ≤ (x - 1) / δ n := div_nonneg (by linarith) (hδ_pos n).le
                have h1 : (x - 1) / δ n ≤ 1 := (div_le_one (hδ_pos n)).2 (by linarith)
                nlinarith
              · rw [ite_neg (not_le.2 hgt), ite_neg hlt2, ite_neg (not_lt.2 hgt.le), sub_self,
                  indicator_of_notMem fun h : x ∈ Ioo 1 (1 + δ n) ↦ hlt2 h.2]
                norm_num
          have hder_le : ∫ x in D.omega, W.a x *
              ((ws n - S).deriv x) ^ 2 ≤ (δ n) ^ (3 / 4 : ℝ) := by
            have hc_eq : ∫ x in D.omega, (Ioo 1 (1 + δ n)).indicator
                (fun _ : ℝ ↦ (δ n) ^ (-(1 / 4 : ℝ))) x = (δ n) ^ (3 / 4 : ℝ) := by
              rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const,
                Real.volume_real_Ioo_of_le (by linarith [hδ_pos n]), smul_eq_mul,
                add_sub_cancel_left]
              conv_lhs => lhs; rw [← Real.rpow_one (δ n)]
              rw [← Real.rpow_add (hδ_pos n)]; norm_num
            rw [← hc_eq]
            have hint_lhs : IntegrableOn (fun x ↦ W.a x *
                ((ws n - S).deriv x) ^ 2) D.omega := by
              rw [← integrable_weightedMeasure_iff]
              exact (Lp.memLp (ws n - S).deriv).integrable_sq.congr
                (Eventually.of_forall fun _ ↦ by simp)
            refine integral_mono_ae hint_lhs
              ((integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
                |>.integrable_indicator measurableSet_Ioo |>.integrableOn) ?_
            filter_upwards [hd_ae] with x hx
            rw [hx]; dsimp only [gS]
            by_cases hmem : x ∈ Ioo 1 (1 + δ n)
            · rw [indicator_of_mem hmem, indicator_of_mem hmem, hWa,
                abs_of_pos (sub_pos.2 hmem.1), inv_pow]
              have hle_pow : (x - 1) ^ (7 / 4 : ℝ) ≤ (δ n) ^ (7 / 4 : ℝ) :=
                Real.rpow_le_rpow (sub_pos.2 hmem.1).le (by linarith [hmem.2]) (by norm_num)
              have hmul := mul_le_mul_of_nonneg_right hle_pow (inv_nonneg.2 (sq_nonneg (δ n)))
              refine hmul.trans_eq ?_
              rw [← Real.rpow_natCast (δ n) 2, ← Real.rpow_neg (hδ_pos n).le,
                ← Real.rpow_add (hδ_pos n)]; norm_num
            · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]; simp
          exact add_le_add hval_le hder_le
        have h0 : Tendsto (fun t : ℝ ↦ t + t ^ (3 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦ t + t ^ (3 / 4 : ℝ)) :=
            (continuous_id.add (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4))).congr
              fun _ ↦ rfl
          simpa using hc.tendsto 0
        have hsq : Tendsto (fun n ↦ ‖ws n - S‖ ^ 2) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (h0.comp (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
            (fun _ ↦ sq_nonneg _) hsq_bd
        have hsqrt := Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp hsq
        exact tendsto_iff_norm_sub_tendsto_zero.2
          (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))
      exact ⟨S, (h1aSubmodule D W).isClosed.mem_of_tendsto htend_S
        (Eventually.of_forall hws_mem), hS_val, hS_der⟩
    obtain ⟨S, hS_mem, hS_val, hS_der⟩ := hstep_h1a
    -- Left & right truncated primitives
    let gLn : ℕ → ℝ → ℝ := fun n ↦
      (Ioo 0 (1 - δ n)).indicator (fun x ↦ (1 / 4 : ℝ) * (1 - x) ^ (-(5 / 4 : ℝ)))
    let gRn : ℕ → ℝ → ℝ := fun n ↦
      (Ioo (1 + δ n) 2).indicator (fun x ↦ (1 / 2 : ℝ) * (x - 1) ^ (-(1 / 2 : ℝ)))
    have hgLn_w1p : ∀ n : ℕ, ∃ G : WeightedH1Jet D W, G ∈ h1aSubmodule D W ∧
        (G.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
          (fun x ↦ ∫ s in D.c..(projIcc D.c D.d D.c_le_d x : ℝ), gLn n s) ∧
        (G.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] gLn n := fun n ↦ by
      have hc : ContinuousOn (fun x : ℝ ↦ (1 / 4 : ℝ) * (1 - x) ^ (-(5 / 4 : ℝ)))
          (Ioo 0 (1 - δ n)) :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
          Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hx.2, hδ_pos n]))
      have hm : AEStronglyMeasurable (gLn n) (volume.restrict D.omega) :=
        ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).2
          (hc.aestronglyMeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self
      refine exists_h1a_of_bounded_deriv_primitive W ((1 / 4 : ℝ) * (δ n) ^ (-(5 / 4 : ℝ))) hm
        fun x ↦ ?_
      dsimp only [gLn]
      by_cases hx : x ∈ Ioo 0 (1 - δ n)
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hx.2, hδ_pos n]) _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hδ_pos n) (by linarith [hx.2]) (by norm_num))
          (by norm_num)
      · rw [indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hδ_pos n).le _)
    have hgRn_w1p : ∀ n : ℕ, ∃ G : WeightedH1Jet D W, G ∈ h1aSubmodule D W ∧
        (G.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
          (fun x ↦ ∫ s in D.c..(projIcc D.c D.d D.c_le_d x : ℝ), gRn n s) ∧
        (G.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] gRn n := fun n ↦ by
      have hc : ContinuousOn (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ (-(1 / 2 : ℝ)))
          (Ioo (1 + δ n) 2) :=
        continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const fun x hx ↦
          Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hx.1, hδ_pos n]))
      have hm : AEStronglyMeasurable (gRn n) (volume.restrict D.omega) :=
        ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).2
          (hc.aestronglyMeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self
      refine exists_h1a_of_bounded_deriv_primitive W ((1 / 2 : ℝ) * (δ n) ^ (-(1 / 2 : ℝ))) hm
        fun x ↦ ?_
      dsimp only [gRn]
      by_cases hx : x ∈ Ioo (1 + δ n) 2
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hx.1, hδ_pos n]) _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hδ_pos n) (by linarith [hx.1]) (by norm_num))
          (by norm_num)
      · rw [indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hδ_pos n).le _)
    choose wL hwL_mem hwL_val hwL_grad using hgLn_w1p
    choose wR hwR_mem hwR_val hwR_grad using hgRn_w1p
    let M_n : ℕ → ℝ := fun n ↦ (δ n) ^ (-(1 / 4 : ℝ)) - 1
    let Jn : ℕ → WeightedH1Jet D W := fun n ↦ (wL n - M_n n • S) + wR n
    have hJn_mem : ∀ n : ℕ, Jn n ∈ h1aSubmodule D W := fun n ↦
      (h1aSubmodule D W).add_mem
        ((h1aSubmodule D W).toSubmodule.sub_mem (hwL_mem n)
          ((h1aSubmodule D W).toSubmodule.smul_mem (M_n n) hS_mem))
        (hwR_mem n)
    have hprimL_eq : ∀ (n : ℕ) {x : ℝ} (hx : x ∈ D.omega),
        (∫ s in D.c..(projIcc D.c D.d D.c_le_d x : ℝ), gLn n s) =
          if x < 1 - δ n then (1 - x) ^ (-(1 / 4 : ℝ)) - 1 else M_n n := by
      intro n x hx
      have hx_cl : x ∈ D.omegaClosure := Ioo_subset_Icc_self hx
      have hx_nn : 0 ≤ x := by
        rw [SpatialDomain.omegaClosure_def] at hx_cl; dsimp only [D] at hx_cl
        rw [SpatialDomain.unitSymm_c] at hx_cl; exact hx_cl.1
      have hproj : (projIcc D.c D.d D.c_le_d x : ℝ) = x := by
        rw [projIcc_of_mem D.c_le_d hx_cl]
      rw [hproj, show D.c = 0 from SpatialDomain.unitSymm_c,
        intervalIntegral.integral_of_le hx_nn, integral_Ioc_eq_integral_Ioo]
      dsimp only [gLn]
      rw [setIntegral_indicator measurableSet_Ioo]
      have hftc_sub : ∀ b : ℝ, 0 ≤ b → b ≤ 1 - δ n →
          ∫ s in Ioo 0 b, (1 / 4 : ℝ) * (1 - s) ^ (-(5 / 4 : ℝ)) =
            (1 - b) ^ (-(1 / 4 : ℝ)) - 1 := by
        intro b hb0 hbd
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb0]
        let P : ℝ → ℝ := fun s ↦ (1 - s) ^ (-(1 / 4 : ℝ)) - 1
        have hP_cont : ContinuousOn P (Icc 0 b) :=
          ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
            Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2, hbd, hδ_pos n])).sub
            continuousOn_const
        have hP_der : ∀ s ∈ Ioo 0 b,
            HasDerivAt P ((1 / 4 : ℝ) * (1 - s) ^ (-(5 / 4 : ℝ))) s := fun s hs ↦ by
          have hd := (((Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ))
            (Or.inl (by dsimp only [id_eq]; linarith [hs.2, hbd, hδ_pos n]))).comp s
            ((hasDerivAt_id s).const_sub 1)).sub_const 1)
          exact hd.congr_deriv (by norm_num)
        have hf_cont : ContinuousOn (fun s : ℝ ↦ (1 / 4 : ℝ) * (1 - s) ^ (-(5 / 4 : ℝ)))
            (Icc 0 b) :=
          continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
            Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2, hbd, hδ_pos n]))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0 hP_cont hP_der
          (hf_cont.intervalIntegrable_of_Icc hb0)]
        dsimp only [P]; norm_num
      by_cases hlt : x < 1 - δ n
      · rw [ite_pos hlt]
        have hinter : Ioo 0 x ∩ Ioo 0 (1 - δ n) = Ioo 0 x :=
          inter_eq_left.2 (Ioo_subset_Ioo_right hlt.le)
        rw [hinter]
        exact hftc_sub x hx_nn hlt.le
      · rw [ite_neg hlt]
        have hinter : Ioo 0 x ∩ Ioo 0 (1 - δ n) = Ioo 0 (1 - δ n) :=
          inter_eq_right.2 (Ioo_subset_Ioo_right (not_lt.1 hlt))
        rw [hinter]
        have h1 := hftc_sub (1 - δ n) (by linarith [hδ_lt1 n]) le_rfl
        simpa [M_n] using h1
    have hprimR_eq : ∀ (n : ℕ) {x : ℝ} (hx : x ∈ D.omega),
        (∫ s in D.c..(projIcc D.c D.d D.c_le_d x : ℝ), gRn n s) =
          if x ≤ 1 + δ n then 0 else (x - 1) ^ (1 / 2 : ℝ) - (δ n) ^ (1 / 2 : ℝ) := by
      intro n x hx
      have hx_cl : x ∈ D.omegaClosure := Ioo_subset_Icc_self hx
      have hx_nn : 0 ≤ x := by
        rw [SpatialDomain.omegaClosure_def] at hx_cl; dsimp only [D] at hx_cl
        rw [SpatialDomain.unitSymm_c] at hx_cl; exact hx_cl.1
      have hproj : (projIcc D.c D.d D.c_le_d x : ℝ) = x := by
        rw [projIcc_of_mem D.c_le_d hx_cl]
      rw [hproj, show D.c = 0 from SpatialDomain.unitSymm_c,
        intervalIntegral.integral_of_le hx_nn, integral_Ioc_eq_integral_Ioo]
      dsimp only [gRn]
      rw [setIntegral_indicator measurableSet_Ioo]
      by_cases hle : x ≤ 1 + δ n
      · rw [ite_pos hle]
        have hempty : Ioo 0 x ∩ Ioo (1 + δ n) 2 = ∅ :=
          Set.eq_empty_of_forall_notMem fun s hs ↦ (hs.1.2.trans_le hle).not_gt hs.2.1
        simp [hempty]
      · rw [ite_neg hle]
        have hx2 : x < 2 := by
          rw [D.omega_def] at hx; dsimp only [D] at hx
          rw [SpatialDomain.unitSymm_d] at hx; exact hx.2
        have hinter : Ioo 0 x ∩ Ioo (1 + δ n) 2 = Ioo (1 + δ n) x := by
          ext s; simp only [mem_inter_iff, mem_Ioo]
          exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩,
            fun h ↦ ⟨⟨by linarith [hδ_pos n], h.2⟩, ⟨h.1, h.2.trans hx2⟩⟩⟩
        rw [hinter, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (not_le.1 hle).le]
        let P : ℝ → ℝ := fun s ↦ (s - 1) ^ (1 / 2 : ℝ)
        have hP_cont : ContinuousOn P (Icc (1 + δ n) x) :=
          (continuousOn_id.sub continuousOn_const).rpow_const fun s hs ↦
            Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.1, hδ_pos n])
        have hP_der : ∀ s ∈ Ioo (1 + δ n) x,
            HasDerivAt P ((1 / 2 : ℝ) * (s - 1) ^ (-(1 / 2 : ℝ))) s := fun s hs ↦ by
          have hd := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
            (Or.inl (by dsimp only [id_eq]; linarith [hs.1, hδ_pos n]))).comp s
            ((hasDerivAt_id s).sub_const 1)
          exact hd.congr_deriv (by norm_num)
        have hf_cont : ContinuousOn (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - 1) ^ (-(1 / 2 : ℝ)))
            (Icc (1 + δ n) x) :=
          continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const fun s hs ↦
            Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.1, hδ_pos n]))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (not_le.1 hle).le hP_cont hP_der
          (hf_cont.intervalIntegrable_of_Icc (not_le.1 hle).le)]
        dsimp only [P]; rw [add_sub_cancel_left]
    have htend_val : Tendsto
        (fun n ↦ ∫ x in D.omega, ((Jn n - J).value x) ^ 2) atTop (𝓝 0) := by
      let u_n : ℕ → ℝ → ℝ := fun n x ↦
        ((if x < 1 - δ n then (1 - x) ^ (-(1 / 4 : ℝ)) - 1 else M_n n) -
          M_n n * (if x < 1 then 0 else 1)) +
          (if x ≤ 1 + δ n then 0 else (x - 1) ^ (1 / 2 : ℝ) - (δ n) ^ (1 / 2 : ℝ))
      have hv_ae : ∀ n : ℕ, ((Jn n - J).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
          fun x ↦ u_n n x - yFun x := fun n ↦ by
        have h1 : ((Jn n - J).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            (((wL n).value : ℝ → ℝ) - M_n n • (S.value : ℝ → ℝ) +
              ((wR n).value : ℝ → ℝ)) - (J.value : ℝ → ℝ) := by
          dsimp only [Jn]
          filter_upwards [WeightedH1Jet.value_sub _ _ ▸ Lp.coeFn_sub _ _,
            WeightedH1Jet.value_add _ _ ▸ Lp.coeFn_add _ _,
            WeightedH1Jet.value_sub _ _ ▸ Lp.coeFn_sub _ _,
            WeightedH1Jet.value_smul _ _ ▸ Lp.coeFn_smul _ _] with x hx1 hx2 hx3 hx4
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hx1 hx2 hx3 hx4 ⊢
          rw [hx1, hx2, hx3, hx4]
        filter_upwards [h1, hwL_val n, hS_val, hwR_val n, hJ_val,
          ae_restrict_mem measurableSet_Ioo] with x hx1 hxL hxS hxR hxJ hx_om
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 ⊢
        rw [hx1, hxL, hprimL_eq n hx_om, hxS, hxR, hprimR_eq n hx_om, hxJ]
      have heq_int : (fun n ↦ ∫ x in D.omega, ((Jn n - J).value x) ^ 2) =
          fun n ↦ ∫ x in D.omega, (u_n n x - yFun x) ^ 2 :=
        funext fun n ↦ integral_congr_ae ((hv_ae n).mono fun _ hx ↦ by dsimp only; rw [hx])
      rw [heq_int]
      have h0 : ∫ _ in D.omega, (0 : ℝ) = 0 := by simp
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ (yFun x) ^ 2)
        (fun n ↦ ?_)
        (hval_mem.integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp))
        (fun n ↦ ?_) ?_
      · exact (((Lp.memLp (Jn n - J).value).aestronglyMeasurable.congr (hv_ae n)).pow 2)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx_om hx1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hx_bounds : 0 < x ∧ x < 2 := by
          rw [D.omega_def] at hx_om; dsimp only [D] at hx_om
          rwa [SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d] at hx_om
        rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
        · dsimp only [u_n, yFun]
          rw [ite_pos hlt1, ite_pos (by linarith [hδ_pos n] : x ≤ 1 + δ n), add_zero, mul_zero,
            sub_zero, ite_pos hlt1]
          by_cases hlt_d : x < 1 - δ n
          · rw [ite_pos hlt_d, sub_self, zero_pow two_ne_zero]; positivity
          · rw [ite_neg hlt_d]
            have hM_nn : 0 ≤ M_n n := by
              dsimp only [M_n]
              have hp : 1 ≤ (δ n) ^ (-(1 / 4 : ℝ)) :=
                Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hδ_pos n) (hδ_lt1 n).le (by norm_num)
              linarith
            have hM_le : M_n n ≤ (1 - x) ^ (-(1 / 4 : ℝ)) - 1 := by
              dsimp only [M_n]
              have hp := Real.rpow_le_rpow_of_nonpos (sub_pos.2 hlt1)
                (show 1 - x ≤ δ n by linarith) (by norm_num : -(1 / 4 : ℝ) ≤ 0)
              linarith
            nlinarith
        · dsimp only [u_n, yFun]
          rw [ite_neg (not_lt.2 (by linarith [hδ_pos n] : 1 - δ n ≤ x)),
            ite_neg (not_lt.2 hgt1.le), mul_one, sub_self, zero_add, ite_neg (not_lt.2 hgt1.le)]
          by_cases hle_d : x ≤ 1 + δ n
          · rw [ite_pos hle_d, zero_sub, neg_sq]
          · rw [ite_neg hle_d]
            have h1 : 0 ≤ (δ n) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hδ_pos n).le _
            have h2 : (δ n) ^ (1 / 2 : ℝ) ≤ (x - 1) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (hδ_pos n).le (by linarith) (by norm_num)
            nlinarith
      · filter_upwards [ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx1
        rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
        · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - x))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
          have hδ_lt : δ n < 1 - x := by
            dsimp only [δ]
            rw [inv_lt_comm₀ (by positivity) (sub_pos.2 hlt1), ← one_div]
            linarith
          dsimp only [u_n, yFun]
          rw [ite_pos (by linarith : x < 1 - δ n), ite_pos hlt1, mul_zero, sub_zero,
            ite_pos (by linarith [hδ_pos n] : x ≤ 1 + δ n), add_zero, ite_pos hlt1, sub_self,
            zero_pow two_ne_zero]
        · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - 1))
          have ht0 : Tendsto (fun n : ℕ ↦ (-(δ n) ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
            have hc : Continuous (fun t : ℝ ↦ (-t ^ (1 / 2 : ℝ)) ^ 2) :=
              ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).neg.pow 2).congr
                fun _ ↦ rfl
            have h1 : Tendsto (fun t : ℝ ↦ (-t ^ (1 / 2 : ℝ)) ^ 2) (𝓝 0) (𝓝 0) := by
              simpa using hc.tendsto 0
            exact h1.comp (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          refine ht0.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hδ_lt : δ n < x - 1 := by
            dsimp only [δ]
            rw [inv_lt_comm₀ (by positivity) (sub_pos.2 hgt1), ← one_div]
            have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          dsimp only [u_n, yFun]
          rw [ite_neg (not_lt.2 (by linarith [hδ_pos n] : 1 - δ n ≤ x)),
            ite_neg (not_lt.2 hgt1.le), mul_one, sub_self, zero_add,
            ite_neg (not_le.2 (by linarith : 1 + δ n < x)), ite_neg (not_lt.2 hgt1.le)]
          ring_nf
    have htend_der : Tendsto
        (fun n ↦ ∫ x in D.omega, W.a x * ((Jn n - J).deriv x) ^ 2) atTop (𝓝 0) := by
      have hd_ae : ∀ n : ℕ, ((Jn n - J).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
          fun x ↦ gLn n x + gRn n x - yDer x := fun n ↦ by
        have h1 : ((Jn n - J).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            (((wL n).deriv : ℝ → ℝ) - M_n n • (S.deriv : ℝ → ℝ) +
              ((wR n).deriv : ℝ → ℝ)) - (J.deriv : ℝ → ℝ) := by
          dsimp only [Jn]
          filter_upwards [(restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
              (WeightedH1Jet.deriv_sub _ _ ▸ Lp.coeFn_sub _ _),
            (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
              (WeightedH1Jet.deriv_add _ _ ▸ Lp.coeFn_add _ _),
            (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
              (WeightedH1Jet.deriv_sub _ _ ▸ Lp.coeFn_sub _ _),
            (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
              (WeightedH1Jet.deriv_smul _ _ ▸ Lp.coeFn_smul _ _)] with x hx1 hx2 hx3 hx4
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hx1 hx2 hx3 hx4 ⊢
          rw [hx1, hx2, hx3, hx4]
        filter_upwards [h1, hwL_grad n, hS_der, hwR_grad n, hJ_der]
          with x hx1 hxL hxS hxR hxJ
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          at hx1 hxS ⊢
        rw [hx1, hxL, hxS, mul_zero, sub_zero, hxR, hxJ]
      have heq_int : (fun n ↦ ∫ x in D.omega, W.a x * ((Jn n - J).deriv x) ^ 2) =
          fun n ↦ ∫ x in D.omega, W.a x * (gLn n x + gRn n x - yDer x) ^ 2 :=
        funext fun n ↦ integral_congr_ae ((hd_ae n).mono fun _ hx ↦ by dsimp only; rw [hx])
      rw [heq_int]
      have hint_dom : IntegrableOn (fun x ↦ W.a x * (yDer x) ^ 2) D.omega := by
        rw [← integrable_weightedMeasure_iff]
        exact hder_mem.integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
      have h0 : ∫ _ in D.omega, (0 : ℝ) = 0 := by simp
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ W.a x * (yDer x) ^ 2)
        (fun n ↦ ((W.a_continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioo).mul ((((Lp.memLp (Jn n - J).deriv).aestronglyMeasurable.mono_ac
            (restrict_omega_absolutelyContinuous_weightedMeasure D W)).congr (hd_ae n)).pow 2))
        hint_dom (fun n ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx_om hx1
        have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx_om)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha_nn (sq_nonneg _))]
        dsimp only [gLn, gRn, yDer]
        rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
        · rw [indicator_of_notMem (fun h : x ∈ Ioo (1 + δ n) 2 ↦ by linarith [h.1, hδ_pos n]),
            add_zero, ite_pos hlt1]
          by_cases hmem : x ∈ Ioo 0 (1 - δ n)
          · rw [indicator_of_mem hmem, sub_self, zero_pow two_ne_zero, mul_zero]
            exact mul_nonneg ha_nn (sq_nonneg _)
          · rw [indicator_of_notMem hmem, zero_sub, neg_sq]
        · rw [indicator_of_notMem (fun h : x ∈ Ioo 0 (1 - δ n) ↦ by linarith [h.2, hδ_pos n]),
            zero_add, ite_neg (not_lt.2 hgt1.le)]
          by_cases hmem : x ∈ Ioo (1 + δ n) 2
          · rw [indicator_of_mem hmem, sub_self, zero_pow two_ne_zero, mul_zero]
            exact mul_nonneg ha_nn (sq_nonneg _)
          · rw [indicator_of_notMem hmem, zero_sub, neg_sq]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx_om hx1
        have hx_bounds : 0 < x ∧ x < 2 := by
          rw [D.omega_def] at hx_om; dsimp only [D] at hx_om
          rwa [SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d] at hx_om
        rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
        · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - x))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
          have hδ_lt : δ n < 1 - x := by
            dsimp only [δ]
            rw [inv_lt_comm₀ (by positivity) (sub_pos.2 hlt1), ← one_div]
            linarith
          dsimp only [gLn, gRn, yDer]
          rw [indicator_of_mem (s := Ioo 0 (1 - δ n)) ⟨hx_bounds.1, by linarith⟩,
            indicator_of_notMem (fun h : x ∈ Ioo (1 + δ n) 2 ↦ by linarith [h.1, hδ_pos n]),
            add_zero, ite_pos hlt1, sub_self, zero_pow two_ne_zero, mul_zero]
        · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - 1))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
          have hδ_lt : δ n < x - 1 := by
            dsimp only [δ]
            rw [inv_lt_comm₀ (by positivity) (sub_pos.2 hgt1), ← one_div]
            linarith
          dsimp only [gLn, gRn, yDer]
          rw [indicator_of_notMem (fun h : x ∈ Ioo 0 (1 - δ n) ↦ by linarith [h.2, hδ_pos n]),
            zero_add, indicator_of_mem (s := Ioo (1 + δ n) 2) ⟨by linarith, hx_bounds.2⟩,
            ite_neg (not_lt.2 hgt1.le), sub_self, zero_pow two_ne_zero, mul_zero]
    have htend_sq : Tendsto (fun n ↦ ‖Jn n - J‖ ^ 2) atTop (𝓝 0) := by
      have hadd := htend_val.add htend_der
      rw [add_zero] at hadd
      exact hadd.congr fun n ↦ ((Jn n - J).norm_sq_eq_integral).symm
    have hsqrt := Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp htend_sq
    have htend_Jn : Tendsto Jn atTop (𝓝 J) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))
    exact (h1aSubmodule D W).isClosed.mem_of_tendsto htend_Jn (Eventually.of_forall hJn_mem)
  -- Verify blowup, pointwise flux, and `(1.0c)`
  let yW : W1a D W := ⟨J, h1aSubmodule_le_w1aSubmodule hJ_h1a⟩
  have hL_rep : ∀ x ∈ Ioo (0 : ℝ) 1, leftRep D W yW x = (1 - x) ^ (-(1 / 4 : ℝ)) - 1 :=
    hL_eq₀ yW hJ_val
  have hR_rep : ∀ x ∈ Ioo (1 : ℝ) 2, rightRep D W yW x = (x - 1) ^ (1 / 2 : ℝ) :=
    hR_eq₀ yW hJ_val
  have hblowup : Tendsto (leftRep D W yW) (𝓝[<] 1) atTop := by
    have ht1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      have hc_sub : Continuous (fun x : ℝ ↦ 1 - x) :=
        ((continuous_const (y := (1 : ℝ))).sub continuous_id).congr fun _ ↦ rfl
      have hsub0 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 1) (𝓝 0) := by
        simpa using hc_sub.tendsto 1
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hsub0.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
      exact sub_pos.2 hx
    have ht_rpow : Tendsto (fun x : ℝ ↦ (1 - x) ^ (-(1 / 4 : ℝ)) - 1) (𝓝[<] 1) atTop := by
      have hrp_pos : Tendsto (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
        have hc0 : Tendsto (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
          simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hc0.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact Real.rpow_pos_of_pos ht _
      have hrp : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ))) (𝓝[>] 0) atTop := by
        refine (tendsto_inv_nhdsGT_zero.comp hrp_pos).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        dsimp only [Function.comp_apply]
        exact (Real.rpow_neg ht.le (1 / 4 : ℝ)).symm
      exact (hrp.comp ht1).atTop_add tendsto_const_nhds
    refine ht_rpow.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact (hL_rep x hx).symm
  have hfluxL : ∀ x ∈ Ioo (0 : ℝ) 1,
      W.a x * deriv (leftRep D W yW) x = (1 / 4 : ℝ) * |x - 1| ^ (1 / 2 : ℝ) := by
    intro x hx
    have hd : HasDerivAt (leftRep D W yW) ((1 / 4 : ℝ) * (1 - x) ^ (-(5 / 4 : ℝ))) x := by
      have hp := ((Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ))
        (Or.inl (sub_pos.2 hx.2).ne')).comp x ((hasDerivAt_id x).const_sub 1)).sub_const 1
      refine (hp.congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      dsimp only [Function.comp_apply, id_eq]
      exact hL_rep s hs
    have h1x : 0 < 1 - x := sub_pos.2 hx.2
    rw [hd.deriv, hWa, abs_of_neg (sub_neg.2 hx.2), neg_sub, ← mul_assoc,
      mul_comm ((1 - x) ^ (7 / 4 : ℝ)) (1 / 4 : ℝ), mul_assoc, ← Real.rpow_add h1x]
    norm_num
  have hfluxR : ∀ x ∈ Ioo (1 : ℝ) 2,
      W.a x * deriv (rightRep D W yW) x = (1 / 2 : ℝ) * |x - 1| ^ (5 / 4 : ℝ) := by
    intro x hx
    have hd : HasDerivAt (rightRep D W yW) ((1 / 2 : ℝ) * (x - 1) ^ (-(1 / 2 : ℝ))) x := by
      have hp := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
        (Or.inl (sub_pos.2 hx.1).ne')).comp x ((hasDerivAt_id x).sub_const 1)
      refine (hp.congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      dsimp only [Function.comp_apply, id_eq]
      exact hR_rep s hs
    have hx1 : 0 < x - 1 := sub_pos.2 hx.1
    rw [hd.deriv, hWa, abs_of_pos hx1, ← mul_assoc,
      mul_comm ((x - 1) ^ (7 / 4 : ℝ)) (1 / 2 : ℝ), mul_assoc, ← Real.rpow_add hx1]
    norm_num
  have htend_fluxL :
      Tendsto (fun x ↦ W.a x * deriv (leftRep D W yW) x) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ (1 / 4 : ℝ) * |x - 1| ^ (1 / 2 : ℝ)) :=
      continuous_const.mul ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by norm_num))
    have ht0 : Tendsto (fun x : ℝ ↦ (1 / 4 : ℝ) * |x - 1| ^ (1 / 2 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact (hfluxL x hx).symm
  have htend_fluxR :
      Tendsto (fun x ↦ W.a x * deriv (rightRep D W yW) x) (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * |x - 1| ^ (5 / 4 : ℝ)) :=
      continuous_const.mul ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by norm_num))
    have ht0 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * |x - 1| ^ (5 / 4 : ℝ)) (𝓝[>] 1) (𝓝 0) := by
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_lt_two] with x hx
    exact (hfluxR x hx).symm
  exact ⟨W, hWa, hstrong, J, hJ_h1a, hJ_val, hblowup, hfluxL, hfluxR, htend_fluxL, htend_fluxR⟩

end Papers.arxiv_2103_08260
