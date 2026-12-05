module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Yafaev, "Semiclassical analysis in
   the limit circle case", arXiv:2106.04196, https://arxiv.org/abs/2106.04196. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04196.MaximalOpOrthogonality

/-!
# Semiclassical Analysis in the Limit Circle Case: Adjoint Characterizations

Adjoint characterizations $H_{00}^* = H_{\min}^* = H_{\max}$ and $H_{\max}^* = H_{\min}$ and the
operator inclusion $H_{\min} \le H_{\max}$ in Section 3 of D. R. Yafaev, *Semiclassical analysis
in the limit circle case* (`arXiv:2106.04196`).

## Main declarations

* `Papers.«arxiv-2106.04196».maxOp_eq_adjoint_minPreOp`:
  $H_{00}^* = H_{\max}$ on $L^2(\mathbb{R}_+)$.
* `Papers.«arxiv-2106.04196».minOp_le_maxOp`:
  $H_{\min} \le H_{\max}$ on $L^2(\mathbb{R}_+)$.
* `Papers.«arxiv-2106.04196».maxOp_eq_adjoint_minOp`:
  $H_{\min}^* = H_{\max}$ on $L^2(\mathbb{R}_+)$.
* `Papers.«arxiv-2106.04196».minOp_eq_adjoint_maxOp`:
  $H_{\max}^* = H_{\min}$ on $L^2(\mathbb{R}_+)$.

## Source correspondence

* `main.tex` (Section 3, lines 655–680: adjoint relations
  $H_{00}^* = H_{\min}^* = H_{\max}$ and $H_{\max}^* = H_{\min}$).
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2106_04196

private lemma adjoint_minPreOp_le_maxOp {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam) :
    (minPreOp hcoeff α)† ≤ maxOp p q α := by
  have hdense := dense_minPreOp_domain hcoeff α
  have hgraph : (minPreOp hcoeff α)†.graph ≤ (maxOp p q α).graph := by
    rintro ⟨v, w⟩ hvw
    obtain ⟨v_adj, hv_adj1, hv_adj2⟩ := (minPreOp hcoeff α)†.mem_graph_iff.mp hvw
    dsimp only at hv_adj1 hv_adj2
    subst hv_adj1 hv_adj2
    have hadj : (minPreOp hcoeff α)†.IsFormalAdjoint (minPreOp hcoeff α) :=
      LinearPMap.adjoint_isFormalAdjoint hdense
    have hform : ∀ (u w_u : L2HalfLine), (u, w_u) ∈ (minPreOp hcoeff α).graph →
        ⟪(minPreOp hcoeff α)† v_adj, u⟫_ℂ = ⟪(v_adj : L2HalfLine), w_u⟫_ℂ :=
      fun u w_u hu ↦ by
        obtain ⟨ux, hux1, hux2⟩ := (minPreOp hcoeff α).mem_graph_iff.mp hu
        have hw_eq := hadj v_adj ux
        rwa [hux1, hux2] at hw_eq
    let f_loc : ℝ → ℂ := fun y ↦
      -((minPreOp hcoeff α)† v_adj : ℝ → ℂ) y - (q y : ℂ) * ((v_adj : L2HalfLine) : ℝ → ℂ) y
    have hf_loc_int : ∀ b > 0, IntegrableOn f_loc (Set.Icc 0 b) := fun b _ ↦ by
      have hw_ioc : IntegrableOn ((minPreOp hcoeff α)† v_adj : ℝ → ℂ) (Set.Ioc 0 b) :=
        ((Lp.memLp ((minPreOp hcoeff α)† v_adj)).mono_measure
          (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable one_le_two
      have hv_ioc : IntegrableOn ((v_adj : L2HalfLine) : ℝ → ℂ) (Set.Ioc 0 b) :=
        ((Lp.memLp (v_adj : L2HalfLine)).mono_measure
          (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable one_le_two
      have hqv_ioc : IntegrableOn (fun y ↦ (q y : ℂ) * ((v_adj : L2HalfLine) : ℝ → ℂ) y)
          (Set.Ioc 0 b) :=
        (hv_ioc.continuousOn_mul_of_subset
          (Complex.continuous_ofReal.comp_continuousOn (hcoeff.hq_cont.mono Icc_subset_Ici_self))
          isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).congr_fun
          (fun y _ ↦ by dsimp only [Function.comp_apply]) measurableSet_Ioc
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact hw_ioc.neg.sub hqv_ioc
    let F : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, f_loc y
    let G : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, ((p y : ℂ)⁻¹ * F y)
    let I : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, (p y : ℂ)⁻¹
    have hF_cont : ContinuousOn F (Set.Ici (0 : ℝ)) := fun x hx ↦ by
      let b := x + 1
      have hb : 0 < b := by linarith [show (0 : ℝ) ≤ x from hx]
      have hc := continuousOn_intervalIntegral_Icc (hf_loc_int b hb)
      exact (hc x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, by simp only [mem_Iio]; linarith,
          fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩)
    have hp_inv_cont : ContinuousOn (fun y ↦ (p y : ℂ)⁻¹) (Set.Ici (0 : ℝ)) :=
      (Complex.continuous_ofReal.comp_continuousOn hcoeff.continuousOn_p).inv₀ fun y hy ↦
        Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p hy)
    have hpF_cont : ContinuousOn (fun y ↦ (p y : ℂ)⁻¹ * F y) (Set.Ici (0 : ℝ)) :=
      hp_inv_cont.mul hF_cont
    have hG_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt G ((p x : ℂ)⁻¹ * F x) (Set.Ici (0 : ℝ)) x := fun x hx ↦ by
      let b := x + 1
      have hb : 0 < b := by linarith [show (0 : ℝ) ≤ x from hx]
      let g_ext : ℝ → ℂ := fun y ↦ (p (min (max y 0) b) : ℂ)⁻¹ * F (min (max y 0) b)
      have hg_cont : Continuous g_ext :=
        (hpF_cont.mono Icc_subset_Ici_self).comp_continuous
          ((continuous_id.max continuous_const).min continuous_const)
          fun y ↦ ⟨le_min (le_max_right y 0) hb.le, min_le_right _ _⟩
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 x) hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hg_cont.continuousAt
      have heq_x : g_ext x = (p x : ℂ)⁻¹ * F x := by
        simp [g_ext, max_eq_left (show (0 : ℝ) ≤ x from hx), min_eq_left (show x ≤ b by linarith)]
      rw [heq_x] at hd
      refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
      have hmem : Set.Icc (0 : ℝ) b ∈ 𝓝[Set.Ici (0 : ℝ)] x :=
        mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, by simp only [mem_Iio]; linarith,
          fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩
      filter_upwards [hmem] with t ht
      change (∫ y in (0 : ℝ)..t, (p y : ℂ)⁻¹ * F y) = ∫ y in (0 : ℝ)..t, g_ext y
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      simp [g_ext, max_eq_left hy.1.le, min_eq_left (hy.2.trans ht.2)]
    have hI_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt I ((p x : ℂ)⁻¹) (Set.Ici (0 : ℝ)) x := fun x hx ↦ by
      let b := x + 1
      have hb : 0 < b := by linarith [show (0 : ℝ) ≤ x from hx]
      let g_ext : ℝ → ℂ := fun y ↦ (p (min (max y 0) b) : ℂ)⁻¹
      have hg_cont : Continuous g_ext :=
        (hp_inv_cont.mono Icc_subset_Ici_self).comp_continuous
          ((continuous_id.max continuous_const).min continuous_const)
          fun y ↦ ⟨le_min (le_max_right y 0) hb.le, min_le_right _ _⟩
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 x) hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hg_cont.continuousAt
      have heq_x : g_ext x = (p x : ℂ)⁻¹ := by
        simp [g_ext, max_eq_left (show (0 : ℝ) ≤ x from hx), min_eq_left (show x ≤ b by linarith)]
      rw [heq_x] at hd
      refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
      have hmem : Set.Icc (0 : ℝ) b ∈ 𝓝[Set.Ici (0 : ℝ)] x :=
        mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, by simp only [mem_Iio]; linarith,
          fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩
      filter_upwards [hmem] with t ht
      change (∫ y in (0 : ℝ)..t, (p y : ℂ)⁻¹) = ∫ y in (0 : ℝ)..t, g_ext y
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      simp [g_ext, max_eq_left hy.1.le, min_eq_left (hy.2.trans ht.2)]
    have hG_cont : ContinuousOn G (Set.Ici (0 : ℝ)) :=
      fun x hx ↦ (hG_deriv x hx).continuousWithinAt
    have hI_cont : ContinuousOn I (Set.Ici (0 : ℝ)) :=
      fun x hx ↦ (hI_deriv x hx).continuousWithinAt
    have h_vG_orth : ∀ {b : ℝ} (hb : 0 < b) {ψ : ℝ → ℝ},
        ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ Set.Ioo 0 b →
        (∫ y in (0 : ℝ)..b, ψ y) = 0 →
        (∫ y in (0 : ℝ)..b, ψ y * ∫ s in y..b, (p s)⁻¹) = 0 →
        ∫ y in (0 : ℝ)..b, (ψ y : ℂ) * (((v_adj : L2HalfLine) : ℝ → ℂ) y - G y) = 0 :=
      fun {b} hb {ψ} hψ_sm hψ_supp hL1 hL2 ↦
        orthogonal_sub_doubleIntegral_of_vanishing_moments hcoeff α hform hf_loc_int hF_cont
          hp_inv_cont hpF_cont hG_cont hb hψ_sm hψ_supp hL1 hL2
    have hex_on_b : ∀ b > 0, ∃ c₀ c₁ : ℂ,
        ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) b),
          ((v_adj : L2HalfLine) : ℝ → ℂ) x = G x + c₀ + c₁ * I x := by
      intro b hb
      obtain ⟨ψ₀, ψ₁, hψ₀_sm, hψ₀_supp, hψ₁_sm, hψ₁_supp, h01, h02, h11, h12⟩ :=
        exists_biOrthogonal_bumps hcoeff.continuousOn_p hcoeff.hp_pos hb
      let a₀ : ℂ := ∫ y in (0 : ℝ)..b, (ψ₀ y : ℂ) * (((v_adj : L2HalfLine) : ℝ → ℂ) y - G y)
      let a₁ : ℂ := ∫ y in (0 : ℝ)..b, (ψ₁ y : ℂ) * (((v_adj : L2HalfLine) : ℝ → ℂ) y - G y)
      let r : ℝ → ℂ := fun y ↦
        ((v_adj : L2HalfLine) : ℝ → ℂ) y - G y - a₀ - a₁ * (I b - I y)
      have hvG_int :
          IntegrableOn (fun y ↦ ((v_adj : L2HalfLine) : ℝ → ℂ) y - G y) (Set.Icc 0 b) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact (((Lp.memLp (v_adj : L2HalfLine)).mono_measure
          (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable one_le_two).sub
          ((hG_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      have hr_int : IntegrableOn r (Set.Icc 0 b) := by
        refine ((hvG_int.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))).sub ?_)
        exact (continuousOn_const.mul (continuousOn_const.sub
          (hI_cont.mono Icc_subset_Ici_self))).integrableOn_Icc
      have hr_ae : r =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) b)] 0 := by
        refine ae_eq_zero_Ioc_of_forall_tsupport_Ioo_integral_eq_zero hb hr_int
          fun {c d} hc hcd hdb {ψ} hψ_sm hψ_supp ↦ ?_
        have hψ_sub0b : tsupport ψ ⊆ Set.Ioo 0 b := fun y hy ↦
          ⟨hc.trans (hψ_supp hy).1, (hψ_supp hy).2.trans_le hdb⟩
        let k₀ : ℝ := ∫ y in (0 : ℝ)..b, ψ y
        let k₁ : ℝ := ∫ y in (0 : ℝ)..b, ψ y * ∫ s in y..b, (p s)⁻¹
        let ψ_t : ℝ → ℝ := fun y ↦ ψ y - k₀ * ψ₀ y - k₁ * ψ₁ y
        have hψ_t_sm : ContDiff ℝ (⊤ : ℕ∞) ψ_t :=
          (hψ_sm.sub (contDiff_const.mul hψ₀_sm)).sub (contDiff_const.mul hψ₁_sm)
        have hψ_t_supp : tsupport ψ_t ⊆ Set.Ioo 0 b := by
          refine (tsupport_sub _ _).trans (union_subset ?_
            ((tsupport_mul_subset_right (f := fun _ ↦ k₁) (g := ψ₁)).trans hψ₁_supp))
          exact (tsupport_sub _ _).trans (union_subset hψ_sub0b
            ((tsupport_mul_subset_right (f := fun _ ↦ k₀) (g := ψ₀)).trans hψ₀_supp))
        have hL1_t : (∫ y in (0 : ℝ)..b, ψ_t y) = 0 := by
          dsimp only [ψ_t]
          rw [intervalIntegral.integral_sub
            (hψ_sm.continuous.intervalIntegrable 0 b |>.sub
              (hψ₀_sm.continuous.intervalIntegrable 0 b |>.const_mul _))
            (hψ₁_sm.continuous.intervalIntegrable 0 b |>.const_mul _),
            intervalIntegral.integral_sub (hψ_sm.continuous.intervalIntegrable 0 b)
              (hψ₀_sm.continuous.intervalIntegrable 0 b |>.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            h01, h11]
          change k₀ - k₀ * 1 - k₁ * 0 = 0
          ring
        have hP_cont_real : ContinuousOn (fun y ↦ ∫ s in y..b, (p s)⁻¹) (Set.Icc 0 b) := by
          have hP_eq_re : ∀ y ∈ Set.Icc (0 : ℝ) b, (∫ s in y..b, (p s)⁻¹) = (I b - I y).re :=
            fun y hy ↦ by
              have hsub := intervalIntegral.integral_add_adjacent_intervals
                ((hp_inv_cont.mono (t := Set.Icc (0 : ℝ) y) fun s hs ↦
                  (Set.mem_Icc.mp hs).1).intervalIntegrable_of_Icc (μ := volume) hy.1)
                ((hp_inv_cont.mono (t := Set.Icc y b) fun s hs ↦
                  hy.1.trans (Set.mem_Icc.mp hs).1).intervalIntegrable_of_Icc (μ := volume) hy.2)
              have h1 : I b - I y = ∫ s in y..b, (p s : ℂ)⁻¹ := by
                dsimp only [I]; rw [← hsub]; ring
              have hpinv_real : ContinuousOn (fun s ↦ (p s)⁻¹) (Set.Icc 0 b) :=
                (hcoeff.continuousOn_p.mono Icc_subset_Ici_self).inv₀ fun s hs ↦
                  (hcoeff.hp_pos s hs.1).ne'
              have h2 : (∫ s in y..b, (p s : ℂ)⁻¹) = ((∫ s in y..b, (p s)⁻¹ : ℝ) : ℂ) := by
                have hfn : (fun s ↦ (p s : ℂ)⁻¹) = fun s ↦ Complex.ofRealCLM (p s)⁻¹ := by
                  ext s; simp
                rw [hfn]
                exact Complex.ofRealCLM.intervalIntegral_comp_comm
                  ((hpinv_real.mono (Set.Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2)
              rw [h1, h2, Complex.ofReal_re]
          exact (Complex.continuous_re.comp_continuousOn
            (continuousOn_const.sub (hI_cont.mono Icc_subset_Ici_self))).congr
            fun y hy ↦ hP_eq_re y hy
        have hL2_t : (∫ y in (0 : ℝ)..b, ψ_t y * ∫ s in y..b, (p s)⁻¹) = 0 := by
          have hfun : (fun y ↦ ψ_t y * ∫ s in y..b, (p s)⁻¹) =
              fun y ↦ (ψ y * ∫ s in y..b, (p s)⁻¹) -
                k₀ * (ψ₀ y * ∫ s in y..b, (p s)⁻¹) -
                k₁ * (ψ₁ y * ∫ s in y..b, (p s)⁻¹) := by
            ext y; dsimp only [ψ_t]; ring
          have hint0 : IntervalIntegrable (fun y ↦ ψ y * ∫ s in y..b, (p s)⁻¹) volume 0 b :=
            ((hψ_sm.continuous.continuousOn.mono Icc_subset_Ici_self).mul
              hP_cont_real).intervalIntegrable_of_Icc hb.le
          have hint1 : IntervalIntegrable (fun y ↦ ψ₀ y * ∫ s in y..b, (p s)⁻¹) volume 0 b :=
            ((hψ₀_sm.continuous.continuousOn.mono Icc_subset_Ici_self).mul
              hP_cont_real).intervalIntegrable_of_Icc hb.le
          have hint2 : IntervalIntegrable (fun y ↦ ψ₁ y * ∫ s in y..b, (p s)⁻¹) volume 0 b :=
            ((hψ₁_sm.continuous.continuousOn.mono Icc_subset_Ici_self).mul
              hP_cont_real).intervalIntegrable_of_Icc hb.le
          rw [hfun,
            intervalIntegral.integral_sub (hint0.sub (hint1.const_mul _)) (hint2.const_mul _),
            intervalIntegral.integral_sub hint0 (hint1.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h02, h12]
          change k₁ - k₀ * 0 - k₁ * 1 = 0
          ring
        have horth := h_vG_orth hb hψ_t_sm hψ_t_supp hL1_t hL2_t
        have hint_vG_fn : ∀ {φ : ℝ → ℝ}, Continuous φ →
            IntervalIntegrable (fun y ↦ (φ y : ℂ) * (((v_adj : L2HalfLine) : ℝ → ℂ) y - G y))
              volume 0 b := fun {φ} hφ ↦
          (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
            ((hvG_int.continuousOn_mul_of_subset
              (Complex.continuous_ofReal.comp hφ).continuousOn
              isCompact_Icc measurableSet_Icc subset_rfl).congr_fun
              (fun _ _ ↦ rfl) measurableSet_Icc)
        have hfun_vG : (fun y ↦ (ψ_t y : ℂ) * (((v_adj : L2HalfLine) : ℝ → ℂ) y - G y)) =
            fun y ↦ (ψ y : ℂ) * (((v_adj : L2HalfLine) : ℝ → ℂ) y - G y) -
              (k₀ : ℂ) * ((ψ₀ y : ℂ) * (((v_adj : L2HalfLine) : ℝ → ℂ) y - G y)) -
              (k₁ : ℂ) * ((ψ₁ y : ℂ) * (((v_adj : L2HalfLine) : ℝ → ℂ) y - G y)) := by
          ext y; dsimp only [ψ_t]; push_cast; ring
        rw [hfun_vG,
          intervalIntegral.integral_sub
            ((hint_vG_fn hψ_sm.continuous).sub ((hint_vG_fn hψ₀_sm.continuous).const_mul _))
            ((hint_vG_fn hψ₁_sm.continuous).const_mul _),
          intervalIntegral.integral_sub (hint_vG_fn hψ_sm.continuous)
            ((hint_vG_fn hψ₀_sm.continuous).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at horth
        have hk₀_c : (k₀ : ℂ) = ∫ y in (0 : ℝ)..b, (ψ y : ℂ) :=
          (Complex.ofRealCLM.intervalIntegral_comp_comm
            (hψ_sm.continuous.intervalIntegrable 0 b)).symm
        have hk₁_c : (k₁ : ℂ) = ∫ y in (0 : ℝ)..b, (ψ y : ℂ) * (I b - I y) := by
          have hcongr : (∫ y in (0 : ℝ)..b, Complex.ofRealCLM (ψ y * ∫ s in y..b, (p s)⁻¹)) =
              ∫ y in (0 : ℝ)..b, (ψ y : ℂ) * (I b - I y) := by
            refine intervalIntegral.integral_congr fun y hy ↦ ?_
            rw [Set.uIcc_of_le hb.le] at hy
            have hsub := intervalIntegral.integral_add_adjacent_intervals
              ((hp_inv_cont.mono (t := Set.Icc (0 : ℝ) y) fun s hs ↦
                (Set.mem_Icc.mp hs).1).intervalIntegrable_of_Icc (μ := volume) hy.1)
              ((hp_inv_cont.mono (t := Set.Icc y b) fun s hs ↦
                hy.1.trans (Set.mem_Icc.mp hs).1).intervalIntegrable_of_Icc (μ := volume) hy.2)
            have h1 : I b - I y = ∫ s in y..b, (p s : ℂ)⁻¹ := by
              dsimp only [I]; rw [← hsub]; ring
            have hpinv_real : ContinuousOn (fun s ↦ (p s)⁻¹) (Set.Icc 0 b) :=
              (hcoeff.continuousOn_p.mono Icc_subset_Ici_self).inv₀ fun s hs ↦
                (hcoeff.hp_pos s hs.1).ne'
            have h2 : (∫ s in y..b, (p s : ℂ)⁻¹) = ((∫ s in y..b, (p s)⁻¹ : ℝ) : ℂ) := by
              have hfn : (fun s ↦ (p s : ℂ)⁻¹) = fun s ↦ Complex.ofRealCLM (p s)⁻¹ := by
                ext s; simp
              rw [hfn]
              exact Complex.ofRealCLM.intervalIntegral_comp_comm
                ((hpinv_real.mono (Set.Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2)
            rw [h1, h2, Complex.ofRealCLM_apply, Complex.ofReal_mul]
          rw [← hcongr]
          refine (Complex.ofRealCLM.intervalIntegral_comp_comm ?_).symm
          exact ((hψ_sm.continuous.continuousOn.mono Icc_subset_Ici_self).mul
            hP_cont_real).intervalIntegrable_of_Icc hb.le
        have hfun_r : (fun y ↦ (ψ y : ℂ) * r y) =
            fun y ↦ (ψ y : ℂ) * (((v_adj : L2HalfLine) : ℝ → ℂ) y - G y) -
              ((ψ y : ℂ) * a₀ + ((ψ y : ℂ) * (I b - I y)) * a₁) := by
          ext y; dsimp only [r]; ring
        have hint_ψa₀ : IntervalIntegrable (fun y ↦ (ψ y : ℂ) * a₀) volume 0 b :=
          ((Complex.continuous_ofReal.comp hψ_sm.continuous).mul
            continuous_const).intervalIntegrable
            0 b
        have hint_ψIa₁ : IntervalIntegrable (fun y ↦ ((ψ y : ℂ) * (I b - I y)) * a₁) volume 0 b :=
          (((Complex.continuous_ofReal.comp hψ_sm.continuous).continuousOn.mul
            (continuousOn_const.sub (hI_cont.mono Icc_subset_Ici_self))).mul
            continuousOn_const).intervalIntegrable_of_Icc hb.le
        rw [hfun_r, intervalIntegral.integral_sub (hint_vG_fn hψ_sm.continuous)
          (hint_ψa₀.add hint_ψIa₁), intervalIntegral.integral_add hint_ψa₀ hint_ψIa₁,
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
          ← hk₀_c, ← hk₁_c]
        change (∫ y in (0 : ℝ)..b, (ψ y : ℂ) * (((v_adj : L2HalfLine) : ℝ → ℂ) y - G y)) -
          (k₀ * a₀ + k₁ * a₁) = 0
        linear_combination horth
      refine ⟨a₀ + a₁ * I b, -a₁, ?_⟩
      filter_upwards [hr_ae] with x hx
      dsimp only [r, Pi.zero_apply] at hx
      linear_combination hx
    choose c₀ c₁ hc_ae using fun n : ℕ ↦ hex_on_b ((n + 1 : ℕ) : ℝ) (by positivity)
    have hc_const : ∀ n : ℕ, c₀ n = c₀ 0 ∧ c₁ n = c₁ 0 := by
      intro n
      let b : ℝ := ((n + 1 : ℕ) : ℝ)
      have hb1 : (1 : ℝ) ≤ b := by
        dsimp only [b]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hae_1 : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
          G x + c₀ n + c₁ n * I x = G x + c₀ 0 + c₁ 0 * I x := by
        have h_res := ae_restrict_of_ae_restrict_of_subset
          (Set.Ioc_subset_Ioc_right hb1) (hc_ae n)
        have h0 : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
            ((v_adj : L2HalfLine) : ℝ → ℂ) x = G x + c₀ 0 + c₁ 0 * I x := by
          have h0' := hc_ae 0
          convert h0' using 2
          norm_num
        filter_upwards [h_res, h0] with x hxn hx0
        rw [← hxn, ← hx0]
      let f_n : ℝ → ℂ := fun x ↦
        G (min (max x 0) 1) + c₀ n + c₁ n * I (min (max x 0) 1)
      let f_0 : ℝ → ℂ := fun x ↦
        G (min (max x 0) 1) + c₀ 0 + c₁ 0 * I (min (max x 0) 1)
      have hf_n_cont : Continuous f_n :=
        ((hG_cont.mono Icc_subset_Ici_self).comp_continuous
          ((continuous_id.max continuous_const).min continuous_const)
          fun x ↦ ⟨le_min (le_max_right x 0) zero_le_one, min_le_right _ _⟩).add
          continuous_const |>.add (continuous_const.mul
            ((hI_cont.mono Icc_subset_Ici_self).comp_continuous
              ((continuous_id.max continuous_const).min continuous_const)
              fun x ↦ ⟨le_min (le_max_right x 0) zero_le_one, min_le_right _ _⟩))
      have hf_0_cont : Continuous f_0 :=
        ((hG_cont.mono Icc_subset_Ici_self).comp_continuous
          ((continuous_id.max continuous_const).min continuous_const)
          fun x ↦ ⟨le_min (le_max_right x 0) zero_le_one, min_le_right _ _⟩).add
          continuous_const |>.add (continuous_const.mul
            ((hI_cont.mono Icc_subset_Ici_self).comp_continuous
              ((continuous_id.max continuous_const).min continuous_const)
              fun x ↦ ⟨le_min (le_max_right x 0) zero_le_one, min_le_right _ _⟩))
      have h_ioo_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f_n x = f_0 x := by
        intro x hx
        by_contra hne
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp (hf_n_cont.sub hf_0_cont) x
          ‖f_n x - f_0 x‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
        let a := max 0 (x - δ / 2)
        let d := min 1 (x + δ / 2)
        have had : a < d := by
          simp only [a, d, lt_min_iff, max_lt_iff]
          exact ⟨⟨zero_lt_one, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
        have hsub : Set.Ioo a d ⊆ Set.Ioc (0 : ℝ) 1 := fun y hy ↦
          ⟨(le_max_left 0 (x - δ / 2)).trans_lt hy.1, hy.2.le.trans (min_le_left 1 (x + δ / 2))⟩
        have hpos : volume.restrict (Set.Ioc (0 : ℝ) 1) (Set.Ioo a d) ≠ 0 := by
          rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
          exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr had)).ne'
        have hnull : volume.restrict (Set.Ioc (0 : ℝ) 1) (Set.Ioo a d) = 0 := by
          have hae_sub : ∀ᵐ y ∂volume.restrict (Set.Ioo a d),
              G y + c₀ n + c₁ n * I y = G y + c₀ 0 + c₁ 0 * I y :=
            ae_restrict_of_ae_restrict_of_subset hsub hae_1
          rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae_sub
          have hae_sub' : volume {y | y ∈ Set.Ioo a d ∧ ¬(G y + c₀ n + c₁ n * I y =
              G y + c₀ 0 + c₁ 0 * I y)} = 0 := by
            convert hae_sub using 2
            ext y; simp [not_imp, and_assoc]
          rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
          refine measure_mono_null (t := {y | y ∈ Set.Ioo a d ∧ ¬(G y + c₀ n + c₁ n * I y =
              G y + c₀ 0 + c₁ 0 * I y)}) (fun y hy ↦ ⟨hy, ?_⟩) hae_sub'
          have hy_dist : dist y x < δ := by
            rw [Real.dist_eq, abs_lt]
            have hy1 := (max_lt_iff.mp hy.1).2
            have hy2 := (lt_min_iff.mp hy.2).2
            exact ⟨by linarith, by linarith⟩
          have hsub_ne : f_n y - f_0 y ≠ 0 := by
            intro h0
            have hlt := hδ y hy_dist
            rw [Pi.sub_apply, h0, dist_zero_left] at hlt
            exact lt_irrefl _ hlt
          have hym := hsub hy
          simp only [f_n, f_0, max_eq_left hym.1.le, min_eq_left hym.2] at hsub_ne
          exact sub_ne_zero.mp hsub_ne
        exact hpos hnull
      have h1_eq : f_n 1 = f_0 1 := by
        have hlim_n : Tendsto f_n (𝓝[<] (1 : ℝ)) (𝓝 (f_n 1)) :=
          hf_n_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim_0 : Tendsto f_0 (𝓝[<] (1 : ℝ)) (𝓝 (f_0 1)) :=
          hf_0_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h_ev : f_n =ᶠ[𝓝[<] (1 : ℝ)] f_0 :=
          eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦ h_ioo_eq x hx
        exact tendsto_nhds_unique hlim_n (hlim_0.congr' h_ev.symm)
      have hae_hl : f_n =ᵐ[halfLineMeasure] f_0 := by
        have h_union : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), f_n x = f_0 x := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, ae_restrict_union_iff]
          refine ⟨?_, ?_⟩
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hxm
            rcases hxm.2.eq_or_lt with rfl | hlt
            · exact h1_eq
            · exact h_ioo_eq x ⟨hxm.1, hlt⟩
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hxm
            have hx1 : (1 : ℝ) ≤ x := hxm.out.le
            have hfnx : f_n x = f_n 1 := by
              simp [f_n, max_eq_left (zero_le_one.trans hx1), min_eq_right hx1]
            have hf0x : f_0 x = f_0 1 := by
              simp [f_0, max_eq_left (zero_le_one.trans hx1), min_eq_right hx1]
            rw [hfnx, hf0x, h1_eq]
        exact h_union
      have heq_on := eqOn_Ici_zero_of_ae_eq_halfLine
        hf_n_cont.continuousOn hf_0_cont.continuousOn hae_hl
      have h_at0 := heq_on self_mem_Ici
      have h_at1 := heq_on zero_le_one
      simp only [f_n, f_0, G, I, max_self, min_self, min_eq_left zero_le_one,
        max_eq_left zero_le_one, intervalIntegral.integral_same, mul_zero, add_zero] at h_at0 h_at1
      have hI1_ne : (∫ y in (0 : ℝ)..1, (p y : ℂ)⁻¹) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        have hpinv_real : ContinuousOn (fun s ↦ (p s)⁻¹) (Set.Icc 0 1) :=
          (hcoeff.continuousOn_p.mono Icc_subset_Ici_self).inv₀ fun s hs ↦
            (hcoeff.hp_pos s hs.1).ne'
        have hcomm : (∫ y in (0 : ℝ)..1, (p y : ℂ)⁻¹) =
            Complex.ofRealCLM (∫ y in (0 : ℝ)..1, (p y)⁻¹) := by
          have hfn : (fun y ↦ (p y : ℂ)⁻¹) = fun y ↦ Complex.ofRealCLM (p y)⁻¹ := by
            ext y; simp
          rw [hfn]
          exact Complex.ofRealCLM.intervalIntegral_comp_comm
            (hpinv_real.intervalIntegrable_of_Icc zero_le_one)
        rw [hcomm, Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.zero_re] at hre
        have hpos := intervalIntegral.integral_pos zero_lt_one hpinv_real
          (fun s hs ↦ inv_nonneg.mpr (hcoeff.hp_pos s (Set.mem_Ioc.mp hs).1.le).le)
          ⟨0, ⟨le_rfl, zero_le_one⟩, inv_pos.mpr (hcoeff.hp_pos 0 self_mem_Ici)⟩
        exact hpos.ne' hre
      have hc1_eq : c₁ n = c₁ 0 :=
        mul_right_cancel₀ hI1_ne (by linear_combination h_at1 - h_at0)
      exact ⟨by linear_combination h_at0, hc1_eq⟩
    let v₁ : ℝ → ℂ := fun x ↦ G x + c₀ 0 + c₁ 0 * I x
    let v₁' : ℝ → ℂ := fun x ↦ (p x : ℂ)⁻¹ * (F x + c₁ 0)
    have hv_ae : ((v_adj : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] v₁ := by
      have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by
        ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
        refine ⟨fun hx0 ↦ ?_, fun ⟨n, hx0, _⟩ ↦ hx0⟩
        obtain ⟨n, hn⟩ := exists_nat_gt x
        exact ⟨n, hx0, hn.le.trans (by exact_mod_cast Nat.le_succ n)⟩
      have h_union_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          ((v_adj : L2HalfLine) : ℝ → ℂ) x = v₁ x := by
        rw [hunion, ae_restrict_iUnion_iff]
        intro n
        obtain ⟨h0, h1⟩ := hc_const n
        filter_upwards [hc_ae n] with x hx
        rw [hx, h0, h1]
      exact h_union_ae
    have hv₁_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt v₁ (v₁' x) (Set.Ici (0 : ℝ)) x := fun x hx ↦ by
      have hd := ((hG_deriv x hx).add_const (c₀ 0)).add ((hI_deriv x hx).const_mul (c₁ 0))
      have heq : (p x : ℂ)⁻¹ * F x + c₁ 0 * (p x : ℂ)⁻¹ = v₁' x := by
        dsimp only [v₁']; ring
      rwa [heq] at hd
    have hv₁'_cont : ContinuousOn v₁' (Set.Ici (0 : ℝ)) :=
      hp_inv_cont.mul (hF_cont.add continuousOn_const)
    have hf_v_prop : ∀ b > 0, IntegrableOn f_loc (Set.Icc 0 b) ∧
        ∀ x ∈ Set.Icc 0 b, (p x : ℂ) * v₁' x - (p 0 : ℂ) * v₁' 0 = ∫ y in (0 : ℝ)..x, f_loc y :=
      fun b hb ↦ ⟨hf_loc_int b hb, fun x hx ↦ by
        dsimp only [v₁', F]
        rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p hx.1)),
          mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p self_mem_Ici)),
          intervalIntegral.integral_same]
        ring⟩
    have hw_v_ae : ((minPreOp hcoeff α)† v_adj : ℝ → ℂ) =ᵐ[halfLineMeasure]
        fun x ↦ -f_loc x - (q x : ℂ) * v₁ x := by
      filter_upwards [hv_ae] with x hx
      dsimp only [f_loc]
      rw [hx]; ring
    obtain ⟨u₀, w_u₀, ũ₀, hu₀_mem, hu₀_ae, hũ₀_c2, hũ₀_ne, hbc_u₀⟩ :=
      exists_test_mem_minPreOp_domain hcoeff α
    obtain ⟨ũ₀_alt, R, hR, hu₀_ae2, hũ₀_alt_c2, _, hũ₀_supp, hw_u₀_ae⟩ :=
      (mem_minPreOp_graph_iff hcoeff α u₀ w_u₀).mp hu₀_mem
    have hũ₀_eq_alt : Set.EqOn ũ₀ ũ₀_alt (Set.Ici (0 : ℝ)) :=
      eqOn_Ici_zero_of_ae_eq_halfLine
        hũ₀_c2.continuousOn hũ₀_alt_c2.continuousOn (hu₀_ae.symm.trans hu₀_ae2)
    have hũ₀_supp' : ∀ x, R ≤ x → ũ₀ x = 0 := fun x hx ↦ by
      rw [hũ₀_eq_alt (hR.le.trans hx), hũ₀_supp x hx]
    let ũ₀' : ℝ → ℂ := derivWithin ũ₀ (Set.Ici (0 : ℝ))
    obtain ⟨hũ₀_deriv, hũ₀'_cont, _, hf_u₀_prop⟩ :=
      contDiffOn_two_sl_ftc hcoeff.hp_contDiff hũ₀_c2
    have hw_u₀_eq : (w_u₀ : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦
        -derivWithin (fun t ↦ (p t : ℂ) * derivWithin ũ₀ (Set.Ici (0 : ℝ)) t) (Set.Ici (0 : ℝ)) x -
          (q x : ℂ) * ũ₀ x := by
      filter_upwards [hw_u₀_ae, ae_restrict_mem measurableSet_Ioi] with x hxw hxm
      have hx : x ∈ Set.Ici (0 : ℝ) := le_of_lt hxm
      have hnear : (fun t ↦ (p t : ℂ) * derivWithin ũ₀ (Set.Ici (0 : ℝ)) t) =ᶠ[𝓝[Set.Ici 0] x]
          fun t ↦ (p t : ℂ) * derivWithin ũ₀_alt (Set.Ici (0 : ℝ)) t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [(hũ₀_eq_alt.eventuallyEq_of_mem self_mem_nhdsWithin).derivWithin_eq (hũ₀_eq_alt ht)]
      rw [hxw, hnear.derivWithin_eq (hnear.self_of_nhdsWithin hx), hũ₀_eq_alt hx]
    have hgreen := greens_identity_Icc_with_zero_term hu₀_ae hũ₀_deriv hũ₀'_cont hf_u₀_prop hw_u₀_eq
      hv_ae hv₁_deriv hv₁'_cont hf_v_prop hw_v_ae hR.le
    have hũ₀_R : ũ₀ R = 0 := hũ₀_supp' R le_rfl
    have hũ₀'_gt : ∀ t, R < t → derivWithin ũ₀ (Set.Ici (0 : ℝ)) t = 0 := fun t ht ↦ by
      have hnear_t : ũ₀ =ᶠ[𝓝 t] Function.const ℝ (0 : ℂ) :=
        eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hũ₀_supp' s hs.le
      rw [(hnear_t.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hũ₀_supp' t ht.le),
        derivWithin_const]; rfl
    have hũ₀'_R : derivWithin ũ₀ (Set.Ici (0 : ℝ)) R = 0 := by
      have hlim1 : Tendsto (derivWithin ũ₀ (Set.Ici (0 : ℝ))) (𝓝[>] R)
          (𝓝 (derivWithin ũ₀ (Set.Ici (0 : ℝ)) R)) :=
        (hũ₀'_cont R hR.le).mono_left (nhdsWithin_mono R fun _ ht ↦ hR.le.trans ht.out.le)
      have hlim2 : Tendsto (derivWithin ũ₀ (Set.Ici (0 : ℝ))) (𝓝[>] R) (𝓝 0) :=
        tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun t ht ↦ (hũ₀'_gt t ht).symm)
      exact tendsto_nhds_unique hlim1 hlim2
    rw [hũ₀_R, hũ₀'_R, zero_mul, zero_mul, sub_self, mul_zero, zero_sub] at hgreen
    have hform_u₀ := hform u₀ w_u₀ hu₀_mem
    rw [inner_L2HalfLine_eq_integral, inner_L2HalfLine_eq_integral] at hform_u₀
    have hint_adj_u₀ : IntegrableOn
        (fun y ↦ starRingEnd ℂ (((minPreOp hcoeff α)† v_adj : ℝ → ℂ) y) * (u₀ : ℝ → ℂ) y)
        (Set.Ioi (0 : ℝ)) :=
      (Lp.memLp ((minPreOp hcoeff α)† v_adj)).star.integrable_mul (Lp.memLp u₀)
    have hint_v_wu₀ : IntegrableOn
        (fun y ↦ starRingEnd ℂ (((v_adj : L2HalfLine) : ℝ → ℂ) y) * (w_u₀ : ℝ → ℂ) y)
        (Set.Ioi (0 : ℝ)) :=
      (Lp.memLp (v_adj : L2HalfLine)).star.integrable_mul (Lp.memLp w_u₀)
    have h_rhs_R : (∫ y in (0 : ℝ)..R,
        (starRingEnd ℂ (((v_adj : L2HalfLine) : ℝ → ℂ) y) * (w_u₀ : ℝ → ℂ) y -
          starRingEnd ℂ (((minPreOp hcoeff α)† v_adj : ℝ → ℂ) y) * (u₀ : ℝ → ℂ) y)) = 0 := by
      have hw_u₀_zero_R : ∀ y, R < y →
          -derivWithin (fun t ↦ (p t : ℂ) * derivWithin ũ₀ (Set.Ici (0 : ℝ)) t)
              (Set.Ici (0 : ℝ)) y -
            (q y : ℂ) * ũ₀ y = 0 := fun y hy ↦ by
        have hnear : (fun t ↦ (p t : ℂ) * derivWithin ũ₀ (Set.Ici (0 : ℝ)) t) =ᶠ[𝓝 y]
            Function.const ℝ (0 : ℂ) :=
          eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦ by
            simp [hũ₀'_gt t ht]
        have hd2 : derivWithin (fun t ↦ (p t : ℂ) * derivWithin ũ₀ (Set.Ici (0 : ℝ)) t)
            (Set.Ici (0 : ℝ)) y = 0 := by
          rw [(hnear.filter_mono nhdsWithin_le_nhds).derivWithin_eq hnear.eq_of_nhds,
            derivWithin_const]; rfl
        simp [hd2, hũ₀_supp' y hy.le]
      have h1 : (∫ y in Set.Ioi (0 : ℝ),
          starRingEnd ℂ (((minPreOp hcoeff α)† v_adj : ℝ → ℂ) y) * (u₀ : ℝ → ℂ) y) =
          ∫ y in (0 : ℝ)..R,
            starRingEnd ℂ (((minPreOp hcoeff α)† v_adj : ℝ → ℂ) y) * (u₀ : ℝ → ℂ) y := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_adj_u₀.mono_set Ioc_subset_Ioi_self)
            (hint_adj_u₀.mono_set (Ioi_subset_Ioi hR.le)),
          intervalIntegral.integral_of_le hR.le]
        have h0 : ∫ y in Set.Ioi R,
            starRingEnd ℂ (((minPreOp hcoeff α)† v_adj : ℝ → ℂ) y) * (u₀ : ℝ → ℂ) y = 0 := by
          refine MeasureTheory.integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hR.le) hu₀_ae,
            ae_restrict_mem measurableSet_Ioi] with y hy hym
          rw [hy, hũ₀_supp' y hym.out.le, mul_zero]
          rfl
        rw [h0, add_zero]
      have h2 : (∫ y in Set.Ioi (0 : ℝ),
          starRingEnd ℂ (((v_adj : L2HalfLine) : ℝ → ℂ) y) * (w_u₀ : ℝ → ℂ) y) =
          ∫ y in (0 : ℝ)..R,
            starRingEnd ℂ (((v_adj : L2HalfLine) : ℝ → ℂ) y) * (w_u₀ : ℝ → ℂ) y := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_v_wu₀.mono_set Ioc_subset_Ioi_self)
            (hint_v_wu₀.mono_set (Ioi_subset_Ioi hR.le)),
          intervalIntegral.integral_of_le hR.le]
        have h0 : ∫ y in Set.Ioi R,
            starRingEnd ℂ (((v_adj : L2HalfLine) : ℝ → ℂ) y) * (w_u₀ : ℝ → ℂ) y = 0 := by
          refine MeasureTheory.integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hR.le) hw_u₀_eq,
            ae_restrict_mem measurableSet_Ioi] with y hy hym
          rw [hy, hw_u₀_zero_R y hym.out, mul_zero]
          rfl
        rw [h0, add_zero]
      rw [h1, h2] at hform_u₀
      rw [intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
          (hint_v_wu₀.mono_set Ioc_subset_Ioi_self))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
          (hint_adj_u₀.mono_set Ioc_subset_Ioi_self))]
      exact sub_eq_zero.mpr hform_u₀.symm
    rw [h_rhs_R] at hgreen
    have hdet0 : ũ₀ 0 * starRingEnd ℂ (v₁' 0) - ũ₀' 0 * starRingEnd ℂ (v₁ 0) = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp hgreen)).resolve_left
        (Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p self_mem_Ici))
    have hbc_conj : SturmLiouville.satisfiesBCZero α
        (starRingEnd ℂ (v₁ 0)) (starRingEnd ℂ (v₁' 0)) :=
      (SturmLiouville.satisfiesBCZero_iff_det_zero hbc_u₀ hũ₀_ne).mpr
        (by linear_combination hdet0)
    have hbc_v₁ : SturmLiouville.satisfiesBCZero α (v₁ 0) (v₁' 0) := by
      have h := SturmLiouville.satisfiesBCZero_conj hbc_conj
      simpa only [starRingEnd_self_apply] using h
    exact (mem_maxOp_graph_iff p q α _ _).mpr
      ⟨v₁, v₁', f_loc, hv_ae, hv₁_deriv, hv₁'_cont, hbc_v₁, hf_v_prop, hw_v_ae⟩
  refine ⟨fun v hv ↦ ?_, fun v_adj y_max hvy ↦ ?_⟩
  · have hmem : (v, (minPreOp hcoeff α)† ⟨v, hv⟩) ∈ (maxOp p q α).graph :=
      hgraph ((minPreOp hcoeff α)†.mem_graph_iff.mpr ⟨⟨v, hv⟩, rfl, rfl⟩)
    obtain ⟨z, hz1, _⟩ := (maxOp p q α).mem_graph_iff.mp hmem
    dsimp only at hz1; rw [← hz1]; exact z.property
  · have hmem : ((v_adj : L2HalfLine), (minPreOp hcoeff α)† v_adj) ∈ (maxOp p q α).graph :=
      hgraph ((minPreOp hcoeff α)†.mem_graph_iff.mpr ⟨v_adj, rfl, rfl⟩)
    obtain ⟨z, hz1, hz2⟩ := (maxOp p q α).mem_graph_iff.mp hmem
    have hzy : z = y_max := Subtype.ext (hz1.trans hvy)
    dsimp only at hz2; rw [← hz2, hzy]

/-- Adjoint characterization: $H_{00}^* = H_{\max}$ on $L^2(\mathbb{R}_+)$. -/
theorem maxOp_eq_adjoint_minPreOp {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam) :
    (minPreOp hcoeff α)† = maxOp p q α :=
  le_antisymm (adjoint_minPreOp_le_maxOp hcoeff α)
    ((isFormalAdjoint_minPreOp_maxOp hcoeff α).le_adjoint (dense_minPreOp_domain hcoeff α))

/-- The minimal closed operator $H_{\min}$ is an extension restriction of $H_{\max}$:
$H_{\min} \le H_{\max}$. -/
theorem minOp_le_maxOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    minOp hcoeff α ≤ maxOp p q α := by
  have hcl : (maxOp p q α).IsClosed := by
    rw [← maxOp_eq_adjoint_minPreOp hcoeff α]
    exact LinearPMap.adjoint_isClosed (dense_minPreOp_domain hcoeff α)
  have hmono := hcl.isClosable.closure_mono (minPreOp_le_maxOp hcoeff α)
  rwa [hcl.closure_eq] at hmono

/-- Adjoint characterization: $H_{\min}^* = H_{\max}$ on $L^2(\mathbb{R}_+)$. -/
theorem maxOp_eq_adjoint_minOp {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam) :
    (minOp hcoeff α)† = maxOp p q α := by
  have hmin : minOp hcoeff α = (minPreOp hcoeff α).closure := rfl
  rw [hmin, (isClosable_minPreOp hcoeff α).adjoint_closure (dense_minPreOp_domain hcoeff α)]
  exact maxOp_eq_adjoint_minPreOp hcoeff α

/-- Adjoint characterization: $H_{\max}^* = H_{\min}$ on $L^2(\mathbb{R}_+)$. -/
theorem minOp_eq_adjoint_maxOp {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam) :
    (maxOp p q α)† = minOp hcoeff α := by
  rw [← maxOp_eq_adjoint_minPreOp hcoeff α]
  exact (isClosable_minPreOp hcoeff α).adjoint_adjoint (dense_minPreOp_domain hcoeff α)

end Papers.arxiv_2106_04196
