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

public import Papers.arxiv_2106_04196.MinimalMaximalOp

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Semiclassical Analysis in the Limit Circle Case: Orthogonality on $\mathcal{D}(H_{00}^*)$

Test-function construction, biorthogonal cutoff functions on $(0, b)$, and double-integral
orthogonality against compactly supported smooth functions with vanishing $0$-th and
$p^{-1}$-weighted moments for elements of $\mathcal{D}(H_{00}^*)$ in Section 3 of D. R. Yafaev,
*Semiclassical analysis in the limit circle case* (`arXiv:2106.04196`).

## Main declarations

* `Papers.«arxiv-2106.04196».exists_test_mem_minPreOp_domain`:
  existence of a compactly supported test function in $\mathcal{D}(H_{00})$ realizing the
  boundary condition `α` nontrivially at $x = 0$.
* `Papers.«arxiv-2106.04196».exists_biOrthogonal_bumps`:
  existence of smooth compactly supported biorthogonal functions $\psi_0, \psi_1$ on $(0, b)$
  dual to $1$ and $\int_y^b p(s)^{-1}\,ds$.
* `Papers.«arxiv-2106.04196».orthogonal_sub_doubleIntegral_of_vanishing_moments`:
  orthogonality of $v - G$ to smooth test functions with vanishing $0$-th and $p^{-1}$-moments.

## Source correspondence

* `main.tex` (Section 3, lines 655–680: adjoint characterization
  $H_{00}^* = H_{\max}$).
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2106_04196

theorem exists_test_mem_minPreOp_domain {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam) :
    ∃ (u w : L2HalfLine) (ũ : ℝ → ℂ),
      (u, w) ∈ (minPreOp hcoeff α).graph ∧
      (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ ∧
      ContDiffOn ℝ 2 ũ (Set.Ici (0 : ℝ)) ∧
      (ũ 0 ≠ 0 ∨ derivWithin ũ (Set.Ici (0 : ℝ)) 0 ≠ 0) ∧
      SturmLiouville.satisfiesBCZero α (ũ 0) (derivWithin ũ (Set.Ici (0 : ℝ)) 0) := by
  obtain ⟨χ, hχ_sm, _, hχ_one, _, hχ_supp⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := (1 / 4 : ℝ))).exists_contDiff_cutoff
      (isOpen_Ioo (a := (-1 : ℝ)) (b := (1 : ℝ)))
      (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  let base : ℝ → ℂ := match α with
    | .finite a => fun x ↦ 1 + (a : ℂ) * (x : ℂ)
    | .dirichlet => fun x ↦ (x : ℂ)
  let ũ : ℝ → ℂ := fun x ↦ (χ x : ℂ) * base x
  have hbase_sm : ContDiff ℝ (⊤ : ℕ∞) base := by
    cases α with
    | finite a => exact contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
    | dirichlet => exact Complex.ofRealCLM.contDiff
  have hũ_sm : ContDiff ℝ (⊤ : ℕ∞) ũ :=
    (Complex.ofRealCLM.contDiff.comp hχ_sm).mul hbase_sm
  have hũ_c2 : ContDiff ℝ 2 ũ := hũ_sm.of_le (WithTop.coe_le_coe.mpr le_top)
  have hχ_one_0 : ∀ᶠ x in 𝓝 (0 : ℝ), χ x = 1 :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds (hχ_one ⟨le_rfl, by norm_num⟩))
      fun _ hx ↦ interior_subset hx
  have hũ_near_0 : ũ =ᶠ[𝓝 (0 : ℝ)] base :=
    hχ_one_0.mono fun x hx ↦ by simp [ũ, hx]
  have hũ0 : ũ 0 = base 0 := hũ_near_0.eq_of_nhds
  have hũ'0 : derivWithin ũ (Set.Ici (0 : ℝ)) 0 = derivWithin base (Set.Ici (0 : ℝ)) 0 :=
    (hũ_near_0.filter_mono nhdsWithin_le_nhds).derivWithin_eq hũ0
  have hbase_d0 : derivWithin base (Set.Ici (0 : ℝ)) 0 =
      match α with | .finite a => (a : ℂ) | .dirichlet => 1 := by
    cases α with
    | finite a =>
      have hd : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) + (a : ℂ) * (x : ℂ)) (a : ℂ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (a : ℂ)).const_add (1 : ℂ)
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    | dirichlet =>
      have hd : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  have hbc : SturmLiouville.satisfiesBCZero α (ũ 0) (derivWithin ũ (Set.Ici (0 : ℝ)) 0) := by
    rw [hũ0, hũ'0, hbase_d0]
    cases α with
    | finite a => simp [base]
    | dirichlet => simp [base]
  have hne : ũ 0 ≠ 0 ∨ derivWithin ũ (Set.Ici (0 : ℝ)) 0 ≠ 0 := by
    rw [hũ0, hũ'0, hbase_d0]
    cases α with
    | finite a => left; simp [base]
    | dirichlet => right; exact one_ne_zero
  have hχ_zero_out : ∀ x, x ∉ Set.Ioo (-1 : ℝ) 1 → χ x = 0 :=
    fun x hx ↦ (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hχ_supp hm)).eq_of_nhds
  have hũ_supp : ∀ x, 1 ≤ x → ũ x = 0 := fun x hx ↦ by
    simp [ũ, hχ_zero_out x fun hm ↦ not_lt.mpr hx hm.2]
  obtain ⟨_, _, hf_cont, _⟩ := contDiffOn_two_sl_ftc hcoeff.hp_contDiff hũ_c2.contDiffOn
  let w_fn : ℝ → ℂ := fun x ↦
    -derivWithin (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t) (Set.Ici (0 : ℝ)) x -
      (q x : ℂ) * ũ x
  have hw_cont : ContinuousOn w_fn (Set.Ici (0 : ℝ)) :=
    hf_cont.neg.sub ((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).mul
      hũ_c2.continuous.continuousOn)
  have hw_zero_b : ∀ x, 1 < x → w_fn x = 0 := fun x hx ↦ by
    have hnear : (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t) =ᶠ[𝓝 x]
        Function.const ℝ (0 : ℂ) :=
      (eventually_gt_nhds hx).mono fun t ht ↦ by
        have hnear_t : ũ =ᶠ[𝓝 t] Function.const ℝ (0 : ℂ) :=
          (eventually_gt_nhds ht).mono fun s hs ↦ hũ_supp s hs.le
        have hd : derivWithin ũ (Set.Ici (0 : ℝ)) t = 0 := by
          rw [(hnear_t.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hũ_supp t ht.le),
            derivWithin_const]; rfl
        simp [hd]
    have hd2 : derivWithin (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t)
        (Set.Ici (0 : ℝ)) x = 0 := by
      rw [(hnear.filter_mono nhdsWithin_le_nhds).derivWithin_eq hnear.eq_of_nhds,
        derivWithin_const]; rfl
    simp [w_fn, hd2, hũ_supp x hx.le]
  have hu_int : IntegrableOn (fun x ↦ ‖ũ x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union
      ((hũ_c2.continuous.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((integrableOn_zero (μ := volume) (s := Set.Ioi (1 : ℝ))).congr_fun
        (fun x hx ↦ by simp [hũ_supp x hx.out.le]) measurableSet_Ioi)
  have hw_int : IntegrableOn (fun x ↦ ‖w_fn x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union
      (((hw_cont.norm.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      ((integrableOn_zero (μ := volume) (s := Set.Ioi (1 : ℝ))).congr_fun
        (fun x hx ↦ by simp [hw_zero_b x hx.out]) measurableSet_Ioi)
  have hu_mem := memLp2_of_continuousOn_integrableOn_norm_sq hũ_c2.continuous.continuousOn hu_int
  have hw_mem := memLp2_of_continuousOn_integrableOn_norm_sq hw_cont hw_int
  refine ⟨toL2HalfLine hu_mem, toL2HalfLine hw_mem, ũ, ?_, coeFn_toL2HalfLine_ae hu_mem,
    hũ_c2.contDiffOn, hne, hbc⟩
  exact (mem_minPreOp_graph_iff hcoeff α _ _).mpr
    ⟨ũ, 1, zero_lt_one, coeFn_toL2HalfLine_ae hu_mem, hũ_c2.contDiffOn, hbc, hũ_supp,
      coeFn_toL2HalfLine_ae hw_mem⟩

theorem exists_biOrthogonal_bumps {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Set.Ici (0 : ℝ)))
    (hp_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < p x) {b : ℝ} (hb : 0 < b) :
    ∃ ψ₀ ψ₁ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ₀ ∧ tsupport ψ₀ ⊆ Set.Ioo 0 b ∧
      ContDiff ℝ (⊤ : ℕ∞) ψ₁ ∧ tsupport ψ₁ ⊆ Set.Ioo 0 b ∧
      (∫ y in (0 : ℝ)..b, ψ₀ y) = 1 ∧
      (∫ y in (0 : ℝ)..b, ψ₀ y * ∫ s in y..b, (p s)⁻¹) = 0 ∧
      (∫ y in (0 : ℝ)..b, ψ₁ y) = 0 ∧
      (∫ y in (0 : ℝ)..b, ψ₁ y * ∫ s in y..b, (p s)⁻¹) = 1 := by
  let K₁ := Set.Icc (b / 6) (b / 3)
  let K₂ := Set.Icc (2 * b / 3) (5 * b / 6)
  have hK₁_sub : K₁ ⊆ Set.Ioo (b / 12) (5 * b / 12) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK₂_sub : K₂ ⊆ Set.Ioo (7 * b / 12) (11 * b / 12) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨χ₁, hχ₁_sm, hχ₁_rng, hχ₁_one, _, hχ₁_supp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hK₁_sub
  obtain ⟨χ₂, hχ₂_sm, hχ₂_rng, hχ₂_one, _, hχ₂_supp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hK₂_sub
  have hχ₁_sub0b : tsupport χ₁ ⊆ Set.Ioo 0 b := fun x hx ↦
    ⟨by linarith [(hχ₁_supp hx).1], by linarith [(hχ₁_supp hx).2]⟩
  have hχ₂_sub0b : tsupport χ₂ ⊆ Set.Ioo 0 b := fun x hx ↦
    ⟨by linarith [(hχ₂_supp hx).1], by linarith [(hχ₂_supp hx).2]⟩
  have hχ₁_nonneg : ∀ x, 0 ≤ χ₁ x := fun x ↦ (hχ₁_rng (Set.mem_range_self x)).1
  have hχ₂_nonneg : ∀ x, 0 ≤ χ₂ x := fun x ↦ (hχ₂_rng (Set.mem_range_self x)).1
  have hpinv_cont : ContinuousOn (fun s ↦ (p s)⁻¹) (Set.Icc 0 b) :=
    (hp_cont.mono Icc_subset_Ici_self).inv₀ fun s hs ↦ (hp_pos s hs.1).ne'
  let P : ℝ → ℝ := fun y ↦ ∫ s in y..b, (p s)⁻¹
  let f_ext : ℝ → ℝ := fun s ↦ (p (min (max s 0) b))⁻¹
  have hf_ext_cont : Continuous f_ext :=
    hpinv_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      fun s ↦ ⟨le_min (le_max_right s 0) hb.le, min_le_right _ _⟩
  have hP_eq : ∀ y ∈ Set.Icc 0 b, P y = (∫ s in (0 : ℝ)..b, f_ext s) - ∫ s in (0 : ℝ)..y, f_ext s :=
    fun y hy ↦ by
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (hf_ext_cont.intervalIntegrable (μ := volume) 0 y)
        (hf_ext_cont.intervalIntegrable (μ := volume) y b)
      have hyb : (∫ s in y..b, f_ext s) = ∫ s in y..b, (p s)⁻¹ := by
        rw [intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_of_le hy.2]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs_icc : s ∈ Set.Icc 0 b := ⟨hy.1.trans hs.1.le, hs.2⟩
        simp [f_ext, max_eq_left hs_icc.1, min_eq_left hs_icc.2]
      dsimp only [P]
      rw [← hyb, ← hsub, add_sub_cancel_left]
  have hP_cont : ContinuousOn P (Set.Icc 0 b) :=
    ((continuousOn_const (c := ∫ s in (0 : ℝ)..b, f_ext s)).sub
      (intervalIntegral.continuous_primitive
        (fun u v ↦ hf_ext_cont.intervalIntegrable (μ := volume) u v) 0).continuousOn).congr
      fun y hy ↦ by dsimp only [Pi.sub_apply]; exact hP_eq y hy
  let L₁ : (ℝ → ℝ) → ℝ := fun χ ↦ ∫ y in (0 : ℝ)..b, χ y
  let L₂ : (ℝ → ℝ) → ℝ := fun χ ↦ ∫ y in (0 : ℝ)..b, χ y * P y
  have hL₁_pos : ∀ {χ : ℝ → ℝ} {c d : ℝ}, 0 < c → c < d → d ≤ b →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ x, 0 ≤ χ x) →
      (∀ x ∈ Set.Icc c d, χ x = 1) → 0 < L₁ χ := by
    intro χ c d hc hcd hd hsm hnn h1
    have hci : IntervalIntegrable χ volume 0 b := hsm.continuous.intervalIntegrable 0 b
    have hi : IntervalIntegrable (Set.indicator (Set.Icc c d) (fun _ ↦ (1 : ℝ))) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
        ((integrableOn_const (μ := volume) (s := Set.Ioc 0 b)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Icc
          |>.mono_set subset_rfl)
    have hmono : (∫ y in (0 : ℝ)..b, (Set.Icc c d).indicator (fun _ ↦ (1 : ℝ)) y) ≤ L₁ χ := by
      refine intervalIntegral.integral_mono_on hb.le hi hci fun y _ ↦ ?_
      by_cases hycd : y ∈ Set.Icc c d
      · simp [hycd, h1 y hycd]
      · simp [hycd, hnn y]
    have hval : ∫ y in (0 : ℝ)..b, (Set.Icc c d).indicator (fun _ ↦ (1 : ℝ)) y = d - c := by
      rw [intervalIntegral.integral_of_le hb.le, setIntegral_indicator measurableSet_Icc]
      have hinter : Set.Ioc 0 b ∩ Set.Icc c d = Set.Icc c d :=
        Set.inter_eq_right.mpr fun y hy ↦ ⟨hc.trans_le hy.1, hy.2.trans hd⟩
      rw [hinter, integral_Icc_eq_integral_Ioc, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioc_of_le hcd.le]
    linarith [sub_pos.mpr hcd]
  have hχ₁_1 : ∀ x ∈ K₁, χ₁ x = 1 := fun x hx ↦ interior_subset (hχ₁_one hx)
  have hχ₂_1 : ∀ x ∈ K₂, χ₂ x = 1 := fun x hx ↦ interior_subset (hχ₂_one hx)
  have hL₁_1 : 0 < L₁ χ₁ :=
    hL₁_pos (by linarith) (by linarith) (by linarith) hχ₁_sm hχ₁_nonneg hχ₁_1
  have hL₁_2 : 0 < L₁ χ₂ :=
    hL₁_pos (by linarith) (by linarith) (by linarith) hχ₂_sm hχ₂_nonneg hχ₂_1
  have hP_anti : ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ < y₂ → y₂ ≤ b → P y₂ < P y₁ := by
    intro y₁ y₂ hy₁ hy₁₂ hy₂b
    have hsplit : P y₁ = (∫ s in y₁..y₂, (p s)⁻¹) + P y₂ := by
      dsimp only [P]
      rw [intervalIntegral.integral_add_adjacent_intervals]
      · exact (hpinv_cont.mono (Set.Icc_subset_Icc hy₁ hy₂b)).intervalIntegrable_of_Icc hy₁₂.le
      · exact (hpinv_cont.mono
          (Set.Icc_subset_Icc (hy₁.trans hy₁₂.le) le_rfl)).intervalIntegrable_of_Icc hy₂b
    have hpos : 0 < ∫ s in y₁..y₂, (p s)⁻¹ := by
      have hcont_sub : ContinuousOn (fun s ↦ (p s)⁻¹) (Set.Icc y₁ y₂) :=
        hpinv_cont.mono (Set.Icc_subset_Icc hy₁ hy₂b)
      exact intervalIntegral.integral_pos hy₁₂ hcont_sub
        (fun s hs ↦ (inv_pos.mpr (hp_pos s (hy₁.trans hs.1.le))).le)
        ⟨(y₁ + y₂) / 2, ⟨by linarith, by linarith⟩,
          inv_pos.mpr (hp_pos _ (by change (0 : ℝ) ≤ (y₁ + y₂) / 2; linarith))⟩
    linarith
  have hL₂_1_gt : P (b / 2) * L₁ χ₁ < L₂ χ₁ := by
    have h1 : P (b / 2) * L₁ χ₁ = ∫ y in (0 : ℝ)..b, χ₁ y * P (b / 2) := by
      dsimp only [L₁]
      rw [intervalIntegral.integral_mul_const, mul_comm]
    rw [h1]
    have hsupp₁ : ∀ y, y ∉ Set.Ioo (b / 12) (5 * b / 12) → χ₁ y = 0 :=
      fun y hy ↦ (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hy (hχ₁_supp hm)).eq_of_nhds
    have hle : ∀ y ∈ Set.Ioc (0 : ℝ) b, χ₁ y * P (b / 2) ≤ χ₁ y * P y := by
      intro y _
      by_cases hy : y ∈ Set.Ioo (b / 12) (5 * b / 12)
      · exact mul_le_mul_of_nonneg_left (hP_anti y (b / 2) (by linarith [hy.1]) (by linarith [hy.2])
          (by linarith)).le (hχ₁_nonneg y)
      · simp [hsupp₁ y hy]
    have hlt_pt : ∃ y ∈ Set.Icc (0 : ℝ) b, χ₁ y * P (b / 2) < χ₁ y * P y := by
      refine ⟨b / 4, ⟨by linarith, by linarith⟩, ?_⟩
      have h1_val : χ₁ (b / 4) = 1 := hχ₁_1 (b / 4) ⟨by linarith, by linarith⟩
      rw [h1_val, one_mul, one_mul]
      exact hP_anti (b / 4) (b / 2) (by linarith) (by linarith) (by linarith)
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hb
      (hχ₁_sm.continuous.continuousOn.mul_const _)
      ((hχ₁_sm.continuous.continuousOn.mono Icc_subset_Ici_self).mul hP_cont)
      hle hlt_pt
  have hL₂_2_lt : L₂ χ₂ < P (b / 2) * L₁ χ₂ := by
    have h1 : P (b / 2) * L₁ χ₂ = ∫ y in (0 : ℝ)..b, χ₂ y * P (b / 2) := by
      dsimp only [L₁]
      rw [intervalIntegral.integral_mul_const, mul_comm]
    rw [h1]
    have hsupp₂ : ∀ y, y ∉ Set.Ioo (7 * b / 12) (11 * b / 12) → χ₂ y = 0 :=
      fun y hy ↦ (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hy (hχ₂_supp hm)).eq_of_nhds
    have hle : ∀ y ∈ Set.Ioc (0 : ℝ) b, χ₂ y * P y ≤ χ₂ y * P (b / 2) := by
      intro y _
      by_cases hy : y ∈ Set.Ioo (7 * b / 12) (11 * b / 12)
      · exact mul_le_mul_of_nonneg_left (hP_anti (b / 2) y (by linarith) (by linarith [hy.1])
          (by linarith [hy.2])).le (hχ₂_nonneg y)
      · simp [hsupp₂ y hy]
    have hlt_pt : ∃ y ∈ Set.Icc (0 : ℝ) b, χ₂ y * P y < χ₂ y * P (b / 2) := by
      refine ⟨3 * b / 4, ⟨by linarith, by linarith⟩, ?_⟩
      have h1_val : χ₂ (3 * b / 4) = 1 := hχ₂_1 (3 * b / 4) ⟨by linarith, by linarith⟩
      rw [h1_val, one_mul, one_mul]
      exact hP_anti (b / 2) (3 * b / 4) (by linarith) (by linarith) (by linarith)
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hb
      ((hχ₂_sm.continuous.continuousOn.mono Icc_subset_Ici_self).mul hP_cont)
      (hχ₂_sm.continuous.continuousOn.mul_const _)
      hle hlt_pt
  let det : ℝ := L₁ χ₁ * L₂ χ₂ - L₁ χ₂ * L₂ χ₁
  have hdet_neg : det < 0 := by
    have hmul1 : P (b / 2) * (L₁ χ₁ * L₁ χ₂) < L₂ χ₁ * L₁ χ₂ := by
      have := mul_lt_mul_of_pos_right hL₂_1_gt hL₁_2; linarith
    have hmul2 : L₁ χ₁ * L₂ χ₂ < P (b / 2) * (L₁ χ₁ * L₁ χ₂) := by
      have := mul_lt_mul_of_pos_left hL₂_2_lt hL₁_1; linarith
    dsimp only [det]
    linarith
  have hdet_ne : det ≠ 0 := hdet_neg.ne
  let ψ₀ : ℝ → ℝ := fun y ↦ (L₂ χ₂ / det) * χ₁ y - (L₂ χ₁ / det) * χ₂ y
  let ψ₁ : ℝ → ℝ := fun y ↦ -(L₁ χ₂ / det) * χ₁ y + (L₁ χ₁ / det) * χ₂ y
  have hχ₁_int : IntervalIntegrable χ₁ volume 0 b := hχ₁_sm.continuous.intervalIntegrable 0 b
  have hχ₂_int : IntervalIntegrable χ₂ volume 0 b := hχ₂_sm.continuous.intervalIntegrable 0 b
  have hχ₁P_int : IntervalIntegrable (fun y ↦ χ₁ y * P y) volume 0 b :=
    ((hχ₁_sm.continuous.continuousOn.mono Icc_subset_Ici_self).mul
      hP_cont).intervalIntegrable_of_Icc hb.le
  have hχ₂P_int : IntervalIntegrable (fun y ↦ χ₂ y * P y) volume 0 b :=
    ((hχ₂_sm.continuous.continuousOn.mono Icc_subset_Ici_self).mul
      hP_cont).intervalIntegrable_of_Icc hb.le
  refine ⟨ψ₀, ψ₁, (contDiff_const.mul hχ₁_sm).sub (contDiff_const.mul hχ₂_sm), ?_,
    (contDiff_const.mul hχ₁_sm).add (contDiff_const.mul hχ₂_sm), ?_, ?_, ?_, ?_, ?_⟩
  · exact (tsupport_sub _ _).trans (union_subset
      ((tsupport_mul_subset_right (f := fun _ ↦ L₂ χ₂ / det) (g := χ₁)).trans hχ₁_sub0b)
      ((tsupport_mul_subset_right (f := fun _ ↦ L₂ χ₁ / det) (g := χ₂)).trans hχ₂_sub0b))
  · exact (tsupport_add _ _).trans (union_subset
      ((tsupport_mul_subset_right (f := fun _ ↦ -(L₁ χ₂ / det)) (g := χ₁)).trans hχ₁_sub0b)
      ((tsupport_mul_subset_right (f := fun _ ↦ L₁ χ₁ / det) (g := χ₂)).trans hχ₂_sub0b))
  · simp only [ψ₀]
    rw [intervalIntegral.integral_sub (hχ₁_int.const_mul _) (hχ₂_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change (L₂ χ₂ / det) * L₁ χ₁ - (L₂ χ₁ / det) * L₁ χ₂ = 1
    field_simp [hdet_ne]; simp only [det]; ring
  · have hfun : (fun y ↦ ψ₀ y * P y) =
        fun y ↦ (L₂ χ₂ / det) * (χ₁ y * P y) - (L₂ χ₁ / det) * (χ₂ y * P y) := by
      ext y; simp only [ψ₀]; ring
    rw [show (fun y ↦ ψ₀ y * ∫ s in y..b, (p s)⁻¹) = fun y ↦ ψ₀ y * P y from rfl, hfun,
      intervalIntegral.integral_sub (hχ₁P_int.const_mul _) (hχ₂P_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change (L₂ χ₂ / det) * L₂ χ₁ - (L₂ χ₁ / det) * L₂ χ₂ = 0
    field_simp [hdet_ne]; ring
  · simp only [ψ₁]
    rw [intervalIntegral.integral_add (hχ₁_int.const_mul _) (hχ₂_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change -(L₁ χ₂ / det) * L₁ χ₁ + (L₁ χ₁ / det) * L₁ χ₂ = 0
    field_simp [hdet_ne]; ring
  · have hfun : (fun y ↦ ψ₁ y * P y) =
        fun y ↦ -(L₁ χ₂ / det) * (χ₁ y * P y) + (L₁ χ₁ / det) * (χ₂ y * P y) := by
      ext y; simp only [ψ₁]; ring
    rw [show (fun y ↦ ψ₁ y * ∫ s in y..b, (p s)⁻¹) = fun y ↦ ψ₁ y * P y from rfl, hfun,
      intervalIntegral.integral_add (hχ₁P_int.const_mul _) (hχ₂P_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change -(L₁ χ₂ / det) * L₂ χ₁ + (L₁ χ₁ / det) * L₂ χ₂ = 1
    field_simp [hdet_ne]; simp only [det]; ring

/-- Orthogonality of $v - G$ against smooth compactly supported functions with vanishing $0$-th
and $p^{-1}$-weighted moments for $(v, w) \in \mathrm{graph}(H_{00}^*)$. -/
theorem orthogonal_sub_doubleIntegral_of_vanishing_moments {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    {v w : L2HalfLine}
    (hform : ∀ (u w_u : L2HalfLine), (u, w_u) ∈ (minPreOp hcoeff α).graph →
      ⟪w, u⟫_ℂ = ⟪v, w_u⟫_ℂ)
    (hf_loc_int : ∀ b > 0,
      IntegrableOn (fun y ↦ -(w : ℝ → ℂ) y - (q y : ℂ) * (v : ℝ → ℂ) y) (Set.Icc 0 b))
    (hF_cont : ContinuousOn
      (fun x ↦ ∫ y in (0 : ℝ)..x, (-(w : ℝ → ℂ) y - (q y : ℂ) * (v : ℝ → ℂ) y))
      (Set.Ici (0 : ℝ)))
    (hp_inv_cont : ContinuousOn (fun y ↦ (p y : ℂ)⁻¹) (Set.Ici (0 : ℝ)))
    (hpF_cont : ContinuousOn
      (fun y ↦ (p y : ℂ)⁻¹ * ∫ s in (0 : ℝ)..y, (-(w : ℝ → ℂ) s - (q s : ℂ) * (v : ℝ → ℂ) s))
      (Set.Ici (0 : ℝ)))
    (hG_cont : ContinuousOn
      (fun x ↦ ∫ y in (0 : ℝ)..x,
        (p y : ℂ)⁻¹ * ∫ s in (0 : ℝ)..y, (-(w : ℝ → ℂ) s - (q s : ℂ) * (v : ℝ → ℂ) s))
      (Set.Ici (0 : ℝ)))
    {b : ℝ} (hb : 0 < b) {ψ : ℝ → ℝ}
    (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : tsupport ψ ⊆ Set.Ioo 0 b)
    (hL1 : (∫ y in (0 : ℝ)..b, ψ y) = 0)
    (hL2 : (∫ y in (0 : ℝ)..b, ψ y * ∫ s in y..b, (p s)⁻¹) = 0) :
    ∫ y in (0 : ℝ)..b,
      (ψ y : ℂ) *
        ((v : ℝ → ℂ) y -
          ∫ s in (0 : ℝ)..y,
            (p s : ℂ)⁻¹ * ∫ t in (0 : ℝ)..s, (-(w : ℝ → ℂ) t - (q t : ℂ) * (v : ℝ → ℂ) t)) = 0 := by
  let f_loc : ℝ → ℂ := fun y ↦ -(w : ℝ → ℂ) y - (q y : ℂ) * (v : ℝ → ℂ) y
  let F : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, f_loc y
  let G : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, ((p y : ℂ)⁻¹ * F y)
  let A : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, ψ s
  have hψ_cont : Continuous ψ := hψ_sm.continuous
  have hA_deriv : ∀ y, HasDerivAt A (ψ y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 y)
      hψ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hψ_cont.continuousAt
  have hA_sm : ContDiff ℝ (⊤ : ℕ∞) A := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun y ↦ (hA_deriv y).differentiableAt, ?_⟩
    have hd : deriv A = ψ := funext fun y ↦ (hA_deriv y).deriv
    rwa [hd]
  have hψ_out : ∀ y, y ∉ Set.Ioo 0 b → ψ y = 0 :=
    fun y hy ↦ (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hy (hψ_supp hm)).eq_of_nhds
  have hA_zero_lo : ∃ ε > 0, ∀ y ≤ ε, A y = 0 := by
    have hcomp : IsCompact (tsupport ψ) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψ_supp.trans Ioo_subset_Icc_self)
    by_cases hemp : (tsupport ψ).Nonempty
    · obtain ⟨m, hm, hm_min⟩ := hcomp.exists_isMinOn hemp continuous_id.continuousOn
      have hm_pos : 0 < m := (hψ_supp hm).1
      refine ⟨m / 2, by linarith, fun y hy ↦ ?_⟩
      dsimp only [A]
      have hcongr : ∫ s in (0 : ℝ)..y, ψ s = ∫ _ in (0 : ℝ)..y, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hsb : s ≤ m / 2 := by
          rcases mem_uIcc.mp hs with ⟨_, hs2⟩ | ⟨_, hs2⟩
          · linarith
          · linarith
        have hnot : s ∉ tsupport ψ := fun hsm ↦ by
          have hmle : m ≤ s := hm_min hsm
          linarith
        exact (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      rw [hcongr, intervalIntegral.integral_zero]
    · refine ⟨b / 2, by linarith, fun y _ ↦ ?_⟩
      dsimp only [A]
      have hcongr : ∫ s in (0 : ℝ)..y, ψ s = ∫ _ in (0 : ℝ)..y, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hnot : s ∉ tsupport ψ := fun hsm ↦ hemp ⟨s, hsm⟩
        exact (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      rw [hcongr, intervalIntegral.integral_zero]
  have hA_zero_hi : ∀ y, b ≤ y → A y = 0 := fun y hy ↦ by
    dsimp only [A]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable 0 b) (hψ_cont.intervalIntegrable b y)]
    have h2 : ∫ s in b..y, ψ s = 0 := by
      have hcongr : ∫ s in b..y, ψ s = ∫ _ in b..y, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hsb : b ≤ s := by
          rcases mem_uIcc.mp hs with ⟨hs1, _⟩ | ⟨hs1, _⟩
          · exact hs1
          · linarith
        exact hψ_out s fun hm ↦ not_lt.mpr hsb hm.2
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hL1, h2, zero_add]
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  let g : ℝ → ℂ := fun y ↦ if 0 ≤ y then (p y : ℂ)⁻¹ * (A y : ℂ) else 0
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    rcases lt_trichotomy y 0 with hneg | rfl | hpos
    · have hev : g =ᶠ[𝓝 y] Function.const ℝ (0 : ℂ) :=
        (eventually_lt_nhds hneg).mono fun t ht ↦ by simp [g, not_le.mpr ht]
      exact continuous_const.continuousAt.congr hev.symm
    · obtain ⟨ε, hε, hε_zero⟩ := hA_zero_lo
      have hev : g =ᶠ[𝓝 (0 : ℝ)] Function.const ℝ (0 : ℂ) :=
        (eventually_lt_nhds hε).mono fun t ht ↦ by
          dsimp only [g, Function.const_apply]
          split_ifs with ht0
          · simp [hε_zero t ht.le]
          · rfl
      exact continuous_const.continuousAt.congr hev.symm
    · have hev : g =ᶠ[𝓝 y] fun t ↦ (p t : ℂ)⁻¹ * (A t : ℂ) :=
        (eventually_gt_nhds hpos).mono fun t ht ↦ by simp [g, ht.le]
      have hc_at : ContinuousAt (fun t ↦ (p t : ℂ)⁻¹ * (A t : ℂ)) y :=
        ((hp_inv_cont.mul (Complex.continuous_ofReal.comp_continuousOn
          hA_sm.continuous.continuousOn)) y hpos.le).continuousAt
          (mem_nhds_iff.mpr ⟨Set.Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, hpos⟩)
      exact hc_at.congr hev.symm
  let ũ : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, g y
  have hũ_deriv_all : ∀ x, HasDerivAt ũ (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hũ_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (g x) (Set.Ici (0 : ℝ)) x :=
    fun x _ ↦ (hũ_deriv_all x).hasDerivWithinAt
  have hũ_d_eq : Set.EqOn (derivWithin ũ (Set.Ici (0 : ℝ)))
      (fun x ↦ (p x : ℂ)⁻¹ * (A x : ℂ)) (Set.Ici (0 : ℝ)) := fun x hx ↦ by
    rw [(hũ_deriv x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)]
    simp [g, show (0 : ℝ) ≤ x from hx]
  have hũ'_c1 : ContDiffOn ℝ 1 (derivWithin ũ (Set.Ici (0 : ℝ))) (Set.Ici (0 : ℝ)) := by
    have hp_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ (p x : ℂ)) (Set.Ici (0 : ℝ)) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hcoeff.hp_contDiff
    have hA_c1 : ContDiffOn ℝ 1 A (Set.Ici (0 : ℝ)) :=
      (hA_sm.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    exact ((hp_c1.inv fun x hx ↦ Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p hx)).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hA_c1)).congr hũ_d_eq
  have hũ_c2 : ContDiffOn ℝ 2 ũ (Set.Ici (0 : ℝ)) :=
    (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
      ⟨fun x hx ↦ (hũ_deriv x hx).differentiableWithinAt,
        fun h ↦ absurd h (by decide), hũ'_c1⟩
  have hũ0 : ũ 0 = 0 := intervalIntegral.integral_same
  have hũ'0 : derivWithin ũ (Set.Ici (0 : ℝ)) 0 = 0 := by
    rw [hũ_d_eq self_mem_Ici]
    simp [hA0]
  have hpinv_cont : ContinuousOn (fun s ↦ (p s)⁻¹) (Set.Icc 0 b) :=
    (hcoeff.continuousOn_p.mono Icc_subset_Ici_self).inv₀ fun s hs ↦
      (hcoeff.hp_pos s hs.1).ne'
  have hũ_b : ũ b = 0 := by
    let k_ext : ℝ → ℂ := fun s ↦ (p (min (max s 0) b) : ℂ)⁻¹
    have hk_cont : Continuous k_ext :=
      (hp_inv_cont.mono Icc_subset_Ici_self).comp_continuous
        ((continuous_id.max continuous_const).min continuous_const)
        fun s ↦ ⟨le_min (le_max_right s 0) hb.le, min_le_right _ _⟩
    let P_c : ℝ → ℂ := fun y ↦ (∫ s in (0 : ℝ)..y, k_ext s) - ∫ s in (0 : ℝ)..b, k_ext s
    have hP_c_eq : ∀ y ∈ Set.Icc (0 : ℝ) b, P_c y = -∫ s in y..b, (p s : ℂ)⁻¹ := fun y hy ↦ by
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (hk_cont.intervalIntegrable (μ := volume) 0 y)
        (hk_cont.intervalIntegrable (μ := volume) y b)
      have hyb : (∫ s in y..b, k_ext s) = ∫ s in y..b, (p s : ℂ)⁻¹ := by
        rw [intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_of_le hy.2]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp [k_ext, max_eq_left (hy.1.trans hs.1.le), min_eq_left hs.2]
      dsimp only [P_c]; rw [← hsub, hyb]; ring
    have hP_c_deriv : ∀ y ∈ Set.Icc (0 : ℝ) b,
        HasDerivWithinAt P_c ((p y : ℂ)⁻¹) (Set.Icc (0 : ℝ) b) y := fun y hy ↦ by
      have hd := (intervalIntegral.integral_hasDerivAt_right
        (hk_cont.intervalIntegrable (μ := volume) 0 y)
        hk_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hk_cont.continuousAt).sub_const (∫ s in (0 : ℝ)..b, k_ext s)
      have heq : k_ext y = (p y : ℂ)⁻¹ := by
        simp [k_ext, max_eq_left hy.1, min_eq_left hy.2]
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    have hA_ftc : ∀ y ∈ Set.Icc (0 : ℝ) b,
        (A y : ℂ) - (A 0 : ℂ) = ∫ s in (0 : ℝ)..y, (ψ s : ℂ) := fun y _ ↦ by
      rw [hA0, Complex.ofReal_zero, sub_zero]
      exact (Complex.ofRealCLM.intervalIntegral_comp_comm
        (hψ_cont.intervalIntegrable 0 y)).symm
    have hibp := ibp_indefinite_integral hb
      ((Complex.continuous_ofReal.comp hψ_cont).continuousOn.integrableOn_Icc)
      hA_ftc hP_c_deriv (hp_inv_cont.mono Icc_subset_Ici_self)
    rw [hA_zero_hi b le_rfl, hA0] at hibp
    simp only [Complex.ofReal_zero, zero_mul, sub_self] at hibp
    have hP_c_cont : ContinuousOn P_c (Set.Icc 0 b) :=
      fun y hy ↦ (hP_c_deriv y hy).continuousWithinAt
    have h_term2 : ∫ s in (0 : ℝ)..b, (ψ s : ℂ) * P_c s = 0 := by
      have hcongr : ∫ s in (0 : ℝ)..b, (ψ s : ℂ) * P_c s =
          ∫ s in (0 : ℝ)..b, Complex.ofRealCLM (-(ψ s * ∫ t in s..b, (p t)⁻¹)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hb.le] at hs
        rw [hP_c_eq s hs]
        have hinner : (∫ t in s..b, (p t : ℂ)⁻¹) =
            Complex.ofRealCLM (∫ t in s..b, (p t)⁻¹) := by
          rw [← (Complex.ofRealCLM.intervalIntegral_comp_comm
            ((hpinv_cont.mono (Set.Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc
              (μ := volume) hs.2))]
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_inv]
        rw [hinner, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
        push_cast; ring
      have hint_real : IntervalIntegrable (fun s ↦ -(ψ s * ∫ t in s..b, (p t)⁻¹)) volume 0 b := by
        have hcont_re : ContinuousOn (fun s ↦ ((ψ s : ℂ) * P_c s).re) (Set.Icc 0 b) :=
          Complex.continuous_re.comp_continuousOn
            ((Complex.continuous_ofReal.comp hψ_cont).continuousOn.mul hP_c_cont)
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
          ((hcont_re.integrableOn_Icc).congr_fun (fun s hs ↦ ?_) measurableSet_Icc)
        dsimp only
        rw [hP_c_eq s hs]
        have hinner : (∫ t in s..b, (p t : ℂ)⁻¹) =
            Complex.ofRealCLM (∫ t in s..b, (p t)⁻¹) := by
          rw [← (Complex.ofRealCLM.intervalIntegral_comp_comm
            ((hpinv_cont.mono (Set.Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc
              (μ := volume) hs.2))]
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_inv]
        rw [hinner, Complex.ofRealCLM_apply]
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hcongr, Complex.ofRealCLM.intervalIntegral_comp_comm hint_real,
        intervalIntegral.integral_neg, hL2, neg_zero, map_zero]
    have hint_a : IntervalIntegrable (fun s ↦ (A s : ℂ) * (p s : ℂ)⁻¹) volume 0 b :=
      ((Complex.continuous_ofReal.comp hA_sm.continuous).continuousOn.mul
        (hp_inv_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hb.le
    have hint_b : IntervalIntegrable (fun s ↦ (ψ s : ℂ) * P_c s) volume 0 b :=
      ((Complex.continuous_ofReal.comp hψ_cont).continuousOn.mul
        hP_c_cont).intervalIntegrable_of_Icc hb.le
    change (∫ s in (0 : ℝ)..b, ((A s : ℂ) * (p s : ℂ)⁻¹ + (ψ s : ℂ) * P_c s)) = 0 at hibp
    rw [intervalIntegral.integral_add hint_a hint_b, h_term2, add_zero] at hibp
    have h_eq_g : ũ b = ∫ s in (0 : ℝ)..b, (A s : ℂ) * (p s : ℂ)⁻¹ := by
      dsimp only [ũ]
      rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp [g, hs.1.le, mul_comm]
    rw [h_eq_g, hibp]
  have hũ_supp : ∀ x, b ≤ x → ũ x = 0 := fun x hx ↦ by
    dsimp only [ũ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 b) (hg_cont.intervalIntegrable b x)]
    have h2 : ∫ s in b..x, g s = 0 := by
      have hcongr : ∫ s in b..x, g s = ∫ _ in b..x, (0 : ℂ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hsb : b ≤ s := by
          rcases mem_uIcc.mp hs with ⟨hs1, _⟩ | ⟨hs1, _⟩
          · exact hs1
          · linarith
        dsimp only [g]
        split_ifs
        · rw [hA_zero_hi s hsb]; simp
        · rfl
      rw [hcongr, intervalIntegral.integral_zero]
    rw [show (∫ y in (0 : ℝ)..b, g y) = ũ b from rfl, hũ_b, h2, zero_add]
  let w_fn : ℝ → ℂ := fun x ↦ -(ψ x : ℂ) - (q x : ℂ) * ũ x
  have hũ_cont : ContinuousOn ũ (Set.Ici (0 : ℝ)) :=
    fun x hx ↦ (hũ_deriv x hx).continuousWithinAt
  have hw_cont : ContinuousOn w_fn (Set.Ici (0 : ℝ)) :=
    (Complex.continuous_ofReal.comp hψ_cont).continuousOn.neg.sub
      ((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).mul hũ_cont)
  have hw_zero_b : ∀ x, b < x → w_fn x = 0 := fun x hx ↦ by
    simp [w_fn, hψ_out x fun hm ↦ not_lt.mpr hx.le hm.2, hũ_supp x hx.le]
  have hu_int : IntegrableOn (fun x ↦ ‖ũ x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hb.le]
    refine IntegrableOn.union
      (((hũ_cont.norm.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      ((integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun
        (fun x hx ↦ by simp [hũ_supp x hx.out.le]) measurableSet_Ioi)
  have hw_int : IntegrableOn (fun x ↦ ‖w_fn x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hb.le]
    refine IntegrableOn.union
      (((hw_cont.norm.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      ((integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun
        (fun x hx ↦ by simp [hw_zero_b x hx.out]) measurableSet_Ioi)
  have hu_mem := memLp2_of_continuousOn_integrableOn_norm_sq hũ_cont hu_int
  have hw_mem := memLp2_of_continuousOn_integrableOn_norm_sq hw_cont hw_int
  have hw_graph_eq : (toL2HalfLine hw_mem : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦
      -derivWithin (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t) (Set.Ici (0 : ℝ)) x -
        (q x : ℂ) * ũ x := by
    filter_upwards [coeFn_toL2HalfLine_ae hw_mem, ae_restrict_mem measurableSet_Ioi] with x hxw hxm
    have hx : x ∈ Set.Ici (0 : ℝ) := le_of_lt hxm
    have h_prod : (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t) =ᶠ[𝓝[Set.Ici 0] x]
        fun t ↦ (A t : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hũ_d_eq ht]
      exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p ht)) _
    have hd_prod : derivWithin (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t)
        (Set.Ici (0 : ℝ)) x = (ψ x : ℂ) := by
      rw [h_prod.derivWithin_eq (h_prod.self_of_nhdsWithin hx)]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hA_deriv x)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)
    rw [hxw, hd_prod]
  have huw_graph : (toL2HalfLine hu_mem, toL2HalfLine hw_mem) ∈ (minPreOp hcoeff α).graph :=
    (mem_minPreOp_graph_iff hcoeff α _ _).mpr
      ⟨ũ, b, hb, coeFn_toL2HalfLine_ae hu_mem, hũ_c2,
        by rw [hũ0, hũ'0]; exact SturmLiouville.satisfiesBCZero_zero α, hũ_supp, hw_graph_eq⟩
  have h_inner := hform (toL2HalfLine hu_mem) (toL2HalfLine hw_mem) huw_graph
  rw [inner_L2HalfLine_eq_integral, inner_L2HalfLine_eq_integral] at h_inner
  have hwu_int_ioi : IntegrableOn (fun x ↦ starRingEnd ℂ ((w : ℝ → ℂ) x) * ũ x) (Set.Ioi (0 : ℝ)) :=
    (Lp.memLp w).star.integrable_mul hu_mem
  have hvw_int_ioi : IntegrableOn (fun x ↦ starRingEnd ℂ ((v : ℝ → ℂ) x) * w_fn x)
      (Set.Ioi (0 : ℝ)) :=
    (Lp.memLp v).star.integrable_mul hw_mem
  have h_lhs_ioc : (∫ x in Set.Ioi (0 : ℝ),
      starRingEnd ℂ ((w : ℝ → ℂ) x) * (toL2HalfLine hu_mem : ℝ → ℂ) x) =
      ∫ x in (0 : ℝ)..b, starRingEnd ℂ ((w : ℝ → ℂ) x) * ũ x := by
    have hcongr : (∫ x in Set.Ioi (0 : ℝ),
        starRingEnd ℂ ((w : ℝ → ℂ) x) * (toL2HalfLine hu_mem : ℝ → ℂ) x) =
        ∫ x in Set.Ioi (0 : ℝ),
          starRingEnd ℂ ((w : ℝ → ℂ) x) * ũ x := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toL2HalfLine_ae hu_mem] with x hx; rw [hx]
    rw [hcongr, ← Set.Ioc_union_Ioi_eq_Ioi hb.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hwu_int_ioi.mono_set Ioc_subset_Ioi_self)
        (hwu_int_ioi.mono_set (Ioi_subset_Ioi hb.le)),
      intervalIntegral.integral_of_le hb.le]
    have h0 : ∫ x in Set.Ioi b,
          starRingEnd ℂ ((w : ℝ → ℂ) x) * ũ x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hũ_supp x hx.out.le]
    rw [h0, add_zero]
  have h_rhs_ioc : (∫ x in Set.Ioi (0 : ℝ),
      starRingEnd ℂ ((v : ℝ → ℂ) x) * (toL2HalfLine hw_mem : ℝ → ℂ) x) =
      ∫ x in (0 : ℝ)..b,
        starRingEnd ℂ ((v : ℝ → ℂ) x) * w_fn x := by
    have hcongr : (∫ x in Set.Ioi (0 : ℝ),
        starRingEnd ℂ ((v : ℝ → ℂ) x) * (toL2HalfLine hw_mem : ℝ → ℂ) x) =
        ∫ x in Set.Ioi (0 : ℝ),
          starRingEnd ℂ ((v : ℝ → ℂ) x) * w_fn x := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toL2HalfLine_ae hw_mem] with x hx; rw [hx]
    rw [hcongr, ← Set.Ioc_union_Ioi_eq_Ioi hb.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hvw_int_ioi.mono_set Ioc_subset_Ioi_self)
        (hvw_int_ioi.mono_set (Ioi_subset_Ioi hb.le)),
      intervalIntegral.integral_of_le hb.le]
    have h0 : ∫ x in Set.Ioi b,
          starRingEnd ℂ ((v : ℝ → ℂ) x) * w_fn x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hw_zero_b x hx.out]
    rw [h0, add_zero]
  rw [h_lhs_ioc, h_rhs_ioc] at h_inner
  have h_conj_eq := congrArg (Complex.conjCLE : ℂ →L[ℝ] ℂ) h_inner
  have hint_l : IntervalIntegrable
      (fun x ↦ starRingEnd ℂ ((w : ℝ → ℂ) x) * ũ x) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (hwu_int_ioi.mono_set Ioc_subset_Ioi_self)
  have hint_r : IntervalIntegrable
      (fun x ↦ starRingEnd ℂ ((v : ℝ → ℂ) x) * w_fn x) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (hvw_int_ioi.mono_set Ioc_subset_Ioi_self)
  rw [← ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint_l),
    ← ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint_r)] at h_conj_eq
  have h_floc_u : (∫ x in (0 : ℝ)..b, f_loc x * ũ x) =
      ∫ x in (0 : ℝ)..b, (ψ x : ℂ) * (v : ℝ → ℂ) x := by
    have h1 : (∫ x in (0 : ℝ)..b,
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) (starRingEnd ℂ ((w : ℝ → ℂ) x) * ũ x)) =
        ∫ x in (0 : ℝ)..b, (w : ℝ → ℂ) x * starRingEnd ℂ (ũ x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp
    have h2 : (∫ x in (0 : ℝ)..b,
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) (starRingEnd ℂ ((v : ℝ → ℂ) x) * w_fn x)) =
        ∫ x in (0 : ℝ)..b,
          (-(ψ x : ℂ) * (v : ℝ → ℂ) x -
            (q x : ℂ) * (v : ℝ → ℂ) x * starRingEnd ℂ (ũ x)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, w_fn, map_mul, map_sub,
        map_neg, Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    rw [h1, h2] at h_conj_eq
    have hint_a1 : IntervalIntegrable
        (fun x ↦ -(ψ x : ℂ) * (v : ℝ → ℂ) x) volume 0 b := by
      have hv_ioc : IntegrableOn (v : ℝ → ℂ) (Set.Ioc 0 b) :=
        ((Lp.memLp v).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable
          one_le_two
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
        ((hv_ioc.continuousOn_mul_of_subset
          (Complex.continuous_ofReal.comp hψ_cont).neg.continuousOn
          isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).congr_fun
          (fun y _ ↦ by dsimp only [Function.comp_apply, Pi.neg_apply]) measurableSet_Ioc |>
            (integrableOn_Icc_iff_integrableOn_Ioc).mpr)
    have hint_a2 : IntervalIntegrable
        (fun x ↦ (q x : ℂ) * (v : ℝ → ℂ) x * starRingEnd ℂ (ũ x)) volume 0 b := by
      have hw_icc : IntegrableOn (w : ℝ → ℂ) (Set.Icc 0 b) :=
        (integrableOn_Icc_iff_integrableOn_Ioc).mpr
          (((Lp.memLp w).mono_measure
            (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable one_le_two)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
        (((hf_loc_int b hb).sub hw_icc.neg).neg.mul_continuousOn
          (Complex.continuous_conj.comp_continuousOn (hũ_cont.mono Icc_subset_Ici_self))
          isCompact_Icc |>.congr_fun
            (fun y _ ↦ by
              dsimp only [f_loc, Function.comp_apply, Pi.neg_apply, Pi.sub_apply]; ring)
            measurableSet_Icc)
    rw [intervalIntegral.integral_sub hint_a1 hint_a2] at h_conj_eq
    have h_floc_eq : (∫ x in (0 : ℝ)..b, f_loc x * ũ x) =
        ∫ x in (0 : ℝ)..b, f_loc x * starRingEnd ℂ (ũ x) := by
      refine intervalIntegral.integral_congr fun x hs ↦ ?_
      rw [Set.uIcc_of_le hb.le] at hs
      have hũ_real : starRingEnd ℂ (ũ x) = ũ x := by
        dsimp only [ũ]
        have hint_g : IntervalIntegrable g volume 0 x := hg_cont.intervalIntegrable 0 x
        rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe,
          ← ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint_g)]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hs.1] at hy
        simp [g, hy.1]
      rw [hũ_real]
    have hint_floc_conj : IntervalIntegrable
        (fun x ↦ f_loc x * starRingEnd ℂ (ũ x)) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
        ((hf_loc_int b hb).mul_continuousOn
          (Complex.continuous_conj.comp_continuousOn (hũ_cont.mono Icc_subset_Ici_self))
          isCompact_Icc)
    have hint_wu_conj : IntervalIntegrable
        (fun x ↦ (w : ℝ → ℂ) x * starRingEnd ℂ (ũ x)) volume 0 b := by
      have hw_icc : IntegrableOn (w : ℝ → ℂ) (Set.Icc 0 b) :=
        (integrableOn_Icc_iff_integrableOn_Ioc).mpr
          (((Lp.memLp w).mono_measure
            (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable one_le_two)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
        (hw_icc.mul_continuousOn
          (Complex.continuous_conj.comp_continuousOn (hũ_cont.mono Icc_subset_Ici_self))
          isCompact_Icc)
    have h_split_floc : (∫ x in (0 : ℝ)..b, f_loc x * starRingEnd ℂ (ũ x)) =
        -(∫ x in (0 : ℝ)..b, (w : ℝ → ℂ) x * starRingEnd ℂ (ũ x)) -
          ∫ x in (0 : ℝ)..b, (q x : ℂ) * (v : ℝ → ℂ) x * starRingEnd ℂ (ũ x) := by
      have hcongr2 : (∫ x in (0 : ℝ)..b, f_loc x * starRingEnd ℂ (ũ x)) =
          ∫ x in (0 : ℝ)..b,
            (-((w : ℝ → ℂ) x * starRingEnd ℂ (ũ x)) -
              (q x : ℂ) * (v : ℝ → ℂ) x * starRingEnd ℂ (ũ x)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp only [f_loc]; ring
      have hint_wu_neg : IntervalIntegrable
          (fun x ↦ -((w : ℝ → ℂ) x * starRingEnd ℂ (ũ x))) volume 0 b := hint_wu_conj.neg
      rw [hcongr2, intervalIntegral.integral_sub hint_wu_neg hint_a2,
        intervalIntegral.integral_neg]
    rw [h_floc_eq, h_split_floc, h_conj_eq]
    ring_nf
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hF_ftc : ∀ x ∈ Set.Icc (0 : ℝ) b, F x - F 0 = ∫ y in (0 : ℝ)..x, f_loc y := fun x _ ↦ by
    dsimp only [F]; rw [intervalIntegral.integral_same, sub_zero]
  have hibp1 := ibp_indefinite_integral hb (hf_loc_int b hb) hF_ftc
    (fun x hx ↦ (hũ_deriv x hx.1).mono Icc_subset_Ici_self) hg_cont.continuousOn
  rw [hũ_b, hũ0, mul_zero, mul_zero, sub_self] at hibp1
  have hint_Fg : IntervalIntegrable (fun s ↦ F s * g s) volume 0 b :=
    ((hF_cont.mono Icc_subset_Ici_self).mul hg_cont.continuousOn).intervalIntegrable_of_Icc hb.le
  have hint_fu : IntervalIntegrable (fun s ↦ f_loc s * ũ s) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
      ((hf_loc_int b hb).mul_continuousOn (hũ_cont.mono Icc_subset_Ici_self) isCompact_Icc)
  rw [intervalIntegral.integral_add hint_Fg hint_fu] at hibp1
  have hG_ftc : ∀ x ∈ Set.Icc (0 : ℝ) b,
      G x - G 0 = ∫ y in (0 : ℝ)..x, (p y : ℂ)⁻¹ * F y := fun x _ ↦ by
    dsimp only [G]; rw [intervalIntegral.integral_same, sub_zero]
  have hibp2 := ibp_indefinite_integral hb
    ((hpF_cont.mono Icc_subset_Ici_self).integrableOn_Icc) hG_ftc
    (fun x hx ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hA_deriv x)).hasDerivWithinAt)
    (Complex.continuous_ofReal.comp hψ_cont).continuousOn
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, hA_zero_hi b le_rfl, hA0,
    Complex.ofReal_zero, mul_zero, sub_self] at hibp2
  have hint_Gψ : IntervalIntegrable (fun s ↦ G s * (ψ s : ℂ)) volume 0 b :=
    ((hG_cont.mono Icc_subset_Ici_self).mul
      (Complex.continuous_ofReal.comp hψ_cont).continuousOn).intervalIntegrable_of_Icc hb.le
  have hint_pFA : IntervalIntegrable (fun s ↦ (p s : ℂ)⁻¹ * F s * (A s : ℂ)) volume 0 b :=
    ((hpF_cont.mono Icc_subset_Ici_self).mul
      (Complex.continuous_ofReal.comp hA_sm.continuous).continuousOn).intervalIntegrable_of_Icc
      hb.le
  rw [intervalIntegral.integral_add hint_Gψ hint_pFA] at hibp2
  have h_Fg_eq : (∫ s in (0 : ℝ)..b, F s * g s) =
      ∫ s in (0 : ℝ)..b, (p s : ℂ)⁻¹ * F s * (A s : ℂ) := by
    rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [g, hs.1.le, ↓reduceIte]; ring
  have hint_ψv : IntervalIntegrable
      (fun y ↦ (ψ y : ℂ) * (v : ℝ → ℂ) y) volume 0 b := by
    have hv_ioc : IntegrableOn (v : ℝ → ℂ) (Set.Ioc 0 b) :=
      ((Lp.memLp v).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable
        one_le_two
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
      ((hv_ioc.continuousOn_mul_of_subset
        (Complex.continuous_ofReal.comp hψ_cont).continuousOn
        isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).congr_fun
        (fun y _ ↦ by dsimp only [Function.comp_apply]) measurableSet_Ioc |>
          (integrableOn_Icc_iff_integrableOn_Ioc).mpr)
  have hint_ψG : IntervalIntegrable (fun y ↦ (ψ y : ℂ) * G y) volume 0 b :=
    ((Complex.continuous_ofReal.comp hψ_cont).continuousOn.mul
      (hG_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hb.le
  have hcongr_sub : (∫ y in (0 : ℝ)..b, (ψ y : ℂ) * ((v : ℝ → ℂ) y - G y)) =
      (∫ y in (0 : ℝ)..b, (ψ y : ℂ) * (v : ℝ → ℂ) y) -
        ∫ y in (0 : ℝ)..b, G y * (ψ y : ℂ) := by
    have h1 : (∫ y in (0 : ℝ)..b, (ψ y : ℂ) * ((v : ℝ → ℂ) y - G y)) =
        (∫ y in (0 : ℝ)..b, (ψ y : ℂ) * (v : ℝ → ℂ) y) -
          ∫ y in (0 : ℝ)..b, (ψ y : ℂ) * G y := by
      have hsub_f : (fun y ↦ (ψ y : ℂ) * ((v : ℝ → ℂ) y - G y)) =
          fun y ↦ (ψ y : ℂ) * (v : ℝ → ℂ) y - (ψ y : ℂ) * G y := by
        ext y; ring
      rw [hsub_f, intervalIntegral.integral_sub hint_ψv hint_ψG]
    rw [h1]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
  have h1_val : (∫ x in (0 : ℝ)..b, (ψ x : ℂ) * (v : ℝ → ℂ) x) =
      -(∫ x in (0 : ℝ)..b, F x * g x) := by
    linear_combination hibp1 - h_floc_u
  have h2_val : (∫ x in (0 : ℝ)..b, G x * (ψ x : ℂ)) =
      -(∫ x in (0 : ℝ)..b, (p x : ℂ)⁻¹ * F x * (A x : ℂ)) := by
    linear_combination hibp2
  rw [hcongr_sub, h1_val, h2_val, h_Fg_eq, sub_self]

end Papers.arxiv_2106_04196
