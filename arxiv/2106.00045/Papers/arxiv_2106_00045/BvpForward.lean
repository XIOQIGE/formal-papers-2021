module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faouzi Haddouchi, "Existence results for a
   generalized fractional boundary value problem in $b$-metric space", arXiv:2106.00045 (v1),
   https://arxiv.org/abs/2106.00045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00045.BvpHelpers

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Forward Green's Representation for the Linear Boundary Value Problem

Formalizes the forward direction of Lemma 2.9 (``) from Section 2.3 of Faouzi
Haddouchi, *Existence results for a generalized fractional boundary value problem in $b$-metric
space* (`arXiv:2106.00045v1`), together with an explicit nondegenerate classical solution witness:

- `Papers.arxiv_2106_00045.lem1_3_integral_eq_bvp`: shows that
  $u(t) = \int_0^1 \mathcal{G}(t, s) \varphi'(s) h(s)\,ds$ satisfies `IsBvpSolution φ α β η h u`.
- `Papers.arxiv_2106_00045.bvp_nondegenerate_witness`: constructs a concrete classical solution
  on $\varphi = \mathrm{id}$, $\alpha = 5/2$, $\beta = 1$, $\eta = 1/2$, $h \equiv 1$ with
  $u(1/2) > 0$.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2106_00045

section BvpForward

/-- Forward Green's representation for the linear fractional boundary value problem: for
$\mu \neq 0$, $2 < \alpha \le 3$, $\eta \in (0, 1]$, `IsPsiScale φ 0 1` with
$\varphi \in C^{\lfloor \alpha \rfloor + 1}([0, 1])$, and $h \in C([0, 1])$, the integral
$u(t) = \int_0^1 \mathcal{G}(t, s) \varphi'(s) h(s)\,ds$ is a classical solution of
$D_{0^+}^{\alpha, \varphi} u + h = 0$ on $(0, 1)$, $u(0) = u'(0) = 0$, $u'(1) = \beta u(\eta)$.
-/
theorem lem1_3_integral_eq_bvp {φ : ℝ → ℝ} {α β η : ℝ} {h : ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hφcd : ContDiffOn ℝ (Nat.floor α + 1) φ (Icc 0 1))
    (hα_lo : 2 < α) (hα_hi : α ≤ 3) (hη : η ∈ Ioc 0 1)
    (hμ : muConst φ α β η ≠ 0) (hh : ContinuousOn h (Icc 0 1)) :
    IsBvpSolution φ α β η h
      (fun t ↦ ∫ s in (0 : ℝ)..1, greensFun φ α β η t s * deriv φ s * h s) := by
  let c₁ : ℝ := bvpCoeffOne φ α β η h
  let u : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, greensFun φ α β η t s * deriv φ s * h s
  let w_fun : ℝ → ℝ :=
    fun t ↦ -psiRiemannLiouvilleIntegral φ α 0 h t + c₁ * (phiShift φ t) ^ (α - 1)
  have hu_eq : EqOn u w_fun (Icc 0 1) := integral_greensFun_eq_neg_integral_add_c1 hφ hα_lo hη hμ hh
  have hα_pos : 0 < α := by linarith
  have hh_inv : ContinuousOn (h ∘ IsPsiScale.invFun φ 0 1) (Icc (φ 0) (φ 1)) :=
    hh.comp hφ.continuousOn_invFun fun _ hw ↦ hφ.invFun_mem_Icc hw
  have hI_cont : ContinuousOn (psiRiemannLiouvilleIntegral φ α 0 h) (Icc 0 1) := by
    have hc := continuousOn_riemannLiouvilleIntegral hα_pos hφ.map_lt.le hh_inv
    refine (hc.comp hφ.continuousOn fun t ht ↦ hφ.image_Icc ▸ mem_image_of_mem φ ht).congr
      fun t ht ↦ ?_
    exact psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ ht
  have hw_cont : ContinuousOn w_fun (Icc 0 1) := by
    refine hI_cont.neg.add (continuousOn_const.mul ?_)
    have hΦ_cont : ContinuousOn (phiShift φ) (Icc 0 1) :=
      (hφ.continuousOn.sub continuousOn_const).congr fun t _ ↦ phiShift_def φ t
    exact hΦ_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hu_cont : ContinuousOn u (Icc 0 1) := hw_cont.congr hu_eq
  have h_unital_eq :
      EqOn (unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u ∘ IsPsiScale.invFun φ 0 1)
      (fun w : ℝ ↦
        -riemannLiouvilleIntegral 3 (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) w +
          (c₁ * Real.Gamma α / Real.Gamma 3) * (w - φ 0) ^ 2)
      (Icc (φ 0) (φ 1)) := by
    intro w hw
    have hs_cc : IsPsiScale.invFun φ 0 1 w ∈ Icc 0 1 := hφ.invFun_mem_Icc hw
    have hw_app : φ (IsPsiScale.invFun φ 0 1 w) = w := hφ.apply_invFun hw
    have hcongr : unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u (IsPsiScale.invFun φ 0 1 w) =
        unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 w_fun (IsPsiScale.invFun φ 0 1 w) := by
      rcases eq_or_lt_of_le hs_cc.1 with hs0 | hs0_pos
      · rw [← hs0]
        rcases eq_or_ne (3 - α) 0 with h3α | h3α
        · simp [h3α, hu_eq ⟨le_rfl, zero_le_one⟩]
        · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero h3α,
            unitalPsiRiemannLiouvilleIntegral_of_ne_zero h3α,
            psiRiemannLiouvilleIntegral_same, psiRiemannLiouvilleIntegral_same]
      · exact unitalPsiRiemannLiouvilleIntegral_congr hs0_pos
          (fun z hz ↦ hu_eq ⟨hz.1.le, hz.2.trans hs_cc.2⟩)
    rw [Function.comp_apply, hcongr]
    rw [unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hφ hs_cc, hw_app]
    have hw_inv_eq : EqOn (w_fun ∘ IsPsiScale.invFun φ 0 1)
        (fun z : ℝ ↦ -riemannLiouvilleIntegral α (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) z +
          c₁ * (z - φ 0) ^ (α - 1))
        (Icc (φ 0) (φ 1)) := fun z hz ↦ by
      have hz_cc : IsPsiScale.invFun φ 0 1 z ∈ Icc 0 1 := hφ.invFun_mem_Icc hz
      simp only [Function.comp_apply, w_fun,
        psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ hz_cc,
        hφ.apply_invFun hz, phiShift_def]
    rcases hα_hi.eq_or_lt with rfl | hα_lt
    · simp only [sub_self, unitalRiemannLiouvilleIntegral_zero_order]
      rw [hw_inv_eq hw]
      have hG : Real.Gamma 3 = 2 := by
        rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num
      have hG3 : Real.Gamma (3 : ℝ) ≠ 0 := by linarith
      have hexp2 : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
      rw [mul_div_cancel_right₀ _ hG3, hexp2]
      dsimp only
      rw [Real.rpow_natCast]
    · have h3α_pos : 0 < 3 - α := sub_pos.mpr hα_lt
      rw [unitalRiemannLiouvilleIntegral_of_pos h3α_pos]
      have hI_w : riemannLiouvilleIntegral (3 - α) (φ 0) (w_fun ∘ IsPsiScale.invFun φ 0 1) w =
          riemannLiouvilleIntegral (3 - α) (φ 0)
            ((fun z ↦ -riemannLiouvilleIntegral α (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) z) +
              fun z ↦ c₁ * (z - φ 0) ^ (α - 1)) w :=
        riemannLiouvilleIntegral_congr fun z hz ↦ hw_inv_eq ⟨hz.1.le, hz.2.le.trans hw.2⟩
      rw [hI_w]
      have hpart1_mem : MemWeightedContinuousOn (3 - α) (φ 0) (φ 1)
          (fun z ↦ -riemannLiouvilleIntegral α (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) z) :=
        (MemWeightedContinuousOn.of_continuousOn (sub_nonneg.mpr hα_hi)
          (continuousOn_riemannLiouvilleIntegral hα_pos hφ.map_lt.le hh_inv)).neg
      have hpart2_mem : MemWeightedContinuousOn (3 - α) (φ 0) (φ 1)
          (fun z ↦ c₁ * (z - φ 0) ^ (α - 1)) := by
        simpa [smul_eq_mul, mul_comm] using
          memWeightedContinuousOn_sub_rpow_smul (μ := 3 - α) (δ := α) (a := φ 0) (b := φ 1)
            (by linarith) c₁
      have hint_p1 := riemannLiouvilleIntegrable_of_memWeightedContinuousOn h3α_pos (by linarith)
        hpart1_mem hw
      have hint_p2 := riemannLiouvilleIntegrable_of_memWeightedContinuousOn h3α_pos (by linarith)
        hpart2_mem hw
      rw [riemannLiouvilleIntegral_add hint_p1 hint_p2]
      have hp1 : riemannLiouvilleIntegral (3 - α) (φ 0)
          (fun z ↦ -riemannLiouvilleIntegral α (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) z) w =
          -riemannLiouvilleIntegral 3 (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) w := by
        have hneg := riemannLiouvilleIntegral_const_smul (3 - α) (φ 0) (-1)
          (riemannLiouvilleIntegral α (φ 0) (h ∘ IsPsiScale.invFun φ 0 1)) w
        have hcomp := riemannLiouvilleIntegral_riemannLiouvilleIntegral h3α_pos hα_pos hh_inv hw
        rw [show (3 - α) + α = 3 by ring] at hcomp
        have hfn_eq : (fun z ↦ -riemannLiouvilleIntegral α (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) z) =
            (-1 : ℝ) • riemannLiouvilleIntegral α (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) := by
          ext z; simp
        rw [hfn_eq, hneg, neg_one_smul, hcomp]
      have hp2 : riemannLiouvilleIntegral (3 - α) (φ 0) (fun z ↦ c₁ * (z - φ 0) ^ (α - 1)) w =
          (c₁ * Real.Gamma α / Real.Gamma 3) * (w - φ 0) ^ 2 := by
        rcases eq_or_lt_of_le hw.1 with hw0 | hw0_pos
        · rw [← hw0, riemannLiouvilleIntegral_same, sub_self]
          norm_num
        · have hsm := riemannLiouvilleIntegral_const_smul (3 - α) (φ 0) c₁
            (fun z ↦ (z - φ 0) ^ (α - 1)) w
          have hpow := riemannLiouvilleIntegral_sub_rpow h3α_pos (β := α - 1) (by linarith) hw0_pos
          rw [show α - 1 + 1 = α by ring, show (3 - α) + (α - 1) + 1 = 3 by ring,
            show (3 - α) + (α - 1) = (2 : ℕ) by ring, Real.rpow_natCast] at hpow
          change riemannLiouvilleIntegral (3 - α) (φ 0)
              (c₁ • fun z ↦ (z - φ 0) ^ (α - 1)) w = _
          rw [hsm, smul_eq_mul, hpow]
          ring
      rw [hp1, hp2]
  have hrl3_cd : ContDiffOn ℝ 3
      (riemannLiouvilleIntegral (3 : ℝ) (φ 0) (h ∘ IsPsiScale.invFun φ 0 1))
      (Icc (φ 0) (φ 1)) := by
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3]
    exact contDiffOn_Icc_riemannLiouvilleIntegral_nat (by norm_num) hφ.map_lt hh_inv
  have hrhs_cd : ContDiffOn ℝ 3
      (fun w : ℝ ↦ -riemannLiouvilleIntegral 3 (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) w +
        (c₁ * Real.Gamma α / Real.Gamma 3) * (w - φ 0) ^ 2)
      (Icc (φ 0) (φ 1)) := by
    refine hrl3_cd.neg.add (ContDiff.contDiffOn ?_)
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hcd3 : ContDiffOn ℝ 3
      (unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u ∘ IsPsiScale.invFun φ 0 1)
      (Icc (φ 0) (φ 1)) := hrhs_cd.congr fun _ hw ↦ h_unital_eq hw
  have hcd2 : ContDiffOn ℝ 2
      (unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u ∘ IsPsiScale.invFun φ 0 1)
      (Icc (φ 0) (φ 1)) := hcd3.of_le (by norm_num)
  have hcd_top : ContDiffOn ℝ 3
      (unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u ∘ IsPsiScale.invFun φ 0 1)
      (Ioo (φ 0) (φ 1)) := hcd3.mono Ioo_subset_Icc_self
  have heq_ode : ∀ t ∈ Ioo 0 1, psiRiemannLiouvilleDeriv φ α 0 u t + h t = 0 := by
    intro t ht
    have hcongr_deriv : psiRiemannLiouvilleDeriv φ α 0 u t =
        psiRiemannLiouvilleDeriv φ α 0 w_fun t :=
      psiRiemannLiouvilleDeriv_congr ht fun s hs ↦ hu_eq (Ioo_subset_Icc_self hs)
    rw [hcongr_deriv]
    have h_lin : psiRiemannLiouvilleDeriv φ α 0 w_fun t =
        -psiRiemannLiouvilleDeriv φ α 0 (psiRiemannLiouvilleIntegral φ α 0 h) t +
          c₁ * psiRiemannLiouvilleDeriv φ α 0 (fun s ↦ (phiShift φ s) ^ (α - 1)) t := by
      let n := Nat.floor α + 1
      have hfl_ge : 3 ≤ n := by
        dsimp only [n]
        have hfl2 : 2 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hα_lo.le)
        omega
      have hn_le : (n : ℝ) - α ≥ 0 := by
        dsimp only [n]
        have hlt : α < (Nat.floor α + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one α
        linarith
      have hcd_I : ContDiffAt ℝ n
          (unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) 0
            (-psiRiemannLiouvilleIntegral φ α 0 h)) t := by
        have hΨt : φ t ∈ Ioo (φ 0) (φ 1) :=
          hφ.image_Ioo ⟨zero_le_one, le_rfl⟩ ▸ mem_image_of_mem φ ht
        have hev : unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) 0
            (-psiRiemannLiouvilleIntegral φ α 0 h) =ᶠ[𝓝 t]
            (-riemannLiouvilleIntegral (n : ℝ) (φ 0) (h ∘ IsPsiScale.invFun φ 0 1)) ∘ φ := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          have hs_cc := Ioo_subset_Icc_self hs
          have hsub_rl : unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (φ 0)
              (psiRiemannLiouvilleIntegral φ α 0 h ∘ IsPsiScale.invFun φ 0 1) (φ s) =
              riemannLiouvilleIntegral (n : ℝ) (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) (φ s) := by
            rcases eq_or_lt_of_le hn_le with heq | hlt
            · have h_eq_na : α = (n : ℝ) := by linarith
              rw [← heq, unitalRiemannLiouvilleIntegral_zero_order, Function.comp_apply,
                hφ.invFun_apply hs_cc,
                psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ hs_cc,
                h_eq_na]
            · rw [unitalRiemannLiouvilleIntegral_of_pos hlt]
              have hcongr_s : riemannLiouvilleIntegral ((n : ℝ) - α) (φ 0)
                  (psiRiemannLiouvilleIntegral φ α 0 h ∘ IsPsiScale.invFun φ 0 1) (φ s) =
                  riemannLiouvilleIntegral ((n : ℝ) - α) (φ 0)
                    (riemannLiouvilleIntegral α (φ 0) (h ∘ IsPsiScale.invFun φ 0 1)) (φ s) :=
                riemannLiouvilleIntegral_congr fun z hz ↦ by
                  have hz_cc : z ∈ Icc (φ 0) (φ 1) :=
                    ⟨hz.1.le, hz.2.le.trans
                      (hφ.strictMonoOn.monotoneOn hs_cc ⟨zero_le_one, le_rfl⟩ hs_cc.2)⟩
                  rw [Function.comp_apply,
                    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ
                      (hφ.invFun_mem_Icc hz_cc),
                    hφ.apply_invFun hz_cc]
              rw [hcongr_s, riemannLiouvilleIntegral_riemannLiouvilleIntegral hlt hα_pos hh_inv
                (hφ.image_Icc ▸ mem_image_of_mem φ hs_cc), sub_add_cancel]
          rw [Function.comp_apply, Pi.neg_apply,
            unitalPsiRiemannLiouvilleIntegral_neg,
            unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hφ hs_cc,
            hsub_rl]
        have hcd_rln : ContDiffAt ℝ n
            (-riemannLiouvilleIntegral (n : ℝ) (φ 0) (h ∘ IsPsiScale.invFun φ 0 1)) (φ t) :=
          ((contDiffOn_riemannLiouvilleIntegral_nat (by omega) hh_inv).neg.contDiffAt
            (isOpen_Ioo.mem_nhds hΨt))
        exact (hcd_rln.comp t (hφcd.contDiffAt (Icc_mem_nhds ht.1 ht.2))).congr_of_eventuallyEq hev
      have hcd_p : ContDiffAt ℝ n
          (unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) 0
            (c₁ • fun s ↦ (phiShift φ s) ^ (α - 1))) t := by
        have hev : unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) 0
            (c₁ • fun s ↦ (phiShift φ s) ^ (α - 1)) =ᶠ[𝓝 t]
            fun s ↦ c₁ * (Real.Gamma α / Real.Gamma (n : ℝ)) * (phiShift φ s) ^ (n - 1) := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          rw [unitalPsiRiemannLiouvilleIntegral_const_smul, smul_eq_mul]
          rcases eq_or_lt_of_le hn_le with heq | hlt
          · have h_eq_na : α = (n : ℝ) := by linarith
            rw [← heq, unitalPsiRiemannLiouvilleIntegral_zero_order, h_eq_na,
              div_self (Real.Gamma_pos_of_pos (by positivity)).ne', mul_one,
              show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
              Real.rpow_natCast]
          · have hpow_fn : (fun z ↦ (phiShift φ z) ^ (α - 1)) = fun z ↦ (φ z - φ 0) ^ (α - 1) :=
              funext fun z ↦ by rw [phiShift_def]
            rw [unitalPsiRiemannLiouvilleIntegral_of_pos hlt, hpow_fn,
              psiRiemannLiouvilleIntegral_sub_rpow hφ hlt hα_pos (Ioo_subset_Ioc_self hs),
              show ((n : ℝ) - α) + α - 1 = ((n - 1 : ℕ) : ℝ) by
                rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
              show (n : ℝ) - α + α = (n : ℝ) by ring, Real.rpow_natCast, phiShift_def]
            ring
        have hcd_poly : ContDiffAt ℝ n
            (fun s ↦ c₁ * (Real.Gamma α / Real.Gamma (n : ℝ)) * (phiShift φ s) ^ (n - 1)) t := by
          have hfn_poly :
              (fun s ↦ c₁ * (Real.Gamma α / Real.Gamma (n : ℝ)) * (phiShift φ s) ^ (n - 1)) =
              fun s ↦ c₁ * (Real.Gamma α / Real.Gamma (n : ℝ)) * (φ s - φ 0) ^ (n - 1) :=
            funext fun s ↦ by rw [phiShift_def]
          rw [hfn_poly]
          exact contDiffAt_const.mul
            (((hφcd.contDiffAt (Icc_mem_nhds ht.1 ht.2)).sub contDiffAt_const).pow _)
        exact hcd_poly.congr_of_eventuallyEq hev
      have hint_w : ∀ s ∈ Ioo 0 1,
          (n : ℝ) - α = 0 ∨ PsiRiemannLiouvilleIntegrable φ ((n : ℝ) - α) 0
            (-psiRiemannLiouvilleIntegral φ α 0 h) s ∧
          PsiRiemannLiouvilleIntegrable φ ((n : ℝ) - α) 0
            (c₁ • fun z ↦ (phiShift φ z) ^ (α - 1)) s := by
        intro s hs
        rcases eq_or_lt_of_le hn_le with heq | hlt
        · exact Or.inl heq.symm
        · refine Or.inr ⟨?_, ?_⟩
          · refine psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hφ hlt
              zero_lt_one ?_ (Ioo_subset_Icc_self hs)
            exact MemPsiWeightedContinuousOn.of_continuousOn le_rfl hφ.continuousOn hI_cont.neg
          · refine psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hφ hlt
              zero_lt_one ?_ (Ioo_subset_Icc_self hs)
            have h0 : 0 ≤ (0 : ℝ) + α - 1 := by linarith
            exact (memPsiWeightedContinuousOn_sub_rpow_smul (γ := 0) (δ := α) hφ h0 c₁).congr
              fun z _ ↦ by simp [phiShift_def, smul_eq_mul, mul_comm]
      have hev_add : unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) 0 w_fun =ᶠ[𝓝 t]
          unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) 0
            (-psiRiemannLiouvilleIntegral φ α 0 h) +
          unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) 0
            (c₁ • fun z ↦ (phiShift φ z) ^ (α - 1)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        have hw_fun_eq : w_fun =
            (-psiRiemannLiouvilleIntegral φ α 0 h) +
              (c₁ • fun z ↦ (phiShift φ z) ^ (α - 1)) := by
          ext z; simp [w_fun, smul_eq_mul]
        rw [hw_fun_eq]
        rcases hint_w s hs with h0 | ⟨h1, h2⟩
        · exact unitalPsiRiemannLiouvilleIntegral_add (Or.inl h0) (Or.inl h0)
        · exact unitalPsiRiemannLiouvilleIntegral_add (Or.inr h1) (Or.inr h2)
      rw [psiRiemannLiouvilleDeriv_def, psiRiemannLiouvilleDerivOrder_def,
        iteratedPsiDerivStep_congr_of_eventuallyEq n hev_add,
        iteratedPsiDerivStep_add hφ hφcd ht hcd_I hcd_p]
      rw [← psiRiemannLiouvilleDerivOrder_def, ← psiRiemannLiouvilleDeriv_def,
        ← psiRiemannLiouvilleDerivOrder_def, ← psiRiemannLiouvilleDeriv_def,
        psiRiemannLiouvilleDeriv_neg, psiRiemannLiouvilleDeriv_const_smul, smul_eq_mul]
    have hterm_zero : psiRiemannLiouvilleDeriv φ α 0 (fun s ↦ (phiShift φ s) ^ (α - 1)) t = 0 := by
      let n := Nat.floor α + 1
      have hfl_ge : 3 ≤ n := by
        dsimp only [n]
        have hfl2 : 2 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hα_lo.le)
        omega
      have hn_le : (n : ℝ) - α ≥ 0 := by
        dsimp only [n]
        have hlt : α < (Nat.floor α + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one α
        linarith
      have hev : unitalPsiRiemannLiouvilleIntegral φ ((n : ℝ) - α) 0
          (fun s ↦ (phiShift φ s) ^ (α - 1)) =ᶠ[𝓝 t]
          (fun w : ℝ ↦ (Real.Gamma α / Real.Gamma (n : ℝ)) * (w - φ 0) ^ (n - 1)) ∘ φ := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [Function.comp_apply]
        rcases eq_or_lt_of_le hn_le with heq | hlt
        · have h_eq_na : α = (n : ℝ) := by linarith
          rw [← heq, unitalPsiRiemannLiouvilleIntegral_zero_order, h_eq_na,
            div_self (Real.Gamma_pos_of_pos (by positivity)).ne', one_mul,
            show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
            Real.rpow_natCast, phiShift_def]
        · have hpow_fn : (fun z ↦ (phiShift φ z) ^ (α - 1)) = fun z ↦ (φ z - φ 0) ^ (α - 1) :=
            funext fun z ↦ by rw [phiShift_def]
          rw [unitalPsiRiemannLiouvilleIntegral_of_pos hlt, hpow_fn,
            psiRiemannLiouvilleIntegral_sub_rpow hφ hlt hα_pos (Ioo_subset_Ioc_self hs),
            show ((n : ℝ) - α) + α - 1 = ((n - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
            show (n : ℝ) - α + α = (n : ℝ) by ring, Real.rpow_natCast]
      have hpoly_cd : ContDiffAt ℝ n
          (fun w : ℝ ↦ (Real.Gamma α / Real.Gamma (n : ℝ)) * (w - φ 0) ^ (n - 1)) (φ t) :=
        (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow _))
      rw [psiRiemannLiouvilleDeriv_def, psiRiemannLiouvilleDerivOrder_def,
        iteratedPsiDerivStep_congr_of_eventuallyEq n hev,
        iteratedPsiDerivStep_comp hφ hφcd ht hpoly_cd (fun _ _ ↦ rfl)]
      have hev_rpow :
          (fun w : ℝ ↦ (Real.Gamma α / Real.Gamma (n : ℝ)) * (w - φ 0) ^ (n - 1)) =ᶠ[𝓝 (φ t)]
          fun w : ℝ ↦ (Real.Gamma α / Real.Gamma (n : ℝ)) * (w - φ 0) ^ ((n - 1 : ℕ) : ℝ) := by
        filter_upwards with w
        rw [Real.rpow_natCast]
      rw [hev_rpow.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
        iteratedDeriv_sub_rpow n ((n - 1 : ℕ) : ℝ)
          (hφ.strictMonoOn ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht) ht.1)]
      have hprod : ∏ j ∈ Finset.range n, (((n - 1 : ℕ) : ℝ) - (j : ℝ)) = 0 :=
        Finset.prod_eq_zero (i := n - 1) (Finset.mem_range.mpr (by omega)) (sub_self _)
      rw [hprod, zero_mul, mul_zero]
    rw [h_lin, lemp1_1_leftInv hφ hφcd hα_pos hh ht, hterm_zero, mul_zero, add_zero, neg_add_cancel]
  have hbc0 : u 0 = 0 := by
    rw [hu_eq ⟨le_rfl, zero_le_one⟩]
    simp [w_fun, psiRiemannLiouvilleIntegral_same, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
  have hw_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w_fun
        (-deriv φ t * psiRiemannLiouvilleIntegral φ (α - 1) 0 h t +
          c₁ * ((α - 1) * deriv φ t * (phiShift φ t) ^ (α - 2)))
        (Icc 0 1) t := by
    intro t ht
    have h1 := (hasDerivWithinAt_psiRiemannLiouvilleIntegral_Icc hφ hα_lo hh t ht).fun_neg
    have h2 := (hasDerivWithinAt_phiShift_rpow_Icc hφ (by linarith : 1 < α - 1) t ht).const_mul c₁
    simpa [w_fun, show α - 1 - 1 = α - 2 by ring] using h1.fun_add h2
  have hbc_d0 : HasDerivWithinAt u 0 (Icc 0 1) 0 := by
    have hd0 := (hw_deriv 0 ⟨le_rfl, zero_le_one⟩).congr hu_eq (hu_eq ⟨le_rfl, zero_le_one⟩)
    simpa [psiRiemannLiouvilleIntegral_same, phiShift_zero,
      Real.zero_rpow (by linarith : α - 2 ≠ 0)] using hd0
  have hbc_d1 : HasDerivWithinAt u (β * u η) (Icc 0 1) 1 := by
    have hd1 := (hw_deriv 1 ⟨zero_le_one, le_rfl⟩).congr hu_eq (hu_eq ⟨zero_le_one, le_rfl⟩)
    have hη_cc : η ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hη
    have hGam_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
    have hGam1_eq : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
      have h := Real.Gamma_add_one (by linarith : α - 1 ≠ 0)
      simpa [sub_add_cancel] using h
    have hI_rel : psiRiemannLiouvilleIntegral φ (α - 1) 0 h 1 =
        ((α - 1) / Real.Gamma α) *
          ∫ s in Ioo (0 : ℝ) 1, deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s := by
      rw [psiRiemannLiouvilleIntegral_def, hGam1_eq, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul, show α - 1 - 1 = α - 2 by ring]
      have hG1 : Real.Gamma (α - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      field_simp [hG1, (show α - 1 ≠ 0 by linarith)]
    have hI_η : psiRiemannLiouvilleIntegral φ α 0 h η =
        (1 / Real.Gamma α) *
          ∫ s in Ioo (0 : ℝ) η, deriv φ s * (φ η - φ s) ^ (α - 1) * h s := by
      rw [psiRiemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul]
      field_simp [hGam_ne]
    have huη_eq : u η = w_fun η := hu_eq hη_cc
    have hval_eq :
        -deriv φ 1 * psiRiemannLiouvilleIntegral φ (α - 1) 0 h 1 +
          c₁ * ((α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2)) = β * u η := by
      rw [huη_eq]
      dsimp only [w_fun]
      rw [hI_rel, hI_η]
      have hc1_eq : c₁ * muConst φ α β η =
          (1 / Real.Gamma α) *
            ((α - 1) * deriv φ 1 * (∫ s in Ioo 0 1, deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s) -
              β * (∫ s in Ioo 0 η, deriv φ s * (φ η - φ s) ^ (α - 1) * h s)) := by
        dsimp only [c₁]
        rw [bvpCoeffOne_def]
        field_simp [hμ, hGam_ne]
      rw [muConst_def] at hc1_eq
      linear_combination hc1_eq
    exact hval_eq ▸ hd1
  exact ⟨hu_cont, hcd2, hcd_top, heq_ode, hbc0, hbc_d0, hbc_d1⟩

/-- Nondegenerate classical solution witness for `IsBvpSolution` with $\varphi = \mathrm{id}$,
$\alpha = 5 / 2$, $\beta = 1$, $\eta = 1 / 2$, and constant forcing $h \equiv 1$, satisfying
$u(1 / 2) > 0$. -/
theorem bvp_nondegenerate_witness :
    ∃ u : ℝ → ℝ, IsBvpSolution id (5 / 2) 1 (1 / 2) (fun _ ↦ 1) u ∧ 0 < u (1 / 2) := by
  have hφ : IsPsiScale (id : ℝ → ℝ) 0 1 := IsPsiScale.id zero_lt_one
  have hφcd : ContDiffOn ℝ (Nat.floor (5 / 2 : ℝ) + 1) (id : ℝ → ℝ) (Icc 0 1) :=
    contDiff_id.contDiffOn
  have hα_lo : (2 : ℝ) < 5 / 2 := by norm_num
  have hα_hi : (5 / 2 : ℝ) ≤ 3 := by norm_num
  have hη : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hd1 : deriv (id : ℝ → ℝ) 1 = 1 := by simp
  have hΦ1 : phiShift id 1 = 1 := by simp [phiShift_def]
  have hΦη : phiShift id (1 / 2) = 1 / 2 := by simp [phiShift_def]
  have hpow_lt : (1 / 2 : ℝ) ^ (5 / 2 - 1 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hβ_lt :
      (1 : ℝ) < (5 / 2 - 1) * deriv (id : ℝ → ℝ) 1 * (phiShift id 1) ^ (5 / 2 - 2 : ℝ) /
        (phiShift id (1 / 2)) ^ (5 / 2 - 1 : ℝ) := by
    rw [hd1, hΦ1, hΦη, Real.one_rpow, mul_one, mul_one,
      lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), one_mul]
    linarith
  have hμ : muConst id (5 / 2) 1 (1 / 2) ≠ 0 := by
    have hpos : 0 < muConst id (5 / 2) 1 (1 / 2) := by
      rw [muConst_def, hd1, hΦ1, hΦη, Real.one_rpow, mul_one, mul_one, one_mul]
      linarith
    exact hpos.ne'
  refine ⟨fun t ↦ ∫ s in (0 : ℝ)..1, greensFun id (5 / 2) 1 (1 / 2) t s * deriv id s * 1,
    lem1_3_integral_eq_bvp hφ hφcd hα_lo hα_hi hη hμ continuousOn_const, ?_⟩
  have hG_cont : ContinuousOn (fun s ↦ greensFun id (5 / 2) 1 (1 / 2) (1 / 2) s) (Icc 0 1) :=
    (lem1_4_continuousOn hφ hα_lo hη).comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨⟨by norm_num, by norm_num⟩, hs⟩
  have hfun_cont :
      ContinuousOn (fun s ↦ greensFun id (5 / 2) 1 (1 / 2) (1 / 2) s * deriv id s * 1) (Icc 0 1) :=
    (hG_cont.mul hφ.continuousOn_deriv).mul continuousOn_const
  refine intervalIntegral.integral_pos zero_lt_one hfun_cont (fun s hs ↦ ?_) ?_
  · have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    have h12_cc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hG_nn := lem1_4_nonneg hφ hα_lo hη zero_le_one hβ_lt h12_cc hs_cc
    have hd_nn := (hφ.deriv_pos s hs_cc).le
    exact mul_nonneg (mul_nonneg hG_nn hd_nn) zero_le_one
  · have h12_oo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h12_cc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨1 / 2, h12_cc, ?_⟩
    have hG_pos := lem1_4_pos hφ hα_lo hη zero_le_one hβ_lt h12_oo h12_oo
    have hd_pos := hφ.deriv_pos (1 / 2) h12_cc
    exact mul_pos (mul_pos hG_pos hd_pos) zero_lt_one

end BvpForward

end Papers.arxiv_2106_00045
