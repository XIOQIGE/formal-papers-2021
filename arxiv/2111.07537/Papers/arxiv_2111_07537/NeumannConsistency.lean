module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongyong Cai, Jingrun Chen, Cheng Wang,
   Changjian Xie, "Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for
   The Landau-Lifshitz Equation with Large Damping Parameters", arXiv:2111.07537,
   https://arxiv.org/abs/2111.07537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07537.Prelims
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D.Consistency
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Landau–Lifshitz BDF2 Linear Projection Scheme: PDE Boundary Regularity and Consistency

Third-order normal-derivative boundary condition `(scheme-BC-5-3)` for classical solutions of
the continuous Landau–Lifshitz PDE `(c1)` and second-order spatial truncation consistency and
regularity bounds for `vecLaplacian`, `avgGradX`, `avgGradY`, `avgGradZ`, and `vecFwdDiffX/Y/Z`
on `[0, 1]^3`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. Third Normal Derivative Boundary Condition `(scheme-BC-5-3)` -/

section ThirdNormalDerivBC

private lemma contDiff_update_coord {n : WithTop ℕ∞} (x : Fin 3 → ℝ) (j : Fin 3) :
    ContDiff ℝ n (fun s : ℝ ↦ Function.update x j s) :=
  contDiff_pi.mpr fun k ↦ by
    by_cases hk : k = j
    · subst hk; rw [show (fun s : ℝ ↦ Function.update x k s k) = id from funext fun _ ↦ by simp]
      exact contDiff_id
    · simpa [Function.update, hk] using contDiff_const

private lemma update_mem_cubeDomain {x : Fin 3 → ℝ} (hx : x ∈ cubeDomain) (j : Fin 3)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : Function.update x j s ∈ cubeDomain :=
  (mem_cubeDomain_iff _).mpr fun k ↦ by
    by_cases hk : k = j <;> simp [Function.update, hk, hs, (mem_cubeDomain_iff x).mp hx k]

private lemma mixed_partial_zero_of_const_zero {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (Set.Icc a b ×ˢ Set.Icc c d))
    {t₀ s₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (hs₀ : s₀ ∈ Set.Icc c d)
    (hzero : ∀ t ∈ Set.Icc a b, derivWithin (fun s ↦ F (t, s)) (Set.Icc c d) s₀ = 0) :
    HasDerivWithinAt (fun s ↦ derivWithin (fun t ↦ F (t, s)) (Set.Icc a b) t₀) 0
      (Set.Icc c d) s₀ := by
  set P : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
  have hP_ud : UniqueDiffOn ℝ P := uniqueDiffOn_convex ((convex_Icc a b).prod (convex_Icc c d))
    ⟨((a + b) / 2, (c + d) / 2), by
      simp only [P, interior_prod_eq, interior_Icc]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hP_cl : (t₀, s₀) ∈ closure (interior P) := by
    simp only [P, interior_prod_eq, closure_prod_eq, interior_Icc, closure_Ioo hab.ne,
      closure_Ioo hcd.ne]; exact ⟨ht₀, hs₀⟩
  have hIab_ud := uniqueDiffOn_Icc hab; have hIcd_ud := uniqueDiffOn_Icc hcd
  have hF_diff : ∀ q ∈ P, HasFDerivWithinAt F (fderivWithin ℝ F P q) P q := fun q hq ↦
    ((hF.differentiableOn (by norm_num)) q hq).hasFDerivWithinAt
  have h_d1 : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc c d,
      derivWithin (fun τ ↦ F (τ, s)) (Set.Icc a b) t = fderivWithin ℝ F P (t, s) (1, 0) :=
    fun t ht s hs ↦ by
      have hd := (HasFDerivWithinAt.comp t (hF_diff (t, s) ⟨ht, hs⟩)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t s).hasFDerivWithinAt
        (fun _ hτ ↦ And.intro hτ hs)).hasDerivWithinAt
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hd
      exact hd.derivWithin (hIab_ud t ht)
  have h_d2 : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc c d,
      derivWithin (fun σ ↦ F (t, σ)) (Set.Icc c d) s = fderivWithin ℝ F P (t, s) (0, 1) :=
    fun t ht s hs ↦ by
      have hd := (HasFDerivWithinAt.comp s (hF_diff (t, s) ⟨ht, hs⟩)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) t s).hasFDerivWithinAt
        (fun _ hσ ↦ And.intro ht hσ)).hasDerivWithinAt
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hd
      exact hd.derivWithin (hIcd_ud s hs)
  have hDF : ContDiffOn ℝ 1 (fderivWithin ℝ F P) P := hF.fderivWithin hP_ud (by norm_num)
  let L := fderivWithin ℝ (fderivWithin ℝ F P) P (t₀, s₀)
  have hL : HasFDerivWithinAt (fderivWithin ℝ F P) L P (t₀, s₀) :=
    ((hDF.differentiableOn (by norm_num)) (t₀, s₀) ⟨ht₀, hs₀⟩).hasFDerivWithinAt
  have h_symm : L (0, 1) (1, 0) = L (1, 0) (0, 1) :=
    ((hF.contDiffWithinAt ⟨ht₀, hs₀⟩).isSymmSndFDerivWithinAt
      (by norm_num) hP_ud hP_cl ⟨ht₀, hs₀⟩).eq (0, 1) (1, 0)
  have h_t_deriv : HasDerivWithinAt (fun t ↦ fderivWithin ℝ F P (t, s₀) (0, 1))
      (L (1, 0) (0, 1)) (Set.Icc a b) t₀ := by
    let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
    have hd := (HasFDerivWithinAt.comp t₀ (ev.hasFDerivAt.comp_hasFDerivWithinAt (t₀, s₀) hL)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t₀ s₀).hasFDerivWithinAt
      (fun _ ht ↦ And.intro ht hs₀)).hasDerivWithinAt
    exact hd.congr_deriv
      (by simp [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply])
  have h_t_zero : HasDerivWithinAt (fun t ↦ fderivWithin ℝ F P (t, s₀) (0, 1)) 0
      (Set.Icc a b) t₀ := (hasDerivWithinAt_const t₀ (Set.Icc a b) (0 : ℝ)).congr
    (fun t ht ↦ by rw [← h_d2 t ht s₀ hs₀, hzero t ht])
    (by rw [← h_d2 t₀ ht₀ s₀ hs₀, hzero t₀ ht₀])
  have hL_zero : L (1, 0) (0, 1) = 0 :=
    (h_t_deriv.derivWithin (hIab_ud t₀ ht₀)).symm.trans (h_t_zero.derivWithin (hIab_ud t₀ ht₀))
  have h_s_deriv : HasDerivWithinAt (fun s ↦ fderivWithin ℝ F P (t₀, s) (1, 0))
      (L (0, 1) (1, 0)) (Set.Icc c d) s₀ := by
    let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    have hd := (HasFDerivWithinAt.comp s₀ (ev.hasFDerivAt.comp_hasFDerivWithinAt (t₀, s₀) hL)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t₀ s₀).hasFDerivWithinAt
      (fun _ hs ↦ And.intro ht₀ hs)).hasDerivWithinAt
    exact hd.congr_deriv
      (by simp [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply])
  rw [h_symm, hL_zero] at h_s_deriv
  exact h_s_deriv.congr (fun s hs ↦ h_d1 t₀ ht₀ s hs) (h_d1 t₀ ht₀ s₀ hs₀)

/-- **Third normal derivative boundary condition** `(scheme-BC-5-3)`
(`manuscript_arXiv.tex:834–894`): every classical solution `m` of the Landau–Lifshitz PDE `(c1)`
with `α > 0`, `T > 0`, `m ∈ C_t^0 C_x^4 ∩ C_{t,x}^2` on `[0, T] × [0, 1]^3`, and homogeneous
Neumann condition `∂_n m = 0` satisfies `∂_j^3 m = 0` on each boundary face `x_j ∈ {0, 1}`. -/
theorem third_normal_deriv_eq_zero_of_isLLSolution {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsol : IsLLSolution α T m₀ m)
    (hx4 : ∀ t ∈ Set.Icc 0 T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m t x a) cubeDomain)
    (hxt2 : ∀ a : Fin 3,
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ m q.1 q.2 a) (Set.Icc 0 T ×ˢ cubeDomain))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {x : Fin 3 → ℝ} (hx : x ∈ cubeDomain)
    {j : Fin 3} (hxj : x j = 0 ∨ x j = 1) (a : Fin 3) :
    iteratedDerivWithin 3 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0 := by
  obtain ⟨hpde, _, hbc_sol, _⟩ := (isLLSolution_def α T m₀ m).mp hsol
  let y : ℝ → Fin 3 → ℝ := fun s ↦ Function.update x j s
  have hy_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, y s ∈ cubeDomain := fun _ ↦ update_mem_cubeDomain hx j
  have hxj_mem : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
  have hy_self : y (x j) = x := Function.update_eq_self j x
  have hI01_ud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hm_line : ∀ b : Fin 3, ContDiffOn ℝ 4 (fun s ↦ m t (y s) b) (Set.Icc 0 1) := fun b ↦
    (hx4 t ht b).comp (contDiff_update_coord x j).contDiffOn fun _ ↦ hy_mem _
  have hdt : ∀ b : Fin 3,
      HasDerivWithinAt (fun s ↦ timeDeriv T m t (y s) b) 0 (Set.Icc 0 1) (x j) := fun b ↦ by
    have hF : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ m q.1 (y q.2) b) (Set.Icc 0 T ×ˢ Set.Icc 0 1) :=
      (hxt2 b).comp (contDiff_fst.prodMk ((contDiff_update_coord x j).comp contDiff_snd)).contDiffOn
        fun _ hq ↦ ⟨hq.1, hy_mem _ hq.2⟩
    simpa [timeDeriv_apply] using
      mixed_partial_zero_of_const_zero hT zero_lt_one hF ht hxj_mem fun τ hτ ↦ by
        simpa [spatialDeriv_apply, y] using congrFun (hbc_sol τ hτ x hx j hxj) b
  have hm_deriv : ∀ b : Fin 3,
      HasDerivWithinAt (fun s ↦ m t (y s) b) 0 (Set.Icc 0 1) (x j) := fun b ↦ by
    have hd := (((hm_line b).differentiableOn (by norm_num)) (x j) hxj_mem).hasDerivWithinAt
    rwa [show derivWithin (fun s ↦ m t (y s) b) (Set.Icc 0 1) (x j) = 0 by
      simpa [spatialDeriv_apply, y] using congrFun (hbc_sol t ht x hx j hxj) b] at hd
  have hsd_other : ∀ k : Fin 3, k ≠ j → ∀ b : Fin 3,
      HasDerivWithinAt (fun s ↦ spatialDeriv m t (y s) k b) 0 (Set.Icc 0 1) (x j) ∧
      HasDerivWithinAt (fun s ↦ spatialSecondDeriv m t (y s) k b) 0 (Set.Icc 0 1) (x j) := by
    intro k hkj b
    let G : ℝ × ℝ → ℝ := fun q ↦ m t (Function.update (y q.2) k q.1) b
    have hG_map : ContDiff ℝ (4 : WithTop ℕ∞) (fun q : ℝ × ℝ ↦ Function.update (y q.2) k q.1) :=
      contDiff_pi.mpr fun r ↦ by
        by_cases hrk : r = k
        · subst hrk; simpa [Function.update] using (contDiff_fst : ContDiff ℝ 4 fun q : ℝ × ℝ ↦ q.1)
        · by_cases hrj : r = j
          · subst hrj; simpa [Function.update, hrk, y] using
              (contDiff_snd : ContDiff ℝ 4 fun q : ℝ × ℝ ↦ q.2)
          · simpa [Function.update, hrk, hrj, y] using contDiff_const
    have hG_cd4 : ContDiffOn ℝ 4 G (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (hx4 t ht b).comp hG_map.contDiffOn fun q hq ↦ update_mem_cubeDomain (hy_mem q.2 hq.2) k hq.1
    have hG_zero : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        derivWithin (fun s ↦ G (u, s)) (Set.Icc 0 1) (x j) = 0 := fun u hu ↦ by
      rw [show (fun s ↦ G (u, s)) = fun s ↦ m t (Function.update (Function.update x k u) j s) b
        from funext fun s ↦ by dsimp [G, y]; rw [Function.update_comm hkj.symm]]
      simpa [spatialDeriv_apply, Function.update, hkj.symm] using congrFun
        (hbc_sol t ht (Function.update x k u) (update_mem_cubeDomain hx k hu) j
          (by simpa [Function.update, hkj.symm] using hxj)) b
    have hxk_mem : x k ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx k
    have hyk : ∀ s : ℝ, (y s) k = x k := fun s ↦ by simp [y, hkj]
    have hd1_all : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ derivWithin (fun v ↦ G (v, s)) (Set.Icc 0 1) u) 0
          (Set.Icc 0 1) (x j) := fun u hu ↦
      mixed_partial_zero_of_const_zero zero_lt_one zero_lt_one (hG_cd4.of_le (by norm_num))
        hu hxj_mem hG_zero
    let H : ℝ × ℝ → ℝ := fun q ↦ derivWithin (fun v ↦ G (v, q.2)) (Set.Icc 0 1) q.1
    have hQ_ud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      uniqueDiffOn_convex ((convex_Icc 0 1).prod (convex_Icc 0 1))
        ⟨(1 / 2, 1 / 2), by simp only [interior_prod_eq, interior_Icc]; norm_num⟩
    have hH_eq : Set.EqOn H (fun q ↦ fderivWithin ℝ G (Set.Icc 0 1 ×ˢ Set.Icc 0 1) q (1, 0))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := fun q hq ↦ by
      have hd := (HasFDerivWithinAt.comp q.1
        (((hG_cd4.differentiableOn (by norm_num)) q hq).hasFDerivWithinAt)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2).hasFDerivWithinAt
        (fun _ hv ↦ And.intro hv hq.2)).hasDerivWithinAt
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hd
      exact hd.derivWithin (hI01_ud q.1 hq.1)
    have hH_cd2 : ContDiffOn ℝ 2 H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      ((hG_cd4.fderivWithin hQ_ud (m := 2) (by norm_num)).clm_apply
        (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr hH_eq
    have hd2_H := mixed_partial_zero_of_const_zero zero_lt_one zero_lt_one hH_cd2
      hxk_mem hxj_mem fun u hu ↦ (hd1_all u hu).derivWithin (hI01_ud (x j) hxj_mem)
    exact ⟨by simpa [spatialDeriv_apply, G, hyk] using hd1_all (x k) hxk_mem, hd2_H.congr
      (fun s _ ↦ by simp [spatialSecondDeriv_apply, iteratedDerivWithin_succ, H, G, hyk])
      (by simp [spatialSecondDeriv_apply, iteratedDerivWithin_succ, H, G, hyk])⟩
  let v₃ : Fin 3 → ℝ := fun b ↦ iteratedDerivWithin 3 (fun s ↦ m t (y s) b) (Set.Icc 0 1) (x j)
  have hsd_self : ∀ b : Fin 3,
      HasDerivWithinAt (fun s ↦ spatialDeriv m t (y s) j b) (spatialSecondDeriv m t x j b)
        (Set.Icc 0 1) (x j) ∧
      HasDerivWithinAt (fun s ↦ spatialSecondDeriv m t (y s) j b) (v₃ b)
        (Set.Icc 0 1) (x j) := fun b ↦ by
    have hd1 := ((hm_line b).differentiableOn_iteratedDerivWithin (m := 1)
      (by norm_num) hI01_ud (x j) hxj_mem).hasDerivWithinAt
    have hd2 := ((hm_line b).differentiableOn_iteratedDerivWithin (m := 2)
      (by norm_num) hI01_ud (x j) hxj_mem).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hd1 hd2
    refine ⟨(hd1.congr (fun s _ ↦ ?_) ?_).congr_deriv (by simp [spatialSecondDeriv_apply, y]),
      hd2.congr (fun s _ ↦ ?_) ?_⟩ <;>
      simp [spatialDeriv_apply, spatialSecondDeriv_apply, iteratedDerivWithin_one, y,
        Function.update_idem, Function.update_self]
  have hlap : ∀ b : Fin 3,
      HasDerivWithinAt (fun s ↦ continuousLaplacian m t (y s) b) (v₃ b) (Set.Icc 0 1) (x j) :=
    fun b ↦ by
      have hterm : ∀ k : Fin 3, HasDerivWithinAt (fun s ↦ spatialSecondDeriv m t (y s) k b)
          (if k = j then v₃ b else 0) (Set.Icc 0 1) (x j) := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa using (hsd_self b).2
        · simpa [hkj] using (hsd_other k hkj b).2
      simpa [continuousLaplacian_apply, Finset.sum_ite_eq', Finset.mem_univ] using
        HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  have hgradSq : HasDerivWithinAt (fun s ↦ continuousGradSq m t (y s)) 0 (Set.Icc 0 1) (x j) := by
    have hkb : ∀ k b : Fin 3,
        HasDerivWithinAt (fun s ↦ spatialDeriv m t (y s) k b ^ 2) 0 (Set.Icc 0 1) (x j) :=
      fun k b ↦ by
        by_cases hkj : k = j
        · subst hkj; have hbc : spatialDeriv m t (y (x k)) k b = 0 := by
            rw [hy_self]; exact congrFun (hbc_sol t ht x hx k hxj) b
          exact (((hsd_self b).1).mul ((hsd_self b).1)).congr (fun _ _ ↦ by simp [sq])
            (by simp [sq]) |>.congr_deriv (by simp only [hbc, mul_zero, zero_mul, add_zero])
        · exact (((hsd_other k hkj b).1).mul ((hsd_other k hkj b).1)).congr
            (fun _ _ ↦ by simp [sq]) (by simp [sq]) |>.congr_deriv (by simp)
    have hsum : HasDerivWithinAt
        (fun s ↦ ∑ k : Fin 3, ∑ b : Fin 3, spatialDeriv m t (y s) k b ^ 2) 0
        (Set.Icc 0 1) (x j) :=
      (HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦
        HasDerivWithinAt.fun_sum (u := Finset.univ) fun b _ ↦ hkb k b).congr_deriv (by simp)
    refine hsum.congr (fun _ _ ↦ ?_) ?_ <;>
      simp only [continuousGradSq_apply, vecSqNorm_eq_sum, Fin.sum_univ_three, add_assoc]
  have hpde_eqn : ∀ b : Fin 3, (α • v₃ - (m t x ⨯₃ v₃)) b = 0 := fun b ↦ by
    have hcr : ∀ p q : Fin 3, HasDerivWithinAt
        (fun s ↦ m t (y s) p * continuousLaplacian m t (y s) q -
          m t (y s) q * continuousLaplacian m t (y s) p)
        (m t x p * v₃ q - m t x q * v₃ p) (Set.Icc 0 1) (x j) := fun p q ↦
      (((hm_deriv p).mul (hlap q)).sub ((hm_deriv q).mul (hlap p))).congr_deriv (by simp [hy_self])
    have hcross : HasDerivWithinAt (fun s ↦ (m t (y s) ⨯₃ continuousLaplacian m t (y s)) b)
        ((m t x ⨯₃ v₃) b) (Set.Icc 0 1) (x j) := by
      fin_cases b <;> [simpa [crossProduct] using hcr 1 2; simpa [crossProduct] using hcr 2 0;
        simpa [crossProduct] using hcr 0 1]
    have h_rhs : HasDerivWithinAt (fun s ↦ -(m t (y s) ⨯₃ continuousLaplacian m t (y s)) b +
        α * continuousLaplacian m t (y s) b + (α * continuousGradSq m t (y s)) * m t (y s) b)
        ((α • v₃ - (m t x ⨯₃ v₃)) b) (Set.Icc 0 1) (x j) :=
      ((hcross.neg.add ((hlap b).const_mul α)).add
        ((hgradSq.const_mul α).mul (hm_deriv b))).congr_deriv
        (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
    have hp_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, -(m t (y s) ⨯₃ continuousLaplacian m t (y s)) b +
        α * continuousLaplacian m t (y s) b + (α * continuousGradSq m t (y s)) * m t (y s) b =
        timeDeriv T m t (y s) b := fun s hs ↦ by
      have hp := congrFun (hpde t ht (y s) (hy_mem s hs)) b
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hp; exact hp.symm
    exact (h_rhs.derivWithin (hI01_ud (x j) hxj_mem)).symm.trans
      (((hdt b).congr hp_eq (hp_eq (x j) hxj_mem)).derivWithin (hI01_ud (x j) hxj_mem))
  have hvec : α • v₃ = m t x ⨯₃ v₃ := by ext b; exact sub_eq_zero.mp (hpde_eqn b)
  have hdot : α * vecSqNorm v₃ = 0 := by
    calc α * vecSqNorm v₃ = v₃ ⬝ᵥ (α • v₃) := by rw [vecSqNorm_apply, dotProduct_smul, smul_eq_mul]
      _ = v₃ ⬝ᵥ (m t x ⨯₃ v₃) := by rw [hvec]
      _ = 0 := dot_self_cross_right (m t x) v₃
  exact congrFun (vecSqNorm_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_left hα.ne')) a

end ThirdNormalDerivBC

/-! ### 2. 3D `vecLaplacian` $\mathcal{O}(h^2)$ Consistency and $C^2$ Stencil Bound -/

section VecLaplacianConsistency

private lemma neumannLaplacian2DApply_eq_stencil (N : ℕ) (h : ℝ) (U : Fin N × Fin N → ℝ)
    (i j : Fin N) :
    NumericalAnalysis.neumannLaplacian2DApply N h U (i, j) =
      ((1 / h ^ 2) * (U (if 0 < i.1 then ⟨i.1 - 1, (Nat.sub_le _ 1).trans_lt i.isLt⟩ else i, j) +
          U (if hi : i.1 + 1 < N then ⟨i.1 + 1, hi⟩ else i, j)) - (2 / h ^ 2) * U (i, j)) +
        ((1 / h ^ 2) * (U (i, if 0 < j.1 then
            ⟨j.1 - 1, (Nat.sub_le _ 1).trans_lt j.isLt⟩ else j) +
          U (i, if hj : j.1 + 1 < N then ⟨j.1 + 1, hj⟩ else j)) - (2 / h ^ 2) * U (i, j)) := by
  have hdiff : ∀ a b c : ℝ, ((a - b) / h - (b - c) / h) / h =
      (1 / h ^ 2) * (c + a) - (2 / h ^ 2) * b := fun a b c ↦ by
    by_cases hh : h = 0; · subst hh; simp
    · field_simp; ring
  have hxr : NumericalAnalysis.staggeredGradX N h U (i.succ, j) =
      (U (if hi : i.1 + 1 < N then ⟨i.1 + 1, hi⟩ else i, j) - U (i, j)) / h := by
    rw [NumericalAnalysis.staggeredGradX_apply]; by_cases hi : i.1 + 1 < N
    · rw [dite_eq_left ⟨by simp, hi⟩, dite_eq_left hi]; rfl
    · rw [dite_eq_right (by simp [hi]), dite_eq_right hi, sub_self, zero_div]
  have hxl : NumericalAnalysis.staggeredGradX N h U (i.castSucc, j) =
      (U (i, j) - U (if 0 < i.1 then ⟨i.1 - 1, (Nat.sub_le _ 1).trans_lt i.isLt⟩ else i, j)) /
        h := by
    rw [NumericalAnalysis.staggeredGradX_apply]; by_cases hi : 0 < i.1
    · rw [dite_eq_left ⟨hi, i.isLt⟩, ite_eq_left hi]; rfl
    · rw [dite_eq_right (by simp [hi]), ite_eq_right hi, sub_self, zero_div]
  have hyr : NumericalAnalysis.staggeredGradY N h U (i, j.succ) =
      (U (i, if hj : j.1 + 1 < N then ⟨j.1 + 1, hj⟩ else j) - U (i, j)) / h := by
    rw [NumericalAnalysis.staggeredGradY_apply]; by_cases hj : j.1 + 1 < N
    · rw [dite_eq_left ⟨by simp, hj⟩, dite_eq_left hj]; rfl
    · rw [dite_eq_right (by simp [hj]), dite_eq_right hj, sub_self, zero_div]
  have hyl : NumericalAnalysis.staggeredGradY N h U (i, j.castSucc) =
      (U (i, j) - U (i, if 0 < j.1 then ⟨j.1 - 1, (Nat.sub_le _ 1).trans_lt j.isLt⟩ else j)) /
        h := by
    rw [NumericalAnalysis.staggeredGradY_apply]; by_cases hj : 0 < j.1
    · rw [dite_eq_left ⟨hj, j.isLt⟩, ite_eq_left hj]; rfl
    · rw [dite_eq_right (by simp [hj]), ite_eq_right hj, sub_self, zero_div]
  rw [NumericalAnalysis.neumannLaplacian2DApply_apply, NumericalAnalysis.staggeredDiv_apply,
    hxr, hxl, hyr, hyl, hdiff, hdiff]

private lemma vecLaplacian_eq_neumannLaplacian2DApply (N : ℕ) (hN : 0 < N) (h : ℝ)
    (f : GridVec N) (i j ℓ : Fin N) (a : Fin 3) :
    vecLaplacian N h f (i, j, ℓ) a =
      NumericalAnalysis.neumannLaplacian2DApply N h (fun q ↦ f (q.1, q.2, ℓ) a) (i, j) +
        NumericalAnalysis.neumannLaplacian2DApply N h (fun q ↦ f (i, j, q.1) a) (ℓ, ⟨0, hN⟩) := by
  rw [vecLaplacian_apply, Matrix.neumannLaplacian3D_mulVec,
    neumannLaplacian2DApply_eq_stencil, neumannLaplacian2DApply_eq_stencil]
  simp only [vecComp_apply]; ring

private lemma vec3_mem_cubeDomain {x y z : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ![x, y, z] ∈ cubeDomain :=
  (mem_cubeDomain_iff _).mpr fun j ↦ by fin_cases j <;> simp [hx, hy, hz]

private lemma vec3_0 (x y z : ℝ) : ![x, y, z] 0 = x := rfl
private lemma vec3_1 (x y z : ℝ) : ![x, y, z] 1 = y := rfl
private lemma vec3_2 (x y z : ℝ) : ![x, y, z] 2 = z := rfl
private lemma vec3_update_0 (x y z s : ℝ) : Function.update ![x, y, z] 0 s = ![s, y, z] := by
  ext b; fin_cases b <;> simp [Function.update]
private lemma vec3_update_1 (x y z s : ℝ) : Function.update ![x, y, z] 1 s = ![x, s, z] := by
  ext b; fin_cases b <;> simp [Function.update]
private lemma vec3_update_2 (x y z s : ℝ) : Function.update ![x, y, z] 2 s = ![x, y, s] := by
  ext b; fin_cases b <;> simp [Function.update]

private lemma contDiffOn_slice_line {n : WithTop ℕ∞} {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ n u cubeDomain) {x : Fin 3 → ℝ} (hx : x ∈ cubeDomain) (j : Fin 3) :
    ContDiffOn ℝ n (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) :=
  hu.comp (contDiff_update_coord x j).contDiffOn fun _ hs ↦ update_mem_cubeDomain hx j hs

private lemma iteratedDeriv_two_slice_eq {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 4 u cubeDomain) {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1)
    (j : Fin 3) :
    iteratedDeriv 2 (fun s ↦ u (Function.update x j s)) (x j) =
      iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j) :=
  (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (((contDiffOn_slice_line hu ((mem_cubeDomain_iff x).mpr fun k ↦ Set.Ioo_subset_Icc_self (hx k))
      j).of_le (by norm_num)).contDiffAt (Icc_mem_nhds (hx j).1 (hx j).2))
    (Set.Ioo_subset_Icc_self (hx j))).symm

private lemma vecNorm_le_of_three_sq_le {v : Fin 3 → ℝ} {B C : ℝ}
    (hv : ∀ a : Fin 3, |v a| ≤ B) (hC : 0 ≤ C) (hBC : 3 * B ^ 2 ≤ C ^ 2) : vecNorm v ≤ C := by
  rw [vecNorm_apply, ← Real.sqrt_sq hC]; refine Real.sqrt_le_sqrt ?_; rw [vecSqNorm_eq_sum]
  have hsq : ∀ a : Fin 3, v a ^ 2 ≤ B ^ 2 := fun a ↦ by
    rw [← sq_abs (v a)]; exact sq_le_sq' (by linarith [abs_nonneg (v a), hv a]) (hv a)
  linarith [hsq 0, hsq 1, hsq 2]

private lemma slice_xy_setup {u : (Fin 3 → ℝ) → ℝ} {n : WithTop ℕ∞}
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) →
      derivWithin (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j) = 0)
    (hxn : ContDiffOn ℝ n u cubeDomain) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, derivWithin (fun x ↦ u ![x, y, z]) (Set.Icc 0 1) 0 = 0) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, derivWithin (fun x ↦ u ![x, y, z]) (Set.Icc 0 1) 1 = 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, derivWithin (fun y ↦ u ![x, y, z]) (Set.Icc 0 1) 0 = 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, derivWithin (fun y ↦ u ![x, y, z]) (Set.Icc 0 1) 1 = 0) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ n (fun x ↦ u ![x, y, z]) (Set.Icc 0 1)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ n (fun y ↦ u ![x, y, z]) (Set.Icc 0 1)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_,
    fun x hx ↦ ?_⟩
  · simpa only [vec3_update_0, vec3_0] using
      hbc1 ![0, y, z] (vec3_mem_cubeDomain h0 hy hz) 0 (Or.inl rfl)
  · simpa only [vec3_update_0, vec3_0] using
      hbc1 ![1, y, z] (vec3_mem_cubeDomain h1 hy hz) 0 (Or.inr rfl)
  · simpa only [vec3_update_1, vec3_1] using
      hbc1 ![x, 0, z] (vec3_mem_cubeDomain hx h0 hz) 1 (Or.inl rfl)
  · simpa only [vec3_update_1, vec3_1] using
      hbc1 ![x, 1, z] (vec3_mem_cubeDomain hx h1 hz) 1 (Or.inr rfl)
  · simpa only [vec3_update_0] using contDiffOn_slice_line hxn (vec3_mem_cubeDomain h0 hy hz) 0
  · simpa only [vec3_update_1] using contDiffOn_slice_line hxn (vec3_mem_cubeDomain hx h0 hz) 1

private lemma slice_xy_lap_consistency (N : ℕ) (hN : 0 < N) {M₄ : ℝ} (u : (Fin 3 → ℝ) → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) →
      derivWithin (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j) = 0)
    (hbc3 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) →
      iteratedDerivWithin 3 (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j) = 0)
    (hx4 : ContDiffOn ℝ 4 u cubeDomain)
    (hM4 : ∀ x ∈ cubeDomain, ∀ j : Fin 3,
      |iteratedDerivWithin 4 (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j)| ≤ M₄)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (i j : Fin N) :
    let h : ℝ := 1 / (N : ℝ)
    |NumericalAnalysis.neumannLaplacian2DApply N h (fun q ↦
        u ![NumericalAnalysis.neumannCellCoord h q.1,
            NumericalAnalysis.neumannCellCoord h q.2, z]) (i, j) -
      (iteratedDeriv 2 (fun x ↦ u ![x, NumericalAnalysis.neumannCellCoord h j, z])
          (NumericalAnalysis.neumannCellCoord h i) +
        iteratedDeriv 2 (fun y ↦ u ![NumericalAnalysis.neumannCellCoord h i, y, z])
          (NumericalAnalysis.neumannCellCoord h j))| ≤ (M₄ / 6) * h ^ 2 := by
  intro h; have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hx0, hx1, hy0, hy1, hcdx, hcdy⟩ := slice_xy_setup hbc1 hx4 hz
  exact NumericalAnalysis.neumannLaplacian2DApply_consistency_within N hN 1 zero_lt_one
    (fun q : ℝ × ℝ ↦ u ![q.1, q.2, z]) M₄ hx0
    (fun y hy ↦ by
      simpa only [vec3_update_0, vec3_0] using
        hbc3 ![0, y, z] (vec3_mem_cubeDomain h0 hy hz) 0 (Or.inl rfl))
    hx1
    (fun y hy ↦ by
      simpa only [vec3_update_0, vec3_0] using
        hbc3 ![1, y, z] (vec3_mem_cubeDomain h1 hy hz) 0 (Or.inr rfl))
    hy0
    (fun x hx ↦ by
      simpa only [vec3_update_1, vec3_1] using
        hbc3 ![x, 0, z] (vec3_mem_cubeDomain hx h0 hz) 1 (Or.inl rfl))
    hy1
    (fun x hx ↦ by
      simpa only [vec3_update_1, vec3_1] using
        hbc3 ![x, 1, z] (vec3_mem_cubeDomain hx h1 hz) 1 (Or.inr rfl))
    hcdx hcdy
    (fun x hx y hy ↦ by
      simpa only [vec3_update_0, vec3_0] using hM4 ![x, y, z] (vec3_mem_cubeDomain hx hy hz) 0)
    (fun x hx y hy ↦ by
      simpa only [vec3_update_1, vec3_1] using hM4 ![x, y, z] (vec3_mem_cubeDomain hx hy hz) 1)
    i j

private lemma slice_z_lap_consistency (N : ℕ) (hN : 0 < N) {M₄ : ℝ} (u : (Fin 3 → ℝ) → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) →
      derivWithin (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j) = 0)
    (hbc3 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) →
      iteratedDerivWithin 3 (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j) = 0)
    (hx4 : ContDiffOn ℝ 4 u cubeDomain)
    (hM4 : ∀ x ∈ cubeDomain, ∀ j : Fin 3,
      |iteratedDerivWithin 4 (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j)| ≤ M₄)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (ℓ : Fin N) :
    let h : ℝ := 1 / (N : ℝ)
    |NumericalAnalysis.neumannLaplacian2DApply N h
        (fun q ↦ u ![x, y, NumericalAnalysis.neumannCellCoord h q.1]) (ℓ, ⟨0, hN⟩) -
      iteratedDeriv 2 (fun z ↦ u ![x, y, z]) (NumericalAnalysis.neumannCellCoord h ℓ)| ≤
      (M₄ / 6) * h ^ 2 := by
  intro h; have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hM4_nn : 0 ≤ M₄ := le_trans (abs_nonneg _) (hM4 ![x, y, 0] (vec3_mem_cubeDomain hx hy h0) 2)
  have herr := NumericalAnalysis.neumannLaplacian2DApply_consistency_within N hN 1 zero_lt_one
    (fun q : ℝ × ℝ ↦ u ![x, y, q.1]) M₄
    (fun _ _ ↦ by
      simpa only [vec3_update_2, vec3_2] using
        hbc1 ![x, y, 0] (vec3_mem_cubeDomain hx hy h0) 2 (Or.inl rfl))
    (fun _ _ ↦ by
      simpa only [vec3_update_2, vec3_2] using
        hbc3 ![x, y, 0] (vec3_mem_cubeDomain hx hy h0) 2 (Or.inl rfl))
    (fun _ _ ↦ by
      simpa only [vec3_update_2, vec3_2] using
        hbc1 ![x, y, 1] (vec3_mem_cubeDomain hx hy h1) 2 (Or.inr rfl))
    (fun _ _ ↦ by
      simpa only [vec3_update_2, vec3_2] using
        hbc3 ![x, y, 1] (vec3_mem_cubeDomain hx hy h1) 2 (Or.inr rfl))
    (fun _ _ ↦ by dsimp only; rw [← iteratedDerivWithin_one, iteratedDerivWithin_const]; simp)
    (fun _ _ ↦ by dsimp only; rw [iteratedDerivWithin_const, ite_eq_right (by decide)])
    (fun _ _ ↦ by dsimp only; rw [← iteratedDerivWithin_one, iteratedDerivWithin_const]; simp)
    (fun _ _ ↦ by dsimp only; rw [iteratedDerivWithin_const, ite_eq_right (by decide)])
    (fun _ _ ↦ by
      simpa only [vec3_update_2] using contDiffOn_slice_line hx4 (vec3_mem_cubeDomain hx hy h0) 2)
    (fun z _ ↦ (contDiffOn_const : ContDiffOn ℝ 4 (fun _ : ℝ ↦ u ![x, y, z]) (Set.Icc 0 1)))
    (fun z hz _ _ ↦ by
      simpa only [vec3_update_2, vec3_2] using hM4 ![x, y, z] (vec3_mem_cubeDomain hx hy hz) 2)
    (fun _ _ _ _ ↦ by
      dsimp only; rw [iteratedDerivWithin_const, ite_eq_right (by decide), abs_zero]; exact hM4_nn)
    ℓ ⟨0, hN⟩
  dsimp only at herr
  rwa [iteratedDeriv_const, ite_eq_right (by decide : (2 : ℕ) ≠ 0), add_zero] at herr

/-- **Second-order $\mathcal{O}(h^2)$ spatial truncation consistency** of the 3D discrete vector
Laplacian `vecLaplacian` for `C^4` vector fields satisfying homogeneous first and third normal
derivative boundary conditions on `[0, 1]^3`. -/
theorem vecLaplacian_interpVec_sub_continuousLaplacian_le (N : ℕ) (hN : 0 < N)
    {M₄ : ℝ} (t : ℝ) (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) → spatialDeriv m t x j = 0)
    (hbc3 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3, (x j = 0 ∨ x j = 1) →
      iteratedDerivWithin 3 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx4 : ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m t x a) cubeDomain)
    (hM4 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 4 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₄) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm
      (vecLaplacian N h (interpVec h (m t)) - fun p ↦ continuousLaplacian m t (cellPoint h p)) ≤
      M₄ * h ^ 2 := by
  intro h
  have hM4_nn : 0 ≤ M₄ := le_trans (abs_nonneg _)
    (hM4 0 ((mem_cubeDomain_iff 0).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩) 0 0)
  rw [gridLinfNorm_le_iff (mul_nonneg hM4_nn (sq_nonneg h))]; rintro ⟨i, j, ℓ⟩
  have hcomp : ∀ a : Fin 3,
      |vecLaplacian N h (interpVec h (m t)) (i, j, ℓ) a -
        continuousLaplacian m t (cellPoint h (i, j, ℓ)) a| ≤ (M₄ / 3) * h ^ 2 := fun a ↦ by
    set xi := NumericalAnalysis.neumannCellCoord h i
    set yj := NumericalAnalysis.neumannCellCoord h j
    set zℓ := NumericalAnalysis.neumannCellCoord h ℓ
    have hcc : ∀ k : Fin N, NumericalAnalysis.neumannCellCoord h k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one k)
    have hbc1' : ∀ x ∈ cubeDomain, ∀ k : Fin 3, (x k = 0 ∨ x k = 1) →
        derivWithin (fun s ↦ m t (Function.update x k s) a) (Set.Icc 0 1) (x k) = 0 :=
      fun x hx k hxk ↦ by
        simpa only [spatialDeriv_apply, Pi.zero_apply] using congrFun (hbc1 x hx k hxk) a
    have huxy_err := slice_xy_lap_consistency N hN (fun x ↦ m t x a) hbc1'
      (fun x hx k hxk ↦ hbc3 x hx k a hxk) (hx4 a) (fun x hx k ↦ hM4 x hx k a) (hcc ℓ) i j
    have huz_err := slice_z_lap_consistency N hN (fun x ↦ m t x a) hbc1'
      (fun x hx k hxk ↦ hbc3 x hx k a hxk) (hx4 a) (fun x hx k ↦ hM4 x hx k a)
      (hcc i) (hcc j) ℓ
    have hpt_oo : ∀ k : Fin 3, cellPoint h (i, j, ℓ) k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
      fin_cases k <;> rw [cellPoint_apply] <;>
        exact NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one _
    have hpt_eq : cellPoint h (i, j, ℓ) = ![xi, yj, zℓ] := by simp [cellPoint_apply, xi, yj, zℓ]
    have hd0 : iteratedDeriv 2 (fun x ↦ m t ![x, yj, zℓ] a) xi =
        spatialSecondDeriv m t (cellPoint h (i, j, ℓ)) 0 a := by
      simpa only [hpt_eq, vec3_update_0, vec3_0, spatialSecondDeriv_apply] using
        iteratedDeriv_two_slice_eq (hx4 a) hpt_oo 0
    have hd1 : iteratedDeriv 2 (fun y ↦ m t ![xi, y, zℓ] a) yj =
        spatialSecondDeriv m t (cellPoint h (i, j, ℓ)) 1 a := by
      simpa only [hpt_eq, vec3_update_1, vec3_1, spatialSecondDeriv_apply] using
        iteratedDeriv_two_slice_eq (hx4 a) hpt_oo 1
    have hd2 : iteratedDeriv 2 (fun z ↦ m t ![xi, yj, z] a) zℓ =
        spatialSecondDeriv m t (cellPoint h (i, j, ℓ)) 2 a := by
      simpa only [hpt_eq, vec3_update_2, vec3_2, spatialSecondDeriv_apply] using
        iteratedDeriv_two_slice_eq (hx4 a) hpt_oo 2
    have hgrid1 : (fun q : Fin N × Fin N ↦ interpVec h (m t) (q.1, q.2, ℓ) a) =
        fun q ↦ m t ![NumericalAnalysis.neumannCellCoord h q.1,
          NumericalAnalysis.neumannCellCoord h q.2, zℓ] a := by
      ext q; simp [interpVec_apply, cellPoint_apply, zℓ]
    have hgrid2 : (fun q : Fin N × Fin N ↦ interpVec h (m t) (i, j, q.1) a) =
        fun q ↦ m t ![xi, yj, NumericalAnalysis.neumannCellCoord h q.1] a := by
      ext q; simp [interpVec_apply, cellPoint_apply, xi, yj]
    rw [vecLaplacian_eq_neumannLaplacian2DApply N hN, hgrid1, hgrid2, continuousLaplacian_apply,
      Fin.sum_univ_three, ← hd0, ← hd1, ← hd2,
      show ∀ a1 a2 b1 b2 b3 : ℝ, (a1 + a2) - (b1 + b2 + b3) = (a1 - (b1 + b2)) + (a2 - b3) by
        intros; ring]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (M₄ / 6) * h ^ 2 + (M₄ / 6) * h ^ 2 := add_le_add huxy_err huz_err
      _ = (M₄ / 3) * h ^ 2 := by ring
  refine vecNorm_le_of_three_sq_le
    (fun a ↦ by simpa [Pi.sub_apply] using hcomp a) (mul_nonneg hM4_nn (sq_nonneg h)) ?_
  nlinarith [sq_nonneg (M₄ * h ^ 2)]

private lemma slice_xy_lap_abs_le (N : ℕ) (hN : 0 < N) {M₂ : ℝ} (u : (Fin 3 → ℝ) → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) →
      derivWithin (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j) = 0)
    (hx2 : ContDiffOn ℝ 2 u cubeDomain)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j)| ≤ M₂)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (i j : Fin N) :
    let h : ℝ := 1 / (N : ℝ)
    |NumericalAnalysis.neumannLaplacian2DApply N h (fun q ↦
        u ![NumericalAnalysis.neumannCellCoord h q.1,
            NumericalAnalysis.neumannCellCoord h q.2, z]) (i, j)| ≤ 4 * M₂ := by
  intro h; obtain ⟨hx0, hx1, hy0, hy1, hcdx, hcdy⟩ := slice_xy_setup hbc1 hx2 hz
  have hbd := NumericalAnalysis.neumannLaplacian2DApply_abs_le_of_contDiffOn_two N hN 1 zero_lt_one
    (fun q : ℝ × ℝ ↦ u ![q.1, q.2, z]) M₂ M₂ hx0 hx1 hy0 hy1 hcdx hcdy
    (fun x hx y hy ↦ by
      simpa only [vec3_update_0, vec3_0] using hM2 ![x, y, z] (vec3_mem_cubeDomain hx hy hz) 0)
    (fun x hx y hy ↦ by
      simpa only [vec3_update_1, vec3_1] using hM2 ![x, y, z] (vec3_mem_cubeDomain hx hy hz) 1)
    i j
  dsimp only at hbd ⊢; linarith

private lemma slice_z_lap_abs_le (N : ℕ) (hN : 0 < N) {M₂ : ℝ} (u : (Fin 3 → ℝ) → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) →
      derivWithin (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j) = 0)
    (hx2 : ContDiffOn ℝ 2 u cubeDomain)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) (x j)| ≤ M₂)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (ℓ : Fin N) :
    let h : ℝ := 1 / (N : ℝ)
    |NumericalAnalysis.neumannLaplacian2DApply N h
        (fun q ↦ u ![x, y, NumericalAnalysis.neumannCellCoord h q.1]) (ℓ, ⟨0, hN⟩)| ≤ 2 * M₂ := by
  intro h; have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hbd := NumericalAnalysis.neumannLaplacian2DApply_abs_le_of_contDiffOn_two N hN 1 zero_lt_one
    (fun q : ℝ × ℝ ↦ u ![x, y, q.1]) M₂ 0
    (fun _ _ ↦ by
      simpa only [vec3_update_2, vec3_2] using
        hbc1 ![x, y, 0] (vec3_mem_cubeDomain hx hy h0) 2 (Or.inl rfl))
    (fun _ _ ↦ by
      simpa only [vec3_update_2, vec3_2] using
        hbc1 ![x, y, 1] (vec3_mem_cubeDomain hx hy h1) 2 (Or.inr rfl))
    (fun _ _ ↦ by dsimp only; rw [← iteratedDerivWithin_one, iteratedDerivWithin_const]; simp)
    (fun _ _ ↦ by dsimp only; rw [← iteratedDerivWithin_one, iteratedDerivWithin_const]; simp)
    (fun _ _ ↦ by
      simpa only [vec3_update_2] using contDiffOn_slice_line hx2 (vec3_mem_cubeDomain hx hy h0) 2)
    (fun z _ ↦ (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ ↦ u ![x, y, z]) (Set.Icc 0 1)))
    (fun z hz _ _ ↦ by
      simpa only [vec3_update_2, vec3_2] using hM2 ![x, y, z] (vec3_mem_cubeDomain hx hy hz) 2)
    (fun _ _ _ _ ↦ by
      dsimp only; rw [iteratedDerivWithin_const, ite_eq_right (by decide), abs_zero])
    ℓ ⟨0, hN⟩
  dsimp only at hbd ⊢; linarith

/-- **Uniform $C^2$ stencil bound** for `vecLaplacian`: if `u` is `C^2` on `[0, 1]^3` with
homogeneous Neumann boundary condition `∂_n u = 0` and second normal derivatives bounded by `M₂`,
then `‖Δ_h (𝒫_h u)‖_∞ ≤ 12 * M₂`. -/
theorem gridLinfNorm_vecLaplacian_interpVec_le (N : ℕ) (hN : 0 < N) (M₂ : ℝ)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) →
      ∀ a : Fin 3, derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx2 : ∀ a : Fin 3, ContDiffOn ℝ 2 (fun x ↦ u x a) cubeDomain)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₂) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm (vecLaplacian N h (interpVec h u)) ≤ 12 * M₂ := by
  intro h
  have hM2_nn : 0 ≤ M₂ := le_trans (abs_nonneg _)
    (hM2 0 ((mem_cubeDomain_iff 0).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩) 0 0)
  rw [gridLinfNorm_le_iff (mul_nonneg (by norm_num) hM2_nn)]; rintro ⟨i, j, ℓ⟩
  have hcomp : ∀ a : Fin 3, |vecLaplacian N h (interpVec h u) (i, j, ℓ) a| ≤ 6 * M₂ := fun a ↦ by
    set xi := NumericalAnalysis.neumannCellCoord h i
    set yj := NumericalAnalysis.neumannCellCoord h j
    set zℓ := NumericalAnalysis.neumannCellCoord h ℓ
    have hcc : ∀ k : Fin N, NumericalAnalysis.neumannCellCoord h k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one k)
    have huxy_bd := slice_xy_lap_abs_le N hN (fun x ↦ u x a) (fun x hx k hxk ↦ hbc1 x hx k hxk a)
      (hx2 a) (fun x hx k ↦ hM2 x hx k a) (hcc ℓ) i j
    have huz_bd := slice_z_lap_abs_le N hN (fun x ↦ u x a) (fun x hx k hxk ↦ hbc1 x hx k hxk a)
      (hx2 a) (fun x hx k ↦ hM2 x hx k a) (hcc i) (hcc j) ℓ
    have hgrid1 : (fun q : Fin N × Fin N ↦ interpVec h u (q.1, q.2, ℓ) a) =
        fun q ↦ u ![NumericalAnalysis.neumannCellCoord h q.1,
          NumericalAnalysis.neumannCellCoord h q.2, zℓ] a := by
      ext q; simp [interpVec_apply, cellPoint_apply, zℓ]
    have hgrid2 : (fun q : Fin N × Fin N ↦ interpVec h u (i, j, q.1) a) =
        fun q ↦ u ![xi, yj, NumericalAnalysis.neumannCellCoord h q.1] a := by
      ext q; simp [interpVec_apply, cellPoint_apply, xi, yj]
    rw [vecLaplacian_eq_neumannLaplacian2DApply N hN, hgrid1, hgrid2]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 4 * M₂ + 2 * M₂ := add_le_add huxy_bd huz_bd
      _ = 6 * M₂ := by ring
  refine vecNorm_le_of_three_sq_le hcomp (mul_nonneg (by norm_num) hM2_nn) ?_
  nlinarith [sq_nonneg M₂]

end VecLaplacianConsistency

/-! ### 3. 3D `avgGradX/Y/Z` $\mathcal{O}(h^2)$ Consistency and Forward-Gradient $C^1$ Bound -/

section AvgGradAndFwdDiffConsistency

private lemma iteratedDerivWithin_Icc_zero_eq {k : ℕ} {f : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1) :
    iteratedDerivWithin k f (Set.Icc 0 z) 0 = iteratedDerivWithin k f (Set.Icc 0 1) 0 := by
  have h_ev : Set.Icc (0 : ℝ) z =ᶠ[nhds 0] Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.mono (isOpen_Iio.mem_nhds hz) fun _ (ht : _ < z) ↦
      ⟨fun h ↦ ⟨h.1, h.2.trans hz1⟩, fun h ↦ ⟨h.1, le_of_lt ht⟩⟩
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_congr_set h_ev k]

private lemma left_bdry_centered_diff_le {N : ℕ} (hN2 : 2 ≤ N) {M₃ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Icc 0 1)) (hf0 : derivWithin f (Set.Icc 0 1) 0 = 0)
    (hM3 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |iteratedDerivWithin 3 f (Set.Icc 0 1) s| ≤ M₃) :
    let h : ℝ := 1 / (N : ℝ)
    |(f (3 * h / 2) - f (h / 2)) / (2 * h) - derivWithin f (Set.Icc 0 1) (h / 2)| ≤ M₃ * h ^ 2 := by
  intro h; have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh1_le : h / 2 ≤ 1 := by dsimp [h]; rw [div_div, div_le_one (by positivity)]; linarith
  have hh3_le : 3 * h / 2 ≤ 1 := by
    dsimp [h]; rw [mul_one_div, div_div, div_le_one (by positivity)]; linarith
  have hI01_ud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hf_sub : ∀ {z : ℝ}, 0 < z → z ≤ 1 → Set.uIcc 0 z ⊆ Set.Icc 0 1 := fun hz hz1 ↦ by
    rw [Set.uIcc_of_le hz.le]; exact Set.Icc_subset_Icc le_rfl hz1
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (by positivity : (0 : ℝ) ≠ 3 * h / 2) (hf.mono (hf_sub (by positivity) hh3_le))
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (by positivity : (0 : ℝ) ≠ h / 2) (hf.mono (hf_sub (by positivity) hh1_le))
  have htay2 : ∀ {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1), taylorWithinEval f 2 (Set.uIcc 0 z) 0 z =
      f 0 + (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Icc 0 1) 0 * z ^ 2 := fun {z} hz hz1 ↦ by
    rw [Set.uIcc_of_le hz.le, taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [sub_zero, smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
      iteratedDerivWithin_Icc_zero_eq hz hz1, iteratedDerivWithin_zero, iteratedDerivWithin_one,
      hf0]; ring
  let g : ℝ → ℝ := derivWithin f (Set.Icc 0 1)
  have hg_cd : ContDiffOn ℝ 2 g (Set.Icc 0 1) := by
    have h3 := hf
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiffOn_succ_iff_derivWithin hI01_ud] at h3
    exact h3.2.2
  obtain ⟨ξ₃, hξ₃_mem, hξ₃⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    (by positivity : (0 : ℝ) ≠ h / 2) (hg_cd.mono (hf_sub (by positivity) hh1_le))
  have htay1 : taylorWithinEval g 1 (Set.uIcc 0 (h / 2)) 0 (h / 2) =
      iteratedDerivWithin 2 f (Set.Icc 0 1) 0 * (h / 2) := by
    rw [Set.uIcc_of_le (by positivity), taylor_within_apply, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [sub_zero, smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      pow_zero, pow_one, inv_one, mul_one, iteratedDerivWithin_Icc_zero_eq (by positivity) hh1_le,
      iteratedDerivWithin_zero, iteratedDerivWithin_one, g, hf0]
    rw [← iteratedDerivWithin_one (f := f) (s := Set.Icc 0 1), ← iteratedDerivWithin_succ]; ring
  have h3_uIoo : ∀ {z ξ : ℝ}, 0 < z → z ≤ 1 → ξ ∈ Set.uIoo 0 z →
      |iteratedDeriv 3 f ξ| ≤ M₃ := fun {z ξ} hz hz1 hξ ↦ by
    rw [Set.uIoo_of_le hz.le] at hξ
    have hξ_oo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξ.1, lt_of_lt_of_le hξ.2 hz1⟩
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI01_ud
      (hf.contDiffAt (Icc_mem_nhds hξ_oo.1 hξ_oo.2)) (Set.Ioo_subset_Icc_self hξ_oo)]
    exact hM3 ξ hξ_oo
  have hb1 := h3_uIoo (by positivity) hh3_le hξ₁_mem
  have hb2 := h3_uIoo (by positivity) hh1_le hξ₂_mem
  have hb3 : |iteratedDeriv 2 g ξ₃| ≤ M₃ := by
    rw [Set.uIoo_of_le (by positivity)] at hξ₃_mem
    have hξ₃_oo : ξ₃ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξ₃_mem.1, lt_of_lt_of_le hξ₃_mem.2 hh1_le⟩
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI01_ud
      (hg_cd.contDiffAt (Icc_mem_nhds hξ₃_oo.1 hξ₃_oo.2)) (Set.Ioo_subset_Icc_self hξ₃_oo),
      show iteratedDerivWithin 2 g (Set.Icc 0 1) ξ₃ = iteratedDerivWithin 3 f (Set.Icc 0 1) ξ₃ by
        simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero, g]]
    exact hM3 ξ₃ hξ₃_oo
  have herr : (f (3 * h / 2) - f (h / 2)) / (2 * h) - g (h / 2) =
      (27 * iteratedDeriv 3 f ξ₁ - iteratedDeriv 3 f ξ₂ - 12 * iteratedDeriv 2 g ξ₃) *
        h ^ 2 / 96 := by
    have hcomb : f (3 * h / 2) - f (h / 2) - 2 * h * g (h / 2) =
        (f (3 * h / 2) - taylorWithinEval f 2 (Set.uIcc 0 (3 * h / 2)) 0 (3 * h / 2)) -
        (f (h / 2) - taylorWithinEval f 2 (Set.uIcc 0 (h / 2)) 0 (h / 2)) -
        2 * h * (g (h / 2) - taylorWithinEval g 1 (Set.uIcc 0 (h / 2)) 0 (h / 2)) := by
      rw [htay2 (by positivity) hh3_le, htay2 (by positivity) hh1_le, htay1]; ring
    rw [hξ₁, hξ₂, hξ₃] at hcomb; simp only [sub_zero, Nat.factorial] at hcomb
    have hh_ne : h ≠ 0 := hh_pos.ne'
    rw [show (f (3 * h / 2) - f (h / 2)) / (2 * h) - g (h / 2) =
        (f (3 * h / 2) - f (h / 2) - 2 * h * g (h / 2)) / (2 * h) by field_simp, hcomb]
    field_simp; ring
  have hnum : |27 * iteratedDeriv 3 f ξ₁ - iteratedDeriv 3 f ξ₂ - 12 * iteratedDeriv 2 g ξ₃| ≤
      96 * M₃ := by
    have h1 := (abs_sub (27 * iteratedDeriv 3 f ξ₁ - iteratedDeriv 3 f ξ₂)
      (12 * iteratedDeriv 2 g ξ₃)).trans
      (add_le_add (abs_sub (27 * iteratedDeriv 3 f ξ₁) (iteratedDeriv 3 f ξ₂)) le_rfl)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27),
      abs_of_pos (by norm_num : (0 : ℝ) < 12)] at h1
    linarith [hb1, hb2, hb3, le_trans (abs_nonneg _) hb1]
  rw [herr, abs_div, abs_mul, abs_of_nonneg (sq_nonneg h),
    abs_of_pos (by norm_num : (0 : ℝ) < 96)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (sq_nonneg h))
    (by norm_num)).trans_eq (by ring)

private lemma interior_centered_diff_le {f : ℝ → ℝ} {x h M₃ : ℝ} (hh : 0 < h)
    (hx_lo : 0 < x - h) (hx_hi : x + h < 1) (hf : ContDiffOn ℝ 3 f (Set.Icc 0 1))
    (hM3 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |iteratedDerivWithin 3 f (Set.Icc 0 1) s| ≤ M₃) :
    |(f (x + h) - f (x - h)) / (2 * h) - derivWithin f (Set.Icc 0 1) x| ≤ (M₃ / 6) * h ^ 2 := by
  have hI01_ud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hfx : ContDiffAt ℝ 3 f x := hf.contDiffAt (Icc_mem_nhds hx_oo.1 hx_oo.2)
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (by linarith : x ≠ x + h) (hf.mono (by
      rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith)))
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (by linarith : x ≠ x - h) (hf.mono (by
      rw [Set.uIcc_of_ge (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith)))
  have htay : ∀ {y : ℝ}, x ≠ y → taylorWithinEval f 2 (Set.uIcc x y) x y =
      f x + iteratedDeriv 1 f x * (y - x) + (1 / 2 : ℝ) * iteratedDeriv 2 f x * (y - x) ^ 2 :=
    fun {y} hxy ↦ by
      have hid : ∀ k ≤ 2, iteratedDerivWithin k f (Set.uIcc x y) x = iteratedDeriv k f x :=
        fun k hk ↦ by
          rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
            iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hxy)
              (hfx.of_le (by exact_mod_cast Nat.le_succ_of_le hk)) Set.left_mem_uIcc]
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
        hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), iteratedDeriv_zero]; ring
  have h3_le : ∀ {ξ : ℝ}, ξ ∈ Set.Ioo (0 : ℝ) 1 → |iteratedDeriv 3 f ξ| ≤ M₃ := fun {ξ} hξ ↦ by
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI01_ud
      (hf.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)) (Set.Ioo_subset_Icc_self hξ)]
    exact hM3 ξ hξ
  have hb1 : |iteratedDeriv 3 f ξ₁| ≤ M₃ := h3_le (by
    rw [Set.uIoo_of_le (by linarith)] at hξ₁_mem
    exact ⟨by linarith [hξ₁_mem.1], by linarith [hξ₁_mem.2]⟩)
  have hb2 : |iteratedDeriv 3 f ξ₂| ≤ M₃ := h3_le (by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₂_mem
    exact ⟨by linarith [hξ₂_mem.1], by linarith [hξ₂_mem.2]⟩)
  have hd_eq : derivWithin f (Set.Icc 0 1) x = iteratedDeriv 1 f x := by
    rw [← iteratedDerivWithin_one, iteratedDerivWithin_eq_iteratedDeriv hI01_ud
      (hfx.of_le (by norm_num)) (Set.Ioo_subset_Icc_self hx_oo)]
  have herr : (f (x + h) - f (x - h)) / (2 * h) - derivWithin f (Set.Icc 0 1) x =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 2 / 12 := by
    have hcomb : f (x + h) - f (x - h) - 2 * h * derivWithin f (Set.Icc 0 1) x =
        (f (x + h) - taylorWithinEval f 2 (Set.uIcc x (x + h)) x (x + h)) -
        (f (x - h) - taylorWithinEval f 2 (Set.uIcc x (x - h)) x (x - h)) := by
      rw [htay (by linarith), htay (by linarith), hd_eq]; ring
    rw [hξ₁, hξ₂] at hcomb; simp only [add_sub_cancel_left, Nat.factorial] at hcomb
    rw [show (x - h) - x = -h by ring] at hcomb; have hh_ne : h ≠ 0 := hh.ne'
    rw [show (f (x + h) - f (x - h)) / (2 * h) - derivWithin f (Set.Icc 0 1) x =
        (f (x + h) - f (x - h) - 2 * h * derivWithin f (Set.Icc 0 1) x) / (2 * h) by field_simp,
      hcomb]; field_simp; ring
  rw [herr, abs_div, abs_mul, abs_of_nonneg (sq_nonneg h),
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hb1 hb2)) (sq_nonneg h)) (by norm_num)).trans_eq
    (by ring)

private lemma one_dim_centered_first_diff_error {N : ℕ} (hN : 0 < N) {M₂ M₃ : ℝ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Set.Icc 0 1))
    (hf0 : derivWithin f (Set.Icc 0 1) 0 = 0) (hf1 : derivWithin f (Set.Icc 0 1) 1 = 0)
    (hM2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin 2 f (Set.Icc 0 1) s| ≤ M₂)
    (hM3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin 3 f (Set.Icc 0 1) s| ≤ M₃)
    (i : Fin N) :
    let h : ℝ := 1 / (N : ℝ)
    let x : ℝ := NumericalAnalysis.neumannCellCoord h i
    let dR : ℝ := if hi : i.1 + 1 < N then
      (f (NumericalAnalysis.neumannCellCoord h ⟨i.1 + 1, hi⟩) - f x) / h else 0
    let dL : ℝ := if 0 < i.1 then
      (f x - f (NumericalAnalysis.neumannCellCoord h
        ⟨i.1 - 1, (Nat.sub_le _ 1).trans_lt i.isLt⟩)) / h else 0
    |(dR + dL) / 2 - derivWithin f (Set.Icc 0 1) x| ≤ (M₂ + M₃) * h ^ 2 := by
  intro h x dR dL
  have hM2_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM2 0 ⟨le_rfl, zero_le_one⟩)
  have hM3_nn : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM3 0 ⟨le_rfl, zero_le_one⟩)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hI01_ud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one i)
  by_cases hN1 : N = 1
  · subst hN1; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    have hdR : dR = 0 := dite_eq_right (by omega); have hdL : dL = 0 := ite_eq_right (by omega)
    have hx_eq : x = 1 / 2 := by simp [x, h]
    have hh_eq : h = 1 := by simp [h]
    rw [hdR, hdL, zero_add, zero_div, zero_sub, abs_neg, hh_eq, one_pow, mul_one, hx_eq]
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ by
        have hdw := (hf.differentiableOn_iteratedDerivWithin (m := 1)
          (by norm_num) hI01_ud s hs).hasDerivWithinAt
        rwa [← iteratedDerivWithin_succ, iteratedDerivWithin_one] at hdw)
      hM2 ⟨le_rfl, zero_le_one⟩ hx_cc
    simp only [Real.norm_eq_abs, hf0, sub_zero, hx_eq] at hmv
    linarith [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  · have hN2 : 2 ≤ N := by omega
    by_cases hi0 : 0 < i.1
    · by_cases hiN : i.1 + 1 < N
      · have hsum_R : NumericalAnalysis.neumannCellCoord h ⟨i.1 + 1, hiN⟩ = x + h := by
          simp only [x, NumericalAnalysis.neumannCellCoord_apply]; push_cast; ring
        have hsum_L : NumericalAnalysis.neumannCellCoord h
            ⟨i.1 - 1, (Nat.sub_le _ 1).trans_lt i.isLt⟩ = x - h := by
          simp only [x, NumericalAnalysis.neumannCellCoord_apply, Nat.cast_pred hi0]; ring
        have hdR : dR = (f (x + h) - f x) / h := by dsimp only [dR]; rw [dite_eq_left hiN, hsum_R]
        have hdL : dL = (f x - f (x - h)) / h := by dsimp only [dL]; rw [ite_eq_left hi0, hsum_L]
        rw [show (dR + dL) / 2 = (f (x + h) - f (x - h)) / (2 * h) by
          rw [hdR, hdL]; field_simp [hh_pos.ne']; ring]
        exact (interior_centered_diff_le hh_pos
          (by rw [← hsum_L]; exact (NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one _).1)
          (by rw [← hsum_R]; exact (NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one _).2)
          hf (fun s hs ↦ hM3 s (Set.Ioo_subset_Icc_self hs))).trans
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h))
      · have him : i.1 + 1 = N := by omega
        have hiN_eq : (i : ℝ) + 1 = (N : ℝ) := by exact_mod_cast him
        have h1x : 1 - x = h / 2 := by
          simp only [x, h, NumericalAnalysis.neumannCellCoord_apply]; field_simp; linarith
        have h1xm : 1 - NumericalAnalysis.neumannCellCoord h
            ⟨i.1 - 1, (Nat.sub_le _ 1).trans_lt i.isLt⟩ = 3 * h / 2 := by
          simp only [h, NumericalAnalysis.neumannCellCoord_apply, Nat.cast_pred hi0]
          field_simp; linarith
        let g : ℝ → ℝ := fun s ↦ f (1 - s)
        have hg_cd : ContDiffOn ℝ 3 g (Set.Icc 0 1) :=
          hf.comp (contDiff_const.sub contDiff_id).contDiffOn fun _ hs ↦
            ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            derivWithin g (Set.Icc 0 1) s = -derivWithin f (Set.Icc 0 1) (1 - s) := fun s hs ↦ by
          have hf_d := ((hf.differentiableOn (by norm_num)) (1 - s)
            ⟨by linarith [hs.2], by linarith [hs.1]⟩).hasDerivWithinAt
          have hcomp := hf_d.comp s ((hasDerivWithinAt_id s (Set.Icc 0 1)).neg.const_add 1)
            fun _ hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩
          rw [mul_neg_one] at hcomp; exact hcomp.derivWithin (hI01_ud s hs)
        have hg_M3 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
            |iteratedDerivWithin 3 g (Set.Icc 0 1) s| ≤ M₃ := fun s hs ↦ by
          have hs1 : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
          rw [iteratedDerivWithin_eq_iteratedDeriv hI01_ud
            (hg_cd.contDiffAt (Icc_mem_nhds hs.1 hs.2)) (Set.Ioo_subset_Icc_self hs),
            show g = fun z ↦ f (1 - z) from rfl, iteratedDeriv_comp_const_sub]
          simp only [show (-1 : ℝ) ^ 3 = -1 by norm_num, smul_eq_mul, neg_one_mul, abs_neg,
            ← iteratedDerivWithin_eq_iteratedDeriv hI01_ud
              (hf.contDiffAt (Icc_mem_nhds hs1.1 hs1.2)) (Set.Ioo_subset_Icc_self hs1)]
          exact hM3 (1 - s) (Set.Ioo_subset_Icc_self hs1)
        have hleft := left_bdry_centered_diff_le hN2 hg_cd
          (by rw [hg_deriv 0 ⟨le_rfl, zero_le_one⟩, sub_zero, hf1, neg_zero]) hg_M3
        have hdR : dR = 0 := dite_eq_right hiN
        have hdL : dL = -(g (3 * h / 2) - g (h / 2)) / h := by
          dsimp only [dL, g]; rw [ite_eq_left hi0, show x = 1 - h / 2 by linarith,
            show NumericalAnalysis.neumannCellCoord h
              ⟨i.1 - 1, (Nat.sub_le _ 1).trans_lt i.isLt⟩ = 1 - 3 * h / 2 by linarith]; ring
        have hfx_eq : derivWithin f (Set.Icc 0 1) x = -derivWithin g (Set.Icc 0 1) (h / 2) := by
          have := hg_deriv (1 - x) ⟨by linarith [hx_cc.2], by linarith [hx_cc.1]⟩
          rw [sub_sub_cancel, h1x] at this; linarith
        rw [show (dR + dL) / 2 - derivWithin f (Set.Icc 0 1) x =
            -((g (3 * h / 2) - g (h / 2)) / (2 * h) - derivWithin g (Set.Icc 0 1) (h / 2)) by
          rw [hdR, hdL, zero_add, hfx_eq]; ring, abs_neg]
        exact hleft.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h))
    · have hi_eq : i.1 = 0 := by omega
      have hiN : i.1 + 1 < N := by omega
      have hx_eq : x = h / 2 := by simp [x, hi_eq]; ring
      have hx1_eq : NumericalAnalysis.neumannCellCoord h ⟨i.1 + 1, hiN⟩ = 3 * h / 2 := by
        simp [hi_eq]; ring
      have hdR : dR = (f (3 * h / 2) - f (h / 2)) / h := by
        dsimp only [dR]; rw [dite_eq_left hiN, hx_eq, hx1_eq]
      have hdL : dL = 0 := ite_eq_right hi0
      rw [show (dR + dL) / 2 = (f (3 * h / 2) - f (h / 2)) / (2 * h) by
        rw [hdR, hdL, add_zero]; ring, hx_eq]
      exact (left_bdry_centered_diff_le hN2 hf hf0
        (fun s hs ↦ hM3 s (Set.Ioo_subset_Icc_self hs))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h))

private lemma slice_centered_diff_error {N : ℕ} (hN : 0 < N) {M₂ M₃ : ℝ}
    {u : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx3 : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun x ↦ u x a) cubeDomain)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₂)
    (hM3 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 3 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₃)
    (p : Fin N × Fin N × Fin N) (j : Fin 3) (i : Fin N) (a : Fin 3) (df : Fin N → ℝ)
    (hi_eq : cellPoint (1 / (N : ℝ)) p j = NumericalAnalysis.neumannCellCoord (1 / (N : ℝ)) i)
    (hdf : ∀ k : Fin N, df k = if hk : k.1 + 1 < N then
      (u (Function.update (cellPoint (1 / (N : ℝ)) p) j
        (NumericalAnalysis.neumannCellCoord (1 / (N : ℝ)) ⟨k.1 + 1, hk⟩)) a -
      u (Function.update (cellPoint (1 / (N : ℝ)) p) j
        (NumericalAnalysis.neumannCellCoord (1 / (N : ℝ)) k)) a) / (1 / (N : ℝ)) else 0) :
    let h : ℝ := 1 / (N : ℝ)
    |(df i + if 0 < i.1 then df ⟨i.1 - 1, (Nat.sub_le _ 1).trans_lt i.isLt⟩ else 0) / 2 -
      derivWithin (fun s ↦ u (Function.update (cellPoint h p) j s) a)
        (Set.Icc 0 1) (cellPoint h p j)| ≤ (M₂ + M₃) * h ^ 2 := by
  intro h; have hx := cellPoint_mem_cubeDomain p
  have h1d := one_dim_centered_first_diff_error hN (contDiffOn_slice_line (hx3 a) hx j)
    (by
      have hb0 := hbc1 (Function.update (cellPoint h p) j 0)
        (update_mem_cubeDomain hx j ⟨le_rfl, zero_le_one⟩) j (Or.inl (by simp)) a
      simpa only [Function.update_idem, Function.update_self] using hb0)
    (by
      have hb1 := hbc1 (Function.update (cellPoint h p) j 1)
        (update_mem_cubeDomain hx j ⟨zero_le_one, le_rfl⟩) j (Or.inr (by simp)) a
      simpa only [Function.update_idem, Function.update_self] using hb1)
    (fun s hs ↦ by
      have h2 := hM2 (Function.update (cellPoint h p) j s) (update_mem_cubeDomain hx j hs) j a
      simpa only [Function.update_idem, Function.update_self] using h2)
    (fun s hs ↦ by
      have h3 := hM3 (Function.update (cellPoint h p) j s) (update_mem_cubeDomain hx j hs) j a
      simpa only [Function.update_idem, Function.update_self] using h3) i
  dsimp only at h1d; rw [hi_eq, hdf i]
  by_cases hi : 0 < i.1
  · rw [ite_eq_left hi, hdf, dite_eq_left (by omega : i.1 - 1 + 1 < N),
      show (⟨i.1 - 1 + 1, by omega⟩ : Fin N) = i from Fin.ext (Nat.sub_add_cancel hi)]
    simpa only [ite_eq_left hi] using h1d
  · rw [ite_eq_right hi]; simpa only [ite_eq_right hi] using h1d

private lemma gridLinfNorm_avgGrad_sub_le {N : ℕ} (hN : 0 < N) {M₂ M₃ : ℝ}
    {g : GridVec N} {d : Fin N × Fin N × Fin N → Fin 3 → ℝ}
    (habs : ∀ p a, |g p a - d p a| ≤ (M₂ + M₃) * (1 / (N : ℝ)) ^ 2) :
    gridLinfNorm (g - d) ≤ 2 * (M₂ + M₃) * (1 / (N : ℝ)) ^ 2 := by
  have h0 : 0 ≤ (M₂ + M₃) * (1 / (N : ℝ)) ^ 2 :=
    le_trans (abs_nonneg _) (habs (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩) 0)
  rw [gridLinfNorm_le_iff (by linarith)]; intro p
  refine vecNorm_le_of_three_sq_le (fun a ↦ habs p a) (by linarith) ?_
  nlinarith [sq_nonneg ((M₂ + M₃) * (1 / (N : ℝ)) ^ 2)]

/-- Pointwise $\mathcal{O}(h^2)$ truncation error for `avgGradX` at cell `(p, a)`. -/
theorem avgGradX_interpVec_sub_abs_le (N : ℕ) (hN : 0 < N) (M₂ M₃ : ℝ)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx3 : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun x ↦ u x a) cubeDomain)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₂)
    (hM3 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 3 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₃)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    let h : ℝ := 1 / (N : ℝ)
    |avgGradX N h (interpVec h u) p a - derivWithin (fun s ↦
      u (Function.update (cellPoint h p) 0 s) a) (Set.Icc 0 1) (cellPoint h p 0)| ≤
      (M₂ + M₃) * h ^ 2 := by
  intro h; rw [avgGradX_apply, diffBwdAvgX_apply]
  exact slice_centered_diff_error hN hbc1 hx3 hM2 hM3 p 0 p.1 a
    (fun k ↦ vecFwdDiffX N h (interpVec h u) (k, p.2.1, p.2.2) a)
    (by rw [cellPoint_apply]; rfl) fun k ↦ by
      rw [vecFwdDiffX_apply]; dsimp only [h]
      simp only [interpVec_apply, cellPoint_apply, vec3_update_0]

/-- Pointwise $\mathcal{O}(h^2)$ truncation error for `avgGradY` at cell `(p, a)`. -/
theorem avgGradY_interpVec_sub_abs_le (N : ℕ) (hN : 0 < N) (M₂ M₃ : ℝ)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx3 : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun x ↦ u x a) cubeDomain)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₂)
    (hM3 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 3 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₃)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    let h : ℝ := 1 / (N : ℝ)
    |avgGradY N h (interpVec h u) p a - derivWithin (fun s ↦
      u (Function.update (cellPoint h p) 1 s) a) (Set.Icc 0 1) (cellPoint h p 1)| ≤
      (M₂ + M₃) * h ^ 2 := by
  intro h; rw [avgGradY_apply, diffBwdAvgY_apply]
  exact slice_centered_diff_error hN hbc1 hx3 hM2 hM3 p 1 p.2.1 a
    (fun k ↦ vecFwdDiffY N h (interpVec h u) (p.1, k, p.2.2) a)
    (by rw [cellPoint_apply]; rfl) fun k ↦ by
      rw [vecFwdDiffY_apply]; dsimp only [h]
      simp only [interpVec_apply, cellPoint_apply, vec3_update_1]

/-- Pointwise $\mathcal{O}(h^2)$ truncation error for `avgGradZ` at cell `(p, a)`. -/
theorem avgGradZ_interpVec_sub_abs_le (N : ℕ) (hN : 0 < N) (M₂ M₃ : ℝ)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx3 : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun x ↦ u x a) cubeDomain)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₂)
    (hM3 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 3 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₃)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    let h : ℝ := 1 / (N : ℝ)
    |avgGradZ N h (interpVec h u) p a - derivWithin (fun s ↦
      u (Function.update (cellPoint h p) 2 s) a) (Set.Icc 0 1) (cellPoint h p 2)| ≤
      (M₂ + M₃) * h ^ 2 := by
  intro h; rw [avgGradZ_apply, diffBwdAvgZ_apply]
  exact slice_centered_diff_error hN hbc1 hx3 hM2 hM3 p 2 p.2.2 a
    (fun k ↦ vecFwdDiffZ N h (interpVec h u) (p.1, p.2.1, k) a)
    (by rw [cellPoint_apply]; rfl) fun k ↦ by
      rw [vecFwdDiffZ_apply]; dsimp only [h]
      simp only [interpVec_apply, cellPoint_apply, vec3_update_2]

/-- Uniform $\ell^\infty$ $\mathcal{O}(h^2)$ consistency bound for `avgGradX`. -/
theorem avgGradX_interpVec_sub_le (N : ℕ) (hN : 0 < N) (M₂ M₃ : ℝ)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx3 : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun x ↦ u x a) cubeDomain)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₂)
    (hM3 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 3 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₃) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm (avgGradX N h (interpVec h u) - fun p a ↦ derivWithin
      (fun s ↦ u (Function.update (cellPoint h p) 0 s) a) (Set.Icc 0 1) (cellPoint h p 0)) ≤
      2 * (M₂ + M₃) * h ^ 2 :=
  gridLinfNorm_avgGrad_sub_le hN (avgGradX_interpVec_sub_abs_le N hN M₂ M₃ u hbc1 hx3 hM2 hM3)

/-- Uniform $\ell^\infty$ $\mathcal{O}(h^2)$ consistency bound for `avgGradY`. -/
theorem avgGradY_interpVec_sub_le (N : ℕ) (hN : 0 < N) (M₂ M₃ : ℝ)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx3 : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun x ↦ u x a) cubeDomain)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₂)
    (hM3 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 3 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₃) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm (avgGradY N h (interpVec h u) - fun p a ↦ derivWithin
      (fun s ↦ u (Function.update (cellPoint h p) 1 s) a) (Set.Icc 0 1) (cellPoint h p 1)) ≤
      2 * (M₂ + M₃) * h ^ 2 :=
  gridLinfNorm_avgGrad_sub_le hN (avgGradY_interpVec_sub_abs_le N hN M₂ M₃ u hbc1 hx3 hM2 hM3)

/-- Uniform $\ell^\infty$ $\mathcal{O}(h^2)$ consistency bound for `avgGradZ`. -/
theorem avgGradZ_interpVec_sub_le (N : ℕ) (hN : 0 < N) (M₂ M₃ : ℝ)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx3 : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun x ↦ u x a) cubeDomain)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₂)
    (hM3 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 3 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₃) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm (avgGradZ N h (interpVec h u) - fun p a ↦ derivWithin
      (fun s ↦ u (Function.update (cellPoint h p) 2 s) a) (Set.Icc 0 1) (cellPoint h p 2)) ≤
      2 * (M₂ + M₃) * h ^ 2 :=
  gridLinfNorm_avgGrad_sub_le hN (avgGradZ_interpVec_sub_abs_le N hN M₂ M₃ u hbc1 hx3 hM2 hM3)

private lemma one_dim_fwd_diff_abs_le {N : ℕ} (hN : 0 < N) {M₁ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hM1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |derivWithin f (Set.Icc 0 1) s| ≤ M₁) (i : Fin N) :
    let h : ℝ := 1 / (N : ℝ)
    |if hi : i.1 + 1 < N then
        (f (NumericalAnalysis.neumannCellCoord h ⟨i.1 + 1, hi⟩) -
          f (NumericalAnalysis.neumannCellCoord h i)) / h else 0| ≤ M₁ := by
  intro h; have hM1_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM1 0 ⟨le_rfl, zero_le_one⟩)
  by_cases hi : i.1 + 1 < N
  · rw [dite_eq_left hi]; have hh_pos : 0 < h := by dsimp [h]; positivity
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ ((hf.differentiableOn (by norm_num)) s hs).hasDerivWithinAt) hM1
      (Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one i))
      (Set.Ioo_subset_Icc_self
        (NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one ⟨i.1 + 1, hi⟩))
    have hsub : NumericalAnalysis.neumannCellCoord h ⟨i.1 + 1, hi⟩ -
        NumericalAnalysis.neumannCellCoord h i = h := by
      simp only [NumericalAnalysis.neumannCellCoord_apply]; push_cast; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hsub, abs_of_pos hh_pos] at hmv
    rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]; exact hmv
  · rw [dite_eq_right hi, abs_zero]; exact hM1_nn

/-- **Uniform $C^1$ discrete forward-gradient $\ell^\infty$ bound**:
if `u` is `C^1` on `[0, 1]^3` with partial derivatives bounded by `M₁`, then
`‖∇_h (𝒫_h u)‖_∞ ≤ 3 * M₁`. -/
theorem gridGradLinfNorm_interpVec_le (N : ℕ) (hN : 0 < N) (M₁ : ℝ)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hx1 : ∀ a : Fin 3, ContDiffOn ℝ 1 (fun x ↦ u x a) cubeDomain)
    (hM1 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₁) :
    let h : ℝ := 1 / (N : ℝ)
    gridGradLinfNorm N h (interpVec h u) ≤ 3 * M₁ := by
  intro h
  have hM1_nn : 0 ≤ M₁ := le_trans (abs_nonneg _)
    (hM1 0 ((mem_cubeDomain_iff 0).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩) 0 0)
  rw [gridGradLinfNorm_apply, NumericalAnalysis.gridLinftyNorm_le_iff (by positivity)]
  intro p; rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 3 * M₁)]
  refine Real.sqrt_le_sqrt ?_
  have hslice : ∀ j a : Fin 3,
      ContDiffOn ℝ 1 (fun s ↦ u (Function.update (cellPoint h p) j s) a) (Set.Icc 0 1) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, |derivWithin
        (fun t ↦ u (Function.update (cellPoint h p) j t) a) (Set.Icc 0 1) s| ≤ M₁ :=
    fun j a ↦ ⟨contDiffOn_slice_line (hx1 a) (cellPoint_mem_cubeDomain p) j, fun s hs ↦ by
      simpa only [Function.update_idem, Function.update_self] using
        hM1 (Function.update (cellPoint h p) j s)
          (update_mem_cubeDomain (cellPoint_mem_cubeDomain p) j hs) j a⟩
  have hx_bd : ∀ a : Fin 3, |vecFwdDiffX N h (interpVec h u) p a| ≤ M₁ := fun a ↦ by
    rw [vecFwdDiffX_apply]; simpa only [interpVec_apply, cellPoint_apply, vec3_update_0] using
      one_dim_fwd_diff_abs_le hN (hslice 0 a).1 (hslice 0 a).2 p.1
  have hy_bd : ∀ a : Fin 3, |vecFwdDiffY N h (interpVec h u) p a| ≤ M₁ := fun a ↦ by
    rw [vecFwdDiffY_apply]; simpa only [interpVec_apply, cellPoint_apply, vec3_update_1] using
      one_dim_fwd_diff_abs_le hN (hslice 1 a).1 (hslice 1 a).2 p.2.1
  have hz_bd : ∀ a : Fin 3, |vecFwdDiffZ N h (interpVec h u) p a| ≤ M₁ := fun a ↦ by
    rw [vecFwdDiffZ_apply]; simpa only [interpVec_apply, cellPoint_apply, vec3_update_2] using
      one_dim_fwd_diff_abs_le hN (hslice 2 a).1 (hslice 2 a).2 p.2.2
  have hsq : ∀ {v : Fin 3 → ℝ}, (∀ a : Fin 3, |v a| ≤ M₁) → vecSqNorm v ≤ 3 * M₁ ^ 2 :=
    fun {v} hv ↦ by
      rw [vecSqNorm_eq_sum]; have h3 : ∀ a : Fin 3, v a ^ 2 ≤ M₁ ^ 2 := fun a ↦ by
        rw [← sq_abs (v a)]; exact sq_le_sq' (by linarith [abs_nonneg (v a), hv a]) (hv a)
      linarith [h3 0, h3 1, h3 2]
  rw [vecGradSq_apply]; linarith [hsq hx_bd, hsq hy_bd, hsq hz_bd]

end AvgGradAndFwdDiffConsistency

end Papers.arxiv_2111_07537
