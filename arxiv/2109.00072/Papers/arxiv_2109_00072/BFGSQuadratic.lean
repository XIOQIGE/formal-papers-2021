module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Peng, Gianpiero Canessa, David Ek,
   Anders Forsgren, "Quasi-Newton methods for minimizing a quadratic function subject to
   uncertainty", arXiv:2109.00072, https://arxiv.org/abs/2109.00072, DOI:
   https://doi.org/10.1007/s10589-025-00661-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Papers.arxiv_2109_00072.ConjugateGradient

/-!
# BFGS Quasi-Newton Matrices and $n$-Step Quadratic Hessian Recovery

Formalization of the first half of Section 2 (`\label{sec-Bk}`, lines 306--365) of Shen Peng,
Gianpiero Canessa, David Ek, and Anders Forsgren, *Quasi-Newton methods for minimizing a quadratic
function subject to uncertainty* (`arXiv:2109.00072`), under standard Lean axioms.

## Main declarations

- **Krylov bases & dimension**: `krylovTrajectory_linearIndependent_grad`,
  `krylovTrajectory_linearIndependent_dir`, `finrank_krylovSubspace_eq_succ`,
  `krylovTrajectory_span_eq_top`, `krylovTrajectory_span_eq_top_of_card`.
- **BFGS updates (`(2.1)`--`(2.3)`)**: `bfgsStepMatrix`, `bfgsFullMatrix`, `bfgsQuadMatrix`,
  `isSymm_bfgsStepMatrix`, `bfgsStepMatrix_eq_bfgsUpdate`,
  `smul_toEuclideanLin_bfgsStepMatrix`, `posDef_bfgsStepMatrix`,
  `bfgsFullMatrix_eq_bfgsQuadMatrix`, `toEuclideanLin_bfgsQuadMatrix_past`,
  `toEuclideanLin_bfgsQuadMatrix_curr`.
- **$n$-step Hessian recovery (`(2.4)`)**: `directionColMatrix`,
  `directionColMatrix_transpose_mul_mul`, `hessian_eq_directionColMatrix_mul`,
  `one_sub_sum_outerProd_grad_eq_zero`, `sum_outerProd_hessianDir_eq_hessian`,
  `bfgsQuadMatrix_card_eq_hessian`.
- **Concrete BFGS trajectory equivalence with Conjugate Gradients**: `bfgsState`,
  `bfgsState_posDef`, `bfgsState_fst_eq_cgState`, `bfgsState_dir_eq_cgState`,
  `bfgsState_card_hessian_eq`, `exists_le_card_bfgsState_quadraticGrad_eq_zero`.

## Source correspondence

Anchored to `sqn.tex`, Section 2:
- Orthogonal gradient and conjugate direction spanning (`lines 105–107`, `339–341`):
  `krylovTrajectory_linearIndependent_grad`, `krylovTrajectory_linearIndependent_dir`,
  `finrank_krylovSubspace_eq_succ`, `krylovTrajectory_span_eq_top`.
- BFGS recursion `\label{eqn-BFGS}` (`(2.1)`), expansion `\label{eqn-BFGSfull}` (`(2.2)`), and
  quadratic exact-linesearch expansion `\label{eqn-BFGSfullquadratic}` (`(2.3)`):
  `bfgsStepMatrix`, `bfgsFullMatrix`, `bfgsQuadMatrix`, `bfgsStepMatrix_eq_bfgsUpdate`,
  `bfgsFullMatrix_eq_bfgsQuadMatrix`.
- $n$-step Hessian recovery `\label{eqn-H}` (`(2.4)`, `lines 339–365`):
  `directionColMatrix`, `directionColMatrix_transpose_mul_mul`,
  `hessian_eq_directionColMatrix_mul`, `one_sub_sum_outerProd_grad_eq_zero`,
  `sum_outerProd_hessianDir_eq_hessian`, `bfgsQuadMatrix_card_eq_hessian`,
  `bfgsState_card_hessian_eq`.

## Formalization Notes

1. In `(2.2)` (`\label{eqn-BFGSfull}`, `sqn.tex` line 326), the denominator prints $\alpha_l$
   instead of $\alpha_i$; `bfgsFullMatrix` uses $\alpha_i$.
2. In `(2.4)` (`\label{eqn-H}`, `sqn.tex` line 341), nonsingularity of $P_n$ and $B_n = H$ hold
   under $H > 0$ and non-termination $g_m \ne 0$ for all $m < n$, formalized explicitly in
   `hessian_eq_directionColMatrix_mul` and `bfgsState_card_hessian_eq`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open Optimization

namespace Papers.arxiv_2109_00072

section Helpers

private lemma inner_euclid_eq_dot {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma inner_lin_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℝ ι) : ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [inner_euclid_eq_dot]; rfl

private lemma inner_lin_left {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪H.toEuclideanLin u, v⟫_ℝ = ⟪u, H.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    (Matrix.isHermitian_iff_isSymm.mpr hH).eq]

private lemma inner_lin_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}
    (hH : H.PosDef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) : 0 < ⟪v, H.toEuclideanLin v⟫_ℝ := by
  rw [inner_lin_eq_dot]
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))

private lemma inv_lin_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (v : EuclideanSpace ℝ ι) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply],
    by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]⟩

private lemma lin_eq_neg_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) (g p : EuclideanSpace ℝ ι) :
    B.toEuclideanLin p = -g ↔ p = -B⁻¹.toEuclideanLin g :=
  ⟨fun hp ↦ by have h := congrArg B⁻¹.toEuclideanLin hp; rwa [(inv_lin_apply hB.isUnit p).1,
      map_neg] at h,
    fun h ↦ by rw [h, map_neg, (inv_lin_apply hB.isUnit g).2]⟩

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin]

private lemma inner_orthog_span_of_mem {ι : Type*} [Fintype ι] {g : ℕ → EuclideanSpace ℝ ι}
    {k : ℕ} {v : EuclideanSpace ℝ ι} (hv : v ∈ Submodule.span ℝ (g '' {r | r ≤ k}))
    {z : EuclideanSpace ℝ ι} (hz : ∀ r ≤ k, ⟪g r, z⟫_ℝ = 0) : ⟪v, z⟫_ℝ = 0 := by
  induction hv using Submodule.span_induction with
  | mem _ hru => rcases hru with ⟨r, hr, rfl⟩; exact hz r hr
  | zero => exact inner_zero_left z
  | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
  | smul a u _ hu => rw [inner_smul_left, RCLike.conj_to_real, hu, mul_zero]

private lemma sum_outerProd_grad_krylov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ} {p : EuclideanSpace ℝ ι} (hp : IsKrylovCorrectDir g k p)
    (hg_nz : ∀ i ≤ k, g i ≠ 0) (hg_orth : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → ⟪g i, g j⟫_ℝ = 0) :
    (∑ i ∈ Finset.range k, ((1 / ‖g i‖ ^ 2) • outerProd (g i) (g i)).toEuclideanLin p) =
      p + g k := by
  have hp_exp : p = (∑ i ∈ Finset.range k, (-‖g k‖ ^ 2 / ‖g i‖ ^ 2) • g i) - g k := by
    rw [(isKrylovCorrectDir_iff_eq_exactKrylovDir hg_nz hg_orth).mp hp, exactKrylovDir_def,
      Finset.sum_range_succ, smul_add, Finset.smul_sum, show (-‖g k‖ ^ 2) •
        ((1 / ‖g k‖ ^ 2) • g k) = -g k from by rw [smul_smul, neg_mul,
          mul_one_div_cancel (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hg_nz k le_rfl))), neg_one_smul],
      sub_eq_add_neg]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_one_div]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_outerProd_apply,
      hp.2 i (Finset.mem_range.mp hi).le, smul_smul, show 1 / ‖g i‖ ^ 2 * -‖g k‖ ^ 2 =
        -‖g k‖ ^ 2 / ‖g i‖ ^ 2 by ring], hp_exp]; abel

private lemma sum_outerProd_eq_lin_of_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w z : ℕ → EuclideanSpace ℝ ι) (T : Matrix ι ι ℝ)
    (hspan : Submodule.span ℝ (Set.range (fun j : Fin (Fintype.card ι) ↦ w j.1)) = ⊤)
    (hne : ∀ j < Fintype.card ι, ⟪w j, z j⟫_ℝ ≠ 0)
    (horth : ∀ i < Fintype.card ι, ∀ j < Fintype.card ι, i ≠ j → ⟪w i, z j⟫_ℝ = 0)
    (hTz : ∀ j < Fintype.card ι, T.toEuclideanLin (w j) = z j) :
    ∑ i ∈ Finset.range (Fintype.card ι), (1 / ⟪w i, z i⟫_ℝ) • outerProd (z i) (z i) = T := by
  set M := ∑ i ∈ Finset.range (Fintype.card ι), (1 / ⟪w i, z i⟫_ℝ) • outerProd (z i) (z i)
  apply Matrix.toEuclideanLin.injective; ext1 v
  refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ ?_) (by simp)
    (fun u r _ _ hu hr ↦ by simp only [map_add, hu, hr])
    (fun a u _ hu ↦ by simp only [map_smul, hu])
    (show v ∈ Submodule.span ℝ (Set.range (fun j : Fin (Fintype.card ι) ↦ w j.1)) from by
      rw [hspan]; exact Submodule.mem_top)
  rw [← hj, hTz j.1 j.2]; dsimp only [M]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j.1]
  · have hcomm : ⟪z j.1, w j.1⟫_ℝ = ⟪w j.1, z j.1⟫_ℝ := real_inner_comm _ _
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_outerProd_apply, hcomm,
      smul_smul, one_div, inv_mul_cancel₀ (hne j.1 j.2), one_smul]
  · intro i hi hij
    have h0 : ⟪z i, w j.1⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact horth j.1 j.2 i (Finset.mem_range.mp hi) hij.symm
    simp [map_smul, toEuclideanLin_outerProd_apply, h0]
  · exact fun hj_not ↦ absurd (Finset.mem_range.mpr j.2) hj_not

/-- One-step Conjugate Gradient trajectory invariants prior to termination (`g_m ≠ 0`). -/
theorem cgState_step_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι) {m : ℕ}
    (hg_le : ∀ j ≤ m, quadraticGrad H c (cgState H c x₀ j).1 ≠ 0) :
    let x_cg := fun i ↦ (cgState H c x₀ i).1; let p_cg := fun i ↦ (cgState H c x₀ i).2
    let g_cg := fun i ↦ quadraticGrad H c (x_cg i)
    p_cg m ≠ 0 ∧ 0 < quadraticExactStep H (g_cg m) (p_cg m) ∧
      ⟪g_cg m, p_cg m⟫_ℝ = -‖g_cg m‖ ^ 2 ∧ ⟪g_cg m, p_cg m⟫_ℝ < 0 ∧
      ⟪g_cg (m + 1), p_cg m⟫_ℝ = 0 := by
  intro x_cg p_cg g_cg
  have hcorr_le : ∀ j ≤ m, IsKrylovCorrectDir g_cg j (p_cg j) :=
    fun j hj ↦ isKrylovCorrectDir_cgState hH c x₀ fun r hr ↦ hg_le r (hr.trans hj)
  obtain ⟨hpos_m, -, -, -, -, -⟩ :=
    krylovCorrectDir_trajectory hH c 0 (fun _ _ ↦ rfl) hg_le hcorr_le
  have hpm_ne := (hpos_m m le_rfl).1; have hgm_pm_eq := (hcorr_le m le_rfl).2 m le_rfl
  refine ⟨hpm_ne, (hpos_m m le_rfl).2, hgm_pm_eq,
    by rw [hgm_pm_eq]; exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hg_le m le_rfl))),
    (inner_quadraticGrad_add_smul_eq_zero_iff hH c (x_cg m) hpm_ne).mpr rfl⟩

/-- Inductive exact-arithmetic trajectory equivalence between any quasi-Newton update `stepB`
reproducing `cgState` directions and `cgState` itself. -/
theorem qn_traj_succ_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι)
    (stepB : Matrix ι ι ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →
      ℝ → Matrix ι ι ℝ)
    (traj : ℕ → EuclideanSpace ℝ ι × Matrix ι ι ℝ × EuclideanSpace ℝ ι)
    (h0 : traj 0 = (x₀, 1, -quadraticGrad H c x₀))
    (hstep : ∀ k : ℕ, let st := traj k; let g_k := quadraticGrad H c st.1
      let α_k := quadraticExactStep H g_k st.2.2; let x_next := st.1 + α_k • st.2.2
      let g_next := quadraticGrad H c x_next; let B_next := stepB st.2.1 g_k g_next st.2.2 α_k
      traj (k + 1) = (x_next, B_next, -B_next⁻¹.toEuclideanLin g_next))
    (Inv : ℕ → Matrix ι ι ℝ → Prop) (hInv0 : Inv 0 1)
    (hstep_pd : ∀ (B : Matrix ι ι ℝ) (m : ℕ),
      (∀ j ≤ m, quadraticGrad H c (cgState H c x₀ j).1 ≠ 0) → B.PosDef →
      B.toEuclideanLin (cgState H c x₀ m).2 = -quadraticGrad H c (cgState H c x₀ m).1 → Inv m B →
      let g_m := quadraticGrad H c (cgState H c x₀ m).1; let p_m := (cgState H c x₀ m).2
      let B1 := stepB B g_m (quadraticGrad H c (cgState H c x₀ (m + 1)).1) p_m
        (quadraticExactStep H g_m p_m)
      B1.PosDef ∧ Inv (m + 1) B1 ∧ (quadraticGrad H c (cgState H c x₀ (m + 1)).1 ≠ 0 →
        B1.toEuclideanLin (cgState H c x₀ (m + 1)).2 =
          -quadraticGrad H c (cgState H c x₀ (m + 1)).1)) :
    (∀ k : ℕ, (∀ m < k, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0) →
      (traj k).2.1.PosDef ∧ Inv k (traj k).2.1 ∧
      (traj k).2.1.toEuclideanLin (cgState H c x₀ k).2 = -quadraticGrad H c (cgState H c x₀ k).1 ∧
      ∀ j ≤ k, (traj j).1 = (cgState H c x₀ j).1 ∧ (traj j).2.2 = (cgState H c x₀ j).2) ∧
    (∀ k : ℕ, (∀ m < k, quadraticGrad H c (traj m).1 ≠ 0) →
      (traj k).2.1.PosDef ∧ Inv k (traj k).2.1 ∧
      (∀ j ≤ k, (traj j).1 = (cgState H c x₀ j).1 ∧ (traj j).2.2 = (cgState H c x₀ j).2) ∧
      (∀ m < k, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0)) := by
  have hmain : ∀ k : ℕ, (∀ m < k, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0) →
      (traj k).2.1.PosDef ∧ Inv k (traj k).2.1 ∧
      (traj k).2.1.toEuclideanLin (cgState H c x₀ k).2 = -quadraticGrad H c (cgState H c x₀ k).1 ∧
      ∀ j ≤ k, (traj j).1 = (cgState H c x₀ j).1 ∧ (traj j).2.2 = (cgState H c x₀ j).2 := by
    intro k; induction k with
    | zero => intro _; exact ⟨by rw [h0]; exact Matrix.PosDef.one, by rw [h0]; exact hInv0,
        by rw [h0, cgState_zero, toEuclideanLin_one_apply],
        fun j hj ↦ by rw [Nat.eq_zero_of_le_zero hj, h0, cgState_zero]; exact ⟨rfl, rfl⟩⟩
    | succ m ih =>
      intro hg; let x_cg := fun i ↦ (cgState H c x₀ i).1; let p_cg := fun i ↦ (cgState H c x₀ i).2
      let g_cg := fun i ↦ quadraticGrad H c (x_cg i)
      obtain ⟨hBm_pd, hBm_inv, hBm_p, h_ih⟩ := ih fun j hj ↦ hg j (Nat.lt_succ_of_le hj.le)
      have hxm := (h_ih m le_rfl).1; have hpm := (h_ih m le_rfl).2; have hm1 := hstep m
      have hxm1 : (traj (m + 1)).1 = x_cg (m + 1) := by rw [hm1]; dsimp; rw [hxm, hpm]; rfl
      have hBm1 : (traj (m + 1)).2.1 = stepB (traj m).2.1 (g_cg m) (g_cg (m + 1)) (p_cg m)
          (quadraticExactStep H (g_cg m) (p_cg m)) := by rw [hm1]; dsimp; rw [hxm, hpm]; rfl
      obtain ⟨hpd1, hinv1, hnz1⟩ := hstep_pd (traj m).2.1 m
        (fun j hj ↦ hg j (Nat.lt_succ_of_le hj)) hBm_pd hBm_p hBm_inv
      rw [← hBm1] at hpd1 hinv1 hnz1
      have hp0 : g_cg (m + 1) = 0 → p_cg (m + 1) = 0 := fun h0 ↦ by
        change (cgState H c x₀ (m + 1)).2 = 0; rw [cgState_snd_succ]
        change cgNextDir (g_cg m) (g_cg (m + 1)) (p_cg m) = 0; rw [h0, cgNextDir_zero_curr]
      have hpm1 : (traj (m + 1)).2.2 = p_cg (m + 1) := by
        rw [show (traj (m + 1)).2.2 = -((traj (m + 1)).2.1)⁻¹.toEuclideanLin (g_cg (m + 1)) from by
          rw [hm1]; dsimp; rw [hxm, hpm]; rfl]
        by_cases hgm1 : g_cg (m + 1) = 0
        · rw [hp0 hgm1, hgm1, map_zero, neg_zero]
        · exact ((lin_eq_neg_iff hpd1 (g_cg (m + 1)) (p_cg (m + 1))).mp (hnz1 hgm1)).symm
      have hBp1 : (traj (m + 1)).2.1.toEuclideanLin (p_cg (m + 1)) = -g_cg (m + 1) := by
        by_cases hgm1 : g_cg (m + 1) = 0; · rw [hp0 hgm1, map_zero, hgm1, neg_zero]
        · exact hnz1 hgm1
      exact ⟨hpd1, hinv1, hBp1, fun j hj ↦ (Nat.of_le_succ hj).elim (h_ih j) (· ▸ ⟨hxm1, hpm1⟩)⟩
  have hcg : ∀ k : ℕ, (∀ m < k, quadraticGrad H c (traj m).1 ≠ 0) →
      ∀ m < k, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ r ih =>
      intro h m hm; rw [← (hmain r (ih fun j hj ↦ h j (Nat.lt_succ_of_le hj.le))).2.2.2
        m (Nat.lt_succ_iff.mp hm) |>.1]; exact h m hm
  exact ⟨hmain, fun k hk ↦ let h1 := hmain k (hcg k hk); ⟨h1.1, h1.2.1, h1.2.2.2, hcg k hk⟩⟩

end Helpers

/-! ### Orthogonal Gradients, $H$-Conjugate Directions, and Krylov Subspace Dimension -/

section KrylovIndependence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma range_fin_succ_eq_image_le {E : Type*} (f : ℕ → E) (k : ℕ) :
    Set.range (fun j : Fin (k + 1) ↦ f j) = f '' {i | i ≤ k} := by
  ext v; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, Nat.lt_succ_iff.mp j.2, hj⟩,
    fun ⟨i, hi, hi'⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, hi'⟩⟩

/-- Along an exact-linesearch Krylov-correct trajectory up to step `k`, the gradients
`g 0, ..., g k` are pairwise orthogonal and linearly independent over `ℝ`. -/
theorem krylovTrajectory_linearIndependent_grad {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hx : ∀ j ≤ k, x (j + 1) = x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j ≤ k, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j ≤ k, IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    let g : ℕ → EuclideanSpace ℝ ι := fun j ↦ quadraticGrad H c (x j)
    (∀ i j : Fin (k + 1), i ≠ j → ⟪g i, g j⟫_ℝ = 0) ∧
      LinearIndependent ℝ (fun j : Fin (k + 1) ↦ g j) := by
  intro g; obtain ⟨-, hg_orth, -, -, -, -⟩ := krylovCorrectDir_trajectory hH c 0 hx hg_nz hp_corr
  have hpair : ∀ i j : Fin (k + 1), i ≠ j → ⟪g i, g j⟫_ℝ = 0 := fun i j hij ↦
    hg_orth i (Nat.le_succ_of_le (Nat.lt_succ_iff.mp i.2))
      j (Nat.le_succ_of_le (Nat.lt_succ_iff.mp j.2)) (Fin.val_ne_of_ne hij)
  exact ⟨hpair, linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun i ↦ hg_nz i (Nat.lt_succ_iff.mp i.2)) hpair⟩

/-- Along an exact-linesearch Krylov-correct trajectory up to step `k`, the search directions
`p 0, ..., p k` are mutually $H$-conjugate and linearly independent over `ℝ`. -/
theorem krylovTrajectory_linearIndependent_dir {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hx : ∀ j ≤ k, x (j + 1) = x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j ≤ k, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j ≤ k, IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    (∀ i j : Fin (k + 1), i ≠ j → ⟪p i, H.toEuclideanLin (p j)⟫_ℝ = 0) ∧
      LinearIndependent ℝ (fun j : Fin (k + 1) ↦ p j) := by
  obtain ⟨hpos, -, -, -, hconj, -⟩ := krylovCorrectDir_trajectory hH c 0 hx hg_nz hp_corr
  have hpair : ∀ i j : Fin (k + 1), i ≠ j → ⟪p i, H.toEuclideanLin (p j)⟫_ℝ = 0 := fun i j hij ↦
    hconj i (Nat.lt_succ_iff.mp i.2) j (Nat.lt_succ_iff.mp j.2) (Fin.val_ne_of_ne hij)
  refine ⟨hpair, Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_⟩
  have h0 : ⟪p i, H.toEuclideanLin (∑ j : Fin (k + 1), a j • p j)⟫_ℝ = 0 := by
    rw [ha, map_zero, inner_zero_right]
  rw [map_sum, inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [map_smul, inner_smul_right, hpair i j hji.symm, mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), map_smul, inner_smul_right, mul_eq_zero] at h0
  exact h0.resolve_right (inner_lin_pos hH (hpos i (Nat.lt_succ_iff.mp i.2)).1).ne'

/-- Along an exact-linesearch Krylov-correct trajectory up to step `k`, the Krylov subspace
$\mathcal{K}_{k+1}(H, g_0)$ has dimension `k + 1`. -/
theorem finrank_krylovSubspace_eq_succ {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hx : ∀ j ≤ k, x (j + 1) = x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j ≤ k, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j ≤ k, IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    Module.finrank ℝ
        (Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c (x 0)) (k + 1)) =
      k + 1 := by
  let g : ℕ → EuclideanSpace ℝ ι := fun j ↦ quadraticGrad H c (x j)
  obtain ⟨-, -, hspan_g, -, -, -⟩ := krylovCorrectDir_trajectory hH c 0 hx hg_nz hp_corr
  have hli := (krylovTrajectory_linearIndependent_grad hH c hx hg_nz hp_corr).2
  rw [show Module.End.krylovSubspace H.toEuclideanLin (g 0) (k + 1) =
      Submodule.span ℝ (Set.range (fun j : Fin (k + 1) ↦ g j)) from by
    rw [range_fin_succ_eq_image_le, hspan_g k le_rfl], finrank_span_eq_card hli, Fintype.card_fin]

/-- When an exact-linesearch Krylov-correct trajectory reaches `k + 1 = Fintype.card ι` with
nonzero gradients up to `k`, both `{g 0, ..., g k}` and `{p 0, ..., p k}` span `⊤`. -/
theorem krylovTrajectory_span_eq_top {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hk : k + 1 = Fintype.card ι)
    (hx : ∀ j ≤ k, x (j + 1) = x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j ≤ k, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j ≤ k, IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    let g : ℕ → EuclideanSpace ℝ ι := fun j ↦ quadraticGrad H c (x j)
    Submodule.span ℝ (Set.range (fun j : Fin (k + 1) ↦ g j)) = ⊤ ∧
      Submodule.span ℝ (Set.range (fun j : Fin (k + 1) ↦ p j)) = ⊤ := by
  intro g; obtain ⟨-, -, hspan_g, hspan_p, -, -⟩ :=
    krylovCorrectDir_trajectory hH c 0 hx hg_nz hp_corr
  have hK_top : Module.End.krylovSubspace H.toEuclideanLin (g 0) (k + 1) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_krylovSubspace_eq_succ hH c hx hg_nz hp_corr, hk, finrank_euclideanSpace])
  dsimp only at hspan_g hspan_p
  exact ⟨by rw [range_fin_succ_eq_image_le, hspan_g k le_rfl, hK_top],
    by rw [range_fin_succ_eq_image_le, hspan_p k le_rfl, hK_top]⟩

/-- Full-space spanning theorem for exact-linesearch Krylov-correct trajectories indexed directly by
`Fin (Fintype.card ι)` whenever `g m ≠ 0` for all `m < Fintype.card ι`. -/
theorem krylovTrajectory_span_eq_top_of_card {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ j < Fintype.card ι, x (j + 1) =
      x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j < Fintype.card ι, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j < Fintype.card ι,
      IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    let g : ℕ → EuclideanSpace ℝ ι := fun j ↦ quadraticGrad H c (x j)
    Submodule.span ℝ (Set.range (fun j : Fin (Fintype.card ι) ↦ g j)) = ⊤ ∧
      Submodule.span ℝ (Set.range (fun j : Fin (Fintype.card ι) ↦ p j)) = ⊤ := by
  intro g; cases hn : Fintype.card ι with
  | zero => have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn; exact ⟨Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  | succ k =>
    have hk : ∀ j ≤ k, j < Fintype.card ι := fun j hj ↦ by omega
    simpa only [hn] using krylovTrajectory_span_eq_top hH c hn.symm
      (fun j hj ↦ hx j (hk j hj)) (fun j hj ↦ hg_nz j (hk j hj)) (fun j hj ↦ hp_corr j (hk j hj))

end KrylovIndependence

/-! ### BFGS Recursion, Full Expansion, Quadratic Form, and Hessian Recovery -/

section BFGSRecursion

variable {ι : Type*}

/-- One-step BFGS matrix update (`\label{eqn-BFGS}`, `(2.1)`). -/
noncomputable def bfgsStepMatrix [Fintype ι] (B : Matrix ι ι ℝ)
    (g_prev g_curr p_prev : EuclideanSpace ℝ ι) (α_prev : ℝ) : Matrix ι ι ℝ :=
  B + (1 / ⟪g_prev, p_prev⟫_ℝ) • outerProd g_prev g_prev +
    (1 / (α_prev * ⟪g_curr - g_prev, p_prev⟫_ℝ)) • outerProd (g_curr - g_prev) (g_curr - g_prev)

theorem bfgsStepMatrix_def [Fintype ι] (B : Matrix ι ι ℝ)
    (g_prev g_curr p_prev : EuclideanSpace ℝ ι) (α_prev : ℝ) :
    bfgsStepMatrix B g_prev g_curr p_prev α_prev =
      B + (1 / ⟪g_prev, p_prev⟫_ℝ) • outerProd g_prev g_prev +
        (1 / (α_prev * ⟪g_curr - g_prev, p_prev⟫_ℝ)) •
          outerProd (g_curr - g_prev) (g_curr - g_prev) := rfl

@[simp, grind =] theorem bfgsStepMatrix_apply [Fintype ι] (B : Matrix ι ι ℝ)
    (g_prev g_curr p_prev : EuclideanSpace ℝ ι) (α_prev : ℝ) (i j : ι) :
    bfgsStepMatrix B g_prev g_curr p_prev α_prev i j =
      B i j + (1 / ⟪g_prev, p_prev⟫_ℝ) * (g_prev.ofLp i * g_prev.ofLp j) +
        (1 / (α_prev * ⟪g_curr - g_prev, p_prev⟫_ℝ)) *
          ((g_curr - g_prev).ofLp i * (g_curr - g_prev).ofLp j) := rfl

/-- Symmetry preservation of `bfgsStepMatrix`. -/
theorem isSymm_bfgsStepMatrix [Fintype ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (g_prev g_curr p_prev : EuclideanSpace ℝ ι) (α_prev : ℝ) :
    (bfgsStepMatrix B g_prev g_curr p_prev α_prev).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [bfgsStepMatrix_apply, hB.apply]; ring

/-- Bridge from `bfgsStepMatrix` (`(2.1)`) to `Optimization.bfgsUpdate`. -/
theorem bfgsStepMatrix_eq_bfgsUpdate [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {g_prev g_curr p_prev : EuclideanSpace ℝ ι} {α_prev : ℝ}
    (hBp : B.toEuclideanLin p_prev = -g_prev) (hα : α_prev ≠ 0) :
    bfgsStepMatrix B g_prev g_curr p_prev α_prev =
      bfgsUpdate B (α_prev • p_prev).ofLp (g_curr - g_prev).ofLp := by
  have hBmul : B *ᵥ p_prev.ofLp = -g_prev.ofLp := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hBp
  have hBd : B *ᵥ (α_prev • p_prev).ofLp = (-α_prev) • g_prev.ofLp := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hBmul, smul_neg, neg_smul]
  have hdBd : (α_prev • p_prev).ofLp ⬝ᵥ (B *ᵥ (α_prev • p_prev).ofLp) =
      -(α_prev ^ 2) * ⟪g_prev, p_prev⟫_ℝ := by
    rw [hBd, WithLp.ofLp_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      inner_euclid_eq_dot, dotProduct_comm g_prev.ofLp p_prev.ofLp]; ring
  ext i j; rw [bfgsStepMatrix_apply, bfgsUpdate_apply, hdBd, hBd, show (g_curr - g_prev).ofLp ⬝ᵥ
    (α_prev • p_prev).ofLp = α_prev * ⟪g_curr - g_prev, p_prev⟫_ℝ from by
    rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, inner_euclid_eq_dot]]
  simp only [Pi.smul_apply, smul_eq_mul, one_div]; by_cases hgp : ⟪g_prev, p_prev⟫_ℝ = 0
  · simp [hgp]
  · linarith [show -((-(α_prev ^ 2) * ⟪g_prev, p_prev⟫_ℝ)⁻¹ *
        ((-α_prev * g_prev.ofLp i) * (-α_prev * g_prev.ofLp j))) =
        (⟪g_prev, p_prev⟫_ℝ)⁻¹ * (g_prev.ofLp i * g_prev.ofLp j) by field_simp [hα, hgp]]

/-- Secant equation for `bfgsStepMatrix`. -/
theorem smul_toEuclideanLin_bfgsStepMatrix [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {g_prev g_curr p_prev : EuclideanSpace ℝ ι} {α_prev : ℝ}
    (hBp : B.toEuclideanLin p_prev = -g_prev) (hgp : ⟪g_prev, p_prev⟫_ℝ ≠ 0)
    (hα : α_prev ≠ 0) (hy : ⟪g_curr - g_prev, p_prev⟫_ℝ ≠ 0) :
    α_prev • (bfgsStepMatrix B g_prev g_curr p_prev α_prev).toEuclideanLin p_prev =
      g_curr - g_prev := by
  rw [bfgsStepMatrix_def, map_add, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    toEuclideanLin_outerProd_apply, toEuclideanLin_outerProd_apply, hBp]
  simp only [one_div, smul_smul, inv_mul_cancel₀ hgp, one_smul, neg_add_cancel, zero_add]
  rw [show α_prev * ((α_prev * ⟪g_curr - g_prev, p_prev⟫_ℝ)⁻¹ * ⟪g_curr - g_prev, p_prev⟫_ℝ) = 1
    by field_simp [hα, hy], one_smul]

/-- Hereditary positive definiteness of `bfgsStepMatrix`. -/
theorem posDef_bfgsStepMatrix [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {g_prev g_curr p_prev : EuclideanSpace ℝ ι}
    {α_prev : ℝ} (hBp : B.toEuclideanLin p_prev = -g_prev) (hp : p_prev ≠ 0)
    (hcurv : 0 < α_prev * ⟪g_curr - g_prev, p_prev⟫_ℝ) :
    (bfgsStepMatrix B g_prev g_curr p_prev α_prev).PosDef := by
  have hα := left_ne_zero_of_mul hcurv.ne'; rw [bfgsStepMatrix_eq_bfgsUpdate hBp hα]
  exact posDef_bfgsUpdate hB (fun h ↦ hp (smul_ne_zero hα hp |> fun hne ↦
    absurd (WithLp.ofLp_injective 2 h) hne)) (by
      rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, ← inner_euclid_eq_dot]; exact hcurv)

/-- Column matrix $P_n = (p_0 \ \cdots \ p_{n-1})$ of search directions. -/
noncomputable def directionColMatrix [Fintype ι] (p : ℕ → EuclideanSpace ℝ ι) :
    Matrix ι (Fin (Fintype.card ι)) ℝ := fun i j ↦ (p j.1).ofLp i

theorem directionColMatrix_def [Fintype ι] (p : ℕ → EuclideanSpace ℝ ι) :
    directionColMatrix p = fun i j ↦ (p j.1).ofLp i := rfl

@[simp, grind =] theorem directionColMatrix_apply [Fintype ι] (p : ℕ → EuclideanSpace ℝ ι) (i : ι)
    (j : Fin (Fintype.card ι)) : directionColMatrix p i j = (p j.1).ofLp i := rfl

variable [Fintype ι] [DecidableEq ι]

/-- Expanded $k$-step BFGS matrix (`\label{eqn-BFGSfull}`, `(2.2)`). -/
noncomputable def bfgsFullMatrix (g p : ℕ → EuclideanSpace ℝ ι) (α : ℕ → ℝ) (k : ℕ) :
    Matrix ι ι ℝ :=
  1 + ∑ i ∈ Finset.range k, (1 / ⟪g i, p i⟫_ℝ) • outerProd (g i) (g i) +
    ∑ i ∈ Finset.range k,
      (1 / (α i * ⟪g (i + 1) - g i, p i⟫_ℝ)) • outerProd (g (i + 1) - g i) (g (i + 1) - g i)

theorem bfgsFullMatrix_def (g p : ℕ → EuclideanSpace ℝ ι) (α : ℕ → ℝ) (k : ℕ) :
    bfgsFullMatrix g p α k = 1 + ∑ i ∈ Finset.range k, (1 / ⟪g i, p i⟫_ℝ) • outerProd (g i) (g i) +
      ∑ i ∈ Finset.range k, (1 / (α i * ⟪g (i + 1) - g i, p i⟫_ℝ)) •
        outerProd (g (i + 1) - g i) (g (i + 1) - g i) := rfl

@[simp, grind =] theorem bfgsFullMatrix_zero (g p : ℕ → EuclideanSpace ℝ ι) (α : ℕ → ℝ) :
    bfgsFullMatrix g p α 0 = 1 := by simp [bfgsFullMatrix_def]

/-- Inductive step identity relating `bfgsFullMatrix` (`(2.2)`) to `bfgsStepMatrix` (`(2.1)`). -/
theorem bfgsFullMatrix_succ (g p : ℕ → EuclideanSpace ℝ ι) (α : ℕ → ℝ) (k : ℕ) :
    bfgsFullMatrix g p α (k + 1) =
      bfgsStepMatrix (bfgsFullMatrix g p α k) (g k) (g (k + 1)) (p k) (α k) := by
  rw [bfgsFullMatrix_def, bfgsFullMatrix_def, bfgsStepMatrix_def,
    Finset.sum_range_succ, Finset.sum_range_succ]; abel

/-- Quadratic exact-linesearch BFGS matrix (`\label{eqn-BFGSfullquadratic}`, `(2.3)`). -/
noncomputable def bfgsQuadMatrix (H : Matrix ι ι ℝ) (g p : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    Matrix ι ι ℝ :=
  1 - ∑ i ∈ Finset.range k, (1 / ‖g i‖ ^ 2) • outerProd (g i) (g i) +
    ∑ i ∈ Finset.range k, (1 / ⟪p i, H.toEuclideanLin (p i)⟫_ℝ) •
      outerProd (H.toEuclideanLin (p i)) (H.toEuclideanLin (p i))

theorem bfgsQuadMatrix_def (H : Matrix ι ι ℝ) (g p : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    bfgsQuadMatrix H g p k = 1 - ∑ i ∈ Finset.range k, (1 / ‖g i‖ ^ 2) • outerProd (g i) (g i) +
      ∑ i ∈ Finset.range k, (1 / ⟪p i, H.toEuclideanLin (p i)⟫_ℝ) •
        outerProd (H.toEuclideanLin (p i)) (H.toEuclideanLin (p i)) := rfl

@[simp, grind =] theorem bfgsQuadMatrix_zero (H : Matrix ι ι ℝ) (g p : ℕ → EuclideanSpace ℝ ι) :
    bfgsQuadMatrix H g p 0 = 1 := by simp [bfgsQuadMatrix_def]

/-- Inductive step identity for `bfgsQuadMatrix`. -/
theorem bfgsQuadMatrix_succ (H : Matrix ι ι ℝ) (g p : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    bfgsQuadMatrix H g p (k + 1) =
      bfgsQuadMatrix H g p k - (1 / ‖g k‖ ^ 2) • outerProd (g k) (g k) +
        (1 / ⟪p k, H.toEuclideanLin (p k)⟫_ℝ) •
          outerProd (H.toEuclideanLin (p k)) (H.toEuclideanLin (p k)) := by
  rw [bfgsQuadMatrix_def, bfgsQuadMatrix_def, Finset.sum_range_succ, Finset.sum_range_succ]; abel

/-- Symmetry of `bfgsQuadMatrix`. -/
theorem isSymm_bfgsQuadMatrix (H : Matrix ι ι ℝ) (g p : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    (bfgsQuadMatrix H g p k).IsSymm := by
  rw [bfgsQuadMatrix_def]; refine Matrix.IsSymm.add (Matrix.IsSymm.sub Matrix.isSymm_one ?_) ?_ <;>
    exact Matrix.IsSymm.ext fun i j ↦ by
      simp only [Matrix.sum_apply, Matrix.smul_apply, outerProd_apply, smul_eq_mul, mul_comm]

/-- Equivalence between `bfgsFullMatrix` (`(2.2)`) and `bfgsQuadMatrix` (`(2.3)`) along any
exact-linesearch Krylov-correct trajectory up to step `k`. -/
theorem bfgsFullMatrix_eq_bfgsQuadMatrix {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hx : ∀ j < k, x (j + 1) = x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j < k, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j < k, IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    let g : ℕ → EuclideanSpace ℝ ι := fun j ↦ quadraticGrad H c (x j)
    let α : ℕ → ℝ := fun j ↦ quadraticExactStep H (g j) (p j)
    bfgsFullMatrix g p α k = bfgsQuadMatrix H g p k := by
  intro g α; rw [bfgsFullMatrix_def, bfgsQuadMatrix_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(hp_corr i (Finset.mem_range.mp hi)).2 i le_rfl, one_div, inv_neg, ← one_div, neg_smul]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik := Finset.mem_range.mp hi
    have hgp_neg : ⟪g i, p i⟫_ℝ < 0 := by
      rw [(hp_corr i hik).2 i le_rfl]
      exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hg_nz i hik)))
    have hp_ne : p i ≠ 0 := by rintro h0; simp [h0] at hgp_neg
    have hα_ne : α i ≠ 0 := (quadraticExactStep_pos hH hgp_neg).ne'
    have hdiff : g (i + 1) - g i = α i • H.toEuclideanLin (p i) := by
      change quadraticGrad H c (x (i + 1)) - quadraticGrad H c (x i) = _
      rw [hx i hik, quadraticGrad_add_smul, add_sub_cancel_left]
    rw [show α i * ⟪g (i + 1) - g i, p i⟫_ℝ = α i ^ 2 * ⟪p i, H.toEuclideanLin (p i)⟫_ℝ from by
      rw [hdiff, inner_smul_left, RCLike.conj_to_real, real_inner_comm]; ring,
      hdiff, outerProd_smul_left, outerProd_smul_right, smul_smul, smul_smul]
    congr 1; field_simp [hα_ne, (inner_lin_pos hH hp_ne).ne']

/-- Multi-step secant preservation for `bfgsQuadMatrix` (`(2.3)`): for every `j < k` along an
exact-linesearch Krylov-correct trajectory, `(bfgsQuadMatrix H g p k) p j = H p j`. -/
theorem toEuclideanLin_bfgsQuadMatrix_past {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hx : ∀ j < k, x (j + 1) = x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j < k, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j < k, IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j))
    {j : ℕ} (hj : j < k) :
    let g : ℕ → EuclideanSpace ℝ ι := fun i ↦ quadraticGrad H c (x i)
    (bfgsQuadMatrix H g p k).toEuclideanLin (p j) = H.toEuclideanLin (p j) := by
  intro g; cases k with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m =>
    have hjm := Nat.lt_succ_iff.mp hj
    obtain ⟨hpos, hg_orth, -, -, hconj, -⟩ := krylovCorrectDir_trajectory hH c 0
      (fun i hi ↦ hx i (Nat.lt_succ_of_le hi)) (fun i hi ↦ hg_nz i (Nat.lt_succ_of_le hi))
      (fun i hi ↦ hp_corr i (Nat.lt_succ_of_le hi))
    have hsum_g : (∑ i ∈ Finset.range (m + 1),
        ((1 / ‖g i‖ ^ 2) • outerProd (g i) (g i)).toEuclideanLin (p j)) = p j := by
      rw [show (∑ i ∈ Finset.range (m + 1), ((1 / ‖g i‖ ^ 2) •
            outerProd (g i) (g i)).toEuclideanLin (p j)) = ∑ i ∈ Finset.range (j + 1),
            ((1 / ‖g i‖ ^ 2) • outerProd (g i) (g i)).toEuclideanLin (p j) from
          (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjm)) fun i hi1 hi2 ↦ by
            have hgi_pj : ⟪g i, p j⟫_ℝ = 0 := by
              rw [real_inner_comm]; exact inner_orthog_span_of_mem (hp_corr j hj).1 fun r hr ↦
                hg_orth r (Nat.le_succ_of_le (hr.trans hjm)) i
                  (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)))
                  (Nat.ne_of_lt (lt_of_le_of_lt hr (Nat.lt_of_not_ge fun hle ↦
                    hi2 (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))))
            simp [map_smul, toEuclideanLin_outerProd_apply, hgi_pj]).symm,
        Finset.sum_range_succ, sum_outerProd_grad_krylov (hp_corr j hj)
          (fun i hi ↦ hg_nz i (Nat.lt_succ_of_le (hi.trans hjm)))
          (fun i hi r hr hir ↦ hg_orth i (Nat.le_succ_of_le (hi.trans hjm))
            r (Nat.le_succ_of_le (hr.trans hjm)) hir),
        map_smul, LinearMap.smul_apply, toEuclideanLin_outerProd_apply, (hp_corr j hj).2 j le_rfl,
        smul_smul, one_div, mul_neg,
        inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hg_nz j hj))), neg_one_smul]; abel
    have hsum_Hp : (∑ i ∈ Finset.range (m + 1), ((1 / ⟪p i, H.toEuclideanLin (p i)⟫_ℝ) •
          outerProd (H.toEuclideanLin (p i)) (H.toEuclideanLin (p i))).toEuclideanLin (p j)) =
        H.toEuclideanLin (p j) := by
      refine Finset.sum_eq_single j (fun i hi hij ↦ by
          have h0 : ⟪H.toEuclideanLin (p i), p j⟫_ℝ = 0 := by
            rw [real_inner_comm]; exact hconj j hjm i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
              hij.symm
          simp [map_smul, toEuclideanLin_outerProd_apply, h0])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)) h) |>.trans ?_
      have hcomm : ⟪H.toEuclideanLin (p j), p j⟫_ℝ = ⟪p j, H.toEuclideanLin (p j)⟫_ℝ :=
        real_inner_comm _ _
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_outerProd_apply, hcomm,
        smul_smul, one_div, inv_mul_cancel₀ (inner_lin_pos hH (hpos j hjm).1).ne', one_smul]
    rw [bfgsQuadMatrix_def, map_add, map_sub, map_sum, map_sum, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply, toEuclideanLin_one_apply,
      hsum_g, hsum_Hp, sub_self, zero_add]

/-- At step `k`, `bfgsQuadMatrix H g p k` satisfies `(bfgsQuadMatrix H g p k) p k = -g k`. -/
theorem toEuclideanLin_bfgsQuadMatrix_curr {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hx : ∀ j < k, x (j + 1) = x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j < k, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j < k, IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j))
    (hpk : IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) k (p k)) :
    let g : ℕ → EuclideanSpace ℝ ι := fun i ↦ quadraticGrad H c (x i)
    (bfgsQuadMatrix H g p k).toEuclideanLin (p k) = -g k := by
  intro g; cases k with
  | zero => rw [bfgsQuadMatrix_zero, toEuclideanLin_one_apply]; exact
      (isKrylovCorrectDir_zero_iff g (p 0)).mp hpk
  | succ m =>
    obtain ⟨hpos, hg_orth, -, -, -, -⟩ := krylovCorrectDir_trajectory hH c 0
      (fun j hj ↦ hx j (Nat.lt_succ_of_le hj)) (fun j hj ↦ hg_nz j (Nat.lt_succ_of_le hj))
      (fun j hj ↦ hp_corr j (Nat.lt_succ_of_le hj))
    have hsum_Hp : (∑ i ∈ Finset.range (m + 1), ((1 / ⟪p i, H.toEuclideanLin (p i)⟫_ℝ) •
          outerProd (H.toEuclideanLin (p i)) (H.toEuclideanLin (p i))).toEuclideanLin
          (p (m + 1))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hHpi : H.toEuclideanLin (p i) =
          (quadraticExactStep H (g i) (p i))⁻¹ • (g (i + 1) - g i) := by
        rw [show g (i + 1) - g i = quadraticExactStep H (g i) (p i) • H.toEuclideanLin (p i)
          from by change quadraticGrad H c (x (i + 1)) - quadraticGrad H c (x i) = _
                  rw [hx i (Nat.lt_succ_of_le him), quadraticGrad_add_smul, add_sub_cancel_left],
          inv_smul_smul₀ (hpos i him).2.ne']
      simp [map_smul, toEuclideanLin_outerProd_apply, show ⟪H.toEuclideanLin (p i), p (m + 1)⟫_ℝ = 0
        from by rw [hHpi, inner_smul_left, RCLike.conj_to_real, inner_sub_left,
          hpk.2 (i + 1) (Nat.succ_le_succ him), hpk.2 i (Nat.le_succ_of_le him), sub_self,
          mul_zero]]
    by_cases hgk : g (m + 1) = 0
    · have hp_zero : p (m + 1) = 0 := inner_self_eq_zero.mp <| inner_orthog_span_of_mem hpk.1
        fun i hi ↦ by
          have hgi : ⟪g i, p (m + 1)⟫_ℝ = -‖g (m + 1)‖ ^ 2 := hpk.2 i hi
          rw [hgi, hgk, norm_zero, zero_pow two_ne_zero, neg_zero]
      rw [hgk, neg_zero, hp_zero, map_zero]
    · have hnz_all : ∀ i ≤ m + 1, g i ≠ 0 := fun i hi ↦ (Nat.of_le_succ hi).elim
        (fun h ↦ hg_nz i (Nat.lt_succ_of_le h)) (fun h ↦ h ▸ hgk)
      rw [bfgsQuadMatrix_def, map_add, map_sub, map_sum, map_sum, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply, toEuclideanLin_one_apply,
        sum_outerProd_grad_krylov hpk hnz_all hg_orth, hsum_Hp, add_zero]; abel

/-- Diagonalization $P_n^{\mathsf{T}} H P_n = \mathrm{diag}(p_j^{\mathsf{T}} H p_j)$ (`(2.4)`). -/
theorem directionColMatrix_transpose_mul_mul {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ j < Fintype.card ι, x (j + 1) =
      x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j < Fintype.card ι, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j < Fintype.card ι,
      IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    ((directionColMatrix p)ᵀ * H * directionColMatrix p =
      Matrix.diagonal fun j : Fin (Fintype.card ι) ↦ ⟪p j, H.toEuclideanLin (p j)⟫_ℝ) ∧
      ∀ j : Fin (Fintype.card ι), 0 < ⟪p j, H.toEuclideanLin (p j)⟫_ℝ := by
  by_cases hcard : Fintype.card ι = 0
  · exact ⟨by ext i; exact absurd (by omega : i.1 < 0) (Nat.not_lt_zero _),
      fun j ↦ absurd (by omega : j.1 < 0) (Nat.not_lt_zero _)⟩
  · obtain ⟨k, hk_card⟩ := Nat.exists_eq_succ_of_ne_zero hcard
    have hk : ∀ j ≤ k, j < Fintype.card ι := fun j hj ↦ by omega
    obtain ⟨hpos, -, -, -, hconj, -⟩ := krylovCorrectDir_trajectory hH c 0
      (fun j hj ↦ hx j (hk j hj)) (fun j hj ↦ hg_nz j (hk j hj)) (fun j hj ↦ hp_corr j (hk j hj))
    refine ⟨?_, fun j ↦ inner_lin_pos hH (hpos j.1 (Nat.lt_succ_iff.mp (by omega))).1⟩
    ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, show (∑ a : ι, (directionColMatrix p)ᵀ i a *
      (H * directionColMatrix p) a j) = ⟪p i.1, H.toEuclideanLin (p j.1)⟫_ℝ from by
      rw [inner_lin_eq_dot]; simp only [dotProduct, Matrix.transpose_apply,
        directionColMatrix_apply, Matrix.mul_apply, Matrix.mulVec, Finset.mul_sum]]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, hconj i.1 (Nat.lt_succ_iff.mp (by omega))
        j.1 (Nat.lt_succ_iff.mp (by omega)) (Fin.val_ne_of_ne hij)]

/-- Full-space square direction factorization `H = H P (Pᵀ H P)⁻¹ Pᵀ H` (`\label{eqn-H}`,
`(2.4)`), via any index equivalence `e : ι ≃ Fin (Fintype.card ι)`. -/
theorem hessian_eq_directionColMatrix_mul {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ j < Fintype.card ι, x (j + 1) =
      x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j < Fintype.card ι, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j < Fintype.card ι,
      IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j))
    (e : ι ≃ Fin (Fintype.card ι)) :
    let P : Matrix ι ι ℝ := (directionColMatrix p).submatrix id e
    IsUnit P ∧ IsUnit (Pᵀ * H * P) ∧ H = H * P * (Pᵀ * H * P)⁻¹ * Pᵀ * H := by
  intro P; have hP_col : LinearIndependent ℝ P.col := by
    by_cases hcard : Fintype.card ι = 0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard; exact linearIndependent_empty_type
    · obtain ⟨k, hk_card⟩ := Nat.exists_eq_succ_of_ne_zero hcard
      have hk : ∀ j ≤ k, j < Fintype.card ι := fun j hj ↦ by omega
      have hli := (krylovTrajectory_linearIndependent_dir hH c (fun j hj ↦ hx j (hk j hj))
        (fun j hj ↦ hg_nz j (hk j hj)) (fun j hj ↦ hp_corr j (hk j hj))).2
      exact (hli.comp (fun j ↦ ⟨(e j).1, Nat.lt_of_lt_of_eq (e j).2 hk_card⟩) fun a b hab ↦
        e.injective (Fin.ext (congrArg (fun z : Fin (k + 1) ↦ z.1) hab))).map'
        (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
        (LinearMap.ker_eq_bot.mpr (WithLp.ofLp_injective 2))
  have hP_unit := Matrix.linearIndependent_col_iff_isUnit.mp hP_col
  have hP_det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hPt_det : IsUnit Pᵀ.det := by simpa only [Matrix.det_transpose] using hP_det
  refine ⟨hP_unit, (((Matrix.isUnit_iff_isUnit_det Pᵀ).mpr hPt_det).mul hH.isUnit).mul hP_unit, ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc H = H * (1 * (H⁻¹ * (1 * H))) := by rw [Matrix.one_mul, Matrix.one_mul,
        Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit), Matrix.mul_one]
    _ = H * ((P * P⁻¹) * (H⁻¹ * ((Pᵀ⁻¹ * Pᵀ) * H))) := by
        rw [Matrix.mul_nonsing_inv P hP_det, Matrix.nonsing_inv_mul Pᵀ hPt_det]
    _ = H * P * (P⁻¹ * (H⁻¹ * Pᵀ⁻¹)) * Pᵀ * H := by simp only [Matrix.mul_assoc]

/-- Identity-minus-gradient-projection vanishing (`sqn.tex` line 356):
$I - \sum_{i=0}^{n-1} \frac{1}{\|g_i\|^2} g_i g_i^{\mathsf{T}} = 0$. -/
theorem one_sub_sum_outerProd_grad_eq_zero {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ j < Fintype.card ι, x (j + 1) =
      x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j < Fintype.card ι, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j < Fintype.card ι,
      IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    let g : ℕ → EuclideanSpace ℝ ι := fun j ↦ quadraticGrad H c (x j)
    (1 : Matrix ι ι ℝ) -
      ∑ i ∈ Finset.range (Fintype.card ι), (1 / ‖g i‖ ^ 2) • outerProd (g i) (g i) = 0 := by
  intro g; have hM : ∑ i ∈ Finset.range (Fintype.card ι), (1 / ⟪g i, g i⟫_ℝ) •
      outerProd (g i) (g i) = 1 :=
    sum_outerProd_eq_lin_of_span g g 1
      (krylovTrajectory_span_eq_top_of_card hH c hx hg_nz hp_corr).1
      (fun j hj ↦ by
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hg_nz j hj)))
      (fun i hi j hj hij ↦ by
        obtain ⟨k, hk_card⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card ι ≠ 0)
        have hk : ∀ r ≤ k, r < Fintype.card ι := fun r hr ↦ by omega
        exact (krylovTrajectory_linearIndependent_grad hH c (fun r hr ↦ hx r (hk r hr))
          (fun r hr ↦ hg_nz r (hk r hr)) (fun r hr ↦ hp_corr r (hk r hr))).1
          ⟨i, by omega⟩ ⟨j, by omega⟩ (fun h ↦ hij (congrArg Fin.val h)))
      (fun _ _ ↦ toEuclideanLin_one_apply _)
  simp only [real_inner_self_eq_norm_sq] at hM; rw [hM, sub_self]

/-- Hessian rank-one reconstruction (`\label{eqn-H}`, `(2.4)`, and `sqn.tex` line 357):
$\sum_{i=0}^{n-1} \frac{1}{p_i^{\mathsf{T}} H p_i} (H p_i)(H p_i)^{\mathsf{T}} = H$. -/
theorem sum_outerProd_hessianDir_eq_hessian {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ j < Fintype.card ι, x (j + 1) =
      x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j < Fintype.card ι, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j < Fintype.card ι,
      IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    ∑ i ∈ Finset.range (Fintype.card ι), (1 / ⟪p i, H.toEuclideanLin (p i)⟫_ℝ) •
      outerProd (H.toEuclideanLin (p i)) (H.toEuclideanLin (p i)) = H :=
  sum_outerProd_eq_lin_of_span p (fun i ↦ H.toEuclideanLin (p i)) H
    (krylovTrajectory_span_eq_top_of_card hH c hx hg_nz hp_corr).2
    (fun j hj ↦ ((directionColMatrix_transpose_mul_mul hH c hx hg_nz hp_corr).2 ⟨j, hj⟩).ne')
    (fun i hi j hj hij ↦ by
      obtain ⟨k, hk_card⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card ι ≠ 0)
      have hk : ∀ r ≤ k, r < Fintype.card ι := fun r hr ↦ by omega
      exact (krylovTrajectory_linearIndependent_dir hH c (fun r hr ↦ hx r (hk r hr))
        (fun r hr ↦ hg_nz r (hk r hr)) (fun r hr ↦ hp_corr r (hk r hr))).1
        ⟨i, by omega⟩ ⟨j, by omega⟩ (fun h ↦ hij (congrArg Fin.val h)))
    (fun _ _ ↦ rfl)

/-- Exact $n$-step Hessian recovery `bfgsQuadMatrix H g p (Fintype.card ι) = H` (`(2.4)`). -/
theorem bfgsQuadMatrix_card_eq_hessian {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) {x p : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ j < Fintype.card ι, x (j + 1) =
      x j + quadraticExactStep H (quadraticGrad H c (x j)) (p j) • p j)
    (hg_nz : ∀ j < Fintype.card ι, quadraticGrad H c (x j) ≠ 0)
    (hp_corr : ∀ j < Fintype.card ι,
      IsKrylovCorrectDir (fun i ↦ quadraticGrad H c (x i)) j (p j)) :
    bfgsQuadMatrix H (fun j ↦ quadraticGrad H c (x j)) p (Fintype.card ι) = H := by
  rw [bfgsQuadMatrix_def, one_sub_sum_outerProd_grad_eq_zero hH c hx hg_nz hp_corr,
    zero_add, sum_outerProd_hessianDir_eq_hessian hH c hx hg_nz hp_corr]

/-- Concrete BFGS quasi-Newton trajectory `(x_k, B_k, p_k)` initialized at `(x₀, 1, -g₀)`. -/
noncomputable def bfgsState (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × Matrix ι ι ℝ × EuclideanSpace ℝ ι
  | 0 => (x₀, 1, -quadraticGrad H c x₀)
  | k + 1 =>
    let st := bfgsState H c x₀ k; let g_k := quadraticGrad H c st.1
    let α_k := quadraticExactStep H g_k st.2.2; let x_next := st.1 + α_k • st.2.2
    let g_next := quadraticGrad H c x_next
    let B_next := bfgsStepMatrix st.2.1 g_k g_next st.2.2 α_k
    (x_next, B_next, -B_next⁻¹.toEuclideanLin g_next)

@[simp, grind =] theorem bfgsState_zero (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) :
    bfgsState H c x₀ 0 = (x₀, 1, -quadraticGrad H c x₀) := rfl

@[simp, grind =] theorem bfgsState_fst_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (bfgsState H c x₀ (k + 1)).1 = (bfgsState H c x₀ k).1 +
      quadraticExactStep H (quadraticGrad H c (bfgsState H c x₀ k).1)
        (bfgsState H c x₀ k).2.2 • (bfgsState H c x₀ k).2.2 := rfl

@[simp, grind =] theorem bfgsState_mat_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (bfgsState H c x₀ (k + 1)).2.1 = bfgsStepMatrix (bfgsState H c x₀ k).2.1
      (quadraticGrad H c (bfgsState H c x₀ k).1) (quadraticGrad H c (bfgsState H c x₀ (k + 1)).1)
      (bfgsState H c x₀ k).2.2 (quadraticExactStep H
        (quadraticGrad H c (bfgsState H c x₀ k).1) (bfgsState H c x₀ k).2.2) := rfl

@[simp, grind =] theorem bfgsState_dir_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (bfgsState H c x₀ (k + 1)).2.2 = -((bfgsState H c x₀ (k + 1)).2.1)⁻¹.toEuclideanLin
      (quadraticGrad H c (bfgsState H c x₀ (k + 1)).1) := rfl

private lemma bfgsState_cg_core {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι) :
    (∀ k : ℕ, (∀ m < k, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0) →
      (bfgsState H c x₀ k).2.1.PosDef ∧
      (bfgsState H c x₀ k).2.1 = bfgsQuadMatrix H
        (fun i ↦ quadraticGrad H c (cgState H c x₀ i).1) (fun i ↦ (cgState H c x₀ i).2) k ∧
      (bfgsState H c x₀ k).2.1.toEuclideanLin (cgState H c x₀ k).2 =
        -quadraticGrad H c (cgState H c x₀ k).1 ∧
      ∀ j ≤ k, (bfgsState H c x₀ j).1 = (cgState H c x₀ j).1 ∧
        (bfgsState H c x₀ j).2.2 = (cgState H c x₀ j).2) ∧
    (∀ k : ℕ, (∀ m < k, quadraticGrad H c (bfgsState H c x₀ m).1 ≠ 0) →
      (bfgsState H c x₀ k).2.1.PosDef ∧
      (bfgsState H c x₀ k).2.1 = bfgsQuadMatrix H
        (fun i ↦ quadraticGrad H c (cgState H c x₀ i).1) (fun i ↦ (cgState H c x₀ i).2) k ∧
      (∀ j ≤ k, (bfgsState H c x₀ j).1 = (cgState H c x₀ j).1 ∧
        (bfgsState H c x₀ j).2.2 = (cgState H c x₀ j).2) ∧
      (∀ m < k, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0)) := by
  let g_cg := fun i ↦ quadraticGrad H c (cgState H c x₀ i).1
  let p_cg := fun i ↦ (cgState H c x₀ i).2
  exact qn_traj_succ_step H c x₀ bfgsStepMatrix (bfgsState H c x₀) rfl (fun _ ↦ rfl)
    (fun m B ↦ B = bfgsQuadMatrix H g_cg p_cg m) (by simp) (fun B m hg_le hBm_pd hBm_p hBm_quad ↦ by
      obtain ⟨hpm_ne, hαm_pos, -, hgm_pm_neg, hgm1_pm⟩ := cgState_step_props hH c x₀ hg_le
      have hcorr_le : ∀ j ≤ m, IsKrylovCorrectDir g_cg j (p_cg j) :=
        fun j hj ↦ isKrylovCorrectDir_cgState hH c x₀ fun r hr ↦ hg_le r (hr.trans hj)
      have hcurv : 0 < quadraticExactStep H (g_cg m) (p_cg m) *
          ⟪g_cg (m + 1) - g_cg m, p_cg m⟫_ℝ := by
        rw [inner_sub_left, hgm1_pm, zero_sub, mul_neg, neg_pos]
        exact mul_neg_of_pos_of_neg hαm_pos hgm_pm_neg
      have hB1_quad : bfgsStepMatrix B (g_cg m) (g_cg (m + 1)) (p_cg m)
          (quadraticExactStep H (g_cg m) (p_cg m)) = bfgsQuadMatrix H g_cg p_cg (m + 1) := by
        rw [hBm_quad, ← bfgsFullMatrix_eq_bfgsQuadMatrix hH c (fun _ _ ↦ rfl)
          (fun j hj ↦ hg_le j hj.le) (fun j hj ↦ hcorr_le j hj.le), ← bfgsFullMatrix_succ,
          bfgsFullMatrix_eq_bfgsQuadMatrix hH c (fun _ _ ↦ rfl)
            (fun j hj ↦ hg_le j (Nat.lt_succ_iff.mp hj))
            (fun j hj ↦ hcorr_le j (Nat.lt_succ_iff.mp hj))]
      refine ⟨posDef_bfgsStepMatrix hBm_pd hBm_p hpm_ne hcurv, hB1_quad, fun hgm1 ↦ ?_⟩
      rw [hB1_quad]; exact toEuclideanLin_bfgsQuadMatrix_curr hH c (fun _ _ ↦ rfl)
        (fun j hj ↦ hg_le j (Nat.lt_succ_iff.mp hj))
        (fun j hj ↦ hcorr_le j (Nat.lt_succ_iff.mp hj))
        (isKrylovCorrectDir_cgState hH c x₀ fun j hj ↦
          (Nat.of_le_succ hj).elim (hg_le j) (fun h ↦ h ▸ hgm1)))

/-- Prior to termination (`∀ m < k, g m ≠ 0`), `(bfgsState H c x₀ k).2.1` is positive definite. -/
theorem bfgsState_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι) {k : ℕ}
    (hg : ∀ m < k, quadraticGrad H c (bfgsState H c x₀ m).1 ≠ 0) :
    (bfgsState H c x₀ k).2.1.PosDef := ((bfgsState_cg_core hH c x₀).2 k hg).1

/-- Exact iterate equality between `bfgsState` and `cgState` prior to termination. -/
theorem bfgsState_fst_eq_cgState {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι)
    {k : ℕ} (hg : ∀ m < k, quadraticGrad H c (bfgsState H c x₀ m).1 ≠ 0) {j : ℕ} (hj : j ≤ k) :
    (bfgsState H c x₀ j).1 = (cgState H c x₀ j).1 :=
  ((bfgsState_cg_core hH c x₀).2 k hg).2.2.1 j hj |>.1

/-- Exact search-direction equality between `bfgsState` and `cgState` prior to termination. -/
theorem bfgsState_dir_eq_cgState {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι)
    {k : ℕ} (hg : ∀ m < k, quadraticGrad H c (bfgsState H c x₀ m).1 ≠ 0) {j : ℕ} (hj : j ≤ k) :
    (bfgsState H c x₀ j).2.2 = (cgState H c x₀ j).2 :=
  ((bfgsState_cg_core hH c x₀).2 k hg).2.2.1 j hj |>.2

/-- Exact $n$-step Hessian recovery `(bfgsState H c x₀ (Fintype.card ι)).2.1 = H` (`(2.4)`). -/
theorem bfgsState_card_hessian_eq {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι)
    (hg : ∀ m < Fintype.card ι, quadraticGrad H c (bfgsState H c x₀ m).1 ≠ 0) :
    (bfgsState H c x₀ (Fintype.card ι)).2.1 = H := by
  obtain ⟨-, hquad, -, hcg⟩ := (bfgsState_cg_core hH c x₀).2 (Fintype.card ι) hg; rw [hquad]
  exact bfgsQuadMatrix_card_eq_hessian hH c (fun _ _ ↦ rfl) hcg
    fun j hj ↦ isKrylovCorrectDir_cgState hH c x₀ fun m hm ↦ hcg m (lt_of_le_of_lt hm hj)

/-- Finite termination of the concrete BFGS method in at most `Fintype.card ι` steps. -/
theorem exists_le_card_bfgsState_quadraticGrad_eq_zero {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c x₀ : EuclideanSpace ℝ ι) :
    ∃ r ≤ Fintype.card ι, quadraticGrad H c (bfgsState H c x₀ r).1 = 0 ∧
      (bfgsState H c x₀ r).1 = -H⁻¹.toEuclideanLin c := by
  classical
  have hex := exists_le_card_cgState_quadraticGrad_eq_zero hH c x₀
  let r := Nat.find hex; have hr_spec := Nat.find_spec hex
  have hm_cg : ∀ m < r, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0 := fun m hm hgm ↦
    Nat.find_min hex hm ⟨le_trans hm.le hr_spec.1, hgm, (quadraticGrad_eq_zero_iff hH).mp hgm⟩
  have hr_eq := ((bfgsState_cg_core hH c x₀).1 r hm_cg).2.2.2 r le_rfl |>.1
  exact ⟨r, hr_spec.1, hr_eq.symm ▸ hr_spec.2.1, hr_eq.symm ▸ hr_spec.2.2⟩

end BFGSRecursion

end Papers.arxiv_2109_00072
