module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Cueto-Avellaneda, Daisuke Hirota,
   Takeshi Miura, Antonio M. Peralta, "Exploring new solutions to Tingley's problem for function
   algebras", arXiv:2110.11120, https://arxiv.org/abs/2110.11120. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11120.AbelianJBTriplesMSummands

import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-!
# Surjective Real-Linear Isometries Between Abelian JB*-Triples (`arXiv:2110.11120`, Section 3)

Formalization of
`Lemma \ref{l form of surjective real linear isometries between abelian JBstar triples}`
from Section 3 of Cueto-Avellaneda, Hirota, Miura, and Peralta (2021), *Exploring new solutions to
Tingley's problem for function algebras* (`arXiv:2110.11120`), proved under standard Lean axioms:

- `surjective_realLinearIsometryEquiv_circleZeroAtInfty`: sharp representation of every
  surjective `ℝ`-linear isometry `T : C₀ᵀ(X) ≃ₗᵢ[ℝ] C₀ᵀ(Y)` via a `𝕋`-invariant clopen
  decomposition `D ⊔ (X \ D)` and a homeomorphism `φ : Y ≃ₜ X` that is `𝕋`-equivariant on
  `φ⁻¹(D)` and conjugate-`𝕋`-equivariant on `Y \ φ⁻¹(D)`.
- `not_circleEquivariant_global_counterexample`: counterexample on `X = Y = Circle ⊆ ℂ`
  refuting global `𝕋`-equivariance of `φ`.
-/

public section

namespace Papers.arxiv_2110_11120

open Topology
open scoped ZeroAtInfty

private abbrev C0T (X : Type*) [TopologicalSpace X] [MulAction Circle X] :=
  circleZeroAtInftySubmodule X

private lemma norm_c0t_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    {a : C0T X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ t, ‖a.1 t‖ ≤ r) : ‖a‖ ≤ r :=
  (ZeroAtInftyContinuousMap.norm_le hr).mpr h

private lemma norm_apply_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C0T X) (t : X) : ‖a.1 t‖ ≤ ‖a‖ :=
  ZeroAtInftyContinuousMap.norm_coe_le_norm a.1 t

private lemma c0t_smul_apply {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C0T X) (lam : Circle) (t : X) : a.1 (lam • t) = (lam : ℂ) * a.1 t :=
  mem_circleZeroAtInftySubmodule_iff.mp a.2 lam t

private lemma circle_conj_mul (lam : Circle) (z : ℂ) :
    star ((lam : ℂ) * z) = (lam⁻¹ : ℂ) * star z := by
  rw [star_mul, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_comm]

private lemma complex_eq_one_of_norm_le_one_of_re_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : z.re = 1) :
    z = 1 := by
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  exact Complex.ext hre (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))

private lemma complex_eq_zero_of_norm_one_add_sub_le_one {w : ℂ}
    (hadd : ‖(1 : ℂ) + w‖ ≤ 1) (hsub : ‖(1 : ℂ) - w‖ ≤ 1) : w = 0 := by
  have hpar := parallelogram_law_with_norm ℝ (1 : ℂ) w; rw [norm_one] at hpar
  have h1 : ‖(1 : ℂ) + w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((1 : ℂ) + w)]
  have h2 : ‖(1 : ℂ) - w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((1 : ℂ) - w)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg ‖w‖)))

private lemma realLinearIsometryEquiv_point_dichotomy
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁] [T2Space E₁]
    [ContinuousSMul ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂] [T2Space E₂]
    [ContinuousSMul ℂ E₂] {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (T : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X) ≃ₗᵢ[ℝ]
      (let _ := hY.mulActionCircle; circleZeroAtInftySubmodule Y))
    (s : Y) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    ∃! t : X, (∀ a : circleZeroAtInftySubmodule X, (T a : C₀(Y, ℂ)) s = (a : C₀(X, ℂ)) t) ∨
      (∀ a : circleZeroAtInftySubmodule X, (T a : C₀(Y, ℂ)) s = star ((a : C₀(X, ℂ)) t)) := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have _ := hY.t2Space; have _ := hY.locallyCompactSpace; have _ := hY.continuousSMulCircle
  have hfreeX (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  have hfreeY (u : Y) (lam : Circle) (hlam : lam • u = u) : lam = 1 :=
    (hY.subtype_smul_eq_iff u).mp (by simpa using hlam)
  have _ : Nontrivial (C0T Y) := nontrivial_circleZeroAtInfty_of_free (hfreeY s)
  have _ : Nontrivial (C0T X) :=
    ⟨let ⟨b₁, b₂, hne⟩ := exists_pair_ne (C0T Y)
     ⟨T.symm b₁, T.symm b₂, fun h ↦ hne (T.symm.injective h)⟩⟩
  let Φ_T := (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ)).symm.trans
    (T.dualReal.trans (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ)))
  have hΦ_re (ψ : StrongDual ℂ (C0T Y)) (a : C0T X) : (Φ_T ψ a).re = (ψ (T a)).re := by
    change Complex.re
      ((T.dualReal (RCLike.reCLM ∘SL ContinuousLinearMap.restrictScalars ℝ ψ)).extendRCLike a) =
      (ψ (T a)).re
    rw [← RCLike.re_to_complex]; simp [LinearIsometryEquiv.dualReal_apply]
  obtain ⟨t, _, ht_eq⟩ :=
    (mem_extremePoints_dual_closedBall_circleZeroAtInfty_iff X).mp
      (Φ_T.mem_extremePoints_closedBall_iff.mpr
        ((mem_extremePoints_dual_closedBall_circleZeroAtInfty_iff Y).mpr ⟨s, hfreeY s, rfl⟩))
  have hre (a : C0T X) : ((T a).1 s).re = (a.1 t).re := by
    simpa [hΦ_re, circleEvalCLM_apply] using congrArg Complex.re (DFunLike.congr_fun ht_eq a)
  have hker (a : C0T X) (hat : a.1 t = 0) : (T a).1 s = 0 := by
    by_cases ha0 : ‖a‖ = 0
    · rw [norm_eq_zero.mp ha0, map_zero, ZeroMemClass.coe_zero, zero_apply]
    · let k : C0T X := (‖a‖⁻¹ : ℝ) • a
      suffices hTk0 : (T k).1 s = 0 by
        rw [show a = ‖a‖ • k by rw [smul_smul, mul_inv_cancel₀ ha0, one_smul], map_smul T]
        change (‖a‖ : ℝ) • (T k).1 s = 0; rw [hTk0, smul_zero]
      refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
      obtain ⟨u, g, hu_norm, hut, hu_add, hu_sub, hkg⟩ :=
        exists_circleZeroAtInfty_approx_zero_and_bump (hfreeX t) (by simp [hat])
          (norm_inv_smul_le_one a ha0) hε
      have hTu_s : (T u).1 s = 1 := complex_eq_one_of_norm_le_one_of_re_eq_one
        ((norm_apply_le _ s).trans (by change ‖T u‖ ≤ 1; rw [T.norm_map]; exact hu_norm))
        (by rw [hre u, hut, Complex.one_re])
      have hTg_s : (T g).1 s = 0 := complex_eq_zero_of_norm_one_add_sub_le_one
        (by rw [show (1 : ℂ) + (T g).1 s = (T (u + g)).1 s by rw [← hTu_s, map_add]; rfl]
            exact (norm_apply_le _ s).trans
              (by change ‖T (u + g)‖ ≤ 1; rw [T.norm_map]; exact hu_add))
        (by rw [show (1 : ℂ) - (T g).1 s = (T (u - g)).1 s by rw [← hTu_s, map_sub]; rfl]
            exact (norm_apply_le _ s).trans
              (by change ‖T (u - g)‖ ≤ 1; rw [T.norm_map]; exact hu_sub))
      rw [show (T k).1 s = (T (k - g)).1 s by
        have h1 : (T (k - g)).1 s = (T k).1 s - (T g).1 s := by rw [map_sub]; rfl
        rw [h1, hTg_s, sub_zero]]
      exact (norm_apply_le _ s).trans (by change ‖T (k - g)‖ ≤ ε; rw [T.norm_map]; exact hkg)
  obtain ⟨b₁, hb₁_norm, hb₁_s⟩ := ballFace_one_val (hfreeY s)
  let a₁ := T.symm b₁; have ha₁_norm : ‖a₁‖ ≤ 1 := by simpa [a₁] using hb₁_norm
  have hTa₁_s : (T a₁).1 s = 1 := by simp [a₁, hb₁_s]
  have ha₁_t : a₁.1 t = 1 := complex_eq_one_of_norm_le_one_of_re_eq_one
    ((norm_apply_le _ t).trans ha₁_norm) (by rw [← hre a₁, hTa₁_s, Complex.one_re])
  let r : ℂ := (T (Complex.I • a₁)).1 s; have hr_norm : ‖r‖ ≤ 1 := (norm_apply_le _ s).trans
    (by change ‖T (Complex.I • a₁)‖ ≤ 1
        rw [T.norm_map, norm_smul, Complex.norm_I, one_mul]; exact ha₁_norm)
  have hr_re : r.re = 0 := by rw [hre (Complex.I • a₁)]; simp [ha₁_t]
  have hscale (w : ℂ) : (T (w • a₁)).1 s = (w.re : ℂ) + (w.im : ℂ) * r := by
    have hdecomp : w • a₁ = w.re • a₁ + w.im • (Complex.I • a₁) := by
      ext x; change w * a₁.1 x = (w.re : ℂ) * a₁.1 x + (w.im : ℂ) * (Complex.I * a₁.1 x)
      calc w * a₁.1 x = ((w.re : ℂ) + (w.im : ℂ) * Complex.I) * a₁.1 x := by rw [Complex.re_add_im]
        _ = _ := by ring
    rw [hdecomp, map_add, map_smul T, map_smul T]
    change (w.re : ℝ) • (T a₁).1 s + (w.im : ℝ) • r = _; simp [hTa₁_s, Complex.real_smul]
  have heval (a : C0T X) : (T a).1 s = ((a.1 t).re : ℂ) + ((a.1 t).im : ℂ) * r := by
    have hdiff : (T (a - (a.1 t) • a₁)).1 s = 0 := hker _ (by simp [ha₁_t])
    have hsub_s : (T (a - (a.1 t) • a₁)).1 s = (T a).1 s - (T ((a.1 t) • a₁)).1 s := by
      rw [map_sub]; rfl
    rw [hsub_s, sub_eq_zero] at hdiff; rw [hdiff, hscale]
  let c₂ := T.symm (Complex.I • b₁); have hc₂_norm : ‖c₂‖ ≤ 1 := by
    rw [show ‖c₂‖ = ‖Complex.I • b₁‖ from T.symm.norm_map (Complex.I • b₁),
      norm_smul, Complex.norm_I, one_mul]; exact hb₁_norm
  have hc₂_im_le : |(c₂.1 t).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans ((norm_apply_le c₂ t).trans hc₂_norm)
  have hr_im_le : |r.im| ≤ 1 := (Complex.abs_im_le_norm r).trans hr_norm
  have him_prod : (c₂.1 t).im * r.im = 1 := by
    have hc := congrArg Complex.im (heval c₂)
    have hTc₂ : (T c₂).1 s = Complex.I := by simp [c₂, hb₁_s]
    rw [hTc₂, Complex.I_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hr_re, mul_zero, add_zero] at hc; exact hc.symm
  have hr_cases : r = Complex.I ∨ r = -Complex.I := by
    have habs : |(c₂.1 t).im| * |r.im| = 1 := by rw [← abs_mul, him_prod, abs_one]
    have hrim_abs : |r.im| = 1 := by nlinarith [abs_nonneg (c₂.1 t).im, abs_nonneg r.im]
    exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hrim_abs).elim
      (fun h1 ↦ Or.inl (Complex.ext hr_re h1))
      (fun hm1 ↦ Or.inr (Complex.ext (by simpa using hr_re) (by simpa using hm1)))
  have hTh1 (h : C0T X) (hht : h.1 t = 1) : (T h).1 s = 1 := by
    rcases hr_cases with hrI | hrmI
    · rw [heval h, hrI, Complex.re_add_im, hht]
    · rw [heval h, hrmI, hht]; simp
  refine ⟨t, ?_, fun t' ht' ↦ ?_⟩
  · rcases hr_cases with hrI | hrmI
    · left; intro a; rw [heval a, hrI, Complex.re_add_im]
    · right; intro a; rw [heval a, hrmI]; apply Complex.ext <;> simp
  · by_contra hne; by_cases horb : t' ∈ MulAction.orbit Circle t
    · rcases MulAction.mem_orbit_iff.mp horb with ⟨lam, rfl⟩
      have hlam1 : lam ≠ 1 := fun h1 ↦ hne (by simp [h1])
      obtain ⟨h, _, hht⟩ := ballFace_one_val (hfreeX t)
      have hlt : h.1 (lam • t) = (lam : ℂ) := by rw [c0t_smul_apply, hht, mul_one]
      have h1 := hTh1 h hht; rcases ht' with h1' | h2'
      · have hlam := h1' h; rw [h1, hlt] at hlam; exact hlam1 (Subtype.ext hlam.symm)
      · have hlam := h2' h; rw [h1, hlt] at hlam
        exact hlam1 (Subtype.ext (star_injective (by simpa using hlam.symm)))
    · obtain ⟨h, _, hht, hht'⟩ :=
        exists_circleZeroAtInfty_apply_eq_one_apply_eq_zero (hfreeX t) horb
      have h1 := hTh1 h hht; rcases ht' with h1' | h2'
      · rw [h1' h, hht'] at h1; exact one_ne_zero h1.symm
      · rw [h2' h, hht', star_zero] at h1; exact one_ne_zero h1.symm

private lemma realLinearIsometryEquiv_map_continuous
    {A B : Type*} [TopologicalSpace A] [MulAction Circle A]
    [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
    [MulAction Circle B] [ContinuousSMul Circle B]
    (hfreeB : ∀ t : B, ∀ lam : Circle, lam • t = t → lam = 1)
    (S : C0T B ≃ₗᵢ[ℝ] C0T A) (f : A → B)
    (hf : ∀ s : A, (∀ a : C0T B, (S a).1 s = a.1 (f s)) ∨
      (∀ a : C0T B, (S a).1 s = star (a.1 (f s)))) :
    Continuous f := by
  rw [continuous_iff_continuousAt]; intro s₀; rw [ContinuousAt, tendsto_nhds]; intro U hU ht₀U
  have hnbd := (continuous_smul.continuousAt (x := ((1 : Circle), f s₀))).preimage_mem_nhds
    (hU.mem_nhds (by simpa using ht₀U))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnbd; obtain ⟨O₀, hO₀, W₀, hW₀, hOW⟩ := hnbd
  obtain ⟨δ, hδ, hO₁_sub⟩ := Metric.mem_nhds_iff.mp hO₀
  obtain ⟨W₅, hW₅_sub, hW₅_open, ht₀W₅⟩ := mem_nhds_iff.mp hW₀
  let r : ℝ := min (δ / 2) (1 / 4); have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨a₁, ha₁_t₀, ha₁_supp⟩ :=
    exists_circleZeroAtInfty_eq_one_supp_orbit (hfreeB (f s₀)) hW₅_open ht₀W₅
  let W₆ : Set B := W₅ ∩ {y : B | ‖a₁.1 y - 1‖ < r}; have hW₆_open : IsOpen W₆ := hW₅_open.inter
    (isOpen_lt ((map_continuous a₁.1).sub continuous_const).norm continuous_const)
  obtain ⟨a₂, ha₂_t₀, ha₂_supp⟩ := exists_circleZeroAtInfty_eq_one_supp_orbit
    (hfreeB (f s₀)) hW₆_open ⟨ht₀W₅, by simp [ha₁_t₀, hr]⟩
  let V' : Set A := {s : A | ‖(S a₁).1 s - 1‖ < r} ∩ {s : A | ‖(S a₂).1 s - 1‖ < r}
  have hV'_open : IsOpen V' :=
    (isOpen_lt ((map_continuous (S a₁).1).sub continuous_const).norm continuous_const).inter
      (isOpen_lt ((map_continuous (S a₂).1).sub continuous_const).norm continuous_const)
  have hdist_star (z : ℂ) : ‖star z - 1‖ = ‖z - 1‖ := by simpa using Complex.norm_conj (z - 1)
  have hs₀V' : s₀ ∈ V' := ⟨by
    dsimp only [V', Set.mem_inter_iff, Set.mem_ofPred_eq]; rcases hf s₀ with h1 | h2
    · simp [h1 a₁, ha₁_t₀, hr]
    · rw [h2 a₁, hdist_star, ha₁_t₀]; simpa using hr, by
    dsimp only [V', Set.mem_inter_iff, Set.mem_ofPred_eq]; rcases hf s₀ with h1 | h2
    · simp [h1 a₂, ha₂_t₀, hr]
    · rw [h2 a₂, hdist_star, ha₂_t₀]; simpa using hr⟩
  refine Filter.mem_of_superset (hV'_open.mem_nhds hs₀V') fun s hs ↦ ?_
  have hfa₁ : ‖a₁.1 (f s) - 1‖ < r := by
    rcases hf s with h1 | h2; · simpa [h1 a₁] using hs.1
    · rw [← hdist_star, ← h2 a₁]; exact hs.1
  have hfa₂ : ‖a₂.1 (f s) - 1‖ < r := by
    rcases hf s with h1 | h2; · simpa [h1 a₂] using hs.2
    · rw [← hdist_star, ← h2 a₂]; exact hs.2
  have ha₂_ne : a₂.1 (f s) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, norm_neg, norm_one] at hfa₂; linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]
  obtain ⟨mu, y, hyW₆, hfs_eq⟩ := ha₂_supp (f s) ha₂_ne
  have hmu_norm : ‖(mu : ℂ) - 1‖ < δ := by
    have h1 : ‖(mu : ℂ) * a₁.1 y - 1‖ < r := by
      rw [← c0t_smul_apply a₁ mu y, ← hfs_eq]; exact hfa₁
    calc ‖(mu : ℂ) - 1‖
        = ‖((mu : ℂ) * a₁.1 y - 1) + (mu : ℂ) * (1 - a₁.1 y)‖ := by congr 1; ring
      _ ≤ ‖(mu : ℂ) * a₁.1 y - 1‖ + ‖(mu : ℂ) * (1 - a₁.1 y)‖ := norm_add_le _ _
      _ = ‖(mu : ℂ) * a₁.1 y - 1‖ + ‖a₁.1 y - 1‖ := by
          rw [norm_mul, Circle.norm_coe, one_mul, norm_sub_rev (1 : ℂ)]
      _ < r + r := add_lt_add h1 hyW₆.2
      _ ≤ δ := by linarith [min_le_left (δ / 2) (1 / 4 : ℝ)]
  have hmu_O₀ : mu ∈ O₀ := hO₁_sub (by
    rw [Metric.mem_ball]; change dist (mu : ℂ) ((1 : Circle) : ℂ) < δ
    rw [Complex.dist_eq, Circle.coe_one]; exact hmu_norm)
  change f s ∈ U; rw [hfs_eq]; exact hOW (Set.mk_mem_prod hmu_O₀ (hW₅_sub hyW₆.1))

/-- The `ℂ`-submodule of `C₀ᵀ(X)` consisting of functions vanishing on `S ⊆ X`. -/
def circleVanishSubmodule (X : Type*) [TopologicalSpace X] [MulAction Circle X] (S : Set X) :
    Submodule ℂ (circleZeroAtInftySubmodule X) where
  carrier := {a : circleZeroAtInftySubmodule X | ∀ t ∈ S, (a : C₀(X, ℂ)) t = 0}
  add_mem' ha hb t ht := by simp [ha t ht, hb t ht]
  zero_mem' t _ := by simp
  smul_mem' c a ha t ht := by
    change c * (a : C₀(X, ℂ)) t = 0
    rw [ha t ht, mul_zero]

@[simp]
theorem mem_circleVanishSubmodule_iff {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    {S : Set X} {a : circleZeroAtInftySubmodule X} :
    a ∈ circleVanishSubmodule X S ↔ ∀ t ∈ S, (a : C₀(X, ℂ)) t = 0 :=
  Iff.rfl

private lemma circleVanishSubmodule_compl_decomposition {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] [ContinuousSMul ℂ E] {X : Set E}
    (hX : IsPrincipalCircleBundle X) {D : Set X} (hD_clopen : IsClopen D)
    (hD_inv : let _ := hX.mulActionCircle
      ∀ (lam : Circle) {t : X}, t ∈ D → lam • t ∈ D) :
    let _ := hX.mulActionCircle
    (circleVanishSubmodule X Dᶜ).IsMSummand ∧ (circleVanishSubmodule X D).IsMSummand ∧
      IsCompl (circleVanishSubmodule X Dᶜ) (circleVanishSubmodule X D) ∧
      (∀ a₁ ∈ circleVanishSubmodule X Dᶜ, ∀ a₂ ∈ circleVanishSubmodule X D,
        ‖a₁ + a₂‖ = max ‖a₁‖ ‖a₂‖) := by
  classical
  let _ := hX.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hDc_inv : ∀ (lam : Circle) {t : X}, t ∈ Dᶜ → lam • t ∈ Dᶜ := fun lam t ht hmem ↦
    ht (by simpa [inv_smul_smul] using hD_inv lam⁻¹ hmem)
  have hM1 : (circleVanishSubmodule X Dᶜ).IsMSummand :=
    (isMSummand_circleZeroAtInfty_iff hX _).mpr ⟨Dᶜ, hD_clopen.compl, hDc_inv, rfl⟩
  have hM2 : (circleVanishSubmodule X D).IsMSummand :=
    (isMSummand_circleZeroAtInfty_iff hX _).mpr ⟨D, hD_clopen, hD_inv, rfl⟩
  have hcompl : IsCompl (circleVanishSubmodule X Dᶜ) (circleVanishSubmodule X D) := by
    refine isCompl_iff.mpr ⟨?_, ?_⟩
    · refine Submodule.disjoint_def.mpr fun a ha1 ha2 ↦ ?_
      ext t; by_cases ht : t ∈ D; · exact ha2 t ht
      · exact ha1 t ht
    · refine codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun a ↦ Submodule.mem_sup.mpr ?_)
      let f : X → ℂ := fun t ↦ if t ∈ D then a.1 t else 0
      have hf_cont : Continuous f := by
        have hunion : D ∪ Dᶜ = Set.univ := Set.union_compl_self D
        refine continuousOn_univ.mp (hunion ▸ ContinuousOn.union_of_isClosed
          ((map_continuous a.1).continuousOn.congr fun t (ht : t ∈ D) ↦ by simp [f, ht])
          ((continuousOn_const (c := (0 : ℂ))).congr fun t (ht : t ∈ Dᶜ) ↦ by
            simp [f, show t ∉ D from ht])
          hD_clopen.isClosed hD_clopen.compl.isClosed)
      have hf_cocomp : Filter.Tendsto f (Filter.cocompact X) (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [Metric.tendsto_nhds.mp
          (ZeroAtInftyContinuousMapClass.zero_at_infty a.1) ε hε] with t ht
        rw [dist_zero_right] at ht ⊢; dsimp [f]; split_ifs
        · exact ht
        · simpa using hε
      have hf_eqv : (⟨⟨f, hf_cont⟩, hf_cocomp⟩ : C₀(X, ℂ)) ∈ C0T X := by
        rw [mem_circleZeroAtInftySubmodule_iff]; intro lam t
        change f (lam • t) = (lam : ℂ) * f t
        by_cases ht : t ∈ D
        · simp [f, ht, hD_inv lam ht, c0t_smul_apply]
        · have hnt : lam • t ∉ D := hDc_inv lam ht
          simp [f, ht, hnt]
      let a₁ : C0T X := ⟨⟨⟨f, hf_cont⟩, hf_cocomp⟩, hf_eqv⟩
      refine ⟨a₁, fun t (ht : t ∈ Dᶜ) ↦ by change f t = 0; simp [f, show t ∉ D from ht],
        a - a₁, fun t ht ↦ ?_, add_sub_cancel a₁ a⟩
      change a.1 t - f t = 0; simp [f, ht]
  refine ⟨hM1, hM2, hcompl, fun a₁ ha₁ a₂ ha₂ ↦ le_antisymm ?_ (max_le ?_ ?_)⟩
  · refine norm_c0t_le (le_max_of_le_left (norm_nonneg a₁)) fun t ↦ ?_
    change ‖a₁.1 t + a₂.1 t‖ ≤ max ‖a₁‖ ‖a₂‖
    by_cases ht : t ∈ D
    · rw [ha₂ t ht, add_zero]; exact (norm_apply_le a₁ t).trans (le_max_left _ _)
    · rw [ha₁ t ht, zero_add]; exact (norm_apply_le a₂ t).trans (le_max_right _ _)
  · refine norm_c0t_le (norm_nonneg (a₁ + a₂)) fun t ↦ ?_
    by_cases ht : t ∈ D
    · have h1 : a₁.1 t = (a₁ + a₂).1 t := by
        change a₁.1 t = a₁.1 t + a₂.1 t; rw [ha₂ t ht, add_zero]
      rw [h1]; exact norm_apply_le (a₁ + a₂) t
    · rw [ha₁ t ht, norm_zero]; exact norm_nonneg _
  · refine norm_c0t_le (norm_nonneg (a₁ + a₂)) fun t ↦ ?_
    by_cases ht : t ∈ D
    · rw [ha₂ t ht, norm_zero]; exact norm_nonneg _
    · have h2 : a₂.1 t = (a₁ + a₂).1 t := by
        change a₂.1 t = a₁.1 t + a₂.1 t; rw [ha₁ t ht, zero_add]
      rw [h2]; exact norm_apply_le (a₁ + a₂) t

private lemma realLinearIsometryEquiv_moreover {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [TopologicalSpace E₁] [T2Space E₁] [ContinuousSMul ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    [TopologicalSpace E₂] {X : Set E₁} (hX : IsPrincipalCircleBundle X) {Y : Set E₂}
    (hY : IsPrincipalCircleBundle Y)
    (T : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X) ≃ₗᵢ[ℝ]
      (let _ := hY.mulActionCircle; circleZeroAtInftySubmodule Y))
    {D : Set X} {φ : Y ≃ₜ X} (hD_clopen : IsClopen D)
    (hD_inv : let _ := hX.mulActionCircle
      ∀ (lam : Circle) {t : X}, t ∈ D → lam • t ∈ D)
    (hT_lin : let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
      ∀ a : C0T X, ∀ s ∈ φ ⁻¹' D, (T a).1 s = a.1 (φ s))
    (hT_conj : let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
      ∀ a : C0T X, ∀ s ∉ φ ⁻¹' D, (T a).1 s = star (a.1 (φ s))) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    (∀ a ∈ circleVanishSubmodule X Dᶜ,
      T a ∈ circleVanishSubmodule Y (φ ⁻¹' D)ᶜ ∧ ∀ c : ℂ, T (c • a) = c • T a) ∧
    (∀ b ∈ circleVanishSubmodule Y (φ ⁻¹' D)ᶜ,
      ∃ a ∈ circleVanishSubmodule X Dᶜ, T a = b) ∧
    (∀ a ∈ circleVanishSubmodule X D,
      T a ∈ circleVanishSubmodule Y (φ ⁻¹' D) ∧ ∀ c : ℂ, T (c • a) = star c • T a) ∧
    (∀ b ∈ circleVanishSubmodule Y (φ ⁻¹' D),
      ∃ a ∈ circleVanishSubmodule X D, T a = b) ∧
    (circleVanishSubmodule X Dᶜ).IsMSummand ∧ (circleVanishSubmodule X D).IsMSummand ∧
    IsCompl (circleVanishSubmodule X Dᶜ) (circleVanishSubmodule X D) ∧
    (∀ a₁ ∈ circleVanishSubmodule X Dᶜ, ∀ a₂ ∈ circleVanishSubmodule X D,
      ‖a₁ + a₂‖ = max ‖a₁‖ ‖a₂‖) ∧
    (∀ a₁ ∈ circleVanishSubmodule X Dᶜ, ∀ a₂ ∈ circleVanishSubmodule X D,
      T (a₁ + a₂) = T a₁ + T a₂ ∧
        T a₁ ∈ circleVanishSubmodule Y (φ ⁻¹' D)ᶜ ∧
        T a₂ ∈ circleVanishSubmodule Y (φ ⁻¹' D)) := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have h1 : ∀ a ∈ circleVanishSubmodule X Dᶜ,
      T a ∈ circleVanishSubmodule Y (φ ⁻¹' D)ᶜ ∧ ∀ c : ℂ, T (c • a) = c • T a := by
    intro a ha
    have hmem : T a ∈ circleVanishSubmodule Y (φ ⁻¹' D)ᶜ := fun s hs ↦ by
      rw [hT_conj a s hs, ha (φ s) hs, star_zero]
    refine ⟨hmem, fun c ↦ ?_⟩
    ext s; change (T (c • a)).1 s = c * (T a).1 s
    by_cases hs : s ∈ φ ⁻¹' D
    · rw [hT_lin (c • a) s hs, hT_lin a s hs]; rfl
    · rw [hT_conj (c • a) s hs, hT_conj a s hs]
      change star (c * a.1 (φ s)) = c * star (a.1 (φ s))
      rw [ha (φ s) hs, mul_zero, star_zero, mul_zero]
  have h2 : ∀ a ∈ circleVanishSubmodule X D,
      T a ∈ circleVanishSubmodule Y (φ ⁻¹' D) ∧ ∀ c : ℂ, T (c • a) = star c • T a := by
    intro a ha
    have hmem : T a ∈ circleVanishSubmodule Y (φ ⁻¹' D) := fun s hs ↦ by
      rw [hT_lin a s hs, ha (φ s) hs]
    refine ⟨hmem, fun c ↦ ?_⟩
    ext s; change (T (c • a)).1 s = star c * (T a).1 s
    by_cases hs : s ∈ φ ⁻¹' D
    · rw [hT_lin (c • a) s hs, hT_lin a s hs]
      change c * a.1 (φ s) = star c * a.1 (φ s)
      rw [ha (φ s) hs, mul_zero, mul_zero]
    · rw [hT_conj (c • a) s hs, hT_conj a s hs]
      change star (c * a.1 (φ s)) = star c * star (a.1 (φ s))
      rw [star_mul, mul_comm]
  obtain ⟨hM1, hM2, hcompl, hmax⟩ := circleVanishSubmodule_compl_decomposition hX hD_clopen hD_inv
  refine ⟨h1, fun b hb ↦ ⟨T.symm b, fun t ht ↦ ?_, T.apply_symm_apply b⟩, h2,
    fun b hb ↦ ⟨T.symm b, fun t ht ↦ ?_, T.apply_symm_apply b⟩, hM1, hM2, hcompl, hmax,
    fun a₁ ha₁ a₂ ha₂ ↦ ⟨T.map_add a₁ a₂, (h1 a₁ ha₁).1, (h2 a₂ ha₂).1⟩⟩
  · have hs : φ.symm t ∉ φ ⁻¹' D := by simpa using ht
    have h0 := hT_conj (T.symm b) (φ.symm t) hs
    rw [T.apply_symm_apply, φ.apply_symm_apply, hb (φ.symm t) hs] at h0
    exact star_eq_zero.mp h0.symm
  · have hs : φ.symm t ∈ φ ⁻¹' D := by simpa using ht
    have h0 := hT_lin (T.symm b) (φ.symm t) hs
    rw [T.apply_symm_apply, φ.apply_symm_apply, hb (φ.symm t) hs] at h0
    exact h0.symm

/-- **Form of surjective real-linear isometries between abelian JB*-triples**
(`Lemma \ref{l form of surjective real linear isometries between abelian JBstar triples}`):
every surjective `ℝ`-linear isometry `T : C₀ᵀ(X) ≃ₗᵢ[ℝ] C₀ᵀ(Y)` between principal `𝕋`-bundles is
represented by a `𝕋`-invariant clopen decomposition `D ⊔ (X \ D)` and a homeomorphism `φ : Y ≃ₜ X`
that is `𝕋`-equivariant on `φ⁻¹(D)` and conjugate-`𝕋`-equivariant on `Y \ φ⁻¹(D)`, decomposing
`C₀ᵀ(X) = C₀ᵀ(D) ⊕^{ℓ∞} C₀ᵀ(X \ D)` into `M`-summands with `T = T₁ ⊕ T₂` complex-linear onto
`C₀ᵀ(φ⁻¹(D))` and conjugate-linear onto `C₀ᵀ(Y \ φ⁻¹(D))`. -/
theorem surjective_realLinearIsometryEquiv_circleZeroAtInfty
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁] [T2Space E₁]
    [ContinuousSMul ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂] [T2Space E₂]
    [ContinuousSMul ℂ E₂] {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (T : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X) ≃ₗᵢ[ℝ]
      (let _ := hY.mulActionCircle; circleZeroAtInftySubmodule Y)) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    ∃ (D : Set X) (φ : Y ≃ₜ X), IsClopen D ∧ (∀ (lam : Circle) {t : X}, t ∈ D → lam • t ∈ D) ∧
      IsClopen (φ ⁻¹' D) ∧
      (∀ (lam : Circle) {s : Y}, s ∈ φ ⁻¹' D → lam • s ∈ φ ⁻¹' D) ∧
      (∀ s ∈ φ ⁻¹' D, ∀ lam : Circle, φ (lam • s) = lam • φ s) ∧
      (∀ s ∉ φ ⁻¹' D, ∀ lam : Circle, φ (lam • s) = lam⁻¹ • φ s) ∧
      (∀ a : circleZeroAtInftySubmodule X, ∀ s ∈ φ ⁻¹' D,
        (T a : C₀(Y, ℂ)) s = (a : C₀(X, ℂ)) (φ s)) ∧
      (∀ a : circleZeroAtInftySubmodule X, ∀ s ∉ φ ⁻¹' D,
        (T a : C₀(Y, ℂ)) s = star ((a : C₀(X, ℂ)) (φ s))) ∧
      (∀ a ∈ circleVanishSubmodule X Dᶜ,
        T a ∈ circleVanishSubmodule Y (φ ⁻¹' D)ᶜ ∧ ∀ c : ℂ, T (c • a) = c • T a) ∧
      (∀ b ∈ circleVanishSubmodule Y (φ ⁻¹' D)ᶜ,
        ∃ a ∈ circleVanishSubmodule X Dᶜ, T a = b) ∧
      (∀ a ∈ circleVanishSubmodule X D,
        T a ∈ circleVanishSubmodule Y (φ ⁻¹' D) ∧ ∀ c : ℂ, T (c • a) = star c • T a) ∧
      (∀ b ∈ circleVanishSubmodule Y (φ ⁻¹' D),
        ∃ a ∈ circleVanishSubmodule X D, T a = b) ∧
      (circleVanishSubmodule X Dᶜ).IsMSummand ∧ (circleVanishSubmodule X D).IsMSummand ∧
      IsCompl (circleVanishSubmodule X Dᶜ) (circleVanishSubmodule X D) ∧
      (∀ a₁ ∈ circleVanishSubmodule X Dᶜ, ∀ a₂ ∈ circleVanishSubmodule X D,
        ‖a₁ + a₂‖ = max ‖a₁‖ ‖a₂‖) ∧
      (∀ a₁ ∈ circleVanishSubmodule X Dᶜ, ∀ a₂ ∈ circleVanishSubmodule X D,
        T (a₁ + a₂) = T a₁ + T a₂ ∧
          T a₁ ∈ circleVanishSubmodule Y (φ ⁻¹' D)ᶜ ∧
          T a₂ ∈ circleVanishSubmodule Y (φ ⁻¹' D)) := by
  classical
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have _ := hY.t2Space; have _ := hY.locallyCompactSpace; have _ := hY.continuousSMulCircle
  have hfreeX (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  have hfreeY (s : Y) (lam : Circle) (hlam : lam • s = s) : lam = 1 :=
    (hY.subtype_smul_eq_iff s).mp (by simpa using hlam)
  by_cases hY_empty : IsEmpty Y
  · have hX_empty : IsEmpty X := ⟨fun t ↦ by
      obtain ⟨h, _, h1⟩ := ballFace_one_val (hfreeX t); have hne : h ≠ 0 := fun h0 ↦ by
        rw [h0, ZeroMemClass.coe_zero, zero_apply] at h1; exact zero_ne_one h1
      exact (fun h0 : T h = 0 ↦ hne (T.injective (by simp [h0])))
        (by ext s; exact False.elim (hY_empty.false s))⟩
    let φ0 : Y ≃ₜ X := ⟨Equiv.equivOfIsEmpty Y X, continuous_of_discreteTopology,
      continuous_of_discreteTopology⟩
    have hpre0 : IsClopen (φ0 ⁻¹' (∅ : Set X)) := by rw [Set.preimage_empty]; exact isClopen_empty
    have hlin0 : ∀ a : C0T X, ∀ s ∈ φ0 ⁻¹' (∅ : Set X), (T a).1 s = a.1 (φ0 s) :=
      fun _ s ↦ False.elim (hY_empty.false s)
    have hconj0 : ∀ a : C0T X, ∀ s ∉ φ0 ⁻¹' (∅ : Set X), (T a).1 s = star (a.1 (φ0 s)) :=
      fun _ s ↦ False.elim (hY_empty.false s)
    refine ⟨∅, φ0, isClopen_empty, by simp, hpre0, by simp,
      fun s ↦ False.elim (hY_empty.false s), fun s ↦ False.elim (hY_empty.false s),
      hlin0, hconj0, realLinearIsometryEquiv_moreover hX hY T isClopen_empty (by simp) hlin0 hconj0⟩
  · have _ : Nonempty Y := not_isEmpty_iff.mp hY_empty
    have hX_ne : Nonempty X := by
      obtain ⟨s₀⟩ := ‹Nonempty Y›
      obtain ⟨t₀, _, _⟩ := realLinearIsometryEquiv_point_dichotomy hX hY T s₀; exact ⟨t₀⟩
    choose φ_fun hφ_spec hφ_uniq using realLinearIsometryEquiv_point_dichotomy hX hY T
    choose ψ_fun hψ_spec hψ_uniq using realLinearIsometryEquiv_point_dichotomy hY hX T.symm
    have hleft_inv (s : Y) : ψ_fun (φ_fun s) = s := by
      refine (hψ_uniq (φ_fun s) s ?_).symm; rcases hφ_spec s with h1 | h2
      · left; intro b; simpa using (h1 (T.symm b)).symm
      · right; intro b; simpa using congrArg star (h2 (T.symm b)).symm
    have hright_inv (t : X) : φ_fun (ψ_fun t) = t := by
      refine (hφ_uniq (ψ_fun t) t ?_).symm; rcases hψ_spec t with h1 | h2
      · left; intro a; simpa using (h1 (T a)).symm
      · right; intro a; simpa using congrArg star (h2 (T a)).symm
    let φ : Y ≃ₜ X :=
      { toFun := φ_fun, invFun := ψ_fun, left_inv := hleft_inv, right_inv := hright_inv
        continuous_toFun := realLinearIsometryEquiv_map_continuous hfreeX T φ_fun hφ_spec
        continuous_invFun := realLinearIsometryEquiv_map_continuous hfreeY T.symm ψ_fun hψ_spec }
    have hsmul (b : C0T X) (x : X) : (Complex.I • b).1 x = Complex.I * b.1 x := rfl
    let Dtilde : Set Y := {s : Y | ∀ a : C0T X, (T a).1 s = a.1 (φ s)}
    let Dconj : Set Y := {s : Y | ∀ a : C0T X, (T a).1 s = star (a.1 (φ s))}
    have hDt_closed : IsClosed Dtilde := by
      rw [show Dtilde = ⋂ a, {s : Y | (T a).1 s = a.1 (φ s)} by ext s; simp [Dtilde]]
      exact isClosed_iInter fun a ↦ isClosed_eq (map_continuous (T a).1)
        ((map_continuous a.1).comp φ.continuous)
    have hDc_closed : IsClosed Dconj := by
      rw [show Dconj = ⋂ a, {s : Y | (T a).1 s = star (a.1 (φ s))} by ext s; simp [Dconj]]
      exact isClosed_iInter fun a ↦ isClosed_eq (map_continuous (T a).1)
        (continuous_star.comp ((map_continuous a.1).comp φ.continuous))
    have hDt_compl : Dtildeᶜ = Dconj := by
      ext s; refine ⟨fun hs ↦ (hφ_spec s).resolve_left hs, fun hs_c hs ↦ ?_⟩
      obtain ⟨a, _, ha1⟩ := ballFace_one_val (hfreeX (φ s))
      have hI1 := hs (Complex.I • a); have hI2 := hs_c (Complex.I • a)
      rw [hI1, hsmul, ha1, mul_one, Complex.star_def, Complex.conj_I] at hI2
      simp [Complex.ext_iff] at hI2; norm_num at hI2
    have hDt_clopen : IsClopen Dtilde :=
      ⟨hDt_closed, by rw [← compl_compl Dtilde, hDt_compl]; exact hDc_closed.isOpen_compl⟩
    have hDt_inv_and_eq :
        (∀ (lam : Circle) {s : Y}, s ∈ Dtilde → lam • s ∈ Dtilde ∧ φ (lam • s) = lam • φ s) ∧
        (∀ (lam : Circle) {s : Y}, s ∉ Dtilde → lam • s ∉ Dtilde ∧ φ (lam • s) = lam⁻¹ • φ s) := by
      refine ⟨fun lam s hs ↦ ?_, fun lam s hs ↦ ?_⟩
      · obtain ⟨a₁, _, ha₁_val⟩ := ballFace_one_val (hfreeX (φ s))
        have hnot_conj : lam • s ∉ Dconj := fun hc ↦ by
          have h1 := hc a₁; rw [c0t_smul_apply (T a₁), hs a₁, ha₁_val, mul_one] at h1
          have h2 := hc (Complex.I • a₁)
          rw [c0t_smul_apply (T (Complex.I • a₁)), hs (Complex.I • a₁),
            hsmul, hsmul, ha₁_val, mul_one, star_mul, ← h1] at h2
          have hI : Complex.I = star Complex.I := mul_left_cancel₀ lam.coe_ne_zero h2
          rw [Complex.star_def, Complex.conj_I] at hI; simp [Complex.ext_iff] at hI; norm_num at hI
        have hls_Dt : lam • s ∈ Dtilde := by rw [← compl_compl Dtilde, hDt_compl]; exact hnot_conj
        refine ⟨hls_Dt, (hφ_uniq (lam • s) (lam • φ s) (Or.inl fun a ↦ ?_)).symm⟩
        rw [c0t_smul_apply (T a), hs a, c0t_smul_apply a]
      · have hs_c : s ∈ Dconj := hDt_compl ▸ hs
        obtain ⟨a₁, _, ha₁_val⟩ := ballFace_one_val (hfreeX (φ s))
        have hnot_Dt : lam • s ∉ Dtilde := fun hd ↦ by
          have h1 := hd a₁
          rw [c0t_smul_apply (T a₁), hs_c a₁, ha₁_val, star_one, mul_one] at h1
          have h2 := hd (Complex.I • a₁)
          rw [c0t_smul_apply (T (Complex.I • a₁)), hs_c (Complex.I • a₁),
            hsmul, hsmul, ha₁_val, mul_one, Complex.star_def, Complex.conj_I, ← h1] at h2
          have hI : -Complex.I = Complex.I :=
            mul_left_cancel₀ lam.coe_ne_zero (by linear_combination h2)
          simp [Complex.ext_iff] at hI; norm_num at hI
        refine ⟨hnot_Dt, (hφ_uniq (lam • s) (lam⁻¹ • φ s) (Or.inr fun a ↦ ?_)).symm⟩
        rw [c0t_smul_apply (T a), hs_c a, c0t_smul_apply a, star_mul,
          Circle.coe_inv_eq_conj, Complex.star_def, starRingEnd_self_apply, mul_comm]
    let D : Set X := φ '' Dtilde
    have hpreD : φ ⁻¹' D = Dtilde := φ.injective.preimage_image Dtilde
    have hD_clopen : IsClopen D := by
      rw [show D = φ.symm ⁻¹' Dtilde from Homeomorph.image_eq_preimage_symm φ Dtilde]
      exact hDt_clopen.preimage φ.symm.continuous
    have hD_inv : ∀ (lam : Circle) {t : X}, t ∈ D → lam • t ∈ D := by
      rintro lam _ ⟨s, hs, rfl⟩
      exact ⟨lam • s, (hDt_inv_and_eq.1 lam hs).1, (hDt_inv_and_eq.1 lam hs).2⟩
    have hT_lin : ∀ a : C0T X, ∀ s ∈ φ ⁻¹' D, (T a).1 s = a.1 (φ s) :=
      fun a s hs ↦ (hpreD ▸ hs) a
    have hT_conj : ∀ a : C0T X, ∀ s ∉ φ ⁻¹' D, (T a).1 s = star (a.1 (φ s)) :=
      fun a s hs ↦ (hDt_compl ▸ (show s ∈ Dtildeᶜ from fun h ↦ hs (hpreD ▸ h))) a
    refine ⟨D, φ, hD_clopen, hD_inv, hpreD ▸ hDt_clopen,
      fun lam {s} hs ↦ hpreD ▸ (hDt_inv_and_eq.1 lam (hpreD ▸ hs)).1,
      fun s hs lam ↦ (hDt_inv_and_eq.1 lam (hpreD ▸ hs)).2,
      fun s hs lam ↦ (hDt_inv_and_eq.2 lam (fun h ↦ hs (hpreD ▸ h))).2,
      hT_lin, hT_conj,
      realLinearIsometryEquiv_moreover hX hY T hD_clopen hD_inv hT_lin hT_conj⟩

/-- Counterexample showing that for a surjective real-linear isometry
`T : C₀ᵀ(X) ≃ₗᵢ[ℝ] C₀ᵀ(Y)`, the induced homeomorphism `φ : Y ≃ₜ X` is conjugate-`𝕋`-equivariant
on `Y \ φ⁻¹(D)` rather than globally `𝕋`-equivariant: on `X = Y = Circle ⊆ ℂ`, `(T a)(s) =
star (a (star s))` has `φ(s) = star s`, which is not `𝕋`-equivariant. -/
theorem not_circleEquivariant_global_counterexample :
    ∃ (X : Set ℂ) (hX : IsPrincipalCircleBundle X)
      (T : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X) ≃ₗᵢ[ℝ]
        (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)),
      let _ := hX.mulActionCircle
      ∀ (D : Set X) (φ : X ≃ₜ X), (∀ a : circleZeroAtInftySubmodule X, ∀ s ∈ φ ⁻¹' D,
          (T a : C₀(X, ℂ)) s = (a : C₀(X, ℂ)) (φ s)) →
        (∀ a : circleZeroAtInftySubmodule X, ∀ s ∉ φ ⁻¹' D,
          (T a : C₀(X, ℂ)) s = star ((a : C₀(X, ℂ)) (φ s))) →
        ¬ ∀ (lam : Circle) (s : X), φ (lam • s) = lam • φ s := by
  let X : Set ℂ := Metric.sphere (0 : ℂ) 1
  have hX : IsPrincipalCircleBundle X := isPrincipalCircleBundle_sphere_one
  let _ := hX.mulActionCircle
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let conjX : X → X := fun s ↦ ⟨star (s : ℂ), by simp [X]⟩
  have hconj_cont : Continuous conjX := (continuous_star.comp continuous_subtype_val).subtype_mk _
  let mapRaw (a : C0T X) : C0T X := circleZeroAtInfty_ofCompact (fun s ↦ star (a.1 (conjX s)))
    (continuous_star.comp ((map_continuous a.1).comp hconj_cont)) fun lam s ↦ by
      have hcs : conjX (lam • s) = lam⁻¹ • conjX s := by
        ext; change star ((lam : ℂ) * (s : ℂ)) = (lam⁻¹ : ℂ) * star (s : ℂ)
        exact circle_conj_mul lam (s : ℂ)
      rw [hcs, c0t_smul_apply a, star_mul,
        Circle.coe_inv_eq_conj, Complex.star_def, starRingEnd_self_apply, mul_comm]
  have hinv (a : C0T X) : mapRaw (mapRaw a) = a := by
    ext s; dsimp only [mapRaw]
    rw [circleZeroAtInfty_ofCompact_apply, circleZeroAtInfty_ofCompact_apply]
    have hcc : conjX (conjX s) = s := by ext; simp [conjX]
    rw [hcc, star_star]
  let T : C0T X ≃ₗᵢ[ℝ] C0T X :=
    { toFun := mapRaw, invFun := mapRaw, left_inv := hinv, right_inv := hinv
      map_add' := fun a b ↦ by
        ext s; change (mapRaw (a + b)).1 s = (mapRaw a).1 s + (mapRaw b).1 s
        dsimp only [mapRaw]; simp only [circleZeroAtInfty_ofCompact_apply]
        exact star_add _ _
      map_smul' := fun r a ↦ by
        ext s; change (mapRaw (r • a)).1 s = r • (mapRaw a).1 s
        dsimp only [mapRaw]; simp only [circleZeroAtInfty_ofCompact_apply]
        change star ((r : ℂ) * a.1 (conjX s)) = (r : ℂ) * star (a.1 (conjX s))
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      norm_map' := fun a ↦ by
        refine le_antisymm ?_ ?_
        · refine norm_c0t_le (norm_nonneg a) fun s ↦ ?_
          change ‖(mapRaw a).1 s‖ ≤ ‖a‖; dsimp only [mapRaw]
          rw [circleZeroAtInfty_ofCompact_apply, norm_star]; exact norm_apply_le a _
        · refine norm_c0t_le (norm_nonneg (mapRaw a)) fun s ↦ ?_
          have hss : a.1 s = star ((mapRaw a).1 (conjX s)) := by
            dsimp only [mapRaw]; rw [circleZeroAtInfty_ofCompact_apply, star_star]
            rw [show conjX (conjX s) = s by ext; simp [conjX]]
          change ‖a.1 s‖ ≤ ‖mapRaw a‖; rw [hss, norm_star]; exact norm_apply_le _ _ }
  refine ⟨X, hX, T, fun D φ hD hDc heq ↦ ?_⟩
  let a₀ : C0T X :=
    circleZeroAtInfty_ofCompact (fun s ↦ (s : ℂ)) continuous_subtype_val fun _ _ ↦ rfl
  let s₀ : X := ⟨1, by simp [X]⟩; let s₁ : X := ⟨Complex.I, by simp [X]⟩
  let lamI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hs₁_eq : s₁ = lamI • s₀ := by
    ext; change Complex.I = (lamI : ℂ) * 1; dsimp [lamI]; ring
  have hφs₀ : (φ s₀ : ℂ) = 1 := by
    have hT0 : (T a₀).1 s₀ = 1 := by
      change (mapRaw a₀).1 s₀ = 1; dsimp only [mapRaw, a₀]
      rw [circleZeroAtInfty_ofCompact_apply, circleZeroAtInfty_ofCompact_apply]
      dsimp [s₀, conjX]; simp
    by_cases hs₀D : s₀ ∈ φ ⁻¹' D
    · have h1 := hD a₀ s₀ hs₀D; rw [hT0] at h1
      simpa [a₀, circleZeroAtInfty_ofCompact_apply] using h1.symm
    · have h1 := hDc a₀ s₀ hs₀D; rw [hT0] at h1
      simpa [a₀, circleZeroAtInfty_ofCompact_apply] using congrArg star h1.symm
  have hφs₁ : (φ s₁ : ℂ) = Complex.I := by
    rw [hs₁_eq, heq lamI s₀]
    change (lamI : ℂ) * (φ s₀ : ℂ) = Complex.I; rw [hφs₀]; dsimp [lamI]; ring
  have hT_Ia₀ : (T (Complex.I • a₀)).1 s₁ = 1 := by
    change (mapRaw (Complex.I • a₀)).1 s₁ = 1; dsimp only [mapRaw]
    rw [circleZeroAtInfty_ofCompact_apply]
    change star (Complex.I * a₀.1 (conjX s₁)) = 1; dsimp only [a₀]
    rw [circleZeroAtInfty_ofCompact_apply]; simp [s₁, conjX]
  by_cases hs₁D : s₁ ∈ φ ⁻¹' D
  · have h1 := hD (Complex.I • a₀) s₁ hs₁D; rw [hT_Ia₀] at h1
    change (1 : ℂ) = Complex.I * a₀.1 (φ s₁) at h1; dsimp only [a₀] at h1
    rw [circleZeroAtInfty_ofCompact_apply, hφs₁, Complex.I_mul_I] at h1; norm_num at h1
  · have h1 := hDc (Complex.I • a₀) s₁ hs₁D; rw [hT_Ia₀] at h1
    change (1 : ℂ) = star (Complex.I * a₀.1 (φ s₁)) at h1; dsimp only [a₀] at h1
    rw [circleZeroAtInfty_ofCompact_apply, hφs₁, Complex.I_mul_I, star_neg, star_one] at h1
    norm_num at h1

end Papers.arxiv_2110_11120
