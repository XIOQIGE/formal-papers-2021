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
public import Papers.arxiv_2110_11120.BanachSphereFaces
public import Papers.arxiv_2110_11120.TripleFunctionalCalculus

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Order.Zorn

/-!
# Maximal Convex Subsets, Faces, and Non-Overlapping Sets in `C₀ᵀ(X)` (`arXiv:2110.11120`, §3)

Formalization of `Lemma \ref{l max convex susbsets of C0T}`,
`Corollary \ref{c first application of faces}`,
and maximal non-overlapping orbit slices `X₀` (`\eqref{eq unique labels for X0}`) from Section 3 of
Cueto-Avellaneda, Hirota, Miura, and Peralta (2021), *Exploring new solutions to Tingley's problem
for function algebras* (`arXiv:2110.11120`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_11120

open Filter Topology
open scoped Pointwise ZeroAtInfty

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

private lemma complex_eq_one_of_norm_le_one_of_re_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : z.re = 1) :
    z = 1 := by
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  exact Complex.ext hre (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))

/-! ### 1. Properties of evaluation faces `F_{t₀, μ}^X` -/

section EvaluationFaces

/-- Every element of `ballFace X t₀ mu` lies on the unit sphere `Metric.sphere (0 : C₀ᵀ(X)) 1`. -/
theorem ballFace_subset_sphere {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (t₀ : X) (mu : Circle) :
    ballFace X t₀ mu ⊆ Metric.sphere (0 : circleZeroAtInftySubmodule X) 1 := by
  rintro a ha; obtain ⟨hball, hval⟩ := mem_ballFace_iff.mp ha
  rw [mem_sphere_zero_iff_norm]
  have hle : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp hball
  have hge : 1 ≤ ‖a‖ := by
    calc (1 : ℝ) = ‖(mu : ℂ)‖ := (Circle.norm_coe mu).symm
      _ = ‖a.1 t₀‖ := by rw [hval]
      _ ≤ ‖a‖ := norm_apply_le a t₀
  exact le_antisymm hle hge

/-- `ballFace X t₀ mu` is convex. -/
theorem convex_ballFace {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (t₀ : X) (mu : Circle) : Convex ℝ (ballFace X t₀ mu) := by
  rintro a ha b hb r₁ r₂ hr₁ hr₂ hrsum
  obtain ⟨ha_ball, ha_val⟩ := mem_ballFace_iff.mp ha
  obtain ⟨hb_ball, hb_val⟩ := mem_ballFace_iff.mp hb
  refine mem_ballFace_iff.mpr ⟨(convex_closedBall (0 : C0T X) 1) ha_ball hb_ball hr₁ hr₂ hrsum, ?_⟩
  change r₁ • a.1 t₀ + r₂ • b.1 t₀ = (mu : ℂ)
  rw [ha_val, hb_val, Complex.real_smul, Complex.real_smul, ← add_mul]
  have hrsumC : (r₁ : ℂ) + (r₂ : ℂ) = 1 := by exact_mod_cast hrsum
  rw [hrsumC, one_mul]

/-- Orbit scaling identity `F_{λ t₀, λ μ}^X = F_{t₀, μ}^X`. -/
theorem ballFace_smul {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (t₀ : X) (lam mu : Circle) : ballFace X (lam • t₀) (lam * mu) = ballFace X t₀ mu := by
  ext a; simp only [mem_ballFace_iff, c0t_smul_apply, Circle.coe_mul]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ mul_left_cancel₀ lam.coe_ne_zero h, fun h ↦ by rw [h]⟩

/-- Orbit-reduction identity `F_{s, μ}^X = F_{μ⁻¹ • s, 1}^X`. -/
theorem ballFace_eq_ballFace_one {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (s : X) (mu : Circle) : ballFace X s mu = ballFace X (mu⁻¹ • s) 1 := by
  have h := ballFace_smul (mu⁻¹ • s) mu 1
  rw [smul_inv_smul, mul_one] at h
  exact h

/-- Negation identity `-F_{t₀, μ}^X = F_{t₀, -μ}^X`. -/
theorem neg_ballFace {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (t₀ : X) (mu : Circle) : -(ballFace X t₀ mu) = ballFace X t₀ (-mu) := by
  ext a
  have hcoe : ((-a : C0T X) : C₀(X, ℂ)) t₀ = -(a : C₀(X, ℂ)) t₀ := rfl
  simp only [Set.mem_neg, mem_ballFace_iff, mem_closedBall_zero_iff, norm_neg, hcoe,
    Circle.coe_neg, neg_eq_iff_eq_neg]

/-- Equality of evaluation faces at free-orbit points determines the point-circle pair up to the
`𝕋`-action: `F_{t₁, μ₁}^X = F_{t₂, μ₂}^X` iff `t₂ = (μ₂ * μ₁⁻¹) • t₁`. -/
theorem ballFace_eq_iff_smul {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [T2Space E] [ContinuousSMul ℂ E] {X : Set E} (hX : IsPrincipalCircleBundle X)
    (t₁ t₂ : X) (mu₁ mu₂ : Circle) :
    let _ := hX.mulActionCircle
    ballFace X t₁ mu₁ = ballFace X t₂ mu₂ ↔ t₂ = (mu₂ * mu₁⁻¹) • t₁ := by
  let _ := hX.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hfree (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  constructor
  · intro heq
    by_cases horb : t₂ ∈ MulAction.orbit Circle t₁
    · rcases MulAction.mem_orbit_iff.mp horb with ⟨lam, rfl⟩
      obtain ⟨a, ha⟩ := ballFace_nonempty (hfree t₁) mu₁
      have ha₂ : a ∈ ballFace X (lam • t₁) mu₂ := heq ▸ ha
      have h1 := (mem_ballFace_iff.mp ha).2
      have h2 := (mem_ballFace_iff.mp ha₂).2
      rw [c0t_smul_apply, h1] at h2
      have hlam_eq : lam = mu₂ * mu₁⁻¹ := Subtype.ext (by
        calc (lam : ℂ) = ((lam : ℂ) * (mu₁ : ℂ)) * (mu₁ : ℂ)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ mu₁.coe_ne_zero, mul_one]
          _ = (mu₂ : ℂ) * (mu₁ : ℂ)⁻¹ := by rw [h2]
          _ = ((mu₂ * mu₁⁻¹ : Circle) : ℂ) := by rw [Circle.coe_mul, Circle.coe_inv])
      rw [hlam_eq]
    · obtain ⟨h, hh_norm, hht₁, hht₂⟩ :=
        exists_circleZeroAtInfty_apply_eq_one_apply_eq_zero (hfree t₁) horb
      have hmem₁ : (mu₁ : ℂ) • h ∈ ballFace X t₁ mu₁ := mem_ballFace_iff.mpr
        ⟨mem_closedBall_zero_iff.mpr
            (by rw [norm_smul, Circle.norm_coe, one_mul]; exact hh_norm.le),
          by simp [hht₁]⟩
      have hmem₂ : (mu₁ : ℂ) • h ∈ ballFace X t₂ mu₂ := heq ▸ hmem₁
      have hval := (mem_ballFace_iff.mp hmem₂).2
      change (mu₁ : ℂ) * h.1 t₂ = (mu₂ : ℂ) at hval
      rw [hht₂, mul_zero] at hval
      exact False.elim (mu₂.coe_ne_zero hval.symm)
  · rintro rfl
    have heq := ballFace_smul t₁ (mu₂ * mu₁⁻¹) mu₁
    simpa [mul_assoc] using heq.symm

/-- Equality of `1`-evaluation faces `F_{s₁, 1}^X = F_{s₂, 1}^X` forces `s₁ = s₂`. -/
theorem ballFace_one_eq_iff {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [T2Space E] [ContinuousSMul ℂ E] {X : Set E} (hX : IsPrincipalCircleBundle X)
    (s₁ s₂ : X) :
    let _ := hX.mulActionCircle
    ballFace X s₁ 1 = ballFace X s₂ 1 ↔ s₁ = s₂ := by
  let _ := hX.mulActionCircle
  simpa [eq_comm] using ballFace_eq_iff_smul hX s₁ s₂ 1 1

end EvaluationFaces

/-! ### 2. Classification of maximal convex subsets of `S(C₀ᵀ(X))` -/

section MaximalConvexClassification

private noncomputable def affineFaceKernel (δ : ℝ) (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    circleZeroAtInftySubmodule (Metric.closedBall (0 : ℂ) 1) := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let prof : ℝ → ℂ := fun r ↦ if r ≤ δ then 0 else (((r - δ) / (1 - δ) : ℝ) : ℂ)
  have hprof_cont : Continuous prof := by
    have h1 : Continuous fun r : ℝ ↦ (((r - δ) / (1 - δ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div_const (1 - δ))
    refine continuousOn_univ.mp ((Set.Iic_union_Ici (a := δ)) ▸ ContinuousOn.union_of_isClosed
      ((continuousOn_const (c := (0 : ℂ))).congr fun r (hr : r ≤ δ) ↦ by simp [prof, hr])
      (h1.continuousOn.congr fun r (hr : δ ≤ r) ↦ by
        dsimp [prof]; split_ifs with hle; · simp [le_antisymm hle hr]
        · rfl)
      isClosed_Iic isClosed_Ici)
  let raw : Metric.closedBall (0 : ℂ) 1 → ℂ := fun ζ ↦
    if ‖(ζ : ℂ)‖ ≤ δ then 0 else ((‖(ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * (ζ : ℂ) * prof ‖(ζ : ℂ)‖
  have hraw_cont : Continuous raw := by
    have hunion : {ζ : Metric.closedBall (0 : ℂ) 1 | ‖(ζ : ℂ)‖ ≤ δ} ∪
        {ζ : Metric.closedBall (0 : ℂ) 1 | δ ≤ ‖(ζ : ℂ)‖} = Set.univ := by
      ext ζ; simp [le_total ‖(ζ : ℂ)‖ δ]
    refine continuousOn_univ.mp (hunion ▸ ContinuousOn.union_of_isClosed
      (continuousOn_const.congr fun ζ (hζ : ‖(ζ : ℂ)‖ ≤ δ) ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hζ h)
      ((((Complex.continuous_ofReal.comp_continuousOn
          ((continuous_subtype_val.norm.continuousOn).inv₀
            fun ζ (hζ : δ ≤ ‖(ζ : ℂ)‖) ↦ ne_of_gt (lt_of_lt_of_le hδ0 hζ))).mul
          continuous_subtype_val.continuousOn).mul
          (hprof_cont.comp continuous_subtype_val.norm).continuousOn).congr
        fun ζ (hζ : δ ≤ ‖(ζ : ℂ)‖) ↦ by
          dsimp [raw]; split_ifs with hle
          · have heq : ‖(ζ : ℂ)‖ = δ := le_antisymm hle hζ
            simp [prof, heq]
          · rfl)
      (isClosed_le continuous_subtype_val.norm continuous_const)
      (isClosed_le continuous_const continuous_subtype_val.norm))
  refine circleZeroAtInfty_ofCompact raw hraw_cont fun lam ζ ↦ ?_
  have hnorm : ‖((lam • ζ : Metric.closedBall (0 : ℂ) 1) : ℂ)‖ = ‖(ζ : ℂ)‖ := by
    change ‖(lam : ℂ) * (ζ : ℂ)‖ = ‖(ζ : ℂ)‖; rw [norm_mul, Circle.norm_coe, one_mul]
  dsimp [raw]; rw [hnorm]; split_ifs
  · simp
  · change ((‖(ζ : ℂ)‖⁻¹ : ℝ) : ℂ) * ((lam : ℂ) * (ζ : ℂ)) * prof ‖(ζ : ℂ)‖ = _; ring

private lemma norm_affineFaceKernel_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖affineFaceKernel δ hδ0 hδ1‖ ≤ 1 := by
  refine norm_c0t_le zero_le_one fun ζ ↦ ?_
  rw [affineFaceKernel, circleZeroAtInfty_ofCompact_apply]
  dsimp; split_ifs with hle
  · simp
  · have hpos : 0 < ‖(ζ : ℂ)‖ := lt_of_lt_of_le hδ0 (not_le.mp hle).le
    have hle1 : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp ζ.2
    have hprof : ‖(((‖(ζ : ℂ)‖ - δ) / (1 - δ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
      exact (div_le_one (by linarith)).mpr (by linarith)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne', one_mul]
    simpa [hle] using hprof

private lemma affineFaceKernel_circle {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (z : Circle) :
    (affineFaceKernel δ hδ0 hδ1 : C₀(Metric.closedBall (0 : ℂ) 1, ℂ)) ⟨(z : ℂ), by simp⟩ =
      (z : ℂ) := by
  rw [affineFaceKernel, circleZeroAtInfty_ofCompact_apply]
  have hz1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  dsimp
  rw [hz1, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hδ1)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hδ1))]
  have h1d : 1 - δ ≠ 0 := by linarith
  simp [div_self h1d]

private lemma complex_eq_of_norm_half_add_eq_one {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = 1)
    (havg : ‖(1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w‖ = 1) : z = w := by
  have hzw2 : ‖z + w‖ = 2 := by
    have h2 : z + w = (2 : ℝ) • ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w) := by
      simp only [smul_add, smul_smul]; norm_num
    rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num), havg, mul_one]
  have hpar := parallelogram_law_with_norm ℝ z w
  have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have h2 : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
  have h3 : ‖z + w‖ ^ 2 = 4 := by rw [hzw2]; norm_num
  have hsub_sq : ‖z - w‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖z - w‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsub_sq (sq_nonneg _))))

/-- Every evaluation face `F_{t₀, μ}^X` on a principal `𝕋`-bundle `X` is a maximal convex subset
of the unit sphere `S(C₀ᵀ(X))` (`Lemma \ref{l max convex susbsets of C0T}`, first direction). -/
theorem ballFace_isMaximalConvexSphere {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] [ContinuousSMul ℂ E] {X : Set E}
    (hX : IsPrincipalCircleBundle X) (t₀ : X) (mu : Circle) :
    let _ := hX.mulActionCircle
    IsMaximalConvexSphere (circleZeroAtInftySubmodule X) (ballFace X t₀ mu) := by
  let _ := hX.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hfree (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  have _ : Nontrivial (C0T X) := nontrivial_circleZeroAtInfty_of_free (hfree t₀)
  rw [isMaximalConvexSphere_def]
  refine ⟨⟨ballFace_subset_sphere t₀ mu, convex_ballFace t₀ mu⟩, fun M ⟨hM_sph, hM_conv⟩ hsub ↦ ?_⟩
  obtain ⟨M', hMM', hM'⟩ := exists_isMaximalConvexSphere_superset hM_sph hM_conv
  have hM'_face : IsMaximalClosedProperFace (C0T X) M' :=
    (isMaximalConvexSphere_iff_isMaximalClosedProperFace M').mp hM'
  rw [isMaximalConvexSphere_def] at hM'
  rw [isMaximalClosedProperFace_def] at hM'_face
  obtain ⟨b, hb⟩ := ballFace_nonempty (hfree t₀) mu
  intro a haM; by_contra haF
  have ha_ball : a ∈ Metric.closedBall (0 : C0T X) 1 :=
    mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp (hM_sph haM)).le
  have ha_ne : a.1 t₀ ≠ (mu : ℂ) := fun heq ↦ haF (mem_ballFace_iff.mpr ⟨ha_ball, heq⟩)
  let c : C0T X := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hcM' : c ∈ M' := hMM' (hM_conv haM (hsub hb) (by norm_num) (by norm_num) (by norm_num))
  have hc_lt : ‖c.1 t₀‖ < 1 := by
    have hle : ‖c.1 t₀‖ ≤ 1 := (norm_apply_le c t₀).trans
      (mem_sphere_zero_iff_norm.mp (hM'.1.1 hcM')).le
    refine lt_of_le_of_ne hle fun hnorm ↦ ha_ne ?_
    have h1 := complex_eq_of_norm_half_add_eq_one (w := b.1 t₀)
      ((norm_apply_le a t₀).trans (mem_closedBall_zero_iff.mp ha_ball))
      (by rw [(mem_ballFace_iff.mp hb).2, Circle.norm_coe])
      (by simpa [c] using hnorm)
    rwa [(mem_ballFace_iff.mp hb).2] at h1
  set δ : ℝ := (1 + ‖c.1 t₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by linarith [norm_nonneg (c.1 t₀), hδ_def]
  have hδ1 : δ < 1 := by linarith [hδ_def]
  have hc_lt_δ : ‖c.1 t₀‖ < δ := by linarith [hδ_def]
  let U : Set X := {t : X | ‖c.1 t‖ < δ}
  have hU_open : IsOpen U := isOpen_lt (map_continuous c.1).norm continuous_const
  have hU_inv : ∀ (lam : Circle) {t : X}, t ∈ U → lam • t ∈ U := fun lam t ht ↦ by
    change ‖c.1 (lam • t)‖ < δ; rw [c0t_smul_apply, norm_mul, Circle.norm_coe, one_mul]; exact ht
  obtain ⟨W, K, hW_open, ht₀W, hW_inv, hK_comp, hWK, hKU⟩ :=
    exists_circleInvariant_nhd_between hU_open hc_lt_δ hU_inv
  obtain ⟨h₀, hh₀_norm, hh₀_t₀, hh₀_W⟩ :=
    urysohn_circleZeroAtInfty (hfree t₀) hW_open ht₀W hW_inv hK_comp hWK
  let h : C0T X := (mu : ℂ) • h₀
  have hh_mem : h ∈ M' := hMM' (hsub (mem_ballFace_iff.mpr
    ⟨mem_closedBall_zero_iff.mpr (by rw [norm_smul, Circle.norm_coe, one_mul]; exact hh₀_norm),
      by simp [h, hh₀_t₀]⟩))
  have hh_norm : ‖h‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp (hM'.1.1 hh_mem)).le
  have hh_compl : ∀ t ∉ U, h.1 t = 0 := fun t htU ↦ by
    change (mu : ℂ) * h₀.1 t = 0; rw [hh₀_W t fun htW ↦ htU (hKU (hWK htW)), mul_zero]
  let k := affineFaceKernel δ hδ0 hδ1
  let kc : C0T X := tripleFuncCalc k c
  have hkc_mem : kc ∈ M' := tripleFuncCalc_mem_face_of_norm_le_one hX hM'_face.1.1 hM'_face.1.2.1
    (norm_affineFaceKernel_le_one hδ0 hδ1) (affineFaceKernel_circle hδ0 hδ1) hcM'
  have hkc_norm : ‖kc‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp (hM'.1.1 hkc_mem)).le
  have hkc_U : ∀ t ∈ U, kc.1 t = 0 := fun t htU ↦ by
    have hc_norm : ‖c‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp (hM'.1.1 hcM')).le
    rw [tripleFuncCalc_apply k hc_norm t]; dsimp only [k]
    rw [affineFaceKernel, circleZeroAtInfty_ofCompact_apply]
    have hct : ‖c.1 t‖ ≤ δ := le_of_lt htU
    change (if ‖c.1 t‖ ≤ δ then (0 : ℂ) else _) = 0; simp [hct]
  let d : C0T X := (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • kc
  have hd_mem : d ∈ M' := hM'.1.2 hh_mem hkc_mem (by norm_num) (by norm_num) (by norm_num)
  have hd_norm : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp (hM'.1.1 hd_mem)
  have hd_le : ‖d‖ ≤ 1 / 2 := norm_c0t_le (by norm_num) fun t ↦ by
    change ‖(1 / 2 : ℝ) • h.1 t + (1 / 2 : ℝ) • kc.1 t‖ ≤ 1 / 2
    by_cases htU : t ∈ U
    · rw [hkc_U t htU, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_apply_le h t]
    · rw [hh_compl t htU, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_apply_le kc t]
  linarith

/-- **Classification of maximal convex subsets of `S(C₀ᵀ(X))`**
(`Lemma \ref{l max convex susbsets of C0T}`, `main.tex:1243–1250`): for a nonempty principal
`𝕋`-bundle `X`, a subset `M ⊆ C₀ᵀ(X)` is a maximal convex subset of `S(C₀ᵀ(X))` (equivalently,
a maximal norm-closed proper face of `B_{C₀ᵀ(X)}`) if and only if `M = ballFace X t₀ mu` for some
`t₀ ∈ X` and `mu ∈ 𝕋`. -/
theorem isMaximalConvexSphere_circleZeroAtInfty_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] [ContinuousSMul ℂ E] {X : Set E}
    (hX : IsPrincipalCircleBundle X) [Nonempty X]
    (M : Set (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)) :
    let _ := hX.mulActionCircle
    IsMaximalConvexSphere (circleZeroAtInftySubmodule X) M ↔
      ∃ (t₀ : X) (mu : Circle), M = ballFace X t₀ mu := by
  let _ := hX.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hfree (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  obtain ⟨t_any⟩ := ‹Nonempty X›
  have _ : Nontrivial (C0T X) := nontrivial_circleZeroAtInfty_of_free (hfree t_any)
  constructor
  · intro hM
    have hM_face := (isMaximalConvexSphere_iff_isMaximalClosedProperFace M).mp hM
    rw [isMaximalConvexSphere_def] at hM
    have hM_ne : M.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨b, hb⟩ := ballFace_nonempty (hfree t_any) 1
      have hmax := ballFace_isMaximalConvexSphere hX t_any 1
      rw [isMaximalConvexSphere_def] at hmax
      have hsub := hM.2 hmax.1 (by simp [hemp])
      have : b ∈ (∅ : Set (C0T X)) := hemp ▸ hsub hb; simp at this
    obtain ⟨ψ, hψ, hM_supp⟩ := convex_unitSphere_exists_supporting_functional hM.1.1 hM_ne hM.1.2
    let Ψ : StrongDual ℂ (C0T X) := StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) ψ
    have hΨ_norm : ‖Ψ‖ = 1 := by simp [Ψ, hψ]
    have hΨ_eval (a : C0T X) (ha : a ∈ M) : Ψ a = 1 := by
      refine complex_eq_one_of_norm_le_one_of_re_eq_one ?_ ?_
      · calc ‖Ψ a‖ ≤ ‖Ψ‖ * ‖a‖ := Ψ.le_opNorm a
          _ = 1 * 1 := by rw [hΨ_norm, mem_sphere_zero_iff_norm.mp (hM.1.1 ha)]
          _ = 1 := mul_one 1
      · have hre : (Ψ a).re = ψ a := by
          change RCLike.re ((StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) ψ) a) = ψ a
          rw [StrongDual.extendRCLikeₗᵢ_apply, StrongDual.re_extendRCLike_apply]
        rw [hre]; exact (hM_supp ha).2
    let K : Set (StrongDual ℂ (C0T X)) := {φ | ‖φ‖ ≤ 1 ∧ ∀ a ∈ M, φ a = 1}
    let Kw : Set (WeakDual ℂ (C0T X)) := WeakDual.toStrongDual ⁻¹' K
    have hKw_eq : Kw = (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (C0T X)) 1) ∩
        ⋂ a : M, {φ : WeakDual ℂ (C0T X) | WeakDual.toStrongDual φ a.1 = 1} := by
      ext φ; simp only [Kw, K, Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall,
        dist_zero_right, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
    have hKw_comp : IsCompact Kw := by
      rw [hKw_eq]; refine (WeakDual.isCompact_closedBall (0 : StrongDual ℂ (C0T X)) 1).inter_right
        (isClosed_iInter fun a ↦ ?_)
      simpa only [WeakDual.toStrongDual_apply] using
        isClosed_eq (WeakDual.eval_continuous a.1) continuous_const
    have _ : LocallyConvexSpace ℝ (WeakDual ℂ (C0T X)) := WeakBilin.locallyConvexSpace
    obtain ⟨φw, hφw_ext⟩ :=
      hKw_comp.extremePoints_nonempty ⟨StrongDual.toWeakDual Ψ, hΨ_norm.le, hΨ_eval⟩
    let φ₀ : StrongDual ℂ (C0T X) := WeakDual.toStrongDual φw
    have hφ₀_K : φ₀ ∈ K := hφw_ext.1
    have hφ₀_ext : φ₀ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ (C0T X)) 1) := by
      refine mem_extremePoints_iff_left.mpr ⟨mem_closedBall_zero_iff.mpr hφ₀_K.1, ?_⟩
      rintro φ₁ hφ₁ φ₂ hφ₂ ⟨r₁, r₂, hr₁, hr₂, hrsum, hcomb⟩
      rw [mem_closedBall_zero_iff] at hφ₁ hφ₂
      have hK_pair : φ₁ ∈ K ∧ φ₂ ∈ K := by
        refine ⟨⟨hφ₁, fun a ha ↦ ?_⟩, ⟨hφ₂, fun a ha ↦ ?_⟩⟩
        · have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hM.1.1 ha)
          have h1 : ‖φ₁ a‖ ≤ 1 := (φ₁.le_opNorm a).trans (by rw [ha1, mul_one]; exact hφ₁)
          have h2 : ‖φ₂ a‖ ≤ 1 := (φ₂.le_opNorm a).trans (by rw [ha1, mul_one]; exact hφ₂)
          have hre1 := (Complex.re_le_norm (φ₁ a)).trans h1
          have hre2 := (Complex.re_le_norm (φ₂ a)).trans h2
          have hsum_re : r₁ * (φ₁ a).re + r₂ * (φ₂ a).re = 1 := by
            have := congrArg Complex.re (DFunLike.congr_fun hcomb a)
            simpa [hφ₀_K.2 a ha] using this
          exact complex_eq_one_of_norm_le_one_of_re_eq_one h1 (by nlinarith)
        · have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hM.1.1 ha)
          have h1 : ‖φ₁ a‖ ≤ 1 := (φ₁.le_opNorm a).trans (by rw [ha1, mul_one]; exact hφ₁)
          have h2 : ‖φ₂ a‖ ≤ 1 := (φ₂.le_opNorm a).trans (by rw [ha1, mul_one]; exact hφ₂)
          have hre1 := (Complex.re_le_norm (φ₁ a)).trans h1
          have hre2 := (Complex.re_le_norm (φ₂ a)).trans h2
          have hsum_re : r₁ * (φ₁ a).re + r₂ * (φ₂ a).re = 1 := by
            have := congrArg Complex.re (DFunLike.congr_fun hcomb a)
            simpa [hφ₀_K.2 a ha] using this
          exact complex_eq_one_of_norm_le_one_of_re_eq_one h2 (by nlinarith)
      have hw1 := (mem_extremePoints_iff_left.mp hφw_ext).2 (StrongDual.toWeakDual φ₁) hK_pair.1
        (StrongDual.toWeakDual φ₂) hK_pair.2
        ⟨r₁, r₂, hr₁, hr₂, hrsum, congrArg StrongDual.toWeakDual hcomb⟩
      exact congrArg WeakDual.toStrongDual hw1
    obtain ⟨t₀, _, ht₀_eq⟩ :=
      (mem_extremePoints_dual_closedBall_circleZeroAtInfty_iff X).mp hφ₀_ext
    have hM_sub : M ⊆ ballFace X t₀ 1 := fun a ha ↦ mem_ballFace_iff.mpr
      ⟨mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp (hM.1.1 ha)).le, by
        simpa [ht₀_eq, circleEvalCLM_apply] using hφ₀_K.2 a ha⟩
    exact ⟨t₀, 1, Set.Subset.antisymm hM_sub
      (hM.2 ⟨ballFace_subset_sphere t₀ 1, convex_ballFace t₀ 1⟩ hM_sub)⟩
  · rintro ⟨t₀, mu, rfl⟩; exact ballFace_isMaximalConvexSphere hX t₀ mu

/-- `Corollary \ref{c first application of faces}`: any surjective sphere isometry
`Δ : S(C₀ᵀ(X)) ≃ᵢ S(C₀ᵀ(Y))` maps every evaluation face `F_{t₀, μ}^X` onto an evaluation face
`F_{s₀, ν}^Y`. -/
theorem sphere_isometry_map_ballFace {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [TopologicalSpace E₁] [T2Space E₁] [ContinuousSMul ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    [TopologicalSpace E₂] [T2Space E₂] [ContinuousSMul ℂ E₂] {X : Set E₁}
    (hX : IsPrincipalCircleBundle X) {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    (t₀ : X) (mu : Circle) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    ∃ (s₀ : Y) (nu : Circle), sphereImg Δ (ballFace X t₀ mu) = ballFace Y s₀ nu := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hfreeX (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  obtain ⟨a₀, ha₀⟩ := ballFace_nonempty (hfreeX t₀) mu
  let u₀ : Metric.sphere (0 : C0T X) 1 := ⟨a₀, ballFace_subset_sphere t₀ mu ha₀⟩
  have hY_ne : Nonempty Y := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have h0 : ((Δ u₀ : C0T Y) : C₀(Y, ℂ)) = 0 := by ext s; exact False.elim (hemp.false s)
    have hn : ‖(Δ u₀ : C0T Y)‖ = 0 := by
      change ‖((Δ u₀ : C0T Y) : C₀(Y, ℂ))‖ = 0; rw [h0, norm_zero]
    have h1 : (1 : ℝ) = 0 := (mem_sphere_zero_iff_norm.mp (Δ u₀).2).symm.trans hn
    norm_num at h1
  have hMax := (sphereImg_isMaximalConvexSphere_iff Δ (ballFace_subset_sphere t₀ mu)).mp
    (ballFace_isMaximalConvexSphere hX t₀ mu)
  exact (isMaximalConvexSphere_circleZeroAtInfty_iff hY _).mp hMax

end MaximalConvexClassification

/-! ### 3. Maximal non-overlapping subsets `X₀` and unique orbit labels -/

section NonOverlapping

/-- Every nonempty `𝕋`-space `X` admits a maximal non-overlapping subset `X₀ ⊆ X`. -/
theorem exists_isMaximalNonOverlapping {X : Type*} [MulAction Circle X] [Nonempty X] :
    ∃ X₀ : Set X, IsMaximalNonOverlapping X₀ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hx₀ : IsNonOverlapping ({x₀} : Set X) := (isNonOverlapping_def _).mpr
    ⟨Set.singleton_nonempty x₀, fun t ht ↦ by
      rcases Set.mem_singleton_iff.mp ht with rfl
      ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]; exact ⟨fun h ↦ h.1, fun h ↦ by
        subst h; exact ⟨rfl, ⟨1, one_smul _ _⟩⟩⟩⟩
  have hchain : ∀ c ⊆ {S : Set X | IsNonOverlapping S}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {S : Set X | IsNonOverlapping S}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc_sub hc_chain hc_ne
    obtain ⟨S₀, hS₀c⟩ := hc_ne; obtain ⟨s₀, hs₀⟩ := ((isNonOverlapping_def _).mp (hc_sub hS₀c)).1
    refine ⟨⋃₀ c, (isNonOverlapping_def _).mpr
      ⟨⟨s₀, Set.mem_sUnion_of_mem hs₀ hS₀c⟩, fun t ⟨S₁, hS₁c, htS₁⟩ ↦ ?_⟩,
      fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
    ext y; simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨⟨S₁, hS₁c, htS₁⟩, ⟨1, one_smul _ _⟩⟩⟩
    rintro ⟨⟨S₂, hS₂c, hyS₂⟩, hy_orb⟩
    rcases hc_chain.total hS₁c hS₂c with h12 | h21
    · have hy_inter : y ∈ S₂ ∩ MulAction.orbit Circle t := ⟨hyS₂, hy_orb⟩
      rw [((isNonOverlapping_def _).mp (hc_sub hS₂c)).2 t (h12 htS₁)] at hy_inter
      exact hy_inter
    · have hy_inter : y ∈ S₁ ∩ MulAction.orbit Circle t := ⟨h21 hyS₂, hy_orb⟩
      rw [((isNonOverlapping_def _).mp (hc_sub hS₁c)).2 t htS₁] at hy_inter
      exact hy_inter
  obtain ⟨X₀, _, hmax⟩ :=
    zorn_subset_nonempty {S : Set X | IsNonOverlapping S} hchain {x₀} hx₀
  exact ⟨X₀, (isMaximalNonOverlapping_def _).mpr hmax⟩

/-- If `X₀` is maximal non-overlapping in `X`, then `𝕋 X₀ = X`. -/
theorem exists_mem_smul_eq_of_isMaximalNonOverlapping {X : Type*} [MulAction Circle X]
    {X₀ : Set X} (hX₀ : IsMaximalNonOverlapping X₀) (t : X) :
    ∃ t₀ ∈ X₀, ∃ mu : Circle, t = mu • t₀ := by
  rw [isMaximalNonOverlapping_def] at hX₀
  by_contra hnot; push Not at hnot
  let S' := insert t X₀
  have hS' : IsNonOverlapping S' := (isNonOverlapping_def _).mpr ⟨Set.insert_nonempty t X₀,
    fun x hx ↦ by
      ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun hy ↦ by subst hy; exact ⟨hx, ⟨1, one_smul _ _⟩⟩⟩
      rintro ⟨hyS', ⟨lam, rfl⟩⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hxX₀
      · rcases Set.mem_insert_iff.mp hyS' with hy_eq | hyX₀
        · exact hy_eq
        · exact False.elim (hnot (lam • x) hyX₀ lam⁻¹ (by simp [inv_smul_smul]))
      · rcases Set.mem_insert_iff.mp hyS' with htx | hyX₀
        · exact False.elim (hnot x hxX₀ lam htx.symm)
        · have := ((isNonOverlapping_def _).mp hX₀.1).2 x hxX₀
          rw [← Set.mem_singleton_iff, ← this]; exact ⟨hyX₀, ⟨lam, rfl⟩⟩⟩
  have htX₀ : t ∈ X₀ := (hX₀.2 hS' (Set.subset_insert t X₀)) (Set.mem_insert t X₀)
  exact hnot t htX₀ 1 (one_smul _ _).symm

/-- On a principal `𝕋`-bundle `X`, a maximal non-overlapping subset `X₀` provides unique `𝕋`-orbit
coordinates for every `t : X`. -/
theorem existsUnique_orbit_of_isMaximalNonOverlapping {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {X : Set E} (hX : IsPrincipalCircleBundle X) {X₀ : Set X}
    (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀) (t : X) :
    let _ := hX.mulActionCircle
    ∃! p : X₀ × Circle, t = p.2 • (p.1 : X) := by
  let _ := hX.mulActionCircle
  obtain ⟨t₀, ht₀X₀, mu, hmu⟩ := exists_mem_smul_eq_of_isMaximalNonOverlapping hX₀ t
  rw [isMaximalNonOverlapping_def] at hX₀
  refine ⟨(⟨t₀, ht₀X₀⟩, mu), hmu, ?_⟩
  rintro ⟨⟨t₁, ht₁X₀⟩, nu⟩ hnu
  have horb : t₁ ∈ X₀ ∩ MulAction.orbit Circle t₀ := ⟨ht₁X₀, ⟨nu⁻¹ * mu, by
    have heq : nu • t₁ = mu • t₀ := hnu.symm.trans hmu
    dsimp only at heq ⊢
    rw [mul_smul, ← heq, inv_smul_smul]⟩⟩
  rw [((isNonOverlapping_def _).mp hX₀.1).2 t₀ ht₀X₀, Set.mem_singleton_iff] at horb
  subst horb
  have hlam : nu = mu := (hX.subtype_smul_eq_iff t₁).mp (by simpa using hnu.symm.trans hmu)
  subst hlam; rfl

/-- Evaluation on a maximal non-overlapping subset `X₀` is norming for `C₀ᵀ(X)` and separates
points of `C₀ᵀ(X)`. -/
theorem eq_zero_of_eq_zero_on_isMaximalNonOverlapping {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] {X₀ : Set X} (hX₀ : IsMaximalNonOverlapping X₀)
    {a b : circleZeroAtInftySubmodule X} (h : ∀ t₀ ∈ X₀, (a : C₀(X, ℂ)) t₀ = (b : C₀(X, ℂ)) t₀) :
    a = b := by
  ext t; obtain ⟨t₀, ht₀X₀, mu, rfl⟩ := exists_mem_smul_eq_of_isMaximalNonOverlapping hX₀ t
  rw [c0t_smul_apply a, c0t_smul_apply b, h t₀ ht₀X₀]

/-- `‖a‖ ≤ r` on `C₀ᵀ(X)` follows from `‖a(t₀)‖ ≤ r` for all `t₀ ∈ X₀`. -/
theorem norm_le_of_isMaximalNonOverlapping {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    {X₀ : Set X} (hX₀ : IsMaximalNonOverlapping X₀) {a : circleZeroAtInftySubmodule X} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ t₀ ∈ X₀, ‖(a : C₀(X, ℂ)) t₀‖ ≤ r) : ‖a‖ ≤ r := by
  refine norm_c0t_le hr fun t ↦ ?_
  obtain ⟨t₀, ht₀X₀, mu, rfl⟩ := exists_mem_smul_eq_of_isMaximalNonOverlapping hX₀ t
  rw [c0t_smul_apply a, norm_mul, Circle.norm_coe, one_mul]; exact h t₀ ht₀X₀

/-- Uniqueness of `(t₀, μ) ∈ X₀ × 𝕋` labeling maximal faces (`\eqref{eq unique labels for X0}`). -/
theorem eq_of_ballFace_eq_on_isMaximalNonOverlapping {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] [ContinuousSMul ℂ E] {X : Set E}
    (hX : IsPrincipalCircleBundle X) {X₀ : Set X}
    (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₁ t₂ : X} (ht₁ : t₁ ∈ X₀) (ht₂ : t₂ ∈ X₀) {mu₁ mu₂ : Circle}
    (heq : let _ := hX.mulActionCircle; ballFace X t₁ mu₁ = ballFace X t₂ mu₂) :
    t₁ = t₂ ∧ mu₁ = mu₂ := by
  let _ := hX.mulActionCircle
  rw [isMaximalNonOverlapping_def] at hX₀
  have ht_eq := (ballFace_eq_iff_smul hX t₁ t₂ mu₁ mu₂).mp heq
  have hmem : t₂ ∈ X₀ ∩ MulAction.orbit Circle t₁ := ⟨ht₂, ⟨mu₂ * mu₁⁻¹, ht_eq.symm⟩⟩
  rw [((isNonOverlapping_def _).mp hX₀.1).2 t₁ ht₁, Set.mem_singleton_iff] at hmem
  subst hmem
  have hlam : mu₂ * mu₁⁻¹ = 1 :=
    (hX.subtype_smul_eq_iff t₂).mp (by simpa using ht_eq.symm)
  exact ⟨rfl, (mul_inv_eq_one.mp hlam).symm⟩

end NonOverlapping

end Papers.arxiv_2110_11120
