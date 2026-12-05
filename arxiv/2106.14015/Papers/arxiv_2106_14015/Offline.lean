module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Besbes, Yuri Fonseca, Ilan Lobel,
   "Contextual Inverse Optimization: Offline and Online Learning", arXiv:2106.14015 (v1),
   https://arxiv.org/abs/2106.14015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14015.Defs

import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Offline Contextual Inverse Optimization: Proxy Regret, Circumcenter Policy, Minimax Theorem

Formalization of Section 3 (`OPL_Section_3.tex`) and `Proof_Appendix.tex` (lines 63–257)
of Besbes, Fonseca, and Lobel (`arXiv:2106.14015v1`) under standard Lean axioms:

1. `proxyWorstCaseLoss_eq`: Lemma 1, proxy worst-case regret `ℒ(cPi, cStar)`.
2. `exists_circumcenter`, `circumcenter_unique`: Lemma 2.
3. `circumcenterOfflinePolicy`: feasibility, proxy property, and instance/uniform regret bounds.
4. `eq_univ_of_isClosed_isWeaklyGeodesicallyConvex_pi_div_two_lt`: closed weakly geodesically
   convex sphere dichotomy (`Proof_Appendix.tex:256`).
5. `one_period_problem`: Theorem 1, exact offline minimax
   regret over `LambdaClass d alphaBar` for all `1 ≤ n`, `2 ≤ d`, `alphaBar ∈ [0, π]`.

## Source correspondence & errata

* `OPL_Section_3.tex` and `Proof_Appendix.tex` lines 63–257.
* Source discrepancies: none for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2106_14015

open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Elementary Vector and Angle Helpers -/

private lemma one_le_fin_dim_of_sphere_nonempty {d : ℕ}
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hS : S.Nonempty) : 1 ≤ d := by
  obtain ⟨⟨u, hu⟩, _⟩ := hS; by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0; rw [mem_sphere_zero_iff_norm, Subsingleton.elim u 0, norm_zero] at hu
  exact zero_ne_one hu

private lemma coe_sphere_ne_zero {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : (u : E) ≠ 0 := fun h0 ↦ by
  have hn := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at hn; exact zero_ne_one hn

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']

private lemma inner_unit_eq_cos_sphericalRayAngle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : Metric.sphere (0 : E) 1) :
    ⟪(u : E), (v : E)⟫_ℝ =
      Real.cos (InnerProductGeometry.sphericalRayAngle (u : E) (v : E)) := by
  rw [InnerProductGeometry.sphericalRayAngle_eq_angle (coe_sphere_ne_zero u)
    (coe_sphere_ne_zero v)]
  exact InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
    (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)

private lemma norm_euclideanSingle_one {k : ℕ} (i : Fin k) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k))‖ = 1 := by
  simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin k)).1 i]

private lemma sphere_mem_euclideanSingle {k : ℕ} (i : Fin k) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_euclideanSingle_one i)

private lemma inner_single_one_left {k : ℕ} (i : Fin k) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k)), v⟫_ℝ = v i := by
  rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]

private lemma norm_sq_smul_add_smul_single {d : ℕ} {k0 k1 : Fin d} (hk : k0 ≠ k1) (a b : ℝ) :
    ‖a • (EuclideanSpace.single k0 (1 : ℝ) : EuclideanSpace ℝ (Fin d)) +
      b • EuclideanSpace.single k1 (1 : ℝ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have he01 : ⟪(EuclideanSpace.single k0 (1 : ℝ) : EuclideanSpace ℝ (Fin d)),
      EuclideanSpace.single k1 (1 : ℝ)⟫_ℝ = 0 := by
    rw [inner_single_one_left]; simp [EuclideanSpace.single, hk.symm]
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_euclideanSingle_one k0,
    norm_euclideanSingle_one k1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, he01]; ring

private lemma fin_mk_ne {k i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j) :
    (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)

private lemma isBoundedCompact_zero_single {n : ℕ} (i : Fin n) :
    IsBoundedCompact n ({0, EuclideanSpace.single i (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin n))) :=
  isBoundedCompact_pair <| by rw [zero_sub, norm_neg, norm_euclideanSingle_one i]

private lemma isUnitLipschitz_coord_smul {n d : ℕ} (i : Fin n)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1) :
    IsUnitLipschitz (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) • w) := by
  rw [isUnitLipschitz_iff]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans
    (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i)

private lemma zero_mem_forwardOptSet_single {n d : ℕ} (i0 : Fin n)
    {c w : EuclideanSpace ℝ (Fin d)} (hw : 0 ≤ ⟪w, c⟫_ℝ) :
    0 ∈ forwardOptSet c {0, EuclideanSpace.single i0 (1 : ℝ)} (fun x ↦ (x i0) • w) := by
  refine mem_forwardOptSet_iff.2 ⟨by simp, fun y hy ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl <;> simp [hw]

private lemma single_mem_forwardOptSet_single {n d : ℕ} (i0 : Fin n)
    {c w : EuclideanSpace ℝ (Fin d)} (hw : ⟪w, c⟫_ℝ ≤ 0) :
    EuclideanSpace.single i0 (1 : ℝ) ∈
      forwardOptSet c {0, EuclideanSpace.single i0 (1 : ℝ)} (fun x ↦ (x i0) • w) := by
  refine mem_forwardOptSet_iff.2 ⟨by simp, fun y hy ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl <;> simp [hw]

private lemma truncSin_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (if x < Real.pi / 2 then Real.sin x else 1) ≤
      (if y < Real.pi / 2 then Real.sin y else 1) := by
  split_ifs with hxlt hylt
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hylt.le hxy
  · exact Real.sin_le_one x
  · linarith
  · exact le_rfl

private lemma truncSin_nonneg {x : ℝ} (hx : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    0 ≤ if x < Real.pi / 2 then Real.sin x else 1 := by
  split_ifs; exacts [Real.sin_nonneg_of_nonneg_of_le_pi hx hxpi, zero_le_one]

/-! ### 2. Lemma 1: Realized Worst-Case Regret of Proxy Policies -/

private lemma le_proxyWorstCaseLoss_dir {n d : ℕ} (hn : 1 ≤ n)
    {cPi cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1)
    (hPi : ⟪w, cPi.1⟫_ℝ ≤ 0) (hStar : 0 ≤ ⟪w, cStar.1⟫_ℝ) :
    ⟪w, cStar.1⟫_ℝ ≤ proxyWorstCaseLoss n cPi cStar := by
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  let X : Set (EuclideanSpace ℝ (Fin n)) := {0, e0}
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) := fun x ↦ (x i0) • w
  have hreg : ⟪f e0 - f 0, cStar.1⟫_ℝ = ⟪w, cStar.1⟫_ℝ := by simp [f, e0]
  exact hreg ▸ le_proxyWorstCaseLoss (isBoundedCompact_zero_single i0)
    (isUnitLipschitz_coord_smul i0 hw) (single_mem_forwardOptSet_single i0 hPi)
    (zero_mem_forwardOptSet_single i0 hStar)

/-- Upper bound for Lemma 1: `proxyWorstCaseLoss n cPi cStar` is at most
`sin θ(cStar, cPi)` when `θ(cStar, cPi) < π / 2` and `1` otherwise. -/
theorem proxyWorstCaseLoss_le {n d : ℕ}
    (cPi cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    proxyWorstCaseLoss n cPi cStar ≤
      if InnerProductGeometry.sphericalRayAngle cStar.1 cPi.1 < Real.pi / 2 then
        Real.sin (InnerProductGeometry.sphericalRayAngle cStar.1 cPi.1)
      else 1 := by
  set θ := InnerProductGeometry.sphericalRayAngle cStar.1 cPi.1
  have hθ_nn : 0 ≤ θ := InnerProductGeometry.sphericalRayAngle_nonneg cStar.1 cPi.1
  have hθ_pi : θ ≤ Real.pi := InnerProductGeometry.sphericalRayAngle_le_pi cStar.1 cPi.1
  split_ifs with hθ
  · rw [proxyWorstCaseLoss_def]
    refine Real.sSup_le ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_pi)
    rintro _ ⟨X, f, xPi, xStar, hX, hf, hxPi, hxStar, rfl⟩
    rw [mem_forwardOptSet_iff] at hxPi hxStar
    set δ : EuclideanSpace ℝ (Fin d) := f xPi - f xStar
    set r : ℝ := ⟪δ, cStar.1⟫_ℝ
    set ρ : ℝ := ⟪δ, cPi.1⟫_ℝ
    set z : ℝ := ⟪cStar.1, cPi.1⟫_ℝ
    have hz_eq : z = Real.cos θ := inner_unit_eq_cos_sphericalRayAngle cStar cPi
    have hz_pos : 0 < z := hz_eq ▸ Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
    have hρ_le : ρ ≤ 0 := by
      dsimp only [ρ, δ]; rw [inner_sub_left, sub_nonpos]; exact hxPi.2 xStar hxStar.1
    have hδ_norm : ‖δ‖ ≤ 1 := norm_sub_le_of_isBoundedCompact hX hf hxPi.1 hxStar.1
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_pi
    rcases eq_or_lt_of_le (hz_eq ▸ Real.cos_le_one θ) with hz1 | hz_lt1
    · have hceq : cStar.1 = cPi.1 := (inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere cStar) (norm_eq_of_mem_sphere cPi)).1 hz1
      linarith [show r = ρ by dsimp only [r, ρ]; rw [hceq]]
    · set v : EuclideanSpace ℝ (Fin d) :=
        (1 - z ^ 2) • δ - (r - ρ * z) • cStar.1 - (ρ - r * z) • cPi.1
      have hv_expand : ‖v‖ ^ 2 =
          (1 - z ^ 2) * ((1 - z ^ 2) * ‖δ‖ ^ 2 + 2 * ρ * z * r - ρ ^ 2 - r ^ 2) := by
        rw [← real_inner_self_eq_norm_sq]; dsimp only [v]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq cStar.1, norm_eq_of_mem_sphere cStar,
          real_inner_self_eq_norm_sq cPi.1, norm_eq_of_mem_sphere cPi,
          real_inner_self_eq_norm_sq δ,
          show ⟪cPi.1, cStar.1⟫_ℝ = z from real_inner_comm _ _,
          show ⟪cStar.1, δ⟫_ℝ = r from real_inner_comm _ _,
          show ⟪cPi.1, δ⟫_ℝ = ρ from real_inner_comm _ _]
        dsimp only [r, ρ, z]; ring
      have h1mz_pos : 0 < 1 - z ^ 2 := by nlinarith
      have hquad_delta : 0 ≤ (1 - z ^ 2) * ‖δ‖ ^ 2 + 2 * ρ * z * r - ρ ^ 2 - r ^ 2 := by
        nlinarith [sq_nonneg ‖v‖]
      have hδ_sq_le : ‖δ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg δ]
      have hquad : 0 ≤ 1 + 2 * ρ * z * r - z ^ 2 - ρ ^ 2 - r ^ 2 := by nlinarith
      have hsin2 : (Real.sin θ) ^ 2 = 1 - z ^ 2 := by
        rw [hz_eq]; linarith [Real.sin_sq_add_cos_sq θ]
      have hsq_sin : (r - z * ρ) ^ 2 ≤ (Real.sin θ) ^ 2 := by
        nlinarith [mul_nonneg h1mz_pos.le (sq_nonneg ρ)]
      have hr_sub : r - z * ρ ≤ Real.sin θ := by nlinarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hz_pos.le hρ_le]
  · exact proxyWorstCaseLoss_le_one n cPi cStar

/-- Lemma 1: exact formula for the worst-case regret loss of a proxy cost
`cPi` against a true cost `cStar` on `S^d`. -/
theorem proxyWorstCaseLoss_eq {n d : ℕ} (hn : 1 ≤ n) (_hd : 2 ≤ d)
    (cPi cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    proxyWorstCaseLoss n cPi cStar =
      if InnerProductGeometry.sphericalRayAngle cStar.1 cPi.1 < Real.pi / 2 then
        Real.sin (InnerProductGeometry.sphericalRayAngle cStar.1 cPi.1)
      else 1 := by
  set θ := InnerProductGeometry.sphericalRayAngle cStar.1 cPi.1
  have hθ_nn : 0 ≤ θ := InnerProductGeometry.sphericalRayAngle_nonneg cStar.1 cPi.1
  have hθ_pi : θ ≤ Real.pi := InnerProductGeometry.sphericalRayAngle_le_pi cStar.1 cPi.1
  refine le_antisymm (proxyWorstCaseLoss_le cPi cStar) ?_
  split_ifs with hθ
  · rcases eq_or_lt_of_le hθ_nn with hθ0 | hθ_pos
    · rw [← hθ0, Real.sin_zero]; exact proxyWorstCaseLoss_nonneg n cPi cStar
    · set z : ℝ := ⟪cStar.1, cPi.1⟫_ℝ
      have hz_eq : z = Real.cos θ := inner_unit_eq_cos_sphericalRayAngle cStar cPi
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ.trans (by linarith [Real.pi_pos]))
      set rVec : EuclideanSpace ℝ (Fin d) := cStar.1 - z • cPi.1
      have hr_sq : ‖rVec‖ ^ 2 = (Real.sin θ) ^ 2 := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere cStar, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere cPi, mul_one, one_pow, sq_abs, real_inner_smul_right]
        change 1 - 2 * (z * z) + z ^ 2 = (Real.sin θ) ^ 2
        rw [hz_eq]; linarith [Real.sin_sq_add_cos_sq θ]
      have hr_norm : ‖rVec‖ = Real.sin θ := by nlinarith [norm_nonneg rVec]
      have hr_ne : rVec ≠ 0 := norm_pos_iff.1 (by rw [hr_norm]; exact hsin_pos)
      set δ : EuclideanSpace ℝ (Fin d) := ‖rVec‖⁻¹ • rVec
      have hδ_cPi : ⟪δ, cPi.1⟫_ℝ = 0 := by
        dsimp only [δ, rVec]; rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere cPi, one_pow, mul_one]
        change ‖rVec‖⁻¹ * (z - z) = 0; ring
      have hδ_cStar : ⟪δ, cStar.1⟫_ℝ = Real.sin θ := by
        dsimp only [δ, rVec]; rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere cStar, one_pow,
          show ⟪cPi.1, cStar.1⟫_ℝ = z from real_inner_comm _ _]
        change ‖rVec‖⁻¹ * (1 - z * z) = Real.sin θ
        rw [hr_norm, hz_eq, show 1 - Real.cos θ * Real.cos θ = Real.sin θ ^ 2 by
          linarith [Real.sin_sq_add_cos_sq θ]]
        field_simp [hsin_pos.ne']
      exact hδ_cStar ▸ le_proxyWorstCaseLoss_dir hn (norm_inv_smul_eq_one hr_ne).le
        hδ_cPi.le (by rw [hδ_cStar]; exact hsin_pos.le)
  · have hcos_le : ⟪cStar.1, cPi.1⟫_ℝ ≤ 0 :=
      (inner_unit_eq_cos_sphericalRayAngle cStar cPi).symm ▸
        Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hθ)
          (hθ_pi.trans (by linarith [Real.pi_pos]))
    have hself : ⟪cStar.1, cStar.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere cStar, one_pow]
    exact hself ▸ le_proxyWorstCaseLoss_dir hn (norm_eq_of_mem_sphere cStar).le
      hcos_le (by rw [hself]; exact zero_le_one)

/-! ### 3. Lemma 2 and the Circumcenter Offline Policy -/

/-- Lemma 2a: any nonempty subset of `ℝ^d` (`1 ≤ d`)
admits a spherical circumcenter. -/
theorem exists_circumcenter {d : ℕ} (hd : 1 ≤ d) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : C.Nonempty) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, IsCircumcenter C u := by
  have : NeZero d := ⟨by omega⟩
  simpa [isCircumcenter_iff] using InnerProductGeometry.exists_isSphericalCircumcenter hC

/-- Lemma 2b: if `(C \ {0}).Nonempty` and
`uncertaintyAngle C < π / 2`, then the spherical circumcenter of `C` is unique. -/
theorem circumcenter_unique {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC0 : (C \ {0}).Nonempty) (hα : uncertaintyAngle C < Real.pi / 2)
    {u₁ u₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (h₁ : IsCircumcenter C u₁) (h₂ : IsCircumcenter C u₂) : u₁ = u₂ :=
  (isCircumcenter_iff.1 h₁).unique hC0 (by simpa [uncertaintyAngle_def] using hα)
    (isCircumcenter_iff.1 h₂)

private noncomputable def circumcenterVec (d : ℕ)
    (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ C.Nonempty (Classical.propDecidable _)
    (fun hC ↦ (circumcenterSelect (one_le_fin_dim_of_sphere_nonempty hC)
      (hC.image (Subtype.val : _ → EuclideanSpace ℝ (Fin d)))).1) (fun _ ↦ 0)

/-- The circumcenter offline policy: choose an optimizer of `forwardOptSet c X f` where `c` is
a circumcenter of `offlineKnowledgeSet D`. -/
noncomputable def circumcenterOfflinePolicy (n d : ℕ) : OfflinePolicy n d := fun D X f ↦
  let c := circumcenterVec d (offlineKnowledgeSet D)
  @dite _ (forwardOptSet c X f).Nonempty (Classical.propDecidable _)
    (fun hopt ↦ Classical.choose hopt) (fun _ ↦ 0)

/-- `circumcenterOfflinePolicy n d` is a feasible offline policy for all `n` and `d`. -/
theorem isFeasibleOfflinePolicy_circumcenterOfflinePolicy (n d : ℕ) :
    IsFeasibleOfflinePolicy (circumcenterOfflinePolicy n d) := by
  rw [isFeasibleOfflinePolicy_iff]; intro D X f hX hf; dsimp only [circumcenterOfflinePolicy]
  split_ifs with hopt
  · exact (mem_forwardOptSet_iff.1 (Classical.choose_spec hopt)).1
  · exact absurd (forwardOptSet_nonempty _ hX hf) hopt

/-- When `offlineKnowledgeSet D` is nonempty, `circumcenterOfflinePolicy n d D X f` minimizes the
forward problem with respect to `circumcenterSelect`. -/
theorem circumcenterOfflinePolicy_mem_forwardOptSet {n d : ℕ} (hd : 1 ≤ d)
    {D : OfflineDataset n d} (hD : (offlineKnowledgeSet D).Nonempty)
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f) :
    circumcenterOfflinePolicy n d D X f ∈
      forwardOptSet (circumcenterSelect hd (hD.image Subtype.val)).1 X f := by
  have hvec : circumcenterVec d (offlineKnowledgeSet D) =
      (circumcenterSelect hd (hD.image Subtype.val)).1 := by
    dsimp only [circumcenterVec]; split_ifs; rfl
  dsimp only [circumcenterOfflinePolicy]; rw [hvec]
  split_ifs with hopt
  · exact Classical.choose_spec hopt
  · exact absurd (forwardOptSet_nonempty _ hX hf) hopt

/-- `circumcenterOfflinePolicy n d` is a proxy offline policy. -/
theorem isProxyOfflinePolicy_circumcenterOfflinePolicy (n d : ℕ) :
    IsProxyOfflinePolicy (circumcenterOfflinePolicy n d) := by
  rw [isProxyOfflinePolicy_iff]; intro D hD
  have hd : 1 ≤ d := one_le_fin_dim_of_sphere_nonempty hD
  exact ⟨circumcenterSelect hd (hD.image Subtype.val),
    fun X f hX hf ↦ circumcenterOfflinePolicy_mem_forwardOptSet hd hD hX hf⟩

/-- Instance-dependent worst-case regret bound for `circumcenterOfflinePolicy`
(`OPL_Section_3.tex` line 92). -/
theorem offlineWorstCaseRegret_circumcenterOfflinePolicy_le {n d : ℕ} {D : OfflineDataset n d}
    (hD : (offlineKnowledgeSet D).Nonempty) :
    offlineWorstCaseRegret (circumcenterOfflinePolicy n d) D ≤
      if uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
          offlineKnowledgeSet D) < Real.pi / 2 then
        Real.sin (uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
          offlineKnowledgeSet D))
      else 1 := by
  have hd : 1 ≤ d := one_le_fin_dim_of_sphere_nonempty hD
  set C : Set (EuclideanSpace ℝ (Fin d)) :=
    (Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' offlineKnowledgeSet D
  set u := circumcenterSelect hd (hD.image Subtype.val)
  have hu : InnerProductGeometry.IsSphericalCircumcenter C u :=
    isCircumcenter_iff.1 (circumcenterSelect_spec hd (hD.image Subtype.val))
  rw [offlineWorstCaseRegret_def]
  refine Real.sSup_le ?_ (truncSin_nonneg (uncertaintyAngle_nonneg C) (uncertaintyAngle_le_pi C))
  rintro _ ⟨cStar, hcStar, X, f, xStar, hX, hf, hxStar, rfl⟩
  have hreg_le : offlineRegret (circumcenterOfflinePolicy n d) D cStar X f xStar ≤
      proxyWorstCaseLoss n u cStar := offlineRegret_def _ _ _ _ _ _ ▸
    le_proxyWorstCaseLoss hX hf (circumcenterOfflinePolicy_mem_forwardOptSet hd hD hX hf) hxStar
  have hθ_le : InnerProductGeometry.sphericalRayAngle cStar.1 u.1 ≤ uncertaintyAngle C := by
    have hle := InnerProductGeometry.le_sphericalCapRadius_of_mem (C := C)
      (Set.mem_image_of_mem Subtype.val hcStar) u
    rwa [InnerProductGeometry.isSphericalCircumcenter_iff.1 hu, ← uncertaintyAngle_def] at hle
  exact hreg_le.trans ((proxyWorstCaseLoss_le (n := n) u cStar).trans
    (truncSin_mono (InnerProductGeometry.sphericalRayAngle_nonneg cStar.1 u.1) hθ_le))

/-- Uniform regret bound for `circumcenterOfflinePolicy` over `LambdaClass d alphaBar`. -/
theorem offlineWorstCaseRegret_circumcenterOfflinePolicy_le_of_mem_lambdaClass {n d : ℕ}
    {alphaBar : ℝ} {D : OfflineDataset n d}
    (hD : offlineKnowledgeSet D ∈ LambdaClass d alphaBar) :
    offlineWorstCaseRegret (circumcenterOfflinePolicy n d) D ≤
      if alphaBar < Real.pi / 2 then Real.sin alphaBar else 1 := by
  rw [mem_lambdaClass_iff] at hD
  have hle := offlineWorstCaseRegret_circumcenterOfflinePolicy_le hD.1
  by_cases hpi : alphaBar ≤ Real.pi
  · exact hle.trans (truncSin_mono (uncertaintyAngle_nonneg _) hD.2.2.2)
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h (by linarith [Real.pi_pos])]
    exact offlineWorstCaseRegret_le_one (isFeasibleOfflinePolicy_circumcenterOfflinePolicy n d) D

/-! ### 4. Weakly Geodesically Convex Hemisphere/Sphere Dichotomy -/

private lemma angle_unit_mem_Ioo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : Metric.sphere (0 : E) 1} (hne : u ≠ w) (hant : (u : E) ≠ -(w : E)) :
    InnerProductGeometry.angle (u : E) (w : E) ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hw : ‖(w : E)‖ = 1 := norm_eq_of_mem_sphere w
  have hmem : ⟪(u : E), (w : E)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le]; simpa [hu, hw] using abs_real_inner_le_norm (u : E) (w : E)
  have hlt1 : ⟪(u : E), (w : E)⟫_ℝ < 1 := lt_of_le_of_ne hmem.2 fun heq ↦
    Subtype.coe_ne_coe.2 hne ((inner_eq_one_iff_of_norm_eq_one hu hw).1 heq)
  have hgt1 : -1 < ⟪(u : E), (w : E)⟫_ℝ := lt_of_le_of_ne hmem.1 fun heq ↦ hant <| by
    have hneg1 : ⟪(u : E), -(w : E)⟫_ℝ = 1 := by rw [inner_neg_right, ← heq, neg_neg]
    exact (inner_eq_one_iff_of_norm_eq_one hu (by simp [hw])).1 hneg1
  rw [InnerProductGeometry.angle, hu, hw, mul_one, div_one]
  exact ⟨Real.arccos_pos.2 hlt1, Real.arccos_lt_pi.2 hgt1⟩

private lemma convex_radialCone_of_isWeaklyGeodesicallyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set (Metric.sphere (0 : E) 1)}
    (hC : InnerProductGeometry.IsWeaklyGeodesicallyConvex C) :
    Convex ℝ (Metric.radialCone C) := by
  have hadd : ∀ ⦃x y : E⦄,
      x ∈ Metric.radialCone C → y ∈ Metric.radialCone C → x + y ∈ Metric.radialCone C := by
    intro x y hx hy
    by_cases hx0 : x = 0; · simpa [hx0] using hy
    by_cases hy0 : y = 0; · simpa [hy0] using hx
    obtain ⟨a, ha, u, hu, rfl⟩ := Metric.mem_radialCone_iff.1 hx
    obtain ⟨b, hb, w, hw, rfl⟩ := Metric.mem_radialCone_iff.1 hy
    have ha_pos : 0 < a := lt_of_le_of_ne ha fun h ↦ hx0 (by simp [← h])
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h ↦ hy0 (by simp [← h])
    by_cases huw : u = w
    · subst huw
      exact Metric.mem_radialCone_iff.2 ⟨a + b, add_nonneg ha hb, u, hu, (add_smul _ _ _).symm⟩
    by_cases hant : (u : E) = -(w : E)
    · have hunw : u = -w := Subtype.ext (by change (u : E) = -(w : E); exact hant)
      rw [hant]
      by_cases hba : b ≤ a
      · exact Metric.mem_radialCone_iff.2 ⟨a - b, sub_nonneg.2 hba, -w, hunw ▸ hu,
          by change a • -(w : E) + b • (w : E) = (a - b) • -(w : E); module⟩
      · exact Metric.mem_radialCone_iff.2
          ⟨b - a, sub_nonneg.2 (not_le.1 hba).le, w, hw, by module⟩
    · set θ := InnerProductGeometry.angle (u : E) (w : E)
      have hIoo := angle_unit_mem_Ioo huw hant
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2
      let f : ℝ → ℝ := fun t ↦ b * Real.sin (θ - t) - a * Real.sin t
      have hf0 : 0 < f 0 := by simp [f, mul_pos hb_pos hsin_pos]
      have hfθ : f θ < 0 := by simp [f, mul_pos ha_pos hsin_pos]
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' hIoo.1.le
        (by fun_prop : Continuous f).continuousOn ⟨hfθ.le, hf0.le⟩
      have ht₀_lt : t₀ < θ := lt_of_le_of_ne ht₀_mem.2 fun h ↦ by linarith [hfθ, h ▸ ht₀_eq]
      have hsub_pos : 0 < Real.sin (θ - t₀) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 ht₀_lt) (by linarith [hIoo.2, ht₀_mem.1])
      set lam : ℝ := a * Real.sin θ / Real.sin (θ - t₀)
      have hcomb : lam • (Metric.sphericalGeodesic u w huw hant t₀ : E) =
          a • (u : E) + b • (w : E) := by
        rw [Metric.coe_sphericalGeodesic_apply, Metric.sphericalGeodesicVec_def, smul_smul,
          smul_add, smul_smul, smul_smul,
          show lam * (Real.sin θ)⁻¹ * Real.sin (θ - t₀) = a by
            dsimp [lam]; field_simp [hsin_pos.ne', hsub_pos.ne'],
          show lam * (Real.sin θ)⁻¹ * Real.sin t₀ = b by
            dsimp [lam]; field_simp [hsin_pos.ne', hsub_pos.ne']; linarith [sub_eq_zero.1 ht₀_eq]]
      have hgeod :=
        (InnerProductGeometry.isWeaklyGeodesicallyConvex_iff.1 hC).1 u hu w hw huw hant t₀ ht₀_mem
      exact Metric.mem_radialCone_iff.2
        ⟨lam, (div_pos (mul_pos ha_pos hsin_pos) hsub_pos).le, _, hgeod, hcomb.symm⟩
  exact fun x hx y hy c₁ c₂ hc₁ hc₂ _ ↦
    hadd (Metric.smul_mem_radialCone hx hc₁) (Metric.smul_mem_radialCone hy hc₂)

/-- Dichotomy from `Proof_Appendix.tex` line 256: any nonempty, closed, weakly geodesically
convex subset of the unit sphere whose circumradius exceeds `π / 2` must be the entire sphere. -/
theorem eq_univ_of_isClosed_isWeaklyGeodesicallyConvex_pi_div_two_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set (Metric.sphere (0 : E) 1)} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : InnerProductGeometry.IsWeaklyGeodesicallyConvex C)
    (hα : Real.pi / 2 < InnerProductGeometry.sphericalCircumradius ((Subtype.val : _ → E) '' C)) :
    C = Set.univ := by
  by_contra hCuniv
  let K : ProperCone ℝ E := Metric.radialProperCone C hCclosed hCne
    (convex_radialCone_of_isWeaklyGeodesicallyConvex hCconv)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Metric.sphere (0 : E) 1, y₀ ∉ C := by
    by_contra hall; push Not at hall; exact hCuniv (Set.eq_univ_iff_forall.2 hall)
  have hy₀K : (y₀ : E) ∉ (K : Set E) := by
    dsimp only [K]; rw [Metric.coe_radialProperCone, Metric.mem_radialCone_iff]
    rintro ⟨z, hz, s, hs, heq⟩
    have hz1 : z = 1 := by
      have hnorm := congrArg norm heq
      rwa [norm_eq_of_mem_sphere y₀, norm_smul, Real.norm_of_nonneg hz,
        norm_eq_of_mem_sphere s, mul_one, eq_comm] at hnorm
    exact hy₀ ((Subtype.ext (by rw [heq, hz1, one_smul]) : y₀ = s) ▸ hs)
  obtain ⟨y, hy_pos, hy_neg⟩ := ProperCone.hyperplane_separation' K hy₀K
  have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_neg
  let u : Metric.sphere (0 : E) 1 :=
    ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hy_ne)⟩
  have hle_pi2 : InnerProductGeometry.sphericalCircumradius ((Subtype.val : _ → E) '' C) ≤
      Real.pi / 2 := by
    refine InnerProductGeometry.sphericalCircumradius_le_of_mem_sphere (hCne.image _) u ?_
    rintro _ ⟨c, hc, rfl⟩
    have hcy : 0 ≤ ⟪(c : E), y⟫_ℝ := hy_pos (c : E) <| by
      change (c : E) ∈ (K : Set E); dsimp only [K]; rw [Metric.coe_radialProperCone]
      exact Metric.coe_mem_radialCone hc
    have hcu : 0 ≤ ⟪(c : E), (u : E)⟫_ℝ := by
      change 0 ≤ ⟪(c : E), ‖y‖⁻¹ • y⟫_ℝ; rw [real_inner_smul_right]
      exact mul_nonneg (inv_nonneg.2 (norm_nonneg y)) hcy
    rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner (coe_sphere_ne_zero c)
      (norm_eq_of_mem_sphere u), norm_eq_of_mem_sphere c, inv_one, one_smul]
    exact Real.arccos_le_pi_div_two.2 hcu
  linarith

/-- For `OfflineDataset n d`, `offlineKnowledgeSet D` is a closed subset of the unit sphere. -/
theorem isClosed_offlineKnowledgeSet {n d : ℕ} (D : OfflineDataset n d) :
    IsClosed (offlineKnowledgeSet D) := by
  rw [show offlineKnowledgeSet D =
      ⋂ (i : Fin D.size) (y : EuclideanSpace ℝ (Fin n)) (_ : y ∈ D.feasible i),
        {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ⟪D.context i (D.optAction i), c.1⟫_ℝ ≤ ⟪D.context i y, c.1⟫_ℝ} from by
    ext c; simp [mem_offlineKnowledgeSet_iff]]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_const.inner continuous_subtype_val)
      (continuous_const.inner continuous_subtype_val)

/-! ### 5. Theorem 1: Finite Realizability Lower Bounds and Offline Minimax Regret -/

private noncomputable def halfspaceDataset {n d m : ℕ} (hn : 1 ≤ n)
    (normals : Fin m → EuclideanSpace ℝ (Fin d)) : OfflineDataset n d where
  size := m
  feasible _ := {0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)}
  context i x := (x ⟨0, hn⟩) • normals i
  optAction _ := 0

private lemma mem_offlineKnowledgeSet_halfspaceDataset {n d m : ℕ} (hn : 1 ≤ n)
    (normals : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    c ∈ offlineKnowledgeSet (halfspaceDataset hn normals) ↔
      ∀ i : Fin m, 0 ≤ ⟪normals i, c.1⟫_ℝ := by
  rw [mem_offlineKnowledgeSet_iff]
  refine ⟨fun h i ↦ ?_, fun h i y hy ↦ ?_⟩
  · simpa [halfspaceDataset, EuclideanSpace.single] using
      h i (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) (by simp [halfspaceDataset])
  · simp only [halfspaceDataset, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> simp [halfspaceDataset, EuclideanSpace.single, h i]

private lemma two_point_adversarial_lower_bound {n d : ℕ} (hn : 1 ≤ n)
    {D : OfflineDataset n d} {c1 c2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hc1 : c1 ∈ offlineKnowledgeSet D) (hc2 : c2 ∈ offlineKnowledgeSet D)
    {δ : EuclideanSpace ℝ (Fin d)} (hδ : ‖δ‖ ≤ 1) {α : ℝ} (hα : 0 ≤ α)
    (h1 : α ≤ ⟪δ, c1.1⟫_ℝ) (h2 : α ≤ -⟪δ, c2.1⟫_ℝ)
    {π : OfflinePolicy n d} (hπ : IsFeasibleOfflinePolicy π) :
    α ≤ offlineWorstCaseRegret π D := by
  let i0 : Fin n := ⟨0, hn⟩
  let x0n : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  let X : Set (EuclideanSpace ℝ (Fin n)) := {0, x0n}
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) := fun x ↦ (x i0) • δ
  have hX : IsBoundedCompact n X := isBoundedCompact_zero_single i0
  have hf : IsUnitLipschitz f := isUnitLipschitz_coord_smul i0 hδ
  rcases Set.mem_insert_iff.1 ((isFeasibleOfflinePolicy_iff.1 hπ) D X f hX hf) with hpi0 | hpi1
  · exact (by simpa [offlineRegret_def, hpi0, f, x0n] using h2 :
      α ≤ offlineRegret π D c2 X f x0n).trans
      (le_offlineWorstCaseRegret hπ hc2 hX hf (single_mem_forwardOptSet_single i0 (by linarith)))
  · exact (by simpa [offlineRegret_def, Set.mem_singleton_iff.1 hpi1, f, x0n] using h1 :
      α ≤ offlineRegret π D c1 X f 0).trans
      (le_offlineWorstCaseRegret hπ hc1 hX hf (zero_mem_forwardOptSet_single i0 (hα.trans h1)))

private lemma lambdaClass_halfspaceDataset {n d m : ℕ} (hn : 1 ≤ n)
    (normals : Fin m → EuclideanSpace ℝ (Fin d)) {k0 : Fin d} {alphaBar : ℝ}
    (halpha_nn : 0 ≤ alphaBar) (halpha_lt : alphaBar < Real.pi / 2)
    (hu0 : (⟨EuclideanSpace.single k0 1, sphere_mem_euclideanSingle k0⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈
        offlineKnowledgeSet (halfspaceDataset hn normals))
    (hge : ∀ c ∈ offlineKnowledgeSet (halfspaceDataset hn normals), Real.cos alphaBar ≤ c.1 k0) :
    offlineKnowledgeSet (halfspaceDataset hn normals) ∈ LambdaClass d alphaBar := by
  let D : OfflineDataset n d := halfspaceDataset hn normals
  let u0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single k0 1, sphere_mem_euclideanSingle k0⟩
  have hne : (offlineKnowledgeSet D).Nonempty := ⟨u0, hu0⟩
  have hcos_pos : 0 < Real.cos alphaBar :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], halpha_lt⟩
  have hconv : InnerProductGeometry.IsWeaklyGeodesicallyConvex (offlineKnowledgeSet D) := by
    rw [show offlineKnowledgeSet D = {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∀ a ∈ Set.range normals, 0 ≤ ⟪a, c.1⟫_ℝ} from by
      ext c; rw [mem_offlineKnowledgeSet_halfspaceDataset]; simp]
    refine InnerProductGeometry.isWeaklyGeodesicallyConvex_iInter_closedHalfspace _ fun u hu hnu ↦
      ?_
    have h1 :=
      hge u ((mem_offlineKnowledgeSet_halfspaceDataset hn normals u).2 (by simpa using hu))
    have h2 := hge (-u) ((mem_offlineKnowledgeSet_halfspaceDataset hn normals (-u)).2
      fun i ↦ hnu (normals i) ⟨i, rfl⟩)
    linarith [show (-u).1 k0 = -u.1 k0 from rfl]
  have hα : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      offlineKnowledgeSet D) ≤ alphaBar := by
    rw [uncertaintyAngle_def]
    refine InnerProductGeometry.sphericalCircumradius_le_of_mem_sphere (hne.image _) u0 ?_
    rintro _ ⟨c, hc, rfl⟩
    have hle_cos : Real.cos alphaBar ≤ ⟪c.1, (u0 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      simpa [u0, EuclideanSpace.inner_single_right] using hge c hc
    rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner (coe_sphere_ne_zero c)
      (norm_eq_of_mem_sphere u0), norm_eq_of_mem_sphere c, inv_one, one_smul,
      ← Real.arccos_cos halpha_nn (halpha_lt.trans (by linarith [Real.pi_pos])).le]
    exact Real.arccos_le_arccos hle_cos
  exact mem_lambdaClass_iff.2 ⟨hne, isClosed_offlineKnowledgeSet D, hconv, hα⟩

private lemma exists_hemisphereDataset_lower_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {alphaBar : ℝ} (halpha : Real.pi / 2 ≤ alphaBar) :
    ∃ D : OfflineDataset n d, offlineKnowledgeSet D ∈ LambdaClass d alphaBar ∧
      ∀ π : OfflinePolicy n d, IsFeasibleOfflinePolicy π → 1 ≤ offlineWorstCaseRegret π D := by
  let k0 : Fin d := ⟨0, by omega⟩; let k1 : Fin d := ⟨1, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k0 1
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k1 1
  let D : OfflineDataset n d := halfspaceDataset hn (fun _ : Fin 1 ↦ e0)
  have hmem_iff : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      c ∈ offlineKnowledgeSet D ↔ 0 ≤ ⟪e0, c.1⟫_ℝ := fun c ↦ by
    rw [mem_offlineKnowledgeSet_halfspaceDataset]; exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  let u0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨e0, sphere_mem_euclideanSingle k0⟩
  have hne : (offlineKnowledgeSet D).Nonempty := ⟨u0, (hmem_iff u0).2 <| by
    change 0 ≤ ⟪e0, e0⟫_ℝ; rw [real_inner_self_eq_norm_sq, norm_euclideanSingle_one k0]; norm_num⟩
  have hconv : InnerProductGeometry.IsWeaklyGeodesicallyConvex (offlineKnowledgeSet D) := by
    rw [show offlineKnowledgeSet D = {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      0 ≤ ⟪e0, c.1⟫_ℝ} from Set.ext hmem_iff]
    exact InnerProductGeometry.isWeaklyGeodesicallyConvex_closedHalfspace
      (by simpa [finrank_euclideanSpace_fin] using hd) e0
  have hα : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      offlineKnowledgeSet D) ≤ alphaBar := by
    rw [uncertaintyAngle_def]
    refine (InnerProductGeometry.sphericalCircumradius_le_of_mem_sphere (hne.image _) u0 ?_).trans
      halpha
    rintro _ ⟨c, hc, rfl⟩
    rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner (coe_sphere_ne_zero c)
      (norm_eq_of_mem_sphere u0), norm_eq_of_mem_sphere c, inv_one, one_smul]
    exact Real.arccos_le_pi_div_two.2 (by rw [real_inner_comm]; exact (hmem_iff c).1 hc)
  have hk01 : k0 ≠ k1 := fin_mk_ne (by omega) (by omega) (by omega)
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by
    rw [inner_single_one_left]; simp [e1, EuclideanSpace.single, hk01.symm]
  let c1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨e1, sphere_mem_euclideanSingle k1⟩
  let c2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨-e1, mem_sphere_zero_iff_norm.2 (by rw [norm_neg]; exact norm_euclideanSingle_one k1)⟩
  have h1 : (1 : ℝ) ≤ ⟪e1, c1.1⟫_ℝ := by
    change (1 : ℝ) ≤ ⟪e1, e1⟫_ℝ
    rw [real_inner_self_eq_norm_sq, norm_euclideanSingle_one k1, one_pow]
  have h2 : (1 : ℝ) ≤ -⟪e1, c2.1⟫_ℝ := by
    change (1 : ℝ) ≤ -⟪e1, -e1⟫_ℝ
    rw [inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, norm_euclideanSingle_one k1,
      one_pow]
  exact ⟨D, mem_lambdaClass_iff.2 ⟨hne, isClosed_offlineKnowledgeSet D, hconv, hα⟩, fun π hπ ↦
    two_point_adversarial_lower_bound hn
      ((hmem_iff _).2 (by change 0 ≤ ⟪e0, e1⟫_ℝ; rw [he01]))
      ((hmem_iff _).2 (by change 0 ≤ ⟪e0, -e1⟫_ℝ; rw [inner_neg_right, he01, neg_zero]))
      (norm_euclideanSingle_one k1).le zero_le_one h1 h2 hπ⟩

private lemma exists_singletonDataset_lower_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) :
    ∃ D : OfflineDataset n d, offlineKnowledgeSet D ∈ LambdaClass d 0 ∧
      ∀ π : OfflinePolicy n d, IsFeasibleOfflinePolicy π → 0 ≤ offlineWorstCaseRegret π D := by
  let k0 : Fin d := ⟨0, by omega⟩
  let normals : Fin (d + d) → EuclideanSpace ℝ (Fin d) := Fin.addCases
    (fun k ↦ EuclideanSpace.single k 1)
    (fun k ↦ if k = k0 then EuclideanSpace.single k0 1 else -EuclideanSpace.single k 1)
  let D : OfflineDataset n d := halfspaceDataset hn normals
  let u0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single k0 1, sphere_mem_euclideanSingle k0⟩
  have hmem_u0 : u0 ∈ offlineKnowledgeSet D := by
    rw [mem_offlineKnowledgeSet_halfspaceDataset, Fin.forall_fin_add]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · dsimp only [normals]; rw [Fin.addCases_left, inner_single_one_left]
      by_cases hk : k = k0 <;> simp [u0, EuclideanSpace.single, hk]
    · dsimp only [normals]; rw [Fin.addCases_right]
      split_ifs with hk <;>
        simp [u0, EuclideanSpace.single, inner_neg_left, inner_single_one_left, hk]
  have hc_ge : ∀ c ∈ offlineKnowledgeSet D, Real.cos 0 ≤ c.1 k0 := fun c hc ↦ by
    rw [mem_offlineKnowledgeSet_halfspaceDataset, Fin.forall_fin_add] at hc
    have hnonneg : ∀ k : Fin d, 0 ≤ c.1 k := fun k ↦ by
      simpa [normals, Fin.addCases_left, inner_single_one_left] using hc.1 k
    have hc_eq : c.1 = (c.1 k0) • EuclideanSpace.single k0 (1 : ℝ) := by
      ext k; by_cases hk0 : k = k0
      · subst hk0; simp [EuclideanSpace.single]
      · have hk := hc.2 k
        simp only [normals, Fin.addCases_right, hk0, ite_false, inner_neg_left,
          inner_single_one_left, neg_nonneg] at hk
        simp [le_antisymm hk (hnonneg k), EuclideanSpace.single, hk0]
    have hc_norm : c.1 k0 = 1 := by
      have hn1 := norm_eq_of_mem_sphere c
      rwa [hc_eq, norm_smul, norm_euclideanSingle_one k0, mul_one,
        Real.norm_of_nonneg (hnonneg k0)] at hn1
    rw [Real.cos_zero, hc_norm]
  exact ⟨D, lambdaClass_halfspaceDataset hn normals le_rfl Real.pi_div_two_pos hmem_u0 hc_ge,
    fun π hπ ↦ offlineWorstCaseRegret_nonneg hπ D⟩

private lemma exists_wedgeDataset_lower_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {alphaBar : ℝ} (halpha_pos : 0 < alphaBar) (halpha_lt : alphaBar < Real.pi / 2) :
    ∃ D : OfflineDataset n d, offlineKnowledgeSet D ∈ LambdaClass d alphaBar ∧
      ∀ π : OfflinePolicy n d, IsFeasibleOfflinePolicy π →
        Real.sin alphaBar ≤ offlineWorstCaseRegret π D := by
  let k0 : Fin d := ⟨0, by omega⟩; let k1 : Fin d := ⟨1, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k0 1
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k1 1
  have hk01 : k0 ≠ k1 := fin_mk_ne (by omega) (by omega) (by omega)
  have hk_ge2 : ∀ k : Fin d, 2 ≤ k.1 → k ≠ k0 ∧ k ≠ k1 := fun k hk ↦
    ⟨fin_mk_ne k.2 (by omega) (by omega), fin_mk_ne k.2 (by omega) (by omega)⟩
  let normals : Fin (2 + ((d - 2) + (d - 2))) → EuclideanSpace ℝ (Fin d) := Fin.addCases
    ![(Real.sin alphaBar) • e0 + (Real.cos alphaBar) • e1,
      (Real.sin alphaBar) • e0 - (Real.cos alphaBar) • e1]
    (Fin.addCases (fun m ↦ EuclideanSpace.single ⟨m.1 + 2, by omega⟩ 1)
      (fun m ↦ -EuclideanSpace.single ⟨m.1 + 2, by omega⟩ 1))
  let D : OfflineDataset n d := halfspaceDataset hn normals
  have hsin_pos : 0 < Real.sin alphaBar :=
    Real.sin_pos_of_pos_of_lt_pi halpha_pos (halpha_lt.trans (by linarith [Real.pi_pos]))
  have hcos_pos : 0 < Real.cos alphaBar :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], halpha_lt⟩
  have hmem_char : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      c ∈ offlineKnowledgeSet D ↔
        (0 ≤ Real.sin alphaBar * c.1 k0 + Real.cos alphaBar * c.1 k1 ∧
         0 ≤ Real.sin alphaBar * c.1 k0 - Real.cos alphaBar * c.1 k1 ∧
         ∀ k : Fin d, 2 ≤ k.1 → c.1 k = 0) := fun c ↦ by
    rw [mem_offlineKnowledgeSet_halfspaceDataset, Fin.forall_fin_add, Fin.forall_fin_add,
      Fin.forall_fin_two]
    simp only [normals, Fin.addCases_left, Fin.addCases_right, Matrix.cons_val_zero,
      Matrix.cons_val_one, e0, e1, inner_add_left, inner_sub_left, inner_neg_left,
      real_inner_smul_left, inner_single_one_left, neg_nonneg]
    refine ⟨fun ⟨⟨h0, h1⟩, ⟨hp, hn'⟩⟩ ↦ ⟨h0, h1, fun k hk ↦ ?_⟩, fun ⟨h0, h1, hk⟩ ↦
      ⟨⟨h0, h1⟩, ⟨fun m ↦ le_of_eq (hk _ (by dsimp; omega)).symm,
        fun m ↦ le_of_eq (hk _ (by dsimp; omega))⟩⟩⟩
    have hk' : (⟨k.1 - 2 + 2, by omega⟩ : Fin d) = k := Fin.ext (by dsimp; omega)
    exact le_antisymm (hk' ▸ hn' ⟨k.1 - 2, by omega⟩) (hk' ▸ hp ⟨k.1 - 2, by omega⟩)
  have hc0_ge : ∀ c ∈ offlineKnowledgeSet D, Real.cos alphaBar ≤ c.1 k0 := fun c hc ↦ by
    obtain ⟨h0, h1, hk⟩ := (hmem_char c).1 hc
    have hc_eq : c.1 = (c.1 k0) • e0 + (c.1 k1) • e1 := by
      ext k; by_cases h0k : k = k0
      · subst h0k; simp [e0, e1, EuclideanSpace.single, hk01]
      · by_cases h1k : k = k1
        · subst h1k; simp [e0, e1, EuclideanSpace.single, hk01.symm]
        · have hk2 : 2 ≤ k.1 := by
            by_contra hlt; interval_cases hkval : k.1 <;>
              [exact h0k (Fin.ext hkval); exact h1k (Fin.ext hkval)]
          simp [hk k hk2, e0, e1, EuclideanSpace.single, h0k, h1k]
    have hsum_sq : (c.1 k0) ^ 2 + (c.1 k1) ^ 2 = 1 := by
      have hnorm : ‖c.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere c, one_pow]
      rwa [hc_eq, norm_sq_smul_add_smul_single hk01] at hnorm
    have hc0_nn : 0 ≤ c.1 k0 := by nlinarith
    have hsq_ge : (Real.cos alphaBar) ^ 2 ≤ (c.1 k0) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq alphaBar, mul_nonneg h0 h1]
    nlinarith
  let u0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨e0, sphere_mem_euclideanSingle k0⟩
  have hu0 : u0 ∈ offlineKnowledgeSet D := (hmem_char u0).2
    ⟨by simp [u0, e0, EuclideanSpace.single, hk01.symm, hsin_pos.le],
     by simp [u0, e0, EuclideanSpace.single, hk01.symm, hsin_pos.le],
     fun k hk ↦ by simp [u0, e0, EuclideanSpace.single, (hk_ge2 k hk).1]⟩
  let mkVec (s : ℝ) : EuclideanSpace ℝ (Fin d) := (Real.cos alphaBar) • e0 + s • e1
  have hmk : ∀ s : ℝ, s ^ 2 = (Real.sin alphaBar) ^ 2 → |s| ≤ Real.sin alphaBar →
      ∃ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        c ∈ offlineKnowledgeSet D ∧ ⟪e1, c.1⟫_ℝ = s := fun s hs hbd ↦ by
    have hsq : ‖mkVec s‖ ^ 2 = 1 := by
      simp only [mkVec, e0, e1, norm_sq_smul_add_smul_single hk01]
      linarith [hs, Real.sin_sq_add_cos_sq alphaBar]
    let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨mkVec s, mem_sphere_zero_iff_norm.2 (by nlinarith [norm_nonneg (mkVec s)])⟩
    have hk0 : c.1 k0 = Real.cos alphaBar := by
      simp [c, mkVec, e0, e1, EuclideanSpace.single, hk01]
    have hk1 : c.1 k1 = s := by simp [c, mkVec, e0, e1, EuclideanSpace.single, hk01.symm]
    have hmul : |Real.cos alphaBar * s| ≤ Real.sin alphaBar * Real.cos alphaBar := by
      rw [abs_mul, abs_of_pos hcos_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hbd hcos_pos.le
    refine ⟨c, (hmem_char c).2 ⟨by rw [hk0, hk1]; linarith [(abs_le.1 hmul).1],
      by rw [hk0, hk1]; linarith [(abs_le.1 hmul).2], fun k hk ↦ ?_⟩, ?_⟩
    · simp [c, mkVec, e0, e1, EuclideanSpace.single, (hk_ge2 k hk).1, (hk_ge2 k hk).2]
    · rw [inner_single_one_left, hk1]
  obtain ⟨c1, hc1_mem, h1⟩ := hmk (Real.sin alphaBar) rfl (by rw [abs_of_pos hsin_pos])
  obtain ⟨c2, hc2_mem, h2⟩ :=
    hmk (-Real.sin alphaBar) (neg_sq _) (by rw [abs_neg, abs_of_pos hsin_pos])
  exact ⟨D, lambdaClass_halfspaceDataset hn normals halpha_pos.le halpha_lt hu0 hc0_ge,
    fun π hπ ↦ two_point_adversarial_lower_bound hn hc1_mem hc2_mem
      (norm_euclideanSingle_one k1).le hsin_pos.le h1.symm.le (by rw [h2, neg_neg]) hπ⟩

/-- Theorem 1: exact offline minimax regret over
`LambdaClass d alphaBar` equals `sin alphaBar` when `alphaBar < π / 2` and `1` otherwise, and is
attained by `circumcenterOfflinePolicy n d`. -/
theorem one_period_problem {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {alphaBar : ℝ} (halpha : alphaBar ∈ Set.Icc 0 Real.pi) :
    sSup {v : ℝ | ∃ D : OfflineDataset n d, offlineKnowledgeSet D ∈ LambdaClass d alphaBar ∧
      sInf {r : ℝ | ∃ π : OfflinePolicy n d, IsFeasibleOfflinePolicy π ∧
        offlineWorstCaseRegret π D = r} = v} =
      (if alphaBar < Real.pi / 2 then Real.sin alphaBar else 1) ∧
    ∀ D : OfflineDataset n d, offlineKnowledgeSet D ∈ LambdaClass d alphaBar →
      offlineWorstCaseRegret (circumcenterOfflinePolicy n d) D ≤
        if alphaBar < Real.pi / 2 then Real.sin alphaBar else 1 := by
  set target : ℝ := if alphaBar < Real.pi / 2 then Real.sin alphaBar else 1
  have hinf_le_target : ∀ D : OfflineDataset n d,
      offlineKnowledgeSet D ∈ LambdaClass d alphaBar →
      sInf {r : ℝ | ∃ π : OfflinePolicy n d, IsFeasibleOfflinePolicy π ∧
        offlineWorstCaseRegret π D = r} ≤ target := fun D hD ↦ by
    have hbdd : BddBelow {r : ℝ | ∃ π : OfflinePolicy n d, IsFeasibleOfflinePolicy π ∧
        offlineWorstCaseRegret π D = r} :=
      ⟨0, fun _ ⟨_, hπ, hr⟩ ↦ hr ▸ offlineWorstCaseRegret_nonneg hπ D⟩
    exact (csInf_le hbdd ⟨circumcenterOfflinePolicy n d,
      isFeasibleOfflinePolicy_circumcenterOfflinePolicy n d, rfl⟩).trans
      (offlineWorstCaseRegret_circumcenterOfflinePolicy_le_of_mem_lambdaClass hD)
  refine ⟨le_antisymm ?_ ?_, fun _ hD ↦
    offlineWorstCaseRegret_circumcenterOfflinePolicy_le_of_mem_lambdaClass hD⟩
  · exact Real.sSup_le (fun _ ⟨D, hD, hr⟩ ↦ hr ▸ hinf_le_target D hD)
      (truncSin_nonneg halpha.1 halpha.2)
  · obtain ⟨Dstar, hDstar, hreg_star⟩ : ∃ D : OfflineDataset n d,
        offlineKnowledgeSet D ∈ LambdaClass d alphaBar ∧
          ∀ π : OfflinePolicy n d, IsFeasibleOfflinePolicy π →
            target ≤ offlineWorstCaseRegret π D := by
      by_cases hlt : alphaBar < Real.pi / 2
      · rw [show target = Real.sin alphaBar from ite_eq_left_iff.2 fun h ↦ absurd hlt h]
        rcases eq_or_lt_of_le halpha.1 with h0 | hpos
        · rw [← h0, Real.sin_zero]; exact exists_singletonDataset_lower_bound hn hd
        · exact exists_wedgeDataset_lower_bound hn hd hpos hlt
      · rw [show target = 1 from ite_eq_right_iff.2 fun h ↦ absurd h hlt]
        exact exists_hemisphereDataset_lower_bound hn hd (not_lt.1 hlt)
    have hinf_ge : target ≤ sInf {r : ℝ | ∃ π : OfflinePolicy n d, IsFeasibleOfflinePolicy π ∧
        offlineWorstCaseRegret π Dstar = r} :=
      le_csInf ⟨_, circumcenterOfflinePolicy n d,
          isFeasibleOfflinePolicy_circumcenterOfflinePolicy n d, rfl⟩
        fun _ ⟨π, hπ, hr⟩ ↦ hr ▸ hreg_star π hπ
    exact hinf_ge.trans (le_csSup ⟨target, fun _ ⟨D, hD, hv⟩ ↦ hv ▸ hinf_le_target D hD⟩
      ⟨Dstar, hDstar, rfl⟩)

end Papers.arxiv_2106_14015
