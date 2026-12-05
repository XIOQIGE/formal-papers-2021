module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Debnath, Debdas Ghosh, Radko
   Mesiar, Ram Surat Chauhan, "Generalized-Hukuhara Subgradient and its Application in
   Optimization Problem with Interval-valued Functions", arXiv:2104.07497 (v1),
   https://arxiv.org/abs/2104.07497. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.Convex.DirectionalDerivative
public import Papers.arxiv_2104_07497.Subdifferential

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directional-Derivative Characterizations and Singleton `gH`-Subdifferential Criterion

This module formalizes Section 3, lines 711--778 (``, ``) and
Remark 6(i) (``) of Debnath, Ghosh, Mesiar, and Chauhan (`arXiv:2104.07497v1`) under
standard Lean axioms:

1. **Directional-derivative characterizations**: counterexample
   `exists_not_mem_ghSubdiffVec_of_forall_mem_domain_dirDeriv` to quantifying over `h ∈ X`,
   interior equivalence `mem_ghSubdiffVec_iff_forall_compLe_ghDirDeriv_of_mem_interior`, and
   feasible-direction equivalences `mem_ghSubdiffVec_iff_forall_feasible_hasGHDirDerivAt`,
   `mem_ghSubdiffVec_iff_forall_feasible_dir`, and
   `mem_ghSubdiffVec_iff_forall_feasible_dir_of_isGHLipschitzOn`.
2. **Singleton criterion at differentiable points and Karaman comparison**:
   `ghSubdiffVec_subset_singleton_intervalGrad_of_mem_interior`,
   `ghSubdiffVec_eq_singleton_intervalGrad`, sharpness counterexamples omitting convexity or
   interiority, and `exists_ghSubdiffLin_disjoint_pure_strongDual`.

## Main declarations

* `Papers.arxiv_2104_07497.exists_not_mem_ghSubdiffVec_of_forall_mem_domain_dirDeriv`,
  `Papers.arxiv_2104_07497.mem_ghSubdiffVec_iff_forall_compLe_ghDirDeriv_of_mem_interior`,
  `Papers.arxiv_2104_07497.mem_ghSubdiffVec_iff_forall_feasible_hasGHDirDerivAt`,
  `Papers.arxiv_2104_07497.mem_ghSubdiffVec_iff_forall_feasible_dir`.
* `Papers.arxiv_2104_07497.ghSubdiffVec_subset_singleton_intervalGrad_of_mem_interior`,
  `Papers.arxiv_2104_07497.ghSubdiffVec_eq_singleton_intervalGrad`,
  `Papers.arxiv_2104_07497.exists_isGHDiffAt_ghSubdiffVec_eq_empty`,
  `Papers.arxiv_2104_07497.exists_boundary_ghSubdiffVec_ne_singleton_intervalGrad`,
  `Papers.arxiv_2104_07497.exists_ghSubdiffLin_disjoint_pure_strongDual`.

## Source correspondence

* Lemma 3.2 (``):
  `exists_not_mem_ghSubdiffVec_of_forall_mem_domain_dirDeriv`,
  `mem_ghSubdiffVec_iff_forall_compLe_ghDirDeriv_of_mem_interior`,
  `mem_ghSubdiffVec_iff_forall_feasible_hasGHDirDerivAt`,
  `mem_ghSubdiffVec_iff_forall_feasible_dir`.
* Theorem 3.2 (``) & Remark 6(i) (``):
  `ghSubdiffVec_subset_singleton_intervalGrad_of_mem_interior`,
  `ghSubdiffVec_eq_singleton_intervalGrad`, `exists_isGHDiffAt_ghSubdiffVec_eq_empty`,
  `exists_boundary_ghSubdiffVec_ne_singleton_intervalGrad`,
  `isGHContinuousLinearIVF_pure_strongDual`, `exists_ghSubdiffLin_disjoint_pure_strongDual`.

## Formalization Notes

* Lemma 3.2 (``): quantifying over `h ∈ X` fails when `0 ∉ X`
  (`exists_not_mem_ghSubdiffVec_of_forall_mem_domain_dirDeriv`); repaired at interior points and
  along feasible directions.
* Theorem 3.2 (``): `ghSubdiffVec F X x₀ = {intervalGrad F x₀}` requires both
  convexity (`exists_isGHDiffAt_ghSubdiffVec_eq_empty`) and `x₀ ∈ interior X`
  (`exists_boundary_ghSubdiffVec_ne_singleton_intervalGrad`).
-/

@[expose] public section

open Set Filter Topology NonemptyInterval
open scoped Pointwise

namespace Papers.arxiv_2104_07497

/-! ### Directional-Derivative Characterizations of `gH`-Subgradients -/

/-- Counterexample to quantifying directional-derivative dominance over `h ∈ X` instead of feasible
directions `x - x₀` (or all directions `h` at interior points): on `X = [1, 2]`,
`F(x) = pure |x 0 - 3 / 2|`, `x₀ = 3 / 2 ∈ interior X`, and `G = pure (-5)`, every `h ∈ X`
satisfies `HasGHDirDerivAt F (pure (h 0)) x₀ h` and `intervalDot h G ≼ ghDirDeriv F x₀ h`, yet
`G ∉ ghSubdiffVec F X x₀`. -/
theorem exists_not_mem_ghSubdiffVec_of_forall_mem_domain_dirDeriv :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (1 : ℝ) 2}
    let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ pure |x 0 - 3 / 2|
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 2)
    let G : Fin 1 → NonemptyInterval ℝ := fun _ ↦ pure (-5)
    x₀ ∈ interior X ∧
      IsConvexIVF X F ∧
      (∀ h ∈ X, HasGHDirDerivAt F (pure (h 0)) x₀ h ∧
        compLe (intervalDot h G) (ghDirDeriv F x₀ h)) ∧
      G ∉ ghSubdiffVec F X x₀ := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (1 : ℝ) 2}
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ pure |x 0 - 3 / 2|
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 2)
  let G : Fin 1 → NonemptyInterval ℝ := fun _ ↦ pure (-5)
  have hx₀0 : x₀ 0 = 3 / 2 := by simp [x₀]
  have hx₀_int : x₀ ∈ interior X := by
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 < x 0 ∧ x 0 < 2}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
    have hU_sub : U ⊆ X := fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
    exact mem_interior.mpr ⟨U, hU_sub, hU_open, by simp only [U, mem_ofPred_eq, hx₀0]; norm_num⟩
  have hX_conv : Convex ℝ X :=
    (convex_Icc (1 : ℝ) 2).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  have hF_conv : IsConvexIVF X F := by
    have hc : ConvexOn ℝ X (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0 - 3 / 2|) := by
      refine ⟨hX_conv, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hlin : a * x 0 + b * y 0 - 3 / 2 = a * (x 0 - 3 / 2) + b * (y 0 - 3 / 2) := by
        calc a * x 0 + b * y 0 - 3 / 2 = a * x 0 + b * y 0 - (a + b) * (3 / 2) := by
              rw [hab, one_mul]
          _ = a * (x 0 - 3 / 2) + b * (y 0 - 3 / 2) := by ring
      rw [hlin]
      calc |a * (x 0 - 3 / 2) + b * (y 0 - 3 / 2)|
          ≤ |a * (x 0 - 3 / 2)| + |b * (y 0 - 3 / 2)| := abs_add_le _ _
        _ = a * |x 0 - 3 / 2| + b * |y 0 - 3 / 2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact isConvexIVF_iff_endpoints.mpr ⟨hc, hc⟩
  have hdir : ∀ h ∈ X, HasGHDirDerivAt F (pure (h 0)) x₀ h ∧
      compLe (intervalDot h G) (ghDirDeriv F x₀ h) := by
    intro h hh
    have hh_pos : 0 < h 0 := by linarith [hh.1]
    have hd : HasGHDirDerivAt F (pure (h 0)) x₀ h := by
      rw [hasGHDirDerivAt_def]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hval : (x₀ + t • h) 0 - 3 / 2 = t * h 0 := by
        simp [hx₀0, PiLp.add_apply, PiLp.smul_apply]
      have hFx0 : F x₀ = pure 0 := by simp [F, hx₀0]
      rw [hFx0]
      dsimp only [F]
      rw [hval, abs_of_pos (mul_pos ht hh_pos), markovSub_pure, sub_zero, smul_pure,
        inv_mul_cancel_left₀ ht.ne']
    refine ⟨hd, ?_⟩
    rw [hd.ghDirDeriv_eq, intervalDot_def, Fin.sum_univ_one]
    dsimp only [G]
    rw [smul_pure, compLe_pure_iff]
    linarith [hh.1]
  refine ⟨hx₀_int, hF_conv, hdir, fun hmem ↦ ?_⟩
  change G ∈ ghSubdiffVec F X x₀ at hmem
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx₁0 : x₁ 0 = 1 := by simp [x₁]
  have hx₁X : x₁ ∈ X := by simp [X, hx₁0]
  have hdom := hmem.2 x₁ hx₁X
  have hsub : (x₁ - x₀) 0 = -1 / 2 := by simp only [PiLp.sub_apply, hx₁0, hx₀0]; norm_num
  rw [intervalDot_def, Fin.sum_univ_one, hsub] at hdom
  have hFx1 : F x₁ = pure (1 / 2) := by
    dsimp only [F]; rw [hx₁0, show |(1 : ℝ) - 3 / 2| = 1 / 2 by norm_num]
  have hFx0 : F x₀ = pure 0 := by simp [F, hx₀0]
  rw [hFx1, hFx0, markovSub_pure, sub_zero] at hdom
  dsimp only [G] at hdom
  rw [smul_pure, compLe_pure_iff] at hdom
  norm_num at hdom

private lemma tendsto_inv_smul_markovSub_of_endpoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → NonemptyInterval ℝ} {x₀ h : E} {a₁ a₂ : ℝ}
    (hf₁ : Tendsto (fun t : ℝ ↦ ((F (x₀ + t • h)).fst - (F x₀).fst) / t) (𝓝[>] 0) (𝓝 a₁))
    (hf₂ : Tendsto (fun t : ℝ ↦ ((F (x₀ + t • h)).snd - (F x₀).snd) / t) (𝓝[>] 0) (𝓝 a₂)) :
    HasGHDirDerivAt F (unordered a₁ a₂) x₀ h := by
  rw [hasGHDirDerivAt_def, tendsto_iff_endpoints]
  refine ⟨(hf₁.min hf₂).congr' ?_, (hf₁.max hf₂).congr' ?_⟩ <;>
    (filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t);
     have hinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le;
     rw [smul_of_nonneg hinv])
  · change min _ _ = t⁻¹ * (markovSub _ _).fst
    rw [fst_markovSub, mul_min_of_nonneg _ _ hinv, inv_mul_eq_div, inv_mul_eq_div]
  · change max _ _ = t⁻¹ * (markovSub _ _).snd
    rw [snd_markovSub, mul_max_of_nonneg _ _ hinv, inv_mul_eq_div, inv_mul_eq_div]

/-- At any interior point `x₀ ∈ interior X` of a convex interval-valued function `F` on a real
topological vector space, the directional `gH`-derivative exists in every direction `h` and equals
`unordered (rightDirDerivOn f̲ X x₀ h) (rightDirDerivOn f̅ X x₀ h)`. -/
theorem hasGHDirDerivAt_of_mem_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {X : Set E} {F : E → NonemptyInterval ℝ} (hF : IsConvexIVF X F)
    {x₀ : E} (hx₀ : x₀ ∈ interior X) (h : E) :
    HasGHDirDerivAt F
      (unordered (TauCeti.rightDirDerivOn (fun x ↦ (F x).fst) X x₀ h)
        (TauCeti.rightDirDerivOn (fun x ↦ (F x).snd) X x₀ h))
      x₀ h := by
  rcases isConvexIVF_iff_endpoints.mp hF with ⟨hf₁, hf₂⟩
  obtain ⟨δ, hδ, hmem⟩ := TauCeti.radially_internal_of_mem_interior hx₀ h
  have hseg : ∃ δ' : ℝ, 0 < δ' ∧ x₀ - δ' • h ∈ X ∧ x₀ + δ' • h ∈ X :=
    ⟨δ, hδ, by simpa [sub_eq_add_neg, _root_.neg_smul] using hmem (-δ) (by simp [abs_of_pos hδ]),
      hmem δ (by rw [abs_of_pos hδ])⟩
  have hx₀X : x₀ ∈ X := interior_subset hx₀
  exact tendsto_inv_smul_markovSub_of_endpoints
    (TauCeti.tendsto_rightDirDerivOn hf₁ hx₀X hseg)
    (TauCeti.tendsto_rightDirDerivOn hf₂ hx₀X hseg)

/-- Value of `ghDirDeriv F x₀ h` at `x₀ ∈ interior X` for a convex interval-valued function `F`. -/
theorem ghDirDeriv_eq_unordered_rightDirDerivOn_of_mem_interior {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {X : Set E} {F : E → NonemptyInterval ℝ} (hF : IsConvexIVF X F)
    {x₀ : E} (hx₀ : x₀ ∈ interior X) (h : E) :
    ghDirDeriv F x₀ h =
      unordered (TauCeti.rightDirDerivOn (fun x ↦ (F x).fst) X x₀ h)
        (TauCeti.rightDirDerivOn (fun x ↦ (F x).snd) X x₀ h) :=
  (hasGHDirDerivAt_of_mem_interior hF hx₀ h).ghDirDeriv_eq

/-- Sharp interior-point directional-derivative characterization of `ghSubdiffVec`: if `F` is
convex on `X` and `x₀ ∈ interior X`, then `ghDirDeriv F x₀ h` exists in every direction `h` and
`G ∈ ghSubdiffVec F X x₀ ↔ ∀ h, intervalDot h G ≼ ghDirDeriv F x₀ h`. -/
theorem mem_ghSubdiffVec_iff_forall_compLe_ghDirDeriv_of_mem_interior {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) (hx₀ : x₀ ∈ interior X) {G : Fin n → NonemptyInterval ℝ} :
    G ∈ ghSubdiffVec F X x₀ ↔
      ∀ h : EuclideanSpace ℝ (Fin n), compLe (intervalDot h G) (ghDirDeriv F x₀ h) := by
  have hx₀X : x₀ ∈ X := interior_subset hx₀
  have hd_all : ∀ h : EuclideanSpace ℝ (Fin n), HasGHDirDerivAt F (ghDirDeriv F x₀ h) x₀ h :=
    fun h ↦ (ghDirDeriv_eq_unordered_rightDirDerivOn_of_mem_interior hF hx₀ h) ▸
      hasGHDirDerivAt_of_mem_interior hF hx₀ h
  constructor
  · intro hG h
    obtain ⟨δ, hδ, hmem⟩ := TauCeti.radially_internal_of_mem_interior hx₀ h
    refine compLe_of_tendsto tendsto_const_nhds (hd_all h) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have hxt : x₀ + t • h ∈ X := hmem t (by rw [abs_of_pos ht.1]; exact ht.2.le)
    have hdom := hG.2 (x₀ + t • h) hxt
    rw [add_sub_cancel_left, intervalDot_smul_left] at hdom
    have hscale := compLe_smul_of_nonneg (inv_nonneg.mpr ht.1.le) hdom
    rwa [← mul_smul_real, inv_mul_cancel₀ ht.1.ne', one_smul] at hscale
  · intro hdir
    refine ⟨hx₀X, fun x hx ↦ ?_⟩
    exact compLe_trans (hdir (x - x₀))
      (hF.compLe_of_hasGHDirDerivAt hx₀X hx (hd_all (x - x₀)))

private lemma tendsto_secant_of_bddBelow_Ioc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {f : E → ℝ} (hf : ConvexOn ℝ X f) {x₀ x : E} (hx₀ : x₀ ∈ X) (hx : x ∈ X)
    {B : ℝ} (hB : ∀ t ∈ Ioc (0 : ℝ) 1, B ≤ (f (x₀ + t • (x - x₀)) - f x₀) / t) :
    ∃ α : ℝ, Tendsto (fun t : ℝ ↦ (f (x₀ + t • (x - x₀)) - f x₀) / t) (𝓝[>] 0) (𝓝 α) := by
  let S := (fun t : ℝ ↦ (f (x₀ + t • (x - x₀)) - f x₀) / t) '' Ioc (0 : ℝ) 1
  have hne : S.Nonempty := ⟨_, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩
  have hbdd : BddBelow S := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩
  refine ⟨sInf S, tendsto_order.mpr ⟨fun l hl ↦ ?_, fun m hm ↦ ?_⟩⟩
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact hl.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, ht₁m⟩ := exists_lt_of_csInf_lt hne hm
    have hxt₁ : x₀ + t₁ • (x - x₀) ∈ X :=
      TauCeti.add_smul_mem_of_le hf.1 hx₀ ht₁.1.le ht₁.2 zero_lt_one (by simp [hx])
    filter_upwards [Ioo_mem_nhdsGT ht₁.1] with t ht
    exact (TauCeti.secant_mono_forward hf hx₀ ht.1 ht.2.le hxt₁).trans_lt ht₁m

/-- Whenever `F` is convex on `X` and `G ∈ ghSubdiffVec F X x₀`, the directional `gH`-derivative of
`F` at `x₀` along every feasible direction `x - x₀` (`x ∈ X`) exists and dominates
`intervalDot (x - x₀) G`. -/
theorem hasGHDirDerivAt_of_mem_ghSubdiffVec {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) {G : Fin n → NonemptyInterval ℝ}
    (hG : G ∈ ghSubdiffVec F X x₀) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    ∃ L : NonemptyInterval ℝ,
      HasGHDirDerivAt F L x₀ (x - x₀) ∧ compLe (intervalDot (x - x₀) G) L := by
  rcases isConvexIVF_iff_endpoints.mp hF with ⟨hf₁, hf₂⟩
  have hx₀ : x₀ ∈ X := hG.1
  have hlb : ∀ t ∈ Ioc (0 : ℝ) 1,
      (intervalDot (x - x₀) G).fst ≤
        ((F (x₀ + t • (x - x₀))).fst - (F x₀).fst) / t ∧
      (intervalDot (x - x₀) G).fst ≤
        ((F (x₀ + t • (x - x₀))).snd - (F x₀).snd) / t := by
    intro t ht
    have hxt : x₀ + t • (x - x₀) ∈ X :=
      TauCeti.add_smul_mem_of_le hF.1 hx₀ ht.1.le ht.2 zero_lt_one (by simp [hx])
    have hdom := hG.2 (x₀ + t • (x - x₀)) hxt
    rw [add_sub_cancel_left, intervalDot_smul_left] at hdom
    have hscale := compLe_smul_of_nonneg (inv_nonneg.mpr ht.1.le) hdom
    rw [← mul_smul_real, inv_mul_cancel₀ ht.1.ne', one_smul,
      smul_of_nonneg (inv_nonneg.mpr ht.1.le), compLe_def] at hscale
    have hfst := hscale.1
    change (intervalDot (x - x₀) G).fst ≤ t⁻¹ * (markovSub _ _).fst at hfst
    rw [fst_markovSub, mul_min_of_nonneg _ _ (inv_nonneg.mpr ht.1.le), inv_mul_eq_div,
      inv_mul_eq_div, le_min_iff] at hfst
    exact hfst
  obtain ⟨α₁, hα₁⟩ := tendsto_secant_of_bddBelow_Ioc hf₁ hx₀ hx fun t ht ↦ (hlb t ht).1
  obtain ⟨α₂, hα₂⟩ := tendsto_secant_of_bddBelow_Ioc hf₂ hx₀ hx fun t ht ↦ (hlb t ht).2
  have hd := tendsto_inv_smul_markovSub_of_endpoints hα₁ hα₂
  refine ⟨unordered α₁ α₂, hd, compLe_of_tendsto tendsto_const_nhds hd ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hxt : x₀ + t • (x - x₀) ∈ X :=
    TauCeti.add_smul_mem_of_le hF.1 hx₀ ht.1.le ht.2 zero_lt_one (by simp [hx])
  have hdom := hG.2 (x₀ + t • (x - x₀)) hxt
  rw [add_sub_cancel_left, intervalDot_smul_left] at hdom
  have hscale := compLe_smul_of_nonneg (inv_nonneg.mpr ht.1.le) hdom
  rwa [← mul_smul_real, inv_mul_cancel₀ ht.1.ne', one_smul] at hscale

/-- Unconditional feasible-direction characterization of `ghSubdiffVec` on any convex domain `X`
at any point `x₀ ∈ X`: `G ∈ ghSubdiffVec F X x₀` if and only if along every feasible direction
`x - x₀` (`x ∈ X`), `F` admits a directional `gH`-derivative `L` dominating
`intervalDot (x - x₀) G`. -/
theorem mem_ghSubdiffVec_iff_forall_feasible_hasGHDirDerivAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) (hx₀ : x₀ ∈ X) {G : Fin n → NonemptyInterval ℝ} :
    G ∈ ghSubdiffVec F X x₀ ↔
      ∀ x ∈ X, ∃ L : NonemptyInterval ℝ,
        HasGHDirDerivAt F L x₀ (x - x₀) ∧ compLe (intervalDot (x - x₀) G) L :=
  ⟨fun hG _ hx ↦ hasGHDirDerivAt_of_mem_ghSubdiffVec hF hG hx,
   fun h ↦ ⟨hx₀, fun x hx ↦
     let ⟨_, hd, hle⟩ := h x hx
     compLe_trans hle (hF.compLe_of_hasGHDirDerivAt hx₀ hx hd)⟩⟩

private lemma mem_ghSubdiffVec_iff_forall_feasible_dir_aux {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) (hx₀ : x₀ ∈ X)
    (hd : ∀ x ∈ X, ∃ L : NonemptyInterval ℝ, HasGHDirDerivAt F L x₀ (x - x₀))
    {G : Fin n → NonemptyInterval ℝ} :
    G ∈ ghSubdiffVec F X x₀ ↔
      ∀ x ∈ X, compLe (intervalDot (x - x₀) G) (ghDirDeriv F x₀ (x - x₀)) := by
  rw [mem_ghSubdiffVec_iff_forall_feasible_hasGHDirDerivAt hF hx₀]
  refine forall₂_congr fun x hx ↦ ?_
  obtain ⟨L, hL⟩ := hd x hx
  rw [hL.ghDirDeriv_eq]
  exact ⟨fun ⟨L', hL', hle⟩ ↦ hL'.unique hL ▸ hle, fun hle ↦ ⟨L, hL, hle⟩⟩

/-- Feasible-direction characterization of `ghSubdiffVec` whenever `ghSubdiffVec F X x₀` is
nonempty: for `F` convex on `X`, `ghDirDeriv F x₀ (x - x₀)` exists for every `x ∈ X` and
`G ∈ ghSubdiffVec F X x₀ ↔ ∀ x ∈ X, intervalDot (x - x₀) G ≼ ghDirDeriv F x₀ (x - x₀)`. -/
theorem mem_ghSubdiffVec_iff_forall_feasible_dir {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) (hne : (ghSubdiffVec F X x₀).Nonempty)
    {G : Fin n → NonemptyInterval ℝ} :
    G ∈ ghSubdiffVec F X x₀ ↔
      ∀ x ∈ X, compLe (intervalDot (x - x₀) G) (ghDirDeriv F x₀ (x - x₀)) := by
  obtain ⟨G₀, hG₀⟩ := hne
  exact mem_ghSubdiffVec_iff_forall_feasible_dir_aux hF hG₀.1 fun _ hx ↦
    let ⟨L, hL, _⟩ := hasGHDirDerivAt_of_mem_ghSubdiffVec hF hG₀ hx
    ⟨L, hL⟩

/-- Every convex `gH`-Lipschitz interval-valued function on `X` admits a directional
`gH`-derivative at `x₀ ∈ X` along every feasible direction `x - x₀` (`x ∈ X`). -/
theorem hasGHDirDerivAt_feasible_of_isGHLipschitzOn {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} {F : E → NonemptyInterval ℝ}
    (hF : IsConvexIVF X F) (hLip : IsGHLipschitzOn X F)
    {x₀ x : E} (hx₀ : x₀ ∈ X) (hx : x ∈ X) :
    HasGHDirDerivAt F (ghDirDeriv F x₀ (x - x₀)) x₀ (x - x₀) := by
  rcases isConvexIVF_iff_endpoints.mp hF with ⟨hf₁, hf₂⟩
  rcases hLip with ⟨K, _, hK⟩
  have hlb : ∀ t ∈ Ioc (0 : ℝ) 1,
      -(K * ‖x - x₀‖) ≤ ((F (x₀ + t • (x - x₀))).fst - (F x₀).fst) / t ∧
      -(K * ‖x - x₀‖) ≤ ((F (x₀ + t • (x - x₀))).snd - (F x₀).snd) / t := by
    intro t ht
    have hxt : x₀ + t • (x - x₀) ∈ X :=
      TauCeti.add_smul_mem_of_le hF.1 hx₀ ht.1.le ht.2 zero_lt_one (by simp [hx])
    have hb := hK hxt hx₀
    rw [add_sub_cancel_left, _root_.norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, norm_markovSub,
      dist_eq] at hb
    have hb1 := (abs_le.mp ((le_max_left _ _).trans hb)).1
    have hb2 := (abs_le.mp ((le_max_right _ _).trans hb)).1
    have hdiv1 : -(K * ‖x - x₀‖) ≤ ((F (x₀ + t • (x - x₀))).fst - (F x₀).fst) / t := by
      rw [le_div_iff₀ ht.1]; linarith
    have hdiv2 : -(K * ‖x - x₀‖) ≤ ((F (x₀ + t • (x - x₀))).snd - (F x₀).snd) / t := by
      rw [le_div_iff₀ ht.1]; linarith
    exact ⟨hdiv1, hdiv2⟩
  obtain ⟨α₁, hα₁⟩ := tendsto_secant_of_bddBelow_Ioc hf₁ hx₀ hx fun t ht ↦ (hlb t ht).1
  obtain ⟨α₂, hα₂⟩ := tendsto_secant_of_bddBelow_Ioc hf₂ hx₀ hx fun t ht ↦ (hlb t ht).2
  have hd := tendsto_inv_smul_markovSub_of_endpoints hα₁ hα₂
  exact hd.ghDirDeriv_eq ▸ hd

/-- Feasible-direction characterization of `ghSubdiffVec` for any convex `gH`-Lipschitz
interval-valued function on `X` at any `x₀ ∈ X`. -/
theorem mem_ghSubdiffVec_iff_forall_feasible_dir_of_isGHLipschitzOn {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) (hLip : IsGHLipschitzOn X F) (hx₀ : x₀ ∈ X)
    {G : Fin n → NonemptyInterval ℝ} :
    G ∈ ghSubdiffVec F X x₀ ↔
      ∀ x ∈ X, compLe (intervalDot (x - x₀) G) (ghDirDeriv F x₀ (x - x₀)) :=
  mem_ghSubdiffVec_iff_forall_feasible_dir_aux hF hx₀ fun _ hx ↦
    ⟨_, hasGHDirDerivAt_feasible_of_isGHLipschitzOn hF hLip hx₀ hx⟩

/-! ### Singleton `gH`-Subdifferential at Points of `gH`-Differentiability -/

/-- At an interior point `x₀ ∈ interior X` where `F` is `gH`-differentiable (even without
convexity of `F`), every vector `gH`-subgradient of `F` equals `intervalGrad F x₀`. -/
theorem ghSubdiffVec_subset_singleton_intervalGrad_of_mem_interior {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior X) (hd : IsGHDiffAt F x₀) :
    ghSubdiffVec F X x₀ ⊆ {intervalGrad F x₀} := by
  intro G hG
  rw [mem_singleton_iff]
  have hle_all : ∀ h : EuclideanSpace ℝ (Fin n),
      compLe (intervalDot h G) (intervalDot h (intervalGrad F x₀)) := by
    intro h
    obtain ⟨δ, hδ, hmem⟩ := TauCeti.radially_internal_of_mem_interior hx₀ h
    refine compLe_of_tendsto tendsto_const_nhds (hd.hasGHDirDerivAt h) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have hxt : x₀ + t • h ∈ X := hmem t (by rw [abs_of_pos ht.1]; exact ht.2.le)
    have hdom := hG.2 (x₀ + t • h) hxt
    rw [add_sub_cancel_left, intervalDot_smul_left] at hdom
    have hscale := compLe_smul_of_nonneg (inv_nonneg.mpr ht.1.le) hdom
    rwa [← mul_smul_real, inv_mul_cancel₀ ht.1.ne', one_smul] at hscale
  have heq_all : ∀ h : EuclideanSpace ℝ (Fin n),
      intervalDot h G = intervalDot h (intervalGrad F x₀) := by
    intro h
    have hneg := hle_all (-h)
    rw [intervalDot_neg_left, intervalDot_neg_left, compLe_neg_iff] at hneg
    exact compLe_antisymm (hle_all h) hneg
  funext i
  have hi := heq_all (EuclideanSpace.single i 1)
  rwa [intervalDot_single_left, intervalDot_single_left, one_smul, one_smul] at hi

/-- Singleton `gH`-subdifferential theorem: if `F` is convex on `X`, `x₀ ∈ interior X`, and `F` is
`gH`-differentiable at `x₀`, then `ghSubdiffVec F X x₀ = {intervalGrad F x₀}`. -/
theorem ghSubdiffVec_eq_singleton_intervalGrad {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) (hx₀ : x₀ ∈ interior X) (hd : IsGHDiffAt F x₀) :
    ghSubdiffVec F X x₀ = {intervalGrad F x₀} :=
  Subset.antisymm (ghSubdiffVec_subset_singleton_intervalGrad_of_mem_interior hx₀ hd)
    (singleton_subset_iff.mpr (intervalGrad_mem_ghSubdiffVec hF (interior_subset hx₀) hd))

/-- Corollary of `ghSubdiffVec_eq_singleton_intervalGrad` under `IsGHDiffAtAdd`. -/
theorem ghSubdiffVec_eq_singleton_intervalGrad_of_isGHDiffAtAdd {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : IsConvexIVF X F) (hx₀ : x₀ ∈ interior X) (hd : IsGHDiffAtAdd F x₀) :
    ghSubdiffVec F X x₀ = {intervalGrad F x₀} :=
  ghSubdiffVec_eq_singleton_intervalGrad hF hx₀ hd.isGHDiffAt

/-- Sharpness witness omitting `IsConvexIVF`: `F(x) = pure (-‖x‖ ^ 2)` on `EuclideanSpace ℝ (Fin 1)`
satisfies both `IsGHDiffAtAdd F 0` and `IsGHDiffAt F 0` with `intervalGrad F 0 = 0`, yet
`ghSubdiffVec F univ 0 = ∅ ≠ {intervalGrad F 0}`. -/
theorem exists_isGHDiffAt_ghSubdiffVec_eq_empty :
    let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
      fun x ↦ NonemptyInterval.pure (-‖x‖ ^ 2)
    IsGHDiffAtAdd F 0 ∧
      IsGHDiffAt F 0 ∧
      intervalGrad F 0 = 0 ∧
      ghSubdiffVec F univ 0 = ∅ ∧
      ghSubdiffVec F univ 0 ≠ {intervalGrad F 0} := by
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun x ↦ NonemptyInterval.pure (-‖x‖ ^ 2)
  have hadd : HasGHDiffAtAdd F 0 0 := by
    refine ⟨fun d ↦ NonemptyInterval.pure (-‖d‖), 1, zero_lt_one, ?_, fun d _ ↦ ?_⟩
    · have hc : Continuous (fun d : EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (-‖d‖)) :=
        NonemptyInterval.continuous_pure.comp continuous_norm.neg
      simpa using hc.tendsto 0
    · simp only [F, zero_add, _root_.norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, neg_zero, markovSub_pure, sub_zero, intervalDot_zero_right, zero_add, smul_pure]
      congr 1; ring
  have hisadd : IsGHDiffAtAdd F 0 := ⟨0, hadd⟩
  have hisgh : IsGHDiffAt F 0 := hisadd.isGHDiffAt
  have hgrad : intervalGrad F 0 = 0 := hadd.hasGHDiffAt.intervalGrad_eq
  have hnot0 : (0 : Fin 1 → NonemptyInterval ℝ) ∉ ghSubdiffVec F univ 0 := by
    intro hmem
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [e₀]
    have hdom := hmem.2 e₀ (mem_univ _)
    rw [intervalDot_zero_right] at hdom
    have hFe0 : F e₀ = NonemptyInterval.pure (-1) := by simp [F, he₀_norm]
    have hF0 : F 0 = NonemptyInterval.pure 0 := by simp [F]
    rw [hFe0, hF0, markovSub_pure, sub_zero] at hdom
    have h0pure : (0 : NonemptyInterval ℝ) = NonemptyInterval.pure 0 := rfl
    rw [h0pure, compLe_pure_iff] at hdom
    norm_num at hdom
  have hemp : ghSubdiffVec F univ 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun G hG ↦ ?_
    have hsub := ghSubdiffVec_subset_singleton_intervalGrad_of_mem_interior
      (by simp : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior univ) hisgh hG
    rw [hgrad, mem_singleton_iff] at hsub
    exact hnot0 (hsub ▸ hG)
  exact ⟨hisadd, hisgh, hgrad, hemp, hemp ▸ singleton_ne_empty _ |>.symm⟩

/-- Sharpness witness omitting `x₀ ∈ interior X`: `F(x) = pure (x 0)` on the closed half-line
`X = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0}` at the boundary point `0 ∈ X` satisfies
`IsConvexIVF X F`, `IsGHDiffAtAdd F 0`, `IsGHDiffAt F 0`, and `intervalGrad F 0 = pure 1`, yet
`0 ∈ ghSubdiffVec F X 0` and `ghSubdiffVec F X 0 ≠ {intervalGrad F 0}`. -/
theorem exists_boundary_ghSubdiffVec_ne_singleton_intervalGrad :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
    let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ NonemptyInterval.pure (x 0)
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ X ∧
      IsConvexIVF X F ∧
      IsGHDiffAtAdd F 0 ∧
      IsGHDiffAt F 0 ∧
      intervalGrad F 0 = (fun _ ↦ NonemptyInterval.pure 1) ∧
      (0 : Fin 1 → NonemptyInterval ℝ) ∈ ghSubdiffVec F X 0 ∧
      ghSubdiffVec F X 0 ≠ {intervalGrad F 0} := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ NonemptyInterval.pure (x 0)
  have h0X : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]
  have hX_conv : Convex ℝ X :=
    (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  have hlin : ConvexOn ℝ X (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    ((EuclideanSpace.proj (0 : Fin 1)).toLinearMap.convexOn convex_univ).subset (subset_univ X)
      hX_conv
  have hconv : IsConvexIVF X F := isConvexIVF_iff_endpoints.mpr ⟨hlin, hlin⟩
  have hadd : HasGHDiffAtAdd F (fun _ ↦ NonemptyInterval.pure 1) 0 := by
    refine ⟨fun _ ↦ 0, 1, zero_lt_one, tendsto_const_nhds, fun d _ ↦ ?_⟩
    ext <;> simp [F, intervalDot_def]
  have hisadd : IsGHDiffAtAdd F 0 := ⟨_, hadd⟩
  have hisgh : IsGHDiffAt F 0 := hisadd.isGHDiffAt
  have hgrad : intervalGrad F 0 = fun _ ↦ NonemptyInterval.pure 1 :=
    hadd.hasGHDiffAt.intervalGrad_eq
  have h0mem : (0 : Fin 1 → NonemptyInterval ℝ) ∈ ghSubdiffVec F X 0 := by
    refine ⟨h0X, fun x hx ↦ ?_⟩
    rw [intervalDot_zero_right]
    have hFx : markovSub (F x) (F 0) = NonemptyInterval.pure (x 0) := by simp [F]
    have h0pure : (0 : NonemptyInterval ℝ) = NonemptyInterval.pure 0 := rfl
    rw [hFx, h0pure, compLe_pure_iff]
    exact hx
  refine ⟨h0X, hconv, hisadd, hisgh, hgrad, h0mem, fun heq ↦ ?_⟩
  change ghSubdiffVec F X 0 = {intervalGrad F 0} at heq
  rw [heq, hgrad, mem_singleton_iff] at h0mem
  have h1 := congrArg (fun q : NonemptyInterval ℝ ↦ q.fst) (congrFun h0mem 0)
  change (0 : ℝ) = 1 at h1
  norm_num at h1

/-- Every continuous real linear functional `ℓ : StrongDual ℝ E` embeds as a singleton-valued
`gH`-continuous linear interval-valued function `v ↦ pure (ℓ v)`. -/
theorem isGHContinuousLinearIVF_pure_strongDual {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : StrongDual ℝ E) :
    IsGHContinuousLinearIVF (fun v : E ↦ pure (ℓ v)) :=
  ⟨⟨fun v c ↦ by simp [smul_eq_mul],
    fun x y ↦ .inl (by simp [NonemptyInterval.pure_add_pure])⟩,
   NonemptyInterval.continuous_pure.comp ℓ.continuous⟩

/-- Separation between continuous linear interval-valued `gH`-subgradients and singleton-embedded
continuous real linear functionals: there exist a convex set `X`, a convex interval-valued
function `F`, and `x₀ ∈ X` such that `ghSubdiffLin F X x₀` is nonempty, yet no
`ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))` satisfies
`(fun v ↦ pure (ℓ v)) ∈ ghSubdiffLin F X x₀`. -/
theorem exists_ghSubdiffLin_disjoint_pure_strongDual :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      x₀ ∈ X ∧ IsConvexIVF X F ∧ (ghSubdiffLin F X x₀).Nonempty ∧
        ∀ ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)),
          (fun v ↦ pure (ℓ v)) ∉ ghSubdiffLin F X x₀ := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) (5 / 2)}
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun x ↦ unordered (x 0 ^ 4 + 1) (x 0 ^ 2 + 40)
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let G : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(2, 4), by norm_num⟩
  rcases polynomial_mem_ghSubdiffVec_not_isZhangSubgradientVec with
    ⟨_, hconv, hisgh, hgrad, hmem, _⟩
  have hx₀_int : x₀ ∈ interior X := by
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 5 / 2}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
    exact mem_interior.mpr ⟨U, fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩, hU_open,
      by simp only [U, mem_ofPred_eq, x₀, PiLp.single_apply, ↓reduceIte]; norm_num⟩
  refine ⟨X, F, x₀, hmem.1, hconv, ⟨_, isGHSubgradientLin_intervalDot hmem⟩, fun ℓ hℓ ↦ ?_⟩
  let c : ℝ := ℓ (EuclideanSpace.single 0 1)
  have hℓ_eq : (fun v : EuclideanSpace ℝ (Fin 1) ↦ pure (ℓ v)) =
      fun v ↦ intervalDot v (fun _ ↦ pure c) := by
    funext v
    have hv : v = v 0 • EuclideanSpace.single 0 1 := by ext i; fin_cases i; simp
    rw [intervalDot_def, Fin.sum_univ_one, smul_pure]
    congr 1; conv_lhs => rw [hv]
    simp [c, smul_eq_mul]
  have hc_mem : (fun _ : Fin 1 ↦ pure c) ∈ ghSubdiffVec F X x₀ :=
    intervalDot_mem_ghSubdiffLin_iff.mp (hℓ_eq ▸ hℓ)
  rw [ghSubdiffVec_eq_singleton_intervalGrad hconv hx₀_int hisgh, hgrad,
    mem_singleton_iff] at hc_mem
  have h1 : c = 2 := congrArg (fun q : NonemptyInterval ℝ ↦ q.fst) (congrFun hc_mem 0)
  have h2 : c = 4 := congrArg (fun q : NonemptyInterval ℝ ↦ q.snd) (congrFun hc_mem 0)
  linarith

end Papers.arxiv_2104_07497
