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

import Papers.arxiv_2106_14015.Offline
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Insufficiency of the Greedy Circumcenter Policy and Two-Dimensional Counterexample

Formalization of Section 4.1 (`OPL_Section_4.tex`) and
`Proof_Appendix.tex` (lines 258–345) of Besbes, Fonseca, and Lobel (`arXiv:2106.14015v1`) under
standard Lean axioms:

1. `greedyFailSet`, `greedyFailSet_mem_lambdaClass`, `greedyFailSet_conic_decomp`,
   `isCircumcenter_greedyFailSet`, `isCircumcenter_greedyFailSet_unique`: polyhedral-cone sphere
   slice `C_{ε, ᾱ}` (`3 ≤ d`), conic generators, `LambdaClass` membership, unique circumcenter.
2. `lemma_insuff_circumcenter` and `lemma_insuff_circumcenter_of_tan_le_two`: for `3 ≤ d`,
   `1 ≤ n`, `ᾱ ∈ (0, π / 2)`, `1 ≤ T`, linear lower bounds `sin ᾱ cos ᾱ / √(1 + 3 cos² ᾱ)`
   (unconditional) and `sin ᾱ / 4` (`tan ᾱ ≤ 2`).
3. `greedyCircumcenterPolicy_wcr_le_two_alpha_fin_two` and `not_insuff_circumcenter_fin_two`:
   counterexample at `d = 2` bounding `WCR_T^{greedy}(C) ≤ 2 ᾱ < π` for all `T : ℕ`.

## Source correspondence & errata

* `OPL_Section_4.tex` and
  `Proof_Appendix.tex` lines 258–345.
* Erratum at `d = 2`: `\label{lemma:insuff_circumcenter}` omits `3 ≤ d` and fails at `d = 2`.
* Algebraic condition (`Proof_Appendix.tex:321`): `√(1 + ε_t²) ≤ √2` holds for `tan ᾱ ≤ 2`;
  `sin ᾱ cos ᾱ / √(1 + 3 cos² ᾱ)` holds unconditionally for all `ᾱ ∈ (0, π / 2)`.
-/

public section

namespace Papers.arxiv_2106_14015

open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Coordinate, Norm, and Trigonometric Helpers -/

private lemma coe_sphere_ne_zero {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : (u : E) ≠ 0 := fun h0 ↦ by
  have hn := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at hn; exact zero_ne_one hn
private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']
private lemma inner_single_one_left {k : ℕ} (i : Fin k) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k)), v⟫_ℝ = v i := by
  rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
private lemma fin01 (d : ℕ) (hd : 3 ≤ d) : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ :=
  Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
private lemma fin02 (d : ℕ) (hd : 3 ≤ d) : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ :=
  Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)
private lemma fin12 (d : ℕ) (hd : 3 ≤ d) : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ :=
  Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)
private lemma ne_fin_lt3 {d : ℕ} (i : ℕ) (hi : i < 3) (hd : 3 ≤ d) {k : Fin d}
    (hk : 3 ≤ k.1) : k ≠ ⟨i, hi.trans_le hd⟩ := Fin.ne_of_val_ne (by dsimp; omega)
private lemma inner_comb3_left {d : ℕ} (hd : 3 ≤ d) (a b c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪a • (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) +
        b • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
        c • EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ), v⟫_ℝ =
      a * v ⟨0, by omega⟩ + b * v ⟨1, by omega⟩ + c * v ⟨2, by omega⟩ := by
  simp only [inner_add_left, real_inner_smul_left, inner_single_one_left]
private lemma norm_comb3 {d : ℕ} (hd : 3 ≤ d) (a b c : ℝ) :
    ‖a • (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) +
      b • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
      c • EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ)‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_comb3_left hd]
  simp [fin01 d hd, (fin01 d hd).symm, fin02 d hd, (fin02 d hd).symm,
    fin12 d hd, (fin12 d hd).symm]; ring_nf
private lemma coord_comb3_ext {d : ℕ} (hd : 3 ≤ d) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ k : Fin d, 3 ≤ k.1 → v k = 0) :
    v = (v ⟨0, by omega⟩) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      (v ⟨1, by omega⟩) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
      (v ⟨2, by omega⟩) • EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ) := by
  ext k; rcases lt_or_ge k.1 3 with hk | hk
  · interval_cases hk0 : k.1 <;> [rw [show k = ⟨0, by omega⟩ from Fin.ext hk0];
      rw [show k = ⟨1, by omega⟩ from Fin.ext hk0];
      rw [show k = ⟨2, by omega⟩ from Fin.ext hk0]] <;>
      simp [fin01 d hd, (fin01 d hd).symm, fin02 d hd, (fin02 d hd).symm,
        fin12 d hd, (fin12 d hd).symm]
  · simp [hv k hk, ne_fin_lt3 0 (by decide) hd hk, ne_fin_lt3 1 (by decide) hd hk,
      ne_fin_lt3 2 (by decide) hd hk]
private lemma isBoundedCompact_zero_single {n : ℕ} (i : Fin n) :
    IsBoundedCompact n ({0, EuclideanSpace.single i (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin n))) :=
  isBoundedCompact_pair <| by
    rw [zero_sub, norm_neg]; simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i]
private lemma isUnitLipschitz_coord_smul {n d : ℕ} (i : Fin n)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1) :
    IsUnitLipschitz (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) • w) := by
  rw [isUnitLipschitz_iff]; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans
    (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i)
private lemma cos_pos_of_Ioo {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩
private lemma sin_pos_of_Ioo {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
private lemma tan_pos_of_Ioo {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.tan α := by
  rw [Real.tan_eq_sin_div_cos]; exact div_pos (sin_pos_of_Ioo hα) (cos_pos_of_Ioo hα)

/-! ### 2. The Polyhedral-Cone Sphere Family `greedyFailSet` -/

section GreedyFailFamily

/-- Polyhedral-cone unit sphere slice `C_{ε, ᾱ} ⊆ S^{d-1}` (`Proof_Appendix.tex:268-274`),
embedded into the first three coordinates of `ℝ^d` (`3 ≤ d`). -/
def greedyFailSet (d : ℕ) (hd : 3 ≤ d) (alphaBar eps : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {c | 0 ≤ 2 * Real.sin alphaBar ^ 2 * c.1 ⟨0, by omega⟩ - Real.sin (2 * alphaBar) *
        c.1 ⟨1, by omega⟩ + Real.sin (2 * alphaBar) * c.1 ⟨2, by omega⟩ ∧
      0 ≤ 2 * Real.sin alphaBar ^ 2 * c.1 ⟨0, by omega⟩ - Real.sin (2 * alphaBar) *
        c.1 ⟨1, by omega⟩ - Real.sin (2 * alphaBar) * c.1 ⟨2, by omega⟩ ∧
      0 ≤ -eps * c.1 ⟨0, by omega⟩ + c.1 ⟨1, by omega⟩ ∧ ∀ k : Fin d, 3 ≤ k.1 → c.1 k = 0}
theorem greedyFailSet_def (d : ℕ) (hd : 3 ≤ d) (alphaBar eps : ℝ) :
    greedyFailSet d hd alphaBar eps =
      {c | 0 ≤ 2 * Real.sin alphaBar ^ 2 * c.1 ⟨0, by omega⟩ - Real.sin (2 * alphaBar) *
            c.1 ⟨1, by omega⟩ + Real.sin (2 * alphaBar) * c.1 ⟨2, by omega⟩ ∧
          0 ≤ 2 * Real.sin alphaBar ^ 2 * c.1 ⟨0, by omega⟩ - Real.sin (2 * alphaBar) *
            c.1 ⟨1, by omega⟩ - Real.sin (2 * alphaBar) * c.1 ⟨2, by omega⟩ ∧
          0 ≤ -eps * c.1 ⟨0, by omega⟩ + c.1 ⟨1, by omega⟩ ∧
          ∀ k : Fin d, 3 ≤ k.1 → c.1 k = 0} := (rfl)
@[simp, grind =]
theorem mem_greedyFailSet_iff {d : ℕ} (hd : 3 ≤ d) {alphaBar eps : ℝ}
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    c ∈ greedyFailSet d hd alphaBar eps ↔
      0 ≤ 2 * Real.sin alphaBar ^ 2 * c.1 ⟨0, by omega⟩ - Real.sin (2 * alphaBar) *
        c.1 ⟨1, by omega⟩ + Real.sin (2 * alphaBar) * c.1 ⟨2, by omega⟩ ∧
      0 ≤ 2 * Real.sin alphaBar ^ 2 * c.1 ⟨0, by omega⟩ - Real.sin (2 * alphaBar) *
        c.1 ⟨1, by omega⟩ - Real.sin (2 * alphaBar) * c.1 ⟨2, by omega⟩ ∧
      0 ≤ -eps * c.1 ⟨0, by omega⟩ + c.1 ⟨1, by omega⟩ ∧
      ∀ k : Fin d, 3 ≤ k.1 → c.1 k = 0 := Iff.rfl

private lemma norm_e0_add_eps_e1 {d : ℕ} (hd : 3 ≤ d) (eps : ℝ) :
    ‖(EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      eps • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ =
      Real.sqrt (1 + eps ^ 2) := by
  have h := norm_comb3 hd 1 eps 0; simp only [one_smul, zero_smul, add_zero, one_pow] at h
  rw [h]; ring_nf

/-- Circumcenter `û(ε) = (1 + ε²)^{-1/2} (e_0 + ε e_1)` of `greedyFailSet d hd alphaBar eps`. -/
noncomputable def greedyFailCircumcenter (d : ℕ) (hd : 3 ≤ d) (eps : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
    eps • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 <| norm_inv_smul_eq_one <| norm_pos_iff.1 <| by
    rw [show ‖v‖ = Real.sqrt (1 + eps ^ 2) from norm_e0_add_eps_e1 hd eps]
    exact Real.sqrt_pos.2 (by positivity)⟩
theorem greedyFailCircumcenter_coe (d : ℕ) (hd : 3 ≤ d) (eps : ℝ) :
    (greedyFailCircumcenter d hd eps : EuclideanSpace ℝ (Fin d)) =
      (Real.sqrt (1 + eps ^ 2))⁻¹ • (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        eps • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)) := by
  dsimp [greedyFailCircumcenter]; rw [norm_e0_add_eps_e1 hd eps]

private lemma inner_comb3_circumcenter {d : ℕ} (hd : 3 ≤ d) (eps a b c : ℝ) :
    ⟪a • (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) +
        b • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
        c • EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ),
      (greedyFailCircumcenter d hd eps : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      (a + b * eps) / Real.sqrt (1 + eps ^ 2) := by
  rw [greedyFailCircumcenter_coe, real_inner_smul_right, inner_comb3_left hd]
  simp [fin01 d hd, (fin01 d hd).symm, (fin02 d hd).symm, (fin12 d hd).symm]; ring

/-- True adversarial cost `c⋆ = cos ᾱ e_0 + sin ᾱ e_1` (the third generator `g_3`). -/
noncomputable def greedyFailTrueCost (d : ℕ) (hd : 3 ≤ d) (alphaBar : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  let v : EuclideanSpace ℝ (Fin d) :=
    (Real.cos alphaBar) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      (Real.sin alphaBar) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  ⟨v, mem_sphere_zero_iff_norm.2 <| by
    have h := norm_comb3 hd (Real.cos alphaBar) (Real.sin alphaBar) 0
    simp only [zero_smul, add_zero, zero_pow (by decide : 2 ≠ 0)] at h
    dsimp only [v]; rw [h, Real.cos_sq_add_sin_sq, Real.sqrt_one]⟩
theorem greedyFailTrueCost_coe (d : ℕ) (hd : 3 ≤ d) (alphaBar : ℝ) :
    (greedyFailTrueCost d hd alphaBar : EuclideanSpace ℝ (Fin d)) =
      (Real.cos alphaBar) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        (Real.sin alphaBar) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  dsimp [greedyFailTrueCost]

theorem greedyFailTrueCost_mem_greedyFailSet {d : ℕ} (hd : 3 ≤ d) {alphaBar eps : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (heps : eps ≤ Real.tan alphaBar) :
    greedyFailTrueCost d hd alphaBar ∈ greedyFailSet d hd alphaBar eps := by
  have hcos := cos_pos_of_Ioo hα; have hm := mul_le_mul_of_nonneg_right heps hcos.le
  rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne'] at hm
  rw [mem_greedyFailSet_iff]; simp only [greedyFailTrueCost_coe, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, fin01 d hd, (fin01 d hd).symm, (fin02 d hd).symm,
    (fin12 d hd).symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Real.sin_two_mul]
  refine ⟨by nlinarith, by nlinarith, by linarith, fun k hk ↦ ?_⟩
  simp [ne_fin_lt3 0 (by decide) hd hk, ne_fin_lt3 1 (by decide) hd hk]

theorem greedyFailSet_nonempty {d : ℕ} (hd : 3 ≤ d) {alphaBar eps : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (heps : eps ≤ Real.tan alphaBar) :
    (greedyFailSet d hd alphaBar eps).Nonempty :=
  ⟨greedyFailTrueCost d hd alphaBar, greedyFailTrueCost_mem_greedyFailSet hd hα heps⟩

private noncomputable def genVecSigned (d : ℕ) (hd : 3 ≤ d) (alphaBar eps s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
    eps • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
    (s * (Real.tan alphaBar - eps)) • EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ)
private lemma norm_genVecSigned {d : ℕ} (hd : 3 ≤ d) (alphaBar eps s : ℝ) (hs : s ^ 2 = 1) :
    ‖genVecSigned d hd alphaBar eps s‖ =
      Real.sqrt (1 + eps ^ 2 + (Real.tan alphaBar - eps) ^ 2) := by
  have h := norm_comb3 hd 1 eps (s * (Real.tan alphaBar - eps))
  simp only [genVecSigned, one_smul] at h ⊢; rw [h, mul_pow, hs]; ring_nf
private lemma inner_genVecSigned_circumcenter {d : ℕ} (hd : 3 ≤ d) (alphaBar eps s : ℝ) :
    ⟪genVecSigned d hd alphaBar eps s, (greedyFailCircumcenter d hd eps :
      EuclideanSpace ℝ (Fin d))⟫_ℝ = Real.sqrt (1 + eps ^ 2) := by
  have h := inner_comb3_circumcenter hd eps 1 eps (s * (Real.tan alphaBar - eps))
  have hs : 1 + eps * eps = Real.sqrt (1 + eps ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; ring
  simp only [genVecSigned, one_smul] at h ⊢
  rw [h, hs, sq, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (by positivity : 0 < 1 + eps ^ 2)).ne']
private lemma genVecSigned_unit_mem {d : ℕ} (hd : 3 ≤ d) {alphaBar eps s : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (heps : eps ≤ Real.tan alphaBar)
    (hs : s = 1 ∨ s = -1) :
    let v := genVecSigned d hd alphaBar eps s
    (⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 <| norm_inv_smul_eq_one <| norm_pos_iff.1 <| by
      rw [norm_genVecSigned hd alphaBar eps s (by rcases hs with rfl | rfl <;> norm_num)]
      exact Real.sqrt_pos.2 (by positivity)⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈
      greedyFailSet d hd alphaBar eps := by
  intro v; have hcos := cos_pos_of_Ioo hα; have hr : 0 ≤ ‖v‖⁻¹ := inv_nonneg.2 (norm_nonneg v)
  have hsin2 : 0 ≤ Real.sin (2 * alphaBar) := by
    rw [Real.sin_two_mul]; positivity [sin_pos_of_Ioo hα]
  have htan : 2 * Real.sin alphaBar ^ 2 = Real.sin (2 * alphaBar) * Real.tan alphaBar := by
    rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
  rw [mem_greedyFailSet_iff]; simp only [PiLp.smul_apply, smul_eq_mul,
    show v ⟨0, by omega⟩ = 1 by simp [v, genVecSigned, fin01 d hd, fin02 d hd],
    show v ⟨1, by omega⟩ = eps by simp [v, genVecSigned, (fin01 d hd).symm, fin12 d hd],
    show v ⟨2, by omega⟩ = s * (Real.tan alphaBar - eps) by
      simp [v, genVecSigned, (fin02 d hd).symm, (fin12 d hd).symm]]
  refine ⟨?_, ?_, by linarith, fun k hk ↦ by simp [v, genVecSigned,
    ne_fin_lt3 0 (by decide) hd hk, ne_fin_lt3 1 (by decide) hd hk,
    ne_fin_lt3 2 (by decide) hd hk]⟩
  · rw [show 2 * Real.sin alphaBar ^ 2 * (‖v‖⁻¹ * 1) - Real.sin (2 * alphaBar) * (‖v‖⁻¹ * eps) +
        Real.sin (2 * alphaBar) * (‖v‖⁻¹ * (s * (Real.tan alphaBar - eps))) = ‖v‖⁻¹ *
        (Real.sin (2 * alphaBar) * ((1 + s) * (Real.tan alphaBar - eps))) by rw [htan]; ring]
    rcases hs with rfl | rfl <;> [exact mul_nonneg hr (mul_nonneg hsin2 (by linarith)); simp]
  · rw [show 2 * Real.sin alphaBar ^ 2 * (‖v‖⁻¹ * 1) - Real.sin (2 * alphaBar) * (‖v‖⁻¹ * eps) -
        Real.sin (2 * alphaBar) * (‖v‖⁻¹ * (s * (Real.tan alphaBar - eps))) = ‖v‖⁻¹ *
        (Real.sin (2 * alphaBar) * ((1 - s) * (Real.tan alphaBar - eps))) by rw [htan]; ring]
    rcases hs with rfl | rfl <;> [simp; exact mul_nonneg hr (mul_nonneg hsin2 (by linarith))]

/-- Explicit conic decomposition of every `c ∈ greedyFailSet d hd alphaBar eps` over the three
generators `g_1, g_2, g_3` (`Proof_Appendix.tex:273`). -/
theorem greedyFailSet_conic_decomp {d : ℕ} (hd : 3 ≤ d) {alphaBar eps : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (heps : eps < Real.tan alphaBar)
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hc : c ∈ greedyFailSet d hd alphaBar eps) :
    ∃ a1 a2 a3 : ℝ, 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧
      c.1 =
        a1 • (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
          eps • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
          (eps - Real.tan alphaBar) • EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ)) +
        a2 • (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
          eps • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
          (Real.tan alphaBar - eps) • EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ)) +
        a3 • (greedyFailTrueCost d hd alphaBar : EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨h1, h2, h3, hk⟩ := (mem_greedyFailSet_iff hd).1 hc; have hcos := cos_pos_of_Ioo hα
  have hsin2 : 0 < Real.sin (2 * alphaBar) := by
    rw [Real.sin_two_mul]; exact mul_pos (mul_pos zero_lt_two (sin_pos_of_Ioo hα)) hcos
  set t := Real.tan alphaBar; set c0 := c.1 ⟨0, by omega⟩; set c1 := c.1 ⟨1, by omega⟩
  set c2 := c.1 ⟨2, by omega⟩; have hte : 0 < t - eps := sub_pos.2 heps
  have htan : 2 * Real.sin alphaBar ^ 2 = Real.sin (2 * alphaBar) * t := by
    dsimp only [t]; rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
  set a1 := (t * c0 - c1 - c2) / (2 * (t - eps)); set a2 := (t * c0 - c1 + c2) / (2 * (t - eps))
  set a3 := (-eps * c0 + c1) / ((t - eps) * Real.cos alphaBar)
  refine ⟨a1, a2, a3, div_nonneg (nonneg_of_mul_nonneg_right (by
      rw [mul_sub, mul_sub, ← mul_assoc, ← htan]; linarith) hsin2) (by linarith),
    div_nonneg (nonneg_of_mul_nonneg_right (by
      rw [mul_add, mul_sub, ← mul_assoc, ← htan]; linarith) hsin2) (by linarith),
    div_nonneg h3 (mul_pos hte hcos).le, ?_⟩
  rw [coord_comb3_ext hd hk, greedyFailTrueCost_coe]
  have ha3' : a3 * Real.sin alphaBar = (-eps * c0 + c1) * t / (t - eps) := by
    dsimp only [a3, t]; rw [Real.tan_eq_sin_div_cos]; field_simp [hte.ne', hcos.ne']
  rw [show c.1 ⟨0, by omega⟩ = a1 + a2 + a3 * Real.cos alphaBar by
        dsimp only [a1, a2, a3, c0]; field_simp [hte.ne', hcos.ne']; ring,
    show c.1 ⟨1, by omega⟩ = a1 * eps + a2 * eps + a3 * Real.sin alphaBar by
        rw [ha3']; dsimp only [a1, a2, c1]; field_simp [hte.ne']; ring,
    show c.1 ⟨2, by omega⟩ = a1 * (eps - t) + a2 * (t - eps) by
        dsimp only [a1, a2, c2]; field_simp [hte.ne']; ring]; module

private lemma greedyFailSet_coord0_pos {d : ℕ} (hd : 3 ≤ d) {alphaBar eps : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (heps : eps < Real.tan alphaBar)
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hc : c ∈ greedyFailSet d hd alphaBar eps) : 0 < c.1 ⟨0, by omega⟩ := by
  obtain ⟨a1, a2, a3, ha1, ha2, ha3, heq⟩ := greedyFailSet_conic_decomp hd hα heps hc
  have hcos := cos_pos_of_Ioo hα
  have hc0 : c.1 ⟨0, by omega⟩ = a1 + a2 + a3 * Real.cos alphaBar := by
    simpa [greedyFailTrueCost_coe, fin01 d hd, fin02 d hd] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) heq
  by_contra hle; push Not at hle
  have ha3_0 : a3 = 0 := (mul_eq_zero.1 (by nlinarith [mul_nonneg ha3 hcos.le])).resolve_right
    hcos.ne'
  rw [show a1 = 0 by linarith [mul_nonneg ha3 hcos.le],
    show a2 = 0 by linarith [mul_nonneg ha3 hcos.le], ha3_0, zero_smul, zero_smul, zero_smul,
    add_zero, add_zero] at heq
  exact coe_sphere_ne_zero c heq

private lemma inner_g3_ge_rho {alphaBar eps : ℝ} (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2))
    (heps_nn : 0 ≤ eps) (heps_lt : eps ≤ 2 * Real.tan alphaBar) :
    Real.sqrt (1 + eps ^ 2) / Real.sqrt (1 + eps ^ 2 + (Real.tan alphaBar - eps) ^ 2) ≤
      (Real.cos alphaBar + eps * Real.sin alphaBar) / Real.sqrt (1 + eps ^ 2) := by
  set t := Real.tan alphaBar; have hcos := cos_pos_of_Ioo hα; have hsin := sin_pos_of_Ioo hα
  have h1 : 0 < Real.sqrt (1 + eps ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < Real.sqrt (1 + eps ^ 2 + (t - eps) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ h2 h1, Real.mul_self_sqrt (by positivity)]
  have hcos_sq : Real.cos alphaBar ^ 2 * (1 + t ^ 2) = 1 := by
    dsimp only [t]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
    exact Real.cos_sq_add_sin_sq alphaBar
  have hdiff : (Real.cos alphaBar * (1 + eps * t)) ^ 2 * (1 + eps ^ 2 + (t - eps) ^ 2) -
      (1 + eps ^ 2) ^ 2 = Real.cos alphaBar ^ 2 * (eps * (t - eps) ^ 2 *
      (eps * t ^ 2 + (2 * t - eps))) := by linear_combination ((1 + eps ^ 2) ^ 2) * hcos_sq
  have hsq_le : (1 + eps ^ 2) ^ 2 ≤ ((Real.cos alphaBar + eps * Real.sin alphaBar) *
      Real.sqrt (1 + eps ^ 2 + (t - eps) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show Real.cos alphaBar + eps * Real.sin alphaBar = Real.cos alphaBar * (1 + eps * t) by
        dsimp only [t]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']]
    nlinarith [mul_nonneg (sq_nonneg (Real.cos alphaBar)) (mul_nonneg (mul_nonneg heps_nn
      (sq_nonneg (t - eps))) (add_nonneg (mul_nonneg heps_nn (sq_nonneg t))
      (sub_nonneg.2 heps_lt)))]
  nlinarith [mul_nonneg (add_nonneg hcos.le (mul_nonneg heps_nn hsin.le)) h2.le]

/-- Exact circumcenter and uncertainty angle of `greedyFailSet d hd alphaBar eps`
(`Proof_Appendix.tex:273`). -/
theorem isCircumcenter_greedyFailSet {d : ℕ} (hd : 3 ≤ d) {alphaBar eps : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (heps_nn : 0 ≤ eps)
    (heps_lt : eps < Real.tan alphaBar) :
    IsCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
        greedyFailSet d hd alphaBar eps) (greedyFailCircumcenter d hd eps) ∧
    uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
        greedyFailSet d hd alphaBar eps) =
      Real.arccos (Real.sqrt (1 + eps ^ 2) /
        Real.sqrt (1 + eps ^ 2 + (Real.tan alphaBar - eps) ^ 2)) := by
  set C := (Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' greedyFailSet d hd alphaBar eps
  set t := Real.tan alphaBar; set r := Real.sqrt (1 + eps ^ 2 + (t - eps) ^ 2)
  set ρ := Real.sqrt (1 + eps ^ 2) / r; set u := greedyFailCircumcenter d hd eps
  set v1 := genVecSigned d hd alphaBar eps (-1); set v2 := genVecSigned d hd alphaBar eps 1
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have h1e_pos : 0 < Real.sqrt (1 + eps ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr1 : ‖v1‖ = r := norm_genVecSigned hd alphaBar eps (-1) (by norm_num)
  have hr2 : ‖v2‖ = r := norm_genVecSigned hd alphaBar eps 1 (by norm_num)
  have hcap_le : InnerProductGeometry.sphericalCapRadius C u ≤ Real.arccos ρ := by
    rw [InnerProductGeometry.sphericalCapRadius_le_iff
      ((greedyFailSet_nonempty hd hα heps_lt.le).image _) u]
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a1, a2, a3, ha1, ha2, ha3, heq⟩ := greedyFailSet_conic_decomp hd hα heps_lt hc
    have heq' : c.1 = a1 • v1 + a2 • v2 +
        a3 • (greedyFailTrueCost d hd alphaBar : EuclideanSpace ℝ (Fin d)) := by
      rw [heq]; dsimp only [v1, v2, genVecSigned, t]; module
    have htri : 1 ≤ a1 * r + a2 * r + a3 := by
      have hle := (norm_add_le (a1 • v1 + a2 • v2)
        (a3 • (greedyFailTrueCost d hd alphaBar : EuclideanSpace ℝ (Fin d)))).trans
        (add_le_add (norm_add_le (a1 • v1) (a2 • v2)) le_rfl)
      rwa [← heq', norm_eq_of_mem_sphere c, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg ha1, Real.norm_of_nonneg ha2, Real.norm_of_nonneg ha3, hr1, hr2,
        norm_eq_of_mem_sphere (greedyFailTrueCost d hd alphaBar), mul_one] at hle
    have hg3_u : ρ ≤ ⟪(greedyFailTrueCost d hd alphaBar : EuclideanSpace ℝ (Fin d)), u.1⟫_ℝ := by
      rw [show (greedyFailTrueCost d hd alphaBar : EuclideanSpace ℝ (Fin d)) =
          (Real.cos alphaBar) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
          (Real.sin alphaBar) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
          (0 : ℝ) • EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ) by
            rw [greedyFailTrueCost_coe, zero_smul, add_zero],
        inner_comb3_circumcenter hd eps (Real.cos alphaBar) (Real.sin alphaBar) 0]
      simpa [mul_comm] using inner_g3_ge_rho hα heps_nn (by linarith [tan_pos_of_Ioo hα])
    have hc_inner : ρ ≤ ⟪c.1, u.1⟫_ℝ := by
      have hcalc : ⟪c.1, u.1⟫_ℝ = a1 * Real.sqrt (1 + eps ^ 2) + a2 * Real.sqrt (1 + eps ^ 2) +
          a3 * ⟪(greedyFailTrueCost d hd alphaBar : EuclideanSpace ℝ (Fin d)), u.1⟫_ℝ := by
        rw [heq', inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, inner_genVecSigned_circumcenter, inner_genVecSigned_circumcenter]
      have h1 : a1 * (r * ρ) = a1 * Real.sqrt (1 + eps ^ 2) := by
        dsimp only [ρ]; rw [mul_div_cancel₀ _ hr_pos.ne']
      have h2 : a2 * (r * ρ) = a2 * Real.sqrt (1 + eps ^ 2) := by
        dsimp only [ρ]; rw [mul_div_cancel₀ _ hr_pos.ne']
      have h3 := mul_le_mul_of_nonneg_left hg3_u ha3
      exact (le_mul_of_one_le_left (div_pos h1e_pos hr_pos).le htri).trans
        (by rw [hcalc]; linarith)
    rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner (coe_sphere_ne_zero c)
      (norm_eq_of_mem_sphere u), norm_eq_of_mem_sphere c, inv_one, one_smul]
    exact Real.arccos_le_arccos hc_inner
  have harccos_le : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Real.arccos ρ ≤ InnerProductGeometry.sphericalCapRadius C w := fun w ↦ by
    let g1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨‖v1‖⁻¹ • v1,
      mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one (norm_pos_iff.1 (hr1 ▸ hr_pos)))⟩
    let g2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨‖v2‖⁻¹ • v2,
      mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one (norm_pos_iff.1 (hr2 ▸ hr_pos)))⟩
    have hsum : (g1 : EuclideanSpace ℝ (Fin d)) + (g2 : EuclideanSpace ℝ (Fin d)) =
        (2 * ρ) • u.1 := by
      rw [show (g1 : EuclideanSpace ℝ (Fin d)) = r⁻¹ • v1 from by dsimp [g1]; rw [hr1],
        show (g2 : EuclideanSpace ℝ (Fin d)) = r⁻¹ • v2 from by dsimp [g2]; rw [hr2],
        ← smul_add, greedyFailCircumcenter_coe,
        show v1 + v2 = (2 : ℝ) • (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
          eps • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)) by
          dsimp only [v1, v2, genVecSigned]; module, smul_smul, smul_smul]
      congr 1; dsimp only [ρ]; field_simp [h1e_pos.ne', hr_pos.ne']
    have hinner_sum : ⟪g1.1, w.1⟫_ℝ + ⟪g2.1, w.1⟫_ℝ ≤ 2 * ρ := by
      rw [← inner_add_left, hsum, real_inner_smul_left]
      exact mul_le_of_le_one_right (mul_nonneg zero_le_two (div_nonneg h1e_pos.le hr_pos.le))
        (by simpa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere w] using
          real_inner_le_norm u.1 w.1)
    have hstep : ∀ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (g : EuclideanSpace ℝ (Fin d)) ∈ C → ⟪g.1, w.1⟫_ℝ ≤ ρ →
        Real.arccos ρ ≤ InnerProductGeometry.sphericalCapRadius C w := fun g hgC hgw ↦
      (by rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner (coe_sphere_ne_zero g)
            (norm_eq_of_mem_sphere w), norm_eq_of_mem_sphere g, inv_one, one_smul]
          exact Real.arccos_le_arccos hgw :
        Real.arccos ρ ≤ InnerProductGeometry.sphericalRayAngle g.1 w.1).trans
        (InnerProductGeometry.le_sphericalCapRadius_of_mem hgC w)
    rcases le_or_gt ⟪g1.1, w.1⟫_ℝ ρ with h1 | h1
    · exact hstep g1 ⟨g1, genVecSigned_unit_mem hd hα heps_lt.le (Or.inr rfl), rfl⟩ h1
    · exact hstep g2 ⟨g2, genVecSigned_unit_mem hd hα heps_lt.le (Or.inl rfl), rfl⟩ (by linarith)
  have hcirc_eq : InnerProductGeometry.sphericalCircumradius C = Real.arccos ρ := le_antisymm
    ((InnerProductGeometry.sphericalCircumradius_le_sphericalCapRadius u).trans hcap_le)
    (by rw [InnerProductGeometry.sphericalCircumradius_def]
        exact le_csInf ⟨_, ⟨u, rfl⟩⟩ fun _ ⟨w, hw⟩ ↦ hw ▸ harccos_le w)
  exact ⟨isCircumcenter_iff.2 (InnerProductGeometry.isSphericalCircumcenter_iff_le.2
    (hcap_le.trans_eq hcirc_eq.symm)), by rw [uncertaintyAngle_def, hcirc_eq]⟩

/-- Uniqueness of the circumcenter of `greedyFailSet d hd alphaBar eps` (`0 ≤ ε < tan ᾱ`). -/
theorem isCircumcenter_greedyFailSet_unique {d : ℕ} (hd : 3 ≤ d) {alphaBar eps : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (heps_nn : 0 ≤ eps)
    (heps_lt : eps < Real.tan alphaBar) {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : IsCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      greedyFailSet d hd alphaBar eps) u) : u = greedyFailCircumcenter d hd eps := by
  obtain ⟨c, hc⟩ := greedyFailSet_nonempty hd hα heps_lt.le
  have hmain := isCircumcenter_greedyFailSet hd hα heps_nn heps_lt
  have hlt : InnerProductGeometry.sphericalCircumradius ((Subtype.val : _ →
      EuclideanSpace ℝ (Fin d)) '' greedyFailSet d hd alphaBar eps) < Real.pi / 2 := by
    rw [← uncertaintyAngle_def, hmain.2]; exact Real.arccos_lt_pi_div_two.2 (div_pos
      (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)))
  have hc0 : (((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      greedyFailSet d hd alphaBar eps) \ {0}).Nonempty :=
    ⟨c.1, ⟨c, hc, rfl⟩, coe_sphere_ne_zero c⟩
  exact (isCircumcenter_iff.1 hu).unique hc0 hlt (isCircumcenter_iff.1 hmain.1)

theorem uncertaintyAngle_greedyFailSet_zero {d : ℕ} (hd : 3 ≤ d) {alphaBar : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) :
    uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
        greedyFailSet d hd alphaBar 0) = alphaBar := by
  rw [(isCircumcenter_greedyFailSet hd hα le_rfl (tan_pos_of_Ioo hα)).2]
  have hcos := cos_pos_of_Ioo hα
  have hsq : 1 + (0 : ℝ) ^ 2 + (Real.tan alphaBar - 0) ^ 2 = ((Real.cos alphaBar)⁻¹) ^ 2 := by
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.tan_eq_sin_div_cos, div_pow, inv_pow, one_add_div (pow_ne_zero 2 hcos.ne'),
      Real.cos_sq_add_sin_sq, one_div]
  rw [hsq, Real.sqrt_sq (inv_nonneg.2 hcos.le), show (1 : ℝ) + 0 ^ 2 = 1 by ring, Real.sqrt_one,
    one_div, inv_inv, Real.arccos_cos hα.1.le (hα.2.le.trans (by linarith [Real.pi_pos]))]

/-- For `3 ≤ d` and `ᾱ ∈ (0, π / 2)`, `greedyFailSet d hd alphaBar 0 ∈ LambdaClass d alphaBar`.
-/
theorem greedyFailSet_mem_lambdaClass {d : ℕ} (hd : 3 ≤ d) {alphaBar : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) :
    greedyFailSet d hd alphaBar 0 ∈ LambdaClass d alphaBar := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  let e2 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ)
  let n1 := (2 * Real.sin alphaBar ^ 2) • e0 - Real.sin (2 * alphaBar) • e1 +
    Real.sin (2 * alphaBar) • e2
  let n2 := (2 * Real.sin alphaBar ^ 2) • e0 - Real.sin (2 * alphaBar) • e1 -
    Real.sin (2 * alphaBar) • e2
  let S : Set (EuclideanSpace ℝ (Fin d)) := {n1, n2, e1} ∪ ⋃ (k : Fin d) (_ : 3 ≤ k.1),
    {EuclideanSpace.single k (1 : ℝ), -EuclideanSpace.single k (1 : ℝ)}
  have hn1 : ∀ x : EuclideanSpace ℝ (Fin d), ⟪n1, x⟫_ℝ = 2 * Real.sin alphaBar ^ 2 *
      x ⟨0, by omega⟩ - Real.sin (2 * alphaBar) * x ⟨1, by omega⟩ + Real.sin (2 * alphaBar) *
      x ⟨2, by omega⟩ := fun x ↦ by simp [n1, e0, e1, e2, inner_add_left, inner_sub_left,
    real_inner_smul_left, inner_single_one_left]
  have hn2 : ∀ x : EuclideanSpace ℝ (Fin d), ⟪n2, x⟫_ℝ = 2 * Real.sin alphaBar ^ 2 *
      x ⟨0, by omega⟩ - Real.sin (2 * alphaBar) * x ⟨1, by omega⟩ - Real.sin (2 * alphaBar) *
      x ⟨2, by omega⟩ := fun x ↦ by simp [n2, e0, e1, e2, inner_sub_left, real_inner_smul_left,
    inner_single_one_left]
  have hS : greedyFailSet d hd alphaBar 0 = {c | ∀ a ∈ S, 0 ≤ ⟪a, c.1⟫_ℝ} := by
    ext c; simp only [mem_greedyFailSet_iff, Set.mem_ofPred_eq, S, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion, neg_zero, zero_mul, zero_add]
    constructor
    · rintro ⟨h1, h2, h3, hk⟩ a ((rfl | rfl | rfl) | ⟨k, hk3, rfl | rfl⟩)
      · exact (hn1 c.1).symm ▸ h1
      · exact (hn2 c.1).symm ▸ h2
      · simpa [e1, inner_single_one_left] using h3
      · rw [inner_single_one_left, hk k hk3]
      · rw [inner_neg_left, inner_single_one_left, hk k hk3, neg_zero]
    · refine fun h ↦ ⟨hn1 c.1 ▸ h n1 (Or.inl (Or.inl rfl)),
        hn2 c.1 ▸ h n2 (Or.inl (Or.inr (Or.inl rfl))),
        by simpa [e1, inner_single_one_left] using h e1 (Or.inl (Or.inr (Or.inr rfl))),
        fun k hk3 ↦ le_antisymm ?_
          (by simpa [inner_single_one_left] using h _ (Or.inr ⟨k, hk3, Or.inl rfl⟩))⟩
      have hnk := h _ (Or.inr ⟨k, hk3, Or.inr rfl⟩)
      rw [inner_neg_left, inner_single_one_left] at hnk; linarith
  have hclosed : IsClosed (greedyFailSet d hd alphaBar 0) := by
    rw [hS, show {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ∀ a ∈ S, 0 ≤ ⟪a, c.1⟫_ℝ} =
        ⋂ (a : EuclideanSpace ℝ (Fin d)) (_ : a ∈ S), {c | 0 ≤ ⟪a, c.1⟫_ℝ} from by ext c; simp]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)
  have hconv :
      InnerProductGeometry.IsWeaklyGeodesicallyConvex (greedyFailSet d hd alphaBar 0) := by
    rw [hS]; refine InnerProductGeometry.isWeaklyGeodesicallyConvex_iInter_closedHalfspace S
      fun u hu hnu ↦ ?_
    have hp1 := greedyFailSet_coord0_pos hd hα (tan_pos_of_Ioo hα) (by rwa [hS])
    have hp2 := greedyFailSet_coord0_pos hd hα (tan_pos_of_Ioo hα)
      (by rwa [hS] : -u ∈ greedyFailSet d hd alphaBar 0)
    have hneg : (-u).1 ⟨0, by omega⟩ = -u.1 ⟨0, by omega⟩ := rfl; linarith
  exact mem_lambdaClass_iff.2 ⟨greedyFailSet_nonempty hd hα (tan_pos_of_Ioo hα).le,
    hclosed, hconv, (uncertaintyAngle_greedyFailSet_zero hd hα).le⟩

end GreedyFailFamily

/-! ### 3. Theorem 2: Insufficiency of the Greedy Circumcenter Policy (`3 ≤ d`) -/

section GreedyInsufficiency

private noncomputable def advEps (alphaBar : ℝ) (T m : ℕ) : ℝ :=
  (m : ℝ) * (Real.tan alphaBar / (2 * T))
private noncomputable def advRawDir (d : ℕ) (hd : 3 ≤ d) (alphaBar : ℝ) (T t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) -
    (advEps alphaBar T (t + 1)) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
private lemma norm_advRawDir {d : ℕ} (hd : 3 ≤ d) (alphaBar : ℝ) (T t : ℕ) :
    ‖advRawDir d hd alphaBar T t‖ = Real.sqrt (1 + advEps alphaBar T (t + 1) ^ 2) := by
  have hvec : advRawDir d hd alphaBar T t = (-advEps alphaBar T (t + 1)) •
      (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) +
      (1 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
      (0 : ℝ) • EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ) := by dsimp only [advRawDir]; module
  rw [hvec, norm_comb3 hd (-advEps alphaBar T (t + 1)) 1 0]; ring_nf
private lemma advRawDir_ne_zero {d : ℕ} (hd : 3 ≤ d) (alphaBar : ℝ) (T t : ℕ) :
    advRawDir d hd alphaBar T t ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_advRawDir]; exact Real.sqrt_pos.2 (by positivity))
private noncomputable def advDir (d : ℕ) (hd : 3 ≤ d) (alphaBar : ℝ) (T t : ℕ) :
    EuclideanSpace ℝ (Fin d) := ‖advRawDir d hd alphaBar T t‖⁻¹ • advRawDir d hd alphaBar T t
private noncomputable def advContext (n d : ℕ) (hn : 1 ≤ n) (hd : 3 ≤ d)
    (alphaBar : ℝ) (T : ℕ) : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) :=
  fun t x ↦ (x ⟨0, hn⟩) • advDir d hd alphaBar T t

private lemma advEps_bounds {alphaBar : ℝ} (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2))
    {T t : ℕ} (hT : 1 ≤ T) (ht : t < T) :
    0 ≤ advEps alphaBar T t ∧ advEps alphaBar T t < advEps alphaBar T (t + 1) ∧
      advEps alphaBar T (t + 1) ≤ Real.tan alphaBar / 2 ∧
      advEps alphaBar T (t + 1) < Real.tan alphaBar := by
  have htan := tan_pos_of_Ioo hα; have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hstep : 0 < Real.tan alphaBar / (2 * T) := div_pos htan (by linarith)
  have hle : ((t + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hhalf : advEps alphaBar T (t + 1) ≤ Real.tan alphaBar / 2 :=
    (mul_le_mul_of_nonneg_right hle hstep.le).trans_eq (by field_simp [hTpos.ne'])
  refine ⟨mul_nonneg (Nat.cast_nonneg t) hstep.le, ?_, hhalf, by linarith⟩
  dsimp only [advEps]; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith

private lemma inner_advDir_cStar {d : ℕ} (hd : 3 ≤ d) {alphaBar : ℝ} (T t : ℕ) :
    ⟪advDir d hd alphaBar T t, (greedyFailTrueCost d hd alphaBar :
      EuclideanSpace ℝ (Fin d))⟫_ℝ = (Real.sin alphaBar - advEps alphaBar T (t + 1) *
        Real.cos alphaBar) / Real.sqrt (1 + advEps alphaBar T (t + 1) ^ 2) := by
  rw [advDir, real_inner_smul_left, norm_advRawDir, inv_mul_eq_div, advRawDir,
    greedyFailTrueCost_coe, inner_sub_left, real_inner_smul_left, inner_single_one_left,
    inner_single_one_left]; simp [fin01 d hd, (fin01 d hd).symm]

private lemma advOptimal_mem_forwardOptSet {n d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    {alphaBar : ℝ} (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) {T t : ℕ} (hT : 1 ≤ T) (ht : t < T) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ forwardOptSet (greedyFailTrueCost d hd alphaBar).1
      {0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)} (advContext n d hn hd alphaBar T t) := by
  have hcos := cos_pos_of_Ioo hα
  have hmul := mul_lt_mul_of_pos_right (advEps_bounds hα hT ht).2.2.2 hcos
  rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne'] at hmul
  have hinner_pos : 0 ≤ ⟪advDir d hd alphaBar T t,
      (greedyFailTrueCost d hd alphaBar : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    rw [inner_advDir_cStar]; exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  refine mem_forwardOptSet_iff.2 ⟨by simp, fun y hy ↦ ?_⟩
  rcases hy with rfl | rfl <;> simp [advContext, hinner_pos]

private lemma greedyFail_history_ind {n d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    {alphaBar : ℝ} (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) {T : ℕ} (hT : 1 ≤ T) :
    ∀ t ≤ T,
      onlineKnowledgeSet (greedyFailSet d hd alphaBar 0)
        (historyAt (greedyCircumcenterPolicy n (greedyFailSet d hd alphaBar 0))
          (fun _ ↦ {0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)})
          (advContext n d hn hd alphaBar T) (fun _ ↦ 0) t) =
        greedyFailSet d hd alphaBar (advEps alphaBar T t) := by
  intro t ht; induction t with
  | zero => rw [onlineKnowledgeSet_zero]; simp [advEps]
  | succ t ih =>
    have ht_lt : t < T := by omega
    have hbounds := advEps_bounds hα hT ht_lt; have hC_eq := ih (by omega)
    rw [onlineKnowledgeSet_historyAt_succ]; ext c
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hc_iff : (∀ y ∈ ({0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin n))),
        ⟪advContext n d hn hd alphaBar T t 0, c.1⟫_ℝ ≤
          ⟪advContext n d hn hd alphaBar T t y, c.1⟫_ℝ) ↔
        0 ≤ -advEps alphaBar T (t + 1) * c.1 ⟨0, by omega⟩ + c.1 ⟨1, by omega⟩ := by
      have hdir_c : ⟪advDir d hd alphaBar T t, c.1⟫_ℝ = (‖advRawDir d hd alphaBar T t‖)⁻¹ *
          (-advEps alphaBar T (t + 1) * c.1 ⟨0, by omega⟩ + c.1 ⟨1, by omega⟩) := by
        rw [advDir, real_inner_smul_left, advRawDir, inner_sub_left, real_inner_smul_left,
          inner_single_one_left, inner_single_one_left]; ring
      have hnorm_pos : 0 < (‖advRawDir d hd alphaBar T t‖)⁻¹ :=
        inv_pos.2 (norm_pos_iff.2 (advRawDir_ne_zero hd alphaBar T t))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, advContext, PiLp.zero_apply,
        zero_smul, inner_zero_left]
      refine ⟨fun hy ↦ ?_, fun hge y hy ↦ ?_⟩
      · have he := hy (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) (Or.inr rfl)
        simp only [PiLp.single_apply, ↓reduceIte, one_smul] at he
        exact nonneg_of_mul_nonneg_right (hdir_c ▸ he) hnorm_pos
      · rcases hy with rfl | rfl
        · simp
        · simp only [PiLp.single_apply, ↓reduceIte, one_smul]; rw [hdir_c]
          exact mul_nonneg hnorm_pos.le hge
    rw [hC_eq, hc_iff, mem_greedyFailSet_iff, mem_greedyFailSet_iff]
    refine ⟨fun ⟨⟨h1, h2, _, hk⟩, h3'⟩ ↦ ⟨h1, h2, h3', hk⟩, fun ⟨h1, h2, h3', hk⟩ ↦ ?_⟩
    have hc0 := greedyFailSet_coord0_pos hd hα hbounds.2.2.2
      ((mem_greedyFailSet_iff hd).2 ⟨h1, h2, h3', hk⟩)
    exact ⟨⟨h1, h2, by linarith [mul_le_mul_of_nonneg_right hbounds.2.1.le hc0.le], hk⟩, h3'⟩

private lemma adv_playAction_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    {alphaBar : ℝ} (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) {T t : ℕ} (hT : 1 ≤ T) (ht : t < T) :
    playAction (greedyCircumcenterPolicy n (greedyFailSet d hd alphaBar 0))
      (fun _ ↦ {0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)})
      (advContext n d hn hd alphaBar T) (fun _ ↦ 0) t =
      EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := by
  let C₀ := greedyFailSet d hd alphaBar 0; let π := greedyCircumcenterPolicy n C₀
  let Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun _ ↦ {0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)}
  let fseq := advContext n d hn hd alphaBar T
  let xStarSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun _ ↦ 0
  let hist := historyAt π Xseq fseq xStarSeq t
  have hC_eq := greedyFail_history_ind hn hd hα hT t ht.le
  have hbounds := advEps_bounds hα hT ht
  have hcirc := isCircumcenter_greedyFailSet hd hα hbounds.1 (hbounds.2.1.trans hbounds.2.2.2)
  have hC_ne : (onlineKnowledgeSet C₀ hist).Nonempty := by
    rw [hC_eq]; exact greedyFailSet_nonempty hd hα (hbounds.2.1.trans hbounds.2.2.2).le
  have hα_lt : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      onlineKnowledgeSet C₀ hist) < Real.pi / 2 := by
    rw [hC_eq, hcirc.2]; exact Real.arccos_lt_pi_div_two.2 (div_pos
      (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)))
  have hu : IsCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) ''
      onlineKnowledgeSet C₀ hist) (greedyFailCircumcenter d hd (advEps alphaBar T t)) := by
    rw [hC_eq]; exact hcirc.1
  have hX : IsBoundedCompact n hist.currFeasible := by
    rw [historyAt_currFeasible]; exact isBoundedCompact_zero_single ⟨0, hn⟩
  have hf : IsUnitLipschitz hist.currContext := by
    rw [historyAt_currContext]; exact isUnitLipschitz_coord_smul ⟨0, hn⟩
      (norm_inv_smul_eq_one (advRawDir_ne_zero hd _ T t)).le
  have hopt := greedyCircumcenterPolicy_mem_forwardOptSet_of_isCircumcenter hC_ne hα_lt hu hX hf
  rw [historyAt_currFeasible, historyAt_currContext] at hopt
  rw [playAction_def]; have hmem := (mem_forwardOptSet_iff.1 hopt).1
  rcases hmem with h0 | hsingle
  · exfalso
    have hle := (mem_forwardOptSet_iff.1 hopt).2 (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))
      (by simp [Xseq])
    rw [h0] at hle
    have hraw_eq : advRawDir d hd alphaBar T t = (-advEps alphaBar T (t + 1)) •
        (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) +
        (1 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) +
        (0 : ℝ) • EuclideanSpace.single ⟨2, by omega⟩ (1 : ℝ) := by dsimp only [advRawDir]; module
    have hinner_neg : ⟪advDir d hd alphaBar T t, (greedyFailCircumcenter d hd
        (advEps alphaBar T t) : EuclideanSpace ℝ (Fin d))⟫_ℝ < 0 := by
      rw [advDir, real_inner_smul_left]
      refine mul_neg_of_pos_of_neg
        (inv_pos.2 (norm_pos_iff.2 (advRawDir_ne_zero hd alphaBar T t))) ?_
      rw [hraw_eq, inner_comb3_circumcenter]
      exact div_neg_of_neg_of_pos (by linarith [hbounds.2.1]) (Real.sqrt_pos.2 (by positivity))
    dsimp only [fseq] at hle
    simp only [advContext, PiLp.zero_apply, zero_smul, inner_zero_left, PiLp.single_apply,
      ↓reduceIte, one_smul] at hle; linarith
  · exact Set.mem_singleton_iff.1 hsingle

private lemma adv_wcr_ge_of_per_step {n d T : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    {alphaBar : ℝ} (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (hT : 1 ≤ T) {stepLB : ℝ}
    (hstep : ∀ eps : ℝ, 0 ≤ eps → eps ≤ Real.tan alphaBar / 2 →
      stepLB ≤ (Real.sin alphaBar - eps * Real.cos alphaBar) / Real.sqrt (1 + eps ^ 2)) :
    (T : ℝ) * stepLB ≤
      onlineWorstCaseRegret (greedyCircumcenterPolicy n (greedyFailSet d hd alphaBar 0)) T
        (greedyFailSet d hd alphaBar 0) := by
  let C₀ := greedyFailSet d hd alphaBar 0; let π := greedyCircumcenterPolicy n C₀
  let cStar := greedyFailTrueCost d hd alphaBar
  have hvalid : ∀ t < T,
      IsBoundedCompact n ({0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin n))) ∧ IsUnitLipschitz (advContext n d hn hd alphaBar T t) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ forwardOptSet cStar.1
        {0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)} (advContext n d hn hd alphaBar T t) :=
    fun t ht ↦ ⟨isBoundedCompact_zero_single ⟨0, hn⟩, isUnitLipschitz_coord_smul ⟨0, hn⟩
      (norm_inv_smul_eq_one (advRawDir_ne_zero hd _ T t)).le,
      advOptimal_mem_forwardOptSet hn hd hα hT ht⟩
  have hreg_sum : (T : ℝ) * stepLB ≤
      onlineRegret π T cStar (fun _ ↦ {0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)})
        (advContext n d hn hd alphaBar T) (fun _ ↦ 0) := by
    rw [onlineRegret_def, show (T : ℝ) * stepLB = ∑ _t ∈ Finset.range T, stepLB by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' : t < T := Finset.mem_range.1 ht; rw [adv_playAction_eq hn hd hα hT ht']
    simp only [advContext, PiLp.single_apply, ↓reduceIte, one_smul, PiLp.zero_apply,
      zero_smul, sub_zero]
    rw [inner_advDir_cStar]; have hb := advEps_bounds hα hT ht'
    exact hstep _ (hb.1.trans hb.2.1.le) hb.2.2.1
  exact hreg_sum.trans (le_onlineWorstCaseRegret
    (isFeasibleOnlinePolicy_greedyCircumcenterPolicy n C₀)
    (greedyFailTrueCost_mem_greedyFailSet hd hα (tan_pos_of_Ioo hα).le) hvalid)

private lemma step_regret_ge_of_den_le {alphaBar eps D : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (heps_le : eps ≤ Real.tan alphaBar / 2)
    (hD : Real.sqrt (1 + eps ^ 2) ≤ D) :
    (Real.sin alphaBar / 2) / D ≤
      (Real.sin alphaBar - eps * Real.cos alphaBar) / Real.sqrt (1 + eps ^ 2) := by
  have hcos := cos_pos_of_Ioo hα; have hsin := sin_pos_of_Ioo hα
  have hden_pos : 0 < Real.sqrt (1 + eps ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm := mul_le_mul_of_nonneg_right heps_le hcos.le
  rw [div_mul_eq_mul_div, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne'] at hm
  exact (div_le_div_of_nonneg_left (by positivity) hden_pos hD).trans
    (div_le_div_of_nonneg_right (by linarith) hden_pos.le)

private lemma per_step_regret_ge_exact {alphaBar eps : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (heps_nn : 0 ≤ eps)
    (heps_le : eps ≤ Real.tan alphaBar / 2) :
    (Real.sin alphaBar * Real.cos alphaBar) / Real.sqrt (1 + 3 * Real.cos alphaBar ^ 2) ≤
      (Real.sin alphaBar - eps * Real.cos alphaBar) / Real.sqrt (1 + eps ^ 2) := by
  have hcos := cos_pos_of_Ioo hα
  have he2 : eps ^ 2 ≤ (Real.tan alphaBar / 2) ^ 2 := sq_le_sq' (by linarith) heps_le
  have hid : 1 + (Real.tan alphaBar / 2) ^ 2 =
      (1 + 3 * Real.cos alphaBar ^ 2) / (4 * Real.cos alphaBar ^ 2) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
    linarith [Real.sin_sq_add_cos_sq alphaBar]
  have hden : Real.sqrt (1 + eps ^ 2) ≤
      Real.sqrt (1 + 3 * Real.cos alphaBar ^ 2) / (2 * Real.cos alphaBar) := by
    have hsq := Real.sqrt_le_sqrt (by linarith :
      1 + eps ^ 2 ≤ (1 + 3 * Real.cos alphaBar ^ 2) / (4 * Real.cos alphaBar ^ 2))
    rwa [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq hcos.le] at hsq
  calc (Real.sin alphaBar * Real.cos alphaBar) / Real.sqrt (1 + 3 * Real.cos alphaBar ^ 2)
      = (Real.sin alphaBar / 2) /
          (Real.sqrt (1 + 3 * Real.cos alphaBar ^ 2) / (2 * Real.cos alphaBar)) := by
        field_simp [hcos.ne', (Real.sqrt_pos.2 (by positivity :
          0 < 1 + 3 * Real.cos alphaBar ^ 2)).ne']
    _ ≤ _ := step_regret_ge_of_den_le hα heps_le hden

private lemma per_step_regret_ge_quarter {alphaBar eps : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (heps_nn : 0 ≤ eps)
    (heps_le : eps ≤ Real.tan alphaBar / 2) (htan : Real.tan alphaBar ≤ 2) :
    Real.sin alphaBar / 4 ≤
      (Real.sin alphaBar - eps * Real.cos alphaBar) / Real.sqrt (1 + eps ^ 2) := by
  have heps1 : eps ≤ 1 := by linarith
  have hden : Real.sqrt (1 + eps ^ 2) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
  calc Real.sin alphaBar / 4 = (Real.sin alphaBar / 2) / 2 := by ring
    _ ≤ _ := step_regret_ge_of_den_le hα heps_le hden

private lemma bddAbove_wcr_greedy (n d T : ℕ) (alphaBar : ℝ) :
    BddAbove {v : ℝ | ∃ C ∈ LambdaClass d alphaBar,
      onlineWorstCaseRegret (greedyCircumcenterPolicy n C) T C = v} :=
  ⟨(T : ℝ), fun _ ⟨C, _, hr⟩ ↦
    hr ▸ onlineWorstCaseRegret_le_T (isFeasibleOnlinePolicy_greedyCircumcenterPolicy n C) T C⟩

/-- Unconditional linear regret lower bound on `greedyFailSet d hd alphaBar 0` (`3 ≤ d`, `1 ≤ n`,
`1 ≤ T`). -/
theorem greedyFailSet_onlineWorstCaseRegret_ge {n d T : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    {alphaBar : ℝ} (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (hT : 1 ≤ T) :
    (T : ℝ) * ((Real.sin alphaBar * Real.cos alphaBar) /
        Real.sqrt (1 + 3 * Real.cos alphaBar ^ 2)) ≤
      onlineWorstCaseRegret (greedyCircumcenterPolicy n (greedyFailSet d hd alphaBar 0)) T
        (greedyFailSet d hd alphaBar 0) :=
  adv_wcr_ge_of_per_step hn hd hα hT fun _ h0 hle ↦ per_step_regret_ge_exact hα h0 hle

/-- Theorem 2 (`\label{lemma:insuff_circumcenter}`, repaired for `3 ≤ d`): worst-case regret of
`greedyCircumcenterPolicy` over `LambdaClass d alphaBar` grows linearly in `T`. -/
theorem lemma_insuff_circumcenter {n d T : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    {alphaBar : ℝ} (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (hT : 1 ≤ T) :
    (T : ℝ) * ((Real.sin alphaBar * Real.cos alphaBar) /
        Real.sqrt (1 + 3 * Real.cos alphaBar ^ 2)) ≤
      sSup {v : ℝ | ∃ C ∈ LambdaClass d alphaBar,
        onlineWorstCaseRegret (greedyCircumcenterPolicy n C) T C = v} :=
  (greedyFailSet_onlineWorstCaseRegret_ge hn hd hα hT).trans
    (le_csSup (bddAbove_wcr_greedy n d T alphaBar)
      ⟨greedyFailSet d hd alphaBar 0, greedyFailSet_mem_lambdaClass hd hα, rfl⟩)

/-- Paper's `T * (sin ᾱ / 4)` bound in `Proof_Appendix.tex:321` when `tan ᾱ ≤ 2` (`3 ≤ d`). -/
theorem lemma_insuff_circumcenter_of_tan_le_two {n d T : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    {alphaBar : ℝ} (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (htan : Real.tan alphaBar ≤ 2)
    (hT : 1 ≤ T) :
    (T : ℝ) * (Real.sin alphaBar / 4) ≤
      sSup {v : ℝ | ∃ C ∈ LambdaClass d alphaBar,
        onlineWorstCaseRegret (greedyCircumcenterPolicy n C) T C = v} :=
  (adv_wcr_ge_of_per_step hn hd hα hT fun _ h0 hle ↦
      per_step_regret_ge_quarter hα h0 hle htan).trans
    (le_csSup (bddAbove_wcr_greedy n d T alphaBar)
      ⟨greedyFailSet d hd alphaBar 0, greedyFailSet_mem_lambdaClass hd hα, rfl⟩)

end GreedyInsufficiency

/-! ### 4. Two-Dimensional Counterexample (`README.md#formalization-notes` Item 1) -/

section FinTwoCounterexample

private lemma pointed_of_uncertaintyAngle_lt_pi_div_two {d : ℕ}
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hα : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C) <
      Real.pi / 2) : ∀ u ∈ C, -u ∉ C := fun u hu hnu ↦ by
  have hle : Real.pi / 2 ≤
      uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C) := by
    rw [uncertaintyAngle_def, InnerProductGeometry.sphericalCircumradius_def]
    refine le_csInf ⟨_, ⟨u, rfl⟩⟩ fun _ ⟨w, hw⟩ ↦ hw ▸ ?_
    have hcap_ge : ∀ x ∈ C, ⟪(x : EuclideanSpace ℝ (Fin d)), w.1⟫_ℝ ≤ 0 → Real.pi / 2 ≤
        InnerProductGeometry.sphericalCapRadius
          ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C) w := fun x hx hxw ↦
      (by rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner (coe_sphere_ne_zero x)
            (norm_eq_of_mem_sphere w), norm_eq_of_mem_sphere x, inv_one, one_smul,
            ← Real.arccos_zero]
          exact Real.arccos_le_arccos hxw :
        Real.pi / 2 ≤ InnerProductGeometry.sphericalRayAngle x.1 w.1).trans
        (InnerProductGeometry.le_sphericalCapRadius_of_mem
          (Set.mem_image_of_mem Subtype.val hx) w)
    rcases le_or_gt ⟪u.1, w.1⟫_ℝ 0 with h1 | h1
    · exact hcap_ge u hu h1
    · exact hcap_ge (-u) hnu (by
        rw [show ((-u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
          EuclideanSpace ℝ (Fin d)) = -u.1 from rfl, inner_neg_left]; linarith)
  linarith

private lemma isClosed_onlineKnowledgeSet {n d : ℕ}
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hC₀ : IsClosed C₀)
    {π : OnlinePolicy n d} {Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)} (t : ℕ) :
    IsClosed (onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t)) := by
  rw [show onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t) =
      C₀ ∩ ⋂ (s : Fin t) (y : EuclideanSpace ℝ (Fin n)) (_ : y ∈ Xseq s.1),
        {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ⟪fseq s.1 (xStarSeq s.1), c.1⟫_ℝ ≤ ⟪fseq s.1 y, c.1⟫_ℝ} from by
    ext c; simp [mem_onlineKnowledgeSet_iff]]
  exact hC₀.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_const.inner continuous_subtype_val)
      (continuous_const.inner continuous_subtype_val))

private lemma angle_unit_mem_Ioo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : Metric.sphere (0 : E) 1} (hne : u ≠ w) (hant : (u : E) ≠ -(w : E)) :
    InnerProductGeometry.angle (u : E) (w : E) ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hu := norm_eq_of_mem_sphere u; have hw := norm_eq_of_mem_sphere w
  have hmem : ⟪(u : E), (w : E)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le]; simpa [hu, hw] using abs_real_inner_le_norm (u : E) (w : E)
  have hlt1 : ⟪(u : E), (w : E)⟫_ℝ < 1 := lt_of_le_of_ne hmem.2 fun heq ↦
    Subtype.coe_ne_coe.2 hne ((inner_eq_one_iff_of_norm_eq_one hu hw).1 heq)
  have hgt1 : -1 < ⟪(u : E), (w : E)⟫_ℝ := lt_of_le_of_ne hmem.1 fun heq ↦ hant <| by
    have hneg1 : ⟪(u : E), -(w : E)⟫_ℝ = 1 := by rw [inner_neg_right, ← heq, neg_neg]
    exact (inner_eq_one_iff_of_norm_eq_one hu (by simp [hw])).1 hneg1
  rw [InnerProductGeometry.angle, hu, hw, mul_one, div_one]
  exact ⟨Real.arccos_pos.2 hlt1, Real.arccos_lt_pi.2 hgt1⟩

private lemma isWeaklyGeodesicallyConvex_onlineKnowledgeSet {n d : ℕ}
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hC₀_conv : InnerProductGeometry.IsWeaklyGeodesicallyConvex C₀)
    (hpointed : ∀ u ∈ C₀, -u ∉ C₀)
    {π : OnlinePolicy n d} {Xseq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)} (t : ℕ) :
    InnerProductGeometry.IsWeaklyGeodesicallyConvex
      (onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t)) := by
  rw [InnerProductGeometry.isWeaklyGeodesicallyConvex_iff]
  refine ⟨fun u hu w hw hne hant s hs ↦ ?_, fun u hu hnu ↦
    absurd (mem_onlineKnowledgeSet_iff.1 hnu).1 (hpointed u (mem_onlineKnowledgeSet_iff.1 hu).1)⟩
  rw [mem_onlineKnowledgeSet_iff] at hu hw ⊢
  refine ⟨(InnerProductGeometry.isWeaklyGeodesicallyConvex_iff.1 hC₀_conv).1
    u hu.1 w hw.1 hne hant s hs, fun k y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simpa [Metric.sphericalGeodesic_zero] using hu.2 k y hy
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · simpa [Metric.sphericalGeodesic_angle] using hw.2 k y hy
  have hIoo := angle_unit_mem_Ioo hne hant
  have hsin_pos : 0 < Real.sin (InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d)) w) :=
    Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2
  have hsin1 : 0 < Real.sin (InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d)) w - s) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hs_lt) (by linarith [hIoo.2])
  have hsin2 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs_pos (hs_lt.trans hIoo.2)
  have hu' : 0 ≤ ⟪fseq k.1 y - fseq k.1 (xStarSeq k.1), u.1⟫_ℝ := by
    rw [inner_sub_left, sub_nonneg]; simpa using hu.2 k y hy
  have hw' : 0 ≤ ⟪fseq k.1 y - fseq k.1 (xStarSeq k.1), w.1⟫_ℝ := by
    rw [inner_sub_left, sub_nonneg]; simpa using hw.2 k y hy
  have hdiff : 0 ≤ ⟪fseq k.1 y - fseq k.1 (xStarSeq k.1),
      (Metric.sphericalGeodesic u w hne hant s : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    rw [Metric.coe_sphericalGeodesic_apply, Metric.sphericalGeodesicVec_def,
      real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.2 hsin_pos.le)
      (add_nonneg (mul_nonneg hsin1.le hu') (mul_nonneg hsin2.le hw'))
  rw [inner_sub_left, sub_nonneg] at hdiff; simpa using hdiff

private lemma single_step_regret_le_uncertaintyAngle {n d : ℕ}
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {cStar u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hcStar : cStar ∈ C)
    (hα : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C) < Real.pi / 2)
    (hu : IsCircumcenter ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C) u)
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {xPi xStar : EuclideanSpace ℝ (Fin n)} (hX : IsBoundedCompact n X) (hf : IsUnitLipschitz f)
    (hxPi : xPi ∈ forwardOptSet u.1 X f) (hxStar : xStar ∈ forwardOptSet cStar.1 X f) :
    ⟪f xPi - f xStar, cStar.1⟫_ℝ ≤
      uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C) := by
  have hθ_le : InnerProductGeometry.sphericalRayAngle cStar.1 u.1 ≤
      uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin d)) '' C) := by
    have hle := InnerProductGeometry.le_sphericalCapRadius_of_mem
      (Set.mem_image_of_mem Subtype.val hcStar) u
    rwa [InnerProductGeometry.isSphericalCircumcenter_iff.1 (isCircumcenter_iff.1 hu),
      ← uncertaintyAngle_def] at hle
  have hloss :=
    (le_proxyWorstCaseLoss hX hf hxPi hxStar).trans (proxyWorstCaseLoss_le (n := n) u cStar)
  rw [ite_eq_left_iff.2 fun h ↦ absurd (hθ_le.trans_lt hα) h] at hloss
  exact hloss.trans
    ((Real.sin_le (InnerProductGeometry.sphericalRayAngle_nonneg cStar.1 u.1)).trans hθ_le)

/-- Counterexample at `d = 2` (`README.md#formalization-notes` item 1): for ANY
`C₀ ∈ LambdaClass 2 alphaBar` with
`0 < alphaBar < π / 2` and ANY horizon `T : ℕ`, the worst-case regret of
`greedyCircumcenterPolicy n C₀` is at most `2 * alphaBar` (`< π`). -/
theorem greedyCircumcenterPolicy_wcr_le_two_alpha_fin_two {n : ℕ} {alphaBar : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2))
    {C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hC₀ : C₀ ∈ LambdaClass 2 alphaBar) (T : ℕ) :
    onlineWorstCaseRegret (greedyCircumcenterPolicy n C₀) T C₀ ≤ 2 * alphaBar := by
  rw [mem_lambdaClass_iff] at hC₀; obtain ⟨_, hC₀_closed, hC₀_conv, hC₀_α⟩ := hC₀
  have hC₀_lt : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C₀) <
      Real.pi / 2 := hC₀_α.trans_lt hα.2
  have hpointed : ∀ u ∈ C₀, -u ∉ C₀ := pointed_of_uncertaintyAngle_lt_pi_div_two hC₀_lt
  rw [onlineWorstCaseRegret_def]; refine Real.sSup_le ?_ (by linarith [hα.1])
  rintro _ ⟨cStar, hcStar, Xseq, fseq, xStarSeq, hvalid, rfl⟩
  let π := greedyCircumcenterPolicy n C₀
  let C : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    fun t ↦ onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq t)
  let r : ℕ → ℝ := fun t ↦
    ⟪fseq t (playAction π Xseq fseq xStarSeq t) - fseq t (xStarSeq t), cStar.1⟫_ℝ
  have hinv : ∀ t ≤ T, (∑ s ∈ Finset.range t, r s) +
      2 * uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C t) ≤
      2 * alphaBar := by
    intro t ht; induction t with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add]
              dsimp only [C]; rw [onlineKnowledgeSet_zero]; linarith
    | succ t ih =>
      have ht_lt : t < T := by omega
      have ih' := ih (by omega); obtain ⟨hX, hf, hxStar⟩ := hvalid t ht_lt
      have hcStar_t : cStar ∈ C t :=
        mem_onlineKnowledgeSet_true π hcStar fun s hs ↦ (hvalid s (hs.trans ht_lt)).2.2
      have hcStar_succ : cStar ∈ C (t + 1) :=
        mem_onlineKnowledgeSet_true π hcStar fun s hs ↦ (hvalid s (by omega)).2.2
      have hα_t_lt : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C t) <
          Real.pi / 2 := by
        rw [uncertaintyAngle_def] at hC₀_lt ⊢
        exact (InnerProductGeometry.sphericalCircumradius_mono
          (Set.image_mono (onlineKnowledgeSet_subset C₀ _))).trans_lt hC₀_lt
      obtain ⟨u, hu, hxPi⟩ := greedyCircumcenterPolicy_mem_forwardOptSet ⟨cStar, hcStar_t⟩
        (by simpa using hX) (by simpa using hf)
      rw [historyAt_currFeasible, historyAt_currContext] at hxPi
      change π t (historyAt π Xseq fseq xStarSeq t) ∈ forwardOptSet u.1 (Xseq t) (fseq t) at hxPi
      rw [← playAction_def π Xseq fseq xStarSeq t] at hxPi
      have hr_nn : 0 ≤ r t := forwardOptSet_sub_nonneg hxStar (mem_forwardOptSet_iff.1 hxPi).1
      have hstep_le : r t +
          2 * uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C (t + 1)) ≤
          2 * uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C t) := by
        rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
        · have hmono : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) ''
              C (t + 1)) ≤ uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) ''
              C t) := by
            rw [uncertaintyAngle_def, uncertaintyAngle_def]
            exact InnerProductGeometry.sphericalCircumradius_mono (Set.image_mono
              (onlineKnowledgeSet_antitone π Xseq fseq xStarSeq C₀ (Nat.le_succ t)))
          linarith
        · have hne : fseq t (playAction π Xseq fseq xStarSeq t) ≠ fseq t (xStarSeq t) := by
            intro heq; dsimp only [r] at hr_pos
            rw [heq, sub_self, inner_zero_left] at hr_pos; exact lt_irrefl 0 hr_pos
          let δ := effectiveDiff (fseq t) (playAction π Xseq fseq xStarSeq t) (xStarSeq t)
          have hsub_cut : C (t + 1) ⊆ {c ∈ C t | 0 ≤ ⟪δ, c.1⟫_ℝ} := by
            intro c hc
            have hc' : c ∈ onlineKnowledgeSet C₀ (historyAt π Xseq fseq xStarSeq (t + 1)) := hc
            rw [onlineKnowledgeSet_historyAt_succ] at hc'; refine ⟨hc'.1, ?_⟩
            dsimp only [δ]; rw [effectiveDiff_def, real_inner_smul_left]
            exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (by
              rw [inner_sub_left, sub_nonneg]; exact hc'.2 _ (mem_forwardOptSet_iff.1 hxPi).1)
          have hhalf :=
            InnerProductGeometry.sphericalCircumradius_inter_halfspace_le_half_euclideanFinTwo
              (isClosed_onlineKnowledgeSet hC₀_closed t)
              (isWeaklyGeodesicallyConvex_onlineKnowledgeSet hC₀_conv hpointed t)
              ⟨cStar, hcStar_t⟩ (by rwa [← uncertaintyAngle_def])
              (isCircumcenter_iff.1 hu) (mt effectiveDiff_eq_zero_iff.1 hne)
              (inner_effectiveDiff_nonpos_of_proxy hxPi (mem_forwardOptSet_iff.1 hxStar).1)
              ⟨cStar, hsub_cut hcStar_succ⟩
          have hα_succ : uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) ''
              C (t + 1)) ≤ uncertaintyAngle ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) ''
              C t) / 2 := by
            rw [uncertaintyAngle_def, uncertaintyAngle_def]
            exact (InnerProductGeometry.sphericalCircumradius_mono
              (Set.image_mono hsub_cut)).trans hhalf
          have hrt_le :=
            single_step_regret_le_uncertaintyAngle hcStar_t hα_t_lt hu hX hf hxPi hxStar
          linarith
      rw [Finset.sum_range_succ]; linarith
  have hT_inv := hinv T le_rfl
  have hα_T_nn := uncertaintyAngle_nonneg ((Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) '' C T)
  rw [onlineRegret_def]; linarith

/-- Uniform `d = 2` upper bound `sup_{C ∈ Λ(ᾱ)} WCR_T^{greedy}(C) ≤ 2 ᾱ < π` for all `T : ℕ`. -/
theorem sup_wcr_greedyCircumcenterPolicy_le_two_alpha_fin_two (n : ℕ) {alphaBar : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) (T : ℕ) :
    sSup {v : ℝ | ∃ C ∈ LambdaClass 2 alphaBar,
      onlineWorstCaseRegret (greedyCircumcenterPolicy n C) T C = v} ≤ 2 * alphaBar :=
  Real.sSup_le
    (fun _ ⟨_, hC, hv⟩ ↦ hv ▸ greedyCircumcenterPolicy_wcr_le_two_alpha_fin_two hα hC T)
    (by linarith [hα.1])

/-- Refutation of `lemma:insuff_circumcenter` at `d = 2` (`README.md#formalization-notes` item 1):
for every
`ᾱ ∈ (0, π / 2)` and every positive slope `c > 0`, `sup_{C ∈ Λ(ᾱ)} WCR_T^{greedy}(C) < T * c`
for all sufficiently large `T`. -/
theorem not_insuff_circumcenter_fin_two (n : ℕ) {alphaBar : ℝ}
    (hα : alphaBar ∈ Set.Ioo 0 (Real.pi / 2)) {c : ℝ} (hc : 0 < c) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      sSup {v : ℝ | ∃ C ∈ LambdaClass 2 alphaBar,
        onlineWorstCaseRegret (greedyCircumcenterPolicy n C) T C = v} < (T : ℝ) * c := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * alphaBar / c)
  refine ⟨max k 1, le_max_right k 1, fun T hT ↦ ?_⟩
  have hkT : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_max_left k 1).trans hT
  exact (sup_wcr_greedyCircumcenterPolicy_le_two_alpha_fin_two n hα T).trans_lt
    ((div_lt_iff₀ hc).1 (hk.trans_le hkT))

end FinTwoCounterexample

end Papers.arxiv_2106_14015
