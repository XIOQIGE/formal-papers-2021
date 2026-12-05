module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# General `p`-Growth Stored Energies and Convex Envelope (`arXiv:2106.06470v2`)

Standing `p`-growth hypothesis `IsPGrowthStoredEnergy` and the one-dimensional convex envelope
`convexEnvelope` (`W^{**}`), together with convexity, continuity, maximality, two-sided `p`-growth,
and bounded two-point attainment for `Remark 2.7` (`rmk:gen-stored-en`).

## Main declarations

- `Papers.«arxiv-2106.06470».IsPGrowthStoredEnergy`, `isPGrowthStoredEnergy_iff`.
- `Papers.«arxiv-2106.06470».convexEnvelope`, `convexEnvelope_def`, `convexEnvelope_nonneg`,
  `convexEnvelope_le`, `convexEnvelope_zero_eq_zero`, `convexEnvelope_maximality`,
  `convexEnvelope_growth`, `convexOn_convexEnvelope`, `continuous_convexEnvelope`.
- `Papers.«arxiv-2106.06470».exists_two_point_convexEnvelope`,
  `Papers.«arxiv-2106.06470».exists_two_point_convexEnvelope_bdd`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:settingoned`, Remark `rmk:gen-stored-en`
  (`main.tex:507–509`).

## Formalization notes

None.
-/

public section

open Filter Function Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Standing `p`-growth stored-energy hypothesis and convex envelope `W^{**}` -/

/-- Standing `p`-growth and normalization hypothesis on a continuous stored-energy density
`W : ℝ → ℝ` (`Remark rmk:gen-stored-en`, `main.tex:507–509`). -/
def IsPGrowthStoredEnergy (W : ℝ → ℝ) (p c C : ℝ) : Prop :=
  Continuous W ∧ 1 < p ∧ 0 < c ∧ 0 < C ∧ W 0 = 0 ∧ (∀ r : ℝ, 0 ≤ W r) ∧
    ∀ r : ℝ, c * |r| ^ p - C ≤ W r ∧ W r ≤ C * |r| ^ p + C

/-- Definitional characterization of `IsPGrowthStoredEnergy`. -/
@[simp] theorem isPGrowthStoredEnergy_iff (W : ℝ → ℝ) (p c C : ℝ) :
    IsPGrowthStoredEnergy W p c C ↔
      Continuous W ∧ 1 < p ∧ 0 < c ∧ 0 < C ∧ W 0 = 0 ∧ (∀ r : ℝ, 0 ≤ W r) ∧
        ∀ r : ℝ, c * |r| ^ p - C ≤ W r ∧ W r ≤ C * |r| ^ p + C :=
  Iff.rfl

/-- The one-dimensional convex envelope `W^{**}(r)` obtained by two-point convex combinations of
`W` (`Remark rmk:gen-stored-en`, `main.tex:508`). -/
noncomputable def convexEnvelope (W : ℝ → ℝ) (r : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ θ ∈ Icc (0 : ℝ) 1, ∃ r₁ r₂ : ℝ,
    θ * r₁ + (1 - θ) * r₂ = r ∧ y = θ * W r₁ + (1 - θ) * W r₂}

/-- Unfolding identity for `convexEnvelope`. -/
theorem convexEnvelope_def (W : ℝ → ℝ) (r : ℝ) :
    convexEnvelope W r = sInf {y : ℝ | ∃ θ ∈ Icc (0 : ℝ) 1, ∃ r₁ r₂ : ℝ,
      θ * r₁ + (1 - θ) * r₂ = r ∧ y = θ * W r₁ + (1 - θ) * W r₂} := by
  rw [convexEnvelope]

private lemma mem_convexEnvelope_set_self (W : ℝ → ℝ) (r : ℝ) :
    W r ∈ {y : ℝ | ∃ θ ∈ Icc (0 : ℝ) 1, ∃ r₁ r₂ : ℝ,
      θ * r₁ + (1 - θ) * r₂ = r ∧ y = θ * W r₁ + (1 - θ) * W r₂} :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, r, 0, by ring, by ring⟩

private lemma bddBelow_convexEnvelope_set_of_nonneg {W : ℝ → ℝ} (hW : ∀ r : ℝ, 0 ≤ W r)
    (r : ℝ) :
    BddBelow {y : ℝ | ∃ θ ∈ Icc (0 : ℝ) 1, ∃ r₁ r₂ : ℝ,
      θ * r₁ + (1 - θ) * r₂ = r ∧ y = θ * W r₁ + (1 - θ) * W r₂} :=
  ⟨0, by
    rintro _ ⟨θ, hθ, r₁, r₂, -, rfl⟩
    exact add_nonneg (mul_nonneg hθ.1 (hW r₁)) (mul_nonneg (sub_nonneg.mpr hθ.2) (hW r₂))⟩

private lemma exists_two_point_convexEnvelope_lt (W : ℝ → ℝ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ∈ Icc (0 : ℝ) 1, ∃ r₁ r₂ : ℝ,
      θ * r₁ + (1 - θ) * r₂ = r ∧ θ * W r₁ + (1 - θ) * W r₂ < convexEnvelope W r + ε := by
  rw [convexEnvelope_def]
  obtain ⟨_, ⟨θ, hθ, r₁, r₂, hr, rfl⟩, hy⟩ := exists_lt_of_csInf_lt
    ⟨W r, mem_convexEnvelope_set_self W r⟩ (lt_add_of_pos_right _ hε)
  exact ⟨θ, hθ, r₁, r₂, hr, hy⟩

/-- Nonnegativity of `convexEnvelope W` when `W ≥ 0`. -/
theorem convexEnvelope_nonneg {W : ℝ → ℝ} (hW : ∀ r : ℝ, 0 ≤ W r) (r : ℝ) :
    0 ≤ convexEnvelope W r := by
  rw [convexEnvelope_def]
  refine le_csInf ⟨W r, mem_convexEnvelope_set_self W r⟩ ?_
  rintro _ ⟨θ, hθ, r₁, r₂, -, rfl⟩
  exact add_nonneg (mul_nonneg hθ.1 (hW r₁)) (mul_nonneg (sub_nonneg.mpr hθ.2) (hW r₂))

/-- Upper bound `W^{**}(r) ≤ W(r)` when `W ≥ 0`. -/
theorem convexEnvelope_le {W : ℝ → ℝ} (hW : ∀ r : ℝ, 0 ≤ W r) (r : ℝ) :
    convexEnvelope W r ≤ W r := by
  rw [convexEnvelope_def]
  exact csInf_le (bddBelow_convexEnvelope_set_of_nonneg hW r) (mem_convexEnvelope_set_self W r)

/-- Value `W^{**}(0) = 0` when `W(0) = 0` and `W ≥ 0`. -/
theorem convexEnvelope_zero_eq_zero {W : ℝ → ℝ} (hW0 : W 0 = 0) (hW : ∀ r : ℝ, 0 ≤ W r) :
    convexEnvelope W 0 = 0 :=
  le_antisymm ((convexEnvelope_le hW 0).trans_eq hW0) (convexEnvelope_nonneg hW 0)

/-- Maximality of `convexEnvelope W`: every convex minorant `Φ ≤ W` on `ℝ` satisfies
`Φ ≤ W^{**}`. -/
theorem convexEnvelope_maximality {W Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ univ Φ)
    (hΦW : ∀ x : ℝ, Φ x ≤ W x) (r : ℝ) : Φ r ≤ convexEnvelope W r := by
  rw [convexEnvelope_def]
  refine le_csInf ⟨W r, mem_convexEnvelope_set_self W r⟩ ?_
  rintro _ ⟨θ, hθ, r₁, r₂, hr, rfl⟩
  have hc := hΦ.2 (mem_univ r₁) (mem_univ r₂) hθ.1 (sub_nonneg.mpr hθ.2) (by ring)
  simp only [smul_eq_mul, hr] at hc
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left (hΦW r₁) hθ.1)
    (mul_le_mul_of_nonneg_left (hΦW r₂) (sub_nonneg.mpr hθ.2)))

private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) : ConvexOn ℝ univ (fun r : ℝ ↦ |r| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hc := (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg x))
    (mem_Ici.mpr (abs_nonneg y)) ha hb hab
  simp only [smul_eq_mul] at hc
  exact (Real.rpow_le_rpow (abs_nonneg _) habs (zero_le_one.trans hp)).trans hc

/-- Two-sided `p`-growth of `convexEnvelope W` under `IsPGrowthStoredEnergy W p c C`. -/
theorem convexEnvelope_growth {W : ℝ → ℝ} {p c C : ℝ} (hW : IsPGrowthStoredEnergy W p c C)
    (r : ℝ) :
    c * |r| ^ p - C ≤ convexEnvelope W r ∧ convexEnvelope W r ≤ C * |r| ^ p + C := by
  obtain ⟨-, hp, hc, -, -, hW_nn, hW_gr⟩ := (isPGrowthStoredEnergy_iff _ _ _ _).mp hW
  refine ⟨convexEnvelope_maximality ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      (fun x ↦ (hW_gr x).1) r,
    (convexEnvelope_le hW_nn r).trans (hW_gr r).2⟩
  have hc' := mul_le_mul_of_nonneg_left
    ((convexOn_abs_rpow hp.le).2 (mem_univ x) (mem_univ y) ha hb hab) hc.le
  simp only [smul_eq_mul] at hc' ⊢
  calc c * |a * x + b * y| ^ p - C
      ≤ c * (a * |x| ^ p + b * |y| ^ p) - (a + b) * C := by rw [hab, one_mul]; linarith
    _ = a * (c * |x| ^ p - C) + b * (c * |y| ^ p - C) := by ring

private lemma convexEnvelope_le_finset_sum {ι : Type*} {W : ℝ → ℝ} (hW : ∀ x : ℝ, 0 ≤ W x)
    (F : Finset ι) (w z : ι → ℝ) {r : ℝ} (hw_nn : ∀ k ∈ F, 0 ≤ w k)
    (hw_sum : ∑ k ∈ F, w k = 1) (hwz : ∑ k ∈ F, w k * z k = r) :
    convexEnvelope W r ≤ ∑ k ∈ F, w k * W (z k) := by
  classical
  let FL := F.filter fun k ↦ z k ≤ r
  let FR := F.filter fun k ↦ r < z k
  let S : ℝ := ∑ i ∈ FL, w i * (r - z i)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hw_nn i (Finset.mem_filter.mp hi).1) (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
  have hpart {f : ι → ℝ} : (∑ i ∈ FL, f i) + ∑ j ∈ FR, f j = ∑ k ∈ F, f k := by
    simpa only [FL, FR, not_le] using Finset.sum_filter_add_sum_filter_not F (fun k ↦ z k ≤ r) f
  have hSR : ∑ j ∈ FR, w j * (z j - r) = S := by
    have hzero : ∑ k ∈ F, w k * (z k - r) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwz, hw_sum, one_mul, sub_self]
    have hneg : ∑ i ∈ FL, w i * (z i - r) = -S := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hpart (f := fun k ↦ w k * (z k - r))]
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hFL0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg
      (hw_nn i (Finset.mem_filter.mp hi).1)
      (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)).mp hS0.symm
    have hFR0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ mul_nonneg
      (hw_nn j (Finset.mem_filter.mp hj).1)
      (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le)).mp (hSR.trans hS0.symm)
    have hterm : ∀ k ∈ F, w k * W (z k) = w k * W r := fun k hk ↦ by
      rcases le_or_gt (z k) r with hle | hgt
      · rcases mul_eq_zero.mp (hFL0 k (Finset.mem_filter.mpr ⟨hk, hle⟩)) with hw0 | hrz
        · simp [hw0]
        · rw [show z k = r by linarith]
      · rw [mul_eq_zero_iff_right (sub_ne_zero.mpr hgt.ne') |>.mp
          (hFR0 k (Finset.mem_filter.mpr ⟨hk, hgt⟩))]; simp
    calc convexEnvelope W r ≤ W r := convexEnvelope_le hW r
      _ = ∑ k ∈ F, w k * W r := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ = ∑ k ∈ F, w k * W (z k) := (Finset.sum_congr rfl hterm).symm
  · let θ : ι → ι → ℝ := fun i j ↦ (z j - r) / (z j - z i)
    let μ : ι → ι → ℝ := fun i j ↦ w i * w j * (z j - z i) / S
    have hpair_ge : ∀ i ∈ FL, ∀ j ∈ FR,
        convexEnvelope W r ≤ θ i j * W (z i) + (1 - θ i j) * W (z j) := fun i hi j hj ↦ by
      have hzi := (Finset.mem_filter.mp hi).2
      have hzj := (Finset.mem_filter.mp hj).2
      have hden : 0 < z j - z i := by linarith
      rw [convexEnvelope_def]
      exact csInf_le (bddBelow_convexEnvelope_set_of_nonneg hW r)
        ⟨θ i j, ⟨div_nonneg (sub_nonneg.mpr hzj.le) hden.le, (div_le_one hden).mpr (by linarith)⟩,
          z i, z j, by dsimp [θ]; field_simp; ring, rfl⟩
    have hμ_nn : ∀ i ∈ FL, ∀ j ∈ FR, 0 ≤ μ i j := fun i hi j hj ↦
      div_nonneg (mul_nonneg (mul_nonneg (hw_nn i (Finset.mem_filter.mp hi).1)
        (hw_nn j (Finset.mem_filter.mp hj).1))
        (by linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2])) hS_pos.le
    have hsum_split (fL fR : ι → ℝ) (hprod : ∀ i ∈ FL, ∀ j ∈ FR,
        μ i j * (θ i j * fL i + (1 - θ i j) * fR j) =
          (w i * fL i) * (w j * (z j - r)) / S + (w i * (r - z i)) * (w j * fR j) / S) :
        ∑ i ∈ FL, ∑ j ∈ FR, μ i j * (θ i j * fL i + (1 - θ i j) * fR j) =
          (∑ i ∈ FL, w i * fL i) + ∑ j ∈ FR, w j * fR j := by
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hprod i hi j hj]
      simp_rw [Finset.sum_add_distrib]
      have hleft : ∑ i ∈ FL, ∑ j ∈ FR, (w i * fL i) * (w j * (z j - r)) / S =
          ∑ i ∈ FL, w i * fL i := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hSR]
        rw [← Finset.sum_mul, mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
      have hright : ∑ i ∈ FL, ∑ j ∈ FR, (w i * (r - z i)) * (w j * fR j) / S =
          ∑ j ∈ FR, w j * fR j := by
        rw [Finset.sum_comm]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, show ∑ i ∈ FL, w i * (r - z i) = S from rfl]
        rw [← Finset.mul_sum, mul_comm S, mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
      rw [hleft, hright]
    have hμ_sum : ∑ i ∈ FL, ∑ j ∈ FR, μ i j = 1 := by
      have hid (i : ι) (hi : i ∈ FL) (j : ι) (hj : j ∈ FR) :
          μ i j * (θ i j * 1 + (1 - θ i j) * 1) =
            (w i * 1) * (w j * (z j - r)) / S + (w i * (r - z i)) * (w j * 1) / S := by
        dsimp [μ]; field_simp; ring
      simpa using (hsum_split (fun _ ↦ 1) (fun _ ↦ 1) hid).trans (by
        simp_rw [mul_one]; exact hpart.trans hw_sum)
    have hμ_rhs : ∑ i ∈ FL, ∑ j ∈ FR, μ i j * (θ i j * W (z i) + (1 - θ i j) * W (z j)) =
        ∑ k ∈ F, w k * W (z k) :=
      (hsum_split (fun i ↦ W (z i)) (fun j ↦ W (z j)) fun i hi j hj ↦ by
        have hden : z j - z i ≠ 0 := by
          linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
        dsimp [μ, θ]; field_simp; ring).trans hpart
    calc convexEnvelope W r = ∑ i ∈ FL, ∑ j ∈ FR, μ i j * convexEnvelope W r := by
          simp_rw [← Finset.sum_mul, hμ_sum, one_mul]
      _ ≤ ∑ i ∈ FL, ∑ j ∈ FR, μ i j * (θ i j * W (z i) + (1 - θ i j) * W (z j)) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hpair_ge i hi j hj) (hμ_nn i hi j hj)
      _ = ∑ k ∈ F, w k * W (z k) := hμ_rhs

/-- Convexity of `convexEnvelope W` on `ℝ` whenever `W ≥ 0`. -/
theorem convexOn_convexEnvelope {W : ℝ → ℝ} (hW : ∀ x : ℝ, 0 ≤ W x) :
    ConvexOn ℝ univ (convexEnvelope W) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨θ₁, hθ₁, x₁, x₂, hx₁₂, hu⟩ := exists_two_point_convexEnvelope_lt W x hε
  obtain ⟨θ₂, hθ₂, y₁, y₂, hy₁₂, hv⟩ := exists_two_point_convexEnvelope_lt W y hε
  let w : Fin 4 → ℝ := ![a * θ₁, a * (1 - θ₁), b * θ₂, b * (1 - θ₂)]
  let z : Fin 4 → ℝ := ![x₁, x₂, y₁, y₂]
  have hw_nn : ∀ k ∈ Finset.univ, 0 ≤ w k := fun k _ ↦ by
    fin_cases k
    · exact mul_nonneg ha hθ₁.1
    · exact mul_nonneg ha (sub_nonneg.mpr hθ₁.2)
    · exact mul_nonneg hb hθ₂.1
    · exact mul_nonneg hb (sub_nonneg.mpr hθ₂.2)
  have hle := convexEnvelope_le_finset_sum hW Finset.univ w z hw_nn (r := a * x + b * y)
    (by simp [w, Fin.sum_univ_four]; linarith)
    (by simp [w, z, Fin.sum_univ_four]; linear_combination a * hx₁₂ + b * hy₁₂)
  simp only [Fin.sum_univ_four, w, z, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hle
  calc convexEnvelope W (a * x + b * y)
      ≤ a * (θ₁ * W x₁ + (1 - θ₁) * W x₂) + b * (θ₂ * W y₁ + (1 - θ₂) * W y₂) := by linarith
    _ ≤ a * (convexEnvelope W x + ε) + b * (convexEnvelope W y + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hu.le ha) (mul_le_mul_of_nonneg_left hv.le hb)
    _ = a * convexEnvelope W x + b * convexEnvelope W y + ε := by linear_combination ε * hab

/-- Continuity of `convexEnvelope W` on `ℝ` whenever `W ≥ 0`. -/
theorem continuous_convexEnvelope {W : ℝ → ℝ} (hW : ∀ x : ℝ, 0 ≤ W x) :
    Continuous (convexEnvelope W) :=
  continuousOn_univ.mp ((convexOn_convexEnvelope hW).continuousOn isOpen_univ)

private lemma wr_eq_convexEnvelope_of_coeff_tendsto_zero {W : ℝ → ℝ} {p c C r : ℝ}
    (hW : IsPGrowthStoredEnergy W p c C) (aSeq bSeq cSeq : ℕ → ℝ)
    (ha_mem : ∀ k, aSeq k ∈ Icc (0 : ℝ) 1) (ha_zero : Tendsto aSeq atTop (𝓝 0))
    (habc : ∀ k, aSeq k * bSeq k + (1 - aSeq k) * cSeq k = r)
    (hval : ∀ k, aSeq k * W (bSeq k) + (1 - aSeq k) * W (cSeq k) <
      convexEnvelope W r + 1 / ((k : ℝ) + 1)) :
    W r = convexEnvelope W r := by
  obtain ⟨hW_cont, hp, hc, hC, -, hW_nn, hW_gr⟩ := (isPGrowthStoredEnergy_iff _ _ _ _).mp hW
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow_bd (k : ℕ) : aSeq k * |bSeq k| ^ p ≤ (convexEnvelope W r + 1 + C) / c := by
    have h1 := mul_le_mul_of_nonneg_left (hW_gr (bSeq k)).1 (ha_mem k).1
    have h2 : aSeq k * W (bSeq k) ≤ convexEnvelope W r + 1 :=
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (ha_mem k).2) (hW_nn _))).trans
        ((hval k).le.trans (add_le_add le_rfl (div_le_self zero_le_one (by linarith))))
    have h4 : aSeq k * C ≤ C := mul_le_of_le_one_left hC.le (ha_mem k).2
    rw [le_div_iff₀ hc]; nlinarith
  have hprod_pow : Tendsto (fun k ↦ (aSeq k * |bSeq k|) ^ p) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k ↦ aSeq k ^ (p - 1) * ((convexEnvelope W r + 1 + C) / c))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ aSeq k ^ (p - 1)) atTop (𝓝 ((0 : ℝ) ^ (p - 1))) :=
        (Real.continuousAt_rpow_const 0 (p - 1) (Or.inr (sub_pos.mpr hp).le)).tendsto.comp ha_zero
      rw [Real.zero_rpow (sub_pos.mpr hp).ne'] at h1; simpa using h1.mul_const _
    refine squeeze_zero (fun k ↦ Real.rpow_nonneg (mul_nonneg (ha_mem k).1 (abs_nonneg _)) p)
      (fun k ↦ ?_) ht0
    rw [Real.mul_rpow (ha_mem k).1 (abs_nonneg _)]
    have ha_eq : aSeq k ^ p = aSeq k ^ (p - 1) * aSeq k := by
      rcases (ha_mem k).1.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hp0.ne', mul_zero]
      · conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hpos, Real.rpow_one]
    rw [ha_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpow_bd k) (Real.rpow_nonneg (ha_mem k).1 _)
  have hprod_zero : Tendsto (fun k ↦ aSeq k * bSeq k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hcont := (Real.continuousAt_rpow_const 0 (1 / p)
      (Or.inr (one_div_pos.mpr hp0).le)).tendsto.comp hprod_pow
    rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hcont
    exact hcont.congr fun k ↦ by
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_mem k).1]
      rw [← Real.rpow_mul (mul_nonneg (ha_mem k).1 (abs_nonneg _)),
        mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hc_lim : Tendsto cSeq atTop (𝓝 r) := by
    have h1 : Tendsto (fun k ↦ (1 - aSeq k) * cSeq k) atTop (𝓝 r) := by
      simpa only [show ∀ k, (1 - aSeq k) * cSeq k = r - aSeq k * bSeq k from
        fun k ↦ by linarith [habc k], sub_zero] using tendsto_const_nhds.sub hprod_zero
    have h1a : Tendsto (fun k ↦ 1 - aSeq k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_zero
    simpa using (h1.div h1a one_ne_zero).congr' (by
      filter_upwards [h1a.eventually_ne one_ne_zero] with k hk
      exact mul_div_cancel_left₀ (cSeq k) hk)
  have hW_lim : Tendsto (fun k ↦ (1 - aSeq k) * W (cSeq k)) atTop (𝓝 (W r)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ha_zero).mul
      ((hW_cont.tendsto r).comp hc_lim)
  have hrhs : Tendsto (fun k : ℕ ↦ convexEnvelope W r + 1 / ((k : ℝ) + 1)) atTop
      (𝓝 (convexEnvelope W r)) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by simp
    simpa using (tendsto_const_nhds (x := convexEnvelope W r)).add hinv
  exact le_antisymm (le_of_tendsto_of_tendsto' hW_lim hrhs fun k ↦
    (le_add_of_nonneg_left (mul_nonneg (ha_mem k).1 (hW_nn _))).trans (hval k).le)
    (convexEnvelope_le hW_nn r)

/-- Attainment of `convexEnvelope W r` as a two-point convex combination under `p`-growth. -/
theorem exists_two_point_convexEnvelope {W : ℝ → ℝ} {p c C : ℝ}
    (hW : IsPGrowthStoredEnergy W p c C) (r : ℝ) :
    ∃ θ ∈ Icc (0 : ℝ) 1, ∃ r₁ r₂ : ℝ,
      θ * r₁ + (1 - θ) * r₂ = r ∧ θ * W r₁ + (1 - θ) * W r₂ = convexEnvelope W r := by
  obtain ⟨hW_cont, hp, hc, hC, -, hW_nn, hW_gr⟩ := (isPGrowthStoredEnergy_iff _ _ _ _).mp hW
  choose θSeq hθ_mem r₁Seq r₂Seq hr_eq hy_lt using fun n : ℕ ↦
    exists_two_point_convexEnvelope_lt W r (by positivity : 0 < 1 / ((n : ℝ) + 1))
  obtain ⟨θ₀, hθ₀_mem, φ, hφ, hθ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n ↦ hθ_mem n)
  have hsub_lt (k : ℕ) : θSeq (φ k) * W (r₁Seq (φ k)) +
      (1 - θSeq (φ k)) * W (r₂Seq (φ k)) < convexEnvelope W r + 1 / ((k : ℝ) + 1) :=
    (hy_lt (φ k)).trans_le (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1)))
  rcases hθ₀_mem.1.eq_or_lt with hθ0 | hθ_pos
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, r, by ring, by
      simpa using wr_eq_convexEnvelope_of_coeff_tendsto_zero (r := r) hW (θSeq ∘ φ)
        (r₁Seq ∘ φ) (r₂Seq ∘ φ) (fun k ↦ hθ_mem (φ k)) (hθ0 ▸ hθ_lim)
        (fun k ↦ hr_eq (φ k)) hsub_lt⟩
  rcases hθ₀_mem.2.eq_or_lt with hθ1 | hθ_lt1
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, r, by ring, by
      simpa using wr_eq_convexEnvelope_of_coeff_tendsto_zero (r := r) hW
        (fun k ↦ 1 - θSeq (φ k)) (r₂Seq ∘ φ) (r₁Seq ∘ φ)
        (fun k ↦ ⟨sub_nonneg.mpr (hθ_mem (φ k)).2, sub_le_self 1 (hθ_mem (φ k)).1⟩)
        (by simpa [hθ1] using (tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim)
        (fun k ↦ by dsimp only [Function.comp_apply]; linarith [hr_eq (φ k)])
        (fun k ↦ by dsimp only [Function.comp_apply]; linarith [hsub_lt k])⟩
  let M : ℝ := convexEnvelope W r + 1
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hy_le (k : ℕ) : θSeq (φ k) * W (r₁Seq (φ k)) + (1 - θSeq (φ k)) * W (r₂Seq (φ k)) ≤ M :=
    (hsub_lt k).le.trans (add_le_add le_rfl (div_le_self zero_le_one (by linarith)))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((hθ_lim.eventually (le_mem_nhds (half_lt_self hθ_pos))).and
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim).eventually
        (le_mem_nhds (half_lt_self (sub_pos.mpr hθ_lt1)))))
  have hbd_seq (s aSeq cSeq : ℕ → ℝ) (θ_lim : ℝ) (hθp : 0 < θ_lim)
      (ha : ∀ k, aSeq k ∈ Icc (0 : ℝ) 1) (ha_lo : ∀ k, θ_lim / 2 ≤ aSeq (k + K₀))
      (hle : ∀ k, aSeq k * W (s k) + (1 - aSeq k) * W (cSeq k) ≤ M) (k : ℕ) :
      |s (k + K₀)| ≤ (((M + C) / c) / (θ_lim / 2)) ^ (1 / p) := by
    have hpow : θ_lim / 2 * |s (k + K₀)| ^ p ≤ (M + C) / c := by
      have h1 := mul_le_mul_of_nonneg_left (hW_gr (s (k + K₀))).1 (ha (k + K₀)).1
      have h2 : aSeq (k + K₀) * W (s (k + K₀)) ≤ M := (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr (ha (k + K₀)).2) (hW_nn _))).trans (hle (k + K₀))
      have h4 : aSeq (k + K₀) * C ≤ C := mul_le_of_le_one_left hC.le (ha (k + K₀)).2
      have h5 : θ_lim / 2 * |s (k + K₀)| ^ p ≤ aSeq (k + K₀) * |s (k + K₀)| ^ p :=
        mul_le_mul_of_nonneg_right (ha_lo k) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [le_div_iff₀ hc]; nlinarith
    have h2 : |s (k + K₀)| ^ p ≤ ((M + C) / c) / (θ_lim / 2) :=
      (le_div_iff₀ (half_pos hθp)).mpr (by linarith)
    calc |s (k + K₀)| = (|s (k + K₀)| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h2 (one_div_pos.mpr hp0).le
  have hbd₁ := hbd_seq (r₁Seq ∘ φ) (θSeq ∘ φ) (r₂Seq ∘ φ) θ₀ hθ_pos (fun j ↦ hθ_mem (φ j))
    (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1) hy_le
  have hbd₂ := hbd_seq (r₂Seq ∘ φ) (fun j ↦ 1 - θSeq (φ j)) (r₁Seq ∘ φ) (1 - θ₀)
    (sub_pos.mpr hθ_lt1) (fun j ↦ ⟨sub_nonneg.mpr (hθ_mem (φ j)).2,
      sub_le_self 1 (hθ_mem (φ j)).1⟩)
    (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2)
    fun j ↦ by simpa [sub_sub_cancel, add_comm] using hy_le j
  obtain ⟨R₁, -, ψ₁, hψ₁, hR₁_lim⟩ :=
    (isCompact_Icc (a := -(((M + C) / c) / (θ₀ / 2)) ^ (1 / p))
      (b := (((M + C) / c) / (θ₀ / 2)) ^ (1 / p))).tendsto_subseq fun k ↦ abs_le.mp (hbd₁ k)
  obtain ⟨R₂, -, ψ₂, hψ₂, hR₂_lim⟩ :=
    (isCompact_Icc (a := -(((M + C) / c) / ((1 - θ₀) / 2)) ^ (1 / p))
      (b := (((M + C) / c) / ((1 - θ₀) / 2)) ^ (1 / p))).tendsto_subseq
      fun k ↦ abs_le.mp (hbd₂ (ψ₁ k))
  let idx : ℕ → ℕ := fun m ↦ φ (ψ₁ (ψ₂ m) + K₀)
  have hidx_sub : StrictMono fun m ↦ ψ₁ (ψ₂ m) + K₀ :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.add_lt_add_right (hψ₁ (hψ₂ (Nat.lt_succ_self m))) K₀
  have hθ_sub : Tendsto (fun m ↦ θSeq (idx m)) atTop (𝓝 θ₀) := hθ_lim.comp hidx_sub.tendsto_atTop
  have hr₁_sub : Tendsto (fun m ↦ r₁Seq (idx m)) atTop (𝓝 R₁) := hR₁_lim.comp hψ₂.tendsto_atTop
  have hr_eq' : θ₀ * R₁ + (1 - θ₀) * R₂ = r := tendsto_nhds_unique
    ((hθ_sub.mul hr₁_sub).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_sub).mul hR₂_lim))
    ((tendsto_const_nhds (x := r)).congr fun m ↦ (hr_eq (idx m)).symm)
  have hval_lim : Tendsto (fun m ↦ θSeq (idx m) * W (r₁Seq (idx m)) +
      (1 - θSeq (idx m)) * W (r₂Seq (idx m))) atTop (𝓝 (θ₀ * W R₁ + (1 - θ₀) * W R₂)) :=
    (hθ_sub.mul ((hW_cont.tendsto R₁).comp hr₁_sub)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_sub).mul ((hW_cont.tendsto R₂).comp hR₂_lim))
  have hlim_rhs : Tendsto (fun m : ℕ ↦ convexEnvelope W r + 1 / ((idx m : ℝ) + 1)) atTop
      (𝓝 (convexEnvelope W r)) := by
    have hinv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by simp
    have hinv := hinv_nat.comp (hφ.comp hidx_sub).tendsto_atTop
    simpa using (tendsto_const_nhds (x := convexEnvelope W r)).add hinv
  refine ⟨θ₀, hθ₀_mem, R₁, R₂, hr_eq', le_antisymm
    (le_of_tendsto_of_tendsto' hval_lim hlim_rhs fun m ↦ (hy_lt (idx m)).le) ?_⟩
  rw [convexEnvelope_def]
  exact csInf_le (bddBelow_convexEnvelope_set_of_nonneg hW_nn r)
    ⟨θ₀, hθ₀_mem, R₁, R₂, hr_eq', rfl⟩

/-- Uniformly bounded two-point attainment of `convexEnvelope W d` for `d ∈ [-R, R]` under
`IsPGrowthStoredEnergy W p c C`. -/
theorem exists_two_point_convexEnvelope_bdd {W : ℝ → ℝ} {p c C R : ℝ}
    (hW : IsPGrowthStoredEnergy W p c C) (hR : 0 ≤ R) :
    ∃ M_R : ℝ, 0 ≤ M_R ∧ ∀ d ∈ Icc (-R) R, ∃ θ ∈ Icc (0 : ℝ) 1, ∃ r₁ r₂ : ℝ,
      |r₁| ≤ M_R ∧ |r₂| ≤ M_R ∧ θ * r₁ + (1 - θ) * r₂ = d ∧
        θ * W r₁ + (1 - θ) * W r₂ = convexEnvelope W d := by
  obtain ⟨-, hp, hc, hC, -, hW_nn, hW_gr⟩ := (isPGrowthStoredEnergy_iff _ _ _ _).mp hW
  let M₁ : ℝ := C * (R + 1) ^ p + C
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hW_env_bdd : ∀ y ∈ Icc (-(R + 1)) (R + 1), convexEnvelope W y ≤ M₁ := fun y hy ↦
    (convexEnvelope_growth hW y).2.trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg y) (abs_le.mpr hy) (zero_le_one.trans hp.le)) hC.le) le_rfl)
  let K_bd : ℝ := ((C + M₁ * (1 + R) + M₁) / c) ^ (1 / (p - 1))
  let M_R : ℝ := max (R + 1) (max 1 K_bd)
  have hMR_nn : 0 ≤ M_R := (by linarith : 0 ≤ R + 1).trans (le_max_left _ _)
  have hpoly_le : ∀ x : ℝ, c * |x| ^ p - C ≤ M₁ + M₁ * (|x| + R) → |x| ≤ M_R := fun x hx ↦ by
    rcases le_or_gt |x| 1 with hx1 | hx1
    · exact (hx1.trans (le_max_left 1 K_bd)).trans (le_max_right _ _)
    · have hx_pos : 0 < |x| := zero_lt_one.trans hx1
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have hxp : |x| ^ p = |x| ^ (p - 1) * |x| := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      have hmul : c * |x| ^ (p - 1) * |x| ≤ (C + M₁ * (1 + R) + M₁) * |x| := by
        have h1 : C + M₁ * R + M₁ ≤ (C + M₁ * R + M₁) * |x| :=
          le_mul_of_one_le_right (by positivity) hx1.le
        nlinarith [hx, hxp]
      have hpow : |x| ^ (p - 1) ≤ (C + M₁ * (1 + R) + M₁) / c :=
        (le_div_iff₀ hc).mpr (le_of_mul_le_mul_right (by linarith) hx_pos)
      calc |x| = (|x| ^ (p - 1)) ^ (1 / (p - 1)) := by
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp1.ne', Real.rpow_one]
        _ ≤ K_bd := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hpow
            (one_div_pos.mpr hp1).le
        _ ≤ M_R := (le_max_right 1 K_bd).trans (le_max_right _ _)
  refine ⟨M_R, hMR_nn, fun d hd ↦ ?_⟩
  obtain ⟨θ, hθ, r₁, r₂, hr_eq, hval_eq⟩ := exists_two_point_convexEnvelope hW d
  have hd_MR : |d| ≤ M_R := (abs_le.mpr hd).trans (by linarith [le_max_left (R + 1) (max 1 K_bd)])
  rcases hθ.1.eq_or_lt with h0 | hθ_pos
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, d, by simpa using hMR_nn, hd_MR, by ring,
      by rw [← h0, show r₂ = d by rw [← h0] at hr_eq; linarith] at hval_eq; simpa using hval_eq⟩
  rcases hθ.2.eq_or_lt with h1 | hθ_lt1
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, d, 0, hd_MR, by simpa using hMR_nn, by ring,
      by rw [h1, show r₁ = d by rw [h1] at hr_eq; linarith] at hval_eq; simpa using hval_eq⟩
  rcases eq_or_ne r₁ r₂ with rfl | hne
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, d, 0, hd_MR, by simpa using hMR_nn, by ring,
      by rw [show r₁ = d by linarith] at hval_eq; linarith⟩
  suffices hord : ∀ (θ' r₁' r₂' : ℝ), θ' ∈ Ioo 0 1 → r₁' < r₂' → θ' * r₁' + (1 - θ') * r₂' = d →
      θ' * W r₁' + (1 - θ') * W r₂' = convexEnvelope W d → |r₁'| ≤ M_R ∧ |r₂'| ≤ M_R by
    rcases hne.lt_or_gt with hlt | hgt
    · obtain ⟨h1, h2⟩ := hord θ r₁ r₂ ⟨hθ_pos, hθ_lt1⟩ hlt hr_eq hval_eq
      exact ⟨θ, hθ, r₁, r₂, h1, h2, hr_eq, hval_eq⟩
    · obtain ⟨h2, h1⟩ := hord (1 - θ) r₂ r₁ ⟨sub_pos.mpr hθ_lt1, sub_lt_self 1 hθ_pos⟩
        hgt (by linarith) (by linarith)
      exact ⟨θ, hθ, r₁, r₂, h1, h2, hr_eq, hval_eq⟩
  intro θ' r₁' r₂' hθ' hlt hr_eq' hval_eq'
  have hr₁d : r₁' < d := by nlinarith [hθ'.1, hθ'.2]
  have hdr₂ : d < r₂' := by nlinarith [hθ'.1, hθ'.2]
  have hlin : (r₂' - d) * W r₁' + (d - r₁') * W r₂' = (r₂' - r₁') * convexEnvelope W d := by
    linear_combination (W r₁' - W r₂') * hr_eq' + (r₂' - r₁') * hval_eq'
  have hconv := convexOn_convexEnvelope hW_nn
  have hWd : 0 ≤ convexEnvelope W d := convexEnvelope_nonneg hW_nn d
  refine ⟨?_, ?_⟩
  · rcases le_or_gt (d - 1) r₁' with hge | hlt1
    · exact (abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2, hr₁d]⟩).trans (le_max_left _ _)
    · have hden : 0 < r₂' - (d - 1) := by linarith
      have hα1 : 0 ≤ (r₂' - d) / (r₂' - (d - 1)) := div_nonneg (sub_nonneg.mpr hdr₂.le) hden.le
      have hα2 : 0 ≤ 1 - (r₂' - d) / (r₂' - (d - 1)) :=
        sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
      have hc := hconv.2 (mem_univ (d - 1)) (mem_univ r₂') hα1 hα2 (by ring)
      have hcomb : ((r₂' - d) / (r₂' - (d - 1))) * (d - 1) +
          (1 - (r₂' - d) / (r₂' - (d - 1))) * r₂' = d := by field_simp; ring
      simp only [smul_eq_mul, hcomb] at hc
      have hmul := (mul_le_mul_of_nonneg_right hc hden.le).trans
        (mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left (hW_env_bdd (d - 1) ⟨by linarith [hd.1], by linarith [hd.2]⟩)
            hα1) (mul_le_mul_of_nonneg_left (convexEnvelope_le hW_nn r₂') hα2)) hden.le)
      have hden_eq : ((r₂' - d) / (r₂' - (d - 1)) * M₁ +
          (1 - (r₂' - d) / (r₂' - (d - 1))) * W r₂') * (r₂' - (d - 1)) =
          (r₂' - d) * M₁ + W r₂' := by field_simp; ring
      rw [hden_eq] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (sub_nonneg.mpr hr₁d.le)
      have hpos1 : 0 ≤ (r₂' - d) * (d - r₁' - 1) * convexEnvelope W d :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hdr₂.le) (by linarith)) hWd
      have hW_r1 : (r₂' - d) * W r₁' ≤ (r₂' - d) * ((d - r₁') * M₁) := by
        have h_alg : (r₂' - d) * ((d - r₁') * M₁) - (r₂' - d) * W r₁' =
            ((d - r₁') * ((r₂' - d) * M₁ + W r₂') -
              (d - r₁') * (convexEnvelope W d * (r₂' - (d - 1)))) +
            (r₂' - d) * (d - r₁' - 1) * convexEnvelope W d -
            ((r₂' - d) * W r₁' + (d - r₁') * W r₂' - (r₂' - r₁') * convexEnvelope W d) := by
          ring
        linarith [hmul2, hpos1, hlin, h_alg]
      have hW_le : W r₁' ≤ M₁ + M₁ * (|r₁'| + R) := by
        have h1 := le_of_mul_le_mul_left hW_r1 (sub_pos.mpr hdr₂)
        have h2 : d - r₁' ≤ |r₁'| + R := by linarith [hd.2, neg_abs_le r₁']
        nlinarith [mul_le_mul_of_nonneg_right h2 hM₁_nn]
      exact hpoly_le r₁' ((hW_gr r₁').1.trans hW_le)
  · rcases le_or_gt r₂' (d + 1) with hle | hgt1
    · exact (abs_le.mpr ⟨by linarith [hd.1, hdr₂], by linarith [hd.2]⟩).trans (le_max_left _ _)
    · have hden : 0 < d + 1 - r₁' := by linarith
      have hβ1 : 0 ≤ (1 : ℝ) / (d + 1 - r₁') := div_nonneg zero_le_one hden.le
      have hβ2 : 0 ≤ 1 - (1 : ℝ) / (d + 1 - r₁') :=
        sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
      have hc := hconv.2 (mem_univ r₁') (mem_univ (d + 1)) hβ1 hβ2 (by ring)
      have hcomb : ((1 : ℝ) / (d + 1 - r₁')) * r₁' +
          (1 - (1 : ℝ) / (d + 1 - r₁')) * (d + 1) = d := by field_simp; ring
      simp only [smul_eq_mul, hcomb] at hc
      have hmul := (mul_le_mul_of_nonneg_right hc hden.le).trans
        (mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left (convexEnvelope_le hW_nn r₁') hβ1)
          (mul_le_mul_of_nonneg_left (hW_env_bdd (d + 1) ⟨by linarith [hd.1], by linarith [hd.2]⟩)
            hβ2)) hden.le)
      have hden_eq : ((1 : ℝ) / (d + 1 - r₁') * W r₁' +
          (1 - (1 : ℝ) / (d + 1 - r₁')) * M₁) * (d + 1 - r₁') =
          W r₁' + (d - r₁') * M₁ := by field_simp; ring
      rw [hden_eq] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (sub_nonneg.mpr hdr₂.le)
      have hpos1 : 0 ≤ (d - r₁') * (r₂' - d - 1) * convexEnvelope W d :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hr₁d.le) (by linarith)) hWd
      have hW_r2 : (d - r₁') * W r₂' ≤ (d - r₁') * ((r₂' - d) * M₁) := by
        have h_alg : (d - r₁') * ((r₂' - d) * M₁) - (d - r₁') * W r₂' =
            ((r₂' - d) * (W r₁' + (d - r₁') * M₁) -
              (r₂' - d) * (convexEnvelope W d * (d + 1 - r₁'))) +
            (d - r₁') * (r₂' - d - 1) * convexEnvelope W d -
            ((r₂' - d) * W r₁' + (d - r₁') * W r₂' - (r₂' - r₁') * convexEnvelope W d) := by
          ring
        linarith [hmul2, hpos1, hlin, h_alg]
      have hW_le : W r₂' ≤ M₁ + M₁ * (|r₂'| + R) := by
        have h1 := le_of_mul_le_mul_left hW_r2 (sub_pos.mpr hr₁d)
        have h2 : r₂' - d ≤ |r₂'| + R := by linarith [hd.1, le_abs_self r₂']
        nlinarith [mul_le_mul_of_nonneg_right h2 hM₁_nn]
      exact hpoly_le r₂' ((hW_gr r₂').1.trans hW_le)

end Papers.arxiv_2106_06470
