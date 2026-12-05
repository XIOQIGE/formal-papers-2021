module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10537.CharacteristicTriangles

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cross-Time Nesting of Characteristic Triangles

This module formalizes the cross-time nesting properties of characteristic triangles
$\Delta(x, t)$ (`arXiv:2104.10537v1`, Section 2), including point-in-triangle inclusion,
unconditional nesting within the strict initial ($F < G$) and boundary ($G < F$) regimes, global
cross-regime nesting under $G(0, \tau) \le F(0, \tau)$, and an explicit piecewise-constant rational
counterexample to unconditional cross-regime nesting, under standard Lean axioms.

## Main declarations

- `bdryPotential_zero_lt_initPotential_zero_of_u₀_nonneg`: $G(0, \tau) < F(0, \tau)$ when
  $u_0 \ge 0$ on $[0, \infty)$.
- `charTriangle_subset_of_mem_of_init_le`, `charTriangle_subset_of_mem_of_init_lt`,
  `charTriangle_subset_of_mem_of_bdry_lt`, `charTriangle_subset_of_mem_of_bdry_le_init_zero`:
  point-in-triangle monotonicity across time.
- `charTriangle_subset_or_subset_of_init_lt`, `charTriangle_subset_or_subset_of_bdry_lt`:
  unconditional nesting for intersecting characteristic triangles within the strict initial
  ($F < G$) and boundary ($G < F$) regimes.
- `charTriangle_subset_or_subset_of_inter_interior`,
  `charTriangle_subset_or_subset_of_inter_boundary_nontrivial`: global cross-regime nesting under
  $G(0, \tau) \le F(0, \tau)$ on $(0, \max(t_1, t_2)]$.
- `erratum_l4_crossing_counterexample`: explicit piecewise-constant rational counterexample to
  unconditional cross-regime nesting.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Theorem `` (lines 499--504): `bdryPotential_zero_lt_initPotential_zero_of_u₀_nonneg`,
    `charTriangle_subset_of_mem_of_init_le`, `charTriangle_subset_of_mem_of_init_lt`,
    `charTriangle_subset_of_mem_of_bdry_lt`, `charTriangle_subset_of_mem_of_bdry_le_init_zero`,
    `charTriangle_subset_or_subset_of_init_lt`, `charTriangle_subset_or_subset_of_bdry_lt`,
    `charTriangle_subset_or_subset_of_inter_interior`,
    `charTriangle_subset_or_subset_of_inter_boundary_nontrivial`,
    `erratum_l4_crossing_counterexample`.

## Formalization Notes

- In Theorem `` (`IBV_PGD_ArXiv18_04_21.tex`, lines 499--504), cross-time nesting of
  intersecting characteristic triangles can fail when negative initial velocity creates an early
  sticky-boundary phase $F(0, \tau) < G(0, \tau)$ that is later overtaken by boundary influx:
  `erratum_l4_crossing_counterexample` constructs admissible piecewise-constant rational data
  ($\rho_0 \equiv 1$, $u_0(y) = -40 \cdot \mathbf{1}_{y \le 2}$, $\rho_b \equiv 1$,
  $u_b(\eta) = 10$ for $\eta \le 1$ and $1/10$ for $\eta > 1$) for which
  $\Delta(1/100, 11/10)$ and $\Delta(1/5, 3)$ intersect at $(1/100, 11/10) \in (0, \infty)^2$
  while $(2, 0) \in \Delta(1/100, 11/10) \setminus \Delta(1/5, 3)$ and
  $(1/5, 3) \in \Delta(1/5, 3) \setminus \Delta(1/100, 11/10)$. Nesting holds unconditionally
  within the strict initial regime $F < G$, within the boundary regime $G < F$, at equal times,
  and globally across all regimes whenever $G(0, \tau) \le F(0, \tau)$ for all
  $\tau \in (0, \max(t_1, t_2)]$.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2104_10537

/-! ### 1. Point-in-Triangle Inclusion and Global Nesting -/

section Nesting

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

/-- When the initial velocity is nonnegative on $[0, \infty)$, the boundary potential is strictly
below the initial potential along the spatial boundary $x = 0$ for every $\tau > 0$. -/
theorem bdryPotential_zero_lt_initPotential_zero_of_u₀_nonneg
    (hu₀_nonneg : ∀ y ≥ 0, 0 ≤ u₀ y) {τ : ℝ} (hτ : 0 < τ) :
    bdryPotential ρ_b u_b 0 τ < initPotential ρ₀ u₀ 0 τ := by
  have hy := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 τ
  have hF_eq : initPotential ρ₀ u₀ 0 τ = initPotentialFun ρ₀ u₀ (yMin ρ₀ u₀ 0 τ) 0 τ :=
    (initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 τ).symm
  have hF_nonneg : 0 ≤ initPotential ρ₀ u₀ 0 τ := by
    rw [hF_eq, initPotentialFun_apply]
    refine intervalIntegral.integral_nonneg hy fun η hη ↦ mul_nonneg ?_ (hρ₀_pos η hη.1).le
    linarith [mul_nonneg hτ.le (hu₀_nonneg η hη.1), hη.1]
  exact (bdryPotential_zero_space_neg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hτ).trans_le hF_nonneg

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd in
private lemma horiz_pt_mem_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {a b y s : ℝ}
    (ha : (a, s) ∈ S) (hb : (b, s) ∈ S) (hy : y ∈ Set.Icc a b) :
    (y, s) ∈ S := by
  rcases eq_or_lt_of_le (hy.1.trans hy.2) with rfl | hlt
  · obtain rfl : y = a := le_antisymm hy.2 hy.1; exact ha
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hcomb : ((b - y) / (b - a)) • (a, s) + ((y - a) / (b - a)) • (b, s) = (y, s) := by
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      · field_simp [hba.ne']; ring
      · field_simp [hba.ne']; ring
    exact hcomb ▸ hS ha hb (div_nonneg (sub_nonneg.mpr hy.2) hba.le)
      (div_nonneg (sub_nonneg.mpr hy.1) hba.le)
      (by rw [← add_div, sub_add_sub_cancel, div_self hba.ne'])

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd in
private lemma bdry_pt_mem_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {a b τ : ℝ}
    (ha : ((0 : ℝ), a) ∈ S) (hb : ((0 : ℝ), b) ∈ S) (hτ : τ ∈ Set.Icc a b) :
    ((0 : ℝ), τ) ∈ S := by
  rcases eq_or_lt_of_le (hτ.1.trans hτ.2) with rfl | hlt
  · obtain rfl : τ = a := le_antisymm hτ.2 hτ.1; exact ha
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hcomb : ((b - τ) / (b - a)) • ((0 : ℝ), a) + ((τ - a) / (b - a)) • ((0 : ℝ), b) =
        ((0 : ℝ), τ) := by
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
      field_simp [hba.ne']; ring
    exact hcomb ▸ hS ha hb (div_nonneg (sub_nonneg.mpr hτ.2) hba.le)
      (div_nonneg (sub_nonneg.mpr hτ.1) hba.le)
      (by rw [← add_div, sub_add_sub_cancel, div_self hba.ne'])

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd in
private lemma bdry_slice_seg {x₂ t₂ τ t₁ : ℝ} (htgt : τ < t₁) (hlt : t₁ < t₂) :
    (((t₁ - τ) / (t₂ - τ)) * x₂, t₁) ∈ segment ℝ (x₂, t₂) ((0 : ℝ), τ) := by
  have hden : 0 < t₂ - τ := sub_pos.mpr (htgt.trans hlt)
  refine ⟨(t₁ - τ) / (t₂ - τ), 1 - (t₁ - τ) / (t₂ - τ),
    div_nonneg (sub_nonneg.mpr htgt.le) hden.le,
    sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)), add_sub_cancel _ 1, ?_⟩
  ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
  field_simp [hden.ne']; ring

private lemma eq_of_mem_charTriangle_same_time {x₁ x₂ t : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (ht : 0 < t) (hmem : (x₁, t) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t) :
    x₁ = x₂ := by
  by_contra hne
  have hinter : (x₁, t) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₁ t ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t :=
    ⟨self_mem_charTriangle ρ₀ u₀ ρ_b u_b x₁ t, hmem⟩
  have hx₁0 : x₁ = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((subsingleton_and_boundary_of_charTriangle_inter_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hx₁ hlt).2 _
        hinter).resolve_right ht.ne'
    · exact ((subsingleton_and_boundary_of_charTriangle_inter_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hx₂ hgt).2 _
        ⟨hmem, self_mem_charTriangle ρ₀ u₀ ρ_b u_b x₁ t⟩).resolve_right ht.ne'
  subst hx₁0
  have hx₂_pos : 0 < x₂ := hx₂.lt_of_ne hne
  set τU := tauMax ρ_b u_b x₂ t
  have hτlt := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos ht
  have hτmax := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t
  have hτle := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t
  have hymin := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t
  have hymax := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t
  let H : Set (ℝ × ℝ) := {p | x₂ * (t - τU) ≤ (t - τU) * p.1 + x₂ * (t - p.2)}
  have hH_conv : Convex ℝ H := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change x₂ * (t - τU) ≤ (t - τU) * (a * p₁.1 + b * p₂.1) + x₂ * (t - (a * p₁.2 + b * p₂.2))
    have hid : a * ((t - τU) * p₁.1 + x₂ * (t - p₁.2)) + b * ((t - τU) * p₂.1 + x₂ * (t - p₂.2)) =
        (t - τU) * (a * p₁.1 + b * p₂.1) + x₂ * ((a + b) * t - (a * p₁.2 + b * p₂.2)) := by ring
    rw [hab, one_mul] at hid
    nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]
  have hsub : charTriangle ρ₀ u₀ ρ_b u_b x₂ t ⊆ H := by
    rw [charTriangle_def]
    split_ifs with h1 hx0
    · exact absurd hx0 hx₂_pos.ne'
    · refine convexHull_min ?_ hH_conv; rintro p (rfl | rfl | rfl)
      · change x₂ * (t - τU) ≤ _; linarith
      · change x₂ * (t - τU) ≤ _; nlinarith [sub_pos.mpr hτlt]
      · change x₂ * (t - τU) ≤ _; nlinarith [sub_pos.mpr hτlt]
    · refine convexHull_min ?_ hH_conv; rintro p (rfl | rfl | rfl)
      · change x₂ * (t - τU) ≤ _; linarith
      · change x₂ * (t - τU) ≤ _; nlinarith
      · change x₂ * (t - τU) ≤ _; linarith
    · refine convexHull_min ?_ hH_conv; rintro p (rfl | rfl | rfl | rfl)
      · change x₂ * (t - τU) ≤ _; linarith
      · change x₂ * (t - τU) ≤ _; nlinarith [sub_pos.mpr hτlt]
      · change x₂ * (t - τU) ≤ _; linarith
      · change x₂ * (t - τU) ≤ _; nlinarith
  have h0t : x₂ * (t - τU) ≤ (t - τU) * 0 + x₂ * (t - t) := hsub hmem
  nlinarith [mul_pos hx₂_pos (sub_pos.mpr hτlt)]

private lemma charTriangle_subset_of_zero_and_max_mem {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {x₁ t₁ : ℝ} (hx₁ : 0 ≤ x₁) (hapex : (x₁, t₁) ∈ S) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ S)
    (hym : (yMax ρ₀ u₀ x₁ t₁, (0 : ℝ)) ∈ S) (hτm : ((0 : ℝ), tauMax ρ_b u_b x₁ t₁) ∈ S) :
    charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ⊆ S := by
  have hymin_mem : (yMin ρ₀ u₀ x₁ t₁, (0 : ℝ)) ∈ S :=
    horiz_pt_mem_of_convex hS h0 hym
      ⟨yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t₁,
        yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t₁⟩
  have hτmin_mem : ((0 : ℝ), tauMin ρ_b u_b x₁ t₁) ∈ S :=
    bdry_pt_mem_of_convex hS h0 hτm
      ⟨tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t₁,
        tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t₁⟩
  rw [charTriangle_def]
  split_ifs with _ hx0
  · subst hx0; refine convexHull_min ?_ hS; rintro p (rfl | rfl | rfl); exacts [hapex, h0, hym]
  · refine convexHull_min ?_ hS; rintro p (rfl | rfl | rfl); exacts [hapex, hymin_mem, hym]
  · refine convexHull_min ?_ hS; rintro p (rfl | rfl | rfl); exacts [hapex, hτmin_mem, hτm]
  · refine convexHull_min ?_ hS; rintro p (rfl | rfl | rfl | rfl); exacts [hapex, hym, hτm, h0]

private lemma initPotential_lt_along_init_ray {x₂ t₂ y₀ x' t' : ℝ} (hx₂ : 0 ≤ x₂)
    (hy₀ : y₀ ∈ initArgmin ρ₀ u₀ x₂ t₂)
    (hFlt : initPotential ρ₀ u₀ x₂ t₂ < bdryPotential ρ_b u_b x₂ t₂)
    (hseg : (x', t') ∈ segment ℝ (y₀, (0 : ℝ)) (x₂, t₂)) (ht' : 0 < t') (htt : t' < t₂) :
    initPotential ρ₀ u₀ x' t' < bdryPotential ρ_b u_b x' t' := by
  have hy₀0 : 0 ≤ y₀ := (mem_initArgmin_iff.mp hy₀).1
  have hne : (x', t') ≠ (x₂, t₂) := fun h ↦ htt.ne (Prod.ext_iff.mp h).2
  rcases hseg with ⟨a, b, ha, hb, hab, hq⟩
  have hx'_eq : x' = a * y₀ + b * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1.symm
  have ht'_eq : t' = b * t₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2.symm
  have hb_pos : 0 < b := hb.lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at ht'_eq; linarith
  have hx'0 : 0 ≤ x' := by rw [hx'_eq]; positivity
  have hyMin' : yMin ρ₀ u₀ x' t' = y₀ := yMin_eq_along_segment hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hy₀ ⟨a, b, ha, hb, hab, hq⟩ hne
  have hy₀_zero : initPotentialFun ρ₀ u₀ y₀ y₀ 0 ≤ 0 := by
    have hy0_eq := yMin_zero_time (u₀ := u₀) hρ₀_meas hρ₀_pos hρ₀_bdd hy₀0
    have hval := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd y₀ 0
    rw [hy0_eq] at hval
    exact hval.trans_le (initPotential_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd y₀ 0)
  have hF_aff : initPotential ρ₀ u₀ x' t' =
      a * initPotentialFun ρ₀ u₀ y₀ y₀ 0 + b * initPotential ρ₀ u₀ x₂ t₂ := by
    rw [← initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x' t', hyMin',
      ← (mem_initArgmin_iff.mp hy₀).2,
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₀0 x' t',
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₀0 y₀ 0,
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₀0 x₂ t₂, hx'_eq, ht'_eq]
    linarith [congrArg (· * ∫ η in (0 : ℝ)..y₀, η * ρ₀ η) hab]
  obtain ⟨τ', hτ'_def⟩ : ∃ τ', tauMin ρ_b u_b x' t' = τ' := ⟨_, rfl⟩
  have hτ'_mem : τ' ∈ bdryArgmin ρ_b u_b x' t' :=
    hτ'_def ▸ tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx'0 t'
  have hG_aff : bdryPotential ρ_b u_b x' t' =
      a * bdryPotentialFun ρ_b u_b τ' y₀ 0 + b * bdryPotentialFun ρ_b u_b τ' x₂ t₂ := by
    rw [← hτ'_mem.2, bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 x' t',
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 y₀ 0,
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 x₂ t₂, hx'_eq, ht'_eq]
    linarith [congrArg (· * ∫ η in (0 : ℝ)..τ', η * ρ_b η * u_b η ^ 2) hab]
  have hG0 : 0 ≤ bdryPotentialFun ρ_b u_b τ' y₀ 0 := by
    have hle := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₀0 hτ'_mem.1 0
    rwa [bdryPotential_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₀0] at hle
  have hG2 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hτ'_mem.1 t₂
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hy₀_zero, mul_nonneg ha hG0,
    mul_lt_mul_of_pos_left hFlt hb_pos, mul_le_mul_of_nonneg_left hG2 hb]

private lemma bdryPotential_lt_along_bdry_ray {x₂ t₂ τ₀ x' t' : ℝ} (hx₂ : 0 < x₂)
    (hτ₀ : τ₀ ∈ bdryArgmin ρ_b u_b x₂ t₂)
    (hGlt : bdryPotential ρ_b u_b x₂ t₂ < initPotential ρ₀ u₀ x₂ t₂)
    (hbd0 : τ₀ = 0 ∨ bdryPotential ρ_b u_b 0 τ₀ ≤ initPotential ρ₀ u₀ 0 τ₀)
    (hseg : (x', t') ∈ segment ℝ (x₂, t₂) ((0 : ℝ), τ₀)) (hx' : 0 < x') (htt : t' < t₂) :
    bdryPotential ρ_b u_b x' t' < initPotential ρ₀ u₀ x' t' := by
  have hne : (x', t') ≠ (x₂, t₂) := fun h ↦ htt.ne (Prod.ext_iff.mp h).2
  rcases hseg with ⟨a, b, ha, hb, hab, hq⟩
  have hx'_eq : x' = a * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1.symm
  have ht'_eq : t' = a * t₂ + b * τ₀ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2.symm
  have ha_pos : 0 < a := ha.lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at hx'_eq; linarith
  have hτMin' : tauMin ρ_b u_b x' t' = τ₀ := tauMin_eq_along_segment hρb_meas hub_meas hρb_pos
    hub_pos hρb_bdd hub_bdd hx₂.le hτ₀ ⟨a, b, ha, hb, hab, hq⟩ hne
  have hG_aff : bdryPotential ρ_b u_b x' t' =
      a * bdryPotential ρ_b u_b x₂ t₂ + b * bdryPotential ρ_b u_b 0 τ₀ := by
    rw [← bdryPotentialFun_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx'.le t',
      hτMin', ← hτ₀.2,
      bdryPotential_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hτ₀.1,
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ₀.1 x' t',
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ₀.1 x₂ t₂,
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ₀.1 0 τ₀, hx'_eq, ht'_eq]
    linarith [congrArg (· * ∫ η in (0 : ℝ)..τ₀, η * ρ_b η * u_b η ^ 2) hab]
  obtain ⟨y', hy'_def⟩ : ∃ y', yMin ρ₀ u₀ x' t' = y' := ⟨_, rfl⟩
  have hy'0 : 0 ≤ y' := hy'_def ▸ yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x' t'
  have hF_aff : initPotential ρ₀ u₀ x' t' =
      a * initPotentialFun ρ₀ u₀ y' x₂ t₂ + b * initPotentialFun ρ₀ u₀ y' 0 τ₀ := by
    rw [← initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x' t', hy'_def,
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy'0 x' t',
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy'0 x₂ t₂,
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy'0 0 τ₀, hx'_eq, ht'_eq]
    linarith [congrArg (· * ∫ η in (0 : ℝ)..y', η * ρ₀ η) hab]
  have hF2 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy'0 x₂ t₂
  have hF0 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy'0 0 τ₀
  have hGF0 : bdryPotential ρ_b u_b 0 τ₀ ≤ initPotential ρ₀ u₀ 0 τ₀ := by
    rcases hbd0 with rfl | hle
    · rw [bdryPotential_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl,
        initPotential_zero_zero (u₀ := u₀) hρ₀_meas hρ₀_pos hρ₀_bdd]
    · exact hle
  nlinarith [mul_lt_mul_of_pos_left hGlt ha_pos, mul_le_mul_of_nonneg_left hGF0 hb,
    mul_le_mul_of_nonneg_left hF2 ha, mul_le_mul_of_nonneg_left hF0 hb]

/-- Point-in-triangle inclusion when the outer apex $(x_2, t_2)$ satisfies
$F(x_2, t_2) \le G(x_2, t_2)$: for $x_1, x_2 \ge 0$ and $0 < t_1 \le t_2$, if
$(x_1, t_1) \in \Delta(x_2, t_2)$, then $\Delta(x_1, t_1) \subseteq \Delta(x_2, t_2)$. -/
theorem charTriangle_subset_of_mem_of_init_le {x₁ t₁ x₂ t₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (ht₁ : 0 < t₁) (htt : t₁ ≤ t₂)
    (hFG : initPotential ρ₀ u₀ x₂ t₂ ≤ bdryPotential ρ_b u_b x₂ t₂)
    (hmem : (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂) :
    charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ := by
  rcases htt.eq_or_lt with rfl | hlt
  · obtain rfl := eq_of_mem_charTriangle_same_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hx₂ ht₁ hmem
    exact Subset.rfl
  have ht₂ : 0 < t₂ := ht₁.trans hlt
  have hconv₂ := convex_charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂
  set c := t₁ / t₂
  have hc_pos : 0 < c := div_pos ht₁ ht₂
  have hc1 : 0 < 1 - c := sub_pos.mpr ((div_lt_one ht₂).mpr hlt)
  have hct : c * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂.ne'
  set xR := (1 - c) * yMax ρ₀ u₀ x₂ t₂ + c * x₂
  have hxR_seg : (xR, t₁) ∈ segment ℝ (yMax ρ₀ u₀ x₂ t₂, (0 : ℝ)) (x₂, t₂) := by
    refine ⟨1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, ?_⟩
    ext <;> simp [Prod.smul_mk, smul_eq_mul, xR, hct]
  have hymR : yMax ρ₀ u₀ xR t₁ = yMax ρ₀ u₀ x₂ t₂ := yMax_eq_along_segment hρ₀_meas hu₀_meas
    hρ₀_pos hρ₀_bdd hu₀_bdd (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂)
    hxR_seg (fun h ↦ hlt.ne (Prod.ext_iff.mp h).2)
  have hymax₂ := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂
  have hymax₁ := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t₁
  rcases hFG.lt_or_eq with hFlt | hFeq
  · rcases hx₂.eq_or_lt with rfl | hx₂_pos
    · have hΔ₂ := charTriangle_zero_of_init_lt hFlt
      obtain ⟨y₀, hy₀, u, v, _, _, huv, hq⟩ := (mem_charTriangle_zero_of_init_lt_iff hρ₀_meas
        hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hFlt).mp hmem
      have hv_eq : v = c := mul_right_cancel₀ ht₂.ne' (by
        simpa [Prod.smul_mk, smul_eq_mul, hct] using (Prod.ext_iff.mp hq).2)
      have hx₁_eq : x₁ = (1 - c) * y₀ := by
        have hu_eq : u = 1 - c := by linarith
        simpa [Prod.smul_mk, smul_eq_mul, hu_eq, hv_eq] using (Prod.ext_iff.mp hq).1.symm
      have hx₁_le : x₁ ≤ xR := by dsimp [xR]; nlinarith [hy₀.2]
      have hym_le : yMax ρ₀ u₀ x₁ t₁ ≤ yMax ρ₀ u₀ 0 t₂ :=
        (monotone_yMax_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t₁ hx₁_le).trans_eq hymR
      have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b 0 t₂ :=
        hΔ₂ ▸ subset_convexHull ℝ _ (by simp)
      exact charTriangle_subset_of_zero_and_max_mem hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hconv₂ hx₁ hmem h0_mem
        (horiz_pt_mem_of_convex hconv₂ h0_mem (hΔ₂ ▸ subset_convexHull ℝ _ (by simp))
          ⟨hymax₁, hym_le⟩)
        (bdry_pt_mem_of_convex hconv₂ h0_mem (self_mem_charTriangle ρ₀ u₀ ρ_b u_b 0 t₂)
          ⟨tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t₁,
            (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁.le).trans
              hlt.le⟩)
    · have hΔ₂ := charTriangle_of_init_lt_pos hx₂_pos.ne' hFlt
      obtain ⟨y₀, hy₀, u, v, _, _, huv, hq⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas
        hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx₂_pos.ne' hFlt).mp hmem
      have hv_eq : v = c := mul_right_cancel₀ ht₂.ne' (by
        simpa [Prod.smul_mk, smul_eq_mul, hct] using (Prod.ext_iff.mp hq).2)
      have hx₁_eq : x₁ = (1 - c) * y₀ + c * x₂ := by
        have hu_eq : u = 1 - c := by linarith
        simpa [Prod.smul_mk, smul_eq_mul, hu_eq, hv_eq] using (Prod.ext_iff.mp hq).1.symm
      set xL := (1 - c) * yMin ρ₀ u₀ x₂ t₂ + c * x₂
      have hxL_le : xL ≤ x₁ := by dsimp [xL]; linarith [mul_le_mul_of_nonneg_left hy₀.1 hc1.le]
      have hx₁_le : x₁ ≤ xR := by dsimp [xR]; linarith [mul_le_mul_of_nonneg_left hy₀.2 hc1.le]
      have hymin₂ := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂
      have hxL_pos : 0 < xL := by dsimp [xL]; nlinarith [mul_pos hc_pos hx₂_pos]
      have hx₁_pos : 0 < x₁ := hxL_pos.trans_le hxL_le
      have hxL_seg : (xL, t₁) ∈ segment ℝ (yMin ρ₀ u₀ x₂ t₂, (0 : ℝ)) (x₂, t₂) := by
        refine ⟨1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, ?_⟩
        ext <;> simp [Prod.smul_mk, smul_eq_mul, xL, hct]
      have hymL : yMin ρ₀ u₀ xL t₁ = yMin ρ₀ u₀ x₂ t₂ := yMin_eq_along_segment hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd
        (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂)
        hxL_seg (fun h ↦ hlt.ne (Prod.ext_iff.mp h).2)
      have hymin_ge : yMin ρ₀ u₀ x₂ t₂ ≤ yMin ρ₀ u₀ x₁ t₁ :=
        hymL.symm.trans_le
          (monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t₁ hxL_le)
      have hymax_le : yMax ρ₀ u₀ x₁ t₁ ≤ yMax ρ₀ u₀ x₂ t₂ :=
        (monotone_yMax_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t₁ hx₁_le).trans_eq hymR
      have hFL_lt := initPotential_lt_along_init_ray hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂
        (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂)
        hFlt hxL_seg ht₁ hlt
      have hF₁_lt : initPotential ρ₀ u₀ x₁ t₁ < bdryPotential ρ_b u_b x₁ t₁ :=
        ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t₁
          hxL_le).trans_lt hFL_lt).trans_le
          (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₁
            hxL_pos.le hx₁ hxL_le)
      have hymin₂_mem : (yMin ρ₀ u₀ x₂ t₂, (0 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ :=
        hΔ₂ ▸ subset_convexHull ℝ _ (by simp)
      have hymax₂_mem : (yMax ρ₀ u₀ x₂ t₂, (0 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ :=
        hΔ₂ ▸ subset_convexHull ℝ _ (by simp)
      have hyle₁ := yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t₁
      rw [charTriangle_of_init_lt_pos hx₁_pos.ne' hF₁_lt]
      refine convexHull_min ?_ hconv₂; rintro p (rfl | rfl | rfl)
      · exact hmem
      · exact horiz_pt_mem_of_convex hconv₂ hymin₂_mem hymax₂_mem ⟨hymin_ge, hyle₁.trans hymax_le⟩
      · exact horiz_pt_mem_of_convex hconv₂ hymin₂_mem hymax₂_mem ⟨hymin_ge.trans hyle₁, hymax_le⟩
  · have hΔ₂ := charTriangle_of_eq hFeq
    set τM := tauMax ρ_b u_b x₂ t₂
    have hτmax₂ := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂
    have hτle_t₂ := tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ ht₂.le
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ :=
      hΔ₂ ▸ subset_convexHull ℝ _ (by simp)
    have hmem_u := (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ ht₂ hFeq).mp hmem
    have hslice : x₁ ≤ xR ∧ x₂ * (t₁ - τM) ≤ (t₂ - τM) * x₁ := by
      rcases hmem_u with ⟨y₀, hy₀, u, v, _, _, huv, hq⟩ | ⟨τ₀, hτ₀, u, v, hu, hv, huv, hq⟩
      · have hv_eq : v = c := mul_right_cancel₀ ht₂.ne' (by
          simpa [Prod.smul_mk, smul_eq_mul, hct] using (Prod.ext_iff.mp hq).2)
        have hx₁_eq : x₁ = (1 - c) * y₀ + c * x₂ := by
          have hu_eq : u = 1 - c := by linarith
          simpa [Prod.smul_mk, smul_eq_mul, hu_eq, hv_eq] using (Prod.ext_iff.mp hq).1.symm
        refine ⟨by dsimp [xR]; nlinarith [hy₀.2], ?_⟩
        have hcx : c * x₂ ≤ x₁ := by nlinarith [hy₀.1]
        have h1 : x₂ * (t₁ - τM) ≤ (t₂ - τM) * (c * x₂) := by
          have : (t₂ - τM) * (c * x₂) - x₂ * (t₁ - τM) = x₂ * τM * (1 - c) := by
            calc (t₂ - τM) * (c * x₂) - x₂ * (t₁ - τM)
              _ = x₂ * (c * t₂ - t₁) + x₂ * τM * (1 - c) := by ring
              _ = x₂ * τM * (1 - c) := by rw [hct, sub_self, mul_zero, zero_add]
          nlinarith [mul_nonneg (mul_nonneg hx₂ hτmax₂) hc1.le]
        nlinarith [sub_nonneg.mpr hτle_t₂]
      · have hx₁_eq : x₁ = u * x₂ := by
          simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1.symm
        have ht₁_eq : t₁ = u * t₂ + v * τ₀ := by
          simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2.symm
        have huc : u ≤ c := (le_div_iff₀ ht₂).mpr (by nlinarith [hτ₀.1])
        refine ⟨by dsimp [xR]; nlinarith [mul_le_mul_of_nonneg_right huc hx₂,
          mul_nonneg hc1.le hymax₂], ?_⟩
        rw [hx₁_eq, ht₁_eq]
        have hid : (t₂ - τM) * (u * x₂) - x₂ * (u * t₂ + v * τ₀ - τM) =
            x₂ * ((1 - u) * τM - v * τ₀) := by ring
        have hv' : v = 1 - u := by linarith
        have hnn : 0 ≤ x₂ * ((1 - u) * τM - v * τ₀) :=
          mul_nonneg hx₂ (by nlinarith [mul_le_mul_of_nonneg_left hτ₀.2 hv, hv'])
        linarith
    have hymax_le : yMax ρ₀ u₀ x₁ t₁ ≤ yMax ρ₀ u₀ x₂ t₂ :=
      (monotone_yMax_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t₁ hslice.1).trans_eq hymR
    have hτmax_le : tauMax ρ_b u_b x₁ t₁ ≤ τM := by
      rcases le_or_gt t₁ τM with htle | htgt
      · exact (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁.le).trans
          htle
      · have hden : 0 < t₂ - τM := sub_pos.mpr (htgt.trans hlt)
        set xB := ((t₁ - τM) / (t₂ - τM)) * x₂
        have hxB0 : 0 ≤ xB := mul_nonneg (div_nonneg (sub_nonneg.mpr htgt.le) hden.le) hx₂
        have hxB_le : xB ≤ x₁ := by
          dsimp [xB]; rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith [hslice.2]
        have hτmB : tauMax ρ_b u_b xB t₁ = τM := tauMax_eq_along_segment hρb_meas hub_meas
          hρb_pos hub_pos hρb_bdd hub_bdd hx₂
          (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂)
          (bdry_slice_seg htgt hlt) (fun h ↦ hlt.ne (Prod.ext_iff.mp h).2)
        exact (antitoneOn_tauMax_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₁
          hxB0 hx₁ hxB_le).trans_eq hτmB
    exact charTriangle_subset_of_zero_and_max_mem hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hconv₂ hx₁ hmem h0_mem
      (horiz_pt_mem_of_convex hconv₂ h0_mem (hΔ₂ ▸ subset_convexHull ℝ _ (by simp))
        ⟨hymax₁, hymax_le⟩)
      (bdry_pt_mem_of_convex hconv₂ h0_mem (hΔ₂ ▸ subset_convexHull ℝ _ (by simp [τM]))
        ⟨tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t₁, hτmax_le⟩)

/-- Point-in-triangle inclusion when the outer apex $(x_2, t_2)$ lies in the strict initial regime
$F(x_2, t_2) < G(x_2, t_2)$. -/
theorem charTriangle_subset_of_mem_of_init_lt {x₁ t₁ x₂ t₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (ht₁ : 0 < t₁) (htt : t₁ ≤ t₂)
    (hFG : initPotential ρ₀ u₀ x₂ t₂ < bdryPotential ρ_b u_b x₂ t₂)
    (hmem : (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂) :
    charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ :=
  charTriangle_subset_of_mem_of_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hx₂ ht₁ htt hFG.le hmem

/-- Point-in-triangle inclusion within the boundary regime $G < F$: if $x_1, x_2 \ge 0$,
$0 < t_1 \le t_2$, $G(x_1, t_1) < F(x_1, t_1)$, $G(x_2, t_2) < F(x_2, t_2)$, and
$(x_1, t_1) \in \Delta(x_2, t_2)$, then $\Delta(x_1, t_1) \subseteq \Delta(x_2, t_2)$. -/
theorem charTriangle_subset_of_mem_of_bdry_lt {x₁ t₁ x₂ t₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (ht₁ : 0 < t₁) (htt : t₁ ≤ t₂)
    (hG₁ : bdryPotential ρ_b u_b x₁ t₁ < initPotential ρ₀ u₀ x₁ t₁)
    (hG₂ : bdryPotential ρ_b u_b x₂ t₂ < initPotential ρ₀ u₀ x₂ t₂)
    (hmem : (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂) :
    charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ := by
  rcases htt.eq_or_lt with rfl | hlt
  · obtain rfl := eq_of_mem_charTriangle_same_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hx₂ ht₁ hmem
    exact Subset.rfl
  have ht₂ : 0 < t₂ := ht₁.trans hlt
  have hx₂_pos : 0 < x₂ := hx₂.lt_of_ne' fun h0 ↦ by
    subst h0
    rw [charTriangle_zero_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₂.le
      hG₂, Set.mem_singleton_iff] at hmem
    exact hlt.ne (Prod.ext_iff.mp hmem).2
  have hΔ₂ := charTriangle_of_bdry_lt hG₂
  have hτle₂ := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂
  have hτlt₂ := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos ht₂
  obtain ⟨τ₀, hτ₀, u, v, hu, hv, huv, hq⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hG₂).mp hmem
  have hx₁_eq : x₁ = u * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1.symm
  have ht₁_eq : t₁ = u * t₂ + v * τ₀ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2.symm
  set τL := tauMin ρ_b u_b x₂ t₂
  set τU := tauMax ρ_b u_b x₂ t₂
  have hτLt : τL < t₂ := hτle₂.trans_lt hτlt₂
  have ht₁_ge : τL ≤ t₁ := by
    have h1 := mul_le_mul_of_nonneg_left hτLt.le hu
    have h2 := mul_le_mul_of_nonneg_left hτ₀.1 hv
    nlinarith
  have hτmin_ge : τL ≤ tauMin ρ_b u_b x₁ t₁ := by
    rcases ht₁_ge.eq_or_lt with hteq | htgt
    · have hu0 : u = 0 := le_antisymm (le_of_not_gt fun hupos ↦ by
        nlinarith [mul_lt_mul_of_pos_left hτLt hupos, mul_le_mul_of_nonneg_left hτ₀.1 hv]) hu
      have hx₁0 : x₁ = 0 := by rw [hx₁_eq, hu0, zero_mul]
      rw [hx₁0, ← hteq,
        tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hteq ▸ ht₁.le)]
    · have hden : 0 < t₂ - τL := sub_pos.mpr hτLt
      set xR := ((t₁ - τL) / (t₂ - τL)) * x₂
      have hxR0 : 0 ≤ xR := mul_nonneg (div_nonneg (sub_nonneg.mpr htgt.le) hden.le) hx₂
      have hu_le : u ≤ (t₁ - τL) / (t₂ - τL) := (le_div_iff₀ hden).mpr (by
        have hv' : v = 1 - u := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hτ₀.1 hv, hv' ▸ ht₁_eq])
      have hx₁_le : x₁ ≤ xR := hx₁_eq ▸ mul_le_mul_of_nonneg_right hu_le hx₂
      have hτR : tauMin ρ_b u_b xR t₁ = τL := tauMin_eq_along_segment hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd hx₂
        (tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂)
        (bdry_slice_seg htgt hlt) (fun h ↦ hlt.ne (Prod.ext_iff.mp h).2)
      exact hτR.symm.trans_le
        (antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₁
          hx₁ hxR0 hx₁_le)
  have hτmax_le : tauMax ρ_b u_b x₁ t₁ ≤ τU := by
    rcases le_or_gt t₁ τU with htle | htgt
    · exact (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁.le).trans htle
    · have hden : 0 < t₂ - τU := sub_pos.mpr hτlt₂
      set xL := ((t₁ - τU) / (t₂ - τU)) * x₂
      have hxL0 : 0 ≤ xL := mul_nonneg (div_nonneg (sub_nonneg.mpr htgt.le) hden.le) hx₂
      have hu_ge : (t₁ - τU) / (t₂ - τU) ≤ u := (div_le_iff₀ hden).mpr (by
        have hv' : v = 1 - u := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hτ₀.2 hv, hv' ▸ ht₁_eq])
      have hxL_le : xL ≤ x₁ := hx₁_eq ▸ mul_le_mul_of_nonneg_right hu_ge hx₂
      have hτL_eq : tauMax ρ_b u_b xL t₁ = τU := tauMax_eq_along_segment hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd hx₂
        (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂)
        (bdry_slice_seg htgt hlt) (fun h ↦ hlt.ne (Prod.ext_iff.mp h).2)
      exact (antitoneOn_tauMax_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₁
        hxL0 hx₁ hxL_le).trans_eq hτL_eq
  have hconv₂ := convex_charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂
  have hτL_mem : ((0 : ℝ), τL) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ :=
    hΔ₂ ▸ subset_convexHull ℝ _ (by simp [τL])
  have hτU_mem : ((0 : ℝ), τU) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ :=
    hΔ₂ ▸ subset_convexHull ℝ _ (by simp [τU])
  have hτle₁ := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t₁
  rw [charTriangle_of_bdry_lt hG₁]
  refine convexHull_min ?_ hconv₂; rintro p (rfl | rfl | rfl)
  · exact hmem
  · exact bdry_pt_mem_of_convex hconv₂ hτL_mem hτU_mem ⟨hτmin_ge, hτle₁.trans hτmax_le⟩
  · exact bdry_pt_mem_of_convex hconv₂ hτL_mem hτU_mem ⟨hτmin_ge.trans hτle₁, hτmax_le⟩

/-- Global point-in-triangle inclusion for interior spatial apices $x_1 > 0$: if $x_2 \ge 0$,
$0 < t_1 \le t_2$, $G(0, \tau) \le F(0, \tau)$ for every $\tau \in (0, t_2]$, and
$(x_1, t_1) \in \Delta(x_2, t_2)$, then $\Delta(x_1, t_1) \subseteq \Delta(x_2, t_2)$. -/
theorem charTriangle_subset_of_mem_of_bdry_le_init_zero {x₁ t₁ x₂ t₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₂ : 0 ≤ x₂) (ht₁ : 0 < t₁) (htt : t₁ ≤ t₂)
    (hbd0 : ∀ τ ∈ Set.Ioc 0 t₂, bdryPotential ρ_b u_b 0 τ ≤ initPotential ρ₀ u₀ 0 τ)
    (hmem : (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂) :
    charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ := by
  rcases htt.eq_or_lt with rfl | hlt
  · obtain rfl := eq_of_mem_charTriangle_same_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁.le hx₂ ht₁ hmem
    exact Subset.rfl
  rcases le_or_gt (initPotential ρ₀ u₀ x₂ t₂) (bdryPotential ρ_b u_b x₂ t₂) with hFG | hG₂
  · exact charTriangle_subset_of_mem_of_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁.le hx₂ ht₁ hlt.le hFG hmem
  · have ht₂ : 0 < t₂ := ht₁.trans hlt
    have hx₂_pos : 0 < x₂ := hx₂.lt_of_ne' fun h0 ↦ by
      subst h0
      rw [charTriangle_zero_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₂.le
        hG₂, Set.mem_singleton_iff] at hmem
      exact hx₁.ne' (Prod.ext_iff.mp hmem).1
    have hτle₂ := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂
    have hτlt₂ := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos ht₂
    obtain ⟨τ₀, hτ₀, u, v, hu, hv, huv, hq⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hG₂).mp hmem
    have hx₁_eq : x₁ = u * x₂ := by
      simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1.symm
    have ht₁_eq : t₁ = u * t₂ + v * τ₀ := by
      simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2.symm
    have hu_pos : 0 < u := hu.lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at hx₁_eq; linarith
    set τL := tauMin ρ_b u_b x₂ t₂
    have hτL_mem := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂
    have hτLt : τL < t₂ := hτle₂.trans_lt hτlt₂
    have htgt : τL < t₁ := by
      nlinarith [mul_lt_mul_of_pos_left hτLt hu_pos, mul_le_mul_of_nonneg_left hτ₀.1 hv]
    have hden : 0 < t₂ - τL := sub_pos.mpr hτLt
    set xR := ((t₁ - τL) / (t₂ - τL)) * x₂
    have hxR_pos : 0 < xR := mul_pos (div_pos (sub_pos.mpr htgt) hden) hx₂_pos
    have hu_le : u ≤ (t₁ - τL) / (t₂ - τL) := (le_div_iff₀ hden).mpr (by
      have hv' : v = 1 - u := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hτ₀.1 hv, hv' ▸ ht₁_eq])
    have hx₁_le : x₁ ≤ xR := hx₁_eq ▸ mul_le_mul_of_nonneg_right hu_le hx₂
    have hbd_τL : τL = 0 ∨ bdryPotential ρ_b u_b 0 τL ≤ initPotential ρ₀ u₀ 0 τL :=
      hτL_mem.1.eq_or_lt.imp Eq.symm fun hpos ↦ hbd0 τL ⟨hpos, hτLt.le⟩
    have hGR_lt := bdryPotential_lt_along_bdry_ray hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos hτL_mem hG₂ hbd_τL
      (bdry_slice_seg htgt hlt) hxR_pos hlt
    have hG₁_lt : bdryPotential ρ_b u_b x₁ t₁ < initPotential ρ₀ u₀ x₁ t₁ :=
      ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₁
        hx₁.le hxR_pos.le hx₁_le).trans_lt hGR_lt).trans_le
        (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t₁ hx₁_le)
    exact charTriangle_subset_of_mem_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁.le hx₂ ht₁ hlt.le hG₁_lt hG₂ hmem

/-- Unconditional nesting within the strict initial regime $F < G$: if $x_1, x_2 \ge 0$,
$t_1, t_2 > 0$, $F(x_1, t_1) < G(x_1, t_1)$, $F(x_2, t_2) < G(x_2, t_2)$, and
$\Delta(x_1, t_1)$ meets $\Delta(x_2, t_2)$ in $(0, \infty)^2$, then one characteristic triangle is
contained in the other. -/
theorem charTriangle_subset_or_subset_of_init_lt {x₁ t₁ x₂ t₂ : ℝ} (hx₁ : 0 ≤ x₁) (ht₁ : 0 < t₁)
    (hx₂ : 0 ≤ x₂) (ht₂ : 0 < t₂)
    (hF₁ : initPotential ρ₀ u₀ x₁ t₁ < bdryPotential ρ_b u_b x₁ t₁)
    (hF₂ : initPotential ρ₀ u₀ x₂ t₂ < bdryPotential ρ_b u_b x₂ t₂)
    (hinter : (charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ∩
      (Set.Ioi 0 ×ˢ Set.Ioi 0)).Nonempty) :
    charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ∨
      charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ := by
  have haux : ∀ {a₁ s₁ a₂ s₂ : ℝ}, 0 ≤ a₁ → 0 < s₁ → 0 ≤ a₂ → 0 < s₂ → s₁ ≤ s₂ →
      initPotential ρ₀ u₀ a₁ s₁ < bdryPotential ρ_b u_b a₁ s₁ →
      initPotential ρ₀ u₀ a₂ s₂ < bdryPotential ρ_b u_b a₂ s₂ →
      (charTriangle ρ₀ u₀ ρ_b u_b a₁ s₁ ∩ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ ∩
        (Set.Ioi 0 ×ˢ Set.Ioi 0)).Nonempty →
      charTriangle ρ₀ u₀ ρ_b u_b a₁ s₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ := by
    intro a₁ s₁ a₂ s₂ ha₁ hs₁ ha₂ hs₂ hss hFa₁ hFa₂ ⟨p, ⟨hp₁, hp₂⟩, hp_int⟩
    have hp_pos_t : 0 < p.2 := Set.mem_Ioi.mp hp_int.2
    rcases hss.eq_or_lt with rfl | hlt
    · have ha_eq : a₁ = a₂ := by
        by_contra hne
        have hemp := (subsingleton_charTriangle_inter_boundary_of_ne hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁ ha₁ ha₂ hne).2
        exact Set.eq_empty_iff_forall_notMem.mp hemp p ⟨⟨hp₁, hp₂⟩, hp_int⟩
      subst ha_eq; exact Subset.rfl
    set c := s₁ / s₂
    have hc_pos : 0 < c := div_pos hs₁ hs₂
    have hc1 : 0 < 1 - c := sub_pos.mpr ((div_lt_one hs₂).mpr hlt)
    have hct : c * s₂ = s₁ := div_mul_cancel₀ s₁ hs₂.ne'
    set yU₂ := yMax ρ₀ u₀ a₂ s₂
    set xR := (1 - c) * yU₂ + c * a₂
    have hyU₂0 : 0 ≤ yU₂ := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd a₂ s₂
    have hxR_seg : (xR, s₁) ∈ segment ℝ (yU₂, (0 : ℝ)) (a₂, s₂) := by
      refine ⟨1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, ?_⟩
      ext <;> simp [Prod.smul_mk, smul_eq_mul, xR, hct]
    have hxR0 : 0 ≤ xR := by positivity
    have hmem_seg₁ : ∀ {q : ℝ × ℝ}, q ∈ charTriangle ρ₀ u₀ ρ_b u_b a₁ s₁ →
        ∃ y₀, (a₁ ≠ 0 → yMin ρ₀ u₀ a₁ s₁ ≤ y₀) ∧ y₀ ≤ yMax ρ₀ u₀ a₁ s₁ ∧
          q ∈ segment ℝ (y₀, (0 : ℝ)) (a₁, s₁) := by
      intro q hq
      rcases eq_or_ne a₁ 0 with rfl | ha₁_ne
      · obtain ⟨y₀, hy₀, hq'⟩ := (mem_charTriangle_zero_of_init_lt_iff hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hFa₁).mp hq
        exact ⟨y₀, fun h ↦ absurd rfl h, hy₀.2, hq'⟩
      · obtain ⟨y₀, hy₀, hq'⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd ha₁_ne hFa₁).mp hq
        exact ⟨y₀, fun _ ↦ hy₀.1, hy₀.2, hq'⟩
    have hmem_seg₂ : ∀ {q : ℝ × ℝ}, q ∈ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ →
        ∃ y₀, (a₂ ≠ 0 → yMin ρ₀ u₀ a₂ s₂ ≤ y₀) ∧ y₀ ≤ yU₂ ∧
          q ∈ segment ℝ (y₀, (0 : ℝ)) (a₂, s₂) := by
      intro q hq
      rcases eq_or_ne a₂ 0 with rfl | ha₂_ne
      · obtain ⟨y₀, hy₀, hq'⟩ := (mem_charTriangle_zero_of_init_lt_iff hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hFa₂).mp hq
        exact ⟨y₀, fun h ↦ absurd rfl h, hy₀.2, hq'⟩
      · obtain ⟨y₀, hy₀, hq'⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd ha₂_ne hFa₂).mp hq
        exact ⟨y₀, fun _ ↦ hy₀.1, hy₀.2, hq'⟩
    have ha₁_le : a₁ ≤ xR := by
      by_contra! hxR_lt
      have ha₁_pos : 0 < a₁ := hxR0.trans_lt hxR_lt
      have hymR : yMax ρ₀ u₀ xR s₁ = yU₂ := yMax_eq_along_segment hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd a₂ s₂)
        hxR_seg (fun h ↦ hlt.ne (Prod.ext_iff.mp h).2)
      have hyle : yU₂ ≤ yMin ρ₀ u₀ a₁ s₁ :=
        hymR.symm.trans_le (yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hxR_lt s₁)
      obtain ⟨y₁, hy₁_ge, _, u₁, v₁, hu₁, hv₁, huv₁, hq₁⟩ := hmem_seg₁ hp₁
      obtain ⟨y₂, _, hy₂_le, u₂, v₂, hu₂, hv₂, huv₂, hq₂⟩ := hmem_seg₂ hp₂
      have hp1_eq₁ : p.1 = u₁ * y₁ + v₁ * a₁ := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).1.symm
      have hp2_eq₁ : p.2 = v₁ * s₁ := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).2.symm
      have hp1_eq₂ : p.1 = u₂ * y₂ + v₂ * a₂ := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).1.symm
      have hp2_eq₂ : p.2 = v₂ * s₂ := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).2.symm
      have hv₁_pos : 0 < v₁ := hv₁.lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at hp2_eq₁; linarith
      have hy₁_ge' : yU₂ ≤ y₁ := hyle.trans (hy₁_ge ha₁_pos.ne')
      have hv2_eq : v₁ * c = v₂ := mul_right_cancel₀ hs₂.ne' (by
        calc v₁ * c * s₂ = v₁ * (c * s₂) := by ring
          _ = v₁ * s₁ := by rw [hct]
          _ = v₂ * s₂ := hp2_eq₁.symm.trans hp2_eq₂)
      have hu_eq : u₁ + v₁ * (1 - c) = u₂ := by linarith
      have hgt : u₂ * yU₂ + v₂ * a₂ < p.1 := by
        have h1 : (1 - c) * yU₂ + c * a₂ < a₁ := hxR_lt
        have h2 : u₁ * yU₂ ≤ u₁ * y₁ := mul_le_mul_of_nonneg_left hy₁_ge' hu₁
        have h3 : v₁ * ((1 - c) * yU₂ + c * a₂) < v₁ * a₁ := mul_lt_mul_of_pos_left h1 hv₁_pos
        have h4 : v₁ * c * a₂ = v₂ * a₂ := by rw [hv2_eq]
        nlinarith [congrArg (· * yU₂) hu_eq]
      have hle : p.1 ≤ u₂ * yU₂ + v₂ * a₂ := by
        have h2 : u₂ * y₂ ≤ u₂ * yU₂ := mul_le_mul_of_nonneg_left hy₂_le hu₂
        linarith
      linarith
    have hxR_mem₂ : (xR, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ := by
      rcases eq_or_ne a₂ 0 with rfl | ha₂_ne
      · exact (mem_charTriangle_zero_of_init_lt_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hFa₂).mpr ⟨yU₂, ⟨hyU₂0, le_rfl⟩, hxR_seg⟩
      · exact (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          ha₂_ne hFa₂).mpr ⟨yU₂, ⟨yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd a₂ s₂,
            le_rfl⟩, hxR_seg⟩
    have hmem_apex : (a₁, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ := by
      rcases ha₂.eq_or_lt with rfl | ha₂_pos
      · have h0_mem₂ : ((0 : ℝ), s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b 0 s₂ :=
          (mem_charTriangle_zero_of_init_lt_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hFa₂).mpr ⟨0, ⟨le_rfl, hyU₂0⟩, 1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, by
              ext <;> simp [Prod.smul_mk, smul_eq_mul, hct]⟩
        exact horiz_pt_mem_of_convex (convex_charTriangle ρ₀ u₀ ρ_b u_b 0 s₂) h0_mem₂ hxR_mem₂
          ⟨ha₁, ha₁_le⟩
      · set yL₂ := yMin ρ₀ u₀ a₂ s₂
        set xL := (1 - c) * yL₂ + c * a₂
        have hxL_seg : (xL, s₁) ∈ segment ℝ (yL₂, (0 : ℝ)) (a₂, s₂) := by
          refine ⟨1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, ?_⟩
          ext <;> simp [Prod.smul_mk, smul_eq_mul, xL, hct]
        have hxL_mem₂ : (xL, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ :=
          (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            ha₂_pos.ne' hFa₂).mpr ⟨yL₂, ⟨le_rfl, yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
              hu₀_bdd a₂ s₂⟩, hxL_seg⟩
        have hxL_le : xL ≤ a₁ := by
          by_contra! ha₁_lt
          have hymL : yMin ρ₀ u₀ xL s₁ = yL₂ := yMin_eq_along_segment hρ₀_meas hu₀_meas hρ₀_pos
            hρ₀_bdd hu₀_bdd (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd a₂ s₂)
            hxL_seg (fun h ↦ hlt.ne (Prod.ext_iff.mp h).2)
          have hyle : yMax ρ₀ u₀ a₁ s₁ ≤ yL₂ :=
            (yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd ha₁_lt s₁).trans_eq hymL
          obtain ⟨y₁, _, hy₁_le, u₁, v₁, hu₁, hv₁, huv₁, hq₁⟩ := hmem_seg₁ hp₁
          obtain ⟨y₂, hy₂_ge, _, u₂, v₂, hu₂, hv₂, huv₂, hq₂⟩ := hmem_seg₂ hp₂
          have hp1_eq₁ : p.1 = u₁ * y₁ + v₁ * a₁ := by
            simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).1.symm
          have hp2_eq₁ : p.2 = v₁ * s₁ := by
            simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).2.symm
          have hp1_eq₂ : p.1 = u₂ * y₂ + v₂ * a₂ := by
            simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).1.symm
          have hp2_eq₂ : p.2 = v₂ * s₂ := by
            simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).2.symm
          have hv₁_pos : 0 < v₁ := hv₁.lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at hp2_eq₁; linarith
          have hy₁_le' : y₁ ≤ yL₂ := hy₁_le.trans hyle
          have hy₂_ge' : yL₂ ≤ y₂ := hy₂_ge ha₂_pos.ne'
          have hv2_eq : v₁ * c = v₂ := mul_right_cancel₀ hs₂.ne' (by
            calc v₁ * c * s₂ = v₁ * (c * s₂) := by ring
              _ = v₁ * s₁ := by rw [hct]
              _ = v₂ * s₂ := hp2_eq₁.symm.trans hp2_eq₂)
          have hu_eq : u₁ + v₁ * (1 - c) = u₂ := by linarith
          have hlt' : p.1 < u₂ * yL₂ + v₂ * a₂ := by
            have h1 : a₁ < (1 - c) * yL₂ + c * a₂ := ha₁_lt
            have h2 : u₁ * y₁ ≤ u₁ * yL₂ := mul_le_mul_of_nonneg_left hy₁_le' hu₁
            have h3 : v₁ * a₁ < v₁ * ((1 - c) * yL₂ + c * a₂) := mul_lt_mul_of_pos_left h1 hv₁_pos
            have h4 : v₁ * c * a₂ = v₂ * a₂ := by rw [hv2_eq]
            nlinarith [congrArg (· * yL₂) hu_eq]
          have hge' : u₂ * yL₂ + v₂ * a₂ ≤ p.1 := by
            have h2 : u₂ * yL₂ ≤ u₂ * y₂ := mul_le_mul_of_nonneg_left hy₂_ge' hu₂
            linarith
          linarith
        exact horiz_pt_mem_of_convex (convex_charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂) hxL_mem₂ hxR_mem₂
          ⟨hxL_le, ha₁_le⟩
    exact charTriangle_subset_of_mem_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₁ ha₂ hs₁ hlt.le hFa₂ hmem_apex
  rcases le_total t₁ t₂ with hle | hge
  · exact Or.inl (haux hx₁ ht₁ hx₂ ht₂ hle hF₁ hF₂ hinter)
  · refine Or.inr (haux hx₂ ht₂ hx₁ ht₁ hge hF₂ hF₁ ?_)
    rcases hinter with ⟨p, ⟨hp₁, hp₂⟩, hp_int⟩
    exact ⟨p, ⟨hp₂, hp₁⟩, hp_int⟩

/-- Unconditional nesting within the boundary regime $G < F$: if $x_1, x_2 \ge 0$,
$t_1, t_2 > 0$, $G(x_1, t_1) < F(x_1, t_1)$, $G(x_2, t_2) < F(x_2, t_2)$, and
$\Delta(x_1, t_1)$ meets $\Delta(x_2, t_2)$ in $(0, \infty)^2$, then one characteristic triangle is
contained in the other. -/
theorem charTriangle_subset_or_subset_of_bdry_lt {x₁ t₁ x₂ t₂ : ℝ} (hx₁ : 0 ≤ x₁) (ht₁ : 0 < t₁)
    (hx₂ : 0 ≤ x₂) (ht₂ : 0 < t₂)
    (hG₁ : bdryPotential ρ_b u_b x₁ t₁ < initPotential ρ₀ u₀ x₁ t₁)
    (hG₂ : bdryPotential ρ_b u_b x₂ t₂ < initPotential ρ₀ u₀ x₂ t₂)
    (hinter : (charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ∩
      (Set.Ioi 0 ×ˢ Set.Ioi 0)).Nonempty) :
    charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ∨
      charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ := by
  have haux : ∀ {a₁ s₁ a₂ s₂ : ℝ}, 0 ≤ a₁ → 0 < s₁ → 0 ≤ a₂ → 0 < s₂ → s₁ ≤ s₂ →
      bdryPotential ρ_b u_b a₁ s₁ < initPotential ρ₀ u₀ a₁ s₁ →
      bdryPotential ρ_b u_b a₂ s₂ < initPotential ρ₀ u₀ a₂ s₂ →
      (charTriangle ρ₀ u₀ ρ_b u_b a₁ s₁ ∩ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ ∩
        (Set.Ioi 0 ×ˢ Set.Ioi 0)).Nonempty →
      charTriangle ρ₀ u₀ ρ_b u_b a₁ s₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ := by
    intro a₁ s₁ a₂ s₂ ha₁ hs₁ ha₂ hs₂ hss hGa₁ hGa₂ ⟨p, ⟨hp₁, hp₂⟩, hp_int⟩
    have hp_pos_x : 0 < p.1 := Set.mem_Ioi.mp hp_int.1
    have ha₁_pos : 0 < a₁ := ha₁.lt_of_ne' fun h0 ↦ by
      subst h0
      rw [charTriangle_zero_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁.le
        hGa₁, Set.mem_singleton_iff] at hp₁
      exact hp_pos_x.ne' (congrArg Prod.fst hp₁)
    have ha₂_pos : 0 < a₂ := ha₂.lt_of_ne' fun h0 ↦ by
      subst h0
      rw [charTriangle_zero_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₂.le
        hGa₂, Set.mem_singleton_iff] at hp₂
      exact hp_pos_x.ne' (congrArg Prod.fst hp₂)
    rcases hss.eq_or_lt with rfl | hlt
    · have ha_eq : a₁ = a₂ := by
        by_contra hne
        have hemp := (subsingleton_charTriangle_inter_boundary_of_ne hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁ ha₁ ha₂ hne).2
        exact Set.eq_empty_iff_forall_notMem.mp hemp p ⟨⟨hp₁, hp₂⟩, hp_int⟩
      subst ha_eq; exact Subset.rfl
    set τL := tauMin ρ_b u_b a₂ s₂
    set τU := tauMax ρ_b u_b a₂ s₂
    have hτle₂ := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₂ s₂
    have hτlt₂ := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₂_pos hs₂
    have hτLt : τL < s₂ := hτle₂.trans_lt hτlt₂
    have hτL_lt_s₁ : τL < s₁ := by
      by_contra! hs₁_le
      have hp_t_le : p.2 ≤ s₁ := (charTriangle_subset_Ici_prod_Icc hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₁ hs₁.le hp₁).2.2
      obtain ⟨τ₂, hτ₂, u₂, v₂, hu₂, hv₂, huv₂, hq₂⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₂ hGa₂).mp hp₂
      have hp1_eq₂ : p.1 = u₂ * a₂ := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).1.symm
      have hp2_eq₂ : p.2 = u₂ * s₂ + v₂ * τ₂ := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).2.symm
      have hu₂_pos : 0 < u₂ := hu₂.lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at hp1_eq₂; linarith
      have h1 : u₂ * τL < u₂ * s₂ := mul_lt_mul_of_pos_left hτLt hu₂_pos
      have h2 : v₂ * τL ≤ v₂ * τ₂ := mul_le_mul_of_nonneg_left hτ₂.1 hv₂
      have h3 : u₂ * τL + v₂ * τL = τL := by linear_combination τL * huv₂
      linarith
    have hdenL : 0 < s₂ - τL := sub_pos.mpr hτLt
    set xR := ((s₁ - τL) / (s₂ - τL)) * a₂
    have hxR0 : 0 ≤ xR := mul_nonneg (div_nonneg (sub_nonneg.mpr hτL_lt_s₁.le) hdenL.le) ha₂
    have hxR_seg : (xR, s₁) ∈ segment ℝ (a₂, s₂) ((0 : ℝ), τL) := bdry_slice_seg hτL_lt_s₁ hlt
    have hxR_mem₂ : (xR, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ :=
      (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₂
        hGa₂).mpr ⟨τL, ⟨le_rfl, hτle₂⟩, hxR_seg⟩
    have ha₁_le : a₁ ≤ xR := by
      by_contra! hxR_lt
      have hτR : tauMin ρ_b u_b xR s₁ = τL := tauMin_eq_along_segment hρb_meas hub_meas hρb_pos
        hub_pos hρb_bdd hub_bdd ha₂
        (tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₂ s₂)
        hxR_seg (fun h ↦ hlt.ne (Prod.ext_iff.mp h).2)
      have hτ_sep : tauMax ρ_b u_b a₁ s₁ ≤ τL :=
        (tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hxR0 hxR_lt s₁).trans_eq hτR
      obtain ⟨τ₁, hτ₁, u₁, v₁, hu₁, hv₁, huv₁, hq₁⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₁ hGa₁).mp hp₁
      obtain ⟨τ₂, hτ₂, u₂, v₂, hu₂, hv₂, huv₂, hq₂⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₂ hGa₂).mp hp₂
      have hp1_eq₁ : p.1 = u₁ * a₁ := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).1.symm
      have hp2_eq₁ : p.2 = u₁ * s₁ + v₁ * τ₁ := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).2.symm
      have hp1_eq₂ : p.1 = u₂ * a₂ := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).1.symm
      have hp2_eq₂ : p.2 = u₂ * s₂ + v₂ * τ₂ := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).2.symm
      have hu₁_pos : 0 < u₁ := hu₁.lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at hp1_eq₁; linarith
      have h1 : (p.2 - τL) * a₂ ≤ u₁ * (s₁ - τL) * a₂ := by
        have hτ₁_le : τ₁ ≤ τL := hτ₁.2.trans hτ_sep
        have hsub : p.2 - τL ≤ u₁ * (s₁ - τL) := by
          have : u₁ * τL + v₁ * τL = τL := by linear_combination τL * huv₁
          linarith [mul_le_mul_of_nonneg_left hτ₁_le hv₁]
        exact mul_le_mul_of_nonneg_right hsub ha₂
      have h2 : (s₁ - τL) * a₂ = xR * (s₂ - τL) := by dsimp [xR]; field_simp [hdenL.ne']
      have h3 : u₁ * (s₁ - τL) * a₂ < p.1 * (s₂ - τL) := by
        calc u₁ * (s₁ - τL) * a₂ = u₁ * ((s₁ - τL) * a₂) := by ring
          _ = u₁ * (xR * (s₂ - τL)) := by rw [h2]
          _ = (u₁ * (s₂ - τL)) * xR := by ring
          _ < (u₁ * (s₂ - τL)) * a₁ := mul_lt_mul_of_pos_left hxR_lt (mul_pos hu₁_pos hdenL)
          _ = p.1 * (s₂ - τL) := by rw [hp1_eq₁]; ring
      have h4 : p.1 * (s₂ - τL) ≤ (p.2 - τL) * a₂ := by
        have hsub : u₂ * (s₂ - τL) ≤ p.2 - τL := by
          have : u₂ * τL + v₂ * τL = τL := by linear_combination τL * huv₂
          linarith [mul_le_mul_of_nonneg_left hτ₂.1 hv₂]
        calc p.1 * (s₂ - τL) = (u₂ * a₂) * (s₂ - τL) := by rw [hp1_eq₂]
          _ = u₂ * (s₂ - τL) * a₂ := by ring
          _ ≤ (p.2 - τL) * a₂ := mul_le_mul_of_nonneg_right hsub ha₂
      linarith
    have hmem_apex : (a₁, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ := by
      rcases le_or_gt s₁ τU with hs₁_le | hτU_lt
      · have h0_mem₂ : ((0 : ℝ), s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ :=
          (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₂
            hGa₂).mpr ⟨s₁, ⟨hτL_lt_s₁.le, hs₁_le⟩, 0, 1, le_rfl, zero_le_one, zero_add 1, by
              ext <;> simp⟩
        exact horiz_pt_mem_of_convex (convex_charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂) h0_mem₂ hxR_mem₂
          ⟨ha₁, ha₁_le⟩
      · have hdenU : 0 < s₂ - τU := sub_pos.mpr hτlt₂
        set xL := ((s₁ - τU) / (s₂ - τU)) * a₂
        have hxL_seg : (xL, s₁) ∈ segment ℝ (a₂, s₂) ((0 : ℝ), τU) := bdry_slice_seg hτU_lt hlt
        have hxL_mem₂ : (xL, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ :=
          (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₂
            hGa₂).mpr ⟨τU, ⟨hτle₂, le_rfl⟩, hxL_seg⟩
        have hxL_le : xL ≤ a₁ := by
          by_contra! ha₁_lt
          have hτL_eq : tauMax ρ_b u_b xL s₁ = τU := tauMax_eq_along_segment hρb_meas hub_meas
            hρb_pos hub_pos hρb_bdd hub_bdd ha₂
            (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₂ s₂)
            hxL_seg (fun h ↦ hlt.ne (Prod.ext_iff.mp h).2)
          have hτ_sep : τU ≤ tauMin ρ_b u_b a₁ s₁ :=
            hτL_eq.symm.trans_le (tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos
              hρb_bdd hub_bdd ha₁ ha₁_lt s₁)
          obtain ⟨τ₁, hτ₁, u₁, v₁, hu₁, hv₁, huv₁, hq₁⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas
            hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₁ hGa₁).mp hp₁
          obtain ⟨τ₂, hτ₂, u₂, v₂, hu₂, hv₂, huv₂, hq₂⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas
            hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₂ hGa₂).mp hp₂
          have hp1_eq₁ : p.1 = u₁ * a₁ := by
            simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).1.symm
          have hp2_eq₁ : p.2 = u₁ * s₁ + v₁ * τ₁ := by
            simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).2.symm
          have hp1_eq₂ : p.1 = u₂ * a₂ := by
            simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).1.symm
          have hp2_eq₂ : p.2 = u₂ * s₂ + v₂ * τ₂ := by
            simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).2.symm
          have hu₁_pos : 0 < u₁ := hu₁.lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at hp1_eq₁; linarith
          have h1 : u₁ * (s₁ - τU) * a₂ ≤ (p.2 - τU) * a₂ := by
            have hτU_le : τU ≤ τ₁ := hτ_sep.trans hτ₁.1
            have hsub : u₁ * (s₁ - τU) ≤ p.2 - τU := by
              have : u₁ * τU + v₁ * τU = τU := by linear_combination τU * huv₁
              linarith [mul_le_mul_of_nonneg_left hτU_le hv₁]
            exact mul_le_mul_of_nonneg_right hsub ha₂
          have h2 : (s₁ - τU) * a₂ = xL * (s₂ - τU) := by dsimp [xL]; field_simp [hdenU.ne']
          have h3 : p.1 * (s₂ - τU) < u₁ * (s₁ - τU) * a₂ := by
            calc p.1 * (s₂ - τU) = (u₁ * (s₂ - τU)) * a₁ := by rw [hp1_eq₁]; ring
              _ < (u₁ * (s₂ - τU)) * xL := mul_lt_mul_of_pos_left ha₁_lt (mul_pos hu₁_pos hdenU)
              _ = u₁ * (xL * (s₂ - τU)) := by ring
              _ = u₁ * ((s₁ - τU) * a₂) := by rw [h2]
              _ = u₁ * (s₁ - τU) * a₂ := by ring
          have h4 : (p.2 - τU) * a₂ ≤ p.1 * (s₂ - τU) := by
            have hsub : p.2 - τU ≤ u₂ * (s₂ - τU) := by
              have : u₂ * τU + v₂ * τU = τU := by linear_combination τU * huv₂
              linarith [mul_le_mul_of_nonneg_left hτ₂.2 hv₂]
            calc (p.2 - τU) * a₂ ≤ u₂ * (s₂ - τU) * a₂ := mul_le_mul_of_nonneg_right hsub ha₂
              _ = (u₂ * a₂) * (s₂ - τU) := by ring
              _ = p.1 * (s₂ - τU) := by rw [hp1_eq₂]
          linarith
        exact horiz_pt_mem_of_convex (convex_charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂) hxL_mem₂ hxR_mem₂
          ⟨hxL_le, ha₁_le⟩
    exact charTriangle_subset_of_mem_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₁ ha₂ hs₁ hlt.le hGa₁ hGa₂ hmem_apex
  rcases le_total t₁ t₂ with hle | hge
  · exact Or.inl (haux hx₁ ht₁ hx₂ ht₂ hle hG₁ hG₂ hinter)
  · refine Or.inr (haux hx₂ ht₂ hx₁ ht₁ hge hG₂ hG₁ ?_)
    rcases hinter with ⟨p, ⟨hp₁, hp₂⟩, hp_int⟩
    exact ⟨p, ⟨hp₂, hp₁⟩, hp_int⟩

/-- Global nesting for interior intersection: if $x_1, x_2 > 0$, $t_1, t_2 > 0$,
$G(0, \tau) \le F(0, \tau)$ for every $\tau \in (0, \max(t_1, t_2)]$, and $\Delta(x_1, t_1)$ meets
$\Delta(x_2, t_2)$ in $(0, \infty)^2$, then one characteristic triangle is contained in the
other. -/
theorem charTriangle_subset_or_subset_of_inter_interior {x₁ t₁ x₂ t₂ : ℝ} (hx₁ : 0 < x₁)
    (ht₁ : 0 < t₁) (hx₂ : 0 < x₂) (ht₂ : 0 < t₂)
    (hbd0 : ∀ τ ∈ Set.Ioc 0 (max t₁ t₂), bdryPotential ρ_b u_b 0 τ ≤ initPotential ρ₀ u₀ 0 τ)
    (hinter : (charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ∩
      (Set.Ioi 0 ×ˢ Set.Ioi 0)).Nonempty) :
    charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ∨
      charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ := by
  have haux : ∀ {a₁ s₁ a₂ s₂ : ℝ}, 0 < a₁ → 0 < s₁ → 0 < a₂ → 0 < s₂ → s₁ ≤ s₂ →
      (∀ τ ∈ Set.Ioc 0 s₂, bdryPotential ρ_b u_b 0 τ ≤ initPotential ρ₀ u₀ 0 τ) →
      (charTriangle ρ₀ u₀ ρ_b u_b a₁ s₁ ∩ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ ∩
        (Set.Ioi 0 ×ˢ Set.Ioi 0)).Nonempty →
      charTriangle ρ₀ u₀ ρ_b u_b a₁ s₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ := by
    intro a₁ s₁ a₂ s₂ ha₁ hs₁ ha₂ hs₂ hss hbd ⟨p, ⟨hp₁, hp₂⟩, hp_int⟩
    have hcov : (a₁, s₁) ∈ ⋃ z ∈ Set.Ici 0, charTriangle ρ₀ u₀ ρ_b u_b z s₂ := by
      rw [iUnion_charTriangle_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₂]
      exact ⟨ha₁.le, hs₁.le, hss⟩
    obtain ⟨z, hz, hmem⟩ := Set.mem_iUnion₂.mp hcov
    have hsub := charTriangle_subset_of_mem_of_bdry_le_init_zero hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₁ hz hs₁ hss hbd hmem
    obtain rfl : z = a₂ := by
      by_contra hne
      have hemp := (subsingleton_charTriangle_inter_boundary_of_ne hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₂ hz ha₂.le hne).2
      exact Set.eq_empty_iff_forall_notMem.mp hemp p ⟨⟨hsub hp₁, hp₂⟩, hp_int⟩
    exact hsub
  rcases le_total t₁ t₂ with hle | hge
  · exact Or.inl (haux hx₁ ht₁ hx₂ ht₂ hle (max_eq_right hle ▸ hbd0) hinter)
  · refine Or.inr (haux hx₂ ht₂ hx₁ ht₁ hge (max_eq_left hge ▸ hbd0) ?_)
    rcases hinter with ⟨p, ⟨hp₁, hp₂⟩, hp_int⟩
    exact ⟨p, ⟨hp₂, hp₁⟩, hp_int⟩

/-- Global nesting for nontrivial intersection (including intersection at two or more boundary
points): if $x_1, x_2 > 0$, $t_1, t_2 > 0$, $G(0, \tau) \le F(0, \tau)$ for every
$\tau \in (0, \max(t_1, t_2)]$, and $\Delta(x_1, t_1) \cap \Delta(x_2, t_2)$ contains at least two
distinct points, then one characteristic triangle is contained in the other. -/
theorem charTriangle_subset_or_subset_of_inter_boundary_nontrivial {x₁ t₁ x₂ t₂ : ℝ}
    (hx₁ : 0 < x₁) (ht₁ : 0 < t₁) (hx₂ : 0 < x₂) (ht₂ : 0 < t₂)
    (hbd0 : ∀ τ ∈ Set.Ioc 0 (max t₁ t₂), bdryPotential ρ_b u_b 0 τ ≤ initPotential ρ₀ u₀ 0 τ)
    (hinter : (charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂).Nontrivial) :
    charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ∨
      charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂ ⊆ charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁ := by
  have haux : ∀ {a₁ s₁ a₂ s₂ : ℝ}, 0 < a₁ → 0 < s₁ → 0 < a₂ → 0 < s₂ → s₁ ≤ s₂ →
      (∀ τ ∈ Set.Ioc 0 s₂, bdryPotential ρ_b u_b 0 τ ≤ initPotential ρ₀ u₀ 0 τ) →
      (charTriangle ρ₀ u₀ ρ_b u_b a₁ s₁ ∩ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂).Nontrivial →
      charTriangle ρ₀ u₀ ρ_b u_b a₁ s₁ ⊆ charTriangle ρ₀ u₀ ρ_b u_b a₂ s₂ := by
    intro a₁ s₁ a₂ s₂ ha₁ hs₁ ha₂ hs₂ hss hbd ⟨p, hp, q, hq, hpq⟩
    have hcov : (a₁, s₁) ∈ ⋃ z ∈ Set.Ici 0, charTriangle ρ₀ u₀ ρ_b u_b z s₂ := by
      rw [iUnion_charTriangle_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₂]
      exact ⟨ha₁.le, hs₁.le, hss⟩
    obtain ⟨z, hz, hmem⟩ := Set.mem_iUnion₂.mp hcov
    have hsub := charTriangle_subset_of_mem_of_bdry_le_init_zero hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₁ hz hs₁ hss hbd hmem
    obtain rfl : z = a₂ := by
      by_contra hne
      have hss_inter := (subsingleton_charTriangle_inter_boundary_of_ne hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₂ hz ha₂.le hne).1
      exact hpq (hss_inter ⟨hsub hp.1, hp.2⟩ ⟨hsub hq.1, hq.2⟩)
    exact hsub
  rcases le_total t₁ t₂ with hle | hge
  · exact Or.inl (haux hx₁ ht₁ hx₂ ht₂ hle (max_eq_right hle ▸ hbd0) hinter)
  · exact Or.inr (haux hx₂ ht₂ hx₁ ht₁ hge (max_eq_left hge ▸ hbd0)
      (Set.inter_comm _ _ ▸ hinter))

end Nesting

/-! ### 2. Crossing Counterexample to Unconditional Cross-Regime Nesting -/

section Counterexample

private lemma integral_affine (a b c₁ c₀ : ℝ) :
    (∫ η in a..b, (c₁ * η + c₀)) = c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  have hderiv : ∀ η ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ c₁ / 2 * s ^ 2 + c₀ * s) (c₁ * η + c₀) η := fun η _ ↦ by
    have h := (((hasDerivAt_id η).mul (hasDerivAt_id η)).const_mul (c₁ / 2)).add
      ((hasDerivAt_id η).const_mul c₀)
    exact (h.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext s; simp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun η : ℝ ↦ c₁ * η + c₀).intervalIntegrable a b)]
  ring

private lemma crossInit_eval {x t y : ℝ} (hy : 0 ≤ y) :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun η ↦ if η ≤ 2 then -40 else 0
    initPotentialFun ρ₀ u₀ y x t =
      if y ≤ 2 then y ^ 2 / 2 - (40 * t + x) * y
      else (2 - 80 * t - 2 * x) + ((y ^ 2 - 4) / 2 - x * (y - 2)) := by
  intro ρ₀ u₀
  have hle2 : ∀ z ∈ Set.Icc (0 : ℝ) 2,
      initPotentialFun ρ₀ u₀ z x t = z ^ 2 / 2 - (40 * t + x) * z := by
    intro z hz
    rw [initPotentialFun_apply, intervalIntegral.integral_of_le hz.1]
    have hcongr : (∫ η in Set.Ioc 0 z, (t * u₀ η + η - x) * ρ₀ η) =
        ∫ η in Set.Ioc 0 z, (1 * η + (-(40 * t + x))) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      dsimp only [u₀, ρ₀]
      rw [ite_eq_left (hη.2.trans hz.2)]
      ring
    rw [hcongr, ← intervalIntegral.integral_of_le hz.1, integral_affine]
    ring
  split_ifs with hy2
  · exact hle2 y ⟨hy, hy2⟩
  · push Not at hy2
    have h2 := hle2 2 ⟨by norm_num, le_rfl⟩
    have hρ_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R) := fun _ _ ↦
      isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ₀]⟩
    have hu_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0) :=
      isBounded_iff_forall_norm_le.mpr ⟨40, by
        rintro _ ⟨_, _, rfl⟩; dsimp only [u₀]; split_ifs <;> norm_num⟩
    have hsub := initPotentialFun_sub_eq_intervalIntegral measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const) hρ_bdd hu_bdd
      (by norm_num : (0 : ℝ) ≤ 2) hy x t
    have hcongr : (∫ η in (2 : ℝ)..y, (t * u₀ η + η - x) * ρ₀ η) =
        ∫ η in (2 : ℝ)..y, (1 * η + (-x)) := by
      rw [intervalIntegral.integral_of_le hy2.le, intervalIntegral.integral_of_le hy2.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      dsimp only [u₀, ρ₀]
      rw [ite_eq_right (not_le.mpr hη.1)]
      ring
    rw [hcongr, integral_affine] at hsub
    linarith

private lemma crossBdry_eval {x t τ : ℝ} (hτ : 0 ≤ τ) :
    let ρ_b : ℝ → ℝ := fun _ ↦ 1
    let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 10 else 1 / 10
    bdryPotentialFun ρ_b u_b τ x t =
      if τ ≤ 1 then 50 * τ ^ 2 + (10 * x - 100 * t) * τ
      else (50 + 10 * x - 100 * t) + ((τ ^ 2 - 1) / 200 + (x / 10 - t / 100) * (τ - 1)) := by
  intro ρ_b u_b
  have hle1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      bdryPotentialFun ρ_b u_b s x t = 50 * s ^ 2 + (10 * x - 100 * t) * s := by
    intro s hs
    rw [bdryPotentialFun_apply, intervalIntegral.integral_of_le hs.1]
    have hcongr : (∫ η in Set.Ioc 0 s, (x - u_b η * (t - η)) * ρ_b η * u_b η) =
        ∫ η in Set.Ioc 0 s, (100 * η + (10 * x - 100 * t)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      dsimp only [u_b, ρ_b]
      rw [ite_eq_left (hη.2.trans hs.2)]
      ring
    rw [hcongr, ← intervalIntegral.integral_of_le hs.1, integral_affine]
    ring
  split_ifs with hτ1
  · exact hle1 τ ⟨hτ, hτ1⟩
  · push Not at hτ1
    have h1 := hle1 1 ⟨zero_le_one, le_rfl⟩
    have hρ_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R) := fun _ _ ↦
      isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ_b]⟩
    have hu_bdd : Bornology.IsBounded (u_b '' Set.Ici 0) :=
      isBounded_iff_forall_norm_le.mpr ⟨10, by
        rintro _ ⟨_, _, rfl⟩; dsimp only [u_b]; split_ifs <;> norm_num⟩
    have hsub := bdryPotentialFun_sub_eq_intervalIntegral measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const) hρ_bdd hu_bdd
      zero_le_one hτ x t
    have hcongr : (∫ η in (1 : ℝ)..τ, (x - u_b η * (t - η)) * ρ_b η * u_b η) =
        ∫ η in (1 : ℝ)..τ, ((1 / 100 : ℝ) * η + (x / 10 - t / 100)) := by
      rw [intervalIntegral.integral_of_le hτ1.le, intervalIntegral.integral_of_le hτ1.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      dsimp only [u_b, ρ_b]
      rw [ite_eq_right (not_le.mpr hη.1)]
      ring
    rw [hcongr, integral_affine] at hsub
    linarith

/-- Explicit piecewise-constant rational counterexample showing that unconditional cross-regime
nesting fails when negative initial velocity produces an early sticky-boundary phase later
overtaken by boundary influx: for $\rho_0 \equiv 1$,
$u_0(y) = -40 \cdot \mathbf{1}_{y \le 2}$, $\rho_b \equiv 1$, and
$u_b(\eta) = 10 \cdot \mathbf{1}_{\eta \le 1} + \frac{1}{10} \mathbf{1}_{\eta > 1}$, all eleven
standing data hypotheses hold, the triangles $\Delta(1/100, 11/10)$ and $\Delta(1/5, 3)$
intersect at $(1/100, 11/10) \in (0, \infty)^2$, yet neither triangle is contained in the
other. -/
theorem erratum_l4_crossing_counterexample :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun y ↦ if y ≤ 2 then -40 else 0
    let ρ_b : ℝ → ℝ := fun _ ↦ 1
    let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 10 else 1 / 10
    Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ t ≥ 0, 0 < ρ_b t) ∧ (∀ t ≥ 0, 0 < u_b t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      (charTriangle ρ₀ u₀ ρ_b u_b (1 / 100) (11 / 10) ∩
        charTriangle ρ₀ u₀ ρ_b u_b (1 / 5) 3 ∩ (Set.Ioi 0 ×ˢ Set.Ioi 0)).Nonempty ∧
      ¬ (charTriangle ρ₀ u₀ ρ_b u_b (1 / 100) (11 / 10) ⊆
        charTriangle ρ₀ u₀ ρ_b u_b (1 / 5) 3) ∧
      ¬ (charTriangle ρ₀ u₀ ρ_b u_b (1 / 5) 3 ⊆
        charTriangle ρ₀ u₀ ρ_b u_b (1 / 100) (11 / 10)) := by
  intro ρ₀ u₀ ρ_b u_b
  have hρ₀_meas : Measurable ρ₀ := measurable_const
  have hu₀_meas : Measurable u₀ :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x := fun _ _ ↦ zero_lt_one
  have hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R) := fun _ _ ↦
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ₀]⟩
  have hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0) :=
    isBounded_iff_forall_norm_le.mpr ⟨40, by
      rintro _ ⟨_, _, rfl⟩; dsimp only [u₀]; split_ifs <;> norm_num⟩
  have hρb_meas : Measurable ρ_b := measurable_const
  have hub_meas : Measurable u_b :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hρb_pos : ∀ t ≥ 0, 0 < ρ_b t := fun _ _ ↦ zero_lt_one
  have hub_pos : ∀ t ≥ 0, 0 < u_b t := fun t _ ↦ by
    dsimp only [u_b]; split_ifs <;> norm_num
  have hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R) := fun _ _ ↦
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ_b]⟩
  have hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0) :=
    isBounded_iff_forall_norm_le.mpr ⟨10, by
      rintro _ ⟨_, _, rfl⟩; dsimp only [u_b]; split_ifs <;> norm_num⟩
  have hF₁_eq : initPotential ρ₀ u₀ (1 / 100) (11 / 10) = -4301 / 50 := by
    refine IsLeast.csInf_eq ⟨⟨2, by norm_num, ?_⟩, ?_⟩
    · dsimp only; rw [crossInit_eval (by norm_num)]; norm_num
    · rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [crossInit_eval hy]
      split_ifs with hy2
      · have : y ^ 2 / 2 - (40 * (11 / 10) + 1 / 100) * y - (-4301 / 50) =
            (2 - y) * (4301 - 50 * y) / 100 := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (by linarith : 0 ≤ 4301 - 50 * y)]
      · push Not at hy2
        have : (2 - 80 * (11 / 10) - 2 * (1 / 100)) +
            ((y ^ 2 - 4) / 2 - 1 / 100 * (y - 2)) - (-4301 / 50) =
            (y - 2) * (y + 99 / 50) / 2 := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hy2.le) (by linarith : 0 ≤ y + 99 / 50)]
  have harg₁ : initArgmin ρ₀ u₀ (1 / 100) (11 / 10) = {2} := by
    ext y
    simp only [mem_initArgmin_iff, hF₁_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, heq⟩
      rw [crossInit_eval hy] at heq
      split_ifs at heq with hy2
      · have hprod : (2 - y) * (4301 - 50 * y) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h0 | h0 <;> linarith
      · push Not at hy2
        have hpos : 0 < (y - 2) * (y + 99 / 50) := mul_pos (sub_pos.mpr hy2) (by linarith)
        linarith
    · rintro rfl
      exact ⟨by norm_num, by rw [crossInit_eval (by norm_num)]; norm_num⟩
  have hyMin₁ : yMin ρ₀ u₀ (1 / 100) (11 / 10) = 2 := by
    rw [yMin_def, harg₁, csInf_singleton]
  have hyMax₁ : yMax ρ₀ u₀ (1 / 100) (11 / 10) = 2 := by
    rw [yMax_def, harg₁, csSup_singleton]
  have hG₁_ge : -599 / 10 ≤ bdryPotential ρ_b u_b (1 / 100) (11 / 10) := by
    refine le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    dsimp only
    rw [crossBdry_eval hτ]
    split_ifs with hτ1
    · have : 50 * τ ^ 2 + (10 * (1 / 100) - 100 * (11 / 10)) * τ - (-599 / 10) =
          (1 - τ) * (599 - 500 * τ) / 10 := by ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hτ1) (by linarith : 0 ≤ 599 - 500 * τ)]
    · have : (50 + 10 * (1 / 100) - 100 * (11 / 10)) +
          ((τ ^ 2 - 1) / 200 + (1 / 100 / 10 - 11 / 10 / 100) * (τ - 1)) - (-599 / 10) =
          (τ - 1) ^ 2 / 200 := by ring
      nlinarith [sq_nonneg (τ - 1)]
  have hFG₁ : initPotential ρ₀ u₀ (1 / 100) (11 / 10) <
      bdryPotential ρ_b u_b (1 / 100) (11 / 10) := by linarith
  have hG₂_eq : bdryPotential ρ_b u_b (1 / 5) 3 = -248 := by
    refine IsLeast.csInf_eq ⟨⟨1, zero_le_one, ?_⟩, ?_⟩
    · dsimp only; rw [crossBdry_eval zero_le_one]; norm_num
    · rintro _ ⟨τ, hτ, rfl⟩
      dsimp only
      rw [crossBdry_eval hτ]
      split_ifs with hτ1
      · have : 50 * τ ^ 2 + (10 * (1 / 5) - 100 * 3) * τ - (-248) =
            2 * (1 - τ) * (124 - 25 * τ) := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hτ1) (by linarith : 0 ≤ 124 - 25 * τ)]
      · have : (50 + 10 * (1 / 5) - 100 * 3) +
            ((τ ^ 2 - 1) / 200 + (1 / 5 / 10 - 3 / 100) * (τ - 1)) - (-248) =
            (τ - 1) ^ 2 / 200 := by ring
        nlinarith [sq_nonneg (τ - 1)]
  have harg₂ : bdryArgmin ρ_b u_b (1 / 5) 3 = {1} := by
    ext τ
    simp only [mem_bdryArgmin_iff, hG₂_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hτ, heq⟩
      rw [crossBdry_eval hτ] at heq
      split_ifs at heq with hτ1
      · have hprod : (1 - τ) * (124 - 25 * τ) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h0 | h0 <;> linarith
      · push Not at hτ1
        have hpos : 0 < (τ - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hτ1)
        linarith
    · rintro rfl
      exact ⟨zero_le_one, by rw [crossBdry_eval zero_le_one]; norm_num⟩
  have hτMin₂ : tauMin ρ_b u_b (1 / 5) 3 = 1 := by
    rw [tauMin_def, harg₂, csInf_singleton]
  have hτMax₂ : tauMax ρ_b u_b (1 / 5) 3 = 1 := by
    rw [tauMax_def, harg₂, csSup_singleton]
  have hF₂_ge : -1192 / 5 ≤ initPotential ρ₀ u₀ (1 / 5) 3 := by
    refine le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [crossInit_eval hy]
    split_ifs with hy2
    · have : y ^ 2 / 2 - (40 * 3 + 1 / 5) * y - (-1192 / 5) =
          (2 - y) * (1192 - 5 * y) / 10 := by ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (by linarith : 0 ≤ 1192 - 5 * y)]
    · push Not at hy2
      have : (2 - 80 * 3 - 2 * (1 / 5)) + ((y ^ 2 - 4) / 2 - 1 / 5 * (y - 2)) - (-1192 / 5) =
          (y - 2) * (y + 8 / 5) / 2 := by ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hy2.le) (by linarith : 0 ≤ y + 8 / 5)]
  have hGF₂ : bdryPotential ρ_b u_b (1 / 5) 3 < initPotential ρ₀ u₀ (1 / 5) 3 := by linarith
  have hmem_pt : ((1 / 100 : ℝ), (11 / 10 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b (1 / 5) 3 := by
    refine (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (by norm_num) hGF₂).mpr ⟨1, ⟨by rw [hτMin₂], by rw [hτMax₂]⟩,
      1 / 20, 19 / 20, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> norm_num
  have h20_mem : ((2 : ℝ), (0 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b (1 / 100) (11 / 10) :=
    (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      (by norm_num) hFG₁).mpr ⟨2, ⟨by rw [hyMin₁], by rw [hyMax₁]⟩, left_mem_segment ℝ _ _⟩
  have h20_not : ((2 : ℝ), (0 : ℝ)) ∉ charTriangle ρ₀ u₀ ρ_b u_b (1 / 5) 3 := by
    intro hmem
    obtain ⟨τ₀, hτ₀, u, v, hu, hv, huv, hq⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd (by norm_num) hGF₂).mp hmem
    rw [hτMin₂, hτMax₂, Set.Icc_self, Set.mem_singleton_iff] at hτ₀
    subst hτ₀
    have ht0 : u * 3 + v * 1 = 0 := by
      simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2
    linarith
  have h3_not : ((1 / 5 : ℝ), (3 : ℝ)) ∉ charTriangle ρ₀ u₀ ρ_b u_b (1 / 100) (11 / 10) := by
    intro hmem
    have hsub := charTriangle_subset_Ici_prod_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (0 : ℝ) ≤ 11 / 10) hmem
    have hle : (3 : ℝ) ≤ 11 / 10 := hsub.2.2
    norm_num at hle
  refine ⟨hρ₀_meas, hu₀_meas, hρ₀_pos, hρ₀_bdd, hu₀_bdd, hρb_meas, hub_meas, hρb_pos, hub_pos,
    hρb_bdd, hub_bdd, ⟨(1 / 100, 11 / 10), ⟨self_mem_charTriangle _ _ _ _ _ _, hmem_pt⟩,
      by norm_num, by norm_num⟩,
    fun hsub ↦ h20_not (hsub h20_mem),
    fun hsub ↦ h3_not (hsub (self_mem_charTriangle _ _ _ _ _ _))⟩

end Counterexample

end Papers.arxiv_2104_10537
