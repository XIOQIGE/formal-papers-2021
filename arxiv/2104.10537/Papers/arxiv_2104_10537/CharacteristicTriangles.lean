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

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2104_10537.EqualPotentialSet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Triangles, Non-Intersection, and Domain Covering

This module formalizes the characteristic triangles $\Delta(x, t)$ associated with points
$(x, t) \in [0, \infty) \times (0, \infty)$, their convex-hull segment characterizations,
equal-time interior disjointness, and the space-time slab covering theorem
(`arXiv:2104.10537v1`, Section 2) under standard Lean axioms.

## Main declarations

- `charTriangle`, `charTriangle_def`, `charTriangle_of_init_lt_pos`, `charTriangle_of_bdry_lt`,
  `charTriangle_of_eq`, `charTriangle_zero_of_init_lt`, `charTriangle_zero_of_bdry_lt`,
  `convex_charTriangle`, `isCompact_charTriangle`, `self_mem_charTriangle`,
  `mem_charTriangle_of_init_lt_pos_iff`, `mem_charTriangle_zero_of_init_lt_iff`,
  `mem_charTriangle_of_bdry_lt_iff`, `mem_charTriangle_of_eq_iff`,
  `charTriangle_subset_Ici_prod_Icc`: characteristic triangles and convex-hull geometry.
- `subsingleton_and_boundary_of_charTriangle_inter_lt`,
  `subsingleton_charTriangle_inter_boundary_of_ne`, `disjoint_charTriangle_interior_of_pos`,
  `disjoint_charTriangle_zero_interior`: equal-time interior non-intersection and at-most-singleton
  boundary contact.
- `iUnion_charTriangle_eq`: exact covering
  $\bigcup_{x \ge 0} \Delta(x, t_0) = [0, \infty) \times [0, t_0]$ for $t_0 > 0$.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Definition `` (lines 276--286): `charTriangle`, `charTriangle_of_init_lt_pos`,
    `charTriangle_of_bdry_lt`, `charTriangle_of_eq`, `charTriangle_zero_of_init_lt`,
    `charTriangle_zero_of_bdry_lt`.
  - Lemma `` (lines 403--490): `subsingleton_and_boundary_of_charTriangle_inter_lt`,
    `subsingleton_charTriangle_inter_boundary_of_ne`, `disjoint_charTriangle_interior_of_pos`.
  - Lemma `` (lines 492--497): `disjoint_charTriangle_zero_interior`.
  - Lemma `` (lines 519--578): `iUnion_charTriangle_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2104_10537

/-! ### 1. Characteristic Triangles and Convex-Hull Geometry -/

/-- The characteristic triangle $\Delta(x, t) \subseteq \mathbb{R}^2$ associated with $(x, t)$:
- if $F(x, t) < G(x, t)$ and $x > 0$, the convex hull of $(x, t)$, $(y_*(x, t), 0)$, and
  $(y^*(x, t), 0)$;
- if $F(x, t) < G(x, t)$ and $x = 0$, the convex hull of $(0, t)$, $(0, 0)$, and
  $(y^*(0, t), 0)$;
- if $G(x, t) < F(x, t)$, the convex hull of $(x, t)$, $(0, \tau_*(x, t))$, and
  $(0, \tau^*(x, t))$;
- if $F(x, t) = G(x, t)$, the convex hull of $(x, t)$, $(y^*(x, t), 0)$, $(0, \tau^*(x, t))$, and
  $(0, 0)$. -/
noncomputable def charTriangle (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : Set (ℝ × ℝ) :=
  if initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t then
    if x = 0 then
      convexHull ℝ {(0, t), (0, 0), (yMax ρ₀ u₀ 0 t, 0)}
    else
      convexHull ℝ {(x, t), (yMin ρ₀ u₀ x t, 0), (yMax ρ₀ u₀ x t, 0)}
  else if bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t then
    convexHull ℝ {(x, t), (0, tauMin ρ_b u_b x t), (0, tauMax ρ_b u_b x t)}
  else
    convexHull ℝ {(x, t), (yMax ρ₀ u₀ x t, 0), (0, tauMax ρ_b u_b x t), (0, 0)}

/-- Unfolding equation for `charTriangle`. -/
theorem charTriangle_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    charTriangle ρ₀ u₀ ρ_b u_b x t =
      if initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t then
        if x = 0 then
          convexHull ℝ {(0, t), (0, 0), (yMax ρ₀ u₀ 0 t, 0)}
        else
          convexHull ℝ {(x, t), (yMin ρ₀ u₀ x t, 0), (yMax ρ₀ u₀ x t, 0)}
      else if bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t then
        convexHull ℝ {(x, t), (0, tauMin ρ_b u_b x t), (0, tauMax ρ_b u_b x t)}
      else
        convexHull ℝ {(x, t), (yMax ρ₀ u₀ x t, 0), (0, tauMax ρ_b u_b x t), (0, 0)} := by rfl

/-- Initial-regime formula for `charTriangle` when $F(x, t) < G(x, t)$ and $x \ne 0$. -/
theorem charTriangle_of_init_lt_pos {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t) :
    charTriangle ρ₀ u₀ ρ_b u_b x t =
      convexHull ℝ {(x, t), (yMin ρ₀ u₀ x t, 0), (yMax ρ₀ u₀ x t, 0)} := by
  rw [charTriangle_def]
  split_ifs
  rfl

/-- Sticky-boundary formula for `charTriangle` at $x = 0$ when $F(0, t) < G(0, t)$. -/
theorem charTriangle_zero_of_init_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {t : ℝ}
    (hlt : initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t) :
    charTriangle ρ₀ u₀ ρ_b u_b 0 t =
      convexHull ℝ {(0, t), (0, 0), (yMax ρ₀ u₀ 0 t, 0)} := by
  simp [charTriangle_def, hlt]

/-- Boundary-regime formula for `charTriangle` when $G(x, t) < F(x, t)$. -/
theorem charTriangle_of_bdry_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ}
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    charTriangle ρ₀ u₀ ρ_b u_b x t =
      convexHull ℝ {(x, t), (0, tauMin ρ_b u_b x t), (0, tauMax ρ_b u_b x t)} := by
  rw [charTriangle_def]
  split_ifs with h1
  · exact absurd h1 hlt.asymm
  · exact absurd h1 hlt.asymm
  · rfl

/-- Equal-potential formula for `charTriangle` when $F(x, t) = G(x, t)$. -/
theorem charTriangle_of_eq {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ}
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t) :
    charTriangle ρ₀ u₀ ρ_b u_b x t =
      convexHull ℝ {(x, t), (yMax ρ₀ u₀ x t, 0), (0, tauMax ρ_b u_b x t), (0, 0)} := by
  rw [charTriangle_def]
  split_ifs with h1 _ h3
  · exact absurd heq h1.ne
  · exact absurd heq h1.ne
  · exact absurd heq.symm h3.ne
  · rfl

/-- Every characteristic triangle is convex in $\mathbb{R}^2$. -/
theorem convex_charTriangle (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    Convex ℝ (charTriangle ρ₀ u₀ ρ_b u_b x t) := by
  rw [charTriangle_def]
  split_ifs <;> exact convex_convexHull ℝ _

/-- Every characteristic triangle is compact in $\mathbb{R}^2$. -/
theorem isCompact_charTriangle (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    IsCompact (charTriangle ρ₀ u₀ ρ_b u_b x t) := by
  rw [charTriangle_def]
  split_ifs <;> exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)

/-- The apex $(x, t)$ always belongs to $\Delta(x, t)$. -/
theorem self_mem_charTriangle (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    (x, t) ∈ charTriangle ρ₀ u₀ ρ_b u_b x t := by
  rw [charTriangle_def]
  split_ifs with _ hx0
  · subst hx0; exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)

private lemma mem_convexHull_init_base {x t a b : ℝ} (hab : a ≤ b) {p : ℝ × ℝ} :
    p ∈ convexHull ℝ {(x, t), (a, 0), (b, 0)} ↔
      ∃ y₀ ∈ Set.Icc a b, p ∈ segment ℝ (y₀, (0 : ℝ)) (x, t) := by
  rw [← convexJoin_singleton_segment, convexJoin_comm, mem_convexJoin]
  simp only [Set.mem_singleton_iff]
  refine ⟨fun ⟨q, ⟨u, v, hu, hv, huv, hq⟩, _, rfl, hp⟩ ↦ ?_, fun ⟨y₀, hy₀, hp⟩ ↦ ?_⟩
  · subst hq
    have ha : u * a + v * a = a := by linear_combination a * huv
    have hb : u * b + v * b = b := by linear_combination b * huv
    refine ⟨u * a + v * b,
      ⟨by linarith [mul_le_mul_of_nonneg_left hab hv],
       by linarith [mul_le_mul_of_nonneg_left hab hu]⟩, ?_⟩
    simpa [Prod.smul_mk, smul_eq_mul] using hp
  · refine ⟨(y₀, 0), ?_, (x, t), rfl, hp⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · obtain rfl : y₀ = a := le_antisymm hy₀.2 hy₀.1; exact left_mem_segment ℝ _ _
    · have hba : 0 < b - a := sub_pos.mpr hlt
      refine ⟨(b - y₀) / (b - a), (y₀ - a) / (b - a), div_nonneg (sub_nonneg.mpr hy₀.2) hba.le,
        div_nonneg (sub_nonneg.mpr hy₀.1) hba.le,
        by rw [← add_div, sub_add_sub_cancel, div_self hba.ne'], ?_⟩
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
      field_simp [hba.ne']; ring

private lemma mem_convexHull_bdry_base {x t a b : ℝ} (hab : a ≤ b) {p : ℝ × ℝ} :
    p ∈ convexHull ℝ {(x, t), (0, a), (0, b)} ↔
      ∃ τ₀ ∈ Set.Icc a b, p ∈ segment ℝ (x, t) ((0 : ℝ), τ₀) := by
  rw [← convexJoin_singleton_segment, mem_convexJoin]
  simp only [Set.mem_singleton_iff]
  refine ⟨fun ⟨_, rfl, q, ⟨u, v, hu, hv, huv, hq⟩, hp⟩ ↦ ?_, fun ⟨τ₀, hτ₀, hp⟩ ↦ ?_⟩
  · subst hq
    have ha : u * a + v * a = a := by linear_combination a * huv
    have hb : u * b + v * b = b := by linear_combination b * huv
    refine ⟨u * a + v * b,
      ⟨by linarith [mul_le_mul_of_nonneg_left hab hv],
       by linarith [mul_le_mul_of_nonneg_left hab hu]⟩, ?_⟩
    simpa [Prod.smul_mk, smul_eq_mul] using hp
  · refine ⟨(x, t), rfl, (0, τ₀), ?_, hp⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · obtain rfl : τ₀ = a := le_antisymm hτ₀.2 hτ₀.1; exact left_mem_segment ℝ _ _
    · have hba : 0 < b - a := sub_pos.mpr hlt
      refine ⟨(b - τ₀) / (b - a), (τ₀ - a) / (b - a), div_nonneg (sub_nonneg.mpr hτ₀.2) hba.le,
        div_nonneg (sub_nonneg.mpr hτ₀.1) hba.le,
        by rw [← add_div, sub_add_sub_cancel, div_self hba.ne'], ?_⟩
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
      field_simp [hba.ne']; ring

/-- Decomposition of the 4-vertex equal-potential convex hull along the diagonal from $(0, 0)$ to
$(x, t)$ into an initial-base triangle and a boundary-base triangle. -/
private lemma convexHull_quad_eq_union {x t ym τm : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (hym : 0 ≤ ym) (hτm : 0 ≤ τm) (hτt : τm ≤ t) :
    convexHull ℝ {(x, t), (ym, 0), (0, τm), (0, 0)} =
      convexHull ℝ {(x, t), (0, 0), (ym, 0)} ∪
        convexHull ℝ {(x, t), (0, 0), (0, τm)} := by
  refine Subset.antisymm ?_ (union_subset
    (convexHull_mono (by intro q hq; rcases hq with rfl | rfl | rfl <;> simp))
    (convexHull_mono (by intro q hq; rcases hq with rfl | rfl | rfl <;> simp)))
  intro p hp
  rw [← convexJoin_segments, mem_convexJoin] at hp
  rcases hp with ⟨q₁, ⟨u₁, v₁, hu₁, hv₁, huv₁, rfl⟩, q₂, ⟨u₂, v₂, hu₂, hv₂, huv₂, rfl⟩,
    w₁, w₂, hw₁, hw₂, hw, rfl⟩
  set a := w₁ * u₁; set b := w₁ * v₁; set c := w₂ * u₂; set d := w₂ * v₂
  have ha : 0 ≤ a := mul_nonneg hw₁ hu₁
  have hb : 0 ≤ b := mul_nonneg hw₁ hv₁
  have hc : 0 ≤ c := mul_nonneg hw₂ hu₂
  have hd : 0 ≤ d := mul_nonneg hw₂ hv₂
  have habcd : a + b + c + d = 1 := by
    calc w₁ * u₁ + w₁ * v₁ + w₂ * u₂ + w₂ * v₂
      _ = w₁ * (u₁ + v₁) + w₂ * (u₂ + v₂) := by ring
      _ = 1 := by rw [huv₁, huv₂, mul_one, mul_one, hw]
  have hp_eq : w₁ • (u₁ • (x, t) + v₁ • (ym, (0 : ℝ))) +
      w₂ • (u₂ • ((0 : ℝ), τm) + v₂ • ((0 : ℝ), (0 : ℝ))) =
      (a * x + b * ym, a * t + c * τm) := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> ring
  rw [hp_eq]
  rcases le_or_gt (c * x * τm) (b * t * ym) with hside | hside
  · left
    rw [mem_convexHull_init_base hym]
    set v := a + c * (τm / t)
    have hv0 : 0 ≤ v := add_nonneg ha (mul_nonneg hc (div_nonneg hτm ht.le))
    have hct : c * (τm / t) ≤ c := mul_le_of_le_one_right hc ((div_le_one ht).mpr hτt)
    have hv1 : v ≤ 1 := by linarith
    rcases hv1.eq_or_lt with hveq | hvlt
    · have hb0 : b = 0 := le_antisymm (by linarith) hb
      have hcxτ : c * x * τm = 0 := le_antisymm (by simpa [hb0] using hside) (by positivity)
      refine ⟨0, ⟨le_rfl, hym⟩, 0, 1, le_rfl, zero_le_one, zero_add 1, ?_⟩
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, zero_mul, one_mul, zero_add]
      · calc x = v * x + b * ym := by rw [hveq, hb0, one_mul, zero_mul, add_zero]
          _ = a * x + b * ym := by
            have : c * (τm / t) * x = c * x * τm / t := by ring
            rw [add_mul, this, hcxτ, zero_div, add_zero]
      · calc t = v * t := by rw [hveq, one_mul]
          _ = a * t + c * τm := by dsimp [v]; field_simp [ht.ne']
    · have hs : 0 < 1 - v := sub_pos.mpr hvlt
      have hnum0 : 0 ≤ a * x + b * ym - v * x := by
        have : a * x + b * ym - v * x = (b * t * ym - c * x * τm) / t := by
          dsimp [v]; field_simp [ht.ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hside) ht.le
      have hnum1 : a * x + b * ym - v * x ≤ ym * (1 - v) := by
        have hax : a * x ≤ v * x :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx
        have hbv : b ≤ 1 - v := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hbv hym]
      refine ⟨(a * x + b * ym - v * x) / (1 - v),
        ⟨div_nonneg hnum0 hs.le, (div_le_iff₀ hs).mpr hnum1⟩,
        1 - v, v, hs.le, hv0, sub_add_cancel 1 v, ?_⟩
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
      · field_simp [hs.ne']; ring
      · dsimp [v]; field_simp [ht.ne']
  · right
    rw [mem_convexHull_bdry_base hτm]
    have hbty : 0 ≤ b * t * ym := mul_nonneg (mul_nonneg hb ht.le) hym
    have hx_pos : 0 < x := hx.lt_of_ne' fun h0 ↦ by rw [h0] at hside; linarith
    set u := a + b * ym / x
    have hu0 : 0 ≤ u := add_nonneg ha (div_nonneg (mul_nonneg hb hym) hx_pos.le)
    have hult : u < 1 := by
      have hlt' : b * ym / x < c * τm / t := (div_lt_div_iff₀ hx_pos ht).mpr (by linarith)
      have hct : c * τm / t ≤ c := (div_le_iff₀ ht).mpr (mul_le_mul_of_nonneg_left hτt hc)
      linarith
    have hs : 0 < 1 - u := sub_pos.mpr hult
    have hnum0 : 0 ≤ a * t + c * τm - u * t := by
      have : a * t + c * τm - u * t = (c * x * τm - b * t * ym) / x := by
        dsimp [u]; field_simp [hx_pos.ne']; ring
      rw [this]; exact div_nonneg (sub_nonneg.mpr hside.le) hx_pos.le
    have hnum1 : a * t + c * τm - u * t ≤ τm * (1 - u) := by
      have h1 : τm * (1 - u) - (a * t + c * τm - u * t) =
          (b + d) * τm + (b * ym / x) * (t - τm) := by
        have hbd : 1 - a - c = b + d := by linarith
        dsimp [u]; linear_combination τm * hbd
      nlinarith [div_nonneg (mul_nonneg hb hym) hx_pos.le, sub_nonneg.mpr hτt]
    refine ⟨(a * t + c * τm - u * t) / (1 - u),
      ⟨div_nonneg hnum0 hs.le, (div_le_iff₀ hs).mpr hnum1⟩,
      u, 1 - u, hu0, hs.le, add_sub_cancel u 1, ?_⟩
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
    · dsimp [u]; field_simp [hx_pos.ne']
    · field_simp [hs.ne']; ring

/-! ### 2. Pure Convex-Hull Intersection Helpers -/

private lemma init_tri_inter_eq_pt {x₁ x₂ t a₁ b₁ a₂ b₂ : ℝ} (ht : 0 < t) (hx : x₁ < x₂)
    (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (hsep : b₁ ≤ a₂) {p : ℝ × ℝ}
    (hp₁ : p ∈ convexHull ℝ {(x₁, t), (a₁, 0), (b₁, 0)})
    (hp₂ : p ∈ convexHull ℝ {(x₂, t), (a₂, 0), (b₂, 0)}) :
    p = (b₁, 0) ∧ b₁ = a₂ := by
  obtain ⟨y₁, hy₁, u₁, v₁, hu₁, hv₁, huv₁, hq₁⟩ := (mem_convexHull_init_base hab₁).mp hp₁
  obtain ⟨y₂, hy₂, u₂, v₂, hu₂, hv₂, huv₂, hq₂⟩ := (mem_convexHull_init_base hab₂).mp hp₂
  have ht₁ : p.2 = v₁ * t := by simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).2.symm
  have ht₂ : p.2 = v₂ * t := by simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).2.symm
  have hv : v₁ = v₂ := mul_right_cancel₀ ht.ne' (ht₁.symm.trans ht₂)
  have hu : u₁ = u₂ := by linarith
  have hx₁_eq : p.1 = u₁ * y₁ + v₁ * x₁ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).1.symm
  have hx₂_eq : p.1 = u₂ * y₂ + v₂ * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).1.symm
  have hv0 : v₁ = 0 := le_antisymm (le_of_not_gt fun hv_pos ↦ by
    rw [← hu, ← hv] at hx₂_eq
    nlinarith [mul_lt_mul_of_pos_left hx hv_pos, hy₁.2, hy₂.1]) hv₁
  obtain rfl : v₂ = 0 := by linarith
  obtain rfl : u₁ = 1 := by linarith
  obtain rfl : u₂ = 1 := by linarith
  subst hv0
  simp only [one_mul, zero_mul, add_zero] at hx₁_eq hx₂_eq
  exact ⟨Prod.ext (by linarith [hy₁.2, hy₂.1]) (by simp [ht₁]), by linarith [hy₁.2, hy₂.1]⟩

private lemma bdry_tri_inter_eq_pt {x₁ x₂ t c₁ d₁ c₂ d₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ < x₂)
    (hcd₁ : c₁ ≤ d₁) (hcd₂ : c₂ ≤ d₂) (hsep : d₂ ≤ c₁) (hd₂t : d₂ < t) {p : ℝ × ℝ}
    (hp₁ : p ∈ convexHull ℝ {(x₁, t), (0, c₁), (0, d₁)})
    (hp₂ : p ∈ convexHull ℝ {(x₂, t), (0, c₂), (0, d₂)}) :
    p = (0, d₂) ∧ c₁ = d₂ := by
  obtain ⟨τ₁, hτ₁, u₁, v₁, hu₁, hv₁, huv₁, hq₁⟩ := (mem_convexHull_bdry_base hcd₁).mp hp₁
  obtain ⟨τ₂, hτ₂, u₂, v₂, hu₂, hv₂, huv₂, hq₂⟩ := (mem_convexHull_bdry_base hcd₂).mp hp₂
  have hx₁_eq : p.1 = u₁ * x₁ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).1.symm
  have hx₂_eq : p.1 = u₂ * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).1.symm
  have ht₁_eq : p.2 = u₁ * t + v₁ * τ₁ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).2.symm
  have ht₂_eq : p.2 = u₂ * t + v₂ * τ₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).2.symm
  have hv₁' : v₁ = 1 - u₁ := by linarith
  have hv₂' : v₂ = 1 - u₂ := by linarith
  have h1 : (1 - u₁) * d₂ ≤ (1 - u₁) * τ₁ :=
    mul_le_mul_of_nonneg_left (hsep.trans hτ₁.1) (by linarith)
  have hlo : u₁ * t + (1 - u₁) * d₂ ≤ p.2 := by rw [ht₁_eq, hv₁']; linarith
  have h2 : (1 - u₂) * τ₂ ≤ (1 - u₂) * d₂ :=
    mul_le_mul_of_nonneg_left hτ₂.2 (by linarith)
  have hhi : p.2 ≤ u₂ * t + (1 - u₂) * d₂ := by rw [ht₂_eq, hv₂']; linarith
  have hu₂0 : u₂ = 0 := le_antisymm (le_of_not_gt fun hu₂_pos ↦ by
    have hu_lt : u₂ < u₁ := lt_of_mul_lt_mul_right
      (by linarith [mul_lt_mul_of_pos_left hx hu₂_pos] : u₂ * x₁ < u₁ * x₁) hx₁.le
    nlinarith [mul_pos (sub_pos.mpr hu_lt) (sub_pos.mpr hd₂t)]) hu₂
  obtain rfl : u₁ = 0 := le_antisymm (by nlinarith [hx₁_eq, hx₂_eq, hu₂0]) hu₁
  obtain rfl : v₁ = 1 := by linarith
  obtain rfl : v₂ = 1 := by linarith
  subst hu₂0
  simp only [zero_mul, one_mul, zero_add] at hx₁_eq ht₁_eq ht₂_eq
  exact ⟨Prod.ext hx₁_eq (by linarith [hτ₁.1, hτ₂.2]),
    le_antisymm (by linarith [hτ₁.1, hτ₂.2]) hsep⟩

private lemma bdry_init_inter_eq_origin {x₁ x₂ t c₁ d₁ a₂ b₂ : ℝ} (ht : 0 < t) (hx₁ : 0 ≤ x₁)
    (hx : x₁ < x₂) (hc₁ : 0 ≤ c₁) (hcd₁ : c₁ ≤ d₁) (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂) {p : ℝ × ℝ}
    (hp₁ : p ∈ convexHull ℝ {(x₁, t), (0, c₁), (0, d₁)})
    (hp₂ : p ∈ convexHull ℝ {(x₂, t), (a₂, 0), (b₂, 0)}) :
    p = (0, 0) ∧ c₁ = 0 ∧ a₂ = 0 := by
  obtain ⟨τ₁, hτ₁, u₁, v₁, hu₁, hv₁, huv₁, hq₁⟩ := (mem_convexHull_bdry_base hcd₁).mp hp₁
  obtain ⟨y₂, hy₂, u₂, v₂, hu₂, hv₂, huv₂, hq₂⟩ := (mem_convexHull_init_base hab₂).mp hp₂
  have hx₁_eq : p.1 = u₁ * x₁ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).1.symm
  have ht₁_eq : p.2 = u₁ * t + v₁ * τ₁ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₁).2.symm
  have hx₂_eq : p.1 = u₂ * y₂ + v₂ * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).1.symm
  have ht₂_eq : p.2 = v₂ * t := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq₂).2.symm
  have hτ0 : 0 ≤ τ₁ := hc₁.trans hτ₁.1
  have hy0 : 0 ≤ y₂ := ha₂.trans hy₂.1
  have h1 : t * p.1 ≤ x₁ * p.2 := by rw [hx₁_eq, ht₁_eq]; nlinarith [mul_nonneg hv₁ hτ0]
  have h2 : x₂ * p.2 ≤ t * p.1 := by rw [hx₂_eq, ht₂_eq]; nlinarith [mul_nonneg hu₂ hy0]
  have hp20 : p.2 = 0 := le_antisymm (le_of_not_gt fun hp2_pos ↦ by
    linarith [mul_lt_mul_of_pos_right hx hp2_pos]) (by rw [ht₂_eq]; positivity)
  have hp10 : p.1 = 0 := mul_right_cancel₀ ht.ne' (by nlinarith [hp20])
  obtain rfl : v₂ = 0 := mul_right_cancel₀ ht.ne' (by linarith [ht₂_eq, hp20])
  obtain rfl : u₂ = 1 := by linarith
  obtain rfl : u₁ = 0 := mul_right_cancel₀ ht.ne'
    (le_antisymm (by linarith [ht₁_eq, hp20, mul_nonneg hv₁ hτ0])
      (mul_le_mul_of_nonneg_right hu₁ ht.le))
  obtain rfl : v₁ = 1 := by linarith
  have hy₂0 : y₂ = 0 := by simpa using hx₂_eq.symm.trans hp10
  have hτ₁0 : τ₁ = 0 := by simpa using ht₁_eq.symm.trans hp20
  exact ⟨Prod.ext hp10 hp20, le_antisymm (hτ₁0 ▸ hτ₁.1) hc₁, le_antisymm (hy₂0 ▸ hy₂.1) ha₂⟩

section BasicProperties

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

/-- At $x = 0$ in the boundary regime $G(0, t) < F(0, t)$ ($t \ge 0$), $\Delta(0, t)$ collapses to
the singleton $\{(0, t)\}$. -/
theorem charTriangle_zero_of_bdry_lt (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
    (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
    (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
    (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (hlt : bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t) :
    charTriangle ρ₀ u₀ ρ_b u_b 0 t = {(0, t)} := by
  rw [charTriangle_of_bdry_lt hlt,
    tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht,
    tauMax_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht]
  simp [convexHull_singleton]

/-- Segment-union characterization of $\Delta(x, t)$ in the interior initial regime
$F(x, t) < G(x, t)$ with $x \ne 0$. -/
theorem mem_charTriangle_of_init_lt_pos_iff (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
    (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
    (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0)) {x t : ℝ} (hx : x ≠ 0)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t) {p : ℝ × ℝ} :
    p ∈ charTriangle ρ₀ u₀ ρ_b u_b x t ↔
      ∃ y₀ ∈ Set.Icc (yMin ρ₀ u₀ x t) (yMax ρ₀ u₀ x t),
        p ∈ segment ℝ (y₀, (0 : ℝ)) (x, t) := by
  rw [charTriangle_of_init_lt_pos hx hlt,
    mem_convexHull_init_base (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)]

/-- Segment-union characterization of $\Delta(0, t)$ in the sticky-boundary initial regime
$F(0, t) < G(0, t)$. -/
theorem mem_charTriangle_zero_of_init_lt_iff (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
    (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
    (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0)) {t : ℝ}
    (hlt : initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t) {p : ℝ × ℝ} :
    p ∈ charTriangle ρ₀ u₀ ρ_b u_b 0 t ↔
      ∃ y₀ ∈ Set.Icc (0 : ℝ) (yMax ρ₀ u₀ 0 t),
        p ∈ segment ℝ (y₀, (0 : ℝ)) ((0 : ℝ), t) := by
  rw [charTriangle_zero_of_init_lt hlt,
    mem_convexHull_init_base (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t)]

/-- Segment-union characterization of $\Delta(x, t)$ in the boundary regime
$G(x, t) < F(x, t)$ for $x \ge 0$. -/
theorem mem_charTriangle_of_bdry_lt_iff (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
    (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
    (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
    (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0)) {x t : ℝ} (hx : 0 ≤ x)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) {p : ℝ × ℝ} :
    p ∈ charTriangle ρ₀ u₀ ρ_b u_b x t ↔
      ∃ τ₀ ∈ Set.Icc (tauMin ρ_b u_b x t) (tauMax ρ_b u_b x t),
        p ∈ segment ℝ (x, t) ((0 : ℝ), τ₀) := by
  rw [charTriangle_of_bdry_lt hlt,
    mem_convexHull_bdry_base (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hx t)]

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

/-- Segment-union characterization of $\Delta(x, t)$ in the equal-potential regime
$F(x, t) = G(x, t)$ for $x \ge 0$ and $t > 0$. -/
theorem mem_charTriangle_of_eq_iff {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t) {p : ℝ × ℝ} :
    p ∈ charTriangle ρ₀ u₀ ρ_b u_b x t ↔
      (∃ y₀ ∈ Set.Icc (0 : ℝ) (yMax ρ₀ u₀ x t), p ∈ segment ℝ (y₀, (0 : ℝ)) (x, t)) ∨
        (∃ τ₀ ∈ Set.Icc (0 : ℝ) (tauMax ρ_b u_b x t), p ∈ segment ℝ (x, t) ((0 : ℝ), τ₀)) := by
  have hym := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hτm := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t
  have hτt := tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
  rw [charTriangle_of_eq heq, convexHull_quad_eq_union hx ht hym hτm hτt,
    Set.mem_union, mem_convexHull_init_base hym, mem_convexHull_bdry_base hτm]

/-- For $x \ge 0$ and $t \ge 0$, every characteristic triangle $\Delta(x, t)$ is contained in
$[0, \infty) \times [0, t]$. -/
theorem charTriangle_subset_Ici_prod_Icc {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    charTriangle ρ₀ u₀ ρ_b u_b x t ⊆ Set.Ici 0 ×ˢ Set.Icc 0 t := by
  have hconv : Convex ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) t) :=
    (convex_Ici 0).prod (convex_Icc 0 t)
  have hymin : 0 ≤ yMin ρ₀ u₀ x t := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hymax : 0 ≤ yMax ρ₀ u₀ x t := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hymax0 : 0 ≤ yMax ρ₀ u₀ 0 t := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t
  have hτmin : 0 ≤ tauMin ρ_b u_b x t :=
    tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t
  have hτmax : 0 ≤ tauMax ρ_b u_b x t :=
    tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t
  have hτmax_le : tauMax ρ_b u_b x t ≤ t :=
    tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  have hτmin_le : tauMin ρ_b u_b x t ≤ t :=
    (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).trans hτmax_le
  rw [charTriangle_def]
  split_ifs <;> refine convexHull_min ?_ hconv
  · rintro p (rfl | rfl | rfl)
    exacts [⟨le_rfl, ht, le_rfl⟩, ⟨le_rfl, le_rfl, ht⟩, ⟨hymax0, le_rfl, ht⟩]
  · rintro p (rfl | rfl | rfl)
    exacts [⟨hx, ht, le_rfl⟩, ⟨hymin, le_rfl, ht⟩, ⟨hymax, le_rfl, ht⟩]
  · rintro p (rfl | rfl | rfl)
    exacts [⟨hx, ht, le_rfl⟩, ⟨le_rfl, hτmin, hτmin_le⟩, ⟨le_rfl, hτmax, hτmax_le⟩]
  · rintro p (rfl | rfl | rfl | rfl)
    exacts [⟨hx, ht, le_rfl⟩, ⟨hymax, le_rfl, ht⟩, ⟨le_rfl, hτmax, hτmax_le⟩, ⟨le_rfl, le_rfl, ht⟩]

/-! ### 3. Equal-Time Non-Intersection of Characteristic Triangles -/

/-- At any fixed $t > 0$ and $0 \le x_1 < x_2$, the intersection
$\Delta(x_1, t) \cap \Delta(x_2, t)$ contains at most one point, and any common point lies on the
parabolic boundary $(\{0\} \times [0, \infty)) \cup ([0, \infty) \times \{0\})$. -/
theorem subsingleton_and_boundary_of_charTriangle_inter_lt {t x₁ x₂ : ℝ} (ht : 0 < t)
    (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂) :
    (charTriangle ρ₀ u₀ ρ_b u_b x₁ t ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t).Subsingleton ∧
      ∀ p ∈ charTriangle ρ₀ u₀ ρ_b u_b x₁ t ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t,
        p.1 = 0 ∨ p.2 = 0 := by
  have hx₂ : 0 < x₂ := hx₁.trans_lt hx
  have hmono : bdryPotential ρ_b u_b x₁ t - initPotential ρ₀ u₀ x₁ t ≤
      bdryPotential ρ_b u_b x₂ t - initPotential ρ₀ u₀ x₂ t := sub_le_sub
    (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
      hx₁ hx₂.le hx.le)
    (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx.le)
  suffices hsub : ∃ q : ℝ × ℝ, (q.1 = 0 ∨ q.2 = 0) ∧
      charTriangle ρ₀ u₀ ρ_b u_b x₁ t ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t ⊆ {q} by
    rcases hsub with ⟨q, hq0, hsub⟩
    exact ⟨Set.subsingleton_singleton.anti hsub,
      fun p hp ↦ (Set.mem_singleton_iff.mp (hsub hp)) ▸ hq0⟩
  have hymin₁ := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t
  have hymax₁ := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t
  have hymin₂ := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t
  have hymax₂ := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t
  have hyle₁ := yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t
  have hyle₂ := yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t
  have hysep := yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx t
  have hτmin₁ := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t
  have hτmax₁ := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t
  have hτmin₂ := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂.le t
  have hτmax₂ := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂.le t
  have hτle₁ := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t
  have hτle₂ := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂.le t
  have hτsep := tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hx₁ hx t
  have hτlt₂ := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ ht
  have hτle_t₁ := tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht.le
  rcases lt_trichotomy (initPotential ρ₀ u₀ x₁ t) (bdryPotential ρ_b u_b x₁ t) with
    hF₁lt | hF₁eq | hG₁lt
  · have hF₂lt : initPotential ρ₀ u₀ x₂ t < bdryPotential ρ_b u_b x₂ t := by linarith
    refine ⟨(yMax ρ₀ u₀ x₁ t, 0), Or.inr rfl, fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
    rw [charTriangle_of_init_lt_pos hx₂.ne' hF₂lt] at hp₂
    rcases hx₁.eq_or_lt with rfl | hx₁_pos
    · rw [charTriangle_zero_of_init_lt hF₁lt] at hp₁
      exact (init_tri_inter_eq_pt ht hx hymax₁ hyle₂ hysep hp₁ hp₂).1
    · rw [charTriangle_of_init_lt_pos hx₁_pos.ne' hF₁lt] at hp₁
      exact (init_tri_inter_eq_pt ht hx hyle₁ hyle₂ hysep hp₁ hp₂).1
  · rcases lt_trichotomy (initPotential ρ₀ u₀ x₂ t) (bdryPotential ρ_b u_b x₂ t) with
      hF₂lt | hF₂eq | hG₂lt
    · refine ⟨(yMax ρ₀ u₀ x₁ t, 0), Or.inr rfl, fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
      rw [charTriangle_of_eq hF₁eq, convexHull_quad_eq_union hx₁ ht hymax₁ hτmax₁ hτle_t₁] at hp₁
      rw [charTriangle_of_init_lt_pos hx₂.ne' hF₂lt] at hp₂
      rcases hp₁ with hp₁_i | hp₁_b
      · exact (init_tri_inter_eq_pt ht hx hymax₁ hyle₂ hysep hp₁_i hp₂).1
      · obtain ⟨hp0, _, hy₂0⟩ :=
          bdry_init_inter_eq_origin ht hx₁ hx le_rfl hτmax₁ hymin₂ hyle₂ hp₁_b hp₂
        simp [hp0, le_antisymm (hysep.trans_eq hy₂0) hymax₁]
    · have hmem₁ : x₁ ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
        mem_equalPotentialSet_iff.mpr ⟨hx₁, hF₁eq⟩
      have hmem₂ : x₂ ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
        mem_equalPotentialSet_iff.mpr ⟨hx₂.le, hF₂eq⟩
      have hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty := by
        rw [interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le, equalLeft_def, equalRight_def]
        have hK := isCompact_equalPotentialSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
        exact ⟨⟨x₁, hmem₁⟩, (csInf_le hK.bddBelow hmem₁).trans_lt
          (hx.trans_le (le_csSup hK.bddAbove hmem₂))⟩
      have hl_pos := (initPotential_eq_zero_and_bdryPotential_eq_zero_of_mem_equalPotentialSet
        hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        ht hint).1
      have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le ⟨x₁, hmem₁⟩
      have hx₁_Icc : x₁ ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
        hIcc ▸ hmem₁
      have hx₂_Icc : x₂ ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
        hIcc ▸ hmem₂
      have hx₁_pos : 0 < x₁ := hl_pos.trans_le hx₁_Icc.1
      have hym₁0 : yMax ρ₀ u₀ x₁ t = 0 :=
        (yMin_eq_zero_and_yMax_eq_zero_on_Ico_equalPotentialSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint x₁
          ⟨hx₁_Icc.1, hx.trans_le hx₂_Icc.2⟩).2
      have hτm₂0 : tauMax ρ_b u_b x₂ t = 0 :=
        (tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint x₂
          ⟨hx₁_Icc.1.trans_lt hx, hx₂_Icc.2⟩).2
      refine ⟨(0, 0), Or.inl rfl, fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
      rw [charTriangle_of_eq hF₁eq, convexHull_quad_eq_union hx₁ ht hymax₁ hτmax₁ hτle_t₁] at hp₁
      rw [charTriangle_of_eq hF₂eq,
        convexHull_quad_eq_union hx₂.le ht hymax₂ hτmax₂ hτlt₂.le] at hp₂
      rcases hp₁ with hp₁_i | hp₁_b <;> rcases hp₂ with hp₂_i | hp₂_b
      · simpa [hym₁0] using
          (init_tri_inter_eq_pt ht hx hymax₁ hymax₂ (le_of_eq hym₁0) hp₁_i hp₂_i).1
      · have hp₁_seg : p ∈ convexHull ℝ {(x₁, t), (0, 0), (0, 0)} := by simpa [hym₁0] using hp₁_i
        simpa [hτm₂0] using
          (bdry_tri_inter_eq_pt hx₁_pos hx le_rfl hτmax₂ (le_of_eq hτm₂0) hτlt₂ hp₁_seg hp₂_b).1
      · exact (bdry_init_inter_eq_origin ht hx₁ hx le_rfl hτmax₁ le_rfl hymax₂ hp₁_b hp₂_i).1
      · simpa [hτm₂0] using
          (bdry_tri_inter_eq_pt hx₁_pos hx hτmax₁ hτmax₂ (le_of_eq hτm₂0) hτlt₂ hp₁_b hp₂_b).1
    · linarith
  · rcases hx₁.eq_or_lt with rfl | hx₁_pos
    · refine ⟨(0, t), Or.inl rfl, fun p ⟨hp₁, _⟩ ↦ ?_⟩
      rwa [charTriangle_zero_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
        hG₁lt] at hp₁
    · rcases lt_trichotomy (initPotential ρ₀ u₀ x₂ t) (bdryPotential ρ_b u_b x₂ t) with
        hF₂lt | hF₂eq | hG₂lt
      · refine ⟨(0, 0), Or.inl rfl, fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
        rw [charTriangle_of_bdry_lt hG₁lt] at hp₁
        rw [charTriangle_of_init_lt_pos hx₂.ne' hF₂lt] at hp₂
        exact (bdry_init_inter_eq_origin ht hx₁_pos.le hx hτmin₁ hτle₁ hymin₂ hyle₂ hp₁ hp₂).1
      · refine ⟨(0, tauMax ρ_b u_b x₂ t), Or.inl rfl, fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
        rw [charTriangle_of_bdry_lt hG₁lt] at hp₁
        rw [charTriangle_of_eq hF₂eq,
          convexHull_quad_eq_union hx₂.le ht hymax₂ hτmax₂ hτlt₂.le] at hp₂
        rcases hp₂ with hp₂_i | hp₂_b
        · obtain ⟨hp0, hτ₁0, _⟩ :=
            bdry_init_inter_eq_origin ht hx₁_pos.le hx hτmin₁ hτle₁ le_rfl hymax₂ hp₁ hp₂_i
          simp [hp0, le_antisymm (hτsep.trans_eq hτ₁0) hτmax₂]
        · exact (bdry_tri_inter_eq_pt hx₁_pos hx hτle₁ hτmax₂ hτsep hτlt₂ hp₁ hp₂_b).1
      · refine ⟨(0, tauMax ρ_b u_b x₂ t), Or.inl rfl, fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
        rw [charTriangle_of_bdry_lt hG₁lt] at hp₁
        rw [charTriangle_of_bdry_lt hG₂lt] at hp₂
        exact (bdry_tri_inter_eq_pt hx₁_pos hx hτle₁ hτle₂ hτsep hτlt₂ hp₁ hp₂).1

/-- For fixed $t > 0$ and distinct $x_1, x_2 \ge 0$, $\Delta(x_1, t) \cap \Delta(x_2, t)$ is
disjoint from $(0, \infty)^2$ and contains at most a single point. -/
theorem subsingleton_charTriangle_inter_boundary_of_ne {t x₁ x₂ : ℝ} (ht : 0 < t)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hne : x₁ ≠ x₂) :
    (charTriangle ρ₀ u₀ ρ_b u_b x₁ t ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t).Subsingleton ∧
      charTriangle ρ₀ u₀ ρ_b u_b x₁ t ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t ∩
        (Set.Ioi 0 ×ˢ Set.Ioi 0) = ∅ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨hsub, hbd⟩ := subsingleton_and_boundary_of_charTriangle_inter_lt hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hx₁ hlt
    refine ⟨hsub, Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hp, hp_int⟩ ↦ ?_⟩
    rcases hbd p hp with h0 | h0 <;> linarith [Set.mem_Ioi.mp hp_int.1, Set.mem_Ioi.mp hp_int.2]
  · obtain ⟨hsub, hbd⟩ := subsingleton_and_boundary_of_charTriangle_inter_lt hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hx₂ hgt
    rw [Set.inter_comm]
    refine ⟨hsub, Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hp, hp_int⟩ ↦ ?_⟩
    rcases hbd p hp with h0 | h0 <;> linarith [Set.mem_Ioi.mp hp_int.1, Set.mem_Ioi.mp hp_int.2]

/-- For fixed $t > 0$ and distinct $x_1, x_2 > 0$, the characteristic triangles $\Delta(x_1, t)$
and $\Delta(x_2, t)$ are disjoint in $(0, \infty)^2$. -/
theorem disjoint_charTriangle_interior_of_pos {t x₁ x₂ : ℝ} (ht : 0 < t) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (hne : x₁ ≠ x₂) :
    charTriangle ρ₀ u₀ ρ_b u_b x₁ t ∩ charTriangle ρ₀ u₀ ρ_b u_b x₂ t ∩
      (Set.Ioi 0 ×ˢ Set.Ioi 0) = ∅ :=
  (subsingleton_charTriangle_inter_boundary_of_ne hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hx₁.le hx₂.le hne).2

/-- For fixed $t > 0$ and $x_1 > 0$, the characteristic triangles $\Delta(0, t)$ and
$\Delta(x_1, t)$ are disjoint in $(0, \infty)^2$. -/
theorem disjoint_charTriangle_zero_interior {t x₁ : ℝ} (ht : 0 < t) (hx₁ : 0 < x₁) :
    charTriangle ρ₀ u₀ ρ_b u_b 0 t ∩ charTriangle ρ₀ u₀ ρ_b u_b x₁ t ∩
      (Set.Ioi 0 ×ˢ Set.Ioi 0) = ∅ :=
  (subsingleton_charTriangle_inter_boundary_of_ne hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht le_rfl hx₁.le hx₁.ne).2

/-! ### 4. Domain Covering by Characteristic Triangles -/

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd in
private lemma exists_gt_of_mem_nhdsGT {a : ℝ} {P : ℝ → Prop} (h : {z | P z} ∈ 𝓝[>] a) :
    ∃ m > a, ∀ z ∈ Set.Ioo a m, P z := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨a + δ / 2, by linarith, fun z hz ↦ hb ?_ hz.1⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]; linarith [hz.2]

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd in
private lemma exists_lt_of_mem_nhdsLT {a : ℝ} {P : ℝ → Prop} (h : {z | P z} ∈ 𝓝[<] a) :
    ∃ m < a, ∀ z ∈ Set.Ioo m a, P z := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨a - δ / 2, by linarith, fun z hz ↦ hb ?_ hz.2⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz.2)]; linarith [hz.1]

omit hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd in
private lemma mem_charTriangle_of_init_slice {t₀ zR X T : ℝ} (ht₀ : 0 < t₀) (hzR : 0 ≤ zR)
    (hT0 : 0 ≤ T) (hTt : T < t₀)
    (hinit : ∀ z > zR, initPotential ρ₀ u₀ z t₀ < bdryPotential ρ_b u_b z t₀)
    (hXgt : (T / t₀) * zR + (1 - T / t₀) * yMax ρ₀ u₀ zR t₀ < X) :
    ∃ z > zR, (X, T) ∈ charTriangle ρ₀ u₀ ρ_b u_b z t₀ := by
  set c := T / t₀
  have hc0 : 0 ≤ c := div_nonneg hT0 ht₀.le
  have hc1 : 0 < 1 - c := sub_pos.mpr ((div_lt_one ht₀).mpr hTt)
  let φMax : ℝ → ℝ := fun z ↦ c * z + (1 - c) * yMax ρ₀ u₀ z t₀
  let φMin : ℝ → ℝ := fun z ↦ c * z + (1 - c) * yMin ρ₀ u₀ z t₀
  have hmono : Monotone φMax := fun z₁ z₂ hz ↦ add_le_add (mul_le_mul_of_nonneg_left hz hc0)
    (mul_le_mul_of_nonneg_left
      (monotone_yMax_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t₀ hz) hc1.le)
  let S : Set ℝ := {z | zR < z ∧ X ≤ φMax z}
  have hS_ne : S.Nonempty := by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_yMin_atTop hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd t₀).eventually_gt_atTop (X / (1 - c)))
    set z := max (zR + 1) M
    have hzR_lt : zR < z := (lt_add_one zR).trans_le (le_max_left _ _)
    have hz_pos : 0 < z := hzR.trans_lt hzR_lt
    have hy : X < (1 - c) * yMin ρ₀ u₀ z t₀ := by
      linarith [(div_lt_iff₀ hc1).mp (hM z (le_max_right _ _))]
    have hyle := yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t₀
    exact ⟨z, hzR_lt, by dsimp [φMax]; nlinarith [mul_nonneg hc0 hz_pos.le]⟩
  have hS_bdd : BddBelow S := ⟨zR, fun _ hz ↦ hz.1.le⟩
  set z₁ := sInf S
  have hlim_gt : ∀ z₀, Tendsto φMax (𝓝[>] z₀) (𝓝 (φMax z₀)) := fun z₀ ↦
    ((continuous_const.mul continuous_id).tendsto z₀ |>.mono_left nhdsWithin_le_nhds).add
      ((tendsto_yMax_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z₀ t₀).const_mul (1 - c))
  have hzR_lt : zR < z₁ := by
    obtain ⟨m, hm, hI⟩ := exists_gt_of_mem_nhdsGT ((tendsto_order.mp (hlim_gt zR)).2 X hXgt)
    exact hm.trans_le (le_csInf hS_ne fun z hz ↦
      le_of_not_gt fun hzm ↦ (hI z ⟨hz.1, hzm⟩).not_ge hz.2)
  have hX_le : X ≤ φMax z₁ := by
    by_contra! hlt
    obtain ⟨m, hm, hI⟩ := exists_gt_of_mem_nhdsGT ((tendsto_order.mp (hlim_gt z₁)).2 X hlt)
    refine hm.not_ge (le_csInf hS_ne fun z hz ↦ ?_)
    rcases le_or_gt z z₁ with hzz | hzz
    · exact False.elim (((hmono hzz).trans_lt hlt).not_ge hz.2)
    · exact le_of_not_gt fun hzm ↦ (hI z ⟨hzz, hzm⟩).not_ge hz.2
  have hMin_le : φMin z₁ ≤ X := by
    by_contra! hgt
    have hlim_lt : Tendsto φMax (𝓝[<] z₁) (𝓝 (φMin z₁)) :=
      ((continuous_const.mul continuous_id).tendsto z₁ |>.mono_left nhdsWithin_le_nhds).add
        ((tendsto_yMax_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z₁ t₀).const_mul (1 - c))
    have hev : {z | z ∈ Set.Ioo zR z₁ ∧ X < φMax z} ∈ 𝓝[<] z₁ :=
      Filter.inter_mem (Ioo_mem_nhdsLT hzR_lt) ((tendsto_order.mp hlim_lt).1 X hgt)
    obtain ⟨z, hz1, hz2⟩ := Filter.nonempty_of_mem hev
    exact hz1.2.not_ge (csInf_le hS_bdd ⟨hz1.1, hz2.le⟩)
  have hz₁_pos : 0 < z₁ := hzR.trans_lt hzR_lt
  refine ⟨z₁, hzR_lt, ?_⟩
  rw [charTriangle_of_init_lt_pos hz₁_pos.ne' (hinit z₁ hzR_lt),
    mem_convexHull_init_base (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z₁ t₀)]
  refine ⟨(X - c * z₁) / (1 - c), ⟨?_, ?_⟩, 1 - c, c, hc1.le, hc0, sub_add_cancel 1 c, ?_⟩
  · exact (le_div_iff₀ hc1).mpr (by dsimp [φMin] at hMin_le; linarith)
  · exact (div_le_iff₀ hc1).mpr (by dsimp [φMax] at hX_le; linarith)
  · ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
    · field_simp [hc1.ne']; ring
    · exact div_mul_cancel₀ T ht₀.ne'

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd in
private lemma mem_charTriangle_of_bdry_slice {t₀ l₀ X T : ℝ} (ht₀ : 0 < t₀) (hX0 : 0 ≤ X)
    (hXl : X < l₀) (hTt : T < t₀)
    (hbdry : ∀ z ∈ Set.Ioo 0 l₀, bdryPotential ρ_b u_b z t₀ < initPotential ρ₀ u₀ z t₀)
    (hTgt : (X / l₀) * t₀ + (1 - X / l₀) * tauMax ρ_b u_b l₀ t₀ < T) :
    ∃ z ∈ Set.Ioo X l₀, (X, T) ∈ charTriangle ρ₀ u₀ ρ_b u_b z t₀ := by
  have hl₀ : 0 < l₀ := hX0.trans_lt hXl
  let ψMax : ℝ → ℝ := fun z ↦ (X / z) * t₀ + (1 - X / z) * tauMax ρ_b u_b z t₀
  let ψMin : ℝ → ℝ := fun z ↦ (X / z) * t₀ + (1 - X / z) * tauMin ρ_b u_b z t₀
  have hψ_anti : AntitoneOn ψMax (Set.Ioi X) := by
    intro z₁ hz₁ z₂ hz₂ hz
    have hz₁_pos : 0 < z₁ := hX0.trans_lt hz₁
    have hz₂_pos : 0 < z₂ := hX0.trans_lt hz₂
    have hdiv : X / z₂ ≤ X / z₁ := div_le_div_of_nonneg_left hX0 hz₁_pos hz
    have h1 : 0 ≤ 1 - X / z₁ := sub_nonneg.mpr ((div_le_one hz₁_pos).mpr hz₁.le)
    have hτle : tauMax ρ_b u_b z₂ t₀ ≤ tauMax ρ_b u_b z₁ t₀ :=
      antitoneOn_tauMax_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₀
        hz₁_pos.le hz₂_pos.le hz
    have hτt1 : tauMax ρ_b u_b z₁ t₀ ≤ t₀ :=
      tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz₁_pos.le ht₀.le
    have hrewrite : ∀ z, ψMax z = t₀ - (1 - X / z) * (t₀ - tauMax ρ_b u_b z t₀) := fun z ↦ by
      dsimp [ψMax]; ring
    rw [hrewrite z₁, hrewrite z₂]
    linarith [mul_le_mul (by linarith : 1 - X / z₁ ≤ 1 - X / z₂)
      (by linarith : t₀ - tauMax ρ_b u_b z₁ t₀ ≤ t₀ - tauMax ρ_b u_b z₂ t₀)
      (sub_nonneg.mpr hτt1) (by linarith)]
  let S : Set ℝ := {z ∈ Set.Ioo X l₀ | T ≤ ψMax z}
  have hS_ne : S.Nonempty := by
    rcases hX0.eq_or_lt with rfl | hX_pos
    · have hlim0 : Tendsto (fun z ↦ tauMax ρ_b u_b z t₀) (𝓝[>] 0) (𝓝 t₀) := by
        simpa [tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le] using
          tendsto_tauMax_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht₀.le
      have hev : Set.Ioo 0 l₀ ∩ {z | T < tauMax ρ_b u_b z t₀} ∈ 𝓝[>] (0 : ℝ) :=
        Filter.inter_mem (Ioo_mem_nhdsGT hl₀) ((tendsto_order.mp hlim0).1 T hTt)
      obtain ⟨z, hzI, hzT⟩ := Filter.nonempty_of_mem hev
      exact ⟨z, hzI, by simpa [ψMax] using le_of_lt hzT⟩
    · have hlimX : Tendsto (fun z : ℝ ↦ (X / z) * t₀) (𝓝[>] X) (𝓝 t₀) := by
        have hcont : ContinuousAt (fun z : ℝ ↦ (X / z) * t₀) X :=
          (continuousAt_const.div continuousAt_id hX_pos.ne').mul continuousAt_const
        simpa [div_self hX_pos.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hev : Set.Ioo X l₀ ∩ {z | T < (X / z) * t₀} ∈ 𝓝[>] X :=
        Filter.inter_mem (Ioo_mem_nhdsGT hXl) ((tendsto_order.mp hlimX).1 T hTt)
      obtain ⟨z, hzI, hzT⟩ := Filter.nonempty_of_mem hev
      change T < (X / z) * t₀ at hzT
      have hz_pos : 0 < z := hX_pos.trans hzI.1
      have h1 : 0 ≤ 1 - X / z := sub_nonneg.mpr ((div_le_one hz_pos).mpr hzI.1.le)
      have hτ0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz_pos.le t₀
      exact ⟨z, hzI, by dsimp [ψMax]; linarith [mul_nonneg h1 hτ0]⟩
  have hS_bdd : BddAbove S := ⟨l₀, fun _ hz ↦ hz.1.2.le⟩
  set z₁ := sSup S
  have hz₁_gt : X < z₁ := by
    rcases hS_ne with ⟨z₀, hz₀⟩
    exact hz₀.1.1.trans_le (le_csSup hS_bdd hz₀)
  have hz₁_pos : 0 < z₁ := hX0.trans_lt hz₁_gt
  have hlim_lt : ∀ z > 0, Tendsto ψMax (𝓝[<] z) (𝓝 (ψMax z)) := fun z hz ↦ by
    have hc1 : ContinuousAt (fun w : ℝ ↦ (X / w) * t₀) z :=
      (continuousAt_const.div continuousAt_id hz.ne').mul continuousAt_const
    have hc2 : ContinuousAt (fun w : ℝ ↦ 1 - X / w) z :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id hz.ne')
    exact (hc1.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).mul
        (tendsto_tauMax_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz ht₀.le))
  have hz₁_lt : z₁ < l₀ := by
    obtain ⟨m, hm, hI⟩ := exists_lt_of_mem_nhdsLT ((tendsto_order.mp (hlim_lt l₀ hl₀)).2 T hTgt)
    exact (csSup_le hS_ne fun z hz ↦
      le_of_not_gt fun hmz ↦ (hI z ⟨hmz, hz.1.2⟩).not_ge hz.2).trans_lt hm
  have hT_le : T ≤ ψMax z₁ := by
    by_contra! hlt
    obtain ⟨m, hm, hI⟩ := exists_lt_of_mem_nhdsLT ((tendsto_order.mp (hlim_lt z₁ hz₁_pos)).2 T hlt)
    refine hm.not_ge (csSup_le hS_ne fun z hz ↦ ?_)
    rcases lt_or_ge z z₁ with hzz | hzz
    · exact le_of_not_gt fun hmz ↦ (hI z ⟨hmz, hzz⟩).not_ge hz.2
    · exact False.elim (((hψ_anti hz₁_gt hz.1.1 hzz).trans_lt hlt).not_ge hz.2)
  have hMin_le : ψMin z₁ ≤ T := by
    by_contra! hgt
    have hc1 : ContinuousAt (fun w : ℝ ↦ (X / w) * t₀) z₁ :=
      (continuousAt_const.div continuousAt_id hz₁_pos.ne').mul continuousAt_const
    have hc2 : ContinuousAt (fun w : ℝ ↦ 1 - X / w) z₁ :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id hz₁_pos.ne')
    have hlim_gt : Tendsto ψMax (𝓝[>] z₁) (𝓝 (ψMin z₁)) :=
      (hc1.tendsto.mono_left nhdsWithin_le_nhds).add
        ((hc2.tendsto.mono_left nhdsWithin_le_nhds).mul
          (tendsto_tauMax_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz₁_pos.le
            ht₀.le))
    have hev : Set.Ioo z₁ l₀ ∩ {z | T < ψMax z} ∈ 𝓝[>] z₁ :=
      Filter.inter_mem (Ioo_mem_nhdsGT hz₁_lt) ((tendsto_order.mp hlim_gt).1 T hgt)
    obtain ⟨z, ⟨hz1, hz2⟩, hzT⟩ := Filter.nonempty_of_mem hev
    exact hz1.not_ge (le_csSup hS_bdd ⟨⟨hz₁_gt.trans hz1, hz2⟩, le_of_lt hzT⟩)
  refine ⟨z₁, ⟨hz₁_gt, hz₁_lt⟩, ?_⟩
  rw [charTriangle_of_bdry_lt (hbdry z₁ ⟨hz₁_pos, hz₁_lt⟩), mem_convexHull_bdry_base
    (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz₁_pos.le t₀)]
  have hu0 : 0 ≤ X / z₁ := div_nonneg hX0 hz₁_pos.le
  have hv0 : 0 < 1 - X / z₁ := sub_pos.mpr ((div_lt_one hz₁_pos).mpr hz₁_gt)
  refine ⟨(T - (X / z₁) * t₀) / (1 - X / z₁), ⟨?_, ?_⟩, X / z₁, 1 - X / z₁,
    hu0, hv0.le, add_sub_cancel _ 1, ?_⟩
  · exact (le_div_iff₀ hv0).mpr (by dsimp [ψMin] at hMin_le; linarith)
  · exact (div_le_iff₀ hv0).mpr (by dsimp [ψMax] at hT_le; linarith)
  · ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
    · exact div_mul_cancel₀ X hz₁_pos.ne'
    · field_simp [hv0.ne']; ring

/-- For any positive time $t_0 > 0$, the characteristic triangles at time $t_0$ cover the closed
space-time slab $[0, \infty) \times [0, t_0]$:
$\bigcup_{x \in [0, \infty)} \Delta(x, t_0) = [0, \infty) \times [0, t_0]$. -/
theorem iUnion_charTriangle_eq {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (⋃ x ∈ Set.Ici 0, charTriangle ρ₀ u₀ ρ_b u_b x t₀) = Set.Ici 0 ×ˢ Set.Icc 0 t₀ := by
  refine Subset.antisymm (iUnion₂_subset fun x hx ↦
    charTriangle_subset_Ici_prod_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht₀.le) ?_
  rintro ⟨X, T⟩ ⟨hX0, hT0, hTt₀⟩
  change 0 ≤ X at hX0
  change 0 ≤ T at hT0
  change T ≤ t₀ at hTt₀
  rw [Set.mem_iUnion₂]
  rcases hTt₀.eq_or_lt with rfl | hTt
  · exact ⟨X, hX0, self_mem_charTriangle ρ₀ u₀ ρ_b u_b X T⟩
  · set c := T / t₀
    have hc0 : 0 ≤ c := div_nonneg hT0 ht₀.le
    have hc1 : 0 < 1 - c := sub_pos.mpr ((div_lt_one ht₀).mpr hTt)
    have hct : c * t₀ = T := div_mul_cancel₀ T ht₀.ne'
    rcases (equalPotentialSet ρ₀ u₀ ρ_b u_b t₀).eq_empty_or_nonempty with hemp | hne
    · have hinit : ∀ z ≥ 0, initPotential ρ₀ u₀ z t₀ < bdryPotential ρ_b u_b z t₀ := fun z hz ↦
        initPotential_lt_bdryPotential_of_equalPotentialSet_empty hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le hemp hz
      rcases le_or_gt X ((1 - c) * yMax ρ₀ u₀ 0 t₀) with hXle | hXgt
      · refine ⟨0, le_rfl, ?_⟩
        rw [charTriangle_zero_of_init_lt (hinit 0 le_rfl), mem_convexHull_init_base
          (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t₀)]
        refine ⟨X / (1 - c), ⟨div_nonneg hX0 hc1.le, (div_le_iff₀ hc1).mpr (by linarith)⟩,
          1 - c, c, hc1.le, hc0, sub_add_cancel 1 c, ?_⟩
        ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add, add_zero]
        · exact mul_div_cancel₀ X hc1.ne'
        · exact hct
      · obtain ⟨z, hz, hmem⟩ := mem_charTriangle_of_init_slice hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd ht₀ le_rfl hT0 hTt (fun z hz ↦ hinit z hz.le) (by simpa [c] using hXgt)
        exact ⟨z, hz.le, hmem⟩
    · obtain ⟨hl0, hlr, hl_mem, hr_mem⟩ := equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le hne
      set l₀ := equalLeft ρ₀ u₀ ρ_b u_b t₀
      set r₀ := equalRight ρ₀ u₀ ρ_b u_b t₀
      have hr0 : 0 ≤ r₀ := hl0.trans hlr
      have hl_eq : initPotential ρ₀ u₀ l₀ t₀ = bdryPotential ρ_b u_b l₀ t₀ :=
        (mem_equalPotentialSet_iff.mp hl_mem).2
      have hr_eq : initPotential ρ₀ u₀ r₀ t₀ = bdryPotential ρ_b u_b r₀ t₀ :=
        (mem_equalPotentialSet_iff.mp hr_mem).2
      rcases lt_or_ge (c * r₀ + (1 - c) * yMax ρ₀ u₀ r₀ t₀) X with hXgt_r | hXle_r
      · obtain ⟨z, hz, hmem⟩ := mem_charTriangle_of_init_slice hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd ht₀ hr0 hT0 hTt
          (fun z hz ↦ initPotential_lt_bdryPotential_of_equalRight_lt hρ₀_meas hu₀_meas hρ₀_pos
            hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le hne hz) hXgt_r
        exact ⟨z, hr0.trans hz.le, hmem⟩
      · rcases le_or_gt (c * r₀) X with hXge_cr | hXlt_cr
        · refine ⟨r₀, hr0, ?_⟩
          rw [charTriangle_of_eq hr_eq, convexHull_quad_eq_union hr0 ht₀
            (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd r₀ t₀)
            (tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hr0 t₀)
            (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hr0 ht₀.le)]
          left
          rw [mem_convexHull_init_base
            (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd r₀ t₀)]
          refine ⟨(X - c * r₀) / (1 - c), ⟨div_nonneg (sub_nonneg.mpr hXge_cr) hc1.le,
            (div_le_iff₀ hc1).mpr (by linarith)⟩, 1 - c, c, hc1.le, hc0, sub_add_cancel 1 c, ?_⟩
          ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
          · field_simp [hc1.ne']; ring
          · exact hct
        · rcases le_or_gt (c * l₀) X with hXge_cl | hXlt_cl
          · have hc_pos : 0 < c := hc0.lt_of_ne' fun h0 ↦ by
              rw [h0, zero_mul] at hXlt_cr; linarith
            set z := X / c
            have hz_Icc : z ∈ Set.Icc l₀ r₀ :=
              ⟨(le_div_iff₀ hc_pos).mpr (by linarith), (div_le_iff₀ hc_pos).mpr (by linarith)⟩
            have hz_mem : z ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t₀ := by
              rwa [equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le hne]
            have hz0 : 0 ≤ z := hl0.trans hz_Icc.1
            refine ⟨z, hz0, ?_⟩
            rw [charTriangle_of_eq (mem_equalPotentialSet_iff.mp hz_mem).2]
            refine convexHull_mono (s := {(z, t₀), (0, 0)})
              (by intro q hq; rcases hq with rfl | rfl <;> simp) ?_
            rw [convexHull_pair]
            refine ⟨c, 1 - c, hc0, hc1.le, add_sub_cancel c 1, ?_⟩
            ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
            · exact mul_div_cancel₀ X hc_pos.ne'
            · exact hct
          · have hl_pos : 0 < l₀ := hl0.lt_of_ne' fun h0 ↦ by
              rw [h0, mul_zero] at hXlt_cl; linarith
            have hXl' : X < l₀ := hXlt_cl.trans (mul_lt_of_lt_one_left hl_pos (by linarith))
            have hT_ge_diag : (X / l₀) * t₀ ≤ T := by
              have : X / l₀ ≤ c := (div_le_iff₀ hl_pos).mpr hXlt_cl.le
              nlinarith [mul_le_mul_of_nonneg_right this ht₀.le]
            rcases le_or_gt T ((X / l₀) * t₀ + (1 - X / l₀) * tauMax ρ_b u_b l₀ t₀) with
              hTle | hTgt
            · refine ⟨l₀, hl0, ?_⟩
              rw [charTriangle_of_eq hl_eq, convexHull_quad_eq_union hl0 ht₀
                (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd l₀ t₀)
                (tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hl0 t₀)
                (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hl0 ht₀.le)]
              right
              rw [mem_convexHull_bdry_base
                (tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hl0 t₀)]
              have hv0 : 0 < 1 - X / l₀ := sub_pos.mpr ((div_lt_one hl_pos).mpr hXl')
              refine ⟨(T - (X / l₀) * t₀) / (1 - X / l₀),
                ⟨div_nonneg (sub_nonneg.mpr hT_ge_diag) hv0.le,
                  (div_le_iff₀ hv0).mpr (by linarith)⟩,
                X / l₀, 1 - X / l₀, div_nonneg hX0 hl0, hv0.le, add_sub_cancel _ 1, ?_⟩
              ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
              · exact div_mul_cancel₀ X hl_pos.ne'
              · field_simp [hv0.ne']; ring
            · obtain ⟨z, hz, hmem⟩ := mem_charTriangle_of_bdry_slice hρb_meas hub_meas hρb_pos
                hub_pos hρb_bdd hub_bdd ht₀ hX0 hXl' hTt
                (fun z hz ↦ bdryPotential_lt_initPotential_of_lt_equalLeft hρ₀_meas hu₀_meas
                  hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                  ht₀.le hne hz.1.le hz.2) hTgt
              exact ⟨z, (hX0.trans_lt hz.1).le, hmem⟩

end BasicProperties

end Papers.arxiv_2104_10537
