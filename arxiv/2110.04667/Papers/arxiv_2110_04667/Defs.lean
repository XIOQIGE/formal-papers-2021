module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Bajaj, Eric Torng, Shaunak D.
   Bopardikar, Alexander Von Moll, Isaac Weintraub, Eloy Garcia, David W. Casbeer, "Competitive
   Perimeter Defense of Conical Environments", arXiv:2110.04667,
   https://arxiv.org/abs/2110.04667. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Competitive Perimeter Defense of Conical Environments

This module formalizes Section 2 (`sec:Problem`) of Bajaj, Torng, Bopardikar, Von Moll, Weintraub,
Garcia, and Casbeer, *Competitive Perimeter Defense of Conical Environments* (`arXiv:2110.04667`),
together with polar-Euclidean geometry and 1-Lipschitz trajectory helpers on
`EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `Papers.arxiv_2110_04667.pt`, `Papers.arxiv_2110_04667.polarPt`: Cartesian and polar points
  in `EuclideanSpace ℝ (Fin 2)`, together with coordinate/squared-distance helpers
  `norm_sq_eq_coords`, `dist_le_of_sq_le`, and `lt_dist_of_sq_lt`.
* `Papers.arxiv_2110_04667.inCone`, `Papers.arxiv_2110_04667.inPerimeter`: the closed conical
  environment `E(θ)` and perimeter region `R(ρ, θ)`.
* `Papers.arxiv_2110_04667.ProblemInstance`: problem parameters `(θ, ρ, v, r)`.
* `Papers.arxiv_2110_04667.Intruder`, `Papers.arxiv_2110_04667.InputInstance`: finite streams
  of radially moving intruders arriving on the unit arc `y = 1`.
* `Papers.arxiv_2110_04667.Trajectory`, `Papers.arxiv_2110_04667.OnlineAlgorithm`: unit-speed
  (`1`-Lipschitz) trajectories in `E(θ)` and causal online algorithms.
* `Papers.arxiv_2110_04667.capturedBy`, `Papers.arxiv_2110_04667.captureCount`,
  `Papers.arxiv_2110_04667.optReward`: capture predicate, reward count, and offline optimum.
* `Papers.arxiv_2110_04667.IsCompetitive`, `Papers.arxiv_2110_04667.instanceRatio`,
  `Papers.arxiv_2110_04667.algCompetitiveRatio`,
  `Papers.arxiv_2110_04667.problemCompetitiveRatio`: Definition 1 (Competitive Ratio).
-/

public section

namespace Papers.arxiv_2110_04667

open scoped ENNReal

/-! ### Planar Euclidean and polar geometry -/

/-- Cartesian point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)

@[simp]
theorem pt_apply_zero (x y : ℝ) : pt x y 0 = x := by
  simp [pt]

@[simp]
theorem pt_apply_one (x y : ℝ) : pt x y 1 = y := by
  simp [pt]

@[simp]
theorem pt_zero_zero : pt 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

theorem pt_eq_iff (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ = pt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun p ↦ p 0) h, by simpa using congrArg (fun p ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pt_add (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ + pt x₂ y₂ = pt (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

theorem pt_sub (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ - pt x₂ y₂ = pt (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

theorem smul_pt (c x y : ℝ) : c • pt x y = pt (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

theorem dist_sq_eq_coords (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq]

theorem dist_pt_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_sq_eq_coords]
  simp

theorem norm_sq_eq_coords (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simpa [dist_zero_right] using dist_sq_eq_coords p 0

theorem norm_pt_sq (x y : ℝ) : ‖pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq_coords]
  simp

theorem dist_pt_eq_sqrt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [← dist_pt_sq, Real.sqrt_sq dist_nonneg]

theorem dist_le_of_sq_le {p q : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hc : 0 ≤ c) (h : dist p q ^ 2 ≤ c ^ 2) : dist p q ≤ c := by
  nlinarith [dist_nonneg (x := p) (y := q)]

theorem lt_dist_of_sq_lt {p q : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (h : c ^ 2 < dist p q ^ 2) : c < dist p q := by
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- Polar point `(r cos α, r sin α)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarPt (r α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt (r * Real.cos α) (r * Real.sin α)

@[simp]
theorem polarPt_apply_zero (r α : ℝ) : polarPt r α 0 = r * Real.cos α := by
  simp [polarPt]

@[simp]
theorem polarPt_apply_one (r α : ℝ) : polarPt r α 1 = r * Real.sin α := by
  simp [polarPt]

@[simp]
theorem polarPt_zero (α : ℝ) : polarPt 0 α = 0 := by
  simp [polarPt]

theorem polarPt_neg_angle (r α : ℝ) : polarPt r (-α) = pt (r * Real.cos α) (-(r * Real.sin α)) := by
  simp [polarPt, Real.cos_neg, Real.sin_neg]

theorem polarPt_zero_angle (r : ℝ) : polarPt r 0 = pt r 0 := by
  simp [polarPt]

theorem polarPt_pi_div_two (r : ℝ) : polarPt r (Real.pi / 2) = pt 0 r := by
  simp [polarPt]

theorem polarPt_neg_pi_div_two (r : ℝ) : polarPt r (-(Real.pi / 2)) = pt 0 (-r) := by
  simp [polarPt]

theorem polarPt_pi (r : ℝ) : polarPt r Real.pi = pt (-r) 0 := by
  simp [polarPt]

theorem polarPt_neg_pi (r : ℝ) : polarPt r (-Real.pi) = pt (-r) 0 := by
  simp [polarPt]

theorem smul_polarPt (c r α : ℝ) : c • polarPt r α = polarPt (c * r) α := by
  simp [polarPt, smul_pt, mul_assoc]

theorem norm_polarPt_sq (r α : ℝ) : ‖polarPt r α‖ ^ 2 = r ^ 2 := by
  rw [polarPt, norm_pt_sq]
  have h := Real.cos_sq_add_sin_sq α
  nlinarith

theorem norm_polarPt (r α : ℝ) (hr : 0 ≤ r) : ‖polarPt r α‖ = r := by
  have h := norm_polarPt_sq r α
  nlinarith [norm_nonneg (polarPt r α)]

/-- Law of cosines for Euclidean distance between two polar points. -/
theorem dist_polarPt_sq (r₁ α₁ r₂ α₂ : ℝ) :
    dist (polarPt r₁ α₁) (polarPt r₂ α₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (α₁ - α₂) := by
  rw [polarPt, polarPt, dist_pt_sq, Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq α₁
  have h2 := Real.cos_sq_add_sin_sq α₂
  nlinarith

theorem dist_polarPt_same_angle (r₁ r₂ α : ℝ) :
    dist (polarPt r₁ α) (polarPt r₂ α) = |r₁ - r₂| := by
  have hsq : dist (polarPt r₁ α) (polarPt r₂ α) ^ 2 = |r₁ - r₂| ^ 2 := by
    rw [dist_polarPt_sq, sub_self, Real.cos_zero, sq_abs]
    ring
  nlinarith [dist_nonneg (x := polarPt r₁ α) (y := polarPt r₂ α), abs_nonneg (r₁ - r₂)]

theorem dist_polarPt_same_radius (r α₁ α₂ : ℝ) (hr : 0 ≤ r) :
    dist (polarPt r α₁) (polarPt r α₂) = 2 * r * |Real.sin ((α₁ - α₂) / 2)| := by
  have hcos : 1 - Real.cos (α₁ - α₂) = 2 * Real.sin ((α₁ - α₂) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((α₁ - α₂) / 2)
    have h2 : 2 * ((α₁ - α₂) / 2) = α₁ - α₂ := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq ((α₁ - α₂) / 2)
    linarith
  have hsq : dist (polarPt r α₁) (polarPt r α₂) ^ 2 =
      (2 * r * |Real.sin ((α₁ - α₂) / 2)|) ^ 2 := by
    rw [dist_polarPt_sq]
    have habs : |Real.sin ((α₁ - α₂) / 2)| ^ 2 = Real.sin ((α₁ - α₂) / 2) ^ 2 := sq_abs _
    calc
      r ^ 2 + r ^ 2 - 2 * r * r * Real.cos (α₁ - α₂)
          = 2 * r ^ 2 * (1 - Real.cos (α₁ - α₂)) := by ring
      _ = 2 * r ^ 2 * (2 * Real.sin ((α₁ - α₂) / 2) ^ 2) := by rw [hcos]
      _ = (2 * r * |Real.sin ((α₁ - α₂) / 2)|) ^ 2 := by rw [mul_pow, mul_pow, habs]; ring
  have hrhs : 0 ≤ 2 * r * |Real.sin ((α₁ - α₂) / 2)| := by positivity
  nlinarith [dist_nonneg (x := polarPt r α₁) (y := polarPt r α₂)]

theorem dist_polarPt_same_radius_le (r α₁ α₂ : ℝ) (hr : 0 ≤ r) :
    dist (polarPt r α₁) (polarPt r α₂) ≤ r * |α₁ - α₂| := by
  rw [dist_polarPt_same_radius r α₁ α₂ hr]
  have hsin : |Real.sin ((α₁ - α₂) / 2)| ≤ |(α₁ - α₂) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  calc
    2 * r * |Real.sin ((α₁ - α₂) / 2)| ≤ 2 * r * (|α₁ - α₂| / 2) := by
      gcongr
    _ = r * |α₁ - α₂| := by ring

/-- The closed conical environment `E(θ) = {(y, α) : 0 ≤ y ≤ 1, -θ ≤ α ≤ θ}` (including the origin
where trajectories start in Theorems `thm:no_c`, `thm:At_best_2`, and Algorithm `algo:SNP`). -/
def inCone (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ y α, 0 ≤ y ∧ y ≤ 1 ∧ -θ ≤ α ∧ α ≤ θ ∧ p = polarPt y α

/-- Characterization of `inCone θ p`. -/
theorem inCone_iff (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inCone θ p ↔ ∃ y α, 0 ≤ y ∧ y ≤ 1 ∧ -θ ≤ α ∧ α ≤ θ ∧ p = polarPt y α := by
  rfl

/-- The conical perimeter region `R(ρ, θ) = {(z, α) : 0 < z ≤ ρ, -θ ≤ α ≤ θ}`. -/
def inPerimeter (ρ θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ z α, 0 < z ∧ z ≤ ρ ∧ -θ ≤ α ∧ α ≤ θ ∧ p = polarPt z α

/-- Characterization of `inPerimeter ρ θ p`. -/
theorem inPerimeter_iff (ρ θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inPerimeter ρ θ p ↔ ∃ z α, 0 < z ∧ z ≤ ρ ∧ -θ ≤ α ∧ α ≤ θ ∧ p = polarPt z α := by
  rfl

theorem inCone_zero {θ : ℝ} (hθ : 0 ≤ θ) : inCone θ 0 :=
  ⟨0, 0, le_rfl, zero_le_one, neg_nonpos.mpr hθ, hθ, (polarPt_zero 0).symm⟩

theorem inCone_polarPt {θ y α : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hαl : -θ ≤ α) (hαu : α ≤ θ) :
    inCone θ (polarPt y α) :=
  ⟨y, α, hy0, hy1, hαl, hαu, rfl⟩

theorem norm_le_one_of_inCone {θ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hp : inCone θ p) :
    ‖p‖ ≤ 1 := by
  rcases hp with ⟨y, α, hy0, hy1, _, _, rfl⟩
  rwa [norm_polarPt y α hy0]

/-- Any point on the radial segment between `0` and `p ∈ inCone θ` stays in `inCone θ`. -/
theorem inCone_smul {θ t : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : inCone θ p) : inCone θ (t • p) := by
  rcases hp with ⟨y, α, hy0, hy1, hαl, hαu, rfl⟩
  refine ⟨t * y, α, mul_nonneg ht0 hy0, ?_, hαl, hαu, smul_polarPt t y α⟩
  calc
    t * y ≤ 1 * 1 := mul_le_mul ht1 hy1 hy0 zero_le_one
    _ = 1 := one_mul 1

/-- Any convex combination of two points at angles `α₁, α₂ ∈ [-θ, θ]` with `|α₁ - α₂| < π`
remains inside `inCone θ`. In particular, `inCone θ` is convex whenever `0 < θ ≤ π / 2`, and
chords between resting points with total span `< π` stay in `inCone θ` even when `θ > π / 2`. -/
theorem inCone_segment_of_angle_span_lt_pi {θ r₁ r₂ α₁ α₂ s : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1)
    (hα₁l : -θ ≤ α₁) (hα₁u : α₁ ≤ θ) (hα₂l : -θ ≤ α₂) (hα₂u : α₂ ≤ θ)
    (hspan : |α₁ - α₂| < Real.pi) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    inCone θ ((1 - s) • polarPt r₁ α₁ + s • polarPt r₂ α₂) := by
  set p : EuclideanSpace ℝ (Fin 2) := (1 - s) • polarPt r₁ α₁ + s • polarPt r₂ α₂
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hnorm : ‖p‖ ≤ 1 := by
    calc
      ‖p‖ ≤ ‖(1 - s) • polarPt r₁ α₁‖ + ‖s • polarPt r₂ α₂‖ := norm_add_le _ _
      _ = (1 - s) * r₁ + s * r₂ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1s, Real.norm_of_nonneg hs0,
          norm_polarPt r₁ α₁ hr₁0, norm_polarPt r₂ α₂ hr₂0]
      _ ≤ (1 - s) * 1 + s * 1 := by gcongr
      _ = 1 := by ring
  by_cases hp0 : ‖p‖ = 0
  · have hpz : p = 0 := norm_eq_zero.mp hp0
    rw [hpz]
    exact inCone_zero (by linarith)
  · have hpos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0)
    -- Rotate by the midpoint angle `m = (α₁ + α₂) / 2` so both endpoints lie in the open right
    -- half-plane `cos(αᵢ - m) > 0` with `|αᵢ - m| = |α₁ - α₂| / 2 < π / 2`.
    set m : ℝ := (α₁ + α₂) / 2
    set δ : ℝ := (α₁ - α₂) / 2
    have hδ_lt : |δ| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hcosδ_pos : 0 < Real.cos δ := by
      rw [← Real.cos_abs]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg δ], hδ_lt⟩
    have hα₁_eq : α₁ = m + δ := by simp only [m, δ]; ring
    have hα₂_eq : α₂ = m - δ := by simp only [m, δ]; ring
    -- Rotated coordinates `(u, w)` of `p` relative to angle `m`:
    set u : ℝ := p 0 * Real.cos m + p 1 * Real.sin m
    set w : ℝ := -p 0 * Real.sin m + p 1 * Real.cos m
    have hu_eq : u = ((1 - s) * r₁ + s * r₂) * Real.cos δ := by
      simp only [u, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarPt_apply_zero,
        polarPt_apply_one, hα₁_eq, hα₂_eq, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
      calc
        ((1 - s) * (r₁ * (Real.cos m * Real.cos δ - Real.sin m * Real.sin δ)) +
              s * (r₂ * (Real.cos m * Real.cos δ + Real.sin m * Real.sin δ))) * Real.cos m +
            ((1 - s) * (r₁ * (Real.sin m * Real.cos δ + Real.cos m * Real.sin δ)) +
              s * (r₂ * (Real.sin m * Real.cos δ - Real.cos m * Real.sin δ))) * Real.sin m
            = ((1 - s) * r₁ + s * r₂) * Real.cos δ * (Real.cos m ^ 2 + Real.sin m ^ 2) := by ring
        _ = ((1 - s) * r₁ + s * r₂) * Real.cos δ := by rw [Real.cos_sq_add_sin_sq]; ring
    have hw_eq : w = ((1 - s) * r₁ - s * r₂) * Real.sin δ := by
      simp only [w, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarPt_apply_zero,
        polarPt_apply_one, hα₁_eq, hα₂_eq, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
      calc
        -((1 - s) * (r₁ * (Real.cos m * Real.cos δ - Real.sin m * Real.sin δ)) +
              s * (r₂ * (Real.cos m * Real.cos δ + Real.sin m * Real.sin δ))) * Real.sin m +
            ((1 - s) * (r₁ * (Real.sin m * Real.cos δ + Real.cos m * Real.sin δ)) +
              s * (r₂ * (Real.sin m * Real.cos δ - Real.cos m * Real.sin δ))) * Real.cos m
            = ((1 - s) * r₁ - s * r₂) * Real.sin δ * (Real.cos m ^ 2 + Real.sin m ^ 2) := by ring
        _ = ((1 - s) * r₁ - s * r₂) * Real.sin δ := by rw [Real.cos_sq_add_sin_sq]; ring
    have hsum_pos : 0 < (1 - s) * r₁ + s * r₂ := by
      by_contra hle
      push Not at hle
      have h1 : (1 - s) * r₁ = 0 := by nlinarith [mul_nonneg h1s hr₁0, mul_nonneg hs0 hr₂0]
      have h2 : s * r₂ = 0 := by nlinarith [mul_nonneg h1s hr₁0, mul_nonneg hs0 hr₂0]
      have hnorm0 : ‖p‖ ≤ 0 := by
        calc
          ‖p‖ ≤ ‖(1 - s) • polarPt r₁ α₁‖ + ‖s • polarPt r₂ α₂‖ := norm_add_le _ _
          _ = (1 - s) * r₁ + s * r₂ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1s, Real.norm_of_nonneg hs0,
              norm_polarPt r₁ α₁ hr₁0, norm_polarPt r₂ α₂ hr₂0]
          _ = 0 := by linarith
      linarith
    have hu_pos : 0 < u := by rw [hu_eq]; exact mul_pos hsum_pos hcosδ_pos
    have huw_sq : u ^ 2 + w ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_eq_coords]
      simp only [u, w]
      have hm := Real.cos_sq_add_sin_sq m
      nlinarith
    set φ : ℝ := Real.arctan (w / u)
    have hφ_lt : |φ| ≤ |δ| := by
      have hratio : |w / u| ≤ Real.tan |δ| := by
        rw [abs_div, abs_of_pos hu_pos, hu_eq, hw_eq, abs_mul, Real.tan_eq_sin_div_cos,
          Real.cos_abs]
        have hdiff_le : |(1 - s) * r₁ - s * r₂| ≤ (1 - s) * r₁ + s * r₂ := by
          rw [abs_le]
          constructor <;> nlinarith [mul_nonneg h1s hr₁0, mul_nonneg hs0 hr₂0]
        have hsin_nn : 0 ≤ Real.sin |δ| :=
          Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg δ) (by linarith [Real.pi_pos])
        have hsin_eq : |Real.sin δ| = Real.sin |δ| := by
          rcases le_or_gt 0 δ with hδ0 | hδ0
          · rw [abs_of_nonneg hδ0, abs_of_nonneg]
            exact Real.sin_nonneg_of_nonneg_of_le_pi hδ0
              (by linarith [Real.pi_pos, le_abs_self δ, hδ_lt])
          · rw [abs_of_neg hδ0, Real.sin_neg, abs_of_neg]
            have : 0 < Real.sin (-δ) :=
              Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hδ0)
                (by linarith [Real.pi_pos, neg_le_abs δ, hδ_lt])
            rw [Real.sin_neg] at this
            linarith
        rw [hsin_eq, div_le_div_iff₀ (mul_pos hsum_pos hcosδ_pos) hcosδ_pos]
        have hmul : |(1 - s) * r₁ - s * r₂| * (Real.sin |δ| * Real.cos δ) ≤
            ((1 - s) * r₁ + s * r₂) * (Real.sin |δ| * Real.cos δ) := by
          gcongr
        linarith
      have h1 : Real.arctan |w / u| ≤ Real.arctan (Real.tan |δ|) :=
        Real.arctan_mono hratio
      rw [Real.arctan_tan (by linarith [abs_nonneg δ]) hδ_lt] at h1
      have harctan_abs : |Real.arctan (w / u)| = Real.arctan |w / u| := by
        rcases le_or_gt 0 (w / u) with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (Real.arctan_nonneg.mpr h0)]
        · rw [abs_of_neg h0, abs_of_neg (Real.arctan_lt_zero.mpr h0), Real.arctan_neg]
      simpa only [φ, harctan_abs] using h1
    have hcosφ : Real.cos φ = u / ‖p‖ := by
      rw [Real.cos_arctan]
      have h1 : 1 + (w / u) ^ 2 = (‖p‖ / u) ^ 2 := by
        field_simp [ne_of_gt hu_pos]
        linarith
      rw [h1, Real.sqrt_sq (div_nonneg (le_of_lt hpos) (le_of_lt hu_pos))]
      field_simp [ne_of_gt hu_pos, ne_of_gt hpos]
    have hsinφ : Real.sin φ = w / ‖p‖ := by
      rw [Real.sin_arctan]
      have h1 : 1 + (w / u) ^ 2 = (‖p‖ / u) ^ 2 := by
        field_simp [ne_of_gt hu_pos]
        linarith
      rw [h1, Real.sqrt_sq (div_nonneg (le_of_lt hpos) (le_of_lt hu_pos))]
      field_simp [ne_of_gt hu_pos, ne_of_gt hpos]
    refine ⟨‖p‖, m + φ, norm_nonneg p, hnorm, ?_, ?_, ?_⟩
    · have := (abs_le.mp hφ_lt).1
      rcases le_or_gt 0 δ with hδ0 | hδ0
      · rw [abs_of_nonneg hδ0] at this; linarith [hα₁l, hα₂l]
      · rw [abs_of_neg hδ0] at this; linarith [hα₁l, hα₂l]
    · have := (abs_le.mp hφ_lt).2
      rcases le_or_gt 0 δ with hδ0 | hδ0
      · rw [abs_of_nonneg hδ0] at this; linarith [hα₁u, hα₂u]
      · rw [abs_of_neg hδ0] at this; linarith [hα₁u, hα₂u]
    · ext i
      fin_cases i
      · change p 0 = (polarPt ‖p‖ (m + φ)) 0
        rw [polarPt_apply_zero, Real.cos_add, hcosφ, hsinφ]
        have hpu : p 0 = u * Real.cos m - w * Real.sin m := by
          calc
            p 0 = p 0 * (Real.cos m ^ 2 + Real.sin m ^ 2) := by
              rw [Real.cos_sq_add_sin_sq]; ring
            _ = u * Real.cos m - w * Real.sin m := by simp only [u, w]; ring
        rw [hpu]
        field_simp [ne_of_gt hpos]
      · change p 1 = (polarPt ‖p‖ (m + φ)) 1
        rw [polarPt_apply_one, Real.sin_add, hcosφ, hsinφ]
        have hpw : p 1 = u * Real.sin m + w * Real.cos m := by
          calc
            p 1 = p 1 * (Real.cos m ^ 2 + Real.sin m ^ 2) := by
              rw [Real.cos_sq_add_sin_sq]; ring
            _ = u * Real.sin m + w * Real.cos m := by simp only [u, w]; ring
        rw [hpw]
        field_simp [ne_of_gt hpos]

/-- For `θ ≤ π / 2`, the closed conical environment `inCone θ` is convex. -/
theorem inCone_segment_of_le_pi_div_two {θ s : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ≤ Real.pi / 2) (hp₁ : inCone θ p₁) (hp₂ : inCone θ p₂)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    inCone θ ((1 - s) • p₁ + s • p₂) := by
  rcases hp₁ with ⟨r₁, α₁, hr₁0, hr₁1, hα₁l, hα₁u, rfl⟩
  rcases hp₂ with ⟨r₂, α₂, hr₂0, hr₂1, hα₂l, hα₂u, rfl⟩
  by_cases hspan : |α₁ - α₂| < Real.pi
  · exact inCone_segment_of_angle_span_lt_pi hr₁0 hr₁1 hr₂0 hr₂1 hα₁l hα₁u hα₂l hα₂u
      hspan hs0 hs1
  · -- Only boundary case: `|α₁ - α₂| = π`, so `{α₁, α₂} = {-π/2, π/2}` and both points lie on
    -- the `y`-axis; their convex combination also lies on the `y`-axis with radius `≤ 1`.
    have hpi : |α₁ - α₂| = Real.pi := by
      have hle : |α₁ - α₂| ≤ Real.pi := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hθeq : θ = Real.pi / 2 := by
      rcases le_or_gt 0 (α₁ - α₂) with h0 | h0
      · rw [abs_of_nonneg h0] at hpi; linarith
      · rw [abs_of_neg h0] at hpi; linarith
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    rcases le_or_gt 0 (α₁ - α₂) with h0 | h0
    · rw [abs_of_nonneg h0] at hpi
      have hα₁ : α₁ = Real.pi / 2 := by linarith
      have hα₂ : α₂ = -(Real.pi / 2) := by linarith
      rw [hα₁, hα₂, polarPt_pi_div_two, polarPt_neg_pi_div_two, smul_pt, smul_pt, pt_add]
      set y := (1 - s) * r₁ + s * -r₂
      have hy_abs : |y| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith
      rcases le_or_gt 0 y with hy0 | hy0
      · refine ⟨y, Real.pi / 2, hy0, (abs_le.mp hy_abs).2, by linarith [Real.pi_pos],
          by linarith, ?_⟩
        rw [polarPt_pi_div_two]
        simp [y]
      · refine ⟨-y, -(Real.pi / 2), by linarith, by linarith [(abs_le.mp hy_abs).1],
          by linarith, by linarith [Real.pi_pos], ?_⟩
        rw [polarPt_neg_pi_div_two]
        simp [y]
    · rw [abs_of_neg h0] at hpi
      have hα₁ : α₁ = -(Real.pi / 2) := by linarith
      have hα₂ : α₂ = Real.pi / 2 := by linarith
      rw [hα₁, hα₂, polarPt_pi_div_two, polarPt_neg_pi_div_two, smul_pt, smul_pt, pt_add]
      set y := (1 - s) * -r₁ + s * r₂
      have hy_abs : |y| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith
      rcases le_or_gt 0 y with hy0 | hy0
      · refine ⟨y, Real.pi / 2, hy0, (abs_le.mp hy_abs).2, by linarith [Real.pi_pos],
          by linarith, ?_⟩
        rw [polarPt_pi_div_two]
        simp [y]
      · refine ⟨-y, -(Real.pi / 2), by linarith, by linarith [(abs_le.mp hy_abs).1],
          by linarith, by linarith [Real.pi_pos], ?_⟩
        rw [polarPt_neg_pi_div_two]
        simp [y]

/-! ### 1-Lipschitz trajectory helpers -/

/-- A function `f : ℝ → E` with `dist (f t₁) (f t₂) ≤ |t₁ - t₂|` is `1`-Lipschitz. -/
theorem lipschitzWith_one_of_dist_le {E : Type*} [PseudoMetricSpace E] {f : ℝ → E}
    (h : ∀ t₁ t₂, dist (f t₁) (f t₂) ≤ |t₁ - t₂|) : LipschitzWith 1 f := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  simpa [Real.dist_eq] using h t₁ t₂

/-- Gluing two `1`-Lipschitz pieces across a split point `c`. -/
theorem dist_le_of_split {E : Type*} [PseudoMetricSpace E] {f : ℝ → E} {c : ℝ}
    (hle : ∀ t₁ t₂, t₁ ≤ c → t₂ ≤ c → dist (f t₁) (f t₂) ≤ |t₁ - t₂|)
    (hge : ∀ t₁ t₂, c ≤ t₁ → c ≤ t₂ → dist (f t₁) (f t₂) ≤ |t₁ - t₂|) :
    ∀ t₁ t₂, dist (f t₁) (f t₂) ≤ |t₁ - t₂| := by
  intro t₁ t₂
  rcases le_total t₁ c with h1 | h1 <;> rcases le_total t₂ c with h2 | h2
  · exact hle t₁ t₂ h1 h2
  · calc
      dist (f t₁) (f t₂) ≤ dist (f t₁) (f c) + dist (f c) (f t₂) := dist_triangle _ _ _
      _ ≤ |t₁ - c| + |c - t₂| := add_le_add (hle t₁ c h1 le_rfl) (hge c t₂ le_rfl h2)
      _ = (c - t₁) + (t₂ - c) := by
        rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)]; ring
      _ = |t₁ - t₂| := by
        rw [abs_of_nonpos (by linarith : t₁ - t₂ ≤ 0)]; ring
  · calc
      dist (f t₁) (f t₂) ≤ dist (f t₁) (f c) + dist (f c) (f t₂) := dist_triangle _ _ _
      _ ≤ |t₁ - c| + |c - t₂| := add_le_add (hge t₁ c h1 le_rfl) (hle c t₂ le_rfl h2)
      _ = (t₁ - c) + (c - t₂) := by
        rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2)]
      _ = |t₁ - t₂| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ t₁ - t₂)]; ring
  · exact hge t₁ t₂ h1 h2

/-- Constant-velocity motion from `p` to `q` starting at time `t₀` and arriving at `t₁`. -/
noncomputable def linearMove (p q : EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let s := max 0 (min 1 ((t - t₀) / (t₁ - t₀)))
  (1 - s) • p + s • q

theorem linearMove_le_left (p q : EuclideanSpace ℝ (Fin 2)) {t₀ t₁ t : ℝ}
    (ht01 : t₀ < t₁) (ht : t ≤ t₀) : linearMove p q t₀ t₁ t = p := by
  have hdiv : (t - t₀) / (t₁ - t₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp only [linearMove]
  have hmin : min 1 ((t - t₀) / (t₁ - t₀)) ≤ 0 := le_trans (min_le_right _ _) hdiv
  rw [max_eq_left hmin]
  simp

theorem linearMove_ge_right (p q : EuclideanSpace ℝ (Fin 2)) {t₀ t₁ t : ℝ}
    (ht01 : t₀ < t₁) (ht : t₁ ≤ t) : linearMove p q t₀ t₁ t = q := by
  have hdiv : 1 ≤ (t - t₀) / (t₁ - t₀) := (one_le_div (by linarith)).mpr (by linarith)
  simp only [linearMove]
  rw [min_eq_left hdiv, max_eq_right zero_le_one]
  simp

theorem dist_linearMove_le (p q : EuclideanSpace ℝ (Fin 2)) {t₀ t₁ : ℝ}
    (ht01 : t₀ < t₁) (hdist : dist p q ≤ t₁ - t₀) (a b : ℝ) :
    dist (linearMove p q t₀ t₁ a) (linearMove p q t₀ t₁ b) ≤ |a - b| := by
  set sa := max 0 (min 1 ((a - t₀) / (t₁ - t₀)))
  set sb := max 0 (min 1 ((b - t₀) / (t₁ - t₀)))
  have hdiff : linearMove p q t₀ t₁ a - linearMove p q t₀ t₁ b = (sa - sb) • (q - p) := by
    simp only [linearMove, sa, sb]
    module
  have hnorm : dist (linearMove p q t₀ t₁ a) (linearMove p q t₀ t₁ b) =
      |sa - sb| * dist p q := by
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, dist_comm, dist_eq_norm]
  have hclamp : |sa - sb| ≤ |(a - t₀) / (t₁ - t₀) - (b - t₀) / (t₁ - t₀)| := by
    have h1 : |max (0 : ℝ) (min 1 ((a - t₀) / (t₁ - t₀))) -
        max 0 (min 1 ((b - t₀) / (t₁ - t₀)))| ≤
        |min 1 ((a - t₀) / (t₁ - t₀)) - min 1 ((b - t₀) / (t₁ - t₀))| := by
      rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |min (1 : ℝ) ((a - t₀) / (t₁ - t₀)) - min 1 ((b - t₀) / (t₁ - t₀))| ≤
        |(a - t₀) / (t₁ - t₀) - (b - t₀) / (t₁ - t₀)| := by
      have hmin : ∀ x y : ℝ, |min (1 : ℝ) x - min 1 y| ≤ |x - y| := by
        intro x y
        rw [abs_le]
        constructor
        · rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy <;>
            simp only [min_eq_left, min_eq_right, hx, hy] <;>
            linarith [neg_abs_le (x - y), le_abs_self (x - y)]
        · rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy <;>
            simp only [min_eq_left, min_eq_right, hx, hy] <;>
            linarith [neg_abs_le (x - y), le_abs_self (x - y)]
      exact hmin _ _
    exact le_trans h1 h2
  have hsub : |(a - t₀) / (t₁ - t₀) - (b - t₀) / (t₁ - t₀)| = |a - b| / (t₁ - t₀) := by
    rw [← sub_div, show (a - t₀) - (b - t₀) = a - b by ring, abs_div,
      abs_of_pos (sub_pos.mpr ht01)]
  rw [hnorm]
  calc
    |sa - sb| * dist p q ≤ (|a - b| / (t₁ - t₀)) * (t₁ - t₀) := by
      gcongr
      exact le_trans hclamp (le_of_eq hsub)
    _ = |a - b| := div_mul_cancel₀ _ (by linarith)

theorem linearMove_inCone_of_le_pi_div_two {θ t₀ t₁ t : ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ≤ Real.pi / 2) (hp : inCone θ p) (hq : inCone θ q) :
    inCone θ (linearMove p q t₀ t₁ t) := by
  simp only [linearMove]
  exact inCone_segment_of_le_pi_div_two hθ hp hq (le_max_left _ _)
    (max_le zero_le_one (min_le_left _ _))

theorem linearMove_inCone_from_zero {θ t₀ t₁ t : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : inCone θ q) : inCone θ (linearMove 0 q t₀ t₁ t) := by
  simp only [linearMove, smul_zero, zero_add]
  exact inCone_smul (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)) hq

theorem linearMove_inCone_to_zero {θ t₀ t₁ t : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : inCone θ p) : inCone θ (linearMove p 0 t₀ t₁ t) := by
  simp only [linearMove, smul_zero, add_zero]
  set s := max (0 : ℝ) (min 1 ((t - t₀) / (t₁ - t₀)))
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left _ _)
  exact inCone_smul (sub_nonneg.mpr hs1) (by linarith) hp

theorem linearMove_inCone_of_angle_span_lt_pi {θ r₁ r₂ α₁ α₂ t₀ t₁ t : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1)
    (hα₁l : -θ ≤ α₁) (hα₁u : α₁ ≤ θ) (hα₂l : -θ ≤ α₂) (hα₂u : α₂ ≤ θ)
    (hspan : |α₁ - α₂| < Real.pi) :
    inCone θ (linearMove (polarPt r₁ α₁) (polarPt r₂ α₂) t₀ t₁ t) := by
  simp only [linearMove]
  exact inCone_segment_of_angle_span_lt_pi hr₁0 hr₁1 hr₂0 hr₂1 hα₁l hα₁u hα₂l hα₂u hspan
    (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))

theorem linearMove_eq_convex_combo (p q : EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ linearMove p q t₀ t₁ t = (1 - s) • p + s • q := by
  refine ⟨max (0 : ℝ) (min 1 ((t - t₀) / (t₁ - t₀))), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _), rfl⟩

/-! ### Problem instances, intruders, trajectories, and competitive ratio -/

/-- A conical perimeter defense problem instance `P(θ, ρ, v, r)` (Section 2, `main.tex:165`). -/
@[ext]
structure ProblemInstance where
  /-- Half-angle `θ ∈ (0, π]` of the conical environment `E(θ)`. -/
  theta : ℝ
  /-- Perimeter radius `ρ ∈ (0, 1)`. -/
  rho : ℝ
  /-- Intruder radial speed `v ∈ (0, 1)`. -/
  v : ℝ
  /-- Vehicle capture radius `r ∈ (0, ρ)`. -/
  r : ℝ
  /-- `0 < θ`. -/
  theta_pos : 0 < theta
  /-- `θ ≤ π`. -/
  theta_le_pi : theta ≤ Real.pi
  /-- `0 < ρ`. -/
  rho_pos : 0 < rho
  /-- `ρ < 1`. -/
  rho_lt_one : rho < 1
  /-- `0 < v`. -/
  v_pos : 0 < v
  /-- `v < 1`. -/
  v_lt_one : v < 1
  /-- `0 < r`. -/
  r_pos : 0 < r
  /-- `r < ρ`. -/
  r_lt_rho : r < rho

namespace ProblemInstance

/-- Travel time `(1 - ρ) / v` required for an intruder to move from `y = 1` to `y = ρ`. -/
noncomputable def travelTime (P : ProblemInstance) : ℝ :=
  (1 - P.rho) / P.v

theorem travelTime_eq (P : ProblemInstance) : P.travelTime = (1 - P.rho) / P.v := by
  rfl

theorem travelTime_pos (P : ProblemInstance) : 0 < P.travelTime :=
  div_pos (sub_pos.mpr P.rho_lt_one) P.v_pos

theorem one_sub_rho_lt_travelTime (P : ProblemInstance) : 1 - P.rho < P.travelTime := by
  rw [travelTime, lt_div_iff₀ P.v_pos]
  nlinarith [P.rho_lt_one, P.v_lt_one]

theorem r_lt_one (P : ProblemInstance) : P.r < 1 :=
  lt_trans P.r_lt_rho P.rho_lt_one

end ProblemInstance

/-- A single intruder arriving at the unit arc `(1, α)` at time `arrivalTime ≥ 0`. -/
@[ext]
structure Intruder (P : ProblemInstance) where
  /-- Arrival time `t ≥ 0` on the boundary `y = 1`. -/
  arrivalTime : ℝ
  /-- Nonnegativity of arrival time. -/
  arrivalTime_nonneg : 0 ≤ arrivalTime
  /-- Arrival angle `α ∈ [-θ, θ]`. -/
  angle : ℝ
  /-- Lower bound `-θ ≤ α`. -/
  angle_ge : -P.theta ≤ angle
  /-- Upper bound `α ≤ θ`. -/
  angle_le : angle ≤ P.theta

/-- Radial coordinate `y(t) = 1 - v (t - t_arr)` of an intruder at time `t`. -/
def intruderRadius (P : ProblemInstance) (u : Intruder P) (t : ℝ) : ℝ :=
  1 - P.v * (t - u.arrivalTime)

theorem intruderRadius_eq (P : ProblemInstance) (u : Intruder P) (t : ℝ) :
    intruderRadius P u t = 1 - P.v * (t - u.arrivalTime) := by
  rfl

/-- Euclidean position of intruder `u` at time `t`. -/
noncomputable def intruderPos (P : ProblemInstance) (u : Intruder P) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  polarPt (intruderRadius P u t) u.angle

theorem intruderPos_eq (P : ProblemInstance) (u : Intruder P) (t : ℝ) :
    intruderPos P u t = polarPt (intruderRadius P u t) u.angle := by
  rfl

@[simp]
theorem intruderRadius_arrival (P : ProblemInstance) (u : Intruder P) :
    intruderRadius P u u.arrivalTime = 1 := by
  simp [intruderRadius]

theorem intruderRadius_perim (P : ProblemInstance) (u : Intruder P) :
    intruderRadius P u (u.arrivalTime + P.travelTime) = P.rho := by
  simp only [intruderRadius, ProblemInstance.travelTime, add_sub_cancel_left]
  field_simp [ne_of_gt P.v_pos]
  ring

theorem intruderRadius_mem_Icc (P : ProblemInstance) (u : Intruder P) {t : ℝ}
    (htl : u.arrivalTime ≤ t) (htu : t ≤ u.arrivalTime + P.travelTime) :
    P.rho ≤ intruderRadius P u t ∧ intruderRadius P u t ≤ 1 := by
  have h1 : 0 ≤ P.v * (t - u.arrivalTime) := mul_nonneg (le_of_lt P.v_pos) (sub_nonneg.mpr htl)
  have h2 : P.v * (t - u.arrivalTime) ≤ 1 - P.rho := by
    have hdt : t - u.arrivalTime ≤ (1 - P.rho) / P.v := by
      simpa [ProblemInstance.travelTime] using sub_le_iff_le_add'.mpr htu
    calc
      P.v * (t - u.arrivalTime) ≤ P.v * ((1 - P.rho) / P.v) :=
        mul_le_mul_of_nonneg_left hdt (le_of_lt P.v_pos)
      _ = 1 - P.rho := mul_div_cancel₀ _ (ne_of_gt P.v_pos)
  simp only [intruderRadius]
  constructor <;> linarith

/-- A finite input instance `I` is a finite list (multiset with arrival timestamps) of intruders. -/
abbrev InputInstance (P : ProblemInstance) : Type := List (Intruder P)

/-- Prefix of an input instance consisting of intruders arriving strictly before time `t`. -/
noncomputable def prefixBefore {P : ProblemInstance} (I : InputInstance P) (t : ℝ) :
    InputInstance P := by
  classical
  exact I.filter (fun u ↦ decide (u.arrivalTime < t))

theorem prefixBefore_nil_of_ge {P : ProblemInstance} {I : InputInstance P} {t : ℝ}
    (h : ∀ u ∈ I, t ≤ u.arrivalTime) : prefixBefore I t = [] := by
  classical
  unfold prefixBefore
  rw [List.filter_eq_nil_iff]
  intro u hu
  simp [not_lt.mpr (h u hu)]

theorem prefixBefore_append_right_eq {P : ProblemInstance} {I₁ I₂ : InputInstance P} {t : ℝ}
    (h : ∀ u ∈ I₂, t ≤ u.arrivalTime) : prefixBefore (I₁ ++ I₂) t = prefixBefore I₁ t := by
  classical
  unfold prefixBefore
  rw [List.filter_append]
  have hnil : I₂.filter (fun u ↦ decide (u.arrivalTime < t)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro u hu
    simp [not_lt.mpr (h u hu)]
  rw [hnil, List.append_nil]

theorem prefixBefore_mem_iff {P : ProblemInstance} {I : InputInstance P} {t : ℝ} {u : Intruder P} :
    u ∈ prefixBefore I t ↔ u ∈ I ∧ u.arrivalTime < t := by
  classical
  simp [prefixBefore]

theorem prefixBefore_eq_of_le {P : ProblemInstance} {I₁ I₂ : InputInstance P} {t₁ t₂ : ℝ}
    (h : prefixBefore I₁ t₂ = prefixBefore I₂ t₂) (ht : t₁ ≤ t₂) :
    prefixBefore I₁ t₁ = prefixBefore I₂ t₁ := by
  classical
  have hsub : ∀ I : InputInstance P,
      prefixBefore I t₁ = (prefixBefore I t₂).filter (fun u ↦ decide (u.arrivalTime < t₁)) := by
    intro I
    unfold prefixBefore
    rw [List.filter_filter]
    congr 1
    funext u
    by_cases h1 : u.arrivalTime < t₁
    · simp [h1, lt_of_lt_of_le h1 ht]
    · simp [h1]
  rw [hsub I₁, hsub I₂, h]

theorem filter_eq_filter_prefixBefore {P : ProblemInstance} (I : InputInstance P) {t : ℝ}
    (p : Intruder P → Bool) (hp : ∀ u, p u = true → u.arrivalTime < t) :
    I.filter p = (prefixBefore I t).filter p := by
  classical
  unfold prefixBefore
  rw [List.filter_filter]
  congr 1
  funext u
  by_cases hpu : p u = true
  · simp [hpu, hp u hpu]
  · simp [hpu]

/-- A valid vehicle trajectory: `1`-Lipschitz (unit max speed) in `E(θ)` for `t ≥ 0`. -/
@[ext]
structure Trajectory (P : ProblemInstance) where
  /-- Vehicle position `x(t)` in the Euclidean plane. -/
  pos : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Unit speed bound (`LipschitzWith 1`). -/
  lipschitz : LipschitzWith 1 pos
  /-- Vehicle stays inside the closed conical environment `E(θ)` for all `t ≥ 0`. -/
  in_cone : ∀ t, 0 ≤ t → inCone P.theta (pos t)

/-- Distance bound directly from `Trajectory.lipschitz`. -/
theorem Trajectory.dist_le {P : ProblemInstance} (γ : Trajectory P) (t₁ t₂ : ℝ) :
    dist (γ.pos t₁) (γ.pos t₂) ≤ |t₁ - t₂| := by
  simpa [Real.dist_eq] using γ.lipschitz.dist_le_mul t₁ t₂

/-- Constant trajectory stationary at a point `p ∈ inCone P.theta`. -/
def Trajectory.const {P : ProblemInstance} (p : EuclideanSpace ℝ (Fin 2)) (hp : inCone P.theta p) :
    Trajectory P where
  pos := fun _ ↦ p
  lipschitz := (LipschitzWith.const p).weaken zero_le_one
  in_cone := fun _ _ ↦ hp

@[simp]
theorem Trajectory.const_pos {P : ProblemInstance} (p : EuclideanSpace ℝ (Fin 2))
    (hp : inCone P.theta p) (t : ℝ) : (Trajectory.const p hp).pos t = p := by
  rfl

/-- Reflection of a planar point across the `x`-axis (`(x, y) ↦ (x, -y)`). -/
def reflectPt (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (p 0) (-p 1)

theorem dist_reflectPt (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (reflectPt p) (reflectPt q) = dist p q := by
  have hsq : dist (reflectPt p) (reflectPt q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords]
    simp [reflectPt]
    ring
  nlinarith [dist_nonneg (x := reflectPt p) (y := reflectPt q), dist_nonneg (x := p) (y := q)]

theorem reflectPt_polarPt (r α : ℝ) : reflectPt (polarPt r α) = polarPt r (-α) := by
  ext i
  fin_cases i
  · simp [reflectPt, polarPt, Real.cos_neg]
  · simp [reflectPt, polarPt, Real.sin_neg]

/-- Reflect an intruder across the `x`-axis (`α ↦ -α`). -/
def Intruder.reflect {P : ProblemInstance} (u : Intruder P) : Intruder P where
  arrivalTime := u.arrivalTime
  arrivalTime_nonneg := u.arrivalTime_nonneg
  angle := -u.angle
  angle_ge := by linarith [u.angle_le]
  angle_le := by linarith [u.angle_ge]

@[simp]
theorem Intruder.reflect_arrivalTime {P : ProblemInstance} (u : Intruder P) :
    u.reflect.arrivalTime = u.arrivalTime := by
  rfl

@[simp]
theorem Intruder.reflect_angle {P : ProblemInstance} (u : Intruder P) :
    u.reflect.angle = -u.angle := by
  rfl

/-- Reflect a trajectory across the `x`-axis. -/
def Trajectory.reflect {P : ProblemInstance} (γ : Trajectory P) : Trajectory P where
  pos := fun t ↦ reflectPt (γ.pos t)
  lipschitz := lipschitzWith_one_of_dist_le fun x y ↦ by
    rw [dist_reflectPt]
    exact γ.dist_le x y
  in_cone := fun t ht ↦ by
    rcases γ.in_cone t ht with ⟨y, α, hy0, hy1, hαl, hαu, hpt⟩
    refine ⟨y, -α, hy0, hy1, by linarith, by linarith, ?_⟩
    rw [hpt, reflectPt_polarPt]

/-- Predicate stating that trajectory `γ` starts at the origin at `t = 0`. -/
def Trajectory.StartsAtOrigin {P : ProblemInstance} (γ : Trajectory P) : Prop :=
  γ.pos 0 = 0

/-- An intruder `u` is captured by trajectory `γ` iff there exists `t` during its active lifetime
`[t_arr, t_arr + (1 - ρ) / v]` where the vehicle lies within Euclidean distance `r`. -/
def capturedBy (P : ProblemInstance) (γ : Trajectory P) (u : Intruder P) : Prop :=
  ∃ t, u.arrivalTime ≤ t ∧ t ≤ u.arrivalTime + P.travelTime ∧
    dist (γ.pos t) (intruderPos P u t) ≤ P.r

/-- Characterization of `capturedBy P γ u`. -/
theorem capturedBy_iff (P : ProblemInstance) (γ : Trajectory P) (u : Intruder P) :
    capturedBy P γ u ↔
      ∃ t, u.arrivalTime ≤ t ∧ t ≤ u.arrivalTime + P.travelTime ∧
        dist (γ.pos t) (intruderPos P u t) ≤ P.r := by
  rfl

theorem capturedBy_reflect_iff (P : ProblemInstance) (γ : Trajectory P) (u : Intruder P) :
    capturedBy P γ.reflect u.reflect ↔ capturedBy P γ u := by
  constructor <;> rintro ⟨t, htl, htu, htc⟩ <;> refine ⟨t, htl, htu, ?_⟩
  · have hpos : intruderPos P u.reflect t = reflectPt (intruderPos P u t) := by
      simp [intruderPos, intruderRadius, Intruder.reflect, reflectPt_polarPt]
    change dist (reflectPt (γ.pos t)) (intruderPos P u.reflect t) ≤ P.r at htc
    rwa [hpos, dist_reflectPt] at htc
  · have hpos : intruderPos P u.reflect t = reflectPt (intruderPos P u t) := by
      simp [intruderPos, intruderRadius, Intruder.reflect, reflectPt_polarPt]
    change dist (reflectPt (γ.pos t)) (intruderPos P u.reflect t) ≤ P.r
    rwa [hpos, dist_reflectPt]

/-- Number of intruders in `I` captured by trajectory `γ`. -/
noncomputable def captureCount (P : ProblemInstance) (γ : Trajectory P)
    (I : InputInstance P) : ℕ := by
  classical
  exact (Finset.univ.filter (fun k : Fin I.length ↦ capturedBy P γ (I.get k))).card

theorem captureCount_reflect (P : ProblemInstance) (γ : Trajectory P) (I : InputInstance P) :
    captureCount P γ.reflect (I.map Intruder.reflect) = captureCount P γ I := by
  classical
  unfold captureCount
  refine Finset.card_bij (fun k _ ↦ ⟨k.val, by simpa using k.isLt⟩) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hget : (I.map Intruder.reflect).get k =
        (I.get ⟨k.val, by simpa using k.isLt⟩).reflect := by
      simp
    rw [hget, capturedBy_reflect_iff] at hk
    exact hk
  · intro k₁ _ k₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.val, by simp⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hget : (I.map Intruder.reflect).get ⟨k.val, by simp⟩ = (I.get k).reflect := by
      simp
    rw [hget, capturedBy_reflect_iff]
    exact hk

theorem captureCount_le_of_subset (P : ProblemInstance) (γ : Trajectory P) (I : InputInstance P)
    (S : Finset (Fin I.length))
    (h : ∀ k : Fin I.length, capturedBy P γ (I.get k) → k ∈ S) :
    captureCount P γ I ≤ S.card := by
  classical
  unfold captureCount
  refine Finset.card_le_card fun k hk ↦ h k (Finset.mem_filter.mp hk).2

theorem card_le_captureCount_of_subset (P : ProblemInstance) (γ : Trajectory P)
    (I : InputInstance P) (S : Finset (Fin I.length))
    (h : ∀ k ∈ S, capturedBy P γ (I.get k)) :
    S.card ≤ captureCount P γ I := by
  classical
  unfold captureCount
  refine Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, h k hk⟩

theorem captureCount_lt_length_of_exists_not (P : ProblemInstance) (γ : Trajectory P)
    (I : InputInstance P) (h : ∃ k : Fin I.length, ¬ capturedBy P γ (I.get k)) :
    captureCount P γ I < I.length := by
  classical
  rcases h with ⟨k₀, hk₀⟩
  unfold captureCount
  have hss :
      Finset.univ.filter (fun k : Fin I.length ↦ capturedBy P γ (I.get k)) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨k₀, Finset.mem_univ k₀, by simpa using hk₀⟩
  simpa using Finset.card_lt_card hss

theorem captureCount_pair_le_one (P : ProblemInstance) (γ : Trajectory P) (u₁ u₂ : Intruder P)
    (h : ¬ (capturedBy P γ u₁ ∧ capturedBy P γ u₂)) :
    captureCount P γ [u₁, u₂] ≤ 1 := by
  classical
  by_cases h1 : capturedBy P γ u₁
  · refine le_trans (captureCount_le_of_subset P γ [u₁, u₂] {⟨0, by simp⟩} ?_) (by simp)
    intro k hk
    fin_cases k
    · simp
    · exact absurd ⟨h1, hk⟩ h
  · refine le_trans (captureCount_le_of_subset P γ [u₁, u₂] {⟨1, by simp⟩} ?_) (by simp)
    intro k hk
    fin_cases k
    · exact absurd hk h1
    · simp

/-- Number of intruders in `I` lost (not captured) by trajectory `γ`. -/
noncomputable def lostCount (P : ProblemInstance) (γ : Trajectory P)
    (I : InputInstance P) : ℕ := by
  classical
  exact (Finset.univ.filter (fun k : Fin I.length ↦ ¬ capturedBy P γ (I.get k))).card

theorem lostCount_le_of_subset (P : ProblemInstance) (γ : Trajectory P) (I : InputInstance P)
    (S : Finset (Fin I.length))
    (h : ∀ k : Fin I.length, ¬ capturedBy P γ (I.get k) → k ∈ S) :
    lostCount P γ I ≤ S.card := by
  classical
  unfold lostCount
  refine Finset.card_le_card fun k hk ↦ h k (Finset.mem_filter.mp hk).2

theorem captureCount_add_lostCount_eq_length (P : ProblemInstance) (γ : Trajectory P)
    (I : InputInstance P) :
    captureCount P γ I + lostCount P γ I = I.length := by
  classical
  unfold captureCount lostCount
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin I.length)))
    (p := fun k ↦ capturedBy P γ (I.get k))
  simpa using h

theorem captureCount_le_length (P : ProblemInstance) (γ : Trajectory P) (I : InputInstance P) :
    captureCount P γ I ≤ I.length := by
  classical
  simpa [captureCount] using
    Finset.card_le_univ (Finset.univ.filter (fun k : Fin I.length ↦ capturedBy P γ (I.get k)))

theorem captureCount_eq_length_of_forall (P : ProblemInstance) (γ : Trajectory P)
    (I : InputInstance P) (h : ∀ u ∈ I, capturedBy P γ u) :
    captureCount P γ I = I.length := by
  classical
  unfold captureCount
  have hfilt : Finset.univ.filter (fun k : Fin I.length ↦ capturedBy P γ (I.get k)) =
      Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact h (I.get k) (List.get_mem I k)
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

theorem captureCount_zero_of_forall_not (P : ProblemInstance) (γ : Trajectory P)
    (I : InputInstance P) (h : ∀ u ∈ I, ¬ capturedBy P γ u) :
    captureCount P γ I = 0 := by
  classical
  unfold captureCount
  have hfilt : Finset.univ.filter (fun k : Fin I.length ↦ capturedBy P γ (I.get k)) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact h (I.get k) (List.get_mem I k)
  rw [hfilt, Finset.card_empty]

theorem captureCount_nil (P : ProblemInstance) (γ : Trajectory P) :
    captureCount P γ [] = 0 := by
  exact Nat.eq_zero_of_le_zero (captureCount_le_length P γ [])

/-- A causal online algorithm maps each finite input instance to a valid vehicle trajectory whose
position at time `t` depends only on arrivals strictly before time `t`. -/
structure OnlineAlgorithm (P : ProblemInstance) where
  /-- Vehicle trajectory produced on input instance `I`. -/
  run : InputInstance P → Trajectory P
  /-- Causality: identical strict arrival prefixes before `t` yield equal positions at `t`. -/
  causal : ∀ (I₁ I₂ : InputInstance P) (t : ℝ), 0 ≤ t →
    prefixBefore I₁ t = prefixBefore I₂ t → (run I₁).pos t = (run I₂).pos t

/-- Reward `A(I)` of online algorithm `A` on input instance `I`. -/
noncomputable def algReward (P : ProblemInstance) (A : OnlineAlgorithm P) (I : InputInstance P) :
    ℕ :=
  captureCount P (A.run I) I

theorem algReward_eq (P : ProblemInstance) (A : OnlineAlgorithm P) (I : InputInstance P) :
    algReward P A I = captureCount P (A.run I) I := by
  rfl

/-- Optimal offline reward `OPT(I)`: the maximum number of intruders in `I` capturable by any
valid trajectory in `E(θ)`. -/
noncomputable def optReward (P : ProblemInstance) (I : InputInstance P) : ℕ :=
  sSup { n : ℕ | ∃ γ : Trajectory P, captureCount P γ I = n }

private theorem optReward_set_nonempty (P : ProblemInstance) (I : InputInstance P) :
    { n : ℕ | ∃ γ : Trajectory P, captureCount P γ I = n }.Nonempty :=
  ⟨captureCount P (Trajectory.const 0 (inCone_zero (le_of_lt P.theta_pos))) I,
    Trajectory.const 0 (inCone_zero (le_of_lt P.theta_pos)), rfl⟩

private theorem optReward_set_bddAbove (P : ProblemInstance) (I : InputInstance P) :
    BddAbove { n : ℕ | ∃ γ : Trajectory P, captureCount P γ I = n } :=
  ⟨I.length, by rintro n ⟨γ, rfl⟩; exact captureCount_le_length P γ I⟩

theorem captureCount_le_optReward (P : ProblemInstance) (γ : Trajectory P) (I : InputInstance P) :
    captureCount P γ I ≤ optReward P I :=
  le_csSup (optReward_set_bddAbove P I) ⟨γ, rfl⟩

theorem algReward_le_optReward (P : ProblemInstance) (A : OnlineAlgorithm P)
    (I : InputInstance P) : algReward P A I ≤ optReward P I :=
  captureCount_le_optReward P (A.run I) I

theorem optReward_le_length (P : ProblemInstance) (I : InputInstance P) :
    optReward P I ≤ I.length :=
  csSup_le (optReward_set_nonempty P I) (by rintro n ⟨γ, rfl⟩; exact captureCount_le_length P γ I)

theorem exists_opt_trajectory (P : ProblemInstance) (I : InputInstance P) :
    ∃ γ : Trajectory P, captureCount P γ I = optReward P I :=
  Nat.sSup_mem (optReward_set_nonempty P I) (optReward_set_bddAbove P I)

theorem optReward_reflect (P : ProblemInstance) (I : InputInstance P) :
    optReward P (I.map Intruder.reflect) = optReward P I := by
  have hle : ∀ J : InputInstance P, optReward P J ≤ optReward P (J.map Intruder.reflect) := by
    intro J
    obtain ⟨γ, hγ⟩ := exists_opt_trajectory P J
    rw [← hγ, ← captureCount_reflect P γ J]
    exact captureCount_le_optReward P γ.reflect (J.map Intruder.reflect)
  apply le_antisymm
  · have hinv : (I.map Intruder.reflect).map Intruder.reflect = I := by
      rw [List.map_map]
      have hid : (Intruder.reflect (P := P)) ∘ Intruder.reflect = id := by
        funext u
        ext <;> simp [Intruder.reflect]
      simp [hid]
    simpa [hinv] using hle (I.map Intruder.reflect)
  · exact hle I

/-- Definition 1 (`main.tex:177-180`): an online algorithm `A` is `c`-competitive for `P` iff
`c ≥ 1` and `OPT(I) ≤ c · A(I)` for every input instance `I`. -/
def IsCompetitive (P : ProblemInstance) (A : OnlineAlgorithm P) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ I : InputInstance P, (optReward P I : ℝ) ≤ c * (algReward P A I : ℝ)

/-- Characterization of `IsCompetitive P A c`. -/
theorem isCompetitive_iff (P : ProblemInstance) (A : OnlineAlgorithm P) (c : ℝ) :
    IsCompetitive P A c ↔
      1 ≤ c ∧ ∀ I : InputInstance P, (optReward P I : ℝ) ≤ c * (algReward P A I : ℝ) := by
  rfl

/-- Extended-nonnegative competitive ratio `c_A(I) = OPT(I) / A(I)` on an input instance `I`
(with `c_A(I) = 1` when `OPT(I) = 0`, and `⊤` when `OPT(I) > 0` and `A(I) = 0`). -/
noncomputable def instanceRatio (P : ProblemInstance) (A : OnlineAlgorithm P)
    (I : InputInstance P) : ℝ≥0∞ :=
  if optReward P I = 0 then 1 else (optReward P I : ℝ≥0∞) / (algReward P A I : ℝ≥0∞)

/-- Competitive ratio `c_A(P) = sup_I c_A(I)` of online algorithm `A` (Definition 1). -/
noncomputable def algCompetitiveRatio (P : ProblemInstance) (A : OnlineAlgorithm P) : ℝ≥0∞ :=
  ⨆ I : InputInstance P, instanceRatio P A I

/-- Problem competitive ratio `c(P) = inf_A c_A(P)` (Definition 1). -/
noncomputable def problemCompetitiveRatio (P : ProblemInstance) : ℝ≥0∞ :=
  ⨅ A : OnlineAlgorithm P, algCompetitiveRatio P A

theorem one_le_instanceRatio (P : ProblemInstance) (A : OnlineAlgorithm P) (I : InputInstance P) :
    1 ≤ instanceRatio P A I := by
  unfold instanceRatio
  split_ifs with h0
  · exact le_rfl
  · by_cases ha : algReward P A I = 0
    · simp only [ha, Nat.cast_zero]
      rw [ENNReal.div_zero (Nat.cast_ne_zero.mpr h0)]
      exact le_top
    · rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr ha))
        (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact Nat.cast_le.mpr (algReward_le_optReward P A I)

theorem one_le_algCompetitiveRatio (P : ProblemInstance) (A : OnlineAlgorithm P) :
    1 ≤ algCompetitiveRatio P A :=
  le_trans (one_le_instanceRatio P A []) (le_iSup (instanceRatio P A) [])

theorem problemCompetitiveRatio_le_alg (P : ProblemInstance) (A : OnlineAlgorithm P) :
    problemCompetitiveRatio P ≤ algCompetitiveRatio P A :=
  iInf_le (algCompetitiveRatio P) A

theorem one_le_problemCompetitiveRatio (P : ProblemInstance) :
    1 ≤ problemCompetitiveRatio P :=
  le_iInf fun A ↦ one_le_algCompetitiveRatio P A

/-- Equivalence between `IsCompetitive P A c` and `algCompetitiveRatio P A ≤ ENNReal.ofReal c`
for any `c ≥ 1`. -/
theorem isCompetitive_iff_algCompetitiveRatio_le (P : ProblemInstance) (A : OnlineAlgorithm P)
    {c : ℝ} (hc : 1 ≤ c) :
    IsCompetitive P A c ↔ algCompetitiveRatio P A ≤ ENNReal.ofReal c := by
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  constructor
  · rintro ⟨_, hI⟩
    refine iSup_le fun I ↦ ?_
    unfold instanceRatio
    split_ifs with h0
    · simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hc
    · have hle := hI I
      by_cases ha : algReward P A I = 0
      · exfalso
        simp only [ha, Nat.cast_zero, mul_zero] at hle
        have hpos : (0 : ℝ) < (optReward P I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        linarith
      · rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr ha))
          (Or.inl (ENNReal.natCast_ne_top _))]
        have hof : (optReward P I : ℝ≥0∞) = ENNReal.ofReal (optReward P I : ℝ) := by
          simp
        have haf : (algReward P A I : ℝ≥0∞) = ENNReal.ofReal (algReward P A I : ℝ) := by
          simp
        rw [hof, haf, ← ENNReal.ofReal_mul hc0]
        exact ENNReal.ofReal_le_ofReal hle
  · intro hle
    refine ⟨hc, fun I ↦ ?_⟩
    have hI : instanceRatio P A I ≤ ENNReal.ofReal c := le_trans (le_iSup _ I) hle
    unfold instanceRatio at hI
    split_ifs at hI with h0
    · simp only [h0, Nat.cast_zero]
      positivity
    · by_cases ha : algReward P A I = 0
      · simp only [ha, Nat.cast_zero] at hI
        rw [ENNReal.div_zero (Nat.cast_ne_zero.mpr h0)] at hI
        exact absurd (top_le_iff.mp hI) ENNReal.ofReal_ne_top
      · rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr ha))
          (Or.inl (ENNReal.natCast_ne_top _))] at hI
        have hof : (optReward P I : ℝ≥0∞) = ENNReal.ofReal (optReward P I : ℝ) := by simp
        have haf : (algReward P A I : ℝ≥0∞) = ENNReal.ofReal (algReward P A I : ℝ) := by simp
        rw [hof, haf, ← ENNReal.ofReal_mul hc0] at hI
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 (Nat.cast_nonneg _))).mp hI

theorem isCompetitive_of_forall_captured (P : ProblemInstance) (A : OnlineAlgorithm P)
    (h : ∀ I : InputInstance P, ∀ u ∈ I, capturedBy P (A.run I) u) :
    IsCompetitive P A 1 := by
  refine ⟨le_rfl, fun I ↦ ?_⟩
  rw [one_mul]
  have hA : algReward P A I = I.length := captureCount_eq_length_of_forall P (A.run I) I (h I)
  rw [hA]
  exact Nat.cast_le.mpr (optReward_le_length P I)

theorem algCompetitiveRatio_eq_one_of_isCompetitive_one (P : ProblemInstance)
    (A : OnlineAlgorithm P) (h : IsCompetitive P A 1) :
    algCompetitiveRatio P A = 1 := by
  apply le_antisymm
  · simpa [ENNReal.ofReal_one] using (isCompetitive_iff_algCompetitiveRatio_le P A le_rfl).mp h
  · exact one_le_algCompetitiveRatio P A

theorem problemCompetitiveRatio_eq_top_of_not_isCompetitive (P : ProblemInstance)
    (h : ∀ A : OnlineAlgorithm P, ∀ c : ℝ, ¬ IsCompetitive P A c) :
    problemCompetitiveRatio P = ⊤ := by
  rw [eq_top_iff]
  refine le_iInf fun A ↦ ?_
  by_contra hlt
  have hne : algCompetitiveRatio P A ≠ ⊤ := ne_top_of_lt (not_le.mp hlt)
  set c : ℝ := max 1 (algCompetitiveRatio P A).toReal
  have hc1 : 1 ≤ c := le_max_left _ _
  have hle : algCompetitiveRatio P A ≤ ENNReal.ofReal c := by
    calc
      algCompetitiveRatio P A = ENNReal.ofReal (algCompetitiveRatio P A).toReal :=
        (ENNReal.ofReal_toReal hne).symm
      _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  exact h A c ((isCompetitive_iff_algCompetitiveRatio_le P A hc1).mpr hle)

theorem le_problemCompetitiveRatio_of_isCompetitive_ge (P : ProblemInstance) {b : ℝ}
    (h : ∀ A : OnlineAlgorithm P, ∀ c : ℝ, IsCompetitive P A c → b ≤ c) :
    ENNReal.ofReal b ≤ problemCompetitiveRatio P := by
  refine le_iInf fun A ↦ ?_
  by_cases htop : algCompetitiveRatio P A = ⊤
  · rw [htop]; exact le_top
  · set c : ℝ := max 1 (algCompetitiveRatio P A).toReal
    have hc1 : 1 ≤ c := le_max_left _ _
    have hle : algCompetitiveRatio P A ≤ ENNReal.ofReal c := by
      calc
        algCompetitiveRatio P A = ENNReal.ofReal (algCompetitiveRatio P A).toReal :=
          (ENNReal.ofReal_toReal htop).symm
        _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hbc : b ≤ c := h A c ((isCompetitive_iff_algCompetitiveRatio_le P A hc1).mpr hle)
    have htoReal : b ≤ (algCompetitiveRatio P A).toReal := by
      have hc_eq : c = (algCompetitiveRatio P A).toReal := by
        simp only [c]
        have h1 : (1 : ℝ) ≤ (algCompetitiveRatio P A).toReal := by
          simpa using ENNReal.toReal_mono htop (one_le_algCompetitiveRatio P A)
        exact max_eq_right h1
      linarith
    calc
      ENNReal.ofReal b ≤ ENNReal.ofReal (algCompetitiveRatio P A).toReal :=
        ENNReal.ofReal_le_ofReal htoReal
      _ = algCompetitiveRatio P A := ENNReal.ofReal_toReal htop

end Papers.arxiv_2110_04667
