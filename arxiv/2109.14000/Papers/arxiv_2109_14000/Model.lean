module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C. H. Leung, María E. Gibbs, and Philip E. Paré, "The Impact of Vaccine Hesitancy on Epidemic
Spreading", arXiv:2109.14000 (v1), https://arxiv.org/abs/2109.14000. Original paper copyright (c)
2021 C. H. Leung, María E. Gibbs, and Philip E. Paré, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Flow
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Compactness.Compact

/-!
# SIRS-$V_\kappa$ Epidemic Model, Admissible Simplex, and Global Flow

Foundational definitions, ODE vector field, admissible state simplex $\mathcal{S}$, and globally
Lipschitz cutoff flow for the grouped SIRS-$V_\kappa$ epidemic model from C. H. Leung, María E.
Gibbs, and Philip E. Paré, *"The Impact of Vaccine Hesitancy on Epidemic Spreading"*,
`arXiv:2109.14000v1`.

## Main declarations

* `Papers.arxiv_2109_14000.«sirs-v».vaccineHesitance`: vaccine hesitance $\kappa^{-1}$ from vaccine
  confidence $\kappa$.
* `Papers.arxiv_2109_14000.«sirs-v».kappaBar`: effective vaccination ceiling
  $\underline{\kappa} := \min\{1, \kappa\}$.
* `Papers.arxiv_2109_14000.«sirs-v».mkState`, `Papers.arxiv_2109_14000.«sirs-v».sirsvField`: state
  constructor and right-hand side of the grouped SIRS-$V_\kappa$ ODE system on
  `EuclideanSpace ℝ (Fin 4)`.
* `Papers.arxiv_2109_14000.«sirs-v».admissibleSimplex`, `isCompact_admissibleSimplex`,
  `Papers.arxiv_2109_14000.convex_admissibleSimplex`: the population-preserving simplex
  $\mathcal{S}$ with $V \in [0, \underline{\kappa}]$.
* `Papers.arxiv_2109_14000.«sirs-v».sirsvClamp`,
  `Papers.arxiv_2109_14000.«sirs-v».sirsvCutoffField`,
  `Papers.arxiv_2109_14000.exists_lipschitzWith_sirsvCutoffField`,
  `Papers.arxiv_2109_14000.«sirs-v».sirsvFlow`: globally Lipschitz cutoff extension agreeing with
  `sirsvField` on $\mathcal{S}$ and its global flow.

## Source correspondence

* `main.tex` (`arXiv:2109.14000v1`):
  * Section II (line 657): Definition II.1 (`vaccineHesitance`).
  * Section II (lines 678–695): grouped SIRS-$V_\kappa$ dynamics
    (`sirsvField`) and positive parameter domain
    $\beta, \gamma, \rho, \kappa, \omega \in (0, \infty)$.
  * Section II (line 774; state space $\mathcal{S}$, line 860): Assumption 1,
    $\underline{\kappa} := \min\{1, \kappa\}$ (`kappaBar`), and admissible state simplex
    (`admissibleSimplex`).
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2109_14000

/-! ### Vaccine hesitance and effective vaccination ceiling -/

namespace «sirs-v»

/-- **Vaccine hesitance**: defined as $\kappa^{-1}$, where $\kappa$ is the vaccine confidence
level. -/
@[expose]
noncomputable def vaccineHesitance (κ : ℝ) : ℝ := κ⁻¹

end «sirs-v»

open «sirs-v»

theorem vaccineHesitance_def (κ : ℝ) : vaccineHesitance κ = κ⁻¹ := rfl

/-- For positive vaccine confidence $\kappa > 0$, vaccine hesitance $\kappa^{-1}$ is strictly
positive. -/
theorem vaccineHesitance_pos {κ : ℝ} (hκ : 0 < κ) : 0 < vaccineHesitance κ :=
  inv_pos.mpr hκ

/-- Multiplying vaccine hesitance $\kappa^{-1}$ by nonzero vaccine confidence $\kappa$ yields $1$.
-/
theorem vaccineHesitance_mul_self {κ : ℝ} (hκ : κ ≠ 0) : vaccineHesitance κ * κ = 1 :=
  inv_mul_cancel₀ hκ

namespace «sirs-v»

/-- Effective upper bound $\underline{\kappa} := \min\{1, \kappa\}$ on the vaccinated fraction in
$\mathcal{S}$. -/
@[expose]
def kappaBar (κ : ℝ) : ℝ := min 1 κ

end «sirs-v»

theorem kappaBar_def (κ : ℝ) : kappaBar κ = min 1 κ := rfl

/-- When $\kappa > 0$, $\underline{\kappa} = \min\{1, \kappa\}$ is strictly positive. -/
theorem kappaBar_pos {κ : ℝ} (hκ : 0 < κ) : 0 < kappaBar κ :=
  lt_min zero_lt_one hκ

theorem kappaBar_le_one (κ : ℝ) : kappaBar κ ≤ 1 :=
  min_le_left 1 κ

theorem kappaBar_le_self (κ : ℝ) : kappaBar κ ≤ κ :=
  min_le_right 1 κ

theorem kappaBar_eq_self {κ : ℝ} (hκ : κ ≤ 1) : kappaBar κ = κ :=
  min_eq_right hκ

theorem kappaBar_eq_one {κ : ℝ} (hκ : 1 ≤ κ) : kappaBar κ = 1 :=
  min_eq_left hκ

/-! ### State space and SIRS-V_κ vector field -/

namespace «sirs-v»

/-- Constructs a 4-compartment epidemic state $(S, I, R, V) \in \mathbb{R}^4$. -/
@[expose]
def mkState (S I R V : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![S, I, R, V]

end «sirs-v»

@[simp]
theorem mkState_apply_zero (S I R V : ℝ) : mkState S I R V 0 = S := rfl

@[simp]
theorem mkState_apply_one (S I R V : ℝ) : mkState S I R V 1 = I := rfl

@[simp]
theorem mkState_apply_two (S I R V : ℝ) : mkState S I R V 2 = R := rfl

@[simp]
theorem mkState_apply_three (S I R V : ℝ) : mkState S I R V 3 = V := rfl

/-- Two states in `EuclideanSpace ℝ (Fin 4)` are equal iff their four compartment coordinates
agree. -/
theorem state_ext {x y : EuclideanSpace ℝ (Fin 4)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i
  fin_cases i <;> assumption

namespace «sirs-v»

/-- Right-hand side vector field of the grouped SIRS-$V_\kappa$ ODE system on
`EuclideanSpace ℝ (Fin 4)`, with coordinates $(S, I, R, V)$ indexed by `0, 1, 2, 3`. -/
@[expose]
noncomputable def sirsvField (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    -β * z 0 * z 1 - ρ * (1 - z 3 / κ) * z 0 + ω * z 2,
    β * z 0 * z 1 - γ * z 1,
    γ * z 1 - ω * z 2 - ρ * (1 - z 3 / κ) * z 2,
    ρ * (1 - z 3 / κ) * (z 0 + z 2)
  ]

end «sirs-v»

theorem sirsvField_def (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvField β γ ρ κ ω z = WithLp.toLp 2 ![
      -β * z 0 * z 1 - ρ * (1 - z 3 / κ) * z 0 + ω * z 2,
      β * z 0 * z 1 - γ * z 1,
      γ * z 1 - ω * z 2 - ρ * (1 - z 3 / κ) * z 2,
      ρ * (1 - z 3 / κ) * (z 0 + z 2)
    ] := rfl

@[simp]
theorem sirsvField_apply_zero (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvField β γ ρ κ ω z 0 = -β * z 0 * z 1 - ρ * (1 - z 3 / κ) * z 0 + ω * z 2 := rfl

@[simp]
theorem sirsvField_apply_one (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvField β γ ρ κ ω z 1 = β * z 0 * z 1 - γ * z 1 := rfl

@[simp]
theorem sirsvField_apply_two (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvField β γ ρ κ ω z 2 = γ * z 1 - ω * z 2 - ρ * (1 - z 3 / κ) * z 2 := rfl

@[simp]
theorem sirsvField_apply_three (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvField β γ ρ κ ω z 3 = ρ * (1 - z 3 / κ) * (z 0 + z 2) := rfl

/-- The SIRS-$V_\kappa$ vector field preserves total population: its four components sum to $0$
identically at every state. -/
theorem sirsvField_sum_eq_zero (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvField β γ ρ κ ω z 0 + sirsvField β γ ρ κ ω z 1 +
      sirsvField β γ ρ κ ω z 2 + sirsvField β γ ρ κ ω z 3 = 0 := by
  simp only [sirsvField_apply_zero, sirsvField_apply_one, sirsvField_apply_two,
    sirsvField_apply_three]
  ring

/-! ### Admissible state simplex S -/

namespace «sirs-v»

/-- The admissible state simplex $\mathcal{S}$ of the grouped SIRS-$V_\kappa$ model:
$S, I, R \in [0, 1]$, $V \in [0, \underline{\kappa}]$, and $S + I + R + V = 1$. -/
@[expose]
def admissibleSimplex (κ : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {z | z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1 ∧ z 2 ∈ Icc 0 1 ∧
    z 3 ∈ Icc 0 (kappaBar κ) ∧ z 0 + z 1 + z 2 + z 3 = 1}

end «sirs-v»

theorem admissibleSimplex_def (κ : ℝ) :
    admissibleSimplex κ =
      {z | z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1 ∧ z 2 ∈ Icc 0 1 ∧
        z 3 ∈ Icc 0 (kappaBar κ) ∧ z 0 + z 1 + z 2 + z 3 = 1} := rfl

@[simp, grind =]
theorem mem_admissibleSimplex_iff {κ : ℝ} {z : EuclideanSpace ℝ (Fin 4)} :
    z ∈ admissibleSimplex κ ↔
      z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1 ∧ z 2 ∈ Icc 0 1 ∧
        z 3 ∈ Icc 0 (kappaBar κ) ∧ z 0 + z 1 + z 2 + z 3 = 1 :=
  Iff.rfl

/-- Characterization of $\mathcal{S}$ by nonnegativity, $V \le \underline{\kappa}$, and unit sum. -/
theorem mem_admissibleSimplex_iff_nonneg {κ : ℝ} {z : EuclideanSpace ℝ (Fin 4)} :
    z ∈ admissibleSimplex κ ↔
      0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3 ∧ z 3 ≤ kappaBar κ ∧
        z 0 + z 1 + z 2 + z 3 = 1 := by
  rw [mem_admissibleSimplex_iff]
  constructor
  · rintro ⟨⟨h0, _⟩, ⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, h3k⟩, hsum⟩
    exact ⟨h0, h1, h2, h3, h3k, hsum⟩
  · rintro ⟨h0, h1, h2, h3, h3k, hsum⟩
    refine ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, h3k⟩, hsum⟩

/-- Coordinate membership criterion for `mkState S I R V ∈ admissibleSimplex κ`. -/
theorem mkState_mem_admissibleSimplex_iff {κ S I R V : ℝ} :
    mkState S I R V ∈ admissibleSimplex κ ↔
      0 ≤ S ∧ 0 ≤ I ∧ 0 ≤ R ∧ 0 ≤ V ∧ V ≤ kappaBar κ ∧ S + I + R + V = 1 := by
  rw [mem_admissibleSimplex_iff_nonneg]
  simp only [mkState_apply_zero, mkState_apply_one, mkState_apply_two, mkState_apply_three]

/-- Euclidean norm on `EuclideanSpace ℝ (Fin 4)` is bounded above by the $\ell^1$ coordinate sum.
-/
theorem norm_le_sum_abs (z : EuclideanSpace ℝ (Fin 4)) :
    ‖z‖ ≤ |z 0| + |z 1| + |z 2| + |z 3| := by
  have hsq : ‖z‖ ^ 2 = |z 0| ^ 2 + |z 1| ^ 2 + |z 2| ^ 2 + |z 3| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
  have ha0 : 0 ≤ |z 0| := abs_nonneg _
  have ha1 : 0 ≤ |z 1| := abs_nonneg _
  have ha2 : 0 ≤ |z 2| := abs_nonneg _
  have ha3 : 0 ≤ |z 3| := abs_nonneg _
  have hle : ‖z‖ ^ 2 ≤ (|z 0| + |z 1| + |z 2| + |z 3|) ^ 2 := by
    rw [hsq]; nlinarith
  nlinarith [norm_nonneg z]

/-- `admissibleSimplex κ` is closed in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isClosed_admissibleSimplex (κ : ℝ) : IsClosed (admissibleSimplex κ) := by
  have heval : ∀ i : Fin 4, Continuous (fun z : EuclideanSpace ℝ (Fin 4) ↦ z i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i
  have hc0 : IsClosed {z : EuclideanSpace ℝ (Fin 4) | z 0 ∈ Icc 0 1} :=
    isClosed_Icc.preimage (heval 0)
  have hc1 : IsClosed {z : EuclideanSpace ℝ (Fin 4) | z 1 ∈ Icc 0 1} :=
    isClosed_Icc.preimage (heval 1)
  have hc2 : IsClosed {z : EuclideanSpace ℝ (Fin 4) | z 2 ∈ Icc 0 1} :=
    isClosed_Icc.preimage (heval 2)
  have hc3 : IsClosed {z : EuclideanSpace ℝ (Fin 4) | z 3 ∈ Icc 0 (kappaBar κ)} :=
    isClosed_Icc.preimage (heval 3)
  have hcsum : IsClosed {z : EuclideanSpace ℝ (Fin 4) | z 0 + z 1 + z 2 + z 3 = 1} :=
    isClosed_eq (((heval 0).add (heval 1)).add (heval 2) |>.add (heval 3)) continuous_const
  exact hc0.inter (hc1.inter (hc2.inter (hc3.inter hcsum)))

/-- `admissibleSimplex κ` is compact in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isCompact_admissibleSimplex (κ : ℝ) : IsCompact (admissibleSimplex κ) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_admissibleSimplex κ) ?_
  rw [Metric.isBounded_iff]
  refine ⟨8, fun x hx y hy ↦ ?_⟩
  have hbd : ∀ z ∈ admissibleSimplex κ, ‖z‖ ≤ 4 := fun z hz ↦ by
    rw [mem_admissibleSimplex_iff] at hz
    rcases hz with ⟨h0, h1, h2, h3, _⟩
    have h3' : z 3 ∈ Icc 0 1 := ⟨h3.1, h3.2.trans (kappaBar_le_one κ)⟩
    have habs0 : |z 0| ≤ 1 := abs_le.mpr ⟨by linarith [h0.1], h0.2⟩
    have habs1 : |z 1| ≤ 1 := abs_le.mpr ⟨by linarith [h1.1], h1.2⟩
    have habs2 : |z 2| ≤ 1 := abs_le.mpr ⟨by linarith [h2.1], h2.2⟩
    have habs3 : |z 3| ≤ 1 := abs_le.mpr ⟨by linarith [h3'.1], h3'.2⟩
    linarith [norm_le_sum_abs z]
  calc dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
    _ ≤ 4 + 4 := add_le_add (hbd x hx) (hbd y hy)
    _ = 8 := by norm_num

/-- `admissibleSimplex κ` is convex. -/
theorem convex_admissibleSimplex (κ : ℝ) : Convex ℝ (admissibleSimplex κ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_admissibleSimplex_iff] at hx hy ⊢
  rcases hx with ⟨hx0, hx1, hx2, hx3, hxsum⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3, hysum⟩
  have hcoord : ∀ i : Fin 4, (a • x + b • y) i = a * x i + b * y i := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcoord 0]; exact convex_Icc 0 1 hx0 hy0 ha hb hab
  · rw [hcoord 1]; exact convex_Icc 0 1 hx1 hy1 ha hb hab
  · rw [hcoord 2]; exact convex_Icc 0 1 hx2 hy2 ha hb hab
  · rw [hcoord 3]; exact convex_Icc 0 (kappaBar κ) hx3 hy3 ha hb hab
  · simp only [hcoord]
    calc a * x 0 + b * y 0 + (a * x 1 + b * y 1) + (a * x 2 + b * y 2) + (a * x 3 + b * y 3)
        = a * (x 0 + x 1 + x 2 + x 3) + b * (y 0 + y 1 + y 2 + y 3) := by ring
      _ = a * 1 + b * 1 := by rw [hxsum, hysum]
      _ = 1 := by linarith

/-- When $\kappa > 0$, `admissibleSimplex κ` is nonempty (containing e.g. $(1, 0, 0, 0)$). -/
theorem nonempty_admissibleSimplex {κ : ℝ} (hκ : 0 < κ) : (admissibleSimplex κ).Nonempty := by
  refine ⟨mkState 1 0 0 0, mkState_mem_admissibleSimplex_iff.mpr ?_⟩
  exact ⟨zero_le_one, le_rfl, le_rfl, le_rfl, (kappaBar_pos hκ).le, by norm_num⟩

/-! ### Coordinate derivative bridge -/

/-- Differentiability of a curve $z : \mathbb{R} \to \mathbb{R}^4$ implies differentiability of
each coordinate function $t \mapsto z(t)_i$. -/
theorem hasDerivAt_coord {z : ℝ → EuclideanSpace ℝ (Fin 4)} {z' : EuclideanSpace ℝ (Fin 4)}
    {t : ℝ} (hz : HasDerivAt z z' t) (i : Fin 4) :
    HasDerivAt (fun s ↦ z s i) (z' i) t := by
  let p : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).toContinuousLinearMap
  exact p.hasFDerivAt.comp_hasDerivAt t hz

/-- Conversely, coordinatewise `HasDerivAt` implies `HasDerivAt` in `EuclideanSpace ℝ (Fin 4)`. -/
theorem hasDerivAt_of_coords {z : ℝ → EuclideanSpace ℝ (Fin 4)} {f : Fin 4 → ℝ} {t : ℝ}
    (hf : ∀ i : Fin 4, HasDerivAt (fun s ↦ z s i) (f i) t) :
    HasDerivAt z (WithLp.toLp 2 f) t := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hc : ∀ i : Fin 4,
      Tendsto (fun s ↦ |slope (fun r ↦ z r i) t s - f i|) (𝓝[≠] t) (𝓝 0) := fun i ↦ by
    simpa only [Real.norm_eq_abs] using
      tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivAt_iff_tendsto_slope.mp (hf i))
  have hsum : Tendsto (fun s ↦
      |slope (fun r ↦ z r 0) t s - f 0| + |slope (fun r ↦ z r 1) t s - f 1| +
      |slope (fun r ↦ z r 2) t s - f 2| + |slope (fun r ↦ z r 3) t s - f 3|)
      (𝓝[≠] t) (𝓝 0) := by
    simpa only [add_zero] using (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hsum
  have hcoord : ∀ i : Fin 4,
      (slope z t s - WithLp.toLp 2 f) i = slope (fun r ↦ z r i) t s - f i := fun i ↦ by
    simp [slope, PiLp.sub_apply, PiLp.smul_apply]
  simpa only [hcoord] using norm_le_sum_abs (slope z t s - WithLp.toLp 2 f)

/-! ### Globally Lipschitz cutoff extension and global flow -/

namespace «sirs-v»

/-- Coordinatewise projection onto the box $[0, 1]^3 \times [0, \underline{\kappa}]$. -/
@[expose]
def sirsvClamp (κ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    max 0 (min 1 (z 0)),
    max 0 (min 1 (z 1)),
    max 0 (min 1 (z 2)),
    max 0 (min (kappaBar κ) (z 3))
  ]

end «sirs-v»

@[simp]
theorem sirsvClamp_apply_zero (κ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvClamp κ z 0 = max 0 (min 1 (z 0)) := rfl

@[simp]
theorem sirsvClamp_apply_one (κ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvClamp κ z 1 = max 0 (min 1 (z 1)) := rfl

@[simp]
theorem sirsvClamp_apply_two (κ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvClamp κ z 2 = max 0 (min 1 (z 2)) := rfl

@[simp]
theorem sirsvClamp_apply_three (κ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvClamp κ z 3 = max 0 (min (kappaBar κ) (z 3)) := rfl

/-- `sirsvClamp κ` fixes every state in `admissibleSimplex κ`. -/
theorem sirsvClamp_eq_self {κ : ℝ} {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ admissibleSimplex κ) : sirsvClamp κ z = z := by
  rw [mem_admissibleSimplex_iff] at hz
  rcases hz with ⟨h0, h1, h2, h3, _⟩
  apply state_ext
  · simp [min_eq_right h0.2, max_eq_right h0.1]
  · simp [min_eq_right h1.2, max_eq_right h1.1]
  · simp [min_eq_right h2.2, max_eq_right h2.1]
  · simp [min_eq_right h3.2, max_eq_right h3.1]

namespace «sirs-v»

/-- Globally Lipschitz cutoff extension of `sirsvField` obtained by precomposing with
`sirsvClamp κ`. -/
@[expose]
noncomputable def sirsvCutoffField (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  sirsvField β γ ρ κ ω (sirsvClamp κ z)

end «sirs-v»

theorem sirsvCutoffField_def (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvCutoffField β γ ρ κ ω z = sirsvField β γ ρ κ ω (sirsvClamp κ z) := rfl

/-- On `admissibleSimplex κ`, `sirsvCutoffField` coincides identically with `sirsvField`. -/
theorem sirsvCutoffField_eq_of_mem_admissibleSimplex {β γ ρ κ ω : ℝ}
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ admissibleSimplex κ) :
    sirsvCutoffField β γ ρ κ ω z = sirsvField β γ ρ κ ω z := by
  rw [sirsvCutoffField_def, sirsvClamp_eq_self hz]

/-- `sirsvCutoffField` also has zero coordinate sum at every point of `EuclideanSpace ℝ (Fin 4)`. -/
theorem sirsvCutoffField_sum_eq_zero (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvCutoffField β γ ρ κ ω z 0 + sirsvCutoffField β γ ρ κ ω z 1 +
      sirsvCutoffField β γ ρ κ ω z 2 + sirsvCutoffField β γ ρ κ ω z 3 = 0 :=
  sirsvField_sum_eq_zero β γ ρ κ ω (sirsvClamp κ z)

private lemma abs_clamp_sub_le (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
    · simp [min_eq_left hbx, min_eq_left hby]
    · rw [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (sub_nonneg.mpr hyb),
        abs_of_nonneg (sub_nonneg.mpr (hyb.trans hbx))]
      linarith
    · rw [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (sub_nonpos.mpr hxb),
        abs_of_nonpos (sub_nonpos.mpr (hxb.trans hby))]
      linarith
    · simp [min_eq_right hxb, min_eq_right hyb]
  rcases le_total a (min b x) with hax | hxa <;> rcases le_total a (min b y) with hay | hya
  · rw [max_eq_right hax, max_eq_right hay]; exact hmin
  · rw [max_eq_right hax, max_eq_left hya]
    have h1 : 0 ≤ min b x - a := sub_nonneg.mpr hax
    have h2 : min b x - a ≤ min b x - min b y := by linarith
    exact (abs_of_nonneg h1).trans_le (h2.trans ((le_abs_self _).trans hmin))
  · rw [max_eq_left hxa, max_eq_right hay]
    have h1 : a - min b y ≤ 0 := sub_nonpos.mpr hay
    rw [abs_of_nonpos h1]
    have h2 : -(a - min b y) ≤ -(min b x - min b y) := by linarith
    exact h2.trans ((neg_le_abs (min b x - min b y)).trans hmin)
  · simp [max_eq_left hxa, max_eq_left hya]

private lemma clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    max a (min b x) ∈ Icc a b :=
  ⟨le_max_left a (min b x), max_le hab (min_le_left b x)⟩

/-- `sirsvCutoffField` is globally Lipschitz on `EuclideanSpace ℝ (Fin 4)` whenever all five
epidemic parameters are positive. -/
theorem exists_lipschitzWith_sirsvCutoffField {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω) :
    ∃ K : ℝ≥0, LipschitzWith K (sirsvCutoffField β γ ρ κ ω) := by
  have hkbar : 0 ≤ kappaBar κ := (kappaBar_pos hκ).le
  set L : ℝ := 4 * (2 * β + γ + 2 * ω + 2 * ρ * (1 + 2 / κ))
  have hL : 0 ≤ L := by positivity
  refine ⟨⟨L, hL⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  set u := sirsvClamp κ x
  set w := sirsvClamp κ y
  have hu0 : u 0 ∈ Icc 0 1 := clamp_mem_Icc zero_le_one (x 0)
  have hu1 : u 1 ∈ Icc 0 1 := clamp_mem_Icc zero_le_one (x 1)
  have hu2 : u 2 ∈ Icc 0 1 := clamp_mem_Icc zero_le_one (x 2)
  have hu3 : u 3 ∈ Icc 0 1 :=
    ⟨(clamp_mem_Icc hkbar (x 3)).1, (clamp_mem_Icc hkbar (x 3)).2.trans (kappaBar_le_one κ)⟩
  have hw0 : w 0 ∈ Icc 0 1 := clamp_mem_Icc zero_le_one (y 0)
  have hw1 : w 1 ∈ Icc 0 1 := clamp_mem_Icc zero_le_one (y 1)
  have hw2 : w 2 ∈ Icc 0 1 := clamp_mem_Icc zero_le_one (y 2)
  have hw3 : w 3 ∈ Icc 0 1 :=
    ⟨(clamp_mem_Icc hkbar (y 3)).1, (clamp_mem_Icc hkbar (y 3)).2.trans (kappaBar_le_one κ)⟩
  have hd : ∀ i : Fin 4, |u i - w i| ≤ ‖x - y‖ := fun i ↦ by
    have hci : |u i - w i| ≤ |x i - y i| := by
      fin_cases i
      · exact abs_clamp_sub_le 0 1 (x 0) (y 0)
      · exact abs_clamp_sub_le 0 1 (x 1) (y 1)
      · exact abs_clamp_sub_le 0 1 (x 2) (y 2)
      · exact abs_clamp_sub_le 0 (kappaBar κ) (x 3) (y 3)
    calc |u i - w i| ≤ |x i - y i| := hci
      _ = ‖(x - y) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
  have hprod01 : |u 0 * u 1 - w 0 * w 1| ≤ 2 * ‖x - y‖ := by
    have hsplit : u 0 * u 1 - w 0 * w 1 = (u 0 - w 0) * u 1 + w 0 * (u 1 - w 1) := by ring
    rw [hsplit]
    calc |(u 0 - w 0) * u 1 + w 0 * (u 1 - w 1)|
        ≤ |(u 0 - w 0) * u 1| + |w 0 * (u 1 - w 1)| := abs_add_le _ _
      _ = |u 0 - w 0| * |u 1| + |w 0| * |u 1 - w 1| := by rw [abs_mul, abs_mul]
      _ ≤ |u 0 - w 0| * 1 + 1 * |u 1 - w 1| := by
          gcongr
          · exact abs_le.mpr ⟨by linarith [hu1.1], hu1.2⟩
          · exact abs_le.mpr ⟨by linarith [hw0.1], hw0.2⟩
      _ ≤ ‖x - y‖ * 1 + 1 * ‖x - y‖ := by
          gcongr
          · exact hd 0
          · exact hd 1
      _ = 2 * ‖x - y‖ := by ring
  have hvac : ∀ a b : ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 → |a - b| ≤ ‖x - y‖ →
      |(1 - u 3 / κ) * a - (1 - w 3 / κ) * b| ≤ (1 + 2 / κ) * ‖x - y‖ := by
    intro a b ha hb hab
    have hsplit : (1 - u 3 / κ) * a - (1 - w 3 / κ) * b =
        (a - b) - κ⁻¹ * ((u 3 - w 3) * a + w 3 * (a - b)) := by
      field_simp [hκ.ne']; ring
    rw [hsplit]
    have hinner : |(u 3 - w 3) * a + w 3 * (a - b)| ≤ 2 * ‖x - y‖ := by
      calc |(u 3 - w 3) * a + w 3 * (a - b)|
          ≤ |(u 3 - w 3) * a| + |w 3 * (a - b)| := abs_add_le _ _
        _ = |u 3 - w 3| * |a| + |w 3| * |a - b| := by rw [abs_mul, abs_mul]
        _ ≤ |u 3 - w 3| * 1 + 1 * |a - b| := by
            gcongr
            · exact abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
            · exact abs_le.mpr ⟨by linarith [hw3.1], hw3.2⟩
        _ ≤ ‖x - y‖ * 1 + 1 * ‖x - y‖ := by gcongr; exact hd 3
        _ = 2 * ‖x - y‖ := by ring
    calc |(a - b) - κ⁻¹ * ((u 3 - w 3) * a + w 3 * (a - b))|
        ≤ |a - b| + |κ⁻¹ * ((u 3 - w 3) * a + w 3 * (a - b))| := abs_sub _ _
      _ = |a - b| + κ⁻¹ * |(u 3 - w 3) * a + w 3 * (a - b)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hκ)]
      _ ≤ ‖x - y‖ + κ⁻¹ * (2 * ‖x - y‖) := by gcongr
      _ = (1 + 2 / κ) * ‖x - y‖ := by ring
  set F := sirsvCutoffField β γ ρ κ ω
  have hF0 : |F x 0 - F y 0| ≤ (2 * β + ρ * (1 + 2 / κ) + ω) * ‖x - y‖ := by
    have hsplit : F x 0 - F y 0 =
        -β * (u 0 * u 1 - w 0 * w 1) - ρ * ((1 - u 3 / κ) * u 0 - (1 - w 3 / κ) * w 0) +
          ω * (u 2 - w 2) := by
      simp only [F, sirsvCutoffField_def, sirsvField_apply_zero, u, w]; ring
    have htri := abs_sub (-β * (u 0 * u 1 - w 0 * w 1))
      (ρ * ((1 - u 3 / κ) * u 0 - (1 - w 3 / κ) * w 0))
    rw [hsplit]
    calc |-β * (u 0 * u 1 - w 0 * w 1) - ρ * ((1 - u 3 / κ) * u 0 - (1 - w 3 / κ) * w 0) +
            ω * (u 2 - w 2)|
        ≤ |-β * (u 0 * u 1 - w 0 * w 1) - ρ * ((1 - u 3 / κ) * u 0 - (1 - w 3 / κ) * w 0)| +
            |ω * (u 2 - w 2)| := abs_add_le _ _
      _ ≤ |-β * (u 0 * u 1 - w 0 * w 1)| + |ρ * ((1 - u 3 / κ) * u 0 - (1 - w 3 / κ) * w 0)| +
            |ω * (u 2 - w 2)| := add_le_add_left htri _
      _ = β * |u 0 * u 1 - w 0 * w 1| + ρ * |(1 - u 3 / κ) * u 0 - (1 - w 3 / κ) * w 0| +
            ω * |u 2 - w 2| := by
          rw [abs_mul, abs_neg, abs_of_pos hβ, abs_mul, abs_of_pos hρ, abs_mul, abs_of_pos hω]
      _ ≤ β * (2 * ‖x - y‖) + ρ * ((1 + 2 / κ) * ‖x - y‖) + ω * ‖x - y‖ := by
          gcongr
          · exact hvac (u 0) (w 0) hu0 hw0 (hd 0)
          · exact hd 2
      _ = (2 * β + ρ * (1 + 2 / κ) + ω) * ‖x - y‖ := by ring
  have hF1 : |F x 1 - F y 1| ≤ (2 * β + γ) * ‖x - y‖ := by
    have hsplit : F x 1 - F y 1 = β * (u 0 * u 1 - w 0 * w 1) - γ * (u 1 - w 1) := by
      simp only [F, sirsvCutoffField_def, sirsvField_apply_one, u, w]; ring
    rw [hsplit]
    calc |β * (u 0 * u 1 - w 0 * w 1) - γ * (u 1 - w 1)|
        ≤ |β * (u 0 * u 1 - w 0 * w 1)| + |γ * (u 1 - w 1)| := abs_sub _ _
      _ = β * |u 0 * u 1 - w 0 * w 1| + γ * |u 1 - w 1| := by
          rw [abs_mul, abs_of_pos hβ, abs_mul, abs_of_pos hγ]
      _ ≤ β * (2 * ‖x - y‖) + γ * ‖x - y‖ := by gcongr; exact hd 1
      _ = (2 * β + γ) * ‖x - y‖ := by ring
  have hF2 : |F x 2 - F y 2| ≤ (γ + ω + ρ * (1 + 2 / κ)) * ‖x - y‖ := by
    have hsplit : F x 2 - F y 2 =
        γ * (u 1 - w 1) - ω * (u 2 - w 2) -
          ρ * ((1 - u 3 / κ) * u 2 - (1 - w 3 / κ) * w 2) := by
      simp only [F, sirsvCutoffField_def, sirsvField_apply_two, u, w]; ring
    have htri := abs_sub (γ * (u 1 - w 1)) (ω * (u 2 - w 2))
    rw [hsplit]
    calc |γ * (u 1 - w 1) - ω * (u 2 - w 2) -
            ρ * ((1 - u 3 / κ) * u 2 - (1 - w 3 / κ) * w 2)|
        ≤ |γ * (u 1 - w 1) - ω * (u 2 - w 2)| +
            |ρ * ((1 - u 3 / κ) * u 2 - (1 - w 3 / κ) * w 2)| := abs_sub _ _
      _ ≤ |γ * (u 1 - w 1)| + |ω * (u 2 - w 2)| +
            |ρ * ((1 - u 3 / κ) * u 2 - (1 - w 3 / κ) * w 2)| := add_le_add_left htri _
      _ = γ * |u 1 - w 1| + ω * |u 2 - w 2| +
            ρ * |(1 - u 3 / κ) * u 2 - (1 - w 3 / κ) * w 2| := by
          rw [abs_mul, abs_of_pos hγ, abs_mul, abs_of_pos hω, abs_mul, abs_of_pos hρ]
      _ ≤ γ * ‖x - y‖ + ω * ‖x - y‖ + ρ * ((1 + 2 / κ) * ‖x - y‖) := by
          gcongr
          · exact hd 1
          · exact hd 2
          · exact hvac (u 2) (w 2) hu2 hw2 (hd 2)
      _ = (γ + ω + ρ * (1 + 2 / κ)) * ‖x - y‖ := by ring
  have hF3 : |F x 3 - F y 3| ≤ (2 * ρ * (1 + 2 / κ)) * ‖x - y‖ := by
    have hsplit : F x 3 - F y 3 =
        ρ * ((1 - u 3 / κ) * u 0 - (1 - w 3 / κ) * w 0) +
          ρ * ((1 - u 3 / κ) * u 2 - (1 - w 3 / κ) * w 2) := by
      simp only [F, sirsvCutoffField_def, sirsvField_apply_three, u, w]; ring
    rw [hsplit]
    calc |ρ * ((1 - u 3 / κ) * u 0 - (1 - w 3 / κ) * w 0) +
            ρ * ((1 - u 3 / κ) * u 2 - (1 - w 3 / κ) * w 2)|
        ≤ |ρ * ((1 - u 3 / κ) * u 0 - (1 - w 3 / κ) * w 0)| +
            |ρ * ((1 - u 3 / κ) * u 2 - (1 - w 3 / κ) * w 2)| := abs_add_le _ _
      _ = ρ * |(1 - u 3 / κ) * u 0 - (1 - w 3 / κ) * w 0| +
            ρ * |(1 - u 3 / κ) * u 2 - (1 - w 3 / κ) * w 2| := by
          rw [abs_mul, abs_of_pos hρ, abs_mul, abs_of_pos hρ]
      _ ≤ ρ * ((1 + 2 / κ) * ‖x - y‖) + ρ * ((1 + 2 / κ) * ‖x - y‖) := by
          gcongr
          · exact hvac (u 0) (w 0) hu0 hw0 (hd 0)
          · exact hvac (u 2) (w 2) hu2 hw2 (hd 2)
      _ = (2 * ρ * (1 + 2 / κ)) * ‖x - y‖ := by ring
  have hsum : |(F x - F y) 0| + |(F x - F y) 1| + |(F x - F y) 2| + |(F x - F y) 3| ≤
      (4 * β + 2 * γ + 2 * ω + 4 * ρ * (1 + 2 / κ)) * ‖x - y‖ := by
    simp only [PiLp.sub_apply]
    linarith
  have hle : (4 * β + 2 * γ + 2 * ω + 4 * ρ * (1 + 2 / κ)) * ‖x - y‖ ≤ L * ‖x - y‖ := by
    have : 4 * β + 2 * γ + 2 * ω + 4 * ρ * (1 + 2 / κ) ≤ L := by
      simp only [L]; nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hκ]
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  exact (norm_le_sum_abs (F x - F y)).trans (hsum.trans hle)

namespace «sirs-v»

/-- Global flow on `EuclideanSpace ℝ (Fin 4)` generated by the globally Lipschitz cutoff field
`sirsvCutoffField`. -/
noncomputable def sirsvFlow {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω) :
    Flow ℝ (EuclideanSpace ℝ (Fin 4)) :=
  TauCeti.flowOfLipschitz (sirsvCutoffField β γ ρ κ ω)
    (exists_lipschitzWith_sirsvCutoffField hβ hγ hρ hκ hω).choose_spec

end «sirs-v»

/-- Independence of `sirsvFlow` from the choice of Lipschitz constant for `sirsvCutoffField`. -/
theorem sirsvFlow_eq_flowOfLipschitz {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {K : ℝ≥0} (hK : LipschitzWith K (sirsvCutoffField β γ ρ κ ω)) :
    sirsvFlow hβ hγ hρ hκ hω = TauCeti.flowOfLipschitz (sirsvCutoffField β γ ρ κ ω) hK :=
  TauCeti.flowOfLipschitz_congr _ hK

/-- Every orbit of `sirsvFlow` solves the cutoff ODE at all times $t \in \mathbb{R}$. -/
theorem hasDerivAt_sirsvFlow_cutoff {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    (z₀ : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    HasDerivAt (fun s ↦ sirsvFlow hβ hγ hρ hκ hω s z₀)
      (sirsvCutoffField β γ ρ κ ω (sirsvFlow hβ hγ hρ hκ hω t z₀)) t := by
  unfold sirsvFlow
  exact TauCeti.hasDerivAt_flowOfLipschitz _ z₀ t

/-- An integral curve of `sirsvCutoffField` on `uIcc 0 t` agrees at `t` with `sirsvFlow`
started at `w 0`. -/
theorem eq_sirsvFlow_of_isIntegralCurveOn_cutoff {β γ ρ κ ω t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {w : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hw : IsIntegralCurveOn w (fun _ y ↦ sirsvCutoffField β γ ρ κ ω y) (uIcc 0 t)) :
    w t = sirsvFlow hβ hγ hρ hκ hω t (w 0) := by
  unfold sirsvFlow
  exact TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn _ hw le_rfl

end Papers.arxiv_2109_14000
