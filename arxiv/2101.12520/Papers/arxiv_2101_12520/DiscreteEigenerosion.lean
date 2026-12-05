module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RectilinearThickening
public import Papers.arxiv_2101_12520.DiscretePlaneStrainFEM

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Discrete Eigenerosion Model, Neighborhood Area, and Optimal Length Scale

Formalization of Section 4.1 (first part: Sections 4.1.1--4.1.3 and `\ref{xKpcyU}`) of
Pandolfi, Weinberg, and Ortiz (`arXiv:2101.12520v1`, `eigenphase.tex`, lines 464--538, together
with Figs. `cracksEE.eps` and `eigenerosion.eps`):

1. **Eroded crack element strip and exact $\epsilon$-neighborhood area (`\ref{eq:epsilonVolume}`)**:
   cell count `erodedCellCount a h = ⌈2a/h⌉`, axis-aligned rectangular strip of eroded square
   elements `erodedCrackStrip x₀ y₀ a h` on canonical `closedRect` (`HadwigerEuler`), exact finite
   union of $Q_1$ mesh cells `alignedCrackErodedCells`, and exact planar area
   `eeNeighborhoodArea a ε h` of its closed $\epsilon$-neighborhood (Fig. `eigenerosion.eps`) proved
   via `EuclideanGeometry.volume_real_cthickening_closedRect`.
2. **Discrete eigenerosion inelastic energy and $Q_1$ potential energy (`\ref{xKpcyU}`,
   `\ref{HFGZ4D}`, `\ref{eq:EEInelastic}`)**:
   `eeInelasticEnergy Gc a ε h = (Gc / (2 * ε)) * eeNeighborhoodArea a ε h`, its explicit
   expansion in terms of `⌈2a/h⌉`, `h`, and `ε`, its identification with the scaled planar
   Lebesgue measure of the closed $\epsilon$-thickening, and the concrete $Q_1$ plane-strain
   eigenerosion potential energy `eePotentialEnergy` with eroded-element weight `eeCellWeight`,
   isostatic pinned stiffness `eePinnedStiffness2D` (`PosDef`), Westergaard boundary traction work,
   and unique pinned displacement minimality `eePotentialEnergy_pinned_min_u`.
3. **Optimal length parameter $\epsilon_h$ and global minimality (`\ref{D7TG95}`, `\ref{fF846n}`)**:
   `eeOptimalEps a h = h * √(⌈2a/h⌉ / π)`, value identity
   `eeInelasticEnergy Gc a (eeOptimalEps a h) h = eeOptimalInelasticEnergy Gc a h`, global
   minimality `eeOptimalInelasticEnergy_le_eeInelasticEnergy` (for `0 ≤ Gc`, `0 < ε`), physical
   thickening lower bound `eeOptimalInelasticEnergy_le_volume_real_inelastic` (for `0 ≤ Gc`,
   `0 ≤ h`, `0 < ε`), strict equality iff `ε = eeOptimalEps a h` (for `0 < Gc`, `0 < ε`),
   minimality of `eePotentialEnergy` at `ε = eeOptimalEps a h`, and a joint `m = 2` non-vacuity
   witness `eePotentialEnergy_twoByTwo_witness`.

All results are proved under standard Lean axioms.

## Source correspondence

- `eigenphase.tex`, Section 4.1 (lines 464--538), and
  `{cracksEE.eps,eigenerosion.eps}`:
  - Figs. `\ref{Fig:EE1}` (`cracksEE.eps`), `\ref{Fig:EE2}` (`eigenerosion.eps`), and
    Eq. `\ref{eq:epsilonVolume}`: `erodedCellCount`, `erodedCrackStrip`,
    `alignedCrackErodedCells`, `erodedCrackStrip_eq_biUnion_alignedCrackErodedCells`,
    `volume_real_erodedCrackStrip`, `eeNeighborhoodArea`,
    `volume_real_cthickening_erodedCrackStrip`.
  - Ceiling remainder decomposition (lines 530--538):
    `erodedCellCount_eq_two_mul_div_add_half`, `erodedCellCount_eq_two_mul_div_add`.
  - Eqs. `\ref{HFGZ4D}`, `\ref{eq:EEInelastic}`, and `\ref{xKpcyU}`: `eeInelasticEnergy`,
    `eeInelasticEnergy_eq`, `eeInelasticEnergy_eq_volume_real`, `eeCellWeight`,
    `eePinnedStiffness2D`, `posDef_eePinnedStiffness2D`, `eePotentialEnergy`,
    `eePotentialEnergy_pinned_min_u`.
  - Eqs. `\ref{D7TG95}` and `\ref{fF846n}`: `eeOptimalEps`, `eeOptimalEps_pos`,
    `eeOptimalInelasticEnergy`, `eeInelasticEnergy_eeOptimalEps`,
    `eeOptimalInelasticEnergy_le_eeInelasticEnergy`,
    `eeOptimalInelasticEnergy_le_volume_real_inelastic`,
    `eeInelasticEnergy_eq_eeOptimalInelasticEnergy_iff`, `eePotentialEnergy_min_eps`,
    `eePotentialEnergy_twoByTwo_witness`.

## Formalization notes

None. (In `eigenphase.tex` line 537, the ceiling remainder parameter $\delta$ in
$\lceil 2a/h \rceil = 2a/h + 2\delta$ is bounded by $0 \le \delta < 1$; because
$2a/h \le \lceil 2a/h \rceil < 2a/h + 1$, the sharper bound $0 \le \delta < 1/2$ holds and is
formalized in `erodedCellCount_eq_two_mul_div_add_half` alongside
`erodedCellCount_eq_two_mul_div_add`.)
-/

public section

namespace Papers.arxiv_2101_12520

open Matrix MeasureTheory Metric Set

/-! ### 1. Eroded Crack Element Strip and $\epsilon$-Neighborhood Area -/

section ErodedStrip

/-- Number of eroded square elements $\lceil 2a / h \rceil$ containing an aligned slit crack of
length $2a$ on a regular square grid of mesh size $h$. -/
noncomputable def erodedCellCount (a h : ℝ) : ℕ :=
  Nat.ceil (2 * a / h)

/-- Definitional unfolding of `erodedCellCount`. -/
theorem erodedCellCount_def (a h : ℝ) : erodedCellCount a h = Nat.ceil (2 * a / h) := by
  rfl

/-- For $a > 0$ and $h > 0$, at least one grid cell is eroded. -/
theorem erodedCellCount_pos {a h : ℝ} (ha : 0 < a) (hh : 0 < h) : 0 < erodedCellCount a h := by
  rw [erodedCellCount_def]
  exact Nat.ceil_pos.mpr (by positivity)

/-- Doubling the mesh size replaces $\lceil 2a / h \rceil$ by $\lceil a / h \rceil$. -/
theorem erodedCellCount_two_mul (a h : ℝ) : erodedCellCount a (2 * h) = Nat.ceil (a / h) := by
  rw [erodedCellCount_def]
  congr 1
  ring

/-- Lower ceiling bound $2a / h \le \lceil 2a / h \rceil$. -/
theorem two_mul_div_le_erodedCellCount (a h : ℝ) :
    2 * a / h ≤ (erodedCellCount a h : ℝ) := by
  rw [erodedCellCount_def]
  exact Nat.le_ceil (2 * a / h)

/-- Upper ceiling bound $\lceil 2a / h \rceil < 2a / h + 1$ for $a \ge 0$ and $h \ge 0$. -/
theorem erodedCellCount_lt_two_mul_div_add_one {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    (erodedCellCount a h : ℝ) < 2 * a / h + 1 := by
  rw [erodedCellCount_def]
  exact Nat.ceil_lt_add_one (by positivity)

/-- Exact ceiling remainder decomposition $\lceil 2a / h \rceil = 2a / h + 2\delta$ with the
sharp bound $0 \le \delta < 1/2$ for $a \ge 0$ and $h \ge 0$. -/
theorem erodedCellCount_eq_two_mul_div_add_half {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 / 2 ∧ (erodedCellCount a h : ℝ) = 2 * a / h + 2 * δ := by
  refine ⟨((erodedCellCount a h : ℝ) - 2 * a / h) / 2, ?_, ?_, by ring⟩
  · linarith [two_mul_div_le_erodedCellCount a h]
  · linarith [erodedCellCount_lt_two_mul_div_add_one ha hh]

/-- Ceiling remainder decomposition (`eigenphase.tex`, lines 530--538):
$\lceil 2a / h \rceil = 2a / h + 2\delta$ with $0 \le \delta < 1$ for $a \ge 0$ and $h \ge 0$. -/
theorem erodedCellCount_eq_two_mul_div_add {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ (erodedCellCount a h : ℝ) = 2 * a / h + 2 * δ := by
  rcases erodedCellCount_eq_two_mul_div_add_half ha hh with ⟨δ, h0, hhalf, heq⟩
  exact ⟨δ, h0, by linarith, heq⟩

/-- The string of $\lceil 2a / h \rceil$ eroded square cells of side length $h$ aligned with a
horizontal slit crack of length $2a$, modeled as the canonical closed axis-aligned rectangle
$[x_0, x_0 + \lceil 2a / h \rceil h] \times [y_0, y_0 + h] \subseteq \mathbb{R}^2$
(Fig. `cracksEE.eps`). -/
noncomputable def erodedCrackStrip (x₀ y₀ a h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect x₀ (x₀ + (erodedCellCount a h : ℝ) * h) y₀ (y₀ + h)

/-- Definitional unfolding of `erodedCrackStrip`. -/
theorem erodedCrackStrip_def (x₀ y₀ a h : ℝ) :
    erodedCrackStrip x₀ y₀ a h =
      closedRect x₀ (x₀ + (erodedCellCount a h : ℝ) * h) y₀ (y₀ + h) := by rfl

/-- Coordinatewise membership characterization of `erodedCrackStrip`. -/
@[simp, grind =]
theorem erodedCrackStrip_mem_iff {x₀ y₀ a h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ erodedCrackStrip x₀ y₀ a h ↔
      p 0 ∈ Icc x₀ (x₀ + (erodedCellCount a h : ℝ) * h) ∧ p 1 ∈ Icc y₀ (y₀ + h) := by
  rw [erodedCrackStrip_def, mem_closedRect]
  simp only [mem_Icc, and_assoc]

/-- Finite set of eroded $Q_1$ grid cells `Fin m × Fin m` starting at `(k₀, l₀)` along an
aligned horizontal crack strip of `erodedCellCount a h` cells (Fig. `cracksEE.eps`). -/
noncomputable def alignedCrackErodedCells (m : ℕ) (k₀ l₀ : Fin m) (a h : ℝ) :
    Finset (Fin m × Fin m) :=
  Finset.univ.filter fun kl ↦ kl.2 = l₀ ∧ k₀.1 ≤ kl.1.1 ∧ kl.1.1 < k₀.1 + erodedCellCount a h

/-- Definitional unfolding of `alignedCrackErodedCells`. -/
theorem alignedCrackErodedCells_def (m : ℕ) (k₀ l₀ : Fin m) (a h : ℝ) :
    alignedCrackErodedCells m k₀ l₀ a h =
      Finset.univ.filter fun kl ↦
        kl.2 = l₀ ∧ k₀.1 ≤ kl.1.1 ∧ kl.1.1 < k₀.1 + erodedCellCount a h := by rfl

/-- Membership characterization for `alignedCrackErodedCells`. -/
@[simp, grind =]
theorem mem_alignedCrackErodedCells_iff {m : ℕ} {k₀ l₀ : Fin m} {a h : ℝ}
    {kl : Fin m × Fin m} :
    kl ∈ alignedCrackErodedCells m k₀ l₀ a h ↔
      kl.2 = l₀ ∧ k₀.1 ≤ kl.1.1 ∧ kl.1.1 < k₀.1 + erodedCellCount a h := by
  simp [alignedCrackErodedCells_def]

/-- Exact union identification: `erodedCrackStrip` anchored at mesh node `(x₀ + k₀ h, x₀ + l₀ h)`
equals the union of the square $Q_1$ cells indexed by `alignedCrackErodedCells`. -/
theorem erodedCrackStrip_eq_biUnion_alignedCrackErodedCells {m : ℕ} (k₀ l₀ : Fin m)
    (x₀ a : ℝ) {h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hfit : k₀.1 + erodedCellCount a h ≤ m) :
    erodedCrackStrip (Matrix.gridNode1D x₀ h k₀.1) (Matrix.gridNode1D x₀ h l₀.1) a h =
      ⋃ kl ∈ alignedCrackErodedCells m k₀ l₀ a h,
        closedRect (Matrix.gridNode1D x₀ h kl.1.1) (Matrix.gridNode1D x₀ h (kl.1.1 + 1))
          (Matrix.gridNode1D x₀ h kl.2.1) (Matrix.gridNode1D x₀ h (kl.2.1 + 1)) := by
  ext p
  simp only [erodedCrackStrip_mem_iff, mem_iUnion, mem_alignedCrackErodedCells_iff, mem_closedRect,
    mem_Icc, exists_prop]
  constructor
  · rintro ⟨⟨hx_lo, hx_hi⟩, hy_lo, hy_hi⟩
    set N := erodedCellCount a h
    have hN : 0 < N := erodedCellCount_pos ha hh
    set t : ℝ := (p 0 - Matrix.gridNode1D x₀ h k₀.1) / h
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_lo) hh.le
    have htN : t ≤ N := (div_le_iff₀ hh).mpr (by linarith)
    let r : ℕ := min (Nat.floor t) (N - 1)
    have hr_lt : r < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN one_pos)
    have hkr_lt : k₀.1 + r < m := by omega
    refine ⟨(⟨k₀.1 + r, hkr_lt⟩, l₀), ⟨rfl, Nat.le_add_right _ _, by dsimp; omega⟩, ?_⟩
    have hy1 : Matrix.gridNode1D x₀ h (l₀.1 + 1) = Matrix.gridNode1D x₀ h l₀.1 + h :=
      Matrix.gridNode1D_succ x₀ h l₀.1
    refine ⟨?_, ?_, hy_lo, by linarith⟩
    · by_cases hlt : t < N
      · have hfl : Nat.floor t < N := by
          by_contra hge
          push Not at hge
          have h1 : (N : ℝ) ≤ (Nat.floor t : ℝ) := Nat.cast_le.mpr hge
          have h2 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
          linarith
        have hr_eq : r = Nat.floor t := min_eq_left (by omega)
        have hfl_le : (r : ℝ) ≤ t := hr_eq ▸ Nat.floor_le ht0
        have h1 : (r : ℝ) * h ≤ p 0 - Matrix.gridNode1D x₀ h k₀.1 :=
          (le_div_iff₀ hh).mp hfl_le
        rw [Matrix.gridNode1D_def] at h1 ⊢
        dsimp; push_cast; linarith
      · push Not at hlt
        have ht_eq : t = N := le_antisymm htN hlt
        have hr_eq : r = N - 1 := by
          refine min_eq_right ?_
          rw [ht_eq, Nat.floor_natCast]
          omega
        have hk_le : Matrix.gridNode1D x₀ h (k₀.1 + r) ≤
            Matrix.gridNode1D x₀ h k₀.1 + (N : ℝ) * h := by
          rw [Matrix.gridNode1D_def, Matrix.gridNode1D_def]
          have hle : (r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hr_lt.le
          push_cast; nlinarith
        have hp_eq : p 0 = Matrix.gridNode1D x₀ h k₀.1 + (N : ℝ) * h := by
          have := (div_eq_iff hh.ne').mp ht_eq
          linarith
        dsimp; linarith
    · by_cases hlt : t < N
      · have hfl : Nat.floor t < N := by
          by_contra hge
          push Not at hge
          have h1 : (N : ℝ) ≤ (Nat.floor t : ℝ) := Nat.cast_le.mpr hge
          have h2 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
          linarith
        have hr_eq : r = Nat.floor t := min_eq_left (by omega)
        have hlt1 : t < (r : ℝ) + 1 := hr_eq ▸ Nat.lt_floor_add_one t
        have h1 : p 0 - Matrix.gridNode1D x₀ h k₀.1 ≤ ((r : ℝ) + 1) * h :=
          (div_le_iff₀ hh).mp hlt1.le
        rw [Matrix.gridNode1D_def] at h1 ⊢
        dsimp; push_cast; linarith
      · push Not at hlt
        have ht_eq : t = N := le_antisymm htN hlt
        have hr_eq : r = N - 1 := by
          refine min_eq_right ?_
          rw [ht_eq, Nat.floor_natCast]
          omega
        have hr1 : k₀.1 + r + 1 = k₀.1 + N := by omega
        dsimp
        rw [hr1, Matrix.gridNode1D_def]
        rw [Matrix.gridNode1D_def] at hx_hi
        push_cast; linarith
  · rintro ⟨⟨k, l⟩, ⟨hl, hk0, hkN⟩, hx1, hx2, hy1, hy2⟩
    subst hl
    have hlo : Matrix.gridNode1D x₀ h k₀.1 ≤ Matrix.gridNode1D x₀ h k.1 :=
      Matrix.gridNode1D_mono x₀ hh.le hk0
    have hhi : Matrix.gridNode1D x₀ h (k.1 + 1) ≤
        Matrix.gridNode1D x₀ h k₀.1 + (erodedCellCount a h : ℝ) * h := by
      rw [Matrix.gridNode1D_def, Matrix.gridNode1D_def]
      have hcast : (k.1 + 1 : ℝ) ≤ (k₀.1 : ℝ) + (erodedCellCount a h : ℝ) := by
        exact_mod_cast hkN
      have hdiff : ((k.1 + 1 : ℕ) : ℝ) * h ≤ ((k₀.1 : ℝ) + (erodedCellCount a h : ℝ)) * h := by
        push_cast; exact mul_le_mul_of_nonneg_right hcast hh.le
      linarith
    have hy1' : Matrix.gridNode1D x₀ h (l.1 + 1) = Matrix.gridNode1D x₀ h l.1 + h :=
      Matrix.gridNode1D_succ x₀ h l.1
    exact ⟨⟨hlo.trans hx1, hx2.trans hhi⟩, hy1, by linarith⟩

/-- Planar area $\lceil 2a / h \rceil h^2$ of the eroded cell strip for $h \ge 0$. -/
theorem volume_real_erodedCrackStrip (x₀ y₀ a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    volume.real (erodedCrackStrip x₀ y₀ a h) = (erodedCellCount a h : ℝ) * h ^ 2 := by
  have hx : x₀ ≤ x₀ + (erodedCellCount a h : ℝ) * h := by
    linarith [mul_nonneg (Nat.cast_nonneg (erodedCellCount a h)) hh]
  rw [erodedCrackStrip_def, EuclideanGeometry.volume_real_closedRect hx (by linarith)]
  ring

/-- Closed $\epsilon$-neighborhood area formula (`\ref{eq:epsilonVolume}`, Fig. `eigenerosion.eps`):
$$A_{\epsilon, h} = \lceil 2a / h \rceil h^2 + 2(\lceil 2a / h \rceil + 1) h \epsilon +
\pi \epsilon^2.$$ -/
noncomputable def eeNeighborhoodArea (a ε h : ℝ) : ℝ :=
  (erodedCellCount a h : ℝ) * h ^ 2 +
    2 * ((erodedCellCount a h : ℝ) + 1) * h * ε + Real.pi * ε ^ 2

/-- Definitional unfolding of `eeNeighborhoodArea`. -/
theorem eeNeighborhoodArea_def (a ε h : ℝ) :
    eeNeighborhoodArea a ε h =
      (erodedCellCount a h : ℝ) * h ^ 2 +
        2 * ((erodedCellCount a h : ℝ) + 1) * h * ε + Real.pi * ε ^ 2 := by
  rfl

/-- Nonnegativity of `eeNeighborhoodArea` for $h \ge 0$ and $\epsilon \ge 0$. -/
theorem eeNeighborhoodArea_nonneg (a : ℝ) {ε h : ℝ} (hε : 0 ≤ ε) (hh : 0 ≤ h) :
    0 ≤ eeNeighborhoodArea a ε h := by
  rw [eeNeighborhoodArea_def]
  have hN : (0 : ℝ) ≤ (erodedCellCount a h : ℝ) := Nat.cast_nonneg _
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  positivity

/-- Exact planar Lebesgue measure of the closed $\epsilon$-neighborhood
`Metric.cthickening ε (erodedCrackStrip x₀ y₀ a h)` (`\ref{eq:epsilonVolume}`), independent of the
grid anchor `(x₀, y₀)` and valid for all $h \ge 0$ and $\epsilon \ge 0$. -/
theorem volume_real_cthickening_erodedCrackStrip (x₀ y₀ a : ℝ) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) :
    volume.real (Metric.cthickening ε (erodedCrackStrip x₀ y₀ a h)) =
      eeNeighborhoodArea a ε h := by
  have hx : x₀ ≤ x₀ + (erodedCellCount a h : ℝ) * h := by
    linarith [mul_nonneg (Nat.cast_nonneg (erodedCellCount a h)) hh]
  rw [erodedCrackStrip_def,
    EuclideanGeometry.volume_real_cthickening_closedRect hx (by linarith) hε,
    eeNeighborhoodArea_def]
  ring

end ErodedStrip

/-! ### 2. Discrete Eigenerosion Inelastic Energy and $Q_1$ Potential Energy -/

section DiscreteInelasticEnergy

/-- Discrete eigenerosion inelastic (fracture) energy (`\ref{HFGZ4D}`):
$$E_{\mathrm{EE},\epsilon,h}^i = \frac{G_c}{2\epsilon} A_{\epsilon, h}.$$ -/
noncomputable def eeInelasticEnergy (Gc a ε h : ℝ) : ℝ :=
  (Gc / (2 * ε)) * eeNeighborhoodArea a ε h

/-- Definitional unfolding of `eeInelasticEnergy`. -/
theorem eeInelasticEnergy_def (Gc a ε h : ℝ) :
    eeInelasticEnergy Gc a ε h = (Gc / (2 * ε)) * eeNeighborhoodArea a ε h := by
  rfl

/-- Explicit expansion of the discrete eigenerosion inelastic energy (`\ref{eq:EEInelastic}`):
$$E_{\mathrm{EE},\epsilon,h}^i = \frac{G_c}{2\epsilon}\bigl(\lceil 2a/h \rceil h^2 +
2(\lceil 2a/h \rceil + 1) h \epsilon + \pi\epsilon^2\bigr).$$ -/
theorem eeInelasticEnergy_eq (Gc a ε h : ℝ) :
    eeInelasticEnergy Gc a ε h =
      (Gc / (2 * ε)) *
        ((erodedCellCount a h : ℝ) * h ^ 2 +
          2 * ((erodedCellCount a h : ℝ) + 1) * h * ε + Real.pi * ε ^ 2) := by
  rw [eeInelasticEnergy_def, eeNeighborhoodArea_def]

/-- Geometric identification of `eeInelasticEnergy` with the scaled planar Lebesgue measure
$(G_c / (2\epsilon)) |\mathcal{S}_{a,h,\epsilon}|$ of the closed $\epsilon$-thickening of the
eroded strip. -/
theorem eeInelasticEnergy_eq_volume_real (Gc x₀ y₀ a : ℝ) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) :
    eeInelasticEnergy Gc a ε h =
      (Gc / (2 * ε)) * volume.real (Metric.cthickening ε (erodedCrackStrip x₀ y₀ a h)) := by
  rw [eeInelasticEnergy_def, volume_real_cthickening_erodedCrackStrip x₀ y₀ a hh hε]

/-- Nonnegativity of `eeInelasticEnergy` for $G_c \ge 0$, $h \ge 0$, and $\epsilon \ge 0$. -/
theorem eeInelasticEnergy_nonneg {Gc ε h : ℝ} (a : ℝ) (hGc : 0 ≤ Gc) (hε : 0 ≤ ε) (hh : 0 ≤ h) :
    0 ≤ eeInelasticEnergy Gc a ε h := by
  rw [eeInelasticEnergy_def]
  exact mul_nonneg (div_nonneg hGc (by linarith)) (eeNeighborhoodArea_nonneg a hε hh)

/-- Cellwise regularized elastic stiffness weight $w_{kl} + \eta$ for binary eroded element set
`eroded` ($w_{kl} = 0$ on `eroded`, $w_{kl} = 1$ elsewhere, `\ref{d86dG6}`). -/
noncomputable def eeCellWeight {m : ℕ} (eroded : Finset (Fin m × Fin m)) (η : ℝ)
    (k l : Fin m) (_ _ : ℝ) : ℝ :=
  if (k, l) ∈ eroded then η else 1 + η

/-- Definitional unfolding of `eeCellWeight`. -/
theorem eeCellWeight_def {m : ℕ} (eroded : Finset (Fin m × Fin m)) (η : ℝ)
    (k l : Fin m) (x y : ℝ) :
    eeCellWeight eroded η k l x y = if (k, l) ∈ eroded then η else 1 + η := by rfl

/-- Constant-on-cell continuity of `eeCellWeight`. -/
theorem eeCellWeight_continuousOn {m : ℕ} (eroded : Finset (Fin m × Fin m)) (η x₀ h : ℝ)
    (k l : Fin m) :
    ContinuousOn (fun z : ℝ × ℝ ↦ eeCellWeight eroded η k l z.1 z.2)
      (Icc (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)) ×ˢ
       Icc (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1))) :=
  continuousOn_const

/-- Strict positivity of `eeCellWeight` for `0 < η`. -/
theorem eeCellWeight_pos {m : ℕ} (eroded : Finset (Fin m × Fin m)) {η : ℝ} (hη : 0 < η)
    (k l : Fin m) (x y : ℝ) :
    0 < eeCellWeight eroded η k l x y := by
  rw [eeCellWeight_def]
  split_ifs <;> linarith

/-- Isostatic pinned 2D vector plane-strain $Q_1$ stiffness matrix for the eroded element set
`eroded` with regularization `η`. -/
noncomputable def eePinnedStiffness2D (m : ℕ) (E ν x₀ h : ℝ)
    (eroded : Finset (Fin m × Fin m)) (η : ℝ) :
    Matrix (IsoDispDOF m) (IsoDispDOF m) ℝ :=
  q1PlaneStrainPinnedStiffness2D m E ν x₀ h (eeCellWeight eroded η)

/-- Definitional unfolding of `eePinnedStiffness2D`. -/
theorem eePinnedStiffness2D_def (m : ℕ) (E ν x₀ h : ℝ)
    (eroded : Finset (Fin m × Fin m)) (η : ℝ) :
    eePinnedStiffness2D m E ν x₀ h eroded η =
      q1PlaneStrainPinnedStiffness2D m E ν x₀ h (eeCellWeight eroded η) := by rfl

/-- **Positive definiteness of `eePinnedStiffness2D`** for `[NeZero m]`, `0 < E`, `-1 < ν < 1/2`,
`0 < h`, and `0 < η`. -/
theorem posDef_eePinnedStiffness2D (m : ℕ) [NeZero m] {E ν : ℝ} (hE : 0 < E) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) (x₀ : ℝ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (eroded : Finset (Fin m × Fin m)) :
    (eePinnedStiffness2D m E ν x₀ h eroded η).PosDef :=
  posDef_q1PlaneStrainPinnedStiffness2D hE hν1 hν2 hh
    (eeCellWeight_continuousOn eroded η x₀ h)
    fun k l x _ y _ ↦ eeCellWeight_pos eroded hη k l x y

/-- Discrete eigenerosion total potential energy (`\ref{xKpcyU}`):
$Q_1$ vector plane-strain elastic energy with eroded cell weight `eeCellWeight eroded η`, plus
`eeInelasticEnergy Gc a ε h`, minus exact Westergaard boundary traction work
`q1WestergaardTractionWork`. -/
noncomputable def eePotentialEnergy (m : ℕ) (E ν Gc a σ₀ x₀ h ε η : ℝ)
    (eroded : Finset (Fin m × Fin m))
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) : ℝ :=
  q1PlaneStrainElasticEnergy m E ν x₀ h (eeCellWeight eroded η) u +
    eeInelasticEnergy Gc a ε h -
    q1WestergaardTractionWork m a σ₀ x₀ h u

/-- Definitional unfolding of `eePotentialEnergy`. -/
theorem eePotentialEnergy_def (m : ℕ) (E ν Gc a σ₀ x₀ h ε η : ℝ)
    (eroded : Finset (Fin m × Fin m))
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    eePotentialEnergy m E ν Gc a σ₀ x₀ h ε η eroded u =
      q1PlaneStrainElasticEnergy m E ν x₀ h (eeCellWeight eroded η) u +
        eeInelasticEnergy Gc a ε h -
        q1WestergaardTractionWork m a σ₀ x₀ h u := by rfl

/-- Reduction of `eePotentialEnergy` on rigid-motion-free DOFs `isoEmbed u_pin` to
`quadraticEnergy` plus `eeInelasticEnergy`. -/
theorem eePotentialEnergy_isoEmbed_eq_quadraticEnergy (m : ℕ) (E ν Gc : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (σ₀ x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) (hx_lo : x₀ < -a) (hx_hi : a < x₀ + (m : ℝ) * h)
    (ε η : ℝ) (eroded : Finset (Fin m × Fin m)) (u_pin : IsoDispDOF m → ℝ) :
    eePotentialEnergy m E ν Gc a σ₀ x₀ h ε η eroded (isoEmbed u_pin) =
      quadraticEnergy (eePinnedStiffness2D m E ν x₀ h eroded η)
        (isoRestrict (q1WestergaardTractionVec m a σ₀ x₀ h)) u_pin +
        eeInelasticEnergy Gc a ε h := by
  rw [eePotentialEnergy_def,
    q1PlaneStrainElasticEnergy_eq_dotProduct_mulVec E ν x₀ hh
      (eeCellWeight_continuousOn eroded η x₀ h),
    ← dotProduct_mulVec_q1PlaneStrainPinnedStiffness2D,
    q1WestergaardTractionWork_eq_dotProduct σ₀ x₀ h ha hx_lo hx_hi,
    isoEmbed_dotProduct, quadraticEnergy_def, eePinnedStiffness2D_def]
  ring

/-- **Unique displacement equilibrium minimization for discrete eigenerosion (`\ref{xKpcyU}`)**:
solving `eePinnedStiffness2D *ᵥ u_pin = isoRestrict (q1WestergaardTractionVec ...)` uniquely
minimizes `eePotentialEnergy` over all `isoEmbed v_pin`. -/
theorem eePotentialEnergy_pinned_min_u (m : ℕ) [NeZero m] {E ν : ℝ} (hE : 0 < E)
    (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (Gc : ℝ) {a : ℝ} (ha : 0 ≤ a) (σ₀ x₀ : ℝ) {h : ℝ}
    (hh : 0 < h) (hx_lo : x₀ < -a) (hx_hi : a < x₀ + (m : ℝ) * h) (ε : ℝ) {η : ℝ}
    (hη : 0 < η) (eroded : Finset (Fin m × Fin m)) {u_pin : IsoDispDOF m → ℝ}
    (hsol : eePinnedStiffness2D m E ν x₀ h eroded η *ᵥ u_pin =
      isoRestrict (q1WestergaardTractionVec m a σ₀ x₀ h))
    (v_pin : IsoDispDOF m → ℝ) :
    eePotentialEnergy m E ν Gc a σ₀ x₀ h ε η eroded (isoEmbed u_pin) ≤
      eePotentialEnergy m E ν Gc a σ₀ x₀ h ε η eroded (isoEmbed v_pin) ∧
      (eePotentialEnergy m E ν Gc a σ₀ x₀ h ε η eroded (isoEmbed v_pin) =
        eePotentialEnergy m E ν Gc a σ₀ x₀ h ε η eroded (isoEmbed u_pin) ↔
        v_pin = u_pin) := by
  rw [eePotentialEnergy_isoEmbed_eq_quadraticEnergy m E ν Gc ha σ₀ x₀ hh.le hx_lo hx_hi ε η eroded
      u_pin,
    eePotentialEnergy_isoEmbed_eq_quadraticEnergy m E ν Gc ha σ₀ x₀ hh.le hx_lo hx_hi ε η eroded
      v_pin]
  have hq := quadraticEnergy_le_of_mulVec_eq
    (posDef_eePinnedStiffness2D m hE hν1 hν2 x₀ hh hη eroded) hsol v_pin
  refine ⟨by linarith [hq.1], ⟨fun h ↦ hq.2.mp (by linarith), fun h ↦ by rw [hq.2.mpr h]⟩⟩

end DiscreteInelasticEnergy

/-! ### 3. Optimal Length Parameter $\epsilon_h$ and Global Minimality -/

section OptimalLengthParameter

/-- Optimal eigenerosion length parameter minimizing $E_{\mathrm{EE},\epsilon,h}^i$ at fixed
mesh size $h$ (`\ref{D7TG95}`):
$$\epsilon_h = h \sqrt{\frac{\lceil 2a / h \rceil}{\pi}}.$$ -/
noncomputable def eeOptimalEps (a h : ℝ) : ℝ :=
  h * Real.sqrt ((erodedCellCount a h : ℝ) / Real.pi)

/-- Definitional unfolding of `eeOptimalEps`. -/
theorem eeOptimalEps_def (a h : ℝ) :
    eeOptimalEps a h = h * Real.sqrt ((erodedCellCount a h : ℝ) / Real.pi) := by
  rfl

/-- Positivity of the optimal length parameter $\epsilon_h$ when $a > 0$ and $h > 0$. -/
theorem eeOptimalEps_pos {a h : ℝ} (ha : 0 < a) (hh : 0 < h) : 0 < eeOptimalEps a h := by
  rw [eeOptimalEps_def]
  have hN : (0 : ℝ) < (erodedCellCount a h : ℝ) := Nat.cast_pos.mpr (erodedCellCount_pos ha hh)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Nonnegativity of `eeOptimalEps` for $h \ge 0$. -/
theorem eeOptimalEps_nonneg (a : ℝ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ eeOptimalEps a h := by
  rw [eeOptimalEps_def]
  exact mul_nonneg hh (Real.sqrt_nonneg _)

/-- Optimal discrete eigenerosion inelastic energy (`\ref{fF846n}`):
$$E_{\mathrm{EE},h}^i = G_c h \bigl(1 + \lceil 2a/h \rceil +
\sqrt{\pi \lceil 2a/h \rceil}\bigr).$$ -/
noncomputable def eeOptimalInelasticEnergy (Gc a h : ℝ) : ℝ :=
  Gc * h * (1 + (erodedCellCount a h : ℝ) + Real.sqrt (Real.pi * (erodedCellCount a h : ℝ)))

/-- Definitional unfolding of `eeOptimalInelasticEnergy`. -/
theorem eeOptimalInelasticEnergy_def (Gc a h : ℝ) :
    eeOptimalInelasticEnergy Gc a h =
      Gc * h *
        (1 + (erodedCellCount a h : ℝ) + Real.sqrt (Real.pi * (erodedCellCount a h : ℝ))) := by
  rfl

/-- Nonnegativity of `eeOptimalInelasticEnergy` for $G_c \ge 0$ and $h \ge 0$. -/
theorem eeOptimalInelasticEnergy_nonneg {Gc h : ℝ} (a : ℝ) (hGc : 0 ≤ Gc) (hh : 0 ≤ h) :
    0 ≤ eeOptimalInelasticEnergy Gc a h := by
  rw [eeOptimalInelasticEnergy_def]
  have hN : (0 : ℝ) ≤ (erodedCellCount a h : ℝ) := Nat.cast_nonneg _
  positivity

/-- Completing-the-square identity expressing the excess inelastic energy above the optimal
value for any $\epsilon \ne 0$:
$$E_{\mathrm{EE},\epsilon,h}^i - E_{\mathrm{EE},h}^i =
\frac{G_c}{2\epsilon}\bigl(h\sqrt{\lceil 2a/h \rceil} - \sqrt{\pi}\,\epsilon\bigr)^2.$$ -/
theorem eeInelasticEnergy_sub_eeOptimalInelasticEnergy_eq (Gc a : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (h : ℝ) :
    eeInelasticEnergy Gc a ε h - eeOptimalInelasticEnergy Gc a h =
      (Gc / (2 * ε)) *
        (h * Real.sqrt (erodedCellCount a h : ℝ) - Real.sqrt Real.pi * ε) ^ 2 := by
  have hN : (0 : ℝ) ≤ (erodedCellCount a h : ℝ) := Nat.cast_nonneg _
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  have hsqN : Real.sqrt (erodedCellCount a h : ℝ) ^ 2 = (erodedCellCount a h : ℝ) :=
    Real.sq_sqrt hN
  have hsqPi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi
  have hprod :
      Real.sqrt Real.pi * Real.sqrt (erodedCellCount a h : ℝ) =
        Real.sqrt (Real.pi * (erodedCellCount a h : ℝ)) :=
    (Real.sqrt_mul hpi _).symm
  rw [eeInelasticEnergy_eq, eeOptimalInelasticEnergy_def]
  have hquad :
      (h * Real.sqrt (erodedCellCount a h : ℝ) - Real.sqrt Real.pi * ε) ^ 2 =
        (erodedCellCount a h : ℝ) * h ^ 2 -
          2 * h * Real.sqrt (Real.pi * (erodedCellCount a h : ℝ)) * ε + Real.pi * ε ^ 2 := by
    calc
      (h * Real.sqrt (erodedCellCount a h : ℝ) - Real.sqrt Real.pi * ε) ^ 2
        = h ^ 2 * Real.sqrt (erodedCellCount a h : ℝ) ^ 2 -
            2 * h * (Real.sqrt Real.pi * Real.sqrt (erodedCellCount a h : ℝ)) * ε +
            Real.sqrt Real.pi ^ 2 * ε ^ 2 := by ring
      _ = (erodedCellCount a h : ℝ) * h ^ 2 -
            2 * h * Real.sqrt (Real.pi * (erodedCellCount a h : ℝ)) * ε +
            Real.pi * ε ^ 2 := by rw [hsqN, hsqPi, hprod]; ring
  rw [hquad]
  field_simp [hε]
  ring

/-- Evaluation of $E_{\mathrm{EE},\epsilon,h}^i$ at the optimal length parameter
$\epsilon = \epsilon_h$ yields $E_{\mathrm{EE},h}^i$ (`\ref{fF846n}`). -/
theorem eeInelasticEnergy_eeOptimalEps (Gc : ℝ) {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    eeInelasticEnergy Gc a (eeOptimalEps a h) h = eeOptimalInelasticEnergy Gc a h := by
  have hε0 : eeOptimalEps a h ≠ 0 := (eeOptimalEps_pos ha hh).ne'
  have hN : (0 : ℝ) ≤ (erodedCellCount a h : ℝ) := Nat.cast_nonneg _
  have hzero :
      h * Real.sqrt (erodedCellCount a h : ℝ) -
        Real.sqrt Real.pi * eeOptimalEps a h = 0 := by
    rw [eeOptimalEps_def, Real.sqrt_div hN]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
    ring
  have hdiff := eeInelasticEnergy_sub_eeOptimalInelasticEnergy_eq Gc a hε0 h
  rw [hzero] at hdiff
  linarith [show (Gc / (2 * eeOptimalEps a h)) * 0 ^ 2 = 0 by ring]

/-- **Global variational minimality of $\epsilon_h$**: for any $G_c \ge 0$, $a, h \in \mathbb{R}$,
and $\epsilon > 0$, the discrete eigenerosion inelastic energy is bounded below by
$E_{\mathrm{EE},h}^i$. -/
theorem eeOptimalInelasticEnergy_le_eeInelasticEnergy {Gc : ℝ} (a h : ℝ) {ε : ℝ}
    (hGc : 0 ≤ Gc) (hε : 0 < ε) :
    eeOptimalInelasticEnergy Gc a h ≤ eeInelasticEnergy Gc a ε h := by
  have hdiff := eeInelasticEnergy_sub_eeOptimalInelasticEnergy_eq Gc a hε.ne' h
  have hnonneg :
      0 ≤ (Gc / (2 * ε)) *
        (h * Real.sqrt (erodedCellCount a h : ℝ) - Real.sqrt Real.pi * ε) ^ 2 := by
    positivity
  linarith

/-- Physical-domain variational lower bound in terms of the planar Lebesgue measure of the
closed $\epsilon$-thickening (`\ref{HFGZ4D}`, `\ref{eq:epsilonVolume}`, `\ref{fF846n}`): for
$G_c \ge 0$, $h \ge 0$, and $\epsilon > 0$,
$$E_{\mathrm{EE},h}^i \le \frac{G_c}{2\epsilon}|\mathcal{S}_{a,h,\epsilon}|.$$ -/
theorem eeOptimalInelasticEnergy_le_volume_real_inelastic {Gc : ℝ} (x₀ y₀ a : ℝ) {h ε : ℝ}
    (hGc : 0 ≤ Gc) (hh : 0 ≤ h) (hε : 0 < ε) :
    eeOptimalInelasticEnergy Gc a h ≤
      (Gc / (2 * ε)) * volume.real (Metric.cthickening ε (erodedCrackStrip x₀ y₀ a h)) := by
  rw [← eeInelasticEnergy_eq_volume_real Gc x₀ y₀ a hh hε.le]
  exact eeOptimalInelasticEnergy_le_eeInelasticEnergy a h hGc hε

/-- **Strict uniqueness of the optimal length parameter $\epsilon_h$**: for $G_c > 0$ and
$\epsilon > 0$ (and all $a, h \in \mathbb{R}$), equality
$E_{\mathrm{EE},\epsilon,h}^i = E_{\mathrm{EE},h}^i$ holds iff $\epsilon = \epsilon_h$. -/
theorem eeInelasticEnergy_eq_eeOptimalInelasticEnergy_iff {Gc : ℝ} (a h : ℝ) {ε : ℝ}
    (hGc : 0 < Gc) (hε : 0 < ε) :
    eeInelasticEnergy Gc a ε h = eeOptimalInelasticEnergy Gc a h ↔ ε = eeOptimalEps a h := by
  have hN : (0 : ℝ) ≤ (erodedCellCount a h : ℝ) := Nat.cast_nonneg _
  have hpi_sqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hdiff := eeInelasticEnergy_sub_eeOptimalInelasticEnergy_eq Gc a hε.ne' h
  have hpos : 0 < Gc / (2 * ε) := by positivity
  constructor
  · intro heq
    have hsq0 :
        (Gc / (2 * ε)) *
          (h * Real.sqrt (erodedCellCount a h : ℝ) - Real.sqrt Real.pi * ε) ^ 2 = 0 := by
      linarith
    have hlin :
        h * Real.sqrt (erodedCellCount a h : ℝ) - Real.sqrt Real.pi * ε = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left hpos.ne')
    rw [eeOptimalEps_def, Real.sqrt_div hN]
    field_simp [hpi_sqrt]
    linarith
  · rintro rfl
    have hzero :
        h * Real.sqrt (erodedCellCount a h : ℝ) -
          Real.sqrt Real.pi * eeOptimalEps a h = 0 := by
      rw [eeOptimalEps_def, Real.sqrt_div hN]
      field_simp [hpi_sqrt]
      ring
    rw [hzero] at hdiff
    linarith [show (Gc / (2 * eeOptimalEps a h)) * 0 ^ 2 = 0 by ring]

/-- **Optimal length parameter minimizes the discrete potential energy (`\ref{xKpcyU}`,
`\ref{D7TG95}`)**: for fixed displacement `u`, $G_c \ge 0$, $a > 0$, $h > 0$, and $\epsilon > 0$,
$$\Pi_{\epsilon_h}(u, w) \le \Pi_{\epsilon}(u, w).$$ -/
theorem eePotentialEnergy_min_eps (m : ℕ) (E ν : ℝ) {Gc a : ℝ} (σ₀ x₀ : ℝ) {h ε : ℝ}
    (η : ℝ) (eroded : Finset (Fin m × Fin m))
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ)
    (hGc : 0 ≤ Gc) (ha : 0 < a) (hh : 0 < h) (hε : 0 < ε) :
    eePotentialEnergy m E ν Gc a σ₀ x₀ h (eeOptimalEps a h) η eroded u ≤
      eePotentialEnergy m E ν Gc a σ₀ x₀ h ε η eroded u := by
  rw [eePotentialEnergy_def, eePotentialEnergy_def, eeInelasticEnergy_eeOptimalEps Gc ha hh]
  linarith [eeOptimalInelasticEnergy_le_eeInelasticEnergy a h hGc hε]

/-- Joint concrete `m = 2` witness on `[-5/2, 5/2]^2` (`h = 5/2`) at Table 1 material/crack
parameters connecting `alignedCrackErodedCells`, `erodedCrackStrip`, `eePinnedStiffness2D`,
and unique `(u_pin, ε_h)` potential minimization. -/
theorem eePotentialEnergy_twoByTwo_witness :
    let E : ℝ := 1e6
    let ν : ℝ := 0.25
    let Gc : ℝ := 5.936506e-5
    let σ₀ : ℝ := 10
    let a : ℝ := 0.403125 / 2
    let x₀ : ℝ := -5 / 2
    let h : ℝ := 5 / 2
    let η : ℝ := 1e-6
    let eroded := alignedCrackErodedCells 2 0 1 a h
    let K := eePinnedStiffness2D 2 E ν x₀ h eroded η
    let rhs := isoRestrict (q1WestergaardTractionVec 2 a σ₀ x₀ h)
    let u_pin := K⁻¹ *ᵥ rhs
    eroded = {(0, 1)} ∧
    erodedCrackStrip (Matrix.gridNode1D x₀ h 0) (Matrix.gridNode1D x₀ h 1) a h =
      closedRect (Matrix.gridNode1D x₀ h 0) (Matrix.gridNode1D x₀ h 1)
        (Matrix.gridNode1D x₀ h 1) (Matrix.gridNode1D x₀ h 2) ∧
    K.PosDef ∧
    (∀ v_pin : IsoDispDOF 2 → ℝ,
      eePotentialEnergy 2 E ν Gc a σ₀ x₀ h (eeOptimalEps a h) η eroded (isoEmbed u_pin) ≤
        eePotentialEnergy 2 E ν Gc a σ₀ x₀ h (eeOptimalEps a h) η eroded (isoEmbed v_pin)) ∧
    (∀ ε : ℝ, 0 < ε →
      eePotentialEnergy 2 E ν Gc a σ₀ x₀ h (eeOptimalEps a h) η eroded (isoEmbed u_pin) ≤
        eePotentialEnergy 2 E ν Gc a σ₀ x₀ h ε η eroded (isoEmbed u_pin)) := by
  intro E ν Gc σ₀ a x₀ h η eroded K rhs u_pin
  have hE : 0 < E := by norm_num [E]
  have hν1 : -1 < ν := by norm_num [ν]
  have hν2 : ν < 1 / 2 := by norm_num [ν]
  have hGc : 0 ≤ Gc := by norm_num [Gc]
  have ha : 0 < a := by norm_num [a]
  have hh : 0 < h := by norm_num [h]
  have hη : 0 < η := by norm_num [η]
  have hceil : erodedCellCount a h = 1 := by
    rw [erodedCellCount_def, Nat.ceil_eq_iff (by norm_num)]
    norm_num [a, h]
  have heroded : eroded = {(0, 1)} := by
    ext ⟨k, l⟩
    simp only [eroded, mem_alignedCrackErodedCells_iff, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, _, hk1⟩
      refine ⟨Fin.ext ?_, rfl⟩
      omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, le_rfl, by simp [hceil]⟩
  have hstrip :
      erodedCrackStrip (Matrix.gridNode1D x₀ h 0) (Matrix.gridNode1D x₀ h 1) a h =
        closedRect (Matrix.gridNode1D x₀ h 0) (Matrix.gridNode1D x₀ h 1)
          (Matrix.gridNode1D x₀ h 1) (Matrix.gridNode1D x₀ h 2) := by
    have hu := erodedCrackStrip_eq_biUnion_alignedCrackErodedCells (m := 2) 0 1 x₀ a ha hh
      (by simp [hceil])
    change erodedCrackStrip (Matrix.gridNode1D x₀ h 0) (Matrix.gridNode1D x₀ h 1) a h = _ at hu
    rw [hu, show alignedCrackErodedCells 2 0 1 a h = {(0, 1)} from heroded]
    simp
  have hK : K.PosDef := posDef_eePinnedStiffness2D 2 hE hν1 hν2 x₀ hh hη eroded
  have hsol : K *ᵥ u_pin = rhs := by
    dsimp [u_pin]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit),
      Matrix.one_mulVec]
  have hx_lo : x₀ < -a := by norm_num [x₀, a]
  have hx_hi : a < x₀ + (2 : ℝ) * h := by norm_num [x₀, a, h]
  refine ⟨heroded, hstrip, hK, fun v_pin ↦ ?_, fun ε hε ↦ ?_⟩
  · exact (eePotentialEnergy_pinned_min_u 2 hE hν1 hν2 Gc ha.le σ₀ x₀ hh hx_lo hx_hi
      (eeOptimalEps a h) hη eroded hsol v_pin).1
  · exact eePotentialEnergy_min_eps 2 E ν σ₀ x₀ η eroded (isoEmbed u_pin) hGc ha hh hε

end OptimalLengthParameter

end Papers.arxiv_2101_12520
