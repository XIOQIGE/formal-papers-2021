module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Popescu, Philippe Jacquet, Bernard
   Mans, "Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR
   infrastructure", arXiv:2102.03040 (v1), https://arxiv.org/abs/2102.03040. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hyperfractal Street Grid, Canyon/Manhattan Metrics, and Fractal Dimensions

Geometric foundations for the urban vehicular and 5G NR infrastructure model (`Section 2.1` and
`Section 2.2` of `arXiv:2102.03040v1`):

1. **Dyadic hyperfractal street grid** ($\mathcal{X} = \bigcup_{l=0}^{\infty} \mathcal{X}_l$ in
   $[0, 1]^2 \subset \mathbb{R}^2$): dyadic coordinates `dyadicCoord l k = (2k + 1) / 2^(l+1)`,
   horizontal and vertical street segments `streetSegment l dir k`, level-$l$ grid
   `hyperfractalLevel l`, full street support `hyperfractalSupport ⊆ EuclideanSpace.unitCube 2`,
   and street intersections `intersectionPoint h v i j` ($\mathcal{X}_h \cap \mathcal{X}_v$).
2. **Canyon, Manhattan ($\ell_1$), and Chebyshev ($\ell_\infty$) metrics**: `manhattanDist`,
   `chebyshevDist`, and transmission range `radioRange n = 1 / √n`.
3. **Hyperfractal dimensions**: `mobileFractalDim p` ($d_F$) and `gnbFractalDim p'` ($d_r$) with
   their defining scaling identities (`(1/2)^d_F = (1 - p) / 4` and `(1/2)^d_r = ((1 - p') / 2)^2`).

## Main declarations

- `Papers.«arxiv-2102.03040».planePoint`, `Papers.«arxiv-2102.03040».dyadicCoord`,
  `Papers.«arxiv-2102.03040».StreetDir`, `Papers.«arxiv-2102.03040».streetPoint`,
  `Papers.«arxiv-2102.03040».streetSegment`, `Papers.«arxiv-2102.03040».hyperfractalLevel`,
  `Papers.«arxiv-2102.03040».hyperfractalSupport`,
  `Papers.«arxiv-2102.03040».intersectionPoint`,
  `Papers.«arxiv-2102.03040».hyperfractalIntersections`.
- `Papers.«arxiv-2102.03040».manhattanDist`, `Papers.«arxiv-2102.03040».chebyshevDist`,
  `Papers.«arxiv-2102.03040».radioRange`.
- `Papers.«arxiv-2102.03040».mobileFractalDim`, `Papers.«arxiv-2102.03040».gnbFractalDim`.

## Source correspondence

- `Section 2.1` (`lines 354–360`): `radioRange`, `manhattanDist`, `chebyshevDist`.
- `Section 2.2.1` (`lines 391–442`, `Remark 1`, `\label{eq:d_F}`): `dyadicCoord`, `streetSegment`,
  `hyperfractalLevel`, `hyperfractalSupport`, `mobileFractalDim`, `mobileFractalDim_rpow`,
  `two_le_mobileFractalDim`, `two_lt_mobileFractalDim`.
- `Section 2.2.2` (`lines 473–503`, `Remark 3`, `\label{eq:d_r}`): `intersectionPoint`,
  `hyperfractalIntersections`, `gnbFractalDim`, `gnbFractalDim_rpow`, `two_le_gnbFractalDim`,
  `two_lt_gnbFractalDim`.

## Formalization notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03040

open MeasureTheory ProbabilityTheory Set Real
open scoped Topology

/-! ### 1. Euclidean plane points and dyadic street coordinates -/

section DyadicCoordinates

/-- Canonical point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Function-level unfolding equation for `planePoint`. -/
theorem planePoint_def :
    planePoint = fun x y : ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := rfl

/-- First coordinate of `planePoint x y`. -/
@[simp, grind =]
theorem planePoint_zero (x y : ℝ) : planePoint x y 0 = x := rfl

/-- Second coordinate of `planePoint x y`. -/
@[simp, grind =]
theorem planePoint_one (x y : ℝ) : planePoint x y 1 = y := rfl

/-- Extensionality for `planePoint`. -/
@[simp]
theorem planePoint_inj {x₁ y₁ x₂ y₂ : ℝ} :
    planePoint x₁ y₁ = planePoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congr_arg (· 0) h, by simpa using congr_arg (· 1) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

/-- Continuity of `planePoint` in both coordinates. -/
@[continuity, fun_prop]
theorem continuous_planePoint : Continuous (fun p : ℝ × ℝ ↦ planePoint p.1 p.2) := by
  have hlin : (fun p : ℝ × ℝ ↦ planePoint p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • planePoint 1 0 + p.2 • planePoint 0 1 := by
    ext p i
    fin_cases i <;> simp
  rw [hlin]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

/-- Measurability of `planePoint` in both coordinates. -/
@[fun_prop]
theorem measurable_planePoint : Measurable (fun p : ℝ × ℝ ↦ planePoint p.1 p.2) :=
  continuous_planePoint.measurable

/-- Membership of `planePoint x y` in the unit square `EuclideanSpace.unitCube 2`. -/
theorem planePoint_mem_unitCube_iff {x y : ℝ} :
    planePoint x y ∈ EuclideanSpace.unitCube 2 ↔ x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := by
  rw [EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_two]
  simp

/-- Dyadic street coordinate `(2 * k + 1) / 2 ^ (l + 1)` at level `l` and index `k`. -/
noncomputable def dyadicCoord (l : ℕ) (k : Fin (2 ^ l)) : ℝ :=
  ((2 * (k : ℕ) + 1 : ℕ) : ℝ) / (2 ^ (l + 1) : ℝ)

/-- Function-level unfolding equation for `dyadicCoord`. -/
theorem dyadicCoord_def :
    dyadicCoord = fun (l : ℕ) (k : Fin (2 ^ l)) ↦
      ((2 * (k : ℕ) + 1 : ℕ) : ℝ) / (2 ^ (l + 1) : ℝ) := rfl

/-- Pointwise evaluation of `dyadicCoord`. -/
@[simp, grind =]
theorem dyadicCoord_apply (l : ℕ) (k : Fin (2 ^ l)) :
    dyadicCoord l k = ((2 * (k : ℕ) + 1 : ℕ) : ℝ) / (2 ^ (l + 1) : ℝ) := rfl

/-- Every dyadic street coordinate is strictly positive. -/
theorem dyadicCoord_pos (l : ℕ) (k : Fin (2 ^ l)) : 0 < dyadicCoord l k := by
  rw [dyadicCoord_apply]
  positivity

/-- Every dyadic street coordinate is strictly less than `1`. -/
theorem dyadicCoord_lt_one (l : ℕ) (k : Fin (2 ^ l)) : dyadicCoord l k < 1 := by
  rw [dyadicCoord_apply, div_lt_one (by positivity)]
  have hk : (k : ℕ) + 1 ≤ 2 ^ l := k.isLt
  have hnat : 2 * (k : ℕ) + 1 < 2 ^ (l + 1) := by
    rw [pow_succ']
    omega
  exact_mod_cast hnat

/-- Every dyadic street coordinate lies in `(0, 1)`. -/
theorem dyadicCoord_mem_Ioo (l : ℕ) (k : Fin (2 ^ l)) : dyadicCoord l k ∈ Ioo (0 : ℝ) 1 :=
  ⟨dyadicCoord_pos l k, dyadicCoord_lt_one l k⟩

/-- Every dyadic street coordinate lies in `[0, 1]`. -/
theorem dyadicCoord_mem_Icc (l : ℕ) (k : Fin (2 ^ l)) : dyadicCoord l k ∈ Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self (dyadicCoord_mem_Ioo l k)

private lemma dyadicCoord_eq_imp {l₁ l₂ : ℕ} {k₁ : Fin (2 ^ l₁)} {k₂ : Fin (2 ^ l₂)}
    (hl : l₁ ≤ l₂) (h : dyadicCoord l₁ k₁ = dyadicCoord l₂ k₂) :
    l₁ = l₂ ∧ (k₁ : ℕ) = (k₂ : ℕ) := by
  rw [dyadicCoord_apply, dyadicCoord_apply] at h
  have hcross : ((2 * (k₁ : ℕ) + 1 : ℕ) : ℝ) * (2 ^ (l₂ + 1) : ℝ) =
      ((2 * (k₂ : ℕ) + 1 : ℕ) : ℝ) * (2 ^ (l₁ + 1) : ℝ) := by
    field_simp at h
    linarith
  have hnat : (2 * (k₁ : ℕ) + 1) * 2 ^ (l₂ + 1) = (2 * (k₂ : ℕ) + 1) * 2 ^ (l₁ + 1) := by
    exact_mod_cast hcross
  rcases eq_or_lt_of_le hl with rfl | hlt
  · have hmul : 2 * (k₁ : ℕ) + 1 = 2 * (k₂ : ℕ) + 1 :=
      Nat.eq_of_mul_eq_mul_right (by positivity) hnat
    exact ⟨rfl, by omega⟩
  · exfalso
    have hsplit : l₂ + 1 = (l₂ - l₁) + (l₁ + 1) := by omega
    rw [hsplit, pow_add, ← mul_assoc] at hnat
    have hpos : 0 < 2 ^ (l₁ + 1) := by positivity
    have hmul : (2 * (k₁ : ℕ) + 1) * 2 ^ (l₂ - l₁) = 2 * (k₂ : ℕ) + 1 :=
      Nat.eq_of_mul_eq_mul_right hpos hnat
    have heven : Even ((2 * (k₁ : ℕ) + 1) * 2 ^ (l₂ - l₁)) :=
      (even_two.pow_of_ne_zero (by omega)).mul_left _
    rw [hmul] at heven
    obtain ⟨m, hm⟩ := heven
    omega

/-- Dyadic street coordinates are injective across all levels `l` and indices `k`. -/
theorem dyadicCoord_injective :
    Function.Injective (fun p : (l : ℕ) × Fin (2 ^ l) ↦ dyadicCoord p.1 p.2) := by
  rintro ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ h
  rcases le_total l₁ l₂ with hl | hl
  · obtain ⟨rfl, hk⟩ := dyadicCoord_eq_imp hl h
    congr 1
    exact Fin.ext hk
  · obtain ⟨hl', hk⟩ := dyadicCoord_eq_imp hl h.symm
    subst hl'
    congr 1
    exact Fin.ext hk.symm

/-- Spacing formula between two dyadic coordinates of the same level `l`. -/
theorem dyadicCoord_sub (l : ℕ) (k₁ k₂ : Fin (2 ^ l)) :
    dyadicCoord l k₂ - dyadicCoord l k₁ = ((k₂ : ℝ) - (k₁ : ℝ)) / (2 ^ l : ℝ) := by
  rw [dyadicCoord_apply, dyadicCoord_apply]
  push_cast
  rw [pow_succ']
  ring

end DyadicCoordinates

/-! ### 2. Hyperfractal street grid and intersections -/

section StreetGrid

/-- Orientation of a street in the hyperfractal grid (`horiz` or `vert`). -/
inductive StreetDir : Type
  | horiz : StreetDir
  | vert : StreetDir
  deriving DecidableEq, Repr

/-- Finite enumeration of street orientations (`horiz` and `vert`). -/
instance instFintypeStreetDir : Fintype StreetDir where
  elems := {.horiz, .vert}
  complete x := by cases x <;> simp

/-- Cardinality of `StreetDir` is `2`. -/
@[simp]
theorem card_streetDir : Fintype.card StreetDir = 2 := rfl

/-- Point at coordinate `t ∈ ℝ` along the `k`-th street of orientation `dir` and level `l`. -/
noncomputable def streetPoint (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  match dir with
  | .horiz => planePoint t (dyadicCoord l k)
  | .vert => planePoint (dyadicCoord l k) t

/-- Function-level unfolding equation for `streetPoint`. -/
theorem streetPoint_def (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) :
    streetPoint l dir k = fun t ↦
      match dir with
      | .horiz => planePoint t (dyadicCoord l k)
      | .vert => planePoint (dyadicCoord l k) t := rfl

/-- Evaluation of `streetPoint` on a horizontal street. -/
@[simp, grind =]
theorem streetPoint_horiz (l : ℕ) (k : Fin (2 ^ l)) (t : ℝ) :
    streetPoint l .horiz k t = planePoint t (dyadicCoord l k) := rfl

/-- Evaluation of `streetPoint` on a vertical street. -/
@[simp, grind =]
theorem streetPoint_vert (l : ℕ) (k : Fin (2 ^ l)) (t : ℝ) :
    streetPoint l .vert k t = planePoint (dyadicCoord l k) t := rfl

/-- Continuity of `streetPoint l dir k`. -/
@[continuity, fun_prop]
theorem continuous_streetPoint (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) :
    Continuous (streetPoint l dir k) := by
  cases dir
  · exact continuous_planePoint.comp (continuous_id.prodMk continuous_const)
  · exact continuous_planePoint.comp (continuous_const.prodMk continuous_id)

/-- Measurability of `streetPoint l dir k`. -/
@[fun_prop]
theorem measurable_streetPoint (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) :
    Measurable (streetPoint l dir k) :=
  (continuous_streetPoint l dir k).measurable

/-- Injectivity of `streetPoint l dir k` along the street parameter `t`. -/
theorem streetPoint_injective (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) :
    Function.Injective (streetPoint l dir k) := by
  intro t₁ t₂ h
  cases dir
  · simpa using h
  · simpa using h

/-- Every point on a unit street segment `t ∈ [0, 1]` lies in `EuclideanSpace.unitCube 2`. -/
theorem streetPoint_mem_unitCube (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    streetPoint l dir k t ∈ EuclideanSpace.unitCube 2 := by
  cases dir
  · rw [streetPoint_horiz, planePoint_mem_unitCube_iff]
    exact ⟨ht, dyadicCoord_mem_Icc l k⟩
  · rw [streetPoint_vert, planePoint_mem_unitCube_iff]
    exact ⟨dyadicCoord_mem_Icc l k, ht⟩

/-- Disjointness of distinct parallel streets: if `(l₁, k₁) ≠ (l₂, k₂)`, horizontal (resp. vertical)
streets of those indices have no point in common. -/
theorem streetPoint_eq_same_dir_iff (dir : StreetDir)
    {l₁ l₂ : ℕ} {k₁ : Fin (2 ^ l₁)} {k₂ : Fin (2 ^ l₂)} {t₁ t₂ : ℝ} :
    streetPoint l₁ dir k₁ t₁ = streetPoint l₂ dir k₂ t₂ ↔
      t₁ = t₂ ∧ (⟨l₁, k₁⟩ : (l : ℕ) × Fin (2 ^ l)) = ⟨l₂, k₂⟩ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases dir
    · simp only [streetPoint_horiz, planePoint_inj] at h
      exact ⟨h.1, @dyadicCoord_injective ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ h.2⟩
    · simp only [streetPoint_vert, planePoint_inj] at h
      exact ⟨h.2, @dyadicCoord_injective ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ h.1⟩
  · rintro ⟨rfl, hlk⟩
    cases hlk
    rfl

/-- The unit street segment `streetPoint l dir k '' [0, 1]` of level `l`. -/
noncomputable def streetSegment (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  streetPoint l dir k '' Icc (0 : ℝ) 1

/-- Function-level unfolding equation for `streetSegment`. -/
theorem streetSegment_def (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) :
    streetSegment l dir k = streetPoint l dir k '' Icc (0 : ℝ) 1 := rfl

/-- Measurability of `streetSegment l dir k`. -/
theorem measurableSet_streetSegment (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) :
    MeasurableSet (streetSegment l dir k) :=
  (isCompact_Icc.image (continuous_streetPoint l dir k)).measurableSet

/-- The level-`l` street grid $\mathcal{X}_l$ as the union of horizontal and vertical segments at
dyadic depth `l`. -/
noncomputable def hyperfractalLevel (l : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ (dir : StreetDir) (k : Fin (2 ^ l)), streetSegment l dir k

/-- Function-level unfolding equation for `hyperfractalLevel`. -/
theorem hyperfractalLevel_def (l : ℕ) :
    hyperfractalLevel l = ⋃ (dir : StreetDir) (k : Fin (2 ^ l)), streetSegment l dir k := rfl

/-- Measurability of `hyperfractalLevel l`. -/
theorem measurableSet_hyperfractalLevel (l : ℕ) :
    MeasurableSet (hyperfractalLevel l) :=
  MeasurableSet.iUnion fun dir ↦ MeasurableSet.iUnion fun k ↦ measurableSet_streetSegment l dir k

/-- The full hyperfractal street support $\mathcal{X} = \bigcup_{l=0}^{\infty} \mathcal{X}_l$. -/
noncomputable def hyperfractalSupport : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ l : ℕ, hyperfractalLevel l

/-- Function-level unfolding equation for `hyperfractalSupport`. -/
theorem hyperfractalSupport_def :
    hyperfractalSupport = ⋃ l : ℕ, hyperfractalLevel l := rfl

/-- Measurability of `hyperfractalSupport`. -/
theorem measurableSet_hyperfractalSupport : MeasurableSet hyperfractalSupport :=
  MeasurableSet.iUnion measurableSet_hyperfractalLevel

/-- The hyperfractal street support $\mathcal{X}$ is contained in `EuclideanSpace.unitCube 2`. -/
theorem hyperfractalSupport_subset_unitCube :
    hyperfractalSupport ⊆ EuclideanSpace.unitCube 2 := by
  rintro x ⟨_, ⟨l, rfl⟩, _, ⟨dir, rfl⟩, _, ⟨k, rfl⟩, t, ht, rfl⟩
  exact streetPoint_mem_unitCube l dir k ht

/-- Intersection `(dyadicCoord v i, dyadicCoord h j)` of a horizontal street of level `h`
and a vertical street of level `v`. -/
noncomputable def intersectionPoint (h v : ℕ) (i : Fin (2 ^ v)) (j : Fin (2 ^ h)) :
    EuclideanSpace ℝ (Fin 2) :=
  planePoint (dyadicCoord v i) (dyadicCoord h j)

/-- Function-level unfolding equation for `intersectionPoint`. -/
theorem intersectionPoint_def :
    intersectionPoint = fun (h v : ℕ) (i : Fin (2 ^ v)) (j : Fin (2 ^ h)) ↦
      planePoint (dyadicCoord v i) (dyadicCoord h j) := rfl

/-- Pointwise evaluation of `intersectionPoint`. -/
@[simp, grind =]
theorem intersectionPoint_apply (h v : ℕ) (i : Fin (2 ^ v)) (j : Fin (2 ^ h)) :
    intersectionPoint h v i j = planePoint (dyadicCoord v i) (dyadicCoord h j) := rfl

/-- An intersection `(h, v, i, j)` lies on the horizontal street `(h, .horiz, j)`. -/
theorem intersectionPoint_mem_horiz (h v : ℕ) (i : Fin (2 ^ v)) (j : Fin (2 ^ h)) :
    intersectionPoint h v i j ∈ streetSegment h .horiz j :=
  ⟨dyadicCoord v i, dyadicCoord_mem_Icc v i, rfl⟩

/-- An intersection `(h, v, i, j)` lies on the vertical street `(v, .vert, i)`. -/
theorem intersectionPoint_mem_vert (h v : ℕ) (i : Fin (2 ^ v)) (j : Fin (2 ^ h)) :
    intersectionPoint h v i j ∈ streetSegment v .vert i :=
  ⟨dyadicCoord h j, dyadicCoord_mem_Icc h j, rfl⟩

/-- Every street intersection belongs to `hyperfractalSupport`. -/
theorem intersectionPoint_mem_hyperfractalSupport (h v : ℕ) (i : Fin (2 ^ v)) (j : Fin (2 ^ h)) :
    intersectionPoint h v i j ∈ hyperfractalSupport :=
  mem_iUnion.mpr ⟨h, mem_iUnion.mpr ⟨.horiz, mem_iUnion.mpr
    ⟨j, intersectionPoint_mem_horiz h v i j⟩⟩⟩

/-- Every street intersection belongs to `EuclideanSpace.unitCube 2`. -/
theorem intersectionPoint_mem_unitCube (h v : ℕ) (i : Fin (2 ^ v)) (j : Fin (2 ^ h)) :
    intersectionPoint h v i j ∈ EuclideanSpace.unitCube 2 :=
  hyperfractalSupport_subset_unitCube (intersectionPoint_mem_hyperfractalSupport h v i j)

/-- Injectivity of `intersectionPoint` across all `(h, v, i, j)`. -/
theorem intersectionPoint_injective :
    Function.Injective
      (fun q : (h : ℕ) × (v : ℕ) × Fin (2 ^ v) × Fin (2 ^ h) ↦
        intersectionPoint q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rintro ⟨h₁, v₁, i₁, j₁⟩ ⟨h₂, v₂, i₂, j₂⟩ h
  simp only [intersectionPoint_apply, planePoint_inj] at h
  have hv := @dyadicCoord_injective ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ h.1
  have hh := @dyadicCoord_injective ⟨h₁, j₁⟩ ⟨h₂, j₂⟩ h.2
  cases hv
  cases hh
  rfl

/-- Set of all dyadic street intersections in the hyperfractal grid. -/
noncomputable def hyperfractalIntersections : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (fun q : (h : ℕ) × (v : ℕ) × Fin (2 ^ v) × Fin (2 ^ h) ↦
    intersectionPoint q.1 q.2.1 q.2.2.1 q.2.2.2)

/-- Function-level unfolding equation for `hyperfractalIntersections`. -/
theorem hyperfractalIntersections_def :
    hyperfractalIntersections =
      Set.range (fun q : (h : ℕ) × (v : ℕ) × Fin (2 ^ v) × Fin (2 ^ h) ↦
        intersectionPoint q.1 q.2.1 q.2.2.1 q.2.2.2) := rfl

/-- `hyperfractalIntersections` is countable and hence measurable. -/
theorem measurableSet_hyperfractalIntersections : MeasurableSet hyperfractalIntersections :=
  (Set.countable_range _).measurableSet

end StreetGrid

/-! ### 3. Canyon, Manhattan, and Chebyshev distances -/

section Distances

/-- Manhattan ($\ell_1$) distance `|x₀ - y₀| + |x₁ - y₁|` on `EuclideanSpace ℝ (Fin 2)`. -/
def manhattanDist (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |x 0 - y 0| + |x 1 - y 1|

/-- Function-level unfolding equation for `manhattanDist`. -/
theorem manhattanDist_def :
    manhattanDist = fun x y : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - y 0| + |x 1 - y 1| := rfl

/-- Pointwise evaluation of `manhattanDist`. -/
@[simp, grind =]
theorem manhattanDist_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist x y = |x 0 - y 0| + |x 1 - y 1| := rfl

/-- Nonnegativity of `manhattanDist`. -/
theorem manhattanDist_nonneg (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ manhattanDist x y := by
  rw [manhattanDist_apply]
  positivity

/-- Symmetry of `manhattanDist`. -/
theorem manhattanDist_symm (x y : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist x y = manhattanDist y x := by
  simp only [manhattanDist_apply, abs_sub_comm]

/-- Triangle inequality for `manhattanDist`. -/
theorem manhattanDist_triangle (x y z : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist x z ≤ manhattanDist x y + manhattanDist y z := by
  simp only [manhattanDist_apply]
  linarith [abs_sub_le (x 0) (y 0) (z 0), abs_sub_le (x 1) (y 1) (z 1)]

/-- Definiteness of `manhattanDist`. -/
theorem manhattanDist_eq_zero_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist x y = 0 ↔ x = y := by
  rw [manhattanDist_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : |x 0 - y 0| = 0 := by linarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]
  have h1 : |x 1 - y 1| = 0 := by linarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]
  ext i
  fin_cases i
  · exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  · exact sub_eq_zero.mp (abs_eq_zero.mp h1)

/-- Chebyshev ($\ell_\infty$) distance `max |x₀ - y₀| |x₁ - y₁|` on `EuclideanSpace ℝ (Fin 2)`. -/
def chebyshevDist (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max |x 0 - y 0| |x 1 - y 1|

/-- Function-level unfolding equation for `chebyshevDist`. -/
theorem chebyshevDist_def :
    chebyshevDist = fun x y : EuclideanSpace ℝ (Fin 2) ↦ max |x 0 - y 0| |x 1 - y 1| := rfl

/-- Pointwise evaluation of `chebyshevDist`. -/
@[simp, grind =]
theorem chebyshevDist_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    chebyshevDist x y = max |x 0 - y 0| |x 1 - y 1| := rfl

/-- Nonnegativity of `chebyshevDist`. -/
theorem chebyshevDist_nonneg (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ chebyshevDist x y := by
  rw [chebyshevDist_apply]
  exact le_max_of_le_left (abs_nonneg _)

/-- Symmetry of `chebyshevDist`. -/
theorem chebyshevDist_symm (x y : EuclideanSpace ℝ (Fin 2)) :
    chebyshevDist x y = chebyshevDist y x := by
  simp only [chebyshevDist_apply, abs_sub_comm]

/-- Triangle inequality for `chebyshevDist`. -/
theorem chebyshevDist_triangle (x y z : EuclideanSpace ℝ (Fin 2)) :
    chebyshevDist x z ≤ chebyshevDist x y + chebyshevDist y z := by
  simp only [chebyshevDist_apply, max_le_iff]
  refine ⟨?_, ?_⟩
  · exact (abs_sub_le (x 0) (y 0) (z 0)).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le (x 1) (y 1) (z 1)).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Chebyshev distance is bounded above by Manhattan distance. -/
theorem chebyshevDist_le_manhattanDist (x y : EuclideanSpace ℝ (Fin 2)) :
    chebyshevDist x y ≤ manhattanDist x y := by
  rw [chebyshevDist_apply, manhattanDist_apply, max_le_iff]
  exact ⟨le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)⟩

/-- Radio transmission range `1 / √n` on the unit square for `n` mobile users.
Guarded by `0 < n` (`1 ≤ n`) in all downstream theorems. -/
noncomputable def radioRange (n : ℕ) : ℝ :=
  1 / Real.sqrt n

/-- Function-level unfolding equation for `radioRange`. -/
theorem radioRange_def : radioRange = fun n : ℕ ↦ 1 / Real.sqrt n := rfl

/-- Pointwise evaluation of `radioRange`. -/
@[simp, grind =]
theorem radioRange_apply (n : ℕ) : radioRange n = 1 / Real.sqrt n := rfl

/-- Positivity of `radioRange n` for `0 < n`. -/
theorem radioRange_pos {n : ℕ} (hn : 0 < n) : 0 < radioRange n := by
  rw [radioRange_apply]
  positivity

/-- Upper bound `radioRange n ≤ 1` for `1 ≤ n`. -/
theorem radioRange_le_one {n : ℕ} (hn : 1 ≤ n) : radioRange n ≤ 1 := by
  rw [radioRange_apply, div_le_one (by positivity)]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact Real.one_le_sqrt.mpr hn1

end Distances

/-! ### 4. Fractal dimensions `d_F` and `d_r` -/

section FractalDimensions

/-- Fractal dimension `log(4 / (1 - p)) / log 2` of the mobile users' hyperfractal intensity
measure for parameter `p < 1`. -/
noncomputable def mobileFractalDim (p : ℝ) : ℝ :=
  Real.log (4 / (1 - p)) / Real.log 2

/-- Function-level unfolding equation for `mobileFractalDim`. -/
theorem mobileFractalDim_def :
    mobileFractalDim = fun p : ℝ ↦ Real.log (4 / (1 - p)) / Real.log 2 := rfl

/-- Pointwise evaluation of `mobileFractalDim`. -/
@[simp, grind =]
theorem mobileFractalDim_apply (p : ℝ) :
    mobileFractalDim p = Real.log (4 / (1 - p)) / Real.log 2 := rfl

/-- Defining scaling identity `(1 / 2) ^ mobileFractalDim p = (1 - p) / 4` for `p < 1`. -/
theorem mobileFractalDim_rpow {p : ℝ} (hp : p < 1) :
    (1 / 2 : ℝ) ^ mobileFractalDim p = (1 - p) / 4 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [mobileFractalDim_apply, Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv,
    neg_mul, ← mul_div_assoc, mul_comm (Real.log 2), mul_div_cancel_right₀ _ hlog2,
    Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Lower bound `2 ≤ mobileFractalDim p` for `0 ≤ p < 1`. -/
theorem two_le_mobileFractalDim {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    2 ≤ mobileFractalDim p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mobileFractalDim_apply, le_div_iff₀ hlog2, ← Real.log_rpow (by norm_num)]
  refine Real.log_le_log (by norm_num) ?_
  norm_num
  rw [le_div_iff₀ hq]
  linarith

/-- Strict lower bound `2 < mobileFractalDim p` for `0 < p < 1`. -/
theorem two_lt_mobileFractalDim {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 < mobileFractalDim p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mobileFractalDim_apply, lt_div_iff₀ hlog2, ← Real.log_rpow (by norm_num)]
  refine Real.log_lt_log (by norm_num) ?_
  norm_num
  rw [lt_div_iff₀ hq]
  linarith

/-- Fractal dimension `2 * (log(2 / (1 - p')) / log 2)` of the gNB infrastructure intensity
measure for parameter `p' < 1`. -/
noncomputable def gnbFractalDim (p' : ℝ) : ℝ :=
  2 * (Real.log (2 / (1 - p')) / Real.log 2)

/-- Function-level unfolding equation for `gnbFractalDim`. -/
theorem gnbFractalDim_def :
    gnbFractalDim = fun p' : ℝ ↦ 2 * (Real.log (2 / (1 - p')) / Real.log 2) := rfl

/-- Pointwise evaluation of `gnbFractalDim`. -/
@[simp, grind =]
theorem gnbFractalDim_apply (p' : ℝ) :
    gnbFractalDim p' = 2 * (Real.log (2 / (1 - p')) / Real.log 2) := rfl

/-- Defining scaling identity `(1 / 2) ^ gnbFractalDim p' = ((1 - p') / 2) ^ 2` for `p' < 1`. -/
theorem gnbFractalDim_rpow {p' : ℝ} (hp' : p' < 1) :
    (1 / 2 : ℝ) ^ gnbFractalDim p' = ((1 - p') / 2) ^ 2 := by
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [gnbFractalDim_apply, Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
  have hexp : -Real.log 2 * (2 * (Real.log (2 / (1 - p')) / Real.log 2)) =
      ((2 : ℕ) : ℝ) * -Real.log (2 / (1 - p')) := by
    norm_num
    field_simp
  rw [hexp, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Equivalent form `((1 - p') / 2) ^ (2 : ℕ) = 2 ^ (-gnbFractalDim p')` for `p' < 1`. -/
theorem one_sub_div_two_sq_eq_two_rpow_neg_gnbFractalDim {p' : ℝ} (hp' : p' < 1) :
    ((1 - p') / 2) ^ 2 = (2 : ℝ) ^ (-gnbFractalDim p') := by
  rw [← gnbFractalDim_rpow hp', one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

/-- Lower bound `2 ≤ gnbFractalDim p'` for `0 ≤ p' < 1`. -/
theorem two_le_gnbFractalDim {p' : ℝ} (hp0 : 0 ≤ p') (hp1 : p' < 1) :
    2 ≤ gnbFractalDim p' := by
  have hq' : 0 < 1 - p' := sub_pos.mpr hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 : ℝ) ≤ Real.log (2 / (1 - p')) / Real.log 2 := by
    rw [one_le_div hlog2]
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hq']
    linarith
  rw [gnbFractalDim_apply]
  linarith

/-- Strict lower bound `2 < gnbFractalDim p'` for `0 < p' < 1`. -/
theorem two_lt_gnbFractalDim {p' : ℝ} (hp0 : 0 < p') (hp1 : p' < 1) :
    2 < gnbFractalDim p' := by
  have hq' : 0 < 1 - p' := sub_pos.mpr hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 : ℝ) < Real.log (2 / (1 - p')) / Real.log 2 := by
    rw [one_lt_div hlog2]
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ hq']
    linarith
  rw [gnbFractalDim_apply]
  linarith

end FractalDimensions

end Papers.arxiv_2102_03040
