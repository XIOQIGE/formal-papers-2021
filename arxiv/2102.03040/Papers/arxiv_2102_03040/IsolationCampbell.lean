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

public import Papers.arxiv_2102_03040.HyperfractalProcesses
public import Papers.arxiv_2102_03040.IntersectionCounting

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Canyon Isolation Void Balls and Campbell Expectation Linkage

Stochastic-geometric bridge connecting the mobile and gNB Poisson point processes to the scalar
isolation integrals (`Section 2.2`, `Section 3.1`, and `Section 3.2` of `arXiv:2102.03040v1`):

1. **One-leg and two-leg void balls**: `streetBall`, `horizStreetBall`, `horizTwoLegBall`, exact
   intensity-measure masses, and exact void probabilities `streetIsolationProb` and
   `twoLegIsolationProb` under `gnbPoissonLaw ρ p'`.
2. **Spatial canyon isolation ball & Campbell's formula**: `canyonIsolationBall z R` on
   `EuclideanSpace ℝ (Fin 2)` (recording all gNB intersections on the street(s) containing `z`
   within distance `< R`), proof that it coincides almost everywhere on each street segment with
   `streetBall` (since countable street crossings have 1D Lebesgue measure zero), and exact
   Campbell expectation identity connecting the joint expectation of isolated mobile points under
   `mobilePoissonLaw (n : ℝ) p` and `gnbPoissonLaw ρ p'` directly to
   `expectedIsolatedNodes n p ρ p' = n * expectedIsolationProb n p ρ p'`.

## Main declarations

- `Papers.«arxiv-2102.03040».streetBall`, `Papers.«arxiv-2102.03040».horizStreetBall`,
  `Papers.«arxiv-2102.03040».horizTwoLegBall`.
- `Papers.«arxiv-2102.03040».streetIsolationProb`,
  `Papers.«arxiv-2102.03040».gnb_streetBall_voidProb`,
  `Papers.«arxiv-2102.03040».twoLegIsolationProb`,
  `Papers.«arxiv-2102.03040».gnb_oneLeg_and_twoLeg_voidProb`.
- `Papers.«arxiv-2102.03040».expectedIsolationProb`,
  `Papers.«arxiv-2102.03040».expectedIsolatedNodes`.
- `Papers.«arxiv-2102.03040».canyonIsolationBall`,
  `Papers.«arxiv-2102.03040».integral_canyonVoidProb_mobileIntensityMeasure`,
  `Papers.«arxiv-2102.03040».campbell_expectedIsolatedNodes`.

## Source correspondence

- `Section 3.1` (`lines 540–561`, Eq. `(3)`): `streetBall`, `horizStreetBall`,
  `streetIsolationProb`, `gnb_streetBall_voidProb`, `expectedIsolationProb`,
  `expectedIsolatedNodes`, `campbell_expectedIsolatedNodes`.
- `Section 3.2` (`lines 645–697`): `horizTwoLegBall`, `disjoint_horizStreetBall_horizTwoLegBall`,
  `twoLegIsolationProb`, `gnb_horizTwoLegBall_voidProb`, `gnb_oneLeg_and_twoLeg_voidProb`.

## Formalization notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03040

open Filter Function MeasureTheory ProbabilityTheory Set Real TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. One-leg street void balls (horizontal and vertical symmetry) -/

/-- Set of intersections on street `(l, dir, k)` within strict distance `< R` of coordinate `x`. -/
noncomputable def streetBall (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  match dir with
  | .horiz =>
      { z | ∃ (V : ℕ) (i : Fin (2 ^ V)),
        z = intersectionPoint l V i k ∧ |dyadicCoord V i - x| < R }
  | .vert =>
      { z | ∃ (H : ℕ) (j : Fin (2 ^ H)),
        z = intersectionPoint H l k j ∧ |dyadicCoord H j - x| < R }

/-- Function-level unfolding equation for `streetBall`. -/
theorem streetBall_def (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    streetBall l dir k x R =
      match dir with
      | .horiz =>
          { z | ∃ (V : ℕ) (i : Fin (2 ^ V)),
            z = intersectionPoint l V i k ∧ |dyadicCoord V i - x| < R }
      | .vert =>
          { z | ∃ (H : ℕ) (j : Fin (2 ^ H)),
            z = intersectionPoint H l k j ∧ |dyadicCoord H j - x| < R } := rfl

/-- Set of intersections on horizontal street `(H, .horiz, j)` within strict distance `< R` of
abscissa `x`. -/
noncomputable def horizStreetBall (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  streetBall H .horiz j x R

/-- Function-level unfolding equation for `horizStreetBall`. -/
theorem horizStreetBall_def (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) :
    horizStreetBall H j x R =
      { z | ∃ (V : ℕ) (i : Fin (2 ^ V)),
        z = intersectionPoint H V i j ∧ |dyadicCoord V i - x| < R } := rfl

/-- Every point of `streetBall l dir k x R` belongs to `hyperfractalIntersections`. -/
theorem streetBall_subset_intersections (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    streetBall l dir k x R ⊆ hyperfractalIntersections := by
  cases dir
  · rintro z ⟨V, i, rfl, _⟩
    exact ⟨⟨l, V, i, k⟩, rfl⟩
  · rintro z ⟨H, j, rfl, _⟩
    exact ⟨⟨H, l, k, j⟩, rfl⟩

/-- Every point of `horizStreetBall H j x R` belongs to `hyperfractalIntersections`. -/
theorem horizStreetBall_subset_intersections (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) :
    horizStreetBall H j x R ⊆ hyperfractalIntersections :=
  streetBall_subset_intersections H .horiz j x R

/-- Symmetry `intersectionMean ρ p' H V = intersectionMean ρ p' V H`. -/
theorem intersectionMean_comm (ρ p' : ℝ) (H V : ℕ) :
    intersectionMean ρ p' H V = intersectionMean ρ p' V H := by
  simp only [intersectionMean_apply, intersectionProb_apply, add_comm]

/-- Summability of `(coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V`
for `0 ≤ ρ` and `0 ≤ p' ≤ 1`. -/
theorem summable_coveredIntersectionsCount_mul_intersectionMean
    {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (H : ℕ) (x R : ℝ) :
    Summable fun V : ℕ ↦
      (coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V := by
  rcases eq_or_lt_of_le hp'0 with rfl | hp'_pos
  · simp [intersectionMean_apply]
  · have h1m0 : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1
    have h1m1 : 1 - p' < 1 := sub_lt_self 1 hp'_pos
    refine Summable.of_nonneg_of_le
      (fun V ↦ mul_nonneg (Nat.cast_nonneg _) (intersectionMean_nonneg hρ hp'1 H V))
      (fun V ↦ ?_)
      ((summable_geometric_of_lt_one h1m0 h1m1).mul_left
        (ρ * (p') ^ 2 * ((1 - p') / 2) ^ H))
    have hcard : (coveredIntersectionsCount V x R : ℝ) ≤ (2 ^ V : ℝ) := by
      exact_mod_cast coveredIntersectionsCount_le_two_pow V x R
    rw [intersectionMean_apply, intersectionProb_apply, pow_add]
    calc (coveredIntersectionsCount V x R : ℝ) *
          (ρ * ((p') ^ 2 * (((1 - p') / 2) ^ H * ((1 - p') / 2) ^ V)))
        ≤ (2 ^ V : ℝ) * (ρ * ((p') ^ 2 * (((1 - p') / 2) ^ H * ((1 - p') / 2) ^ V))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ρ * (p') ^ 2 * ((1 - p') / 2) ^ H * ((2 : ℝ) ^ V * ((1 - p') / 2) ^ V) := by ring
      _ = ρ * (p') ^ 2 * ((1 - p') / 2) ^ H * (1 - p') ^ V := by
          rw [← mul_pow]
          ring

/-- Exact `gnbIntensityMeasure` mass of `streetBall l dir k x R` for both orientations `dir`. -/
theorem gnbIntensityMeasure_streetBall {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    (gnbIntensityMeasure ρ p' (streetBall l dir k x R)).toReal =
      ∑' V : ℕ, (coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' l V := by
  classical
  have hAm : MeasurableSet (streetBall l dir k x R) :=
    ((Set.countable_range intersectionOfIdx).mono
      (streetBall_subset_intersections l dir k x R)).measurableSet
  rw [gnbIntensityMeasure_apply ρ p' hAm]
  have hsum_real := summable_coveredIntersectionsCount_mul_intersectionMean hρ hp'0 hp'1 l x R
  cases dir
  · have hsplit : ∀ q : IntersectionIdx,
        (streetBall l .horiz k x R).indicator
            (fun _ ↦ ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1))
            (intersectionOfIdx q) =
        if q.1 = l ∧ (q.2.2.2 : ℕ) = (k : ℕ) ∧ |dyadicCoord q.2.1 q.2.2.1 - x| < R then
          ENNReal.ofReal (intersectionMean ρ p' l q.2.1)
        else 0 := by
      rintro ⟨h, v, i, j'⟩
      dsimp only
      by_cases hc : h = l ∧ (j' : ℕ) = (k : ℕ) ∧ |dyadicCoord v i - x| < R
      · rcases hc with ⟨rfl, hj, hdist⟩
        have hj' : j' = k := Fin.ext hj
        subst hj'
        have hmem : intersectionOfIdx ⟨h, v, i, j'⟩ ∈ streetBall h .horiz j' x R :=
          ⟨v, i, rfl, hdist⟩
        rw [Set.indicator_of_mem hmem]
        simp only [true_and, hdist, ↓reduceIte]
      · have hnmem : intersectionOfIdx ⟨h, v, i, j'⟩ ∉ streetBall l .horiz k x R := by
          rintro ⟨V', i', heq, hd'⟩
          have hinj := @intersectionOfIdx_injective ⟨h, v, i, j'⟩ ⟨l, V', i', k⟩ heq
          cases hinj
          exact hc ⟨rfl, rfl, hd'⟩
        rw [Set.indicator_of_notMem hnmem]
        simp only [hc, ↓reduceIte]
    simp_rw [hsplit]
    rw [tsum_sigma', tsum_eq_single l (fun h hh ↦ by simp [hh])]
    have hH_eq : (∑' q : (v : ℕ) × Fin (2 ^ v) × Fin (2 ^ l),
        if l = l ∧ (q.2.2 : ℕ) = (k : ℕ) ∧ |dyadicCoord q.1 q.2.1 - x| < R then
          ENNReal.ofReal (intersectionMean ρ p' l q.1)
        else 0) =
        ∑' V : ℕ, ENNReal.ofReal
          ((coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' l V) := by
      rw [tsum_sigma']
      refine tsum_congr fun V ↦ ?_
      change (∑' p : Fin (2 ^ V) × Fin (2 ^ l),
        if l = l ∧ (p.2 : ℕ) = (k : ℕ) ∧ |dyadicCoord V p.1 - x| < R then
          ENNReal.ofReal (intersectionMean ρ p' l V)
        else 0) = _
      rw [tsum_fintype, Fintype.sum_prod_type]
      dsimp only
      have hsum_i : ∀ i : Fin (2 ^ V),
          (∑ j' : Fin (2 ^ l),
            if l = l ∧ (j' : ℕ) = (k : ℕ) ∧ |dyadicCoord V i - x| < R then
              ENNReal.ofReal (intersectionMean ρ p' l V)
            else 0) =
          if |dyadicCoord V i - x| < R then
            ENNReal.ofReal (intersectionMean ρ p' l V)
          else 0 := by
        intro i
        rw [Finset.sum_eq_single k]
        · simp only [true_and]
        · intro j' _ hj'
          have hne : (j' : ℕ) ≠ (k : ℕ) := fun hv ↦ hj' (Fin.ext hv)
          simp only [hne, true_and, false_and, ↓reduceIte]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      refine (Finset.sum_congr rfl fun i _ ↦ hsum_i i).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
    rw [hH_eq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun V ↦ mul_nonneg (Nat.cast_nonneg _) (intersectionMean_nonneg hρ hp'1 l V)) hsum_real,
      ENNReal.toReal_ofReal (tsum_nonneg fun V ↦
        mul_nonneg (Nat.cast_nonneg _) (intersectionMean_nonneg hρ hp'1 l V))]
  · have hsplit : ∀ q : IntersectionIdx,
        (streetBall l .vert k x R).indicator
            (fun _ ↦ ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1))
            (intersectionOfIdx q) =
        if q.2.1 = l ∧ (q.2.2.1 : ℕ) = (k : ℕ) ∧ |dyadicCoord q.1 q.2.2.2 - x| < R then
          ENNReal.ofReal (intersectionMean ρ p' l q.1)
        else 0 := by
      rintro ⟨h, v, i, j⟩
      dsimp only
      by_cases hc : v = l ∧ (i : ℕ) = (k : ℕ) ∧ |dyadicCoord h j - x| < R
      · rcases hc with ⟨rfl, hi, hdist⟩
        have hi' : i = k := Fin.ext hi
        subst hi'
        have hmem : intersectionOfIdx ⟨h, v, i, j⟩ ∈ streetBall v .vert i x R :=
          ⟨h, j, rfl, hdist⟩
        rw [Set.indicator_of_mem hmem, intersectionMean_comm]
        simp only [true_and, hdist, ↓reduceIte]
      · have hnmem : intersectionOfIdx ⟨h, v, i, j⟩ ∉ streetBall l .vert k x R := by
          rintro ⟨H', j', heq, hd'⟩
          have hinj := @intersectionOfIdx_injective ⟨h, v, i, j⟩ ⟨H', l, k, j'⟩ heq
          cases hinj
          exact hc ⟨rfl, rfl, hd'⟩
        rw [Set.indicator_of_notMem hnmem]
        simp only [hc, ↓reduceIte]
    simp_rw [hsplit]
    rw [tsum_sigma']
    have hV_eq : (∑' H : ℕ, ∑' q : (v : ℕ) × Fin (2 ^ v) × Fin (2 ^ H),
        if q.1 = l ∧ (q.2.1 : ℕ) = (k : ℕ) ∧ |dyadicCoord H q.2.2 - x| < R then
          ENNReal.ofReal (intersectionMean ρ p' l H)
        else 0) =
        ∑' H : ℕ, ENNReal.ofReal
          ((coveredIntersectionsCount H x R : ℝ) * intersectionMean ρ p' l H) := by
      refine tsum_congr fun H ↦ ?_
      rw [tsum_sigma', tsum_eq_single l (fun v hv ↦ by simp [hv])]
      change (∑' p : Fin (2 ^ l) × Fin (2 ^ H),
        if l = l ∧ (p.1 : ℕ) = (k : ℕ) ∧ |dyadicCoord H p.2 - x| < R then
          ENNReal.ofReal (intersectionMean ρ p' l H)
        else 0) = _
      rw [tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single k]
      · simp only [true_and]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
      · intro i _ hi
        have hne : (i : ℕ) ≠ (k : ℕ) := fun hv ↦ hi (Fin.ext hv)
        simp only [hne, true_and, false_and, ↓reduceIte, Finset.sum_const_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hV_eq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun H ↦ mul_nonneg (Nat.cast_nonneg _) (intersectionMean_nonneg hρ hp'1 l H)) hsum_real,
      ENNReal.toReal_ofReal (tsum_nonneg fun H ↦
        mul_nonneg (Nat.cast_nonneg _) (intersectionMean_nonneg hρ hp'1 l H))]

/-- Exact `gnbIntensityMeasure` mass of `horizStreetBall H j x R`. -/
theorem gnbIntensityMeasure_horizStreetBall {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) :
    (gnbIntensityMeasure ρ p' (horizStreetBall H j x R)).toReal =
      ∑' V : ℕ, (coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V :=
  gnbIntensityMeasure_streetBall hρ hp'0 hp'1 H .horiz j x R

/-- Exact street isolation probability `exp(-∑' V, N_V(x, R) * p(H, V))`. -/
noncomputable def streetIsolationProb (ρ p' : ℝ) (H : ℕ) (x R : ℝ) : ℝ :=
  Real.exp (-∑' V : ℕ, (coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V)

/-- Function-level unfolding equation for `streetIsolationProb`. -/
theorem streetIsolationProb_def :
    streetIsolationProb = fun (ρ p' : ℝ) (H : ℕ) (x R : ℝ) ↦
      Real.exp (-∑' V : ℕ, (coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V) := rfl

/-- Pointwise evaluation of `streetIsolationProb`. -/
@[simp, grind =]
theorem streetIsolationProb_apply (ρ p' : ℝ) (H : ℕ) (x R : ℝ) :
    streetIsolationProb ρ p' H x R =
      Real.exp (-∑' V : ℕ, (coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V) := rfl

/-- Positivity of `streetIsolationProb`. -/
theorem streetIsolationProb_pos (ρ p' : ℝ) (H : ℕ) (x R : ℝ) :
    0 < streetIsolationProb ρ p' H x R :=
  Real.exp_pos _

/-- Upper bound `streetIsolationProb ρ p' H x R ≤ 1` for `0 ≤ ρ` and `p' ≤ 1`. -/
theorem streetIsolationProb_le_one {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'1 : p' ≤ 1)
    (H : ℕ) (x R : ℝ) :
    streetIsolationProb ρ p' H x R ≤ 1 := by
  rw [streetIsolationProb_apply, Real.exp_le_one_iff]
  have hnonneg : 0 ≤ ∑' V : ℕ, (coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V :=
    tsum_nonneg fun V ↦ mul_nonneg (Nat.cast_nonneg _) (intersectionMean_nonneg hρ hp'1 H V)
  linarith

/-- Antitonicity of `streetIsolationProb ρ p' H x R` in the radius `R`
for `0 ≤ ρ` and `0 ≤ p' ≤ 1`. -/
theorem streetIsolationProb_antitone {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (H : ℕ) (x : ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    streetIsolationProb ρ p' H x R₂ ≤ streetIsolationProb ρ p' H x R₁ := by
  rw [streetIsolationProb_apply, streetIsolationProb_apply, Real.exp_le_exp]
  have hs1 := summable_coveredIntersectionsCount_mul_intersectionMean hρ hp'0 hp'1 H x R₁
  have hs2 := summable_coveredIntersectionsCount_mul_intersectionMean hρ hp'0 hp'1 H x R₂
  have hle : (∑' V : ℕ, (coveredIntersectionsCount V x R₁ : ℝ) * intersectionMean ρ p' H V) ≤
      ∑' V : ℕ, (coveredIntersectionsCount V x R₂ : ℝ) * intersectionMean ρ p' H V :=
    hs1.tsum_le_tsum (fun V ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast coveredIntersectionsCount_mono V x hR)
      (intersectionMean_nonneg hρ hp'1 H V)) hs2
  linarith

/-- Void probability of `streetBall l dir k x R` under `gnbPoissonLaw ρ p'` equals
`streetIsolationProb ρ p' l x R`. -/
theorem gnb_streetBall_voidProb {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω (streetBall l dir k x R) = 0} =
      streetIsolationProb ρ p' l x R := by
  rw [Measure.real_def, gnb_voidProb_eq hρ hp'0 hp'1 (streetBall_subset_intersections l dir k x R),
    gnbIntensityMeasure_streetBall hρ hp'0 hp'1 l dir k x R, streetIsolationProb_apply,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Void probability of `horizStreetBall H j x R` under `gnbPoissonLaw ρ p'` equals
`streetIsolationProb ρ p' H x R`. -/
theorem gnb_horizStreetBall_voidProb {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) :
    (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω (horizStreetBall H j x R) = 0} =
      streetIsolationProb ρ p' H x R :=
  gnb_streetBall_voidProb hρ hp'0 hp'1 H .horiz j x R

/-! ### 2. Two-leg void balls and independent factorization -/

/-- Set of intersections not on horizontal street `(H, .horiz, j)` within two-leg Manhattan
distance `< R` of `(x, dyadicCoord H j)`. -/
noncomputable def horizTwoLegBall (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  { z | ∃ (h v : ℕ) (i : Fin (2 ^ v)) (j' : Fin (2 ^ h)),
    z = intersectionPoint h v i j' ∧
    (h ≠ H ∨ (j' : ℕ) ≠ (j : ℕ)) ∧
    |dyadicCoord v i - x| + |dyadicCoord h j' - dyadicCoord H j| < R }

/-- Function-level unfolding equation for `horizTwoLegBall`. -/
theorem horizTwoLegBall_def :
    horizTwoLegBall = fun (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) ↦
      { z | ∃ (h v : ℕ) (i : Fin (2 ^ v)) (j' : Fin (2 ^ h)),
        z = intersectionPoint h v i j' ∧
        (h ≠ H ∨ (j' : ℕ) ≠ (j : ℕ)) ∧
        |dyadicCoord v i - x| + |dyadicCoord h j' - dyadicCoord H j| < R } := rfl

/-- Every point of `horizTwoLegBall H j x R` belongs to `hyperfractalIntersections`. -/
theorem horizTwoLegBall_subset_intersections (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) :
    horizTwoLegBall H j x R ⊆ hyperfractalIntersections := by
  rintro z ⟨h, v, i, j', rfl, _⟩
  exact ⟨⟨h, v, i, j'⟩, rfl⟩

/-- `horizStreetBall H j x R₁` and `horizTwoLegBall H j x R₂` are disjoint for all `R₁, R₂`. -/
theorem disjoint_horizStreetBall_horizTwoLegBall (H : ℕ) (j : Fin (2 ^ H)) (x R₁ R₂ : ℝ) :
    Disjoint (horizStreetBall H j x R₁) (horizTwoLegBall H j x R₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨V, i, rfl, _⟩ ⟨h, v, i', j', heq, hne, _⟩
  have hinj := @intersectionOfIdx_injective ⟨H, V, i, j⟩ ⟨h, v, i', j'⟩ heq
  cases hinj
  rcases hne with hH | hjj
  · exact hH rfl
  · exact hjj rfl

/-- Two-leg void probability `J(H, R)` on horizontal street `(H, .horiz, j)` at abscissa `x`. -/
noncomputable def twoLegIsolationProb (ρ p' : ℝ) (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) : ℝ :=
  Real.exp (-(gnbIntensityMeasure ρ p' (horizTwoLegBall H j x R)).toReal)

/-- Function-level unfolding equation for `twoLegIsolationProb`. -/
theorem twoLegIsolationProb_def :
    twoLegIsolationProb = fun (ρ p' : ℝ) (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) ↦
      Real.exp (-(gnbIntensityMeasure ρ p' (horizTwoLegBall H j x R)).toReal) := rfl

/-- Void probability of `horizTwoLegBall H j x R` under `gnbPoissonLaw ρ p'` equals
`twoLegIsolationProb ρ p' H j x R`. -/
theorem gnb_horizTwoLegBall_voidProb {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (H : ℕ) (j : Fin (2 ^ H)) (x R : ℝ) :
    (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω (horizTwoLegBall H j x R) = 0} =
      twoLegIsolationProb ρ p' H j x R := by
  rw [Measure.real_def, gnb_voidProb_eq hρ hp'0 hp'1 (horizTwoLegBall_subset_intersections H j x R),
    twoLegIsolationProb, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Joint one-leg and two-leg void probability factors into the product
`streetIsolationProb ρ p' H x R₁ * twoLegIsolationProb ρ p' H j x R₂`. -/
theorem gnb_oneLeg_and_twoLeg_voidProb {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (H : ℕ) (j : Fin (2 ^ H)) (x R₁ R₂ : ℝ) :
    (gnbPoissonLaw ρ p').real
        {ω | gnbSupportMeasure ω (horizStreetBall H j x R₁) = 0 ∧
          gnbSupportMeasure ω (horizTwoLegBall H j x R₂) = 0} =
      streetIsolationProb ρ p' H x R₁ * twoLegIsolationProb ρ p' H j x R₂ := by
  rw [gnb_void_inter_probReal hρ hp'0 hp'1
    (horizStreetBall_subset_intersections H j x R₁)
    (horizTwoLegBall_subset_intersections H j x R₂)
    (disjoint_horizStreetBall_horizTwoLegBall H j x R₁ R₂),
    gnb_horizStreetBall_voidProb hρ hp'0 hp'1 H j x R₁,
    gnb_horizTwoLegBall_voidProb hρ hp'0 hp'1 H j x R₂]

/-! ### 3. Measurability, integrability, and Campbell expectation formula -/

/-- Measurability of `x ↦ (coveredIntersectionsCount V x R : ℝ)`. -/
@[fun_prop]
theorem measurable_coveredIntersectionsCount (V : ℕ) (R : ℝ) :
    Measurable fun x : ℝ ↦ (coveredIntersectionsCount V x R : ℝ) := by
  classical
  have heq : (fun x : ℝ ↦ (coveredIntersectionsCount V x R : ℝ)) =
      fun x : ℝ ↦ ∑ i : Fin (2 ^ V),
        (Ioo (dyadicCoord V i - R) (dyadicCoord V i + R)).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    rw [coveredIntersectionsCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : |dyadicCoord V i - x| < R
    · have hx : x ∈ Ioo (dyadicCoord V i - R) (dyadicCoord V i + R) := by
        rw [abs_sub_lt_iff] at h
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [ite_eq_left h, Set.indicator_of_mem hx, Nat.cast_one]
    · have hx : x ∉ Ioo (dyadicCoord V i - R) (dyadicCoord V i + R) := by
        intro hx'
        apply h
        rw [abs_sub_lt_iff]
        exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      rw [ite_eq_right h, Set.indicator_of_notMem hx, Nat.cast_zero]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    measurable_const.indicator measurableSet_Ioo

/-- Measurability of `x ↦ streetIsolationProb ρ p' H x R` for `0 ≤ ρ` and `0 ≤ p' ≤ 1`. -/
@[fun_prop]
theorem measurable_streetIsolationProb {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (H : ℕ) (R : ℝ) :
    Measurable fun x : ℝ ↦ streetIsolationProb ρ p' H x R := by
  have heq : (fun x : ℝ ↦ streetIsolationProb ρ p' H x R) =
      fun x : ℝ ↦ Real.exp (-∑' V : ℕ,
        (coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V) := by
    ext x
    exact streetIsolationProb_apply ρ p' H x R
  rw [heq]
  refine Real.continuous_exp.measurable.comp ?_
  refine measurable_of_tendsto_metrizable
    (f := fun (N : ℕ) (x : ℝ) ↦ -∑ V ∈ Finset.range N,
      (coveredIntersectionsCount V x R : ℝ) * intersectionMean ρ p' H V)
    (fun N ↦ ?_) (tendsto_pi_nhds.mpr fun x ↦ ?_)
  · exact (Finset.measurable_sum (Finset.range N) fun V _ ↦
      (measurable_coveredIntersectionsCount V R).mul_const _).neg
  · exact (summable_coveredIntersectionsCount_mul_intersectionMean
      hρ hp'0 hp'1 H x R).hasSum.tendsto_sum_nat.neg

/-- Integrability of `x ↦ streetIsolationProb ρ p' H x R` on `[0, 1]`. -/
theorem integrableOn_streetIsolationProb {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (H : ℕ) (R : ℝ) :
    IntegrableOn (fun x : ℝ ↦ streetIsolationProb ρ p' H x R) (Icc (0 : ℝ) 1) volume := by
  refine IntegrableOn.of_bound (by simp [Real.volume_Icc])
    (measurable_streetIsolationProb hρ hp'0 hp'1 H R).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (streetIsolationProb_pos ρ p' H x R).le]
  exact streetIsolationProb_le_one hρ hp'1 H x R

/-- Expected fraction `I_n` of isolated mobile nodes:
`I_n = ∑' H : ℕ, p * (1 - p) ^ H * ∫ x in Icc 0 1, streetIsolationProb ρ p' H x (radioRange n)`. -/
noncomputable def expectedIsolationProb (n : ℕ) (p ρ p' : ℝ) : ℝ :=
  ∑' H : ℕ, p * (1 - p) ^ H *
    ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x (radioRange n)

/-- Function-level unfolding equation for `expectedIsolationProb`. -/
theorem expectedIsolationProb_def :
    expectedIsolationProb = fun (n : ℕ) (p ρ p' : ℝ) ↦
      ∑' H : ℕ, p * (1 - p) ^ H *
        ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x (radioRange n) := rfl

/-- Expected total number `n * I_n` of isolated mobile nodes. -/
noncomputable def expectedIsolatedNodes (n : ℕ) (p ρ p' : ℝ) : ℝ :=
  (n : ℝ) * expectedIsolationProb n p ρ p'

/-- Function-level unfolding equation for `expectedIsolatedNodes`. -/
theorem expectedIsolatedNodes_def :
    expectedIsolatedNodes = fun (n : ℕ) (p ρ p' : ℝ) ↦
      (n : ℝ) * expectedIsolationProb n p ρ p' := rfl

/-- Spatial canyon isolation ball around `z ∈ EuclideanSpace ℝ (Fin 2)` of radius `R`:
the union of all street-intersection balls on every street `(l, dir, k)` passing through `z`. -/
noncomputable def canyonIsolationBall (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  { w | ∃ q : IntersectionIdx, w = intersectionOfIdx q ∧
    ((z 1 = dyadicCoord q.1 q.2.2.2 ∧ |dyadicCoord q.2.1 q.2.2.1 - z 0| < R) ∨
     (z 0 = dyadicCoord q.2.1 q.2.2.1 ∧ |dyadicCoord q.1 q.2.2.2 - z 1| < R)) }

/-- Function-level unfolding equation for `canyonIsolationBall`. -/
theorem canyonIsolationBall_def (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    canyonIsolationBall z R =
      { w | ∃ q : IntersectionIdx, w = intersectionOfIdx q ∧
        ((z 1 = dyadicCoord q.1 q.2.2.2 ∧ |dyadicCoord q.2.1 q.2.2.1 - z 0| < R) ∨
         (z 0 = dyadicCoord q.2.1 q.2.2.1 ∧ |dyadicCoord q.1 q.2.2.2 - z 1| < R)) } := rfl

/-- Every point of `canyonIsolationBall z R` belongs to `hyperfractalIntersections`. -/
theorem canyonIsolationBall_subset_intersections (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    canyonIsolationBall z R ⊆ hyperfractalIntersections := by
  rintro w ⟨q, rfl, _⟩
  exact ⟨q, rfl⟩

/-- At any non-crossing abscissa `t` (`∀ l' k', t ≠ dyadicCoord l' k'`),
`canyonIsolationBall (streetPoint l dir k t) R` equals `streetBall l dir k t R`. -/
theorem canyonIsolationBall_streetPoint_eq {l : ℕ} {dir : StreetDir} {k : Fin (2 ^ l)}
    {t R : ℝ} (ht : ∀ (l' : ℕ) (k' : Fin (2 ^ l')), t ≠ dyadicCoord l' k') :
    canyonIsolationBall (streetPoint l dir k t) R = streetBall l dir k t R := by
  cases dir
  · ext w
    simp only [canyonIsolationBall_def, streetBall_def, streetPoint_horiz, planePoint_zero,
      planePoint_one, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h, v, i, j⟩, rfl, ⟨hh, hdist⟩ | ⟨ht_eq, _⟩⟩
      · have hhj := @dyadicCoord_injective ⟨l, k⟩ ⟨h, j⟩ hh
        cases hhj
        exact ⟨v, i, rfl, hdist⟩
      · exact absurd ht_eq (ht v i)
    · rintro ⟨V, i, rfl, hdist⟩
      exact ⟨⟨l, V, i, k⟩, rfl, Or.inl ⟨rfl, hdist⟩⟩
  · ext w
    simp only [canyonIsolationBall_def, streetBall_def, streetPoint_vert, planePoint_zero,
      planePoint_one, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h, v, i, j⟩, rfl, ⟨ht_eq, _⟩ | ⟨hv, hdist⟩⟩
      · exact absurd ht_eq (ht h j)
      · have hvi := @dyadicCoord_injective ⟨l, k⟩ ⟨v, i⟩ hv
        cases hvi
        exact ⟨h, j, rfl, hdist⟩
    · rintro ⟨H, j, rfl, hdist⟩
      exact ⟨⟨H, l, k, j⟩, rfl, Or.inr ⟨rfl, hdist⟩⟩

/-- Spatial canyon void probability `z ↦ P(Ξ(canyonIsolationBall z R) = 0)`. -/
noncomputable def canyonVoidProb (ρ p' R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω (canyonIsolationBall z R) = 0}

/-- Function-level unfolding equation for `canyonVoidProb`. -/
theorem canyonVoidProb_def (ρ p' R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    canyonVoidProb ρ p' R z =
      (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω (canyonIsolationBall z R) = 0} := rfl

/-- Joint measurability of `(z, ω) ↦ if gnbSupportMeasure ω (canyonIsolationBall z R) = 0`
`then 1 else 0`. -/
theorem measurable_canyonIsolatedIndicator (R : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
      if gnbSupportMeasure p.2 (canyonIsolationBall p.1 R) = 0 then (1 : ℝ) else 0) := by
  have hset : {p : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) |
      gnbSupportMeasure p.2 (canyonIsolationBall p.1 R) = 0} =
      ⋂ q : IntersectionIdx,
        ({p | 1 ≤ p.2 {intersectionOfIdx q}} ∩
          ({p | p.1 1 = dyadicCoord q.1 q.2.2.2 ∧ |dyadicCoord q.2.1 q.2.2.1 - p.1 0| < R} ∪
           {p | p.1 0 = dyadicCoord q.2.1 q.2.2.1 ∧ |dyadicCoord q.1 q.2.2.2 - p.1 1| < R}))ᶜ := by
    ext ⟨z, ω⟩
    simp only [Set.mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff, mem_union,
      gnbSupportMeasure_def, Measure.sum_apply _
        (((Set.countable_range intersectionOfIdx).mono
          (canyonIsolationBall_subset_intersections z R)).measurableSet),
      tsum_eq_zero_iff]
    refine forall_congr' fun q ↦ ?_
    have hAm : MeasurableSet (canyonIsolationBall z R) :=
      ((Set.countable_range intersectionOfIdx).mono
        (canyonIsolationBall_subset_intersections z R)).measurableSet
    have hmem_iff : intersectionOfIdx q ∈ canyonIsolationBall z R ↔
        (z 1 = dyadicCoord q.1 q.2.2.2 ∧ |dyadicCoord q.2.1 q.2.2.1 - z 0| < R) ∨
        (z 0 = dyadicCoord q.2.1 q.2.2.1 ∧ |dyadicCoord q.1 q.2.2.2 - z 1| < R) := by
      simp only [canyonIsolationBall_def, Set.mem_ofPred_eq]
      refine ⟨?_, fun h ↦ ⟨q, rfl, h⟩⟩
      rintro ⟨q', hq', hcond⟩
      have hqq' := intersectionOfIdx_injective hq'.symm
      subst hqq'
      exact hcond
    by_cases h1 : 1 ≤ ω {intersectionOfIdx q}
    · rw [ite_eq_left h1, Measure.dirac_apply' _ hAm, ← hmem_iff]
      by_cases hm : intersectionOfIdx q ∈ canyonIsolationBall z R
      · rw [Set.indicator_of_mem hm, Pi.one_apply]
        simp only [one_ne_zero, h1, hm, and_self, not_true_eq_false]
      · rw [Set.indicator_of_notMem hm]
        simp only [h1, hm, and_false, not_false_eq_true]
    · rw [ite_eq_right h1, FunLike.coe_zero, Pi.zero_apply]
      simp only [h1, false_and, not_false_eq_true]
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [hset]
  refine MeasurableSet.iInter fun q ↦ MeasurableSet.compl (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le measurable_const
      ((Measure.measurable_coe (measurableSet_singleton _)).comp measurable_snd)
  · have hm0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
        p.1 0 := (EuclideanSpace.proj 0).continuous.measurable.comp measurable_fst
    have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
        p.1 1 := (EuclideanSpace.proj 1).continuous.measurable.comp measurable_fst
    refine MeasurableSet.union ?_ ?_
    · exact (measurableSet_eq_fun hm1 measurable_const).inter
        (measurableSet_lt (continuous_abs.measurable.comp (measurable_const.sub hm0))
          measurable_const)
    · exact (measurableSet_eq_fun hm0 measurable_const).inter
        (measurableSet_lt (continuous_abs.measurable.comp (measurable_const.sub hm1))
          measurable_const)

private lemma canyonVoidProb_eq_integral (ρ p' R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    canyonVoidProb ρ p' R z =
      ∫ ω, (if gnbSupportMeasure ω (canyonIsolationBall z R) = 0 then (1 : ℝ) else 0)
        ∂gnbPoissonLaw ρ p' := by
  have hm : MeasurableSet {ω : Measure (EuclideanSpace ℝ (Fin 2)) |
      gnbSupportMeasure ω (canyonIsolationBall z R) = 0} :=
    measurableSet_eq_fun (measurable_gnbSupportMeasure_apply
      (((Set.countable_range intersectionOfIdx).mono
        (canyonIsolationBall_subset_intersections z R)).measurableSet)) measurable_const
  have hind : (fun ω : Measure (EuclideanSpace ℝ (Fin 2)) ↦
      if gnbSupportMeasure ω (canyonIsolationBall z R) = 0 then (1 : ℝ) else 0) =
      {ω | gnbSupportMeasure ω (canyonIsolationBall z R) = 0}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [Set.indicator]
  rw [hind, integral_indicator hm]
  simp [canyonVoidProb_def, Measure.real_def]

/-- Measurability of `canyonVoidProb ρ p' R`. -/
@[fun_prop]
theorem measurable_canyonVoidProb {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (R : ℝ) :
    Measurable (canyonVoidProb ρ p' R) := by
  let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
    isProbabilityMeasure_gnbPoissonLaw hρ hp'0 hp'1
  have heq : canyonVoidProb ρ p' R = fun z ↦
      ∫ ω, (if gnbSupportMeasure ω (canyonIsolationBall z R) = 0 then (1 : ℝ) else 0)
        ∂gnbPoissonLaw ρ p' := funext (canyonVoidProb_eq_integral ρ p' R)
  rw [heq]
  exact (measurable_canyonIsolatedIndicator R).stronglyMeasurable.integral_prod_right'
    |>.measurable

/-- Almost-everywhere agreement of `canyonVoidProb` along any street segment with
`streetIsolationProb`. -/
theorem ae_canyonVoidProb_streetPoint_eq {ρ p' : ℝ}
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (R : ℝ) :
    ∀ᵐ t ∂volume, canyonVoidProb ρ p' R (streetPoint l dir k t) =
      streetIsolationProb ρ p' l t R := by
  let D : Set ℝ := Set.range (fun p : (l' : ℕ) × Fin (2 ^ l') ↦ dyadicCoord p.1 p.2)
  have hDc : D.Countable := Set.countable_range _
  have hae : ∀ᵐ t ∂volume, t ∉ D := compl_mem_ae_iff.mpr (hDc.measure_zero volume)
  filter_upwards [hae] with t ht
  have ht' : ∀ (l' : ℕ) (k' : Fin (2 ^ l')), t ≠ dyadicCoord l' k' :=
    fun l' k' h ↦ ht ⟨⟨l', k'⟩, h.symm⟩
  rw [canyonVoidProb_def, canyonIsolationBall_streetPoint_eq ht',
    gnb_streetBall_voidProb hρ hp'0 hp'1 l dir k t R]

/-- Integral of `canyonVoidProb ρ p' (radioRange n)` against `mobileIntensityMeasure (n : ℝ) p`
equals `expectedIsolatedNodes n p ρ p' = n * I_n`. -/
theorem integral_canyonVoidProb_mobileIntensityMeasure (n : ℕ)
    {p ρ p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    ∫ z, canyonVoidProb ρ p' (radioRange n) z ∂mobileIntensityMeasure (n : ℝ) p =
      expectedIsolatedNodes n p ρ p' := by
  let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
    isProbabilityMeasure_gnbPoissonLaw hρ hp'0 hp'1
  let _ : IsFiniteMeasure (mobileIntensityMeasure (n : ℝ) p) := ⟨by
    rw [mobileIntensityMeasure_univ (Nat.cast_nonneg n) hp0 hp1.le]; exact ENNReal.ofReal_lt_top⟩
  have hmeas := measurable_canyonVoidProb hρ hp'0 hp'1 (radioRange n)
  have hint_total : Integrable (canyonVoidProb ρ p' (radioRange n))
      (mobileIntensityMeasure (n : ℝ) p) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [canyonVoidProb_def, Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [mobileIntensityMeasure_def] at hint_total ⊢
  rw [integral_sum_measure hint_total]
  have hstreet : ∀ s : (l : ℕ) × StreetDir × Fin (2 ^ l),
      ∫ z, canyonVoidProb ρ p' (radioRange n) z ∂mobileStreetMeasure (n : ℝ) p s.1 s.2.1 s.2.2 =
        mobileLineIntensity (n : ℝ) p s.1 *
          ∫ t in Icc (0 : ℝ) 1, streetIsolationProb ρ p' s.1 t (radioRange n) := by
    rintro ⟨l, dir, k⟩
    rw [integral_mobileStreetMeasure (n : ℝ) p l dir k hmeas, smul_eq_mul,
      ENNReal.toReal_ofReal (mobileLineIntensity_nonneg (Nat.cast_nonneg n) hp0.le hp1.le l)]
    congr 1
    exact setIntegral_congr_ae measurableSet_Icc
      ((ae_canyonVoidProb_streetPoint_eq hρ hp'0 hp'1 l dir k (radioRange n)).mono fun t ht _ ↦ ht)
  simp_rw [hstreet]
  have hlevel : ∀ H : ℕ,
      (∑' _idx : StreetDir × Fin (2 ^ H),
        mobileLineIntensity (n : ℝ) p H *
          ∫ t in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H t (radioRange n)) =
        (n : ℝ) * (p * (1 - p) ^ H *
          ∫ t in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H t (radioRange n)) := by
    intro H
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      card_streetDir, nsmul_eq_mul, mobileLineIntensity_apply]
    push_cast
    calc (2 : ℝ) * (2 : ℝ) ^ H *
          ((n : ℝ) * (p / 2) * ((1 - p) / 2) ^ H *
            ∫ t in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H t (radioRange n))
        = (n : ℝ) * (p * ((2 : ℝ) ^ H * ((1 - p) / 2) ^ H) *
            ∫ t in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H t (radioRange n)) := by ring
      _ = (n : ℝ) * (p * (1 - p) ^ H *
            ∫ t in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H t (radioRange n)) := by
          rw [← mul_pow]; ring
  have hsum_sigma : Summable fun s : (l : ℕ) × StreetDir × Fin (2 ^ l) ↦
      mobileLineIntensity (n : ℝ) p s.1 *
        ∫ t in Icc (0 : ℝ) 1, streetIsolationProb ρ p' s.1 t (radioRange n) := by
    have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
    have hq1 : 1 - p < 1 := sub_lt_self 1 hp0
    have hsum_H : Summable fun H : ℕ ↦
        (n : ℝ) * (p * (1 - p) ^ H *
          ∫ t in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H t (radioRange n)) := by
      refine Summable.of_nonneg_of_le (fun H ↦ mul_nonneg (Nat.cast_nonneg n)
        (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun x _ ↦
          (streetIsolationProb_pos ρ p' H x (radioRange n)).le)))
        (fun H ↦ ?_)
        ((summable_geometric_of_lt_one hq0 hq1).mul_left ((n : ℝ) * p))
      have hint_le : ∫ t in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H t (radioRange n) ≤ 1 := by
        have hmono := setIntegral_mono_on
          (integrableOn_streetIsolationProb hρ hp'0 hp'1 H (radioRange n))
          (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
          (fun x _ ↦ streetIsolationProb_le_one hρ hp'1 H x (radioRange n))
        simpa [Real.volume_Icc] using hmono
      calc (n : ℝ) * (p * (1 - p) ^ H *
            ∫ t in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H t (radioRange n))
          ≤ (n : ℝ) * (p * (1 - p) ^ H * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hint_le (by positivity)) (Nat.cast_nonneg n)
        _ = ((n : ℝ) * p) * (1 - p) ^ H := by ring
    rw [summable_sigma_of_nonneg (fun s ↦ mul_nonneg
      (mobileLineIntensity_nonneg (Nat.cast_nonneg n) hp0.le hp1.le s.1)
      (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        (streetIsolationProb_pos ρ p' s.1 x (radioRange n)).le))]
    exact ⟨fun _ ↦ (hasSum_fintype _).summable, hsum_H.congr fun H ↦ (hlevel H).symm⟩
  rw [hsum_sigma.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  simp_rw [hlevel, tsum_mul_left, expectedIsolatedNodes, expectedIsolationProb]

/-- **Campbell's formula for expected isolated mobile users**:
under the independent laws `mobilePoissonLaw (n : ℝ) p` of the mobile PPP $\Phi$ (total intensity
`n`) and `gnbPoissonLaw ρ p'` of the gNB PPP $\Phi_r$ (total intensity `ρ`), the expected number of
mobile points `z` whose canyon ball `canyonIsolationBall z (radioRange n)` contains no gNB point in
`Ξ = gnbSupportMeasure ω_r` equals `expectedIsolatedNodes n p ρ p' = n * I_n`. -/
theorem campbell_expectedIsolatedNodes (n : ℕ)
    {p ρ p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    ∫ ω_m, (∫ ω_r,
      (∫ z, (if gnbSupportMeasure ω_r (canyonIsolationBall z (radioRange n)) = 0
        then (1 : ℝ) else 0) ∂ω_m)
      ∂gnbPoissonLaw ρ p') ∂mobilePoissonLaw (n : ℝ) p =
      expectedIsolatedNodes n p ρ p' := by
  have hprm_m := isPoissonRandomMeasure_mobilePoissonLaw (Nat.cast_nonneg n) hp0.le hp1.le
  let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
    isProbabilityMeasure_gnbPoissonLaw hρ hp'0 hp'1
  let _ : IsFiniteMeasure (mobileIntensityMeasure (n : ℝ) p) := ⟨by
    rw [mobileIntensityMeasure_univ (Nat.cast_nonneg n) hp0 hp1.le]; exact ENNReal.ofReal_lt_top⟩
  have hmeas_void := measurable_canyonVoidProb hρ hp'0 hp'1 (radioRange n)
  have hint_void : Integrable (canyonVoidProb ρ p' (radioRange n))
      (mobileIntensityMeasure (n : ℝ) p) :=
    Integrable.of_bound hmeas_void.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [canyonVoidProb_def, Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hae_fin : ∀ᵐ ω_m ∂mobilePoissonLaw (n : ℝ) p, ω_m univ < ∞ := by
    filter_upwards [hprm_m.ae_exists_eq_natCast MeasurableSet.univ (measure_lt_top _ _)]
      with ω_m ⟨m, hm⟩
    have hm' : ω_m univ = (m : ℝ≥0∞) := hm
    exact hm' ▸ ENNReal.natCast_lt_top m
  have hfubini : ∀ᵐ ω_m ∂mobilePoissonLaw (n : ℝ) p,
      (∫ ω_r, (∫ z, (if gnbSupportMeasure ω_r (canyonIsolationBall z (radioRange n)) = 0
          then (1 : ℝ) else 0) ∂ω_m) ∂gnbPoissonLaw ρ p') =
        ∫ z, canyonVoidProb ρ p' (radioRange n) z ∂ω_m := by
    filter_upwards [hae_fin] with ω_m hω_m
    let _ : IsFiniteMeasure ω_m := ⟨hω_m⟩
    have hint_prod : Integrable
        (fun q : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
          if gnbSupportMeasure q.2 (canyonIsolationBall q.1 (radioRange n)) = 0
          then (1 : ℝ) else 0)
        (ω_m.prod (gnbPoissonLaw ρ p')) :=
      Integrable.of_bound (measurable_canyonIsolatedIndicator (radioRange n)).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
    rw [← integral_prod_symm _ hint_prod, integral_prod _ hint_prod]
    exact integral_congr_ae (ae_of_all _ fun z ↦
      (canyonVoidProb_eq_integral ρ p' (radioRange n) z).symm)
  have hcampbell : ∫ ω_m, (∫ z, canyonVoidProb ρ p' (radioRange n) z ∂ω_m)
      ∂mobilePoissonLaw (n : ℝ) p =
      ∫ z, canyonVoidProb ρ p' (radioRange n) z ∂mobileIntensityMeasure (n : ℝ) p :=
    hprm_m.integral_integral_eq hmeas_void hint_void
  rw [integral_congr_ae hfubini, hcampbell,
    integral_canyonVoidProb_mobileIntensityMeasure n hp0 hp1 hρ hp'0 hp'1]

end Papers.arxiv_2102_03040
