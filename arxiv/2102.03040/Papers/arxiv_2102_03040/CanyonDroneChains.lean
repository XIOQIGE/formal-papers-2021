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

public import Papers.arxiv_2102_03040.IsolationCampbell

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Canyon UAV Chains, Lemma 6, and Campbell Expected Drone Count

Multi-hop UAV canyon propagation, Lemma 6 (Manhattan void factorization and tail bound), joint
measurability via discrete corner reduction, and Campbell expectation bounds for `expectedDrones`
(`Section 3.2`, `lines 645–722` of `arXiv:2102.03040v1`).

## Main declarations

- `Papers.«arxiv-2102.03040».twoLegBall`, `Papers.«arxiv-2102.03040».manhattanIsolationBall`,
  `Papers.«arxiv-2102.03040».gnb_manhattanIsolationBall_voidProb`.
- `Papers.«arxiv-2102.03040».SameStreet`, `Papers.«arxiv-2102.03040».IsCanyonHop`,
  `Papers.«arxiv-2102.03040».IsCanyonDroneChain`, `Papers.«arxiv-2102.03040».minCanyonDrones`.
- `Papers.«arxiv-2102.03040».gnb_minCanyonDrones_ge_prob_le`,
  `Papers.«arxiv-2102.03040».minCanyonDrones_ge_eq_empty_of_two_le`,
  `Papers.«arxiv-2102.03040».minCanyonDrones_le_ceil_add_one`.
- `Papers.«arxiv-2102.03040».mem_intersections_of_mem_two_streets`,
  `Papers.«arxiv-2102.03040».measurable_minCanyonDrones`.
- `Papers.«arxiv-2102.03040».expectedDrones`, `Papers.«arxiv-2102.03040».campbell_expectedDrones`,
  `Papers.«arxiv-2102.03040».campbell_minCanyonDrones_ge`,
  `Papers.«arxiv-2102.03040».integral_gnb_minCanyonDrones_ge_prob_le`,
  `Papers.«arxiv-2102.03040».expectedDrones_le_add_tsum`,
  `Papers.«arxiv-2102.03040».expectedDrones_ge`, `Papers.«arxiv-2102.03040».expectedDrones_one`.

## Source correspondence

- `Section 3.2` (`lines 645–649`): `SameStreet`, `IsCanyonHop`, `IsCanyonDroneChain`,
  `minCanyonDrones`, `twoLegBall`, `manhattanIsolationBall`.
- `Section 3.2` (`lines 683–697`, `Lemma 6`, `\label{ineqP}`):
  `gnb_manhattanIsolationBall_voidProb`, `gnb_minCanyonDrones_ge_prob_le`.
- `Section 3.2` (`lines 629–633, 698–722`, `Theorem \label{theodrone}`, `Remark 5`):
  `expectedDrones`, `campbell_expectedDrones`, `campbell_minCanyonDrones_ge`,
  `integral_gnb_minCanyonDrones_ge_prob_le`, `expectedDrones_le_add_tsum`,
  `expectedDrones_ge`, `expectedDrones_one`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2102_03040

open Filter Function MeasureTheory ProbabilityTheory Set Real TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Orientation-symmetric two-leg and Manhattan isolation balls -/

/-- Intersections off street `(l, dir, k)` within two-leg Manhattan distance `< R` of
`streetPoint l dir k x`. -/
noncomputable def twoLegBall (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) := match dir with
  | .horiz => horizTwoLegBall l k x R
  | .vert => { z | ∃ (h v : ℕ) (i' : Fin (2 ^ v)) (j : Fin (2 ^ h)),
      z = intersectionPoint h v i' j ∧ (v ≠ l ∨ (i' : ℕ) ≠ (k : ℕ)) ∧
      |dyadicCoord h j - x| + |dyadicCoord v i' - dyadicCoord l k| < R }

/-- Function-level unfolding equation for `twoLegBall`. -/
theorem twoLegBall_def : twoLegBall = fun (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l))
    (x R : ℝ) ↦ match dir with
  | .horiz => horizTwoLegBall l k x R
  | .vert => { z | ∃ (h v : ℕ) (i' : Fin (2 ^ v)) (j : Fin (2 ^ h)),
      z = intersectionPoint h v i' j ∧ (v ≠ l ∨ (i' : ℕ) ≠ (k : ℕ)) ∧
      |dyadicCoord h j - x| + |dyadicCoord v i' - dyadicCoord l k| < R } := (rfl)

/-- On horizontal streets, `twoLegBall` agrees definitionally with `horizTwoLegBall`. -/
@[simp, grind =] theorem twoLegBall_horiz_eq (l : ℕ) (k : Fin (2 ^ l)) (x R : ℝ) :
    twoLegBall l .horiz k x R = horizTwoLegBall l k x R := (rfl)

/-- Every point of `twoLegBall l dir k x R` belongs to `hyperfractalIntersections`. -/
theorem twoLegBall_subset_intersections (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    twoLegBall l dir k x R ⊆ hyperfractalIntersections := by
  cases dir; · exact horizTwoLegBall_subset_intersections l k x R
  rintro z ⟨h, v, i', j, rfl, _⟩; exact ⟨⟨h, v, i', j⟩, rfl⟩

/-- `streetBall l dir k x R₁` and `twoLegBall l dir k x R₂` are disjoint for all `R₁, R₂`. -/
theorem disjoint_streetBall_twoLegBall (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l))
    (x R₁ R₂ : ℝ) : Disjoint (streetBall l dir k x R₁) (twoLegBall l dir k x R₂) := by
  cases dir; · exact disjoint_horizStreetBall_horizTwoLegBall l k x R₁ R₂
  rw [Set.disjoint_left]; rintro z ⟨H, j, rfl, _⟩ ⟨h, v, i', j', heq, hne, _⟩
  cases @intersectionOfIdx_injective ⟨H, l, k, j⟩ ⟨h, v, i', j'⟩ heq
  rcases hne with h | h <;> exact h rfl

private lemma ms_int {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : A ⊆ hyperfractalIntersections) :
    MeasurableSet A := ((Set.countable_range intersectionOfIdx).mono hA).measurableSet

/-- Grid symmetry gives equal `gnbIntensityMeasure` mass on `twoLegBall` and `horizTwoLegBall`. -/
theorem gnbIntensityMeasure_twoLegBall_eq (ρ p' : ℝ)
    (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    (gnbIntensityMeasure ρ p' (twoLegBall l dir k x R)).toReal =
      (gnbIntensityMeasure ρ p' (horizTwoLegBall l k x R)).toReal := by
  cases dir; · rfl
  rw [gnbIntensityMeasure_apply ρ p' (ms_int (twoLegBall_subset_intersections l .vert k x R)),
    gnbIntensityMeasure_apply ρ p' (ms_int (horizTwoLegBall_subset_intersections l k x R))]
  let sw : IntersectionIdx ≃ IntersectionIdx := ⟨fun q ↦ ⟨q.2.1, q.1, q.2.2.2, q.2.2.1⟩,
    fun q ↦ ⟨q.2.1, q.1, q.2.2.2, q.2.2.1⟩, fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  let f : IntersectionIdx → ℝ≥0∞ := fun q ↦ (horizTwoLegBall l k x R).indicator
    (fun _ ↦ ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1)) (intersectionOfIdx q)
  have hc : ∀ q, (twoLegBall l .vert k x R).indicator (fun _ ↦ ENNReal.ofReal
      (intersectionMean ρ p' q.1 q.2.1)) (intersectionOfIdx q) = f (sw q) := by
    rintro ⟨h, v, i', j⟩
    have hm : intersectionOfIdx ⟨h, v, i', j⟩ ∈ twoLegBall l .vert k x R ↔
        intersectionOfIdx (sw ⟨h, v, i', j⟩) ∈ horizTwoLegBall l k x R := by
      simp only [twoLegBall, horizTwoLegBall_def, mem_ofPred_eq, intersectionOfIdx_apply, sw]
      refine ⟨fun ⟨h', v', i'', j', he, hne, hd⟩ ↦ ?_, fun ⟨h', v', i'', j', he, hne, hd⟩ ↦ ?_⟩
      · cases @intersectionPoint_injective ⟨h, v, i', j⟩ ⟨h', v', i'', j'⟩ he
        exact ⟨v, h, j, i', rfl, hne, hd⟩
      · cases @intersectionPoint_injective ⟨v, h, j, i'⟩ ⟨h', v', i'', j'⟩ he
        exact ⟨h, v, i', j, rfl, hne, hd⟩
    by_cases hmem : intersectionOfIdx ⟨h, v, i', j⟩ ∈ twoLegBall l .vert k x R
    · rw [Set.indicator_of_mem hmem, show f (sw ⟨h, v, i', j⟩) = ENNReal.ofReal
        (intersectionMean ρ p' v h) from Set.indicator_of_mem (hm.mp hmem) _, intersectionMean_comm]
    · exact (Set.indicator_of_notMem hmem _).trans (Set.indicator_of_notMem (mt hm.mpr hmem) _).symm
  simp_rw [hc]; rw [Equiv.tsum_eq sw f]

/-- Void probability of `twoLegBall l dir k x R` equals `twoLegIsolationProb ρ p' l k x R`. -/
theorem gnb_twoLegBall_voidProb {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω (twoLegBall l dir k x R) = 0} =
      twoLegIsolationProb ρ p' l k x R := by
  rw [Measure.real_def, gnb_voidProb_eq hρ hp'0 hp'1 (twoLegBall_subset_intersections l dir k x R),
    gnbIntensityMeasure_twoLegBall_eq ρ p' l dir k x R, twoLegIsolationProb_def]
  dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Joint one-leg and two-leg void probability along any street `(l, dir, k)` factors. -/
theorem gnb_oneLeg_and_twoLeg_voidProb_street {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p')
    (hp'1 : p' ≤ 1) (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R₁ R₂ : ℝ) :
    (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω (streetBall l dir k x R₁) = 0 ∧
        gnbSupportMeasure ω (twoLegBall l dir k x R₂) = 0} =
      streetIsolationProb ρ p' l x R₁ * twoLegIsolationProb ρ p' l k x R₂ := by
  rw [gnb_void_inter_probReal hρ hp'0 hp'1 (streetBall_subset_intersections l dir k x R₁)
      (twoLegBall_subset_intersections l dir k x R₂)
      (disjoint_streetBall_twoLegBall l dir k x R₁ R₂),
    gnb_streetBall_voidProb hρ hp'0 hp'1 l dir k x R₁,
    gnb_twoLegBall_voidProb hρ hp'0 hp'1 l dir k x R₂]

/-- Total Manhattan isolation ball around `streetPoint l dir k x` of radius `R`. -/
noncomputable def manhattanIsolationBall (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) := streetBall l dir k x R ∪ twoLegBall l dir k x R

/-- Function-level unfolding equation for `manhattanIsolationBall`. -/
theorem manhattanIsolationBall_def : manhattanIsolationBall =
    fun (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) ↦
      streetBall l dir k x R ∪ twoLegBall l dir k x R := (rfl)

/-- `manhattanIsolationBall l dir k x R` consists of all intersections within Manhattan `< R`. -/
theorem manhattanIsolationBall_eq_intersections_manhattanDist
    (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    manhattanIsolationBall l dir k x R =
      { z ∈ hyperfractalIntersections | manhattanDist z (streetPoint l dir k x) < R } := by
  ext z; rw [manhattanIsolationBall, mem_union, mem_sep_iff]; cases dir
  · refine ⟨fun h ↦ h.elim (fun ⟨V, i, h1, h2⟩ ↦ ⟨⟨⟨l, V, i, k⟩, h1.symm⟩, by subst h1; simpa
        [manhattanDist_apply, intersectionPoint_apply, streetPoint_horiz] using h2⟩)
      (fun ⟨h, v, i, j', h1, _, h2⟩ ↦ ⟨⟨⟨h, v, i, j'⟩, h1.symm⟩, by subst h1; simpa
        [manhattanDist_apply, intersectionPoint_apply, streetPoint_horiz] using h2⟩),
      fun ⟨⟨⟨h, v, i, j'⟩, hz⟩, hd⟩ ↦ ?_⟩
    change intersectionPoint h v i j' = z at hz; subst hz
    simp only [manhattanDist_apply, intersectionPoint_apply, streetPoint_horiz,
      planePoint_zero, planePoint_one] at hd
    by_cases hhl : h = l ∧ (j' : ℕ) = (k : ℕ)
    · rcases hhl with ⟨rfl, hj⟩; obtain rfl := Fin.ext hj
      exact Or.inl ⟨v, i, rfl, by simpa using hd⟩
    · exact Or.inr ⟨h, v, i, j', rfl, by tauto, hd⟩
  · refine ⟨fun h ↦ h.elim (fun ⟨H, j, h1, h2⟩ ↦ ⟨⟨⟨H, l, k, j⟩, h1.symm⟩, by subst h1; simpa
        [manhattanDist_apply, intersectionPoint_apply, streetPoint_vert] using h2⟩)
      (fun ⟨h, v, i', j, h1, _, h2⟩ ↦ ⟨⟨⟨h, v, i', j⟩, h1.symm⟩, by subst h1; simpa
        [manhattanDist_apply, intersectionPoint_apply, streetPoint_vert, add_comm] using h2⟩),
      fun ⟨⟨⟨h, v, i', j⟩, hz⟩, hd⟩ ↦ ?_⟩
    change intersectionPoint h v i' j = z at hz; subst hz
    simp only [manhattanDist_apply, intersectionPoint_apply, streetPoint_vert,
      planePoint_zero, planePoint_one] at hd
    by_cases hvl : v = l ∧ (i' : ℕ) = (k : ℕ)
    · rcases hvl with ⟨rfl, hi⟩; obtain rfl := Fin.ext hi
      exact Or.inl ⟨h, j, rfl, by simpa using hd⟩
    · exact Or.inr ⟨h, v, i', j, rfl, by tauto, by linarith⟩

/-- Void probability of the Manhattan isolation ball factors into 1-leg and 2-leg isolation
probabilities. -/
theorem gnb_manhattanIsolationBall_voidProb {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p')
    (hp'1 : p' ≤ 1) (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (x R : ℝ) :
    (gnbPoissonLaw ρ p').real {ω | gnbSupportMeasure ω (manhattanIsolationBall l dir k x R) = 0} =
      streetIsolationProb ρ p' l x R * twoLegIsolationProb ρ p' l k x R := by
  have hset : {ω : Measure (EuclideanSpace ℝ (Fin 2)) |
      gnbSupportMeasure ω (manhattanIsolationBall l dir k x R) = 0} =
      {ω | gnbSupportMeasure ω (streetBall l dir k x R) = 0 ∧
        gnbSupportMeasure ω (twoLegBall l dir k x R) = 0} := by
    ext ω; simp only [manhattanIsolationBall, mem_ofPred_eq, measure_union
      (disjoint_streetBall_twoLegBall l dir k x R R)
      (ms_int (twoLegBall_subset_intersections l dir k x R)), add_eq_zero]
  rw [hset, gnb_oneLeg_and_twoLeg_voidProb_street hρ hp'0 hp'1 l dir k x R R]

private lemma twoLegProb0 (ρ p' : ℝ) (l : ℕ) (k : Fin (2 ^ l)) (x : ℝ) :
    twoLegIsolationProb ρ p' l k x 0 = 1 := by
  have he : horizTwoLegBall l k x 0 = ∅ := by
    ext z; simp only [horizTwoLegBall_def, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨h, v, i, j', rfl, _, hd⟩
    linarith [abs_nonneg (dyadicCoord v i - x), abs_nonneg (dyadicCoord h j' - dyadicCoord l k)]
  rw [twoLegIsolationProb_def]; dsimp only
  rw [he, measure_empty, ENNReal.toReal_zero, neg_zero, Real.exp_zero]

/-! ### 2. Canyon propagation, multi-hop UAV chains, and `minCanyonDrones` -/

/-- Two points lie on a common unit street segment `(l, dir, k)` of the hyperfractal grid. -/
def SameStreet (u v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)),
    u ∈ streetSegment l dir k ∧ v ∈ streetSegment l dir k

/-- Function-level unfolding equation for `SameStreet`. -/
theorem SameStreet_def : SameStreet = fun u v : EuclideanSpace ℝ (Fin 2) ↦
    ∃ (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)),
      u ∈ streetSegment l dir k ∧ v ∈ streetSegment l dir k := (rfl)

/-- Single-hop UAV canyon propagation link: `u` and `v` share a street segment with `< R`. -/
def IsCanyonHop (R : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  SameStreet u v ∧ manhattanDist u v < R

/-- Function-level unfolding equation for `IsCanyonHop`. -/
theorem IsCanyonHop_def : IsCanyonHop = fun (R : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) ↦
    SameStreet u v ∧ manhattanDist u v < R := (rfl)

/-- Valid UAV relay chain connecting `z` to an active gNB via street-aligned `< R` hops. -/
noncomputable def IsCanyonDroneChain (ω_r : Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (drones : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ d ∈ drones, d ∈ hyperfractalSupport) ∧ ∃ g ∈ hyperfractalIntersections,
    gnbSupportMeasure ω_r {g} ≠ 0 ∧ List.IsChain (IsCanyonHop R) ((z :: drones) ++ [g])

/-- Function-level unfolding equation for `IsCanyonDroneChain`. -/
theorem IsCanyonDroneChain_def : IsCanyonDroneChain = fun
    (ω_r : Measure (EuclideanSpace ℝ (Fin 2))) (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (drones : List (EuclideanSpace ℝ (Fin 2))) ↦ (∀ d ∈ drones, d ∈ hyperfractalSupport) ∧
      ∃ g ∈ hyperfractalIntersections, gnbSupportMeasure ω_r {g} ≠ 0 ∧
        List.IsChain (IsCanyonHop R) ((z :: drones) ++ [g]) := (rfl)

/-- Minimum number of UAV relays connecting `z` to an active gNB in `ω_r` at range `R`. -/
noncomputable def minCanyonDrones (ω_r : Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ drones, drones.length ≤ m ∧ IsCanyonDroneChain ω_r z R drones}

/-- Function-level unfolding equation for `minCanyonDrones`. -/
theorem minCanyonDrones_def : minCanyonDrones = fun (ω_r : Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) ↦
    sInf {m : ℕ | ∃ drones, drones.length ≤ m ∧ IsCanyonDroneChain ω_r z R drones} := (rfl)

private lemma seg_supp (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) :
    streetSegment l dir k ⊆ hyperfractalSupport :=
  fun _ hz ↦ mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨dir, mem_iUnion.mpr ⟨k, hz⟩⟩⟩

private lemma ex_street {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ hyperfractalSupport) :
    ∃ (l : ℕ) (dir : StreetDir) (j : Fin (2 ^ l)) (x : ℝ),
      x ∈ Icc (0 : ℝ) 1 ∧ z = streetPoint l dir j x := by
  rcases mem_iUnion.mp hz with ⟨l, _, ⟨dir, rfl⟩, _, ⟨j, rfl⟩, x, hx, rfl⟩
  exact ⟨l, dir, j, x, hx, rfl⟩

private lemma ex_sing {ω_r : Measure (EuclideanSpace ℝ (Fin 2))}
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : A ⊆ hyperfractalIntersections)
    (hm : gnbSupportMeasure ω_r A ≠ 0) : ∃ g ∈ A, gnbSupportMeasure ω_r {g} ≠ 0 := by
  by_contra hn; push Not at hn; exact hm ((Set.biUnion_of_singleton A) ▸
    (measure_biUnion_null_iff ((Set.countable_range intersectionOfIdx).mono hA)).mpr hn)

private lemma chain_mid {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ : List α} {a c : α} {l₂ : List α},
      List.IsChain R ((a :: l₁) ++ [c]) → List.IsChain R (c :: l₂) →
      List.IsChain R (a :: l₁ ++ c :: l₂)
  | [], _, _, _, h1, h2 => by
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h1 ⊢
      exact ⟨h1.1, h2⟩
  | _ :: _, _, _, _, h1, h2 => by
      simp only [List.cons_append, List.isChain_cons_cons] at h1 ⊢; exact ⟨h1.1, chain_mid h1.2 h2⟩

private lemma md_sp (l : ℕ) (dir : StreetDir) (k : Fin (2 ^ l)) (t₁ t₂ : ℝ) :
    manhattanDist (streetPoint l dir k t₁) (streetPoint l dir k t₂) = |t₁ - t₂| := by
  cases dir <;> simp [manhattanDist_apply, streetPoint_horiz, streetPoint_vert]

private lemma minDrones_le {ω_r : Measure (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {m : ℕ}
    (h : ∃ drones, drones.length ≤ m ∧ IsCanyonDroneChain ω_r z R drones) :
    minCanyonDrones ω_r z R ≤ m := by rw [minCanyonDrones_def]; exact Nat.sInf_le h

private lemma minDrones_eq0 {ω_r : Measure (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hn : ∀ d g, g ∈ hyperfractalIntersections →
      gnbSupportMeasure ω_r {g} ≠ 0 → ¬ List.IsChain (IsCanyonHop R) ((z :: d) ++ [g])) :
    minCanyonDrones ω_r z R = 0 := by
  have he : {m : ℕ | ∃ d, d.length ≤ m ∧ IsCanyonDroneChain ω_r z R d} = ∅ := by
    ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨d, _, _, g, hi, hp, hc⟩; exact hn d g hi hp hc
  rw [minCanyonDrones_def]; dsimp only; rw [he, Nat.sInf_empty]

private lemma sub_lt1 {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : |a - b| < 1 :=
  abs_sub_lt_iff.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩

private lemma two_le_ceil {R : ℝ} (hR : 0 < R) : 2 ≤ ((Nat.ceil (2 / R) + 1 : ℕ) : ℝ) * R := by
  have := (div_le_iff₀ hR).mp (Nat.le_ceil (2 / R)); push_cast; linarith

/-- Colinear multi-hop interpolation along any street segment `(l, dir, k)`. -/
theorem colinear_canyon_chain {l : ℕ} {dir : StreetDir} {k : Fin (2 ^ l)}
    {t₁ t₂ R : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    {s : ℕ} (hs : 1 ≤ s) (_hR : 0 < R) (hdist : |t₂ - t₁| < (s : ℝ) * R) :
    ∃ mid : List (EuclideanSpace ℝ (Fin 2)), mid.length = s - 1 ∧
      (∀ d ∈ mid, d ∈ streetSegment l dir k) ∧
      List.IsChain (IsCanyonHop R)
        ((streetPoint l dir k t₁ :: mid) ++ [streetPoint l dir k t₂]) := by
  let P : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
    streetPoint l dir k (t₁ + ((i : ℝ) / (s : ℝ)) * (t₂ - t₁))
  let mid : List (EuclideanSpace ℝ (Fin 2)) := List.ofFn fun m : Fin (s - 1) ↦ P ((m : ℕ) + 1)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hP : ∀ i ≤ s, P i ∈ streetSegment l dir k := fun i hi ↦ by
    have h0 : 0 ≤ (i : ℝ) / (s : ℝ) := div_nonneg (Nat.cast_nonneg i) hs_pos.le
    have h1 : (i : ℝ) / (s : ℝ) ≤ 1 := (div_le_one hs_pos).mpr (by exact_mod_cast hi)
    exact ⟨_, ⟨by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2],
      by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]⟩, rfl⟩
  have hlen : (streetPoint l dir k t₁ :: mid).length = s := by
    simp only [List.length_cons, List.length_ofFn, mid]; omega
  have heq : (streetPoint l dir k t₁ :: mid) ++ [streetPoint l dir k t₂] =
      List.ofFn (fun i : Fin (s + 1) ↦ P (i : ℕ)) := by
    refine List.ext_getElem (by rw [List.length_append, hlen, List.length_singleton,
      List.length_ofFn]) fun i hi1 _ ↦ ?_
    simp only [List.getElem_ofFn]; by_cases hi0 : i = 0; · subst hi0; simp [P]
    · by_cases his : i = s
      · subst i; rw [List.getElem_append_right hlen.le]; simp [hlen, P, hs_pos.ne']
      · rw [List.length_append, hlen, List.length_singleton] at hi1
        rw [List.getElem_append_left (by omega)]
        rcases i with _ | i'; · exact absurd rfl hi0
        · simp [mid, List.getElem_cons_succ, List.getElem_ofFn]
  refine ⟨mid, List.length_ofFn, fun d hd ↦ ?_, ?_⟩
  · rw [List.mem_ofFn] at hd; rcases hd with ⟨m, rfl⟩; exact hP ((m : ℕ) + 1) (by omega)
  · rw [heq, List.isChain_iff_getElem]; intro i hi
    simp only [List.length_ofFn, List.getElem_ofFn] at hi ⊢
    refine ⟨⟨l, dir, k, hP i (by omega), hP (i + 1) (by omega)⟩, ?_⟩
    rw [md_sp, show (t₁ + ((i : ℝ) / (s : ℝ)) * (t₂ - t₁)) -
        (t₁ + (((i + 1 : ℕ) : ℝ) / (s : ℝ)) * (t₂ - t₁)) = -(t₂ - t₁) / (s : ℝ) by push_cast; ring,
      abs_div, abs_neg, abs_of_pos hs_pos, div_lt_iff₀ hs_pos]; linarith

/-- One-leg upper bound: an active gNB inside `streetBall l dir j x (k * R)` yields a chain of
length `≤ k - 1`. -/
theorem minCanyonDrones_le_of_streetBall {ω_r : Measure (EuclideanSpace ℝ (Fin 2))}
    {l : ℕ} {dir : StreetDir} {j : Fin (2 ^ l)} {x R : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k)
    (hg : gnbSupportMeasure ω_r (streetBall l dir j x ((k : ℝ) * R)) ≠ 0) :
    ∃ drones, drones.length ≤ k - 1 ∧ IsCanyonDroneChain ω_r (streetPoint l dir j x) R drones := by
  obtain ⟨g, hm, hp⟩ := ex_sing (streetBall_subset_intersections l dir j x _) hg
  have hc : ∃ y ∈ Icc (0 : ℝ) 1, g = streetPoint l dir j y ∧ |y - x| < (k : ℝ) * R := by
    cases dir
    · rcases hm with ⟨V, i, rfl, hd⟩; exact ⟨dyadicCoord V i, dyadicCoord_mem_Icc V i, rfl, hd⟩
    · rcases hm with ⟨H, i, rfl, hd⟩; exact ⟨dyadicCoord H i, dyadicCoord_mem_Icc H i, rfl, hd⟩
  obtain ⟨y, hy, rfl, hd⟩ := hc; obtain ⟨mid, hl, hmem, hch⟩ := colinear_canyon_chain hx hy hk hR hd
  exact ⟨mid, hl.le, fun d h ↦ seg_supp l dir j (hmem d h), streetPoint l dir j y,
    streetBall_subset_intersections l dir j x _ hm, hp, hch⟩

/-- Two-leg upper bound: an active gNB inside `twoLegBall l dir j x ((k - 1) * R)` yields a chain
of length `≤ k - 1`. -/
theorem minCanyonDrones_le_of_twoLegBall {ω_r : Measure (EuclideanSpace ℝ (Fin 2))}
    {l : ℕ} {dir : StreetDir} {j : Fin (2 ^ l)} {x R : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hR : 0 < R) {k : ℕ} (_hk : 1 ≤ k)
    (hg : gnbSupportMeasure ω_r (twoLegBall l dir j x (((k - 1 : ℕ) : ℝ) * R)) ≠ 0) :
    ∃ drones, drones.length ≤ k - 1 ∧ IsCanyonDroneChain ω_r (streetPoint l dir j x) R drones := by
  obtain ⟨g, hm, hp⟩ := ex_sing (twoLegBall_subset_intersections l dir j x _) hg
  have hd : ∃ (l₂ : ℕ) (dir₂ : StreetDir) (k₂ : Fin (2 ^ l₂)) (tc₁ tc₂ tg : ℝ),
      tc₁ ∈ Icc (0 : ℝ) 1 ∧ tc₂ ∈ Icc (0 : ℝ) 1 ∧ tg ∈ Icc (0 : ℝ) 1 ∧
      streetPoint l dir j tc₁ = streetPoint l₂ dir₂ k₂ tc₂ ∧ g = streetPoint l₂ dir₂ k₂ tg ∧
      |tc₁ - x| + |tg - tc₂| < ((k - 1 : ℕ) : ℝ) * R := by
    cases dir
    · rw [twoLegBall_horiz_eq] at hm; rcases hm with ⟨h, v, i, j', rfl, _, hd⟩
      exact ⟨v, .vert, i, dyadicCoord v i, dyadicCoord l j, dyadicCoord h j',
        dyadicCoord_mem_Icc v i, dyadicCoord_mem_Icc l j, dyadicCoord_mem_Icc h j', rfl, rfl, hd⟩
    · rcases hm with ⟨h, v, i', j', rfl, _, hd⟩
      exact ⟨h, .horiz, j', dyadicCoord h j', dyadicCoord l j, dyadicCoord v i',
        dyadicCoord_mem_Icc h j', dyadicCoord_mem_Icc l j, dyadicCoord_mem_Icc v i', rfl, rfl, hd⟩
  obtain ⟨l₂, dir₂, k₂, tc₁, tc₂, tg, htc₁, htc₂, htg, hcrn, rfl, hdt⟩ := hd
  set d₁ : ℝ := |tc₁ - x|; set d₂ : ℝ := |tg - tc₂|
  set s₁ : ℕ := Nat.floor (d₁ / R) + 1; set s₂ : ℕ := Nat.floor (d₂ / R) + 1
  have hd₁ : d₁ < (s₁ : ℝ) * R := (div_lt_iff₀ hR).mp (by exact_mod_cast Nat.lt_floor_add_one _)
  have hd₂ : d₂ < (s₂ : ℝ) * R := (div_lt_iff₀ hR).mp (by exact_mod_cast Nat.lt_floor_add_one _)
  have hsum_s : (s₁ - 1) + 1 + (s₂ - 1) ≤ k - 1 := by
    have hlt : ((Nat.floor (d₁ / R) + Nat.floor (d₂ / R) : ℕ) : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ d₁ / R),
        Nat.floor_le (by positivity : 0 ≤ d₂ / R), add_div d₁ d₂ R, (div_lt_iff₀ hR).mpr hdt]
    have : Nat.floor (d₁ / R) + Nat.floor (d₂ / R) < k - 1 := by exact_mod_cast hlt
    omega
  obtain ⟨m₁, hl₁, hm₁, hc₁⟩ := colinear_canyon_chain hx htc₁ (Nat.succ_pos _) hR hd₁
  obtain ⟨m₂, hl₂, hm₂, hc₂⟩ := colinear_canyon_chain htc₂ htg (Nat.succ_pos _) hR hd₂
  refine ⟨m₁ ++ streetPoint l dir j tc₁ :: m₂, by simp [hl₁, hl₂]; omega, fun d h ↦ ?_,
    streetPoint l₂ dir₂ k₂ tg, twoLegBall_subset_intersections l dir j x _ hm, hp, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at h
    rcases h with h1 | rfl | h2
    · exact seg_supp l dir j (hm₁ d h1)
    · exact seg_supp l dir j ⟨tc₁, htc₁, rfl⟩
    · exact seg_supp l₂ dir₂ k₂ (hm₂ d h2)
  · rw [← hcrn] at hc₂; simpa [List.append_assoc] using chain_mid hc₁ hc₂

/-- Tail probability upper bound for `k ≤ minCanyonDrones` factoring into 1-leg and 2-leg void
probabilities. -/
theorem gnb_minCanyonDrones_ge_prob_le {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p')
    (hp'1 : p' ≤ 1) (l : ℕ) (dir : StreetDir) (j : Fin (2 ^ l)) {x R : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) :
    (gnbPoissonLaw ρ p').real {ω_r | k ≤ minCanyonDrones ω_r (streetPoint l dir j x) R} ≤
      streetIsolationProb ρ p' l x ((k : ℝ) * R) *
        twoLegIsolationProb ρ p' l j x (((k - 1 : ℕ) : ℝ) * R) := by
  let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
    isProbabilityMeasure_gnbPoissonLaw hρ hp'0 hp'1
  rw [← gnb_oneLeg_and_twoLeg_voidProb_street hρ hp'0 hp'1
    l dir j x ((k : ℝ) * R) (((k - 1 : ℕ) : ℝ) * R)]
  refine measureReal_mono (fun ω_r hω ↦ ?_) (measure_ne_top _ _)
  change k ≤ minCanyonDrones ω_r (streetPoint l dir j x) R at hω
  refine ⟨by_contra fun hn ↦ ?_, by_contra fun hn ↦ ?_⟩
  · have := minDrones_le (minCanyonDrones_le_of_streetBall hx hR hk hn); omega
  · have := minDrones_le (minCanyonDrones_le_of_twoLegBall hx hR hk hn); omega

private lemma minDrones_eq0_int0 (ω_r : Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (hz : gnbSupportMeasure ω_r hyperfractalIntersections = 0) : minCanyonDrones ω_r z R = 0 :=
  minDrones_eq0 fun _ _ hi hp _ ↦
    hp (le_antisymm ((measure_mono (singleton_subset_iff.mpr hi)).trans hz.le) zero_le)

private lemma ex_chain_two_le {ω_r : Measure (EuclideanSpace ℝ (Fin 2))}
    {l : ℕ} {dir : StreetDir} {j : Fin (2 ^ l)} {x R : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) (h2 : 2 ≤ ((k - 1 : ℕ) : ℝ) * R)
    (hne : gnbSupportMeasure ω_r hyperfractalIntersections ≠ 0) :
    ∃ drones, drones.length ≤ k - 1 ∧ IsCanyonDroneChain ω_r (streetPoint l dir j x) R drones := by
  obtain ⟨g, hg_int, hg_pos⟩ := ex_sing Subset.rfl hne
  have hg_lt2 : manhattanDist g (streetPoint l dir j x) < 2 := by
    rcases hg_int with ⟨⟨h, v, i, j'⟩, rfl⟩; cases dir
    · simpa [manhattanDist_apply, intersectionPoint_apply, streetPoint_horiz] using
        (add_lt_add (sub_lt1 (dyadicCoord_mem_Ioo v i) hx)
          (sub_lt1 (dyadicCoord_mem_Ioo h j') (dyadicCoord_mem_Icc l j))).trans_eq (by norm_num)
    · simpa [manhattanDist_apply, intersectionPoint_apply, streetPoint_vert] using
        (add_lt_add (sub_lt1 (dyadicCoord_mem_Ioo v i) (dyadicCoord_mem_Icc l j))
          (sub_lt1 (dyadicCoord_mem_Ioo h j') hx)).trans_eq (by norm_num)
  have hb : g ∈ streetBall l dir j x (((k - 1 : ℕ) : ℝ) * R) ∪
      twoLegBall l dir j x (((k - 1 : ℕ) : ℝ) * R) := by
    rw [← manhattanIsolationBall, manhattanIsolationBall_eq_intersections_manhattanDist]
    exact ⟨hg_int, hg_lt2.trans_le h2⟩
  rcases hb with hg1 | hg2
  · have hs : {g} ⊆ streetBall l dir j x ((k : ℝ) * R) := singleton_subset_iff.mpr (by
      have hkl : ((k - 1 : ℕ) : ℝ) * R ≤ (k : ℝ) * R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hR.le
      cases dir
      · rcases hg1 with ⟨V, i, rfl, hd⟩; exact ⟨V, i, rfl, hd.trans_le hkl⟩
      · rcases hg1 with ⟨H, i, rfl, hd⟩; exact ⟨H, i, rfl, hd.trans_le hkl⟩)
    exact minCanyonDrones_le_of_streetBall hx hR hk
      (fun hz ↦ hg_pos (le_antisymm ((measure_mono hs).trans hz.le) zero_le))
  · exact minCanyonDrones_le_of_twoLegBall hx hR hk
      (fun hz ↦ hg_pos (le_antisymm ((measure_mono (singleton_subset_iff.mpr hg2)).trans hz.le)
        zero_le))

/-- Diameter saturation: `{ω_r | k ≤ minCanyonDrones ...} = ∅` once `2 ≤ (k - 1) * R`. -/
theorem minCanyonDrones_ge_eq_empty_of_two_le (l : ℕ) (dir : StreetDir) (j : Fin (2 ^ l))
    {x R : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k)
    (h2 : 2 ≤ ((k - 1 : ℕ) : ℝ) * R) :
    {ω_r : Measure (EuclideanSpace ℝ (Fin 2)) |
      k ≤ minCanyonDrones ω_r (streetPoint l dir j x) R} = ∅ := by
  ext ω_r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hk_le
  have hne : gnbSupportMeasure ω_r hyperfractalIntersections ≠ 0 :=
    fun hz ↦ by rw [minDrones_eq0_int0 _ _ _ hz] at hk_le; omega
  have := minDrones_le (ex_chain_two_le (l := l) (dir := dir) (j := j) hx hR hk h2 hne); omega

/-- Outside `hyperfractalSupport`, `minCanyonDrones ω_r z R = 0`. -/
theorem minCanyonDrones_eq_zero_of_notMem_support
    (ω_r : Measure (EuclideanSpace ℝ (Fin 2))) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∉ hyperfractalSupport) (R : ℝ) : minCanyonDrones ω_r z R = 0 :=
  minDrones_eq0 fun d _ _ _ hch ↦ by
    rcases d with _ | ⟨d, _⟩ <;>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, IsCanyonHop] at hch <;>
      rcases hch.1.1 with ⟨l, dir, k, hmem, _⟩ <;> exact hz (seg_supp l dir k hmem)

/-- For nonpositive radius `R ≤ 0`, `minCanyonDrones ω_r z R = 0`. -/
theorem minCanyonDrones_eq_zero_of_nonpos (ω_r : Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : R ≤ 0) : minCanyonDrones ω_r z R = 0 :=
  minDrones_eq0 fun d g _ _ hch ↦ by
    rcases d with _ | ⟨d, _⟩ <;>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, IsCanyonHop] at hch
    · linarith [manhattanDist_nonneg z g, hch.1.2]
    · linarith [manhattanDist_nonneg z d, hch.1.2]

/-- Universal deterministic upper bound `minCanyonDrones ω_r z R ≤ Nat.ceil (2 / R) + 1`. -/
theorem minCanyonDrones_le_ceil_add_one (ω_r : Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : minCanyonDrones ω_r z R ≤ Nat.ceil (2 / R) + 1 := by
  by_cases hR : 0 < R
  · by_cases hz : z ∈ hyperfractalSupport
    · obtain ⟨l, dir, j, x, hx, rfl⟩ := ex_street hz
      have hempty := minCanyonDrones_ge_eq_empty_of_two_le l dir j hx hR
        (by omega : 1 ≤ Nat.ceil (2 / R) + 2) (by simpa using two_le_ceil hR)
      by_contra hgt; push Not at hgt
      exact show ω_r ∈ (∅ : Set (Measure (EuclideanSpace ℝ (Fin 2)))) from
        hempty ▸ Nat.succ_le_of_lt hgt
    · rw [minCanyonDrones_eq_zero_of_notMem_support ω_r hz R]; exact Nat.zero_le _
  · rw [minCanyonDrones_eq_zero_of_nonpos ω_r z (not_lt.mp hR)]; exact Nat.zero_le _

/-! ### 3. Discrete corner reduction, joint measurability, and Campbell formulas -/

/-- Any point belonging to two distinct unit street segments is a dyadic grid intersection. -/
theorem mem_intersections_of_mem_two_streets
    {u : EuclideanSpace ℝ (Fin 2)} {l₁ l₂ : ℕ} {dir₁ dir₂ : StreetDir}
    {k₁ : Fin (2 ^ l₁)} {k₂ : Fin (2 ^ l₂)}
    (hu₁ : u ∈ streetSegment l₁ dir₁ k₁) (hu₂ : u ∈ streetSegment l₂ dir₂ k₂)
    (hne : (⟨l₁, dir₁, k₁⟩ : (l : ℕ) × StreetDir × Fin (2 ^ l)) ≠ ⟨l₂, dir₂, k₂⟩) :
    u ∈ hyperfractalIntersections := by
  rcases hu₁ with ⟨_, _, rfl⟩; rcases hu₂ with ⟨_, _, h₂⟩; cases dir₁ <;> cases dir₂
  · rw [streetPoint_eq_same_dir_iff .horiz] at h₂; rcases h₂ with ⟨rfl, ⟨⟩⟩; exact absurd rfl hne
  · simp only [streetPoint_horiz, streetPoint_vert, planePoint_inj] at h₂
    rcases h₂ with ⟨rfl, rfl⟩; exact ⟨⟨l₁, l₂, k₂, k₁⟩, rfl⟩
  · simp only [streetPoint_vert, streetPoint_horiz, planePoint_inj] at h₂
    rcases h₂ with ⟨rfl, rfl⟩; exact ⟨⟨l₂, l₁, k₁, k₂⟩, rfl⟩
  · rw [streetPoint_eq_same_dir_iff .vert] at h₂; rcases h₂ with ⟨rfl, ⟨⟩⟩; exact absurd rfl hne

private def VStep (R : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) (s : ℕ) : Prop :=
  1 ≤ s ∧ SameStreet u v ∧ manhattanDist u v < (s : ℝ) * R

private def VLegs (R : ℝ) :
    EuclideanSpace ℝ (Fin 2) → List (ℕ × IntersectionIdx) → ℕ → IntersectionIdx → Prop
  | z, [], s_g, q_g => VStep R z (intersectionOfIdx q_g) s_g
  | z, (s, q) :: ls, s_g, q_g =>
      VStep R z (intersectionOfIdx q) s ∧ VLegs R (intersectionOfIdx q) ls s_g q_g

private lemma vStep_prep {R : ℝ} {z d v : EuclideanSpace ℝ (Fin 2)} {s₁ : ℕ}
    (hd : IsCanyonHop R z d) (hv : VStep R d v s₁) :
    VStep R z v (1 + s₁) ∨ ∃ q_d : IntersectionIdx, d = intersectionOfIdx q_d ∧
      VStep R z (intersectionOfIdx q_d) 1 ∧ VStep R (intersectionOfIdx q_d) v s₁ := by
  rcases hd with ⟨⟨l₁, dir₁, k₁, hz₁, hd₁⟩, h1⟩; rcases hv with ⟨hs₁, ⟨l₂, dir₂, k₂, hd₂, hv₂⟩, h2⟩
  by_cases hst : (⟨l₁, dir₁, k₁⟩ : (l : ℕ) × StreetDir × Fin (2 ^ l)) = ⟨l₂, dir₂, k₂⟩
  · cases hst; have := (manhattanDist_triangle z d v).trans_lt (add_lt_add h1 h2)
    exact Or.inl ⟨by omega, ⟨l₁, dir₁, k₁, hz₁, hv₂⟩,
      by rwa [show ((1 + s₁ : ℕ) : ℝ) * R = R + (s₁ : ℝ) * R by push_cast; ring]⟩
  · obtain ⟨q_d, hq_d⟩ := mem_intersections_of_mem_two_streets hd₁ hd₂ hst
    rw [(hq_d.symm : d = intersectionOfIdx q_d)] at hd₁ hd₂ h1 h2
    exact Or.inr ⟨q_d, hq_d.symm, ⟨le_rfl, ⟨l₁, dir₁, k₁, hz₁, hd₁⟩, by simpa using h1⟩,
      ⟨hs₁, ⟨l₂, dir₂, k₂, hd₂, hv₂⟩, h2⟩⟩

private lemma vLegs_prep {R : ℝ} {z d : EuclideanSpace ℝ (Fin 2)} {q_g : IntersectionIdx}
    (hd : IsCanyonHop R z d) : ∀ {ls : List (ℕ × IntersectionIdx)} {s_g : ℕ},
      VLegs R d ls s_g q_g → ∃ ls' s_g',
        (ls'.map Prod.fst).sum + s_g' ≤ 1 + ((ls.map Prod.fst).sum + s_g) ∧
          VLegs R z ls' s_g' q_g
  | [], s_g, hv => (vStep_prep hd hv).elim (fun h1 ↦ ⟨[], 1 + s_g, by simp, h1⟩)
      fun ⟨q_d, _, h1, h2⟩ ↦ ⟨[(1, q_d)], s_g, by simp, h1, h2⟩
  | (s₁, q) :: ls, s_g, ⟨hv, ht⟩ => (vStep_prep hd hv).elim
      (fun h1 ↦ ⟨(1 + s₁, q) :: ls, s_g, by simp; omega, h1, ht⟩)
      fun ⟨q_d, _, h1, h2⟩ ↦ ⟨(1, q_d) :: (s₁, q) :: ls, s_g, by simp; omega, h1, h2, ht⟩

private lemma vLegs_of_ch {R : ℝ} :
    ∀ {drones : List (EuclideanSpace ℝ (Fin 2))} {z : EuclideanSpace ℝ (Fin 2)}
      {q_g : IntersectionIdx},
      List.IsChain (IsCanyonHop R) ((z :: drones) ++ [intersectionOfIdx q_g]) →
      ∃ ls s_g, (ls.map Prod.fst).sum + s_g ≤ drones.length + 1 ∧ VLegs R z ls s_g q_g
  | [], _, _, hch => by
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, IsCanyonHop] at hch
      exact ⟨[], 1, by simp, le_rfl, hch.1.1, by simpa using hch.1.2⟩
  | _ :: _, _, _, hch => by
      simp only [List.cons_append, List.isChain_cons_cons] at hch
      obtain ⟨_, _, _, hv⟩ := vLegs_of_ch hch.2; obtain ⟨ls', s', _, hv'⟩ := vLegs_prep hch.1 hv
      exact ⟨ls', s', by simp; omega, hv'⟩

private lemma ch_of_vStep {R : ℝ} (hR : 0 < R) {z v : EuclideanSpace ℝ (Fin 2)} {s : ℕ}
    (hv : VStep R z v s) : ∃ mid : List (EuclideanSpace ℝ (Fin 2)), mid.length + 1 ≤ s ∧
      (∀ d ∈ mid, d ∈ hyperfractalSupport) ∧ List.IsChain (IsCanyonHop R) ((z :: mid) ++ [v]) := by
  rcases hv with ⟨hs, ⟨l, dir, k, ⟨tz, htz, htz_eq⟩, ⟨tv, htv, htv_eq⟩⟩, hd⟩
  have hd' : |tv - tz| < (s : ℝ) * R := by rwa [← htz_eq, ← htv_eq, md_sp, abs_sub_comm] at hd
  obtain ⟨mid, hlen, hmem, hchain⟩ := colinear_canyon_chain htz htv hs hR hd'
  exact ⟨mid, by simp [hlen]; omega, fun d hd' ↦ seg_supp l dir k (hmem d hd'),
    by simpa [htz_eq, htv_eq] using hchain⟩

private lemma ch_of_vLegs {R : ℝ} (hR : 0 < R) :
    ∀ {ls : List (ℕ × IntersectionIdx)} {s_g : ℕ} {z : EuclideanSpace ℝ (Fin 2)}
      {q_g : IntersectionIdx}, VLegs R z ls s_g q_g →
      ∃ drones : List (EuclideanSpace ℝ (Fin 2)),
        drones.length + 1 ≤ (ls.map Prod.fst).sum + s_g ∧
        (∀ d ∈ drones, d ∈ hyperfractalSupport) ∧
        List.IsChain (IsCanyonHop R) ((z :: drones) ++ [intersectionOfIdx q_g])
  | [], _, _, _, hv => by simpa using ch_of_vStep hR hv
  | (_, q) :: _, _, _, _, ⟨hv, htail⟩ => by
      obtain ⟨m₁, _, hm₁, hc₁⟩ := ch_of_vStep hR hv
      obtain ⟨ds, _, hm₂, hc₂⟩ := ch_of_vLegs hR htail
      refine ⟨m₁ ++ intersectionOfIdx q :: ds, by simp at *; omega, fun d hd ↦ ?_,
        by simpa [List.append_assoc] using chain_mid hc₁ hc₂⟩
      simp only [List.mem_append, List.mem_cons] at hd; rcases hd with h1 | rfl | h2
      · exact hm₁ d h1
      · exact intersectionPoint_mem_hyperfractalSupport _ _ _ _
      · exact hm₂ d h2

private lemma ex_ch_iff {R : ℝ} (hR : 0 < R)
    (ω_r : Measure (EuclideanSpace ℝ (Fin 2))) (z : EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    (∃ drones, drones.length ≤ m ∧ IsCanyonDroneChain ω_r z R drones) ↔
      ∃ idx : IntersectionIdx × List (ℕ × IntersectionIdx) × ℕ,
        (idx.2.1.map Prod.fst).sum + idx.2.2 ≤ m + 1 ∧
        gnbSupportMeasure ω_r {intersectionOfIdx idx.1} ≠ 0 ∧
        VLegs R z idx.2.1 idx.2.2 idx.1 := by
  refine ⟨fun ⟨drones, hl, _, g, ⟨q_g, hg_eq⟩, hp, hc⟩ ↦ ?_,
      fun ⟨⟨q_g, ls, s_g⟩, hs, hp, hv⟩ ↦ ?_⟩
  · change intersectionOfIdx q_g = g at hg_eq; subst hg_eq
    obtain ⟨ls, s_g, hsum, hval⟩ := vLegs_of_ch hc
    exact ⟨⟨q_g, ls, s_g⟩, hsum.trans (Nat.add_le_add_right hl 1), hp, hval⟩
  · obtain ⟨drones, _, hm, hc⟩ := ch_of_vLegs hR hv
    exact ⟨drones, by omega, hm, intersectionOfIdx q_g, ⟨q_g, rfl⟩, hp, hc⟩

private lemma ms_vLegs (R : ℝ) (ls : List (ℕ × IntersectionIdx)) (s_g : ℕ) (q_g : IntersectionIdx) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | VLegs R z ls s_g q_g} := by
  have ms_step : ∀ u s, MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | VStep R z u s} := fun u s ↦ by
    have hm_same : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | SameStreet z u} := by
      rw [show {z : EuclideanSpace ℝ (Fin 2) | SameStreet z u} =
          ⋃ s : (l : ℕ) × StreetDir × Fin (2 ^ l), ⋃ (_ : u ∈ streetSegment s.1 s.2.1 s.2.2),
            streetSegment s.1 s.2.1 s.2.2 by
        ext z; simp only [SameStreet_def, mem_ofPred_eq, mem_iUnion, exists_prop]
        exact ⟨fun ⟨l, d, k, hz, hu⟩ ↦ ⟨⟨l, d, k⟩, hu, hz⟩,
          fun ⟨⟨l, d, k⟩, hu, hz⟩ ↦ ⟨l, d, k, hz, hu⟩⟩]
      exact MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_streetSegment s.1 s.2.1 s.2.2
    have hm_dist : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ manhattanDist z u) := by
      rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ manhattanDist z u) =
        fun z ↦ |z 0 - u 0| + |z 1 - u 1| from funext fun z ↦ manhattanDist_apply z u]
      exact (continuous_abs.measurable.comp ((EuclideanSpace.proj 0).continuous.measurable.sub_const
        _)).add (continuous_abs.measurable.comp
          ((EuclideanSpace.proj 1).continuous.measurable.sub_const _))
    simp only [VStep, Set.ofPred_and]
    exact (MeasurableSet.const _).inter (hm_same.inter (measurableSet_lt hm_dist measurable_const))
  rcases ls with _ | ⟨⟨s, q⟩, tail⟩
  · exact ms_step (intersectionOfIdx q_g) s_g
  · simp only [VLegs, Set.ofPred_and]
    exact (ms_step (intersectionOfIdx q) s).inter (MeasurableSet.const _)

/-- Joint measurability of `(z, ω_r) ↦ minCanyonDrones ω_r z R`. -/
@[fun_prop] theorem measurable_minCanyonDrones (R : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
      minCanyonDrones p.2 p.1 R) := by
  by_cases hR : 0 < R
  · let E : ℕ → Set (EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2))) := fun m ↦
      {p | ∃ drones, drones.length ≤ m ∧ IsCanyonDroneChain p.2 p.1 R drones}
    have hm_le : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦ by
      rw [show E m = ⋃ idx : IntersectionIdx × List (ℕ × IntersectionIdx) × ℕ,
          ⋃ (_ : (idx.2.1.map Prod.fst).sum + idx.2.2 ≤ m + 1),
            {z | VLegs R z idx.2.1 idx.2.2 idx.1} ×ˢ
              {ω_r | gnbSupportMeasure ω_r {intersectionOfIdx idx.1} ≠ 0} by
        ext ⟨z, ω_r⟩; simp only [E, mem_ofPred_eq, ex_ch_iff hR, mem_iUnion, mem_prod, exists_prop]
        exact ⟨fun ⟨i, hs, hg, hv⟩ ↦ ⟨i, hs, hv, hg⟩, fun ⟨i, hs, hv, hg⟩ ↦ ⟨i, hs, hg, hv⟩⟩]
      exact MeasurableSet.iUnion fun idx ↦ MeasurableSet.iUnion fun _ ↦
        (ms_vLegs R idx.2.1 idx.2.2 idx.1).prod (measurableSet_eq_fun
          (measurable_gnbSupportMeasure_apply (measurableSet_singleton _)) measurable_const).compl
    have hE_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → E m₁ ⊆ E m₂ := fun h _ ⟨d, hl, hc⟩ ↦ ⟨d, hl.trans h, hc⟩
    refine measurable_to_countable fun p ↦ ?_
    rcases k : minCanyonDrones p.2 p.1 R with _ | k'
    · rw [show (fun q : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
          minCanyonDrones q.2 q.1 R) ⁻¹' {0} = E 0 ∪ (⋃ m, E m)ᶜ by
        ext q; simp only [mem_preimage, mem_singleton_iff, minCanyonDrones_def, Nat.sInf_eq_zero,
          mem_union, mem_compl_iff, mem_iUnion, E]
        exact ⟨Or.imp_right fun hem ⟨m, hm⟩ ↦ (Set.ext_iff.mp hem m).mp hm,
          Or.imp_right fun hn ↦ Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦ hn ⟨m, hm⟩⟩]
      exact (hm_le 0).union (MeasurableSet.iUnion hm_le).compl
    · rw [show (fun q : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
          minCanyonDrones q.2 q.1 R) ⁻¹' {k' + 1} = E (k' + 1) \ E k' by
        ext q; simp only [mem_preimage, mem_singleton_iff, minCanyonDrones_def, Set.mem_sdiff]
        refine ⟨fun hk ↦ ?_, fun ⟨hk1, hk0⟩ ↦ le_antisymm (Nat.sInf_le hk1)
          (le_csInf ⟨k' + 1, hk1⟩ fun m hm ↦ by by_contra hlt; exact hk0 (hE_mono (by omega) hm))⟩
        have hne : {m : ℕ | ∃ d, d.length ≤ m ∧ IsCanyonDroneChain q.2 q.1 R d}.Nonempty := by
          by_contra hem; rw [Set.not_nonempty_iff_eq_empty.mp hem, Nat.sInf_empty] at hk; omega
        exact ⟨hk ▸ Nat.sInf_mem hne, fun hk' ↦ by
          have := Nat.sInf_le
            (show k' ∈ {m | ∃ d, d.length ≤ m ∧ IsCanyonDroneChain q.2 q.1 R d} from hk')
          omega⟩]
      exact (hm_le (k' + 1)).diff (hm_le k')
  · rw [show (fun p : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
        minCanyonDrones p.2 p.1 R) = 0 from funext fun p ↦
      minCanyonDrones_eq_zero_of_nonpos p.2 p.1 (not_lt.mp hR)]
    exact measurable_const

/-- Expected total number of UAV relays `D_n` at radio range `radioRange n`. -/
noncomputable def expectedDrones (n : ℕ) (p ρ p' : ℝ) : ℝ :=
  ∫ z, (∫ ω_r, (minCanyonDrones ω_r z (radioRange n) : ℝ) ∂gnbPoissonLaw ρ p')
    ∂mobileIntensityMeasure (n : ℝ) p

/-- Function-level unfolding equation for `expectedDrones`. -/
theorem expectedDrones_def : expectedDrones = fun (n : ℕ) (p ρ p' : ℝ) ↦
    ∫ z, (∫ ω_r, (minCanyonDrones ω_r z (radioRange n) : ℝ) ∂gnbPoissonLaw ρ p')
      ∂mobileIntensityMeasure (n : ℝ) p := (rfl)

private lemma ms_dronesCast (R : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
      (minCanyonDrones q.2 q.1 R : ℝ)) := Measurable.of_discrete.comp (measurable_minCanyonDrones R)

private lemma norm_drones_le (R : ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2))) :
    ‖(minCanyonDrones q.2 q.1 R : ℝ)‖ ≤ (Nat.ceil (2 / R) + 1 : ℝ) := by
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast minCanyonDrones_le_ceil_add_one q.2 q.1 R

private lemma int_expProd (n : ℕ) {p ρ p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    {f : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) :
    Measurable (fun z ↦ ∫ ω_r, f (z, ω_r) ∂gnbPoissonLaw ρ p') ∧
      Integrable (fun z ↦ ∫ ω_r, f (z, ω_r) ∂gnbPoissonLaw ρ p')
        (mobileIntensityMeasure (n : ℝ) p) := by
  let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
    isProbabilityMeasure_gnbPoissonLaw hρ hp'0 hp'1
  let _ : IsFiniteMeasure (mobileIntensityMeasure (n : ℝ) p) := ⟨by
    rw [mobileIntensityMeasure_univ (Nat.cast_nonneg n) hp0 hp1.le]; exact ENNReal.ofReal_lt_top⟩
  have hm : Measurable (fun z ↦ ∫ ω_r, f (z, ω_r) ∂gnbPoissonLaw ρ p') :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hm, Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun z ↦
    (norm_integral_le_integral_norm _).trans (by
      have hb : ∫ ω_r, ‖f (z, ω_r)‖ ∂gnbPoissonLaw ρ p' ≤ ∫ _ω_r, C ∂gnbPoissonLaw ρ p' :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const C) (ae_of_all _ fun ω_r ↦ hC (z, ω_r))
      simpa using hb))⟩

private lemma campbell_fub (n : ℕ) {p ρ p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    {f : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) :
    ∫ ω_m, (∫ ω_r, (∫ z, f (z, ω_r) ∂ω_m) ∂gnbPoissonLaw ρ p') ∂mobilePoissonLaw (n : ℝ) p =
      ∫ z, (∫ ω_r, f (z, ω_r) ∂gnbPoissonLaw ρ p') ∂mobileIntensityMeasure (n : ℝ) p := by
  have hprm := isPoissonRandomMeasure_mobilePoissonLaw (Nat.cast_nonneg n) hp0.le hp1.le
  let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
    isProbabilityMeasure_gnbPoissonLaw hρ hp'0 hp'1
  let _ : IsFiniteMeasure (mobileIntensityMeasure (n : ℝ) p) := ⟨by
    rw [mobileIntensityMeasure_univ (Nat.cast_nonneg n) hp0 hp1.le]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨hm_g, hi_g⟩ := int_expProd n hp0 hp1 hρ hp'0 hp'1 hf hC
  have hae_fin : ∀ᵐ ω_m ∂mobilePoissonLaw (n : ℝ) p, ω_m univ < ∞ := by
    filter_upwards [hprm.ae_exists_eq_natCast MeasurableSet.univ (measure_lt_top _ _)]
      with ω_m ⟨m, hm⟩
    exact (hm : ω_m univ = (m : ℝ≥0∞)) ▸ ENNReal.natCast_lt_top m
  have hfub : ∀ᵐ ω_m ∂mobilePoissonLaw (n : ℝ) p,
      (∫ ω_r, (∫ z, f (z, ω_r) ∂ω_m) ∂gnbPoissonLaw ρ p') =
        ∫ z, (∫ ω_r, f (z, ω_r) ∂gnbPoissonLaw ρ p') ∂ω_m := by
    filter_upwards [hae_fin] with ω_m hω_m; let _ : IsFiniteMeasure ω_m := ⟨hω_m⟩
    have hi_p : Integrable f (ω_m.prod (gnbPoissonLaw ρ p')) :=
      Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
    exact (integral_prod_symm f hi_p).symm.trans (integral_prod f hi_p)
  rw [integral_congr_ae hfub]; simpa using hprm.integral_integral_eq hm_g hi_g

/-- **Campbell's formula for expected UAV drones `D_n`**. -/
theorem campbell_expectedDrones (n : ℕ)
    {p ρ p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    ∫ ω_m, (∫ ω_r, (∫ z, (minCanyonDrones ω_r z (radioRange n) : ℝ) ∂ω_m)
      ∂gnbPoissonLaw ρ p') ∂mobilePoissonLaw (n : ℝ) p = expectedDrones n p ρ p' :=
  (campbell_fub n hp0 hp1 hρ hp'0 hp'1 (ms_dronesCast (radioRange n))
    (norm_drones_le (radioRange n))).trans (by rw [expectedDrones_def])

private lemma ms_ge_ind (k : ℕ) (R : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
      if k ≤ minCanyonDrones q.2 q.1 R then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_minCanyonDrones R))
    measurable_const measurable_const

private lemma gnb_ge_int {ρ p' : ℝ} (k : ℕ) (R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (gnbPoissonLaw ρ p').real {ω_r | k ≤ minCanyonDrones ω_r z R} =
      ∫ ω_r, (if k ≤ minCanyonDrones ω_r z R then (1 : ℝ) else 0) ∂gnbPoissonLaw ρ p' := by
  have hm : MeasurableSet {ω_r : Measure (EuclideanSpace ℝ (Fin 2)) |
      k ≤ minCanyonDrones ω_r z R} := measurableSet_le measurable_const
    ((measurable_minCanyonDrones R).comp (measurable_const.prodMk measurable_id))
  rw [show (fun ω_r ↦ if k ≤ minCanyonDrones ω_r z R then (1 : ℝ) else 0) =
      {ω_r | k ≤ minCanyonDrones ω_r z R}.indicator (fun _ ↦ (1 : ℝ)) from by
    ext; simp [Set.indicator], integral_indicator hm]
  simp [Measure.real_def]

/-- **Campbell's formula for the `k`-drone tail count**. -/
theorem campbell_minCanyonDrones_ge (n k : ℕ)
    {p ρ p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    ∫ ω_m, (∫ ω_r, (∫ z, (if k ≤ minCanyonDrones ω_r z (radioRange n) then (1 : ℝ) else 0) ∂ω_m)
      ∂gnbPoissonLaw ρ p') ∂mobilePoissonLaw (n : ℝ) p =
      ∫ z, (gnbPoissonLaw ρ p').real {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)}
        ∂mobileIntensityMeasure (n : ℝ) p := by
  refine (campbell_fub n hp0 hp1 hρ hp'0 hp'1 (ms_ge_ind k (radioRange n)) (C := 1)
    fun q ↦ ?_).trans (integral_congr_ae (ae_of_all _ fun z ↦
      (gnb_ge_int k (radioRange n) z).symm))
  rw [Real.norm_eq_abs]; split_ifs <;> norm_num

private lemma int_ge (n k : ℕ) {p ρ p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    Measurable (fun z ↦ (gnbPoissonLaw ρ p').real
        {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)}) ∧
      Integrable (fun z ↦ (gnbPoissonLaw ρ p').real
        {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)}) (mobileIntensityMeasure (n : ℝ) p) := by
  rw [show (fun z ↦ (gnbPoissonLaw ρ p').real {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)}) =
      fun z ↦ ∫ ω_r, (if k ≤ minCanyonDrones ω_r z (radioRange n) then (1 : ℝ) else 0)
        ∂gnbPoissonLaw ρ p' from funext (gnb_ge_int k (radioRange n))]
  exact int_expProd n hp0 hp1 hρ hp'0 hp'1 (ms_ge_ind k (radioRange n)) (C := 1)
    fun _ ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num

private lemma sum_streetInt {n : ℕ} {p ρ p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (R : ℝ) :
    (Summable fun s : (H : ℕ) × StreetDir × Fin (2 ^ H) ↦
      mobileLineIntensity (n : ℝ) p s.1 *
        ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' s.1 x R) ∧
      (∑' s : (H : ℕ) × StreetDir × Fin (2 ^ H), mobileLineIntensity (n : ℝ) p s.1 *
          ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' s.1 x R) =
        (n : ℝ) * ∑' H : ℕ, p * (1 - p) ^ H *
          ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R := by
  have hlev : ∀ H : ℕ, (∑' _idx : StreetDir × Fin (2 ^ H),
      mobileLineIntensity (n : ℝ) p H * ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R) =
      (n : ℝ) * (p * (1 - p) ^ H *
        ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R) := fun H ↦ by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      card_streetDir, nsmul_eq_mul, mobileLineIntensity_apply]; push_cast
    rw [show (2 : ℝ) * (2 : ℝ) ^ H * ((n : ℝ) * (p / 2) * ((1 - p) / 2) ^ H *
          ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R) = (n : ℝ) * (p *
        ((2 : ℝ) ^ H * ((1 - p) / 2) ^ H) *
          ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R) by ring, ← mul_pow]; ring_nf
  have hsH : Summable fun H : ℕ ↦
      (n : ℝ) * (p * (1 - p) ^ H * ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R) := by
    refine Summable.of_nonneg_of_le (fun H ↦ mul_nonneg (Nat.cast_nonneg n)
      (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        (streetIsolationProb_pos ρ p' H x R).le))) (fun H ↦ ?_)
      ((summable_geometric_of_lt_one (sub_nonneg.mpr hp1.le) (sub_lt_self 1 hp0)).mul_left
        ((n : ℝ) * p))
    have hint_le : ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R ≤ 1 := by
      simpa [Real.volume_Icc] using setIntegral_mono_on
        (integrableOn_streetIsolationProb hρ hp'0 hp'1 H R)
        (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
        (fun x _ ↦ streetIsolationProb_le_one hρ hp'1 H x R)
    calc (n : ℝ) * (p * (1 - p) ^ H * ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R)
        ≤ (n : ℝ) * (p * (1 - p) ^ H * 1) := by gcongr
      _ = (n : ℝ) * p * (1 - p) ^ H := by ring
  have hsig : Summable fun s : (H : ℕ) × StreetDir × Fin (2 ^ H) ↦
      mobileLineIntensity (n : ℝ) p s.1 *
        ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' s.1 x R := by
    rw [summable_sigma_of_nonneg (fun s ↦ mul_nonneg
      (mobileLineIntensity_nonneg (Nat.cast_nonneg n) hp0.le hp1.le s.1)
      (setIntegral_nonneg measurableSet_Icc fun x _ ↦ (streetIsolationProb_pos ρ p' s.1 x R).le))]
    exact ⟨fun _ ↦ (hasSum_fintype _).summable, hsH.congr fun H ↦ (hlev H).symm⟩
  refine ⟨hsig, ?_⟩
  rw [hsig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]; simp_rw [hlev, tsum_mul_left]

/-- Integrated per-`k` tail probability upper bound over `mobileIntensityMeasure (n : ℝ) p`. -/
theorem integral_gnb_minCanyonDrones_ge_prob_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p ρ p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
    {B : ℝ} (hB : ∀ (H : ℕ) (j : Fin (2 ^ H)) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      twoLegIsolationProb ρ p' H j x (((k - 1 : ℕ) : ℝ) * radioRange n) ≤ B) :
    ∫ z, (gnbPoissonLaw ρ p').real {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)}
        ∂mobileIntensityMeasure (n : ℝ) p ≤
      ((n : ℝ) * ∑' H : ℕ, p * (1 - p) ^ H *
        ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x ((k : ℝ) * radioRange n)) * B := by
  let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
    isProbabilityMeasure_gnbPoissonLaw hρ hp'0 hp'1
  obtain ⟨hm_φ, hi_φ⟩ := int_ge n k hp0 hp1 hρ hp'0 hp'1
  obtain ⟨hsum, hsum_eq⟩ := sum_streetInt (n := n) hp0 hp1 hρ hp'0 hp'1 ((k : ℝ) * radioRange n)
  rw [mobileIntensityMeasure_def] at hi_φ ⊢; rw [integral_sum_measure hi_φ]
  have hterm : ∀ s : (H : ℕ) × StreetDir × Fin (2 ^ H),
      ∫ z, (gnbPoissonLaw ρ p').real {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)}
          ∂mobileStreetMeasure (n : ℝ) p s.1 s.2.1 s.2.2 ≤
        (mobileLineIntensity (n : ℝ) p s.1 *
          ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' s.1 x ((k : ℝ) * radioRange n)) * B := by
    rintro ⟨H, dir, j⟩
    rw [integral_mobileStreetMeasure (n : ℝ) p H dir j hm_φ, smul_eq_mul,
      ENNReal.toReal_ofReal (mobileLineIntensity_nonneg (Nat.cast_nonneg n) hp0.le hp1.le H),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_
      (mobileLineIntensity_nonneg (Nat.cast_nonneg n) hp0.le hp1.le H)
    rw [← integral_mul_const]
    refine setIntegral_mono_on (IntegrableOn.of_bound (by simp [Real.volume_Icc])
        (hm_φ.comp (measurable_streetPoint H dir j)).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
      ((integrableOn_streetIsolationProb hρ hp'0 hp'1 H ((k : ℝ) * radioRange n)).mul_const B)
      measurableSet_Icc fun x hx ↦
        (gnb_minCanyonDrones_ge_prob_le hρ hp'0 hp'1 H dir j hx (radioRange_pos hn) hk).trans
          (mul_le_mul_of_nonneg_left (hB H j x hx) (streetIsolationProb_pos _ _ _ _ _).le)
  have hsum_φ : Summable fun s : (H : ℕ) × StreetDir × Fin (2 ^ H) ↦
      ∫ z, (gnbPoissonLaw ρ p').real {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)}
        ∂mobileStreetMeasure (n : ℝ) p s.1 s.2.1 s.2.2 :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg) hterm
      (hsum.mul_right B)
  exact (hsum_φ.tsum_le_tsum hterm (hsum.mul_right B)).trans_eq (by rw [tsum_mul_right, hsum_eq])

private lemma int_nat_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : Measurable X) {M : ℕ} (hb : ∀ ω, X ω ≤ M) :
    ∫ ω, (X ω : ℝ) ∂μ = ∑ k ∈ Finset.Icc 1 M, μ.real {ω | k ≤ X ω} := by
  have hm : ∀ k : ℕ, MeasurableSet {ω : Ω | k ≤ X ω} := fun _ ↦ measurableSet_le measurable_const hX
  have hs : (fun ω ↦ (X ω : ℝ)) = fun ω ↦
      ∑ k ∈ Finset.Icc 1 M, {ω | k ≤ X ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]; rw [Finset.sum_boole]
    have hf : (Finset.Icc 1 M).filter (· ≤ X ω) = Finset.Icc 1 (X ω) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; have := hb ω; omega
    rw [hf, Nat.card_Icc]; simp
  rw [hs, integral_finsetSum _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hm k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [integral_indicator (hm k)]; simp [Measure.real_def]

/-- Diameter-truncated tail-sum upper bound `D_n ≤ n * I_n + ∑' k, ...` for expected UAV relays
over the active canyon radii `((k + 1 : ℕ) : ℝ) * radioRange n < 2`. -/
theorem expectedDrones_le_add_tsum {n : ℕ} (hn : 1 ≤ n)
    {p ρ p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (B : ℕ → ℝ)
    (hB : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * radioRange n < 2 →
      ∀ (H : ℕ) (j : Fin (2 ^ H)) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
        twoLegIsolationProb ρ p' H j x (((k + 1 : ℕ) : ℝ) * radioRange n) ≤ B k) :
    expectedDrones n p ρ p' ≤ expectedIsolatedNodes n p ρ p' +
      ∑' k : ℕ, if ((k + 1 : ℕ) : ℝ) * radioRange n < 2 then
        ((n : ℝ) * ∑' H : ℕ, p * (1 - p) ^ H *
          ∫ x in Icc (0 : ℝ) 1,
            streetIsolationProb ρ p' H x (((k + 2 : ℕ) : ℝ) * radioRange n)) * B k
      else 0 := by
  let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
    isProbabilityMeasure_gnbPoissonLaw hρ hp'0 hp'1
  let M : ℕ := Nat.ceil (2 / radioRange n) + 1
  let term : ℕ → ℝ := fun k ↦ if ((k + 1 : ℕ) : ℝ) * radioRange n < 2 then
      ((n : ℝ) * ∑' H : ℕ, p * (1 - p) ^ H *
        ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x (((k + 2 : ℕ) : ℝ) * radioRange n)) *
        B k else 0
  have hsupp : ∀ k ∉ Finset.range M, term k = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    have hge : 2 ≤ ((k + 1 : ℕ) : ℝ) * radioRange n := (div_le_iff₀ (radioRange_pos hn)).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / radioRange n) ≤ k + 1)))
    simp only [term, ite_eq_right_iff]; intro hlt; linarith
  change expectedDrones n p ρ p' ≤ expectedIsolatedNodes n p ρ p' + ∑' k : ℕ, term k
  rw [tsum_eq_sum hsupp]
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k z ↦
    (gnbPoissonLaw ρ p').real {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)}
  have hin_eq : ∀ z, (∫ ω_r, (minCanyonDrones ω_r z (radioRange n) : ℝ) ∂gnbPoissonLaw ρ p') =
      ∑ k ∈ Finset.Icc 1 M, φ k z := fun z ↦ int_nat_eq_sum
    ((measurable_minCanyonDrones _).comp (measurable_const.prodMk measurable_id))
    (fun ω_r ↦ minCanyonDrones_le_ceil_add_one _ _ _)
  rw [expectedDrones_def]; dsimp only; simp_rw [hin_eq]
  rw [integral_finsetSum (Finset.Icc 1 M) fun k _ ↦ (int_ge n k hp0 hp1 hρ hp'0 hp'1).2,
    show Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) by ext m; simp; omega,
    Finset.sum_insert (by simp)]
  have h1 : (∫ z, φ 1 z ∂mobileIntensityMeasure (n : ℝ) p) ≤ expectedIsolatedNodes n p ρ p' := by
    simpa [φ, expectedIsolatedNodes_def, expectedIsolationProb_def] using
      integral_gnb_minCanyonDrones_ge_prob_le (n := n) (k := 1) hn le_rfl
        hp0 hp1 hρ hp'0 hp'1 (B := 1) (fun H j x _ ↦ by simp [twoLegProb0])
  have hbij : ∑ m ∈ Finset.Icc 2 M, (∫ z, φ m z ∂mobileIntensityMeasure (n : ℝ) p) =
      ∑ k ∈ Finset.range (M - 1), (∫ z, φ (k + 2) z ∂mobileIntensityMeasure (n : ℝ) p) := by
    change ∑ m ∈ Finset.Ico 2 (M + 1), _ = _; rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr (congrArg Finset.range (by omega)) fun k _ ↦
      congrArg (∫ z, · z ∂mobileIntensityMeasure (n : ℝ) p)
        (funext fun z ↦ by simp [φ, add_comm 2 k])
  have htail : ∑ k ∈ Finset.range (M - 1), (∫ z, φ (k + 2) z ∂mobileIntensityMeasure (n : ℝ) p) ≤
      ∑ k ∈ Finset.range M, term k := by
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le M 1)) ?_)
    · by_cases hk : ((k + 1 : ℕ) : ℝ) * radioRange n < 2
      · simp only [term, hk, ↓reduceIte]
        simpa [φ] using integral_gnb_minCanyonDrones_ge_prob_le (n := n) (k := k + 2) hn (by omega)
          hp0 hp1 hρ hp'0 hp'1 (B := B k) (fun H j x hx ↦ by
            simpa [(by omega : k + 2 - 1 = k + 1)] using hB k hk H j x hx)
      · simp only [term, hk, ↓reduceIte]
        have hae : ∀ᵐ z ∂mobileIntensityMeasure (n : ℝ) p, φ (k + 2) z = 0 := by
          filter_upwards [ae_iff.mpr (mobileIntensityMeasure_compl_support_eq_zero (n : ℝ) p)]
            with z hz
          obtain ⟨H, dir, j, x, hx, rfl⟩ := ex_street hz
          change (gnbPoissonLaw ρ p').real
            {ω_r | k + 2 ≤ minCanyonDrones ω_r (streetPoint H dir j x) (radioRange n)} = 0
          rw [minCanyonDrones_ge_eq_empty_of_two_le H dir j hx (radioRange_pos hn)
            (by omega) (by simpa using not_lt.mp hk), measureReal_empty]
        rw [integral_congr_ae hae, integral_zero]
    · intro k _ _
      by_cases hk : ((k + 1 : ℕ) : ℝ) * radioRange n < 2
      · have hB0 := (Real.exp_pos _).le.trans (hB k hk 0 ⟨0, by simp⟩ 0 ⟨le_rfl, zero_le_one⟩)
        change 0 ≤ term k; simp only [term, hk, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun H ↦ mul_nonneg
          (by positivity) (setIntegral_nonneg measurableSet_Icc fun x _ ↦
            (streetIsolationProb_pos _ _ _ _ _).le))) hB0
      · change 0 ≤ term k; simp only [term, hk, ↓reduceIte, le_rfl]
  linarith

private lemma gnb_int_void {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' ≤ 1) :
    (gnbPoissonLaw ρ p').real {ω_r | gnbSupportMeasure ω_r hyperfractalIntersections = 0} =
      Real.exp (-ρ) := by
  have hu : gnbIntensityMeasure ρ p' hyperfractalIntersections = ENNReal.ofReal ρ := by
    rw [gnbIntensityMeasure_apply ρ p' measurableSet_hyperfractalIntersections]
    have heq : ∀ q : IntersectionIdx, hyperfractalIntersections.indicator
          (fun _ ↦ ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1)) (intersectionOfIdx q) =
        Set.univ.indicator (fun _ ↦ ENNReal.ofReal (intersectionMean ρ p' q.1 q.2.1))
          (intersectionOfIdx q) := fun q ↦ by
      rw [Set.indicator_of_mem (⟨q, rfl⟩ : intersectionOfIdx q ∈ hyperfractalIntersections),
        Set.indicator_of_mem (mem_univ _)]
    simp_rw [heq, ← gnbIntensityMeasure_apply ρ p' MeasurableSet.univ]
    exact gnbIntensityMeasure_univ hρ hp'0 hp'1
  rw [Measure.real_def, gnb_voidProb_eq hρ hp'0.le hp'1 Subset.rfl, hu,
    ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma mem_cBall_iff {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ hyperfractalSupport)
    {q : IntersectionIdx} {R : ℝ} : intersectionOfIdx q ∈ canyonIsolationBall z R ↔
      SameStreet z (intersectionOfIdx q) ∧ manhattanDist z (intersectionOfIdx q) < R := by
  have hc := hyperfractalSupport_subset_unitCube hz
  refine ⟨fun ⟨q', hq', hd⟩ ↦ ?_, fun ⟨⟨l', dir', _, ⟨_, _, htz⟩, ⟨_, _, htg⟩⟩, hd⟩ ↦ ?_⟩
  · cases intersectionOfIdx_injective hq'.symm; rcases hd with ⟨hz1, hd⟩ | ⟨hz0, hd⟩
    · refine ⟨⟨q.1, .horiz, q.2.2.2, ⟨z 0, hc 0, by ext i; fin_cases i <;> simp [streetPoint_horiz,
        hz1]⟩, intersectionPoint_mem_horiz q.1 q.2.1 q.2.2.1 q.2.2.2⟩,
        by simpa [manhattanDist_apply, intersectionOfIdx_apply, intersectionPoint_apply, hz1,
          abs_sub_comm] using hd⟩
    · refine ⟨⟨q.2.1, .vert, q.2.2.1, ⟨z 1, hc 1, by ext i; fin_cases i <;> simp [streetPoint_vert,
        hz0]⟩, intersectionPoint_mem_vert q.1 q.2.1 q.2.2.1 q.2.2.2⟩,
        by simpa [manhattanDist_apply, intersectionOfIdx_apply, intersectionPoint_apply, hz0,
          abs_sub_comm] using hd⟩
  · refine ⟨q, rfl, ?_⟩; simp only [manhattanDist_apply, intersectionOfIdx_apply,
      intersectionPoint_apply, planePoint_zero, planePoint_one] at hd
    cases dir'
    · have h1 : z 1 = dyadicCoord q.1 q.2.2.2 := by
        simpa [intersectionOfIdx_apply, intersectionPoint_apply, streetPoint_horiz] using
          (congr_arg (· 1) htz.symm).trans (congr_arg (· 1) htg)
      refine Or.inl ⟨h1, by rwa [h1, sub_self, abs_zero, add_zero, abs_sub_comm] at hd⟩
    · have h0 : z 0 = dyadicCoord q.2.1 q.2.2.1 := by
        simpa [intersectionOfIdx_apply, intersectionPoint_apply, streetPoint_vert] using
          (congr_arg (· 0) htz.symm).trans (congr_arg (· 0) htg)
      refine Or.inr ⟨h0, by rwa [h0, sub_self, abs_zero, zero_add, abs_sub_comm] at hd⟩

private lemma minDrones_ge1 {n : ℕ} {ω_r : Measure (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ hyperfractalSupport) (hn : 1 ≤ n)
    (hvoid : gnbSupportMeasure ω_r (canyonIsolationBall z (radioRange n)) = 0)
    (hne : gnbSupportMeasure ω_r hyperfractalIntersections ≠ 0) :
    1 ≤ minCanyonDrones ω_r z (radioRange n) := by
  obtain ⟨H, dir, j, x, hx, hzx⟩ := ex_street hz
  obtain ⟨drones, _, hchain⟩ := ex_chain_two_le hx (radioRange_pos hn)
    (by omega : 1 ≤ Nat.ceil (2 / radioRange n) + 2)
    (by simpa using two_le_ceil (radioRange_pos hn)) hne
  refine le_csInf ⟨drones.length, drones, le_rfl, hzx ▸ hchain⟩ fun m hm ↦ ?_
  by_contra hm0; obtain rfl : m = 0 := by omega
  rcases hm with ⟨d, hdl, _, g, ⟨q_g, hg_eq⟩, hgp, hch⟩
  change intersectionOfIdx q_g = g at hg_eq; subst hg_eq
  obtain rfl : d = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hdl)
  rw [List.cons_append, List.nil_append, List.isChain_cons_cons, IsCanyonHop] at hch
  exact hgp (le_antisymm ((measure_mono (singleton_subset_iff.mpr
    ((mem_cBall_iff hz).mpr hch.1))).trans hvoid.le) zero_le)

private def cDiff (n : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
  {ω_r | gnbSupportMeasure ω_r (canyonIsolationBall z (radioRange n)) = 0} \
    {ω_r | gnbSupportMeasure ω_r hyperfractalIntersections = 0}

private lemma ms_cDiff (n : ℕ) (z : EuclideanSpace ℝ (Fin 2)) : MeasurableSet (cDiff n z) :=
  (measurableSet_eq_fun (measurable_gnbSupportMeasure_apply
    (ms_int (canyonIsolationBall_subset_intersections z _))) measurable_const).diff
    (measurableSet_eq_fun (measurable_gnbSupportMeasure_apply
      measurableSet_hyperfractalIntersections) measurable_const)

private lemma cVoid_sdiff (n : ℕ) {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' ≤ 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω_r, (cDiff n z).indicator (fun _ ↦ (1 : ℝ)) ω_r ∂gnbPoissonLaw ρ p') =
      canyonVoidProb ρ p' (radioRange n) z - Real.exp (-ρ) := by
  let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
    isProbabilityMeasure_gnbPoissonLaw hρ hp'0.le hp'1
  have hmE : MeasurableSet {ω_r | gnbSupportMeasure ω_r hyperfractalIntersections = 0} :=
    measurableSet_eq_fun
      (measurable_gnbSupportMeasure_apply measurableSet_hyperfractalIntersections) measurable_const
  have hEA : {ω_r | gnbSupportMeasure ω_r hyperfractalIntersections = 0} ⊆
      {ω_r | gnbSupportMeasure ω_r (canyonIsolationBall z (radioRange n)) = 0} := fun _ hω ↦
    le_antisymm ((measure_mono (canyonIsolationBall_subset_intersections z _)).trans hω.le) zero_le
  rw [integral_indicator (ms_cDiff n z)]
  simp only [cDiff, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_sdiff hEA hmE (measure_ne_top _ _)]
  rw [canyonVoidProb_def, gnb_int_void hρ hp'0 hp'1]

private lemma int_cVoid_sub (n : ℕ) {p ρ p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' ≤ 1) :
    Integrable (fun z ↦ canyonVoidProb ρ p' (radioRange n) z - Real.exp (-ρ))
        (mobileIntensityMeasure (n : ℝ) p) ∧
      (∫ z, (canyonVoidProb ρ p' (radioRange n) z - Real.exp (-ρ))
          ∂mobileIntensityMeasure (n : ℝ) p) =
        expectedIsolatedNodes n p ρ p' - (n : ℝ) * Real.exp (-ρ) := by
  let _ : IsFiniteMeasure (mobileIntensityMeasure (n : ℝ) p) := ⟨by
    rw [mobileIntensityMeasure_univ (Nat.cast_nonneg n) hp0 hp1.le]; exact ENNReal.ofReal_lt_top⟩
  have hiv : Integrable (canyonVoidProb ρ p' (radioRange n)) (mobileIntensityMeasure (n : ℝ) p) :=
    Integrable.of_bound (measurable_canyonVoidProb hρ hp'0.le hp'1 _).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by
        let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
          isProbabilityMeasure_gnbPoissonLaw hρ hp'0.le hp'1
        rw [canyonVoidProb_def, Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hc : ∫ _z, Real.exp (-ρ) ∂mobileIntensityMeasure (n : ℝ) p = (n : ℝ) * Real.exp (-ρ) := by
    rw [integral_const, smul_eq_mul, Measure.real_def,
      mobileIntensityMeasure_univ (Nat.cast_nonneg n) hp0 hp1.le,
      ENNReal.toReal_ofReal (Nat.cast_nonneg n)]
  exact ⟨hiv.sub (integrable_const _), by
    rw [integral_sub hiv (integrable_const _), hc,
      integral_canyonVoidProb_mobileIntensityMeasure n hp0 hp1 hρ hp'0.le hp'1]⟩

/-- **General lower bound**: `n * I_n - n * exp(-ρ) ≤ D_n`. -/
theorem expectedDrones_ge (n : ℕ)
    {p ρ p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' ≤ 1) :
    expectedIsolatedNodes n p ρ p' - (n : ℝ) * Real.exp (-ρ) ≤ expectedDrones n p ρ p' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [expectedIsolatedNodes_def, expectedDrones_def, Nat.cast_zero, zero_mul, sub_zero]
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
  · let _ : IsProbabilityMeasure (gnbPoissonLaw ρ p') :=
      isProbabilityMeasure_gnbPoissonLaw hρ hp'0.le hp'1
    have hae_z : ∀ᵐ z ∂mobileIntensityMeasure (n : ℝ) p, z ∈ hyperfractalSupport :=
      ae_iff.mpr (mobileIntensityMeasure_compl_support_eq_zero (n : ℝ) p)
    have hpt : ∀ z ∈ hyperfractalSupport,
        canyonVoidProb ρ p' (radioRange n) z - Real.exp (-ρ) ≤
          ∫ ω_r, (minCanyonDrones ω_r z (radioRange n) : ℝ) ∂gnbPoissonLaw ρ p' := fun z hz ↦ by
      have hiX : Integrable (fun ω_r ↦ (minCanyonDrones ω_r z (radioRange n) : ℝ))
          (gnbPoissonLaw ρ p') := Integrable.of_bound
        ((ms_dronesCast (radioRange n)).comp (measurable_const.prodMk measurable_id)
          ).aestronglyMeasurable
        (Nat.ceil (2 / radioRange n) + 1 : ℝ)
        (ae_of_all _ fun ω_r ↦ norm_drones_le (radioRange n) (z, ω_r))
      rw [← cVoid_sdiff n hρ hp'0 hp'1 z]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator (ms_cDiff n z)) hiX fun ω_r ↦ ?_
      by_cases hmem : ω_r ∈ cDiff n z
      · rw [Set.indicator_of_mem hmem]; exact_mod_cast minDrones_ge1 hz hn hmem.1 hmem.2
      · rw [Set.indicator_of_notMem hmem]; exact Nat.cast_nonneg _
    obtain ⟨_, hint_g⟩ := int_expProd n hp0 hp1 hρ hp'0.le hp'1
      (ms_dronesCast (radioRange n)) (norm_drones_le (radioRange n))
    obtain ⟨hl, he⟩ := int_cVoid_sub n hp0 hp1 hρ hp'0 hp'1
    rw [expectedDrones_def, ← he]; exact integral_mono_ae hl hint_g (hae_z.mono fun z hz ↦ hpt z hz)

private lemma minDrones_one_ind {ω_r : Measure (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ hyperfractalSupport) :
    (minCanyonDrones ω_r z (radioRange 1) : ℝ) = (cDiff 1 z).indicator (fun _ ↦ (1 : ℝ)) ω_r := by
  have hr1 : radioRange 1 = 1 := by simp [radioRange_apply]
  by_cases hmem : ω_r ∈ cDiff 1 z
  · rw [Set.indicator_of_mem hmem]; rcases hmem with ⟨hvoid, hne⟩
    have hge1 : 1 ≤ minCanyonDrones ω_r z (radioRange 1) := minDrones_ge1 hz le_rfl hvoid hne
    have hle1 : minCanyonDrones ω_r z 1 ≤ 1 := by
      obtain ⟨_, ⟨⟨h, v, i, j'⟩, rfl⟩, hgp⟩ := ex_sing Subset.rfl hne
      obtain ⟨H, dir, j, x, hx, rfl⟩ := ex_street hz; cases dir
      · refine minDrones_le ⟨[intersectionPoint H v i j], le_rfl, fun d hd ↦ ?_,
          intersectionPoint h v i j', ⟨⟨h, v, i, j'⟩, rfl⟩, hgp, ?_⟩
        · simp only [List.mem_singleton] at hd; subst hd
          exact intersectionPoint_mem_hyperfractalSupport _ _ _ _
        · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact ⟨⟨⟨H, .horiz, j, ⟨x, hx, rfl⟩, intersectionPoint_mem_horiz H v i j⟩, by
              simpa [manhattanDist_apply, streetPoint_horiz, intersectionPoint_apply,
                abs_sub_comm] using sub_lt1 (dyadicCoord_mem_Ioo v i) hx⟩,
            ⟨⟨v, .vert, i, intersectionPoint_mem_vert H v i j,
              intersectionPoint_mem_vert h v i j'⟩, by
              simpa [manhattanDist_apply, intersectionPoint_apply, abs_sub_comm] using
                sub_lt1 (dyadicCoord_mem_Ioo h j') (dyadicCoord_mem_Icc H j)⟩⟩
      · refine minDrones_le ⟨[intersectionPoint h H j j'], le_rfl, fun d hd ↦ ?_,
          intersectionPoint h v i j', ⟨⟨h, v, i, j'⟩, rfl⟩, hgp, ?_⟩
        · simp only [List.mem_singleton] at hd; subst hd
          exact intersectionPoint_mem_hyperfractalSupport _ _ _ _
        · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact ⟨⟨⟨H, .vert, j, ⟨x, hx, rfl⟩, intersectionPoint_mem_vert h H j j'⟩, by
              simpa [manhattanDist_apply, streetPoint_vert, intersectionPoint_apply,
                abs_sub_comm] using sub_lt1 (dyadicCoord_mem_Ioo h j') hx⟩,
            ⟨⟨h, .horiz, j', intersectionPoint_mem_horiz h H j j',
              intersectionPoint_mem_horiz h v i j'⟩, by
              simpa [manhattanDist_apply, intersectionPoint_apply, abs_sub_comm] using
                sub_lt1 (dyadicCoord_mem_Ioo v i) (dyadicCoord_mem_Icc H j)⟩⟩
    rw [hr1] at hge1 ⊢; simp [le_antisymm hle1 hge1]
  · rw [Set.indicator_of_notMem hmem]
    rcases eq_or_ne (gnbSupportMeasure ω_r hyperfractalIntersections) 0 with h0 | hne
    · rw [minDrones_eq0_int0 ω_r z _ h0]; simp
    · obtain ⟨_, ⟨q, rfl, hb⟩, hgp⟩ := ex_sing (canyonIsolationBall_subset_intersections z _)
        (fun hv ↦ hmem ⟨hv, hne⟩)
      have h0 : minCanyonDrones ω_r z (radioRange 1) = 0 := Nat.eq_zero_of_le_zero (minDrones_le
        ⟨[], le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h), intersectionOfIdx q, ⟨q, rfl⟩, hgp,
          by simpa [List.nil_append, List.isChain_cons_cons, IsCanyonHop] using
            (mem_cBall_iff hz).mp ⟨q, rfl, hb⟩⟩)
      rw [h0]; simp

/-- **Exact `n = 1` identity**: `D_1 = I_1 - exp(-ρ)`. -/
theorem expectedDrones_one {p ρ p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hp'0 : 0 < p') (hp'1 : p' ≤ 1) :
    expectedDrones 1 p ρ p' = expectedIsolatedNodes 1 p ρ p' - Real.exp (-ρ) := by
  have hae_z : ∀ᵐ z ∂mobileIntensityMeasure ((1 : ℕ) : ℝ) p, z ∈ hyperfractalSupport := by
    simpa using ae_iff.mpr (mobileIntensityMeasure_compl_support_eq_zero (1 : ℝ) p)
  have hinner : ∀ z ∈ hyperfractalSupport,
      (∫ ω_r, (minCanyonDrones ω_r z (radioRange 1) : ℝ) ∂gnbPoissonLaw ρ p') =
        canyonVoidProb ρ p' (radioRange 1) z - Real.exp (-ρ) := fun z hz ↦ by
    rw [show (fun ω_r ↦ (minCanyonDrones ω_r z (radioRange 1) : ℝ)) =
        (cDiff 1 z).indicator (fun _ ↦ (1 : ℝ)) from funext fun _ ↦ minDrones_one_ind hz,
      cVoid_sdiff 1 hρ hp'0 hp'1 z]
  rw [expectedDrones_def]; dsimp only
  rw [integral_congr_ae (hae_z.mono fun z hz ↦ hinner z hz),
    (int_cVoid_sub 1 hp0 hp1 hρ hp'0 hp'1).2]; simp

end Papers.arxiv_2102_03040
