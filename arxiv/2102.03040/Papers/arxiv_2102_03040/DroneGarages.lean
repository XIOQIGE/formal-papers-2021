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

public import Papers.arxiv_2102_03040.HyperfractalGrid

import Mathlib.Order.WellFoundedSet

/-!
# Drone Garages, Multi-Hop UAV Chains, and Sequential Garage Elimination

Formalization of the UAV garage deployment model, flight-to-coverage latency, bounded multi-hop
drone chains, planar quadrant decompositions, covering transfer properties, and the sequential
garage elimination algorithm (`Section 4`, Figures 3 and 4, and `Lemma 7` of `arXiv:2102.03040v1`),
verified under standard Lean axioms:

1. **Flight-to-coverage latency and bounded `k`-hop drone chains**: hover-coverage positions
   `IsHoverCoveragePoint`, Manhattan flight time `droneFlightTime`, service-delay satisfaction
   `MeetsFlightToCoverageDelay`, recursive multi-hop connectivity `IsDroneChain` and
   `IsBoundedDroneChain`, and the exact distance characterization
   `manhattanDist ue gnb < (k + 1) * R` for `k`-drone chains.
2. **Planar quadrants and covering transfer**: four-quadrant type `Quadrant`, closed diagonal
   $\ell_1$-cone quadrants `inDiagQuadrant` (matching the rotated $L^1$ diamond geometry in
   Figure 3 `\label{fig:garages_algorithm}` and satisfying exact Manhattan `< R` covering
   transfer), alongside closed axis-aligned Cartesian quadrants `inAxisQuadrant` (satisfying
   exact Chebyshev `< R` covering transfer and sharp `< 2 * R` Manhattan transfer).
3. **Sequential garage elimination and relay dominance (`Lemma 7`)**: `IsEliminatedGarage` and
   `IsRemainingGarage` over any well-founded index order, general well-founded minimum-index
   descent `exists_remainingGarage_of_covering_transfer`, specializations to diagonal Manhattan
   garages (`exists_remainingGarage_manhattan_diag`), axis-aligned Chebyshev garages, and
   half-radius axis-aligned Manhattan garages, plus the zero-radius identity where every relay
   remains a garage.

## Main declarations

- `Papers.«arxiv-2102.03040».IsHoverCoveragePoint`,
  `Papers.«arxiv-2102.03040».droneFlightTime`,
  `Papers.«arxiv-2102.03040».MeetsFlightToCoverageDelay`,
  `Papers.«arxiv-2102.03040».meetsFlightToCoverageDelay_of_garage_dist`.
- `Papers.«arxiv-2102.03040».IsDroneChain`,
  `Papers.«arxiv-2102.03040».IsBoundedDroneChain`,
  `Papers.«arxiv-2102.03040».manhattanDist_lt_of_isDroneChain`,
  `Papers.«arxiv-2102.03040».manhattanDist_lt_of_isBoundedDroneChain`,
  `Papers.«arxiv-2102.03040».exists_boundedDroneChain_iff`.
- `Papers.«arxiv-2102.03040».Quadrant`,
  `Papers.«arxiv-2102.03040».inDiagQuadrant`,
  `Papers.«arxiv-2102.03040».manhattanDist_lt_of_inDiagQuadrant`,
  `Papers.«arxiv-2102.03040».inAxisQuadrant`,
  `Papers.«arxiv-2102.03040».chebyshevDist_lt_of_inAxisQuadrant`,
  `Papers.«arxiv-2102.03040».manhattanDist_lt_two_mul_of_inAxisQuadrant`.
- `Papers.«arxiv-2102.03040».IsEliminatedGarage`,
  `Papers.«arxiv-2102.03040».IsRemainingGarage`,
  `Papers.«arxiv-2102.03040».exists_remainingGarage_of_covering_transfer`,
  `Papers.«arxiv-2102.03040».exists_remainingGarage_manhattan_diag`,
  `Papers.«arxiv-2102.03040».exists_remainingGarage_chebyshev_axis`,
  `Papers.«arxiv-2102.03040».exists_remainingGarage_manhattan_axis_half`,
  `Papers.«arxiv-2102.03040».isRemainingGarage_of_nonpos`.

## Source correspondence

- `Section 4` (`lines 761–766`, `lines 800–810`, Figure 4 `\label{fig:garages}`):
  `IsHoverCoveragePoint`, `droneFlightTime`, `MeetsFlightToCoverageDelay`,
  `meetsFlightToCoverageDelay_of_garage_dist`, `IsDroneChain`, `IsBoundedDroneChain`,
  `manhattanDist_lt_of_isDroneChain`, `exists_boundedDroneChain_iff`.
- `Section 4` (`lines 768–774`, Figure 3 `\label{fig:garages_algorithm}`): `Quadrant`,
  `inDiagQuadrant`, `exists_inDiagQuadrant`, `manhattanDist_lt_of_inDiagQuadrant`,
  `inAxisQuadrant`, `exists_inAxisQuadrant`, `chebyshevDist_lt_of_inAxisQuadrant`,
  `manhattanDist_lt_two_mul_of_inAxisQuadrant`.
- `Section 4` (`lines 774–786`, `Lemma 7`, and `Section 5.2` `line 1058`):
  `IsEliminatedGarage`, `IsRemainingGarage`, `exists_remainingGarage_of_covering_transfer`,
  `exists_remainingGarage_manhattan_diag`, `exists_remainingGarage_chebyshev_axis`,
  `exists_remainingGarage_manhattan_axis_half`, `isRemainingGarage_of_nonpos`.

## Formalization notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03040

/-! ### 1. Flight-to-coverage time and bounded `k`-hop drone chains -/

section FlightAndChains

private lemma manhattanDist_line_left (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    manhattanDist x (x + t • (y - x)) = |t| * manhattanDist x y := by
  rw [manhattanDist_apply, manhattanDist_apply]
  have h0 : x 0 - (x + t • (y - x)) 0 = (-t) * (y 0 - x 0) := by simp
  have h1 : x 1 - (x + t • (y - x)) 1 = (-t) * (y 1 - x 1) := by simp
  rw [h0, h1, abs_mul, abs_mul, abs_neg, abs_sub_comm (y 0) (x 0), abs_sub_comm (y 1) (x 1)]
  ring

private lemma manhattanDist_line_right (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    manhattanDist (x + t • (y - x)) y = |1 - t| * manhattanDist x y := by
  rw [manhattanDist_apply, manhattanDist_apply]
  have h0 : (x + t • (y - x)) 0 - y 0 = (1 - t) * (x 0 - y 0) := by simp; ring
  have h1 : (x + t • (y - x)) 1 - y 1 = (1 - t) * (x 1 - y 1) := by simp; ring
  rw [h0, h1, abs_mul, abs_mul]
  ring

private lemma midpoint_eq_line (x y : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) • (x + y) = x + (1 / 2 : ℝ) • (y - x) := by
  ext i; simp; ring

/-- A drone hover position `w` covers both user equipment `ue` and base station `gnb` within
Manhattan transmission range `< R`. -/
def IsHoverCoveragePoint (ue gnb : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  manhattanDist w ue < R ∧ manhattanDist w gnb < R

/-- Function-level unfolding equation for `IsHoverCoveragePoint`. -/
theorem isHoverCoveragePoint_def :
    IsHoverCoveragePoint = fun ue gnb R w ↦
      manhattanDist w ue < R ∧ manhattanDist w gnb < R := rfl

@[simp, grind =]
theorem isHoverCoveragePoint_iff (ue gnb : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    IsHoverCoveragePoint ue gnb R w ↔ manhattanDist w ue < R ∧ manhattanDist w gnb < R :=
  Iff.rfl

/-- If a single hovering drone covers both `ue` and `gnb` within Manhattan range `< R`, then
`manhattanDist ue gnb < 2 * R`. -/
theorem manhattanDist_lt_two_mul_of_isHoverCoveragePoint
    {ue gnb : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : IsHoverCoveragePoint ue gnb R w) :
    manhattanDist ue gnb < 2 * R := by
  rw [isHoverCoveragePoint_iff] at hw
  have htri := manhattanDist_triangle ue w gnb
  rw [manhattanDist_symm ue w] at htri
  linarith

/-- Whenever `manhattanDist ue gnb < 2 * R`, the midpoint `(1 / 2) • (ue + gnb)` is a valid
hover-coverage point for `ue` and `gnb`. -/
theorem isHoverCoveragePoint_midpoint {ue gnb : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hd : manhattanDist ue gnb < 2 * R) :
    IsHoverCoveragePoint ue gnb R ((1 / 2 : ℝ) • (ue + gnb)) := by
  rw [isHoverCoveragePoint_iff, midpoint_eq_line, manhattanDist_symm _ ue,
    manhattanDist_line_left, manhattanDist_line_right]
  have h1 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have h2 : |1 - (1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h1, h2]
  exact ⟨by linarith, by linarith⟩

/-- A single hovering drone can simultaneously cover `ue` and `gnb` within Manhattan range `< R`
if and only if `manhattanDist ue gnb < 2 * R`. -/
theorem exists_isHoverCoveragePoint_iff (ue gnb : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (∃ w, IsHoverCoveragePoint ue gnb R w) ↔ manhattanDist ue gnb < 2 * R :=
  ⟨fun ⟨_, hw⟩ ↦ manhattanDist_lt_two_mul_of_isHoverCoveragePoint hw,
    fun hd ↦ ⟨(1 / 2 : ℝ) • (ue + gnb), isHoverCoveragePoint_midpoint hd⟩⟩

/-- Manhattan flight time `manhattanDist garage w / speed` from `garage` to hover point `w`.
Guarded by `0 < speed` in service-delay predicates and theorems. -/
noncomputable def droneFlightTime (garage w : EuclideanSpace ℝ (Fin 2)) (speed : ℝ) : ℝ :=
  manhattanDist garage w / speed

/-- Function-level unfolding equation for `droneFlightTime`. -/
theorem droneFlightTime_def :
    droneFlightTime = fun garage w speed ↦ manhattanDist garage w / speed := rfl

@[simp, grind =]
theorem droneFlightTime_apply (garage w : EuclideanSpace ℝ (Fin 2)) (speed : ℝ) :
    droneFlightTime garage w speed = manhattanDist garage w / speed := rfl

/-- A drone dispatched at positive speed `speed` from `garage` meets the flight-to-coverage delay
bound `maxDelay` for `ue` and `gnb` at range `R` if there exists a hover-coverage position `w`
reachable in time strictly less than `maxDelay`. -/
def MeetsFlightToCoverageDelay (garage ue gnb : EuclideanSpace ℝ (Fin 2))
    (R speed maxDelay : ℝ) : Prop :=
  0 < speed ∧ ∃ w, IsHoverCoveragePoint ue gnb R w ∧ droneFlightTime garage w speed < maxDelay

/-- Function-level unfolding equation for `MeetsFlightToCoverageDelay`. -/
theorem meetsFlightToCoverageDelay_def :
    MeetsFlightToCoverageDelay = fun garage ue gnb R speed maxDelay ↦
      0 < speed ∧ ∃ w, IsHoverCoveragePoint ue gnb R w ∧
        droneFlightTime garage w speed < maxDelay := rfl

@[simp, grind =]
theorem meetsFlightToCoverageDelay_iff (garage ue gnb : EuclideanSpace ℝ (Fin 2))
    (R speed maxDelay : ℝ) :
    MeetsFlightToCoverageDelay garage ue gnb R speed maxDelay ↔
      0 < speed ∧ ∃ w, IsHoverCoveragePoint ue gnb R w ∧
        droneFlightTime garage w speed < maxDelay := Iff.rfl

/-- Midpoint flight-to-coverage bound for general `garage`, `ue`, and `gnb` locations. -/
theorem meetsFlightToCoverageDelay_of_gnb_dist
    {garage ue gnb : EuclideanSpace ℝ (Fin 2)} {R speed maxDelay : ℝ}
    (hspeed : 0 < speed) (hue : manhattanDist ue gnb < 2 * R)
    (hgar : manhattanDist garage ue + manhattanDist garage gnb < 2 * (speed * maxDelay)) :
    MeetsFlightToCoverageDelay garage ue gnb R speed maxDelay := by
  refine ⟨hspeed, (1 / 2 : ℝ) • (ue + gnb), isHoverCoveragePoint_midpoint hue, ?_⟩
  rw [droneFlightTime_apply, div_lt_iff₀ hspeed, mul_comm maxDelay speed]
  have hmid : manhattanDist garage ((1 / 2 : ℝ) • (ue + gnb)) ≤
      (manhattanDist garage ue + manhattanDist garage gnb) / 2 := by
    rw [manhattanDist_apply, manhattanDist_apply, manhattanDist_apply]
    have h0 : garage 0 - ((1 / 2 : ℝ) • (ue + gnb)) 0 =
        (garage 0 - ue 0) / 2 + (garage 0 - gnb 0) / 2 := by
      simp
      ring
    have h1 : garage 1 - ((1 / 2 : ℝ) • (ue + gnb)) 1 =
        (garage 1 - ue 1) / 2 + (garage 1 - gnb 1) / 2 := by
      simp
      ring
    rw [h0, h1]
    have ha0 := abs_add_le ((garage 0 - ue 0) / 2) ((garage 0 - gnb 0) / 2)
    have ha1 := abs_add_le ((garage 1 - ue 1) / 2) ((garage 1 - gnb 1) / 2)
    simp only [abs_div, Nat.abs_ofNat] at ha0 ha1
    linarith
  linarith

/-- When a drone garage is collocated with the serving gNB (`gnb = garage`) and
`manhattanDist garage ue < 2 * R`, a drone dispatched at speed `speed > 0` reaches hover coverage
in time strictly less than `R / speed`, meeting any delay budget `maxDelay ≥ R / speed`. -/
theorem meetsFlightToCoverageDelay_of_garage_dist
    {garage ue : EuclideanSpace ℝ (Fin 2)} {R speed maxDelay : ℝ}
    (hspeed : 0 < speed) (hd : manhattanDist garage ue < 2 * R)
    (hdelay : R / speed ≤ maxDelay) :
    MeetsFlightToCoverageDelay garage ue garage R speed maxDelay := by
  refine meetsFlightToCoverageDelay_of_gnb_dist hspeed ?_ ?_
  · rwa [manhattanDist_symm]
  · have hself : manhattanDist garage garage = 0 := (manhattanDist_eq_zero_iff _ _).mpr rfl
    have hR : R ≤ speed * maxDelay := by rwa [div_le_iff₀ hspeed, mul_comm] at hdelay
    linarith

/-- Recursive multi-hop connectivity predicate for a UAV chain `chain` linking `ue` to `gnb` with
every consecutive Manhattan hop strictly less than `R`. -/
def IsDroneChain (ue gnb : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    List (EuclideanSpace ℝ (Fin 2)) → Prop
  | [] => manhattanDist ue gnb < R
  | d :: rest => manhattanDist ue d < R ∧ IsDroneChain d gnb R rest

@[simp, grind =]
theorem isDroneChain_nil (ue gnb : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    IsDroneChain ue gnb R [] ↔ manhattanDist ue gnb < R := Iff.rfl

@[simp, grind =]
theorem isDroneChain_cons (ue gnb d : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (rest : List (EuclideanSpace ℝ (Fin 2))) :
    IsDroneChain ue gnb R (d :: rest) ↔
      manhattanDist ue d < R ∧ IsDroneChain d gnb R rest := Iff.rfl

/-- A UAV relay chain of at most `k` drones (`chain.length ≤ k`, hence at most `k + 1` wireless
hops) connecting `ue` to `gnb` with per-hop Manhattan range `< R`. -/
def IsBoundedDroneChain (k : ℕ) (ue gnb : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (chain : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  chain.length ≤ k ∧ IsDroneChain ue gnb R chain

/-- Function-level unfolding equation for `IsBoundedDroneChain`. -/
theorem isBoundedDroneChain_def :
    IsBoundedDroneChain = fun k ue gnb R chain ↦
      chain.length ≤ k ∧ IsDroneChain ue gnb R chain := rfl

@[simp, grind =]
theorem isBoundedDroneChain_iff (k : ℕ) (ue gnb : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (chain : List (EuclideanSpace ℝ (Fin 2))) :
    IsBoundedDroneChain k ue gnb R chain ↔
      chain.length ≤ k ∧ IsDroneChain ue gnb R chain := Iff.rfl

/-- Any valid UAV chain `chain` from `ue` to `gnb` at per-hop range `< R` satisfies
`manhattanDist ue gnb < (chain.length + 1) * R`. -/
theorem manhattanDist_lt_of_isDroneChain
    {ue gnb : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {chain : List (EuclideanSpace ℝ (Fin 2))}
    (h : IsDroneChain ue gnb R chain) :
    manhattanDist ue gnb < ((chain.length : ℝ) + 1) * R := by
  induction chain generalizing ue with
  | nil =>
    rw [isDroneChain_nil] at h
    simpa using h
  | cons d rest ih =>
    rw [isDroneChain_cons] at h
    have hrest := ih h.2
    have htri := manhattanDist_triangle ue d gnb
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Any bounded `k`-drone chain from `ue` to `gnb` at per-hop range `< R` satisfies
`manhattanDist ue gnb < (k + 1) * R`. -/
theorem manhattanDist_lt_of_isBoundedDroneChain
    {k : ℕ} {ue gnb : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    {chain : List (EuclideanSpace ℝ (Fin 2))}
    (h : IsBoundedDroneChain k ue gnb R chain) :
    manhattanDist ue gnb < ((k : ℝ) + 1) * R := by
  rw [isBoundedDroneChain_iff] at h
  have hlt := manhattanDist_lt_of_isDroneChain h.2
  have hnonneg := manhattanDist_nonneg ue gnb
  have hlen_pos : (0 : ℝ) < (chain.length : ℝ) + 1 := by positivity
  have hR : 0 < R := by
    by_contra hR_le
    push Not at hR_le
    have hmul : ((chain.length : ℝ) + 1) * R ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlen_pos.le hR_le
    linarith
  have hlen : (chain.length : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h.1 1
  exact hlt.trans_le (mul_le_mul_of_nonneg_right hlen hR.le)

/-- Whenever `manhattanDist ue gnb < (k + 1) * R`, placing `k` equally spaced drones along the
segment from `ue` to `gnb` yields a valid `k`-drone chain of exact length `k`. -/
theorem exists_droneChain_length_eq (k : ℕ) {ue gnb : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hd : manhattanDist ue gnb < ((k : ℝ) + 1) * R) :
    ∃ chain : List (EuclideanSpace ℝ (Fin 2)),
      chain.length = k ∧ IsDroneChain ue gnb R chain := by
  induction k generalizing ue with
  | zero =>
    exact ⟨[], rfl, by simpa using hd⟩
  | succ k ih =>
    have hnonneg := manhattanDist_nonneg ue gnb
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hR : 0 < R := by
      by_contra hR_le
      push Not at hR_le
      have hmul : (((k + 1 : ℕ) : ℝ) + 1) * R ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hR_le
      linarith
    let t : ℝ := 1 / ((k : ℝ) + 2)
    let d : EuclideanSpace ℝ (Fin 2) := ue + t • (gnb - ue)
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < 1 := by
      change 1 / ((k : ℝ) + 2) < 1
      rw [div_lt_one hk2]
      linarith
    have hd_cast : manhattanDist ue gnb < ((k : ℝ) + 2) * R := by
      push_cast at hd
      linarith
    have hfirst : manhattanDist ue d < R := by
      rw [manhattanDist_line_left ue gnb t, abs_of_pos ht_pos]
      change (1 / ((k : ℝ) + 2)) * manhattanDist ue gnb < R
      rw [one_div_mul_eq_div, div_lt_iff₀ hk2]
      linarith
    have hrem : manhattanDist d gnb < ((k : ℝ) + 1) * R := by
      rw [manhattanDist_line_right ue gnb t, abs_of_pos (sub_pos.mpr ht_lt)]
      have h1t : 1 - t = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
        change 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2)
        field_simp
        ring
      rw [h1t, div_mul_eq_mul_div, div_lt_iff₀ hk2]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      nlinarith
    obtain ⟨rest, hlen, hrest⟩ := ih hrem
    exact ⟨d :: rest, by simp [hlen], ⟨hfirst, hrest⟩⟩

/-- Existence of a bounded `k`-drone chain between `ue` and `gnb` at per-hop Manhattan range `< R`
is equivalent to `manhattanDist ue gnb < (k + 1) * R`. -/
theorem exists_boundedDroneChain_iff (k : ℕ) (ue gnb : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (∃ chain, IsBoundedDroneChain k ue gnb R chain) ↔
      manhattanDist ue gnb < ((k : ℝ) + 1) * R := by
  refine ⟨fun ⟨_, hc⟩ ↦ manhattanDist_lt_of_isBoundedDroneChain hc, fun hd ↦ ?_⟩
  obtain ⟨chain, hlen, hc⟩ := exists_droneChain_length_eq k hd
  exact ⟨chain, hlen.le, hc⟩

end FlightAndChains

/-! ### 2. Planar quadrants and the covering transfer property -/

section Quadrants

/-- Enumeration of the four planar quadrants around a reference relay. -/
inductive Quadrant : Type
  | q1 : Quadrant
  | q2 : Quadrant
  | q3 : Quadrant
  | q4 : Quadrant
  deriving DecidableEq, Repr

/-- Finite enumeration of the four planar quadrants. -/
instance instFintypeQuadrant : Fintype Quadrant where
  elems := {.q1, .q2, .q3, .q4}
  complete q := by cases q <;> simp

/-- Cardinality of `Quadrant` is `4`. -/
@[simp]
theorem card_quadrant : Fintype.card Quadrant = 4 := rfl

/-- Membership of `X` in the `q`-th closed diagonal $\ell_1$-cone quadrant centered at `A`. -/
def inDiagQuadrant (A X : EuclideanSpace ℝ (Fin 2)) (q : Quadrant) : Prop :=
  match q with
  | .q1 => |X 1 - A 1| ≤ X 0 - A 0
  | .q2 => |X 0 - A 0| ≤ X 1 - A 1
  | .q3 => |X 1 - A 1| ≤ A 0 - X 0
  | .q4 => |X 0 - A 0| ≤ A 1 - X 1

/-- Function-level unfolding equation for `inDiagQuadrant`. -/
theorem inDiagQuadrant_def :
    inDiagQuadrant = fun A X q ↦
      match q with
      | .q1 => |X 1 - A 1| ≤ X 0 - A 0
      | .q2 => |X 0 - A 0| ≤ X 1 - A 1
      | .q3 => |X 1 - A 1| ≤ A 0 - X 0
      | .q4 => |X 0 - A 0| ≤ A 1 - X 1 := rfl

@[simp, grind =]
theorem inDiagQuadrant_q1 (A X : EuclideanSpace ℝ (Fin 2)) :
    inDiagQuadrant A X .q1 ↔ |X 1 - A 1| ≤ X 0 - A 0 := Iff.rfl

@[simp, grind =]
theorem inDiagQuadrant_q2 (A X : EuclideanSpace ℝ (Fin 2)) :
    inDiagQuadrant A X .q2 ↔ |X 0 - A 0| ≤ X 1 - A 1 := Iff.rfl

@[simp, grind =]
theorem inDiagQuadrant_q3 (A X : EuclideanSpace ℝ (Fin 2)) :
    inDiagQuadrant A X .q3 ↔ |X 1 - A 1| ≤ A 0 - X 0 := Iff.rfl

@[simp, grind =]
theorem inDiagQuadrant_q4 (A X : EuclideanSpace ℝ (Fin 2)) :
    inDiagQuadrant A X .q4 ↔ |X 0 - A 0| ≤ A 1 - X 1 := Iff.rfl

/-- The four closed diagonal $\ell_1$-cone quadrants cover all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_inDiagQuadrant (A X : EuclideanSpace ℝ (Fin 2)) :
    ∃ q : Quadrant, inDiagQuadrant A X q := by
  rcases le_total |X 0 - A 0| |X 1 - A 1| with h | h
  · rcases le_total (A 1) (X 1) with h1 | h1
    · refine ⟨.q2, ?_⟩
      rw [inDiagQuadrant_q2]
      rwa [abs_of_nonneg (sub_nonneg.mpr h1)] at h
    · refine ⟨.q4, ?_⟩
      rw [inDiagQuadrant_q4]
      rwa [abs_sub_comm (X 1) (A 1), abs_of_nonneg (sub_nonneg.mpr h1)] at h
  · rcases le_total (A 0) (X 0) with h0 | h0
    · refine ⟨.q1, ?_⟩
      rw [inDiagQuadrant_q1]
      rwa [abs_of_nonneg (sub_nonneg.mpr h0)] at h
    · refine ⟨.q3, ?_⟩
      rw [inDiagQuadrant_q3]
      rwa [abs_sub_comm (X 0) (A 0), abs_of_nonneg (sub_nonneg.mpr h0)] at h

private lemma diag_cone_bound {b₀ b₁ x₀ x₁ : ℝ} (hb : |b₁| ≤ b₀) (hx : |x₁| ≤ x₀) :
    |b₀ - x₀| + |b₁ - x₁| ≤ max (b₀ + |b₁|) (x₀ + |x₁|) := by
  have htri : |b₁ - x₁| ≤ |b₁| + |x₁| := by
    simpa [sub_eq_add_neg] using abs_add_le b₁ (-x₁)
  rcases le_total x₀ b₀ with hle | hle
  · have h0 : |b₀ - x₀| = b₀ - x₀ := abs_of_nonneg (sub_nonneg.mpr hle)
    exact le_max_of_le_left (by linarith)
  · have h0 : |b₀ - x₀| = x₀ - b₀ := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    exact le_max_of_le_right (by linarith)

/-- Quantitative Manhattan covering transfer in diagonal $\ell_1$-cone quadrants: if `B` and `X`
lie in the same diagonal quadrant of `A`, then
`manhattanDist B X ≤ max (manhattanDist A B) (manhattanDist A X)`. -/
theorem manhattanDist_le_max_of_inDiagQuadrant
    {A B X : EuclideanSpace ℝ (Fin 2)} {q : Quadrant}
    (hB : inDiagQuadrant A B q) (hX : inDiagQuadrant A X q) :
    manhattanDist B X ≤ max (manhattanDist A B) (manhattanDist A X) := by
  rw [manhattanDist_apply, manhattanDist_apply, manhattanDist_apply]
  cases q with
  | q1 =>
    rw [inDiagQuadrant_q1] at hB hX
    have hb0 : |A 0 - B 0| = B 0 - A 0 := by
      rw [abs_sub_comm]
      exact abs_of_nonneg ((abs_nonneg _).trans hB)
    have hx0 : |A 0 - X 0| = X 0 - A 0 := by
      rw [abs_sub_comm]
      exact abs_of_nonneg ((abs_nonneg _).trans hX)
    have h := diag_cone_bound hB hX
    have heq0 : (B 0 - A 0) - (X 0 - A 0) = B 0 - X 0 := by ring
    have heq1 : (B 1 - A 1) - (X 1 - A 1) = B 1 - X 1 := by ring
    rw [heq0, heq1, abs_sub_comm (B 1) (A 1), abs_sub_comm (X 1) (A 1)] at h
    rwa [hb0, hx0]
  | q2 =>
    rw [inDiagQuadrant_q2] at hB hX
    have hb1 : |A 1 - B 1| = B 1 - A 1 := by
      rw [abs_sub_comm]
      exact abs_of_nonneg ((abs_nonneg _).trans hB)
    have hx1 : |A 1 - X 1| = X 1 - A 1 := by
      rw [abs_sub_comm]
      exact abs_of_nonneg ((abs_nonneg _).trans hX)
    have h := diag_cone_bound hB hX
    have heq1 : (B 1 - A 1) - (X 1 - A 1) = B 1 - X 1 := by ring
    have heq0 : (B 0 - A 0) - (X 0 - A 0) = B 0 - X 0 := by ring
    rw [heq1, heq0, abs_sub_comm (B 0) (A 0), abs_sub_comm (X 0) (A 0)] at h
    rw [hb1, hx1, add_comm |B 0 - X 0|, add_comm |A 0 - B 0|, add_comm |A 0 - X 0|]
    exact h
  | q3 =>
    rw [inDiagQuadrant_q3] at hB hX
    have hb0 : |A 0 - B 0| = A 0 - B 0 := abs_of_nonneg ((abs_nonneg _).trans hB)
    have hx0 : |A 0 - X 0| = A 0 - X 0 := abs_of_nonneg ((abs_nonneg _).trans hX)
    have h := diag_cone_bound hB hX
    have heq0 : (A 0 - B 0) - (A 0 - X 0) = X 0 - B 0 := by ring
    have heq1 : (B 1 - A 1) - (X 1 - A 1) = B 1 - X 1 := by ring
    rw [heq0, heq1, abs_sub_comm (X 0) (B 0),
      abs_sub_comm (B 1) (A 1), abs_sub_comm (X 1) (A 1)] at h
    rwa [hb0, hx0]
  | q4 =>
    rw [inDiagQuadrant_q4] at hB hX
    have hb1 : |A 1 - B 1| = A 1 - B 1 := abs_of_nonneg ((abs_nonneg _).trans hB)
    have hx1 : |A 1 - X 1| = A 1 - X 1 := abs_of_nonneg ((abs_nonneg _).trans hX)
    have h := diag_cone_bound hB hX
    have heq1 : (A 1 - B 1) - (A 1 - X 1) = X 1 - B 1 := by ring
    have heq0 : (B 0 - A 0) - (X 0 - A 0) = B 0 - X 0 := by ring
    rw [heq1, heq0, abs_sub_comm (X 1) (B 1),
      abs_sub_comm (B 0) (A 0), abs_sub_comm (X 0) (A 0)] at h
    rw [hb1, hx1, add_comm |B 0 - X 0|, add_comm |A 0 - B 0|, add_comm |A 0 - X 0|]
    exact h

/-- Manhattan covering transfer property in diagonal $\ell_1$-cone quadrants: if `B` and `X` lie
in the same diagonal quadrant of `A` and both have Manhattan distance `< R` from `A`, then
`manhattanDist B X < R`. -/
theorem manhattanDist_lt_of_inDiagQuadrant
    {A B X : EuclideanSpace ℝ (Fin 2)} {q : Quadrant} {R : ℝ}
    (hB : inDiagQuadrant A B q) (hX : inDiagQuadrant A X q)
    (hdB : manhattanDist A B < R) (hdX : manhattanDist A X < R) :
    manhattanDist B X < R :=
  (manhattanDist_le_max_of_inDiagQuadrant hB hX).trans_lt (max_lt hdB hdX)

/-- Membership of `X` in the `q`-th closed axis-aligned Cartesian quadrant centered at `A`. -/
def inAxisQuadrant (A X : EuclideanSpace ℝ (Fin 2)) (q : Quadrant) : Prop :=
  match q with
  | .q1 => 0 ≤ X 0 - A 0 ∧ 0 ≤ X 1 - A 1
  | .q2 => X 0 - A 0 ≤ 0 ∧ 0 ≤ X 1 - A 1
  | .q3 => X 0 - A 0 ≤ 0 ∧ X 1 - A 1 ≤ 0
  | .q4 => 0 ≤ X 0 - A 0 ∧ X 1 - A 1 ≤ 0

/-- Function-level unfolding equation for `inAxisQuadrant`. -/
theorem inAxisQuadrant_def :
    inAxisQuadrant = fun A X q ↦
      match q with
      | .q1 => 0 ≤ X 0 - A 0 ∧ 0 ≤ X 1 - A 1
      | .q2 => X 0 - A 0 ≤ 0 ∧ 0 ≤ X 1 - A 1
      | .q3 => X 0 - A 0 ≤ 0 ∧ X 1 - A 1 ≤ 0
      | .q4 => 0 ≤ X 0 - A 0 ∧ X 1 - A 1 ≤ 0 := rfl

@[simp, grind =]
theorem inAxisQuadrant_q1 (A X : EuclideanSpace ℝ (Fin 2)) :
    inAxisQuadrant A X .q1 ↔ 0 ≤ X 0 - A 0 ∧ 0 ≤ X 1 - A 1 := Iff.rfl

@[simp, grind =]
theorem inAxisQuadrant_q2 (A X : EuclideanSpace ℝ (Fin 2)) :
    inAxisQuadrant A X .q2 ↔ X 0 - A 0 ≤ 0 ∧ 0 ≤ X 1 - A 1 := Iff.rfl

@[simp, grind =]
theorem inAxisQuadrant_q3 (A X : EuclideanSpace ℝ (Fin 2)) :
    inAxisQuadrant A X .q3 ↔ X 0 - A 0 ≤ 0 ∧ X 1 - A 1 ≤ 0 := Iff.rfl

@[simp, grind =]
theorem inAxisQuadrant_q4 (A X : EuclideanSpace ℝ (Fin 2)) :
    inAxisQuadrant A X .q4 ↔ 0 ≤ X 0 - A 0 ∧ X 1 - A 1 ≤ 0 := Iff.rfl

/-- The four closed axis-aligned Cartesian quadrants cover all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_inAxisQuadrant (A X : EuclideanSpace ℝ (Fin 2)) :
    ∃ q : Quadrant, inAxisQuadrant A X q := by
  rcases le_total 0 (X 0 - A 0) with h0 | h0 <;> rcases le_total 0 (X 1 - A 1) with h1 | h1
  · exact ⟨.q1, h0, h1⟩
  · exact ⟨.q4, h0, h1⟩
  · exact ⟨.q2, h0, h1⟩
  · exact ⟨.q3, h0, h1⟩

private lemma abs_sub_le_max_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u - v| ≤ max |u| |v| := by
  rw [abs_of_nonneg hu, abs_of_nonneg hv]
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_max_of_le_left (by linarith)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_max_of_le_right (by linarith)

private lemma abs_sub_le_max_of_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |u - v| ≤ max |u| |v| := by
  have h := abs_sub_le_max_of_nonneg (neg_nonneg.mpr hu) (neg_nonneg.mpr hv)
  have heq : -u - -v = -(u - v) := by ring
  rw [heq, abs_neg, abs_neg, abs_neg] at h
  exact h

private lemma axis_coord_bound {A B X : EuclideanSpace ℝ (Fin 2)} {q : Quadrant}
    (hB : inAxisQuadrant A B q) (hX : inAxisQuadrant A X q) :
    |B 0 - X 0| ≤ max |A 0 - B 0| |A 0 - X 0| ∧
      |B 1 - X 1| ≤ max |A 1 - B 1| |A 1 - X 1| := by
  have heq0 : B 0 - X 0 = (B 0 - A 0) - (X 0 - A 0) := by ring
  have heq1 : B 1 - X 1 = (B 1 - A 1) - (X 1 - A 1) := by ring
  rw [heq0, heq1, abs_sub_comm (A 0) (B 0), abs_sub_comm (A 0) (X 0),
    abs_sub_comm (A 1) (B 1), abs_sub_comm (A 1) (X 1)]
  cases q with
  | q1 =>
    exact ⟨abs_sub_le_max_of_nonneg hB.1 hX.1, abs_sub_le_max_of_nonneg hB.2 hX.2⟩
  | q2 =>
    exact ⟨abs_sub_le_max_of_nonpos hB.1 hX.1, abs_sub_le_max_of_nonneg hB.2 hX.2⟩
  | q3 =>
    exact ⟨abs_sub_le_max_of_nonpos hB.1 hX.1, abs_sub_le_max_of_nonpos hB.2 hX.2⟩
  | q4 =>
    exact ⟨abs_sub_le_max_of_nonneg hB.1 hX.1, abs_sub_le_max_of_nonpos hB.2 hX.2⟩

/-- Quantitative Chebyshev covering transfer in axis-aligned Cartesian quadrants: if `B` and `X`
lie in the same axis-aligned quadrant of `A`, then
`chebyshevDist B X ≤ max (chebyshevDist A B) (chebyshevDist A X)`. -/
theorem chebyshevDist_le_max_of_inAxisQuadrant
    {A B X : EuclideanSpace ℝ (Fin 2)} {q : Quadrant}
    (hB : inAxisQuadrant A B q) (hX : inAxisQuadrant A X q) :
    chebyshevDist B X ≤ max (chebyshevDist A B) (chebyshevDist A X) := by
  obtain ⟨h0, h1⟩ := axis_coord_bound hB hX
  rw [chebyshevDist_apply, chebyshevDist_apply, chebyshevDist_apply]
  refine max_le ?_ ?_
  · exact h0.trans (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact h1.trans (max_le_max (le_max_right _ _) (le_max_right _ _))

/-- Chebyshev covering transfer property in axis-aligned Cartesian quadrants: if `B` and `X` lie
in the same axis-aligned quadrant of `A` and both have Chebyshev distance `< R` from `A`, then
`chebyshevDist B X < R`. -/
theorem chebyshevDist_lt_of_inAxisQuadrant
    {A B X : EuclideanSpace ℝ (Fin 2)} {q : Quadrant} {R : ℝ}
    (hB : inAxisQuadrant A B q) (hX : inAxisQuadrant A X q)
    (hdB : chebyshevDist A B < R) (hdX : chebyshevDist A X < R) :
    chebyshevDist B X < R :=
  (chebyshevDist_le_max_of_inAxisQuadrant hB hX).trans_lt (max_lt hdB hdX)

/-- Manhattan distance in the plane is at most twice Chebyshev distance. -/
theorem manhattanDist_le_two_mul_chebyshevDist (x y : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist x y ≤ 2 * chebyshevDist x y := by
  rw [manhattanDist_apply, chebyshevDist_apply]
  linarith [le_max_left |x 0 - y 0| |x 1 - y 1|, le_max_right |x 0 - y 0| |x 1 - y 1|]

/-- Sharp Manhattan transfer bound `< 2 * R` in axis-aligned Cartesian quadrants: if `B` and `X`
lie in the same axis-aligned quadrant of `A` with `manhattanDist A B < R` and
`manhattanDist A X < R`, then `manhattanDist B X < 2 * R`. -/
theorem manhattanDist_lt_two_mul_of_inAxisQuadrant
    {A B X : EuclideanSpace ℝ (Fin 2)} {q : Quadrant} {R : ℝ}
    (hB : inAxisQuadrant A B q) (hX : inAxisQuadrant A X q)
    (hdB : manhattanDist A B < R) (hdX : manhattanDist A X < R) :
    manhattanDist B X < 2 * R := by
  have hcB : chebyshevDist A B < R := (chebyshevDist_le_manhattanDist A B).trans_lt hdB
  have hcX : chebyshevDist A X < R := (chebyshevDist_le_manhattanDist A X).trans_lt hdX
  have hcBX : chebyshevDist B X < R := chebyshevDist_lt_of_inAxisQuadrant hB hX hcB hcX
  linarith [manhattanDist_le_two_mul_chebyshevDist B X]

end Quadrants

/-! ### 3. Sequential garage elimination algorithm and relay dominance -/

section GarageElimination

/-- Relay `A l` at index `l` is eliminated by the sequential garage selection heuristic when every
quadrant around `A l` contains an earlier covering relay `A j` (`j < l`) within `distFn`-distance
strictly less than `R`. -/
def IsEliminatedGarage {ι : Type*} [LT ι]
    (inQuad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Quadrant → Prop)
    (distFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (A : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) (l : ι) : Prop :=
  ∀ q : Quadrant, ∃ j < l, inQuad (A l) (A j) q ∧ distFn (A l) (A j) < R

/-- Function-level unfolding equation for `IsEliminatedGarage`. -/
theorem isEliminatedGarage_def {ι : Type*} [LT ι] :
    IsEliminatedGarage (ι := ι) = fun inQuad distFn A R l ↦
      ∀ q : Quadrant, ∃ j < l, inQuad (A l) (A j) q ∧ distFn (A l) (A j) < R := rfl

@[simp, grind =]
theorem isEliminatedGarage_iff {ι : Type*} [LT ι]
    (inQuad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Quadrant → Prop)
    (distFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (A : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) (l : ι) :
    IsEliminatedGarage inQuad distFn A R l ↔
      ∀ q : Quadrant, ∃ j < l, inQuad (A l) (A j) q ∧ distFn (A l) (A j) < R := Iff.rfl

/-- Relay `A l` at index `l` remains an active drone garage if it is not eliminated. -/
def IsRemainingGarage {ι : Type*} [LT ι]
    (inQuad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Quadrant → Prop)
    (distFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (A : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) (l : ι) : Prop :=
  ¬ IsEliminatedGarage inQuad distFn A R l

/-- Function-level unfolding equation for `IsRemainingGarage`. -/
theorem isRemainingGarage_def {ι : Type*} [LT ι] :
    IsRemainingGarage (ι := ι) = fun inQuad distFn A R l ↦
      ¬ IsEliminatedGarage inQuad distFn A R l := rfl

@[simp, grind =]
theorem isRemainingGarage_iff {ι : Type*} [LT ι]
    (inQuad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Quadrant → Prop)
    (distFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (A : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) (l : ι) :
    IsRemainingGarage inQuad distFn A R l ↔
      ¬ IsEliminatedGarage inQuad distFn A R l := Iff.rfl

/-- General minimum-index descent theorem for sequential garage elimination: for any symmetric
distance `distFn` and quadrant family `inQuad` covering the plane and satisfying the `< R`
covering transfer property, every point `X` within `distFn`-distance `< R` of at least one relay
`A i` is also within `distFn`-distance `< R` of at least one remaining (non-eliminated) garage. -/
theorem exists_remainingGarage_of_covering_transfer {ι : Type*} [LT ι] [WellFoundedLT ι]
    {inQuad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Quadrant → Prop}
    {distFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {A : ι → EuclideanSpace ℝ (Fin 2)} {R : ℝ} {X : EuclideanSpace ℝ (Fin 2)}
    (hSymm : ∀ x y, distFn x y = distFn y x)
    (hQuad : ∀ P Y, ∃ q, inQuad P Y q)
    (hTrans : ∀ P B Y q, inQuad P B q → inQuad P Y q → distFn P B < R → distFn P Y < R →
      distFn B Y < R)
    (hCov : ∃ i : ι, distFn X (A i) < R) :
    ∃ g : ι, IsRemainingGarage inQuad distFn A R g ∧ distFn X (A g) < R := by
  let S : Set ι := {i : ι | distFn X (A i) < R}
  have hS : S.Nonempty := hCov
  let g : ι := WellFounded.min wellFounded_lt S hS
  have hgS : g ∈ S := WellFounded.min_mem wellFounded_lt S hS
  refine ⟨g, ?_, hgS⟩
  rw [isRemainingGarage_iff]
  intro hElim
  obtain ⟨q, hXq⟩ := hQuad (A g) X
  obtain ⟨j, hjg, hjq, hdist_gj⟩ := hElim q
  have hdist_gX : distFn (A g) X < R := by rwa [hSymm]
  have hdist_jX : distFn (A j) X < R := hTrans (A g) (A j) X q hjq hXq hdist_gj hdist_gX
  have hjS : j ∈ S := by
    change distFn X (A j) < R
    rwa [hSymm]
  exact WellFounded.not_lt_min wellFounded_lt S hjS hjg

/-- Sequential garage elimination dominance for Manhattan distance and diagonal $\ell_1$-cone
quadrants: every mobile point `X` at Manhattan distance `< R` from at least one relay `A i` is at
Manhattan distance `< R` from at least one non-eliminated garage `A g`. -/
theorem exists_remainingGarage_manhattan_diag {ι : Type*} [LT ι] [WellFoundedLT ι]
    (A : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) (X : EuclideanSpace ℝ (Fin 2))
    (hCov : ∃ i : ι, manhattanDist X (A i) < R) :
    ∃ g : ι, IsRemainingGarage inDiagQuadrant manhattanDist A R g ∧
      manhattanDist X (A g) < R :=
  exists_remainingGarage_of_covering_transfer manhattanDist_symm exists_inDiagQuadrant
    (fun _ _ _ _ hB hX hdB hdX ↦ manhattanDist_lt_of_inDiagQuadrant hB hX hdB hdX) hCov

/-- Sequential garage elimination dominance for Chebyshev distance and axis-aligned Cartesian
quadrants: every mobile point `X` at Chebyshev distance `< R` from at least one relay `A i` is at
Chebyshev distance `< R` from at least one non-eliminated garage `A g`. -/
theorem exists_remainingGarage_chebyshev_axis {ι : Type*} [LT ι] [WellFoundedLT ι]
    (A : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) (X : EuclideanSpace ℝ (Fin 2))
    (hCov : ∃ i : ι, chebyshevDist X (A i) < R) :
    ∃ g : ι, IsRemainingGarage inAxisQuadrant chebyshevDist A R g ∧
      chebyshevDist X (A g) < R :=
  exists_remainingGarage_of_covering_transfer chebyshevDist_symm exists_inAxisQuadrant
    (fun _ _ _ _ hB hX hdB hdX ↦ chebyshevDist_lt_of_inAxisQuadrant hB hX hdB hdX) hCov

/-- Half-radius sequential garage elimination dominance for Manhattan distance and axis-aligned
Cartesian quadrants: when elimination uses radius `R / 2`, every mobile point `X` within
Manhattan distance `< R / 2` of some relay `A i` lies within Manhattan distance `< R` of at least
one non-eliminated garage `A g`. -/
theorem exists_remainingGarage_manhattan_axis_half {ι : Type*} [LT ι] [WellFoundedLT ι]
    (A : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) (X : EuclideanSpace ℝ (Fin 2))
    (hCov : ∃ i : ι, manhattanDist X (A i) < R / 2) :
    ∃ g : ι, IsRemainingGarage inAxisQuadrant manhattanDist A (R / 2) g ∧
      manhattanDist X (A g) < R := by
  obtain ⟨i₀, hi₀⟩ := hCov
  have hcCov : ∃ i : ι, chebyshevDist X (A i) < R / 2 :=
    ⟨i₀, (chebyshevDist_le_manhattanDist X (A i₀)).trans_lt hi₀⟩
  obtain ⟨g, hgRem, hgDist⟩ := exists_remainingGarage_chebyshev_axis A (R / 2) X hcCov
  refine ⟨g, ?_, ?_⟩
  · rw [isRemainingGarage_iff] at hgRem ⊢
    intro hElim
    refine hgRem fun q ↦ ?_
    obtain ⟨j, hjg, hjq, hmj⟩ := hElim q
    exact ⟨j, hjg, hjq, (chebyshevDist_le_manhattanDist (A g) (A j)).trans_lt hmj⟩
  · linarith [manhattanDist_le_two_mul_chebyshevDist X (A g)]

/-- When the elimination coverage radius satisfies `R ≤ 0` and `distFn` is nonnegative, no relay
can be eliminated: every relay `l` remains an active drone garage. -/
theorem isRemainingGarage_of_nonpos {ι : Type*} [LT ι]
    (inQuad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Quadrant → Prop)
    {distFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hNonneg : ∀ x y, 0 ≤ distFn x y)
    (A : ι → EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : R ≤ 0) (l : ι) :
    IsRemainingGarage inQuad distFn A R l := by
  rw [isRemainingGarage_iff, isEliminatedGarage_iff]
  intro hElim
  obtain ⟨j, _, _, hlt⟩ := hElim .q1
  linarith [hNonneg (A l) (A j)]

/-- The minimum-index relay `⊥` is never eliminated, regardless of the quadrant predicate,
distance function, or radius `R`. -/
theorem isRemainingGarage_bot {ι : Type*} [Preorder ι] [OrderBot ι]
    (inQuad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Quadrant → Prop)
    (distFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (A : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    IsRemainingGarage inQuad distFn A R ⊥ := by
  rw [isRemainingGarage_iff, isEliminatedGarage_iff]
  intro hElim
  obtain ⟨j, hj, _⟩ := hElim .q1
  exact not_lt_bot hj

end GarageElimination

end Papers.arxiv_2102_03040
