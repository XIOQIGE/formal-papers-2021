module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Slawomir Stanczak, "Robust Cell-Load Learning with a Small Sample Set", arXiv:2103.11467
   (v1), https://arxiv.org/abs/2103.11467. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Robust Cell-Load Learning with a Small Sample Set

Core mathematical definitions, function classes (`IsMonotoneOnSet`, `IsVecLipschitzOnSet`,
`IsLIMF`), equicontinuity predicates, the OFDMA nonlinear load-coupling network model, and the
feasible rate region and cell-load set from Awan, Cavalcante, and Stanczak (`arXiv:2103.11467v1`).

## Main declarations

- `Papers.arxiv_2103_11467.posPartVec`, `posPartVec_def`, `posPartVec_apply`,
  `posPartVec_nonneg`, `posPartVec_eq_self_iff`.
- `Papers.arxiv_2103_11467.euclideanNorm`, `euclideanNorm_def`, `euclideanNorm_nonneg`,
  `euclideanNorm_eq_zero`.
- `Papers.arxiv_2103_11467.IsBoundedSet`, `IsSeqClosedSet`, `IsSeqCompactSet`.
- `Papers.arxiv_2103_11467.IsMonotoneOnSet`, `IsVecLipschitzOnSet`, `IsLIMF`,
  `IsEquicontinuousAtOn`, `IsUniformlyEquicontinuousOn`.
- `Papers.arxiv_2103_11467.LoadCouplingNetwork`, `LoadCouplingNetwork.sinr`,
  `LoadCouplingNetwork.loadMap`, `LoadCouplingNetwork.interferenceMap`,
  `LoadCouplingNetwork.feasibleRateRegion`, `LoadCouplingNetwork.feasibleLoadSet`,
  `Papers.arxiv_2103_11467.LoadCouplingNetwork.solvableRateRegion`.

## Source correspondence

Corresponds to `daniyal_jrnl_signal_processing_oct.tex`:
- Section II:
  - `\label{def:boundedness_closedness_compactness}`: `IsBoundedSet`, `IsSeqClosedSet`,
    `IsSeqCompactSet`.
  - `\label{def:mf}`: `IsMonotoneOnSet`.
  - `\label{def:lf}`: `IsVecLipschitzOnSet`.
  - `\label{def:lmf}`: `IsLIMF`.
  - `\label{def:equicontinuity}`: `IsEquicontinuousAtOn`, `IsUniformlyEquicontinuousOn`.
- Section III:
  - Eq.: `LoadCouplingNetwork.sinr`.
  - Eq.,: `LoadCouplingNetwork.loadMap`,
    `LoadCouplingNetwork.interferenceMap`.
- Section IV:
  - `\label{defn:feasible_region_fixed_points}`: `LoadCouplingNetwork.feasibleRateRegion`,
    `LoadCouplingNetwork.feasibleLoadSet`.
- Section V:
  - Solvable rate domain `\widetilde{\mathcal{R}}`: `LoadCouplingNetwork.solvableRateRegion`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2103_11467

/-! ### Componentwise Positive Part and Euclidean Norm -/

/-- Componentwise positive part `(x)_+ = max(x, 0)` on `Fin N → ℝ`. -/
def posPartVec {N : ℕ} (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  max (x j) 0

/-- Definitional expansion of `posPartVec`. -/
theorem posPartVec_def {N : ℕ} (x : Fin N → ℝ) :
    posPartVec x = fun j ↦ max (x j) 0 := by
  rfl

/-- Pointwise evaluation of `posPartVec`. -/
@[simp, grind =]
theorem posPartVec_apply {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    posPartVec x j = max (x j) 0 := by
  rfl

/-- Every coordinate of `posPartVec x` is nonnegative. -/
theorem posPartVec_nonneg {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    0 ≤ posPartVec x j :=
  le_max_right _ _

/-- `posPartVec x = x` holds if and only if every coordinate of `x` is nonnegative. -/
@[simp]
theorem posPartVec_eq_self_iff {N : ℕ} {x : Fin N → ℝ} :
    posPartVec x = x ↔ ∀ j, 0 ≤ x j := by
  constructor
  · intro h j
    have hj := congr_fun h j
    rw [posPartVec_apply, max_eq_left_iff] at hj
    exact hj
  · intro hx
    ext j
    exact max_eq_left (hx j)

/-- Euclidean `ℓ₂` norm on `Fin N → ℝ`, defined via the canonical isomorphism to
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def euclideanNorm {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ‖(WithLp.equiv 2 (Fin N → ℝ)).symm x‖

/-- Definitional expansion of `euclideanNorm`. -/
theorem euclideanNorm_def {N : ℕ} (x : Fin N → ℝ) :
    euclideanNorm x = ‖(WithLp.equiv 2 (Fin N → ℝ)).symm x‖ := by
  rfl

/-- Nonnegativity of `euclideanNorm`. -/
theorem euclideanNorm_nonneg {N : ℕ} (x : Fin N → ℝ) :
    0 ≤ euclideanNorm x :=
  norm_nonneg _

/-- `euclideanNorm x = 0` if and only if `x = 0`. -/
@[simp]
theorem euclideanNorm_eq_zero {N : ℕ} {x : Fin N → ℝ} :
    euclideanNorm x = 0 ↔ x = 0 := by
  rw [euclideanNorm_def, norm_eq_zero]
  constructor
  · intro h
    exact congr_arg (WithLp.equiv 2 (Fin N → ℝ)) h
  · intro h
    subst h
    rfl

/-- Explicit sum-of-squares formula for `euclideanNorm x ^ 2`. -/
theorem euclideanNorm_sq {N : ℕ} (x : Fin N → ℝ) :
    euclideanNorm x ^ 2 = ∑ j : Fin N, x j ^ 2 := by
  rw [euclideanNorm_def, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- `euclideanNorm (posPartVec x) ≤ euclideanNorm x` for every `x : Fin N → ℝ`. -/
theorem euclideanNorm_posPartVec_le {N : ℕ} (x : Fin N → ℝ) :
    euclideanNorm (posPartVec x) ≤ euclideanNorm x := by
  have hsq : euclideanNorm (posPartVec x) ^ 2 ≤ euclideanNorm x ^ 2 := by
    rw [euclideanNorm_sq, euclideanNorm_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [posPartVec_apply]
    rcases le_total 0 (x j) with hj | hj
    · rw [max_eq_left hj]
    · rw [max_eq_right hj, zero_pow two_ne_zero]
      exact sq_nonneg (x j)
  nlinarith [euclideanNorm_nonneg (posPartVec x), euclideanNorm_nonneg x]

/-- Strict inequality `euclideanNorm (posPartVec x) < euclideanNorm x` whenever at least one
coordinate of `x` is strictly negative. -/
theorem euclideanNorm_posPartVec_lt {N : ℕ} {x : Fin N → ℝ} (hx : ∃ j, x j < 0) :
    euclideanNorm (posPartVec x) < euclideanNorm x := by
  obtain ⟨j₀, hj₀⟩ := hx
  have hsq : euclideanNorm (posPartVec x) ^ 2 < euclideanNorm x ^ 2 := by
    rw [euclideanNorm_sq, euclideanNorm_sq]
    refine Finset.sum_lt_sum ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · intro j _
      rw [posPartVec_apply]
      rcases le_total 0 (x j) with hj | hj
      · rw [max_eq_left hj]
      · rw [max_eq_right hj, zero_pow two_ne_zero]
        exact sq_nonneg (x j)
    · rw [posPartVec_apply, max_eq_right hj₀.le]
      nlinarith
  nlinarith [euclideanNorm_nonneg (posPartVec x), euclideanNorm_nonneg x]

/-! ### Boundedness, Sequential Closedness, and Sequential Compactness -/

/-- Boundedness of a subset `K` of a normed space `S` via a uniform nonnegative norm bound. -/
def IsBoundedSet {S : Type*} [NormedAddCommGroup S] (K : Set S) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ‖x‖ ≤ L

/-- Definitional expansion of `IsBoundedSet`. -/
theorem isBoundedSet_def {S : Type*} [NormedAddCommGroup S] (K : Set S) :
    IsBoundedSet K = ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ‖x‖ ≤ L := by
  rfl

/-- Sequential closedness of a subset `K` of a topological space `S`. -/
def IsSeqClosedSet {S : Type*} [TopologicalSpace S] (K : Set S) : Prop :=
  ∀ u : ℕ → S, (∀ n, u n ∈ K) → ∀ l : S, Tendsto u atTop (𝓝 l) → l ∈ K

/-- Definitional expansion of `IsSeqClosedSet`. -/
theorem isSeqClosedSet_def {S : Type*} [TopologicalSpace S] (K : Set S) :
    IsSeqClosedSet K =
      ∀ u : ℕ → S, (∀ n, u n ∈ K) → ∀ l : S, Tendsto u atTop (𝓝 l) → l ∈ K := by
  rfl

/-- Sequential compactness of a subset `K` of a topological space `S`. -/
def IsSeqCompactSet {S : Type*} [TopologicalSpace S] (K : Set S) : Prop :=
  ∀ u : ℕ → S, (∀ n, u n ∈ K) → ∃ l ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 l)

/-- Definitional expansion of `IsSeqCompactSet`. -/
theorem isSeqCompactSet_def {S : Type*} [TopologicalSpace S] (K : Set S) :
    IsSeqCompactSet K =
      ∀ u : ℕ → S, (∀ n, u n ∈ K) →
        ∃ l ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 l) := by
  rfl

/-! ### Monotonic, L-Lipschitz, LIMF, and Equicontinuous Function Classes -/

/-- Componentwise monotonicity of `f : (Fin N → ℝ) → (Fin M → ℝ)` on `X`. -/
def IsMonotoneOnSet {N M : ℕ} (X : Set (Fin N → ℝ)) (f : (Fin N → ℝ) → (Fin M → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≤ y → f x ≤ f y

/-- Definitional expansion of `IsMonotoneOnSet`. -/
theorem isMonotoneOnSet_def {N M : ℕ} (X : Set (Fin N → ℝ)) (f : (Fin N → ℝ) → (Fin M → ℝ)) :
    IsMonotoneOnSet X f = ∀ x ∈ X, ∀ y ∈ X, x ≤ y → f x ≤ f y := by
  rfl

/-- Componentwise `L`-Lipschitz continuity of `f` on `X` with respect to the Euclidean norm
on `Fin N → ℝ`. -/
def IsVecLipschitzOnSet {N M : ℕ} (X : Set (Fin N → ℝ)) (L : Fin M → ℝ)
    (f : (Fin N → ℝ) → (Fin M → ℝ)) : Prop :=
  (∀ i, 0 ≤ L i) ∧
    ∀ i : Fin M, ∀ x ∈ X, ∀ y ∈ X, |f x i - f y i| ≤ L i * euclideanNorm (x - y)

/-- Definitional expansion of `IsVecLipschitzOnSet`. -/
theorem isVecLipschitzOnSet_def {N M : ℕ} (X : Set (Fin N → ℝ)) (L : Fin M → ℝ)
    (f : (Fin N → ℝ) → (Fin M → ℝ)) :
    IsVecLipschitzOnSet X L f =
      ((∀ i, 0 ≤ L i) ∧
        ∀ i : Fin M, ∀ x ∈ X, ∀ y ∈ X, |f x i - f y i| ≤ L i * euclideanNorm (x - y)) := by
  rfl

/-- `L`-Lipschitz-Monotonic Function (`LIMF`) class on `X`. -/
def IsLIMF {N M : ℕ} (X : Set (Fin N → ℝ)) (L : Fin M → ℝ)
    (f : (Fin N → ℝ) → (Fin M → ℝ)) : Prop :=
  ContinuousOn f X ∧ IsMonotoneOnSet X f ∧ IsVecLipschitzOnSet X L f

/-- Definitional expansion of `IsLIMF`. -/
theorem isLIMF_def {N M : ℕ} (X : Set (Fin N → ℝ)) (L : Fin M → ℝ)
    (f : (Fin N → ℝ) → (Fin M → ℝ)) :
    IsLIMF X L f = (ContinuousOn f X ∧ IsMonotoneOnSet X f ∧ IsVecLipschitzOnSet X L f) := by
  rfl

/-- Pointwise equicontinuity of a family `F` of maps `X → Y` at `x₀ ∈ X`. -/
def IsEquicontinuousAtOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : Set (X → Y)) (x₀ : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, dist x x₀ < δ → ∀ f ∈ F, dist (f x) (f x₀) < ε

/-- Definitional expansion of `IsEquicontinuousAtOn`. -/
theorem isEquicontinuousAtOn_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : Set (X → Y)) (x₀ : X) :
    IsEquicontinuousAtOn F x₀ =
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : X, dist x x₀ < δ → ∀ f ∈ F, dist (f x) (f x₀) < ε := by
  rfl

/-- Uniform equicontinuity of a family `F` of maps `X → Y`. -/
def IsUniformlyEquicontinuousOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : Set (X → Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x₀ : X, ∀ x : X, dist x x₀ < δ → ∀ f ∈ F, dist (f x) (f x₀) < ε

/-- Definitional expansion of `IsUniformlyEquicontinuousOn`. -/
theorem isUniformlyEquicontinuousOn_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : Set (X → Y)) :
    IsUniformlyEquicontinuousOn F =
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x₀ : X, ∀ x : X, dist x x₀ < δ → ∀ f ∈ F, dist (f x) (f x₀) < ε := by
  rfl

/-! ### OFDMA Nonlinear Load-Coupling Network Model -/

/-- Parameters of an OFDMA cellular downlink network with `M` active base stations (`Fin M`) and
`N` served users (`Fin N`), including the minimum feasible rate vector `rMin` and its induced
cell-load fixed point `rhoMin`. -/
structure LoadCouplingNetwork (M N : ℕ) where
  /-- Transmit power `p_i > 0` per resource block at base station `i`. -/
  power : Fin M → ℝ
  power_pos : ∀ i, 0 < power i
  /-- Path-loss / channel gain `G_{i,j} > 0` between base station `i` and user `j`. -/
  gain : Fin M → Fin N → ℝ
  gain_pos : ∀ i j, 0 < gain i j
  /-- Thermal noise power `σ² > 0`. -/
  noise : ℝ
  noise_pos : 0 < noise
  /-- Total number of physical resource blocks `R ≥ 1`. -/
  numBlocks : ℕ
  numBlocks_pos : 0 < numBlocks
  /-- Bandwidth `B > 0` of each resource block. -/
  bandwidth : ℝ
  bandwidth_pos : 0 < bandwidth
  /-- Set `𝓝(i)` of users served by base station `i`. -/
  usersOf : Fin M → Finset (Fin N)
  /-- Every active base station serves at least one user. -/
  usersOf_nonempty : ∀ i, (usersOf i).Nonempty
  /-- Every user is served by at least one base station. -/
  user_served : ∀ j, ∃ i, j ∈ usersOf i
  /-- Minimum feasible user rate vector `r_min ∈ ℝ_{>0}^N`. -/
  rMin : Fin N → ℝ
  rMin_pos : ∀ j, 0 < rMin j
  /-- Minimum feasible cell-load vector `ρ_min ∈ ℝ_{>0}^M` with `ρ_min ≤ 1` induced by `r_min`. -/
  rhoMin : Fin M → ℝ
  rhoMin_pos : ∀ i, 0 < rhoMin i
  rhoMin_le_one : ∀ i, rhoMin i ≤ 1
  /-- `r_min` induces `ρ_min` as its load-coupling fixed point (`q(ρ_min, r_min) = ρ_min`). -/
  rMin_induces_rhoMin :
    ∀ i : Fin M,
      (1 / ((numBlocks : ℝ) * bandwidth)) *
        ∑ j ∈ usersOf i,
          rMin j /
            Real.logb 2
              (1 + (power i * gain i j) /
                ((∑ k ∈ Finset.univ.erase i, power k * gain k j * rhoMin k) + noise)) =
        rhoMin i

namespace LoadCouplingNetwork

variable {M N : ℕ} (net : LoadCouplingNetwork M N)

/-- Network-layer average SINR `γ_{ij}(ρ)` between base station `i` and user `j`. -/
noncomputable def sinr (rho : Fin M → ℝ) (i : Fin M) (j : Fin N) : ℝ :=
  (net.power i * net.gain i j) /
    ((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) + net.noise)

/-- Definitional expansion of `LoadCouplingNetwork.sinr`. -/
theorem sinr_def (rho : Fin M → ℝ) (i : Fin M) (j : Fin N) :
    net.sinr rho i j =
      (net.power i * net.gain i j) /
        ((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) + net.noise) := by
  rfl

/-- Positivity of `net.sinr rho i j` whenever `rho` is componentwise nonnegative. -/
theorem sinr_pos {rho : Fin M → ℝ} (hrho : ∀ k, 0 ≤ rho k) (i : Fin M) (j : Fin N) :
    0 < net.sinr rho i j := by
  rw [sinr_def]
  refine div_pos (mul_pos (net.power_pos i) (net.gain_pos i j)) ?_
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg (mul_nonneg (net.power_pos k).le (net.gain_pos k j).le) (hrho k)
  linarith [net.noise_pos]

/-- Load mapping `q(ρ, r)` giving the resource-block fraction required at each base station
using base-2 Shannon rate `Real.logb 2 (1 + γ)`. -/
noncomputable def loadMap (rho : Fin M → ℝ) (r : Fin N → ℝ) (i : Fin M) : ℝ :=
  (1 / ((net.numBlocks : ℝ) * net.bandwidth)) *
    ∑ j ∈ net.usersOf i, r j / Real.logb 2 (1 + net.sinr rho i j)

/-- Definitional expansion of `LoadCouplingNetwork.loadMap`. -/
theorem loadMap_def (rho : Fin M → ℝ) (r : Fin N → ℝ) (i : Fin M) :
    net.loadMap rho r i =
      (1 / ((net.numBlocks : ℝ) * net.bandwidth)) *
        ∑ j ∈ net.usersOf i, r j / Real.logb 2 (1 + net.sinr rho i j) := by
  rfl

/-- Standard interference mapping `Γ_r(ρ) := q(ρ, r)` for a fixed rate vector `r`. -/
noncomputable def interferenceMap (r : Fin N → ℝ) (rho : Fin M → ℝ) : Fin M → ℝ :=
  net.loadMap rho r

/-- Definitional expansion of `LoadCouplingNetwork.interferenceMap`. -/
theorem interferenceMap_def (r : Fin N → ℝ) (rho : Fin M → ℝ) :
    net.interferenceMap r rho = net.loadMap rho r := by
  rfl

/-- Pointwise evaluation of `LoadCouplingNetwork.interferenceMap`. -/
@[simp, grind =]
theorem interferenceMap_apply (r : Fin N → ℝ) (rho : Fin M → ℝ) (i : Fin M) :
    net.interferenceMap r rho i = net.loadMap rho r i := by
  rfl

/-- The minimum feasible rate vector `net.rMin` induces `net.rhoMin` as its fixed point:
`net.interferenceMap net.rMin net.rhoMin = net.rhoMin`. -/
theorem interferenceMap_rMin_rhoMin :
    net.interferenceMap net.rMin net.rhoMin = net.rhoMin := by
  ext i
  exact net.rMin_induces_rhoMin i

/-- Feasible rate region `ℛ ⊂ ℝ_{>0}^N` of user rate vectors `r ≥ r_min` admitting a load
fixed point `ρ_min ≤ ρ* ≤ 1`. -/
def feasibleRateRegion : Set (Fin N → ℝ) :=
  {r | (∀ j, 0 < r j) ∧ net.rMin ≤ r ∧
    ∃ rho : Fin M → ℝ, (∀ i, 0 < rho i) ∧
      net.interferenceMap r rho = rho ∧ net.rhoMin ≤ rho ∧ ∀ i, rho i ≤ 1}

/-- Definitional expansion of `LoadCouplingNetwork.feasibleRateRegion`. -/
theorem feasibleRateRegion_def :
    net.feasibleRateRegion =
      {r | (∀ j, 0 < r j) ∧ net.rMin ≤ r ∧
        ∃ rho : Fin M → ℝ, (∀ i, 0 < rho i) ∧
          net.interferenceMap r rho = rho ∧ net.rhoMin ≤ rho ∧ ∀ i, rho i ≤ 1} := by
  rfl

/-- Feasible cell-load set `ℒ ⊂ ℝ_{>0}^M` of load vectors realized by feasible user rates. -/
def feasibleLoadSet : Set (Fin M → ℝ) :=
  {rho | (∀ i, 0 < rho i) ∧
    ∃ r ∈ net.feasibleRateRegion,
      net.rhoMin ≤ rho ∧ net.interferenceMap r rho = rho ∧ ∀ i, rho i ≤ 1}

/-- Definitional expansion of `LoadCouplingNetwork.feasibleLoadSet`. -/
theorem feasibleLoadSet_def :
    net.feasibleLoadSet =
      {rho | (∀ i, 0 < rho i) ∧
        ∃ r ∈ net.feasibleRateRegion,
          net.rhoMin ≤ rho ∧ net.interferenceMap r rho = rho ∧ ∀ i, rho i ≤ 1} := by
  rfl

/-- Solvable rate domain `\widetilde{ℛ} ⊂ ℝ_{>0}^N` of all positive rate vectors admitting a
strictly positive load fixed point. -/
def solvableRateRegion : Set (Fin N → ℝ) :=
  {r | (∀ j, 0 < r j) ∧ ∃ rho : Fin M → ℝ, (∀ i, 0 < rho i) ∧ net.interferenceMap r rho = rho}

/-- Definitional expansion of `LoadCouplingNetwork.solvableRateRegion`. -/
theorem solvableRateRegion_def :
    net.solvableRateRegion =
      {r | (∀ j, 0 < r j) ∧
        ∃ rho : Fin M → ℝ, (∀ i, 0 < rho i) ∧ net.interferenceMap r rho = rho} := by
  rfl

/-- The feasible rate region `ℛ` is contained in the solvable rate region `\widetilde{ℛ}`. -/
theorem feasibleRateRegion_subset_solvableRateRegion :
    net.feasibleRateRegion ⊆ net.solvableRateRegion := by
  intro r hr
  rw [feasibleRateRegion_def] at hr
  rw [solvableRateRegion_def]
  rcases hr with ⟨hr_pos, _, rho, hrho_pos, hfix, _, _⟩
  exact ⟨hr_pos, rho, hrho_pos, hfix⟩

end LoadCouplingNetwork

end Papers.arxiv_2103_11467
