module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Rodriguez Lucatero, "Analysis of
   some Epidemic Models in complex networks and some ideas about isolation strategies",
   arXiv:2101.00526 (v1), https://arxiv.org/abs/2101.00526. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Complex Network Degree Distributions and Lattice-4 Topologies

This module formalizes the complex-network degree distributions and concrete graph topologies used
for discrete SIS epidemic propagation under standard Lean axioms:

1. **Empirical node-degree distribution (`degreeFraction`)**: fraction of vertices in a finite
   simple graph `G : SimpleGraph V` having degree `k`, together with normalization over
   `Finset.range (Fintype.card V)`, the handshaking mean-degree identity
   `∑ k, k * P(k) = 2 |E| / |V|`, and the Dirac delta law on regular graphs.
2. **Scale-free / power-law degree distributions (`HasPowerLawTail`, `IsPowerLawDegreeDist`)**:
   asymptotic power-law tails $P(k) \sim C k^{-\gamma}$ with $2 < \gamma < 3$, proving convergence
   of the first moment $\sum_k k P(k) < \infty$, divergence of the second moment
   $\sum_k k^2 P(k) = \infty$, and explicit non-vacuity via the normalized discrete Zeta law
   `zetaPowerLawDist`.
3. **Binomial degree distributions and binomial random graphs (`binomialDegreeProb`)**:
   exact normalization and mean $(n - 1) p$ of $P(k) = \binom{n-1}{k} p^k (1-p)^{n-1-k}$, together
   with exact probabilistic bridges to `SimpleGraph.binomialRandom V p` proving both the
   single-vertex degree law and the expected empirical degree-fraction identity.
4. **Exponential degree distributions (`exponentialDegreeKernel`,
   `normalizedExponentialDegreePMF`)**: the rate-$\lambda$ exponential kernel
   $P(k, \lambda) = \lambda e^{-\lambda k}$ ($k \ge 0$), its geometric-series partition function
   $\lambda / (1 - e^{-\lambda})$ on $\mathbb{N}$, and its normalized discrete probability mass
   function.
5. **Lattice-4 connected graphs and 2D discrete tori (`IsLattice4Graph`, `torusLattice4`)**:
   connected 4-regular simple graphs, the general regular adjacency spectral radius theorem
   `adjSpectralRadius_of_isRegularOfDegree` ($\rho(A_G) = d$), cycle spectral radius
   $\rho(A_{C_n}) = 2$ ($n \ge 3$), and the canonical $m \times \ell$ discrete torus on
   `ZMod m × ZMod ℓ` with $\rho(A) = 4$ for $m, \ell \ge 3$.

## Main declarations

- `Papers.arxiv_2101_00526.degreeFraction`: empirical fraction of vertices of degree `k`.
- `Papers.arxiv_2101_00526.sum_degreeFraction_eq_one`,
  `Papers.arxiv_2101_00526.sum_mul_degreeFraction_eq`: normalization and handshaking mean degree.
- `Papers.arxiv_2101_00526.HasPowerLawTail`,
  `Papers.arxiv_2101_00526.IsPowerLawDegreeDist`: scale-free degree distribution
  ($2 < \gamma < 3$).
- `Papers.arxiv_2101_00526.IsPowerLawDegreeDist.summable_first_moment`,
  `Papers.arxiv_2101_00526.IsPowerLawDegreeDist.not_summable_second_moment`,
  `Papers.arxiv_2101_00526.zetaPowerLawDist`,
  `Papers.arxiv_2101_00526.isPowerLawDegreeDist_zetaPowerLawDist`: moment dichotomy and Zeta
  realization.
- `Papers.arxiv_2101_00526.binomialDegreeProb`,
  `Papers.arxiv_2101_00526.binomialRandom_real_ncard_neighborSet_eq`,
  `Papers.arxiv_2101_00526.integral_degreeFraction_binomialRandom`: binomial degree distribution
  and exact bridges to `SimpleGraph.binomialRandom`.
- `Papers.arxiv_2101_00526.exponentialDegreeKernel`,
  `Papers.arxiv_2101_00526.tsum_nat_exponentialDegreeKernel`,
  `Papers.arxiv_2101_00526.normalizedExponentialDegreePMF`: exponential degree kernel and
  discrete normalization.
- `Papers.arxiv_2101_00526.IsLattice4Graph`,
  `Papers.arxiv_2101_00526.adjSpectralRadius_of_isRegularOfDegree`,
  `Papers.arxiv_2101_00526.IsLattice4Graph.adjSpectralRadius_eq_four`,
  `Papers.arxiv_2101_00526.torusLattice4`,
  `Papers.arxiv_2101_00526.isLattice4Graph_torusLattice4`,
  `Papers.arxiv_2101_00526.adjSpectralRadius_torusLattice4`: Lattice-4 graphs, regular spectral
  radii, and 2D discrete torus models.

## Source correspondence

Corresponds to `SpreadIsolCRL.tex`, Section 3
(, lines 221–327):
- Empirical node-degree fraction $P(k)$ (lines 233, 246, 257): `degreeFraction`,
  `sum_degreeFraction_eq_one`, `sum_mul_degreeFraction_eq`, `degreeFraction_of_isRegularOfDegree`.
- Definition 3.1 (, lines 230–240): `HasPowerLawTail`,
  `IsPowerLawDegreeDist`, `IsPowerLawDegreeDist.summable_first_moment`,
  `IsPowerLawDegreeDist.not_summable_second_moment`, `zetaPowerLawDist`,
  `isPowerLawDegreeDist_zetaPowerLawDist`.
- Definition 3.2 (, lines 242–252): `binomialDegreeProb`,
  `sum_binomialDegreeProb_eq_one`, `sum_mul_binomialDegreeProb_eq`,
  `binomialRandom_real_ncard_neighborSet_eq`, `integral_degreeFraction_binomialRandom`.
- Definition 3.3 (, lines 254–269): `exponentialDegreeKernel`,
  `tsum_nat_exponentialDegreeKernel`, `normalizedExponentialDegreePMF`,
  `tsum_normalizedExponentialDegreePMF`.
- Definition 3.4 (, lines 271–274): `IsLattice4Graph`,
  `adjSpectralRadius_of_isRegularOfDegree`, `IsLattice4Graph.adjSpectralRadius_eq_four`,
  `adjSpectralRadius_cycleGraph`, `torusLattice4`, `connected_torusLattice4`,
  `isRegularOfDegree_torusLattice4`, `isLattice4Graph_torusLattice4`,
  `adjSpectralRadius_torusLattice4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_00526

open Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped Topology unitInterval Matrix

/-! ### 1. Empirical Node-Degree Distribution on Finite Simple Graphs -/

section EmpiricalDegreeDistribution

variable {V : Type*} [Fintype V]

private lemma ncard_neighborSet_lt_card (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard < Fintype.card V := by
  have hv : v ∉ G.neighborSet v := G.notMem_neighborSet_self
  have hfin : (G.neighborSet v).Finite := Set.toFinite _
  have hins : (insert v (G.neighborSet v)).ncard = (G.neighborSet v).ncard + 1 :=
    Set.ncard_insert_of_notMem hv hfin
  have hle : (insert v (G.neighborSet v)).ncard ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  omega

omit [Fintype V] in
private lemma ncard_neighborSet_eq_degree (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card' (G.neighborSet v),
    Set.toFinset_card]

/-- Empirical fraction of vertices in a finite simple graph `G` having node degree `k`, measured
via the cardinality `(G.neighborSet v).ncard` of each vertex neighborhood. -/
noncomputable def degreeFraction (G : SimpleGraph V) (k : ℕ) : ℝ :=
  ((Finset.univ.filter fun v : V ↦ (G.neighborSet v).ncard = k).card : ℝ) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `degreeFraction`. -/
theorem degreeFraction_def (G : SimpleGraph V) (k : ℕ) :
    degreeFraction G k =
      ((Finset.univ.filter fun v : V ↦ (G.neighborSet v).ncard = k).card : ℝ) /
        (Fintype.card V : ℝ) :=
  rfl

/-- When `G` has decidable adjacency, `degreeFraction G k` coincides with the fraction of vertices
whose combinatorial degree `G.degree v` equals `k`. -/
theorem degreeFraction_eq_card_filter_degree (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    degreeFraction G k =
      ((Finset.univ.filter fun v : V ↦ G.degree v = k).card : ℝ) / (Fintype.card V : ℝ) := by
  simp_rw [degreeFraction_def, ncard_neighborSet_eq_degree]

/-- The empirical degree fraction `degreeFraction G k` is nonnegative for every `k`. -/
theorem degreeFraction_nonneg (G : SimpleGraph V) (k : ℕ) :
    0 ≤ degreeFraction G k := by
  rw [degreeFraction_def]
  positivity

/-- The empirical degree fraction `degreeFraction G k` never exceeds `1`. -/
theorem degreeFraction_le_one (G : SimpleGraph V) (k : ℕ) :
    degreeFraction G k ≤ 1 := by
  rw [degreeFraction_def]
  rcases eq_or_ne (Fintype.card V) 0 with h0 | hne
  · simp [h0]
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_filter_le Finset.univ _)

/-- No vertex in a simple graph on `V` can have `Fintype.card V` or more neighbors, so
`degreeFraction G k = 0` whenever `Fintype.card V ≤ k`. -/
theorem degreeFraction_eq_zero_of_card_le {G : SimpleGraph V} {k : ℕ}
    (hk : Fintype.card V ≤ k) :
    degreeFraction G k = 0 := by
  rw [degreeFraction_def]
  have hempty : (Finset.univ.filter fun v : V ↦ (G.neighborSet v).ncard = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _ hv
    exact absurd hv (ne_of_lt ((ncard_neighborSet_lt_card G v).trans_le hk))
  simp [hempty]

/-- On a nonempty finite vertex set, the empirical degree fractions sum to `1` across
`0, 1, ..., Fintype.card V - 1`. -/
theorem sum_degreeFraction_eq_one [Nonempty V] (G : SimpleGraph V) :
    ∑ k ∈ Finset.range (Fintype.card V), degreeFraction G k = 1 := by
  simp_rw [degreeFraction_def, ← Finset.sum_div]
  have hcard :
      ∑ k ∈ Finset.range (Fintype.card V),
          (Finset.univ.filter fun v : V ↦ (G.neighborSet v).ncard = k).card =
        Fintype.card V := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun v _ ↦
      Finset.mem_range.mpr (ncard_neighborSet_lt_card G v)).symm
  have hcast :
      (∑ k ∈ Finset.range (Fintype.card V),
          ((Finset.univ.filter fun v : V ↦ (G.neighborSet v).ncard = k).card : ℝ)) =
        (Fintype.card V : ℝ) := by
    exact_mod_cast hcard
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcast, div_self hne]

/-- Handshaking mean-degree identity: the first moment of the empirical degree distribution equals
twice the edge count divided by the vertex count, `2 |E| / |V|`. -/
theorem sum_mul_degreeFraction_eq [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ k ∈ Finset.range (Fintype.card V), (k : ℝ) * degreeFraction G k =
      (2 * G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [degreeFraction_eq_card_filter_degree, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_div_iff hne hne]
  congr 1
  have hfib :
      ∑ k ∈ Finset.range (Fintype.card V),
          k * (Finset.univ.filter fun v : V ↦ G.degree v = k).card =
        ∑ v : V, G.degree v := by
    have h := Finset.sum_fiberwise_of_maps_to
      (g := fun v : V ↦ G.degree v) (f := fun v : V ↦ G.degree v)
      (s := Finset.univ) (t := Finset.range (Fintype.card V))
      (fun v _ ↦ Finset.mem_range.mpr (G.degree_lt_card_verts v))
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
    have hconst :
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = k), G.degree v =
          k * (Finset.univ.filter fun v : V ↦ G.degree v = k).card := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ k) fun v hv ↦ (Finset.mem_filter.mp hv).2,
        Finset.sum_const, smul_eq_mul, mul_comm]
    exact hconst.symm
  have hsum : ∑ k ∈ Finset.range (Fintype.card V),
      k * (Finset.univ.filter fun v : V ↦ G.degree v = k).card = 2 * G.edgeFinset.card :=
    hfib.trans G.sum_degrees_eq_twice_card_edges
  exact_mod_cast hsum

/-- On a nonempty `d`-regular finite simple graph, `degreeFraction G k` is concentrated at `k = d`.
-/
theorem degreeFraction_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (k : ℕ) :
    degreeFraction G k = if k = d then 1 else 0 := by
  rw [degreeFraction_def]
  have hdeg : ∀ v : V, (G.neighborSet v).ncard = d := fun v ↦
    (ncard_neighborSet_eq_degree G v).trans (hG v)
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs with hkd
  · subst hkd
    have hfilter : (Finset.univ.filter fun v : V ↦ (G.neighborSet v).ncard = k) = Finset.univ :=
      Finset.filter_eq_self.mpr fun v _ ↦ hdeg v
    rw [hfilter, Finset.card_univ, div_self hne]
  · have hfilter : (Finset.univ.filter fun v : V ↦ (G.neighborSet v).ncard = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hv
      exact hkd (hv.symm.trans (hdeg v))
    rw [hfilter]
    simp

end EmpiricalDegreeDistribution

/-! ### 2. Scale-Free / Power-Law Degree Distributions -/

section PowerLawDistribution

/-- A degree sequence `P : ℕ → ℝ` has a scale-free power-law tail with exponent `γ` when
`2 < γ < 3` and `P(k) ~ C * k ^ (-γ)` as `k → ∞` for some amplitude `C > 0`. -/
def HasPowerLawTail (P : ℕ → ℝ) (γ : ℝ) : Prop :=
  2 < γ ∧ γ < 3 ∧ ∃ C > 0, Asymptotics.IsEquivalent Filter.atTop P (fun k : ℕ ↦ C * (k : ℝ) ^ (-γ))

/-- Definitional unfolding of `HasPowerLawTail`. -/
theorem hasPowerLawTail_def (P : ℕ → ℝ) (γ : ℝ) :
    HasPowerLawTail P γ =
      (2 < γ ∧ γ < 3 ∧
        ∃ C > 0, Asymptotics.IsEquivalent Filter.atTop P (fun k : ℕ ↦ C * (k : ℝ) ^ (-γ))) :=
  rfl

/-- Characterization of `HasPowerLawTail`. -/
@[simp, grind =]
theorem hasPowerLawTail_iff {P : ℕ → ℝ} {γ : ℝ} :
    HasPowerLawTail P γ ↔
      2 < γ ∧ γ < 3 ∧
        ∃ C > 0, Asymptotics.IsEquivalent Filter.atTop P (fun k : ℕ ↦ C * (k : ℝ) ^ (-γ)) :=
  Iff.rfl

/-- A probability mass function `P : ℕ → ℝ` is a power-law (scale-free) degree distribution with
exponent `γ` if `P` is nonnegative, summable with total mass `1`, and satisfies
`HasPowerLawTail P γ` (`2 < γ < 3`). -/
def IsPowerLawDegreeDist (P : ℕ → ℝ) (γ : ℝ) : Prop :=
  (∀ k, 0 ≤ P k) ∧ Summable P ∧ (∑' k, P k = 1) ∧ HasPowerLawTail P γ

/-- Definitional unfolding of `IsPowerLawDegreeDist`. -/
theorem isPowerLawDegreeDist_def (P : ℕ → ℝ) (γ : ℝ) :
    IsPowerLawDegreeDist P γ =
      ((∀ k, 0 ≤ P k) ∧ Summable P ∧ (∑' k, P k = 1) ∧ HasPowerLawTail P γ) :=
  rfl

/-- Characterization of `IsPowerLawDegreeDist`. -/
@[simp, grind =]
theorem isPowerLawDegreeDist_iff {P : ℕ → ℝ} {γ : ℝ} :
    IsPowerLawDegreeDist P γ ↔
      (∀ k, 0 ≤ P k) ∧ Summable P ∧ (∑' k, P k = 1) ∧ HasPowerLawTail P γ :=
  Iff.rfl

private lemma eventually_powerLaw_bounds {P : ℕ → ℝ} {γ C : ℝ} (hC : 0 < C)
    (heq : Asymptotics.IsEquivalent Filter.atTop P (fun k : ℕ ↦ C * (k : ℝ) ^ (-γ))) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, N ≤ k →
      (C / 2) * (k : ℝ) ^ (-γ) ≤ P k ∧ P k ≤ (2 * C) * (k : ℝ) ^ (-γ) := by
  obtain ⟨φ, hφ, hPφ⟩ := heq.exists_eq_mul
  have hlow : ∀ᶠ k in atTop, (1 / 2 : ℝ) < φ k := hφ.eventually_const_lt (by norm_num)
  have hhigh : ∀ᶠ k in atTop, φ k < (2 : ℝ) := hφ.eventually_lt_const (by norm_num)
  have hall := (eventually_ge_atTop (1 : ℕ)).and (hPφ.and (hlow.and hhigh))
  rw [eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨max N 1, le_max_right _ _, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hPk, hφ1, hφ2⟩ := hN k ((le_max_left N 1).trans hk)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hrpow : 0 ≤ (k : ℝ) ^ (-γ) := Real.rpow_nonneg hkpos.le _
  rw [hPk, Pi.mul_apply]
  constructor
  · calc
      (C / 2) * (k : ℝ) ^ (-γ) = (1 / 2) * (C * (k : ℝ) ^ (-γ)) := by ring
      _ ≤ φ k * (C * (k : ℝ) ^ (-γ)) :=
        mul_le_mul_of_nonneg_right hφ1.le (mul_nonneg hC.le hrpow)
  · calc
      φ k * (C * (k : ℝ) ^ (-γ)) ≤ 2 * (C * (k : ℝ) ^ (-γ)) :=
        mul_le_mul_of_nonneg_right hφ2.le (mul_nonneg hC.le hrpow)
      _ = (2 * C) * (k : ℝ) ^ (-γ) := by ring

/-- Any sequence satisfying `HasPowerLawTail P γ` (`2 < γ < 3`) is summable. -/
theorem HasPowerLawTail.summable {P : ℕ → ℝ} {γ : ℝ} (h : HasPowerLawTail P γ) :
    Summable P := by
  obtain ⟨hγ2, -, C, hC, heq⟩ := h
  obtain ⟨N, hN1, hN⟩ := eventually_powerLaw_bounds hC heq
  rw [← summable_nat_add_iff N]
  have hdom : Summable (fun n : ℕ ↦ (2 * C) * ((n + N : ℕ) : ℝ) ^ (-γ)) := by
    have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-γ)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ((summable_nat_add_iff N).mpr hp).mul_left (2 * C)
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2) hdom
  have hkpos : (0 : ℝ) < (n + N : ℕ) := Nat.cast_pos.mpr (by omega)
  exact le_trans (by positivity) (hN (n + N) (Nat.le_add_left N n)).1

/-- Any nonnegative sequence with `HasPowerLawTail P γ` is summable. -/
theorem HasPowerLawTail.summable_of_nonneg {P : ℕ → ℝ} {γ : ℝ} (h : HasPowerLawTail P γ)
    (hnn : ∀ k, 0 ≤ P k) :
    Summable P := by
  obtain ⟨hγ2, -, C, hC, heq⟩ := h
  obtain ⟨N, _, hN⟩ := eventually_powerLaw_bounds hC heq
  rw [← summable_nat_add_iff N]
  have hdom : Summable (fun n : ℕ ↦ (2 * C) * ((n + N : ℕ) : ℝ) ^ (-γ)) := by
    have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-γ)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ((summable_nat_add_iff N).mpr hp).mul_left (2 * C)
  exact Summable.of_nonneg_of_le (fun n ↦ hnn (n + N))
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2) hdom

/-- For `2 < γ < 3`, a power-law tail `P(k) ~ C * k ^ (-γ)` has finite first moment
`∑ k, k * P(k) < ∞` because `1 - γ < -1`. -/
theorem HasPowerLawTail.summable_first_moment {P : ℕ → ℝ} {γ : ℝ} (h : HasPowerLawTail P γ) :
    Summable (fun k : ℕ ↦ (k : ℝ) * P k) := by
  obtain ⟨hγ2, -, C, hC, heq⟩ := h
  obtain ⟨N, hN1, hN⟩ := eventually_powerLaw_bounds hC heq
  rw [← summable_nat_add_iff N]
  have hdom : Summable (fun n : ℕ ↦ (2 * C) * ((n + N : ℕ) : ℝ) ^ (1 - γ)) := by
    have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (1 - γ)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ((summable_nat_add_iff N).mpr hp).mul_left (2 * C)
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom
  · have hkpos : (0 : ℝ) < (n + N : ℕ) := Nat.cast_pos.mpr (by omega)
    have hP0 : 0 ≤ P (n + N) := le_trans (by positivity) (hN (n + N) (Nat.le_add_left N n)).1
    exact mul_nonneg hkpos.le hP0
  · have hkpos : (0 : ℝ) < (n + N : ℕ) := Nat.cast_pos.mpr (by omega)
    have hle := mul_le_mul_of_nonneg_left (hN (n + N) (Nat.le_add_left N n)).2 hkpos.le
    calc
      ((n + N : ℕ) : ℝ) * P (n + N)
          ≤ ((n + N : ℕ) : ℝ) * ((2 * C) * ((n + N : ℕ) : ℝ) ^ (-γ)) := hle
      _ = (2 * C) * (((n + N : ℕ) : ℝ) ^ (1 : ℝ) * ((n + N : ℕ) : ℝ) ^ (-γ)) := by
        rw [Real.rpow_one]
        ring
      _ = (2 * C) * ((n + N : ℕ) : ℝ) ^ (1 - γ) := by
        rw [← Real.rpow_add hkpos, sub_eq_add_neg]

/-- Every power-law degree distribution (`2 < γ < 3`) has a summable first moment (finite mean
degree). -/
theorem IsPowerLawDegreeDist.summable_first_moment {P : ℕ → ℝ} {γ : ℝ}
    (h : IsPowerLawDegreeDist P γ) :
    Summable (fun k : ℕ ↦ (k : ℝ) * P k) :=
  h.2.2.2.summable_first_moment

/-- For `2 < γ < 3`, a power-law tail `P(k) ~ C * k ^ (-γ)` has a divergent second moment
`¬ Summable (fun k ↦ k ^ 2 * P k)` because `2 - γ > -1`. -/
theorem HasPowerLawTail.not_summable_second_moment {P : ℕ → ℝ} {γ : ℝ}
    (h : HasPowerLawTail P γ) :
    ¬ Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * P k) := by
  obtain ⟨-, hγ3, C, hC, heq⟩ := h
  obtain ⟨N, hN1, hN⟩ := eventually_powerLaw_bounds hC heq
  intro hsum
  have hshift : Summable (fun n : ℕ ↦ ((n + N : ℕ) : ℝ) ^ 2 * P (n + N)) :=
    (summable_nat_add_iff N).mpr hsum
  have hmin : Summable (fun n : ℕ ↦ (C / 2) * ((n + N : ℕ) : ℝ) ^ (2 - γ)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hshift
    · have hkpos : (0 : ℝ) < (n + N : ℕ) := Nat.cast_pos.mpr (by omega)
      positivity
    · have hkpos : (0 : ℝ) < (n + N : ℕ) := Nat.cast_pos.mpr (by omega)
      have hle := mul_le_mul_of_nonneg_left (hN (n + N) (Nat.le_add_left N n)).1
        (sq_nonneg ((n + N : ℕ) : ℝ))
      calc
        (C / 2) * ((n + N : ℕ) : ℝ) ^ (2 - γ)
            = (C / 2) * (((n + N : ℕ) : ℝ) ^ (2 : ℝ) * ((n + N : ℕ) : ℝ) ^ (-γ)) := by
          rw [← Real.rpow_add hkpos, sub_eq_add_neg]
        _ = ((n + N : ℕ) : ℝ) ^ 2 * ((C / 2) * ((n + N : ℕ) : ℝ) ^ (-γ)) := by
          rw [Real.rpow_two]
          ring
        _ ≤ ((n + N : ℕ) : ℝ) ^ 2 * P (n + N) := hle
  have hdiv : Summable (fun n : ℕ ↦ ((n + N : ℕ) : ℝ) ^ (2 - γ)) := by
    have hmul := hmin.mul_left (2 / C)
    refine hmul.congr fun n ↦ ?_
    field_simp [hC.ne']
  have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 - γ)) :=
    (summable_nat_add_iff N).mp hdiv
  have hlt : 2 - γ < -1 := Real.summable_nat_rpow.mp hp
  linarith

/-- Every power-law degree distribution (`2 < γ < 3`) has a divergent second moment. -/
theorem IsPowerLawDegreeDist.not_summable_second_moment {P : ℕ → ℝ} {γ : ℝ}
    (h : IsPowerLawDegreeDist P γ) :
    ¬ Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * P k) :=
  h.2.2.2.not_summable_second_moment

/-- Explicit normalized discrete Zeta power-law degree distribution supported on positive degrees
`k ≥ 1`: `0` at `k = 0`, and `k ^ (-γ) / ∑' n : ℕ, (n + 1) ^ (-γ)` for `k ≥ 1`. -/
noncomputable def zetaPowerLawDist (γ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k : ℝ) ^ (-γ) / ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ)

/-- Definitional unfolding of `zetaPowerLawDist`. -/
theorem zetaPowerLawDist_def (γ : ℝ) (k : ℕ) :
    zetaPowerLawDist γ k =
      if k = 0 then 0 else (k : ℝ) ^ (-γ) / ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ) :=
  rfl

/-- `zetaPowerLawDist` assigns zero probability to isolated degree `k = 0`. -/
@[simp, grind =]
theorem zetaPowerLawDist_zero (γ : ℝ) : zetaPowerLawDist γ 0 = 0 :=
  rfl

/-- Evaluation of `zetaPowerLawDist` at positive degrees `k + 1`. -/
@[simp, grind =]
theorem zetaPowerLawDist_succ (γ : ℝ) (k : ℕ) :
    zetaPowerLawDist γ (k + 1) =
      ((k + 1 : ℕ) : ℝ) ^ (-γ) / ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ) := by
  simp [zetaPowerLawDist]

private lemma summable_zeta_denom {γ : ℝ} (hγ : 1 < γ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-γ)) := by
  have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-γ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (summable_nat_add_iff 1).mpr hp

private lemma zeta_denom_pos {γ : ℝ} (hγ : 1 < γ) :
    0 < ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ) := by
  have hsum := summable_zeta_denom hγ
  have hle : ((0 + 1 : ℕ) : ℝ) ^ (-γ) ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ) :=
    hsum.le_tsum 0 fun n _ ↦ by positivity
  have h1 : ((0 + 1 : ℕ) : ℝ) ^ (-γ) = 1 := by simp
  linarith

/-- For every exponent `2 < γ < 3`, the normalized discrete Zeta distribution `zetaPowerLawDist γ`
is a genuine `IsPowerLawDegreeDist` witness. -/
theorem isPowerLawDegreeDist_zetaPowerLawDist {γ : ℝ} (hγ2 : 2 < γ) (hγ3 : γ < 3) :
    IsPowerLawDegreeDist (zetaPowerLawDist γ) γ := by
  have hγ1 : 1 < γ := by linarith
  set Z : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-γ)
  have hZ_pos : 0 < Z := zeta_denom_pos hγ1
  have hsum_succ : Summable (fun n : ℕ ↦ zetaPowerLawDist γ (n + 1)) := by
    simp_rw [zetaPowerLawDist_succ]
    exact (summable_zeta_denom hγ1).div_const Z
  have hsum : Summable (zetaPowerLawDist γ) := (summable_nat_add_iff 1).mp hsum_succ
  refine ⟨?_, hsum, ?_, hγ2, hγ3, Z⁻¹, inv_pos.mpr hZ_pos, ?_⟩
  · intro k
    cases k with
    | zero => simp
    | succ n =>
      rw [zetaPowerLawDist_succ]
      exact div_nonneg (by positivity) hZ_pos.le
  · rw [hsum.tsum_eq_zero_add, zetaPowerLawDist_zero, zero_add]
    simp_rw [zetaPowerLawDist_succ, div_eq_mul_inv]
    rw [tsum_mul_right, mul_inv_cancel₀ hZ_pos.ne']
  · refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hkne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
    simp [zetaPowerLawDist, hkne, Z, div_eq_inv_mul]

end PowerLawDistribution

/-! ### 3. Binomial Degree Distribution and Binomial Random Graphs -/

section BinomialDistribution

/-- Binomial node-degree probability `P(k) = ((n - 1).choose k) * p ^ k * (1 - p) ^ (n - 1 - k)`
for an `n`-vertex binomial random graph with edge probability `p`. -/
def binomialDegreeProb (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose (n - 1) k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k)

/-- Definitional unfolding of `binomialDegreeProb`. -/
theorem binomialDegreeProb_def (n : ℕ) (p : ℝ) (k : ℕ) :
    binomialDegreeProb n p k = (Nat.choose (n - 1) k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k) :=
  rfl

/-- Nonnegativity of `binomialDegreeProb n p k` for `0 ≤ p ≤ 1`. -/
theorem binomialDegreeProb_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binomialDegreeProb n p k := by
  rw [binomialDegreeProb_def]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- For `1 ≤ n` and `n ≤ k`, `binomialDegreeProb n p k = 0` since `n - 1 < k`. -/
theorem binomialDegreeProb_eq_zero_of_le {n : ℕ} (hn : 1 ≤ n) (p : ℝ) {k : ℕ} (hk : n ≤ k) :
    binomialDegreeProb n p k = 0 := by
  rw [binomialDegreeProb_def, Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- Normalization of the binomial degree distribution over `0, 1, ..., n - 1` for `1 ≤ n`. -/
theorem sum_binomialDegreeProb_eq_one {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ k ∈ Finset.range n, binomialDegreeProb n p k = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have h1 : (p + (1 - p)) ^ m = 1 := by ring
  rw [add_pow] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [binomialDegreeProb_def, Nat.add_sub_cancel]
  ring

/-- Mean of the binomial degree distribution: for `1 ≤ n`,
`∑ k ∈ Finset.range n, k * binomialDegreeProb n p k = (n - 1) * p`. -/
theorem sum_mul_binomialDegreeProb_eq {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ k ∈ Finset.range n, (k : ℝ) * binomialDegreeProb n p k = ((n - 1 : ℕ) : ℝ) * p := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [Nat.add_sub_cancel]
  cases m with
  | zero => simp
  | succ r =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hcongr :
        ∀ j ∈ Finset.range (r + 1),
          ((j + 1 : ℕ) : ℝ) * binomialDegreeProb (r + 2) p (j + 1) =
            ((r + 1 : ℕ) : ℝ) * p * binomialDegreeProb (r + 1) p j := by
      intro j _
      have hsub1 : r + 2 - 1 = r + 1 := rfl
      have hsub2 : r + 1 - 1 = r := rfl
      have hsub3 : r + 1 - (j + 1) = r - j := Nat.succ_sub_succ_eq_sub r j
      rw [binomialDegreeProb_def, binomialDegreeProb_def, hsub1, hsub2, hsub3, pow_succ]
      have hchoose : (j + 1) * (r + 1).choose (j + 1) = (r + 1) * r.choose j := by
        have h := Nat.add_one_mul_choose_eq r j
        linarith
      have hchooseR :
          ((j + 1 : ℕ) : ℝ) * ((r + 1).choose (j + 1) : ℝ) =
            ((r + 1 : ℕ) : ℝ) * (r.choose j : ℝ) := by
        exact_mod_cast hchoose
      calc
        ((j + 1 : ℕ) : ℝ) * (((r + 1).choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (r - j))
            = (((j + 1 : ℕ) : ℝ) * ((r + 1).choose (j + 1) : ℝ)) * p *
                (p ^ j * (1 - p) ^ (r - j)) := by ring
        _ = (((r + 1 : ℕ) : ℝ) * (r.choose j : ℝ)) * p * (p ^ j * (1 - p) ^ (r - j)) := by
          rw [hchooseR]
        _ = ((r + 1 : ℕ) : ℝ) * p * ((r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j)) := by ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
      sum_binomialDegreeProb_eq_one (Nat.succ_pos r) p, mul_one]

private lemma card_incident_offDiag {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    ((Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag).filter fun e ↦ v ∈ e).card =
      Fintype.card V - 1 := by
  let U₁ := (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag).filter fun e ↦ v ∈ e
  have hbij : U₁.card = (Finset.univ.erase v).card := by
    refine (Finset.card_bij (fun (w : V) _ ↦ s(v, w)) ?_ ?_ ?_).symm
    · intro w hw
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      simp [U₁, Sym2.mk_isDiag_iff, hwv.symm]
    · intro w₁ _ w₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    · intro e he
      simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases e with ⟨a, b⟩
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · have hne : b ≠ v := fun hbv ↦ he.1 (hbv ▸ Sym2.mk_isDiag_iff.mpr rfl)
        exact ⟨b, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩, rfl⟩
      · have hne : a ≠ v := fun hav ↦ he.1 (hav ▸ Sym2.mk_isDiag_iff.mpr rfl)
        exact ⟨a, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩, Sym2.eq_swap⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma ncard_neighborSet_eq_ncard_inter_incident {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard =
      (G.edgeSet ∩
        ↑((Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag).filter fun e ↦ v ∈ e)).ncard := by
  have hinter :
      G.edgeSet ∩
          ↑((Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag).filter fun e ↦ v ∈ e) =
        G.incidenceSet v := by
    ext e
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, G.not_isDiag_of_mem_edgeSet h.1, h.2⟩⟩
  rw [hinter, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (G.incidenceSetEquivNeighborSet v).symm

/-- Exact single-vertex degree law in the binomial random graph `SimpleGraph.binomialRandom V p`:
for every vertex `v : V` and degree `k : ℕ`, the probability that `v` has `k` neighbors equals
`binomialDegreeProb (Fintype.card V) p k`. -/
theorem binomialRandom_real_ncard_neighborSet_eq {V : Type*} [Fintype V]
    (p : unitInterval) (v : V) (k : ℕ) :
    (SimpleGraph.binomialRandom V p).real {G : SimpleGraph V | (G.neighborSet v).ncard = k} =
      binomialDegreeProb (Fintype.card V) (p : ℝ) k := by
  classical
  let U : Finset (Sym2 V) := Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag
  let U₁ : Finset (Sym2 V) := U.filter fun e ↦ v ∈ e
  let U₂ : Finset (Sym2 V) := U.filter fun e ↦ v ∉ e
  have hU_coe : (U : Set (Sym2 V)) = Sym2.diagSetᶜ := by
    ext e
    simp [U, Sym2.diagSet]
  have hdisj : Disjoint U₁ U₂ :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : U₁ ∪ U₂ = U := Finset.filter_union_filter_not_eq (fun e ↦ v ∈ e) U
  have hU₁_card : U₁.card = Fintype.card V - 1 := card_incident_offDiag v
  let S : Set (SimpleGraph V) := {G : SimpleGraph V | (G.neighborSet v).ncard = k}
  let P : Finset (Finset (Sym2 V) × Finset (Sym2 V)) := U₁.powersetCard k ×ˢ U₂.powerset
  have hinj : ∀ a ∈ P, ∀ b ∈ P, a.1 ∪ a.2 = b.1 ∪ b.2 → a = b := by
    intro a ha b hb hab
    have ha1 : a.1 ⊆ U₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp ha).1).1
    have ha2 : a.2 ⊆ U₂ := Finset.mem_powerset.mp (Finset.mem_product.mp ha).2
    have hb1 : b.1 ⊆ U₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hb).1).1
    have hb2 : b.2 ⊆ U₂ := Finset.mem_powerset.mp (Finset.mem_product.mp hb).2
    have h1 : (a.1 ∪ a.2) ∩ U₁ = a.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr ha1,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono ha2 Finset.Subset.rfl),
        Finset.union_empty]
    have h1' : (b.1 ∪ b.2) ∩ U₁ = b.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hb1,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono hb2 Finset.Subset.rfl),
        Finset.union_empty]
    have h2 : (a.1 ∪ a.2) ∩ U₂ = a.2 := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono ha1 Finset.Subset.rfl),
        Finset.inter_eq_left.mpr ha2, Finset.empty_union]
    have h2' : (b.1 ∪ b.2) ∩ U₂ = b.2 := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono hb1 Finset.Subset.rfl),
        Finset.inter_eq_left.mpr hb2, Finset.empty_union]
    exact Prod.ext (h1.symm.trans ((congrArg (· ∩ U₁) hab).trans h1'))
      (h2.symm.trans ((congrArg (· ∩ U₂) hab).trans h2'))
  let Fset : Finset (Set (Sym2 V)) :=
    P.image (fun ab ↦ ((ab.1 ∪ ab.2 : Finset (Sym2 V)) : Set (Sym2 V)))
  have himg_eq : SimpleGraph.edgeSet '' S = ⋃ s ∈ Fset, ({s} : Set (Set (Sym2 V))) := by
    ext E
    simp only [Set.mem_image, S, Set.mem_ofPred_eq, Fset, Finset.mem_image, P, Finset.mem_product,
      Finset.mem_powersetCard, Finset.mem_powerset, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop, Prod.exists]
    constructor
    · rintro ⟨G, hGk, rfl⟩
      let E₁ : Finset (Sym2 V) := U₁.filter (fun e ↦ e ∈ G.edgeSet)
      let E₂ : Finset (Sym2 V) := U₂.filter (fun e ↦ e ∈ G.edgeSet)
      have hE₁U : (E₁ : Set (Sym2 V)) = G.edgeSet ∩ (U₁ : Set (Sym2 V)) := by
        ext e
        simp [E₁, And.comm]
      have hE₁_card : E₁.card = k := by
        rw [← Set.ncard_coe_finset, hE₁U, ← ncard_neighborSet_eq_ncard_inter_incident G v, hGk]
      have hE_eq : G.edgeSet = ((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
        ext e
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, E₁, E₂, Finset.mem_filter]
        constructor
        · intro he
          have heU : e ∈ U := by
            have := G.edgeSet_subset_compl_diagSet he
            rwa [← hU_coe, Finset.mem_coe] at this
          by_cases hv : v ∈ e
          · exact Or.inl ⟨Finset.mem_filter.mpr ⟨heU, hv⟩, he⟩
          · exact Or.inr ⟨Finset.mem_filter.mpr ⟨heU, hv⟩, he⟩
        · rintro (⟨-, he⟩ | ⟨-, he⟩) <;> exact he
      exact ⟨G.edgeSet, ⟨E₁, E₂, ⟨⟨Finset.filter_subset _ _, hE₁_card⟩,
        Finset.filter_subset _ _⟩, hE_eq.symm⟩, rfl⟩
    · rintro ⟨_, ⟨E₁, E₂, ⟨⟨hE₁, hE₁k⟩, hE₂⟩, rfl⟩, rfl⟩
      let G : SimpleGraph V := SimpleGraph.fromEdgeSet ↑(E₁ ∪ E₂)
      have hEU : ((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
        rw [← hU_coe, Finset.coe_subset, ← hunion]
        exact Finset.union_subset_union hE₁ hE₂
      have hGedge : G.edgeSet = ↑(E₁ ∪ E₂) := by
        rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
        exact Set.subset_compl_iff_disjoint_right.mp hEU
      have hinter : G.edgeSet ∩ (U₁ : Set (Sym2 V)) = (E₁ : Set (Sym2 V)) := by
        rw [hGedge, ← Finset.coe_inter, Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr hE₁,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono hE₂ Finset.Subset.rfl),
          Finset.union_empty]
      have hGk : (G.neighborSet v).ncard = k := by
        rw [ncard_neighborSet_eq_ncard_inter_incident G v, hinter, Set.ncard_coe_finset, hE₁k]
      exact ⟨G, hGk, hGedge⟩
  rw [Measure.real, SimpleGraph.binomialRandom_apply', ← Measure.real, ← hU_coe, himg_eq,
    measureReal_biUnion_finset (fun s _ t _ hst ↦ Set.disjoint_singleton.mpr hst)
      (fun _ _ ↦ MeasurableSet.singleton _)]
  rw [Finset.sum_image]
  · simp_rw [P, Finset.sum_product]
    have hterm :
        ∀ E₁ ∈ U₁.powersetCard k, ∀ E₂ ∈ U₂.powerset,
          (setBer((U : Set (Sym2 V)), p)).real {((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V))} =
            ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (U₁.card - k)) *
              ((p : ℝ) ^ E₂.card * (1 - (p : ℝ)) ^ (U₂.card - E₂.card)) := by
      intro E₁ hE₁ E₂ hE₂
      have hE₁sub : E₁ ⊆ U₁ := (Finset.mem_powersetCard.mp hE₁).1
      have hE₁card : E₁.card = k := (Finset.mem_powersetCard.mp hE₁).2
      have hE₂sub : E₂ ⊆ U₂ := Finset.mem_powerset.mp hE₂
      have hsubU : ((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ (U : Set (Sym2 V)) := by
        rw [Finset.coe_subset, ← hunion]
        exact Finset.union_subset_union hE₁sub hE₂sub
      rw [setBernoulli_real_singleton p hsubU U.finite_toSet]
      have hdE : Disjoint E₁ E₂ := hdisj.mono hE₁sub hE₂sub
      have hncard1 : ((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V)).ncard = k + E₂.card := by
        rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdE, hE₁card]
      have hsdiff : U \ (E₁ ∪ E₂) = (U₁ \ E₁) ∪ (U₂ \ E₂) := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨heU, hnot⟩
          rw [← hunion, Finset.mem_union] at heU
          rcases heU with he1 | he2
          · exact Or.inl ⟨he1, fun h1 ↦ hnot (Or.inl h1)⟩
          · exact Or.inr ⟨he2, fun h2 ↦ hnot (Or.inr h2)⟩
        · rintro (⟨he1, hnot1⟩ | ⟨he2, hnot2⟩)
          · refine ⟨by rw [← hunion]; exact Finset.mem_union_left _ he1, ?_⟩
            rintro (h1 | h2)
            · exact hnot1 h1
            · exact Finset.disjoint_left.mp hdisj he1 (hE₂sub h2)
          · refine ⟨by rw [← hunion]; exact Finset.mem_union_right _ he2, ?_⟩
            rintro (h1 | h2)
            · exact Finset.disjoint_left.mp hdisj (hE₁sub h1) he2
            · exact hnot2 h2
      have hncard2 :
          ((U : Set (Sym2 V)) \ ((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V))).ncard =
            (U₁.card - k) + (U₂.card - E₂.card) := by
        rw [← Finset.coe_sdiff, Set.ncard_coe_finset, hsdiff,
          Finset.card_union_of_disjoint (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset),
          Finset.card_sdiff_of_subset hE₁sub, Finset.card_sdiff_of_subset hE₂sub, hE₁card]
      rw [hncard1, hncard2, pow_add, pow_add]
      ring
    have hsum1 :
        ∑ E₁ ∈ U₁.powersetCard k,
            ∑ E₂ ∈ U₂.powerset,
              (setBer((U : Set (Sym2 V)), p)).real {((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V))} =
          ∑ E₁ ∈ U₁.powersetCard k,
            ∑ E₂ ∈ U₂.powerset,
              ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (U₁.card - k)) *
                ((p : ℝ) ^ E₂.card * (1 - (p : ℝ)) ^ (U₂.card - E₂.card)) :=
      Finset.sum_congr rfl fun E₁ hE₁ ↦ Finset.sum_congr rfl fun E₂ hE₂ ↦ hterm E₁ hE₁ E₂ hE₂
    rw [hsum1, ← Finset.sum_mul_sum, Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow,
      mul_one, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, hU₁_card]
    simp only [binomialDegreeProb_def]
    ring
  · intro a ha b hb hcoe
    exact hinj a ha b hb (Finset.coe_inj.mp hcoe)

private lemma measurableSet_ncard_neighborSet_eq {V : Type*} [Countable V] (v : V) (k : ℕ) :
    MeasurableSet {G : SimpleGraph V | (G.neighborSet v).ncard = k} := by
  have hnb : Measurable (fun G : SimpleGraph V ↦ G.neighborSet v) := by
    rw [measurable_set_iff]
    intro w
    simp only [SimpleGraph.mem_neighborSet]
    fun_prop
  exact (measurable_ncard.comp hnb) (MeasurableSet.singleton k)

/-- Expected empirical degree-fraction law: in the binomial random graph
`SimpleGraph.binomialRandom V p` on a nonempty finite vertex set `V`, the expectation of
`degreeFraction G k` equals `binomialDegreeProb (Fintype.card V) p k`. -/
theorem integral_degreeFraction_binomialRandom {V : Type*} [Fintype V] [Nonempty V]
    (p : unitInterval) (k : ℕ) :
    ∫ G, degreeFraction G k ∂(SimpleGraph.binomialRandom V p) =
      binomialDegreeProb (Fintype.card V) (p : ℝ) k := by
  let μ := SimpleGraph.binomialRandom V p
  let ind (v : V) : SimpleGraph V → ℝ :=
    ({H : SimpleGraph V | (H.neighborSet v).ncard = k}).indicator 1
  have hdeg_eq :
      ∀ G : SimpleGraph V,
        degreeFraction G k = (∑ v : V, ind v G) / (Fintype.card V : ℝ) := by
    intro G
    rw [degreeFraction_def]
    congr 1
    simp [ind, Set.indicator_apply, Finset.sum_boole]
  have hind_int : ∀ v : V, Integrable (ind v) μ := fun v ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_ncard_neighborSet_eq v k)
  have hind_val :
      ∀ v : V, ∫ G, ind v G ∂μ = binomialDegreeProb (Fintype.card V) (p : ℝ) k := by
    intro v
    rw [integral_indicator_one (measurableSet_ncard_neighborSet_eq v k)]
    exact binomialRandom_real_ncard_neighborSet_eq p v k
  simp_rw [hdeg_eq]
  rw [integral_div, integral_finsetSum Finset.univ fun v _ ↦ hind_int v]
  simp_rw [hind_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_cancel_left₀ _ hne

end BinomialDistribution

/-! ### 4. Exponential Degree Distribution Kernel -/

section ExponentialDistribution

/-- Exponential degree distribution kernel `P(k, λ) = λ * exp(-λ * k)` for `k ≥ 0` and `0` for
`k < 0`. -/
noncomputable def exponentialDegreeKernel (lam : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then lam * Real.exp (-lam * (k : ℝ)) else 0

/-- Definitional unfolding of `exponentialDegreeKernel`. -/
theorem exponentialDegreeKernel_def (lam : ℝ) (k : ℤ) :
    exponentialDegreeKernel lam k = if 0 ≤ k then lam * Real.exp (-lam * (k : ℝ)) else 0 :=
  rfl

/-- Evaluation of `exponentialDegreeKernel` on nonnegative integer degrees `0 ≤ k`. -/
@[simp, grind =]
theorem exponentialDegreeKernel_of_nonneg {lam : ℝ} {k : ℤ} (hk : 0 ≤ k) :
    exponentialDegreeKernel lam k = lam * Real.exp (-lam * (k : ℝ)) := by
  simp [exponentialDegreeKernel, hk]

/-- `exponentialDegreeKernel` vanishes on negative integers `k < 0`. -/
@[simp, grind =]
theorem exponentialDegreeKernel_of_neg {lam : ℝ} {k : ℤ} (hk : k < 0) :
    exponentialDegreeKernel lam k = 0 := by
  have hnot : ¬ (0 ≤ k) := not_le.mpr hk
  simp [exponentialDegreeKernel, hnot]

/-- Nonnegativity of `exponentialDegreeKernel` for positive rate parameter `0 < lam`. -/
theorem exponentialDegreeKernel_nonneg {lam : ℝ} (hlam : 0 < lam) (k : ℤ) :
    0 ≤ exponentialDegreeKernel lam k := by
  rw [exponentialDegreeKernel_def]
  split_ifs
  · exact mul_nonneg hlam.le (Real.exp_pos _).le
  · exact le_rfl

/-- Strict positivity of `exponentialDegreeKernel` on nonnegative degrees `0 ≤ k` when `0 < lam`.
-/
theorem exponentialDegreeKernel_pos_of_nonneg {lam : ℝ} (hlam : 0 < lam) {k : ℤ} (hk : 0 ≤ k) :
    0 < exponentialDegreeKernel lam k := by
  rw [exponentialDegreeKernel_of_nonneg hk]
  exact mul_pos hlam (Real.exp_pos _)

private lemma exponentialDegreeKernel_nat_eq (lam : ℝ) (k : ℕ) :
    exponentialDegreeKernel lam (k : ℤ) = lam * (Real.exp (-lam)) ^ k := by
  rw [exponentialDegreeKernel_of_nonneg (Int.natCast_nonneg k), Int.cast_natCast,
    ← Real.exp_nat_mul]
  congr 2
  ring

/-- For `0 < lam`, `fun k : ℕ ↦ exponentialDegreeKernel lam k` is summable as a geometric series of
ratio `exp(-lam) < 1`. -/
theorem summable_nat_exponentialDegreeKernel {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun k : ℕ ↦ exponentialDegreeKernel lam (k : ℤ)) := by
  simp_rw [exponentialDegreeKernel_nat_eq]
  have hlt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  exact (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt).mul_left lam

/-- Discrete partition function of `exponentialDegreeKernel` over `ℕ`: for `0 < lam`,
`∑' k : ℕ, exponentialDegreeKernel lam k = lam / (1 - exp(-lam))`. -/
theorem tsum_nat_exponentialDegreeKernel {lam : ℝ} (hlam : 0 < lam) :
    (∑' k : ℕ, exponentialDegreeKernel lam (k : ℤ)) = lam / (1 - Real.exp (-lam)) := by
  simp_rw [exponentialDegreeKernel_nat_eq]
  have hlt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt, div_eq_mul_inv]

/-- Normalized discrete exponential degree probability mass function
`P(k) = (1 - exp(-lam)) * exp(-lam * k)` on `k : ℕ`. -/
noncomputable def normalizedExponentialDegreePMF (lam : ℝ) (k : ℕ) : ℝ :=
  (1 - Real.exp (-lam)) * Real.exp (-lam * (k : ℝ))

/-- Definitional unfolding of `normalizedExponentialDegreePMF`. -/
theorem normalizedExponentialDegreePMF_def (lam : ℝ) (k : ℕ) :
    normalizedExponentialDegreePMF lam k = (1 - Real.exp (-lam)) * Real.exp (-lam * (k : ℝ)) :=
  rfl

/-- `normalizedExponentialDegreePMF` equals `exponentialDegreeKernel` normalized by its discrete
partition sum over `ℕ`. -/
theorem normalizedExponentialDegreePMF_eq_div {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    normalizedExponentialDegreePMF lam k =
      exponentialDegreeKernel lam (k : ℤ) / ∑' n : ℕ, exponentialDegreeKernel lam (n : ℤ) := by
  have hlt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have h1 : 1 - Real.exp (-lam) ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [tsum_nat_exponentialDegreeKernel hlam,
    exponentialDegreeKernel_of_nonneg (Int.natCast_nonneg k), Int.cast_natCast,
    normalizedExponentialDegreePMF_def]
  field_simp [hlam.ne', h1]

/-- Nonnegativity of `normalizedExponentialDegreePMF` for `0 < lam`. -/
theorem normalizedExponentialDegreePMF_nonneg {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 ≤ normalizedExponentialDegreePMF lam k := by
  rw [normalizedExponentialDegreePMF_def]
  have hlt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  exact mul_nonneg (sub_nonneg.mpr hlt.le) (Real.exp_pos _).le

/-- Summability of `normalizedExponentialDegreePMF` for `0 < lam`. -/
theorem summable_normalizedExponentialDegreePMF {lam : ℝ} (hlam : 0 < lam) :
    Summable (normalizedExponentialDegreePMF lam) := by
  have heq : ∀ k : ℕ,
      normalizedExponentialDegreePMF lam k = (1 - Real.exp (-lam)) * (Real.exp (-lam)) ^ k := by
    intro k
    rw [normalizedExponentialDegreePMF_def, ← Real.exp_nat_mul]
    congr 2
    ring
  have hlt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  exact ((summable_geometric_of_lt_one (Real.exp_nonneg _) hlt).mul_left _).congr
    fun k ↦ (heq k).symm

/-- `normalizedExponentialDegreePMF lam` sums to `1` over `k : ℕ` for every `0 < lam`. -/
theorem tsum_normalizedExponentialDegreePMF {lam : ℝ} (hlam : 0 < lam) :
    (∑' k : ℕ, normalizedExponentialDegreePMF lam k) = 1 := by
  have heq : ∀ k : ℕ,
      normalizedExponentialDegreePMF lam k = (1 - Real.exp (-lam)) * (Real.exp (-lam)) ^ k := by
    intro k
    rw [normalizedExponentialDegreePMF_def, ← Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [heq]
  have hlt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have h1 : 1 - Real.exp (-lam) ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt, mul_inv_cancel₀ h1]

end ExponentialDistribution

/-! ### 5. Lattice-4 Connected Graphs, Regular Spectral Radius, and 2D Discrete Torus -/

section Lattice4Graphs

/-- A simple graph `G` is a Lattice-4 connected graph if `G` is connected and 4-regular (every
vertex has exactly 4 neighbors). -/
def IsLattice4Graph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, (G.neighborSet v).ncard = 4

/-- Definitional unfolding of `IsLattice4Graph`. -/
theorem isLattice4Graph_def {V : Type*} (G : SimpleGraph V) :
    IsLattice4Graph G = (G.Connected ∧ ∀ v : V, (G.neighborSet v).ncard = 4) :=
  rfl

/-- Characterization of `IsLattice4Graph` in terms of `SimpleGraph.IsRegularOfDegree 4` for locally
finite graphs. -/
@[simp, grind =]
theorem isLattice4Graph_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] :
    IsLattice4Graph G ↔ G.Connected ∧ G.IsRegularOfDegree 4 := by
  simp [isLattice4Graph_def, SimpleGraph.IsRegularOfDegree]

/-- Every nonempty finite `d`-regular simple graph has adjacency spectral radius `(d : ℝ)`,
witnessed by the strictly positive all-ones Perron eigenvector. -/
theorem adjSpectralRadius_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d) :
    G.adjSpectralRadius = (d : ℝ) := by
  let v : V → ℝ := Function.const V 1
  have hA : ∀ i j : V, 0 ≤ (G.adjMatrix ℝ) i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hv : ∀ i : V, 0 < v i := fun _ ↦ zero_lt_one
  have hAv : G.adjMatrix ℝ *ᵥ v = (d : ℝ) • v := by
    ext i
    simp [v, hG i]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA hv hAv

/-- Every finite `IsLattice4Graph` has adjacency spectral radius `4`. -/
theorem IsLattice4Graph.adjSpectralRadius_eq_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsLattice4Graph G) :
    G.adjSpectralRadius = 4 := by
  rw [isLattice4Graph_iff] at hG
  have : Nonempty V := hG.1.nonempty
  simpa using adjSpectralRadius_of_isRegularOfDegree hG.2

/-- Every finite `IsLattice4Graph` has empirical degree distribution concentrated at `k = 4`. -/
theorem IsLattice4Graph.degreeFraction_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsLattice4Graph G) (k : ℕ) :
    degreeFraction G k = if k = 4 then 1 else 0 := by
  classical
  rw [isLattice4Graph_iff] at hG
  have : Nonempty V := hG.1.nonempty
  exact degreeFraction_of_isRegularOfDegree hG.2 k

/-- For every `n ≥ 3`, the cycle graph `SimpleGraph.cycleGraph n` has adjacency spectral radius
`2`. -/
theorem adjSpectralRadius_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).adjSpectralRadius = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  have hreg : (SimpleGraph.cycleGraph (m + 3)).IsRegularOfDegree 2 :=
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  simpa using adjSpectralRadius_of_isRegularOfDegree hreg

/-- Canonical 2D discrete torus graph on `ZMod m × ZMod ℓ` connecting nearest horizontal and
vertical grid neighbors modulo `(m, ℓ)`. -/
def torusLattice4 (m ℓ : ℕ) : SimpleGraph (ZMod m × ZMod ℓ) where
  Adj u v :=
    u ≠ v ∧ (((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨h1.symm, h2.symm⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨h1.symm, h2.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `torusLattice4 m ℓ`. -/
instance instDecidableRelTorusLattice4Adj (m ℓ : ℕ) :
    DecidableRel (torusLattice4 m ℓ).Adj := fun u v ↦
  inferInstanceAs <| Decidable <|
    u ≠ v ∧ (((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)))

/-- Characterization of adjacency in `torusLattice4 m ℓ`. -/
@[simp, grind =]
theorem torusLattice4_adj {m ℓ : ℕ} {u v : ZMod m × ZMod ℓ} :
    (torusLattice4 m ℓ).Adj u v ↔
      u ≠ v ∧ (((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.2 = v.2) ∨
        (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2))) :=
  Iff.rfl

private lemma reachable_torusLattice4_add_fst {m ℓ : ℕ} (x : ZMod m) (y : ZMod ℓ) :
    ∀ k : ℕ, (torusLattice4 m ℓ).Reachable (x, y) (x + (k : ZMod m), y)
  | 0 => by simp
  | k + 1 => by
    let u : ZMod m × ZMod ℓ := (x + (k : ZMod m), y)
    let v : ZMod m × ZMod ℓ := (x + ((k + 1 : ℕ) : ZMod m), y)
    have hstep : (torusLattice4 m ℓ).Reachable u v := by
      by_cases huv : u = v
      · rw [huv]
      · refine SimpleGraph.Adj.reachable ⟨huv, Or.inl ⟨Or.inl ?_, rfl⟩⟩
        simp [u, v, Nat.cast_add, add_assoc]
    exact (reachable_torusLattice4_add_fst x y k).trans hstep

private lemma reachable_torusLattice4_add_snd {m ℓ : ℕ} (x : ZMod m) (y : ZMod ℓ) :
    ∀ k : ℕ, (torusLattice4 m ℓ).Reachable (x, y) (x, y + (k : ZMod ℓ))
  | 0 => by simp
  | k + 1 => by
    let u : ZMod m × ZMod ℓ := (x, y + (k : ZMod ℓ))
    let v : ZMod m × ZMod ℓ := (x, y + ((k + 1 : ℕ) : ZMod ℓ))
    have hstep : (torusLattice4 m ℓ).Reachable u v := by
      by_cases huv : u = v
      · rw [huv]
      · refine SimpleGraph.Adj.reachable ⟨huv, Or.inr ⟨rfl, Or.inl ?_⟩⟩
        simp [u, v, Nat.cast_add, add_assoc]
    exact (reachable_torusLattice4_add_snd x y k).trans hstep

/-- For all positive dimensions `m, ℓ` (`[NeZero m] [NeZero ℓ]`), the 2D discrete torus
`torusLattice4 m ℓ` is connected. -/
theorem connected_torusLattice4 {m ℓ : ℕ} [NeZero m] [NeZero ℓ] :
    (torusLattice4 m ℓ).Connected where
  preconnected := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    have h1 := reachable_torusLattice4_add_fst (ℓ := ℓ) x₁ y₁ (x₂ - x₁).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h1
    have h2 := reachable_torusLattice4_add_snd (m := m) x₂ y₁ (y₂ - y₁).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h2
    exact h1.trans h2
  nonempty := ⟨(0, 0)⟩

private lemma zmod_one_ne_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h0
  have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h0)
  have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  omega

private lemma zmod_one_ne_neg_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := by
  intro hneg
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have h11 : ((2 : ℕ) : ZMod n) = (1 : ZMod n) + 1 := by norm_num
    rw [h11]
    nth_rw 1 [hneg]
    exact neg_add_cancel 1
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For dimensions `3 ≤ m` and `3 ≤ ℓ`, every vertex of `torusLattice4 m ℓ` has 4 distinct lattice
neighbors `(x ± 1, y)` and `(x, y ± 1)`, so `torusLattice4 m ℓ` is 4-regular. -/
theorem isRegularOfDegree_torusLattice4 {m ℓ : ℕ} [NeZero m] [NeZero ℓ]
    (hm : 3 ≤ m) (hℓ : 3 ≤ ℓ) :
    (torusLattice4 m ℓ).IsRegularOfDegree 4 := by
  have hm1 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero_of_three_le hm
  have hm2 : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one_of_three_le hm
  have hℓ1 : (1 : ZMod ℓ) ≠ 0 := zmod_one_ne_zero_of_three_le hℓ
  have hℓ2 : (1 : ZMod ℓ) ≠ -1 := zmod_one_ne_neg_one_of_three_le hℓ
  rintro ⟨x, y⟩
  have hnb :
      (torusLattice4 m ℓ).neighborFinset (x, y) =
        {(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)} := by
    ext ⟨vx, vy⟩
    simp only [SimpleGraph.mem_neighborFinset, torusLattice4_adj, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, ⟨h1 | h1, rfl⟩ | ⟨rfl, h2 | h2⟩⟩
      · exact Or.inl ⟨h1.symm, rfl⟩
      · exact Or.inr (Or.inl ⟨eq_sub_iff_add_eq.mpr h1, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, eq_sub_iff_add_eq.mpr h2⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨fun h ↦ hm1 ?_, Or.inl ⟨Or.inl rfl, rfl⟩⟩
        have hx : x = x + 1 := (Prod.mk.inj h).1
        have hsub : (1 : ZMod m) = (x + 1) - x := by ring
        rw [← hx, sub_self] at hsub
        exact hsub
      · refine ⟨fun h ↦ hm1 ?_, Or.inl ⟨Or.inr (sub_add_cancel x 1), rfl⟩⟩
        have hx : x = x - 1 := (Prod.mk.inj h).1
        have hsub : (1 : ZMod m) = x - (x - 1) := by ring
        rw [← hx, sub_self] at hsub
        exact hsub
      · refine ⟨fun h ↦ hℓ1 ?_, Or.inr ⟨rfl, Or.inl rfl⟩⟩
        have hy : y = y + 1 := (Prod.mk.inj h).2
        have hsub : (1 : ZMod ℓ) = (y + 1) - y := by ring
        rw [← hy, sub_self] at hsub
        exact hsub
      · refine ⟨fun h ↦ hℓ1 ?_, Or.inr ⟨rfl, Or.inr (sub_add_cancel y 1)⟩⟩
        have hy : y = y - 1 := (Prod.mk.inj h).2
        have hsub : (1 : ZMod ℓ) = y - (y - 1) := by ring
        rw [← hy, sub_self] at hsub
        exact hsub
  rw [SimpleGraph.degree, hnb]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton, Prod.mk.injEq, true_and]
    intro hy
    have hsub : (1 : ZMod ℓ) - (-1) = (y + 1) - (y - 1) := by ring
    rw [hy, sub_self] at hsub
    exact hℓ2 (sub_eq_zero.mp hsub)
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨hx, -⟩ | ⟨hx, -⟩)
    · have hsub : (1 : ZMod m) = x - (x - 1) := by ring
      rw [hx, sub_self] at hsub
      exact hm1 hsub
    · have hsub : (1 : ZMod m) = x - (x - 1) := by ring
      rw [hx, sub_self] at hsub
      exact hm1 hsub
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩)
    · have hsub : (1 : ZMod m) - (-1) = (x + 1) - (x - 1) := by ring
      rw [hx, sub_self] at hsub
      exact hm2 (sub_eq_zero.mp hsub)
    · have hsub : (1 : ZMod m) = (x + 1) - x := by ring
      rw [hx, sub_self] at hsub
      exact hm1 hsub
    · have hsub : (1 : ZMod m) = (x + 1) - x := by ring
      rw [hx, sub_self] at hsub
      exact hm1 hsub

/-- For dimensions `3 ≤ m` and `3 ≤ ℓ`, `torusLattice4 m ℓ` is a genuine `IsLattice4Graph`
model. -/
theorem isLattice4Graph_torusLattice4 {m ℓ : ℕ} [NeZero m] [NeZero ℓ]
    (hm : 3 ≤ m) (hℓ : 3 ≤ ℓ) :
    IsLattice4Graph (torusLattice4 m ℓ) :=
  isLattice4Graph_iff.mpr ⟨connected_torusLattice4, isRegularOfDegree_torusLattice4 hm hℓ⟩

/-- For dimensions `3 ≤ m` and `3 ≤ ℓ`, the 2D discrete torus `torusLattice4 m ℓ` has adjacency
spectral radius `4`. -/
theorem adjSpectralRadius_torusLattice4 {m ℓ : ℕ} [NeZero m] [NeZero ℓ]
    (hm : 3 ≤ m) (hℓ : 3 ≤ ℓ) :
    (torusLattice4 m ℓ).adjSpectralRadius = 4 :=
  (isLattice4Graph_torusLattice4 hm hℓ).adjSpectralRadius_eq_four

/-- Sharpness of the `3 ≤ m` bound: when `m = 2` and `ℓ = 3`, horizontal wrap-around collapses
`(0 + 1, 0) = (0 - 1, 0)` in `ZMod 2 × ZMod 3`, so `torusLattice4 2 3` is 3-regular rather than
4-regular. -/
theorem not_isRegularOfDegree_four_torusLattice4_two_three :
    ¬ (torusLattice4 2 3).IsRegularOfDegree 4 := by
  intro hreg
  have hdeg := hreg (0, 0)
  have h3 : (torusLattice4 2 3).degree (0, 0) = 3 := by decide
  omega

end Lattice4Graphs

end Papers.arxiv_2101_00526
