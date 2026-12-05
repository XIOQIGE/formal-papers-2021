module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Nuckchady, "SIS/R model on Bi-Uniform
   Hypergraph", arXiv:2112.15427 (v1), https://arxiv.org/abs/2112.15427. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15427.Defs
public import PaperLib.Combinatorics.Hypergraph.FractionalDuality
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bi-Uniform Hypergraphs, Arctan Infection Rate, and Closed SISR Mean-Field ODE

Formalization of bi-uniform hypergraphs `(V, H ∪ W)`, the nonlinear `arctan` infection rate,
incidence-matrix identities for `J`, homogeneous-edge mean-field closure with covariance and Dirac
exactness, and the closed three-compartment SISR mean-field ODE system using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_15427.BiUniformHypergraph`: bi-uniform hypergraphs built from two disjoint
  uniform finpartitions `hPart` (size `dH`) and `wPart` (size `dW`) of `Finset.univ` with
  `dH ≤ dW`, plus `BiUniformHypergraph.ofStrictLt`, `BiUniformHypergraph.toHypergraph`,
  divisibility of `Fintype.card V` by `dH` and `dW`, degree `2`, and `sisrTotalSI` / `sisTotalSI`
  decompositions.
* `Papers.arxiv_2112_15427.arctanRate`: nonlinear infection weight
  `dW * Real.arctan (Real.pi * x / (2 * (dW - 1)))`, with monotonicity, bounds, special values,
  and derivative.
* `Papers.arxiv_2112_15427.sisrSusceptibleInEdge`,
  `Papers.arxiv_2112_15427.sisrInfectedVec`, `Papers.arxiv_2112_15427.sisrSusceptibleVec`:
  incidence-matrix identities for `Hypergraph.incidenceMatrix v e`, Poisson step probabilities, and
  deactivated node counts.
* `Papers.arxiv_2112_15427.finiteExpectation`, `Papers.arxiv_2112_15427.finiteCovariance`,
  `Papers.arxiv_2112_15427.sisrExpectedSI_homogeneous_eq_expected_prod`: exact homogeneous-edge
  reduction, covariance decomposition `E[S * g(I)] = E[S] * E[g(I)] + Cov(S, g(I))`, and Dirac
  factorization.
* `Papers.arxiv_2112_15427.sisrMeanFieldRHS`: closed three-compartment SISR mean-field vector
  field, conservation law, SIS (`β = 0`) and SIR (`γ = 0`) limits, and steady-state
  characterization `sisrMeanFieldRHS = 0 ↔ i = 0` for `β > 0`, `f 0 = 0`.
* `Papers.arxiv_2112_15427.fin6BiUniform`: explicit non-vacuity witness on `Fin 6` with `dH = 2`
  and `dW = 3`.

## Source correspondence

* `Paperarxiv.tex:210-215`: `BiUniformHypergraph`, `BiUniformHypergraph.ofStrictLt`,
  `BiUniformHypergraph.dH_dvd_card`, `BiUniformHypergraph.dW_dvd_card`,
  `BiUniformHypergraph.degree_toHypergraph`, `BiUniformHypergraph.sisrTotalSI_eq`.
* `Paperarxiv.tex:218`: `arctanRate` and its analytic properties.
* `Paperarxiv.tex:222-228`: `sisrExpectedSI_homogeneous_eq_expected_prod`,
  `expected_sisrSusceptible_mul_eq_add_covariance`, and Dirac closure equality.
* `Paperarxiv.tex:232-236`: `sisrInfectedVec`, `sisrSusceptibleVec`, incidence-matrix identities,
  Poisson infection probability equality, and deactivated node count identity.
* `Paperarxiv.tex:240`: `sisrMeanFieldRHS`, conservation, SIS/SIR limits, and steady-state
  characterization.

## Formalization Notes

At `Paperarxiv.tex:240`, the steady-state remark suggests `[I] = 0, [S] = 0, [D] = N` is always
the steady state for positive `β` and `γ`; as shown by `sisrMeanFieldRHS_eq_zero_iff` and
`sisrMeanFieldRHS_equilibrium_line`, whenever `β > 0` and `f 0 = 0` every point `(s, 0, N - s)`
with `[I] = 0` is an equilibrium of the closed mean-field vector field.
-/

namespace Papers.arxiv_2112_15427

open Hypergraph
open scoped BigOperators Matrix

public section

/-! ### 1. Bi-uniform hypergraphs and hyperedge decomposition -/

/-- A bi-uniform hypergraph on a finite vertex type `V`, given by two disjoint uniform
partitions `hPart` (part size `dH`) and `wPart` (part size `dW`) of `Finset.univ` with `dH ≤ dW`.
-/
@[ext]
structure BiUniformHypergraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- First uniform partition of the vertex set into hyperedges of cardinality `dH`. -/
  hPart : Finpartition (Finset.univ : Finset V)
  /-- Second uniform partition of the vertex set into hyperedges of cardinality `dW`. -/
  wPart : Finpartition (Finset.univ : Finset V)
  /-- Cardinality of every hyperedge in `hPart`. -/
  dH : ℕ
  /-- Cardinality of every hyperedge in `wPart`. -/
  dW : ℕ
  /-- Uniformity of `hPart`. -/
  hSize : ∀ h ∈ hPart.parts, h.card = dH
  /-- Uniformity of `wPart`. -/
  wSize : ∀ w ∈ wPart.parts, w.card = dW
  /-- Disjointness of the two edge families. -/
  disjointParts : Disjoint hPart.parts wPart.parts
  /-- Ordering of the two uniform hyperedge sizes. -/
  rankLe : dH ≤ dW

namespace BiUniformHypergraph

section Structural

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Construct a `BiUniformHypergraph` when `dH < dW`, automatically deriving disjointness of
`hPart.parts` and `wPart.parts` from their distinct part cardinalities. -/
def ofStrictLt (hPart wPart : Finpartition (Finset.univ : Finset V)) (dH dW : ℕ)
    (hSize : ∀ h ∈ hPart.parts, h.card = dH) (wSize : ∀ w ∈ wPart.parts, w.card = dW)
    (hlt : dH < dW) : BiUniformHypergraph V where
  hPart := hPart
  wPart := wPart
  dH := dH
  dW := dW
  hSize := hSize
  wSize := wSize
  disjointParts := Finset.disjoint_left.mpr fun s hsH hsW ↦ by
    have h1 := hSize s hsH
    have h2 := wSize s hsW
    omega
  rankLe := hlt.le

@[simp]
theorem ofStrictLt_hPart (hPart wPart : Finpartition (Finset.univ : Finset V)) (dH dW : ℕ)
    (hSize : ∀ h ∈ hPart.parts, h.card = dH) (wSize : ∀ w ∈ wPart.parts, w.card = dW)
    (hlt : dH < dW) : (ofStrictLt hPart wPart dH dW hSize wSize hlt).hPart = hPart := (rfl)

@[simp]
theorem ofStrictLt_wPart (hPart wPart : Finpartition (Finset.univ : Finset V)) (dH dW : ℕ)
    (hSize : ∀ h ∈ hPart.parts, h.card = dH) (wSize : ∀ w ∈ wPart.parts, w.card = dW)
    (hlt : dH < dW) : (ofStrictLt hPart wPart dH dW hSize wSize hlt).wPart = wPart := (rfl)

@[simp]
theorem ofStrictLt_dH (hPart wPart : Finpartition (Finset.univ : Finset V)) (dH dW : ℕ)
    (hSize : ∀ h ∈ hPart.parts, h.card = dH) (wSize : ∀ w ∈ wPart.parts, w.card = dW)
    (hlt : dH < dW) : (ofStrictLt hPart wPart dH dW hSize wSize hlt).dH = dH := (rfl)

@[simp]
theorem ofStrictLt_dW (hPart wPart : Finpartition (Finset.univ : Finset V)) (dH dW : ℕ)
    (hSize : ∀ h ∈ hPart.parts, h.card = dH) (wSize : ∀ w ∈ wPart.parts, w.card = dW)
    (hlt : dH < dW) : (ofStrictLt hPart wPart dH dW hSize wSize hlt).dW = dW := (rfl)

/-- The number of `h`-parts times `dH` equals `Fintype.card V`. -/
theorem hParts_card_mul (B : BiUniformHypergraph V) :
    B.hPart.parts.card * B.dH = Fintype.card V := by
  have hsum := B.hPart.sum_card_parts
  have hcongr : ∑ h ∈ B.hPart.parts, h.card = ∑ _h ∈ B.hPart.parts, B.dH :=
    Finset.sum_congr rfl fun h hh ↦ B.hSize h hh
  rw [hcongr, Finset.sum_const, smul_eq_mul] at hsum
  simpa [Finset.card_univ] using hsum

/-- The number of `w`-parts times `dW` equals `Fintype.card V`. -/
theorem wParts_card_mul (B : BiUniformHypergraph V) :
    B.wPart.parts.card * B.dW = Fintype.card V := by
  have hsum := B.wPart.sum_card_parts
  have hcongr : ∑ w ∈ B.wPart.parts, w.card = ∑ _w ∈ B.wPart.parts, B.dW :=
    Finset.sum_congr rfl fun w hw ↦ B.wSize w hw
  rw [hcongr, Finset.sum_const, smul_eq_mul] at hsum
  simpa [Finset.card_univ] using hsum

/-- The `h`-edge size `dH` divides `Fintype.card V`. -/
theorem dH_dvd_card (B : BiUniformHypergraph V) : B.dH ∣ Fintype.card V :=
  ⟨B.hPart.parts.card, by rw [← B.hParts_card_mul, mul_comm]⟩

/-- The `w`-edge size `dW` divides `Fintype.card V`. -/
theorem dW_dvd_card (B : BiUniformHypergraph V) : B.dW ∣ Fintype.card V :=
  ⟨B.wPart.parts.card, by rw [← B.wParts_card_mul, mul_comm]⟩

/-- When `V` is nonempty, every `h`-edge has positive cardinality `0 < B.dH`. -/
theorem dH_pos [Nonempty V] (B : BiUniformHypergraph V) : 0 < B.dH := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv_mem : B.hPart.part v ∈ B.hPart.parts := B.hPart.part_mem.mpr (Finset.mem_univ v)
  have hv_ne : (B.hPart.part v).Nonempty := B.hPart.part_nonempty.mpr (Finset.mem_univ v)
  rw [← B.hSize (B.hPart.part v) hv_mem]
  exact hv_ne.card_pos

/-- When `V` is nonempty, every `w`-edge has positive cardinality `0 < B.dW`. -/
theorem dW_pos [Nonempty V] (B : BiUniformHypergraph V) : 0 < B.dW :=
  lt_of_lt_of_le B.dH_pos B.rankLe

/-- Underlying `Hypergraph V` with vertex set `Set.univ` and edge set `H ∪ W`. -/
def toHypergraph (B : BiUniformHypergraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet :=
    ((fun s : Finset V ↦ (s : Set V)) '' (B.hPart.parts : Set (Finset V))) ∪
      ((fun s : Finset V ↦ (s : Set V)) '' (B.wPart.parts : Set (Finset V)))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp]
theorem toHypergraph_vertexSet (B : BiUniformHypergraph V) :
    V(B.toHypergraph) = Set.univ := (rfl)

theorem toHypergraph_edgeSet (B : BiUniformHypergraph V) :
    E(B.toHypergraph) =
      ((fun s : Finset V ↦ (s : Set V)) '' (B.hPart.parts : Set (Finset V))) ∪
        ((fun s : Finset V ↦ (s : Set V)) '' (B.wPart.parts : Set (Finset V))) := (rfl)

@[simp]
theorem mem_toHypergraph_edgeSet_iff (B : BiUniformHypergraph V) {e : Set V} :
    e ∈ E(B.toHypergraph) ↔
      (∃ h ∈ B.hPart.parts, (h : Set V) = e) ∨
        (∃ w ∈ B.wPart.parts, (w : Set V) = e) := by
  rw [toHypergraph_edgeSet, Set.mem_union, Set.mem_image, Set.mem_image]
  simp only [Finset.mem_coe]

/-- Every vertex `v` belongs to a unique `h`-part of `B`. -/
theorem existsUnique_hPart_mem (B : BiUniformHypergraph V) (v : V) :
    ∃! h, h ∈ B.hPart.parts ∧ v ∈ h :=
  B.hPart.existsUnique_mem (Finset.mem_univ v)

/-- Every vertex `v` belongs to a unique `w`-part of `B`. -/
theorem existsUnique_wPart_mem (B : BiUniformHypergraph V) (v : V) :
    ∃! w, w ∈ B.wPart.parts ∧ v ∈ w :=
  B.wPart.existsUnique_mem (Finset.mem_univ v)

/-- For every vertex `v`, its `h`-part and `w`-part are distinct finsets. -/
theorem hPart_ne_wPart (B : BiUniformHypergraph V) (v : V) :
    B.hPart.part v ≠ B.wPart.part v := by
  have hh : B.hPart.part v ∈ B.hPart.parts := B.hPart.part_mem.mpr (Finset.mem_univ v)
  have hw : B.wPart.part v ∈ B.wPart.parts := B.wPart.part_mem.mpr (Finset.mem_univ v)
  exact fun heq ↦ Finset.disjoint_left.mp B.disjointParts hh (heq ▸ hw)

/-- For every vertex `v`, its `h`-edge and `w`-edge are distinct sets. -/
theorem coe_hPart_ne_coe_wPart (B : BiUniformHypergraph V) (v : V) :
    (B.hPart.part v : Set V) ≠ (B.wPart.part v : Set V) :=
  Finset.coe_injective.ne (B.hPart_ne_wPart v)

/-- Every vertex `v` is incident to exactly the two hyperedges `B.hPart.part v` and
`B.wPart.part v`. -/
@[simp]
theorem incEdges_toHypergraph (B : BiUniformHypergraph V) (v : V) :
    B.toHypergraph.incEdges v = {(B.hPart.part v : Set V), (B.wPart.part v : Set V)} := by
  ext e
  rw [Hypergraph.mem_incEdges_iff, mem_toHypergraph_edgeSet_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨(⟨h, hh, rfl⟩ | ⟨w, hw, rfl⟩), hv⟩
    · left
      rw [B.hPart.part_eq_of_mem hh hv]
    · right
      rw [B.wPart.part_eq_of_mem hw hv]
  · intro he
    rcases he with rfl | rfl
    · refine ⟨Or.inl ⟨B.hPart.part v, B.hPart.part_mem.mpr (Finset.mem_univ v), rfl⟩, ?_⟩
      exact B.hPart.mem_part (Finset.mem_univ v)
    · refine ⟨Or.inr ⟨B.wPart.part v, B.wPart.part_mem.mpr (Finset.mem_univ v), rfl⟩, ?_⟩
      exact B.wPart.mem_part (Finset.mem_univ v)

/-- The finite set of hyperedges incident to `v` in `B.toHypergraph` is the two-element finset
`{(B.hPart.part v : Set V), (B.wPart.part v : Set V)}`. -/
@[simp]
theorem incEdgeFinset_toHypergraph (B : BiUniformHypergraph V) (v : V) :
    incEdgeFinset B.toHypergraph v = {(B.hPart.part v : Set V), (B.wPart.part v : Set V)} := by
  ext e
  rw [mem_incEdgeFinset, ← Hypergraph.mem_incEdges_iff, incEdges_toHypergraph]
  simp

/-- Every vertex in a bi-uniform hypergraph has degree `2`. -/
@[simp]
theorem degree_toHypergraph (B : BiUniformHypergraph V) (v : V) :
    B.toHypergraph.degree v = 2 := by
  rw [Hypergraph.degree_def, incEdges_toHypergraph]
  exact Set.ncard_pair (B.coe_hPart_ne_coe_wPart v)

/-- Per-node SISR infection rate decomposition on a bi-uniform hypergraph. -/
theorem sisrNodeInfectionRate_eq (B : BiUniformHypergraph V) (f : ℤ → ℝ) (τ : ℝ)
    (σ : V → SISRState) (v : V) :
    sisrNodeInfectionRate B.toHypergraph f τ σ v =
      τ * (f (sisrInfectedInEdge σ (B.wPart.part v : Set V) : ℤ) +
        f (sisrInfectedInEdge σ (B.hPart.part v : Set V) : ℤ)) := by
  rw [sisrNodeInfectionRate_def, incEdgeFinset_toHypergraph,
    Finset.sum_pair (B.coe_hPart_ne_coe_wPart v), add_comm]

/-- Per-node SIS infection rate decomposition on a bi-uniform hypergraph. -/
theorem sisNodeInfectionRate_eq (B : BiUniformHypergraph V) (f : ℤ → ℝ) (τ : ℝ)
    (σ : V → SISState) (v : V) :
    sisNodeInfectionRate B.toHypergraph f τ σ v =
      τ * (f (sisInfectedInEdge σ (B.wPart.part v : Set V) : ℤ) +
        f (sisInfectedInEdge σ (B.hPart.part v : Set V) : ℤ)) := by
  rw [sisNodeInfectionRate_def, incEdgeFinset_toHypergraph,
    Finset.sum_pair (B.coe_hPart_ne_coe_wPart v), add_comm]

/-- Total SISR infection weight `sisrTotalSI` decomposes as a sum over susceptible nodes of the
sum of `w`-edge and `h`-edge infection weights. -/
theorem sisrTotalSI_eq (B : BiUniformHypergraph V) (f : ℤ → ℝ) (σ : V → SISRState) :
    sisrTotalSI B.toHypergraph f σ =
      ∑ v : V, if σ v = .S then
        f (sisrInfectedInEdge σ (B.wPart.part v : Set V) : ℤ) +
          f (sisrInfectedInEdge σ (B.hPart.part v : Set V) : ℤ)
      else 0 := by
  rw [sisrTotalSI_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs
  · rw [incEdgeFinset_toHypergraph, Finset.sum_pair (B.coe_hPart_ne_coe_wPart v), add_comm]
  · rfl

/-- Total SIS infection weight `sisTotalSI` decomposes as a sum over susceptible nodes of the sum
of `w`-edge and `h`-edge infection weights. -/
theorem sisTotalSI_eq (B : BiUniformHypergraph V) (f : ℤ → ℝ) (σ : V → SISState) :
    sisTotalSI B.toHypergraph f σ =
      ∑ v : V, if σ v = .S then
        f (sisInfectedInEdge σ (B.wPart.part v : Set V) : ℤ) +
          f (sisInfectedInEdge σ (B.hPart.part v : Set V) : ℤ)
      else 0 := by
  rw [sisTotalSI_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs
  · rw [incEdgeFinset_toHypergraph, Finset.sum_pair (B.coe_hPart_ne_coe_wPart v), add_comm]
  · rfl

end Structural

end BiUniformHypergraph

/-! ### 2. Nonlinear arctan infection rate -/

/-- Nonlinear infection rate function `dW * arctan (π * x / (2 * (dW - 1)))`. -/
noncomputable def arctanRate (dW x : ℝ) : ℝ :=
  dW * Real.arctan (Real.pi * x / (2 * (dW - 1)))

theorem arctanRate_def (dW x : ℝ) :
    arctanRate dW x = dW * Real.arctan (Real.pi * x / (2 * (dW - 1))) := (rfl)

@[simp]
theorem arctanRate_zero (dW : ℝ) : arctanRate dW 0 = 0 := by
  simp [arctanRate_def]

/-- Nonnegativity of `arctanRate dW x` for `1 < dW` and `0 ≤ x`. -/
theorem arctanRate_nonneg {dW x : ℝ} (hd : 1 < dW) (hx : 0 ≤ x) : 0 ≤ arctanRate dW x := by
  rw [arctanRate_def]
  have hd0 : 0 ≤ dW := by linarith
  have hden : 0 < 2 * (dW - 1) := by linarith
  refine mul_nonneg hd0 (Real.arctan_nonneg.mpr ?_)
  exact div_nonneg (mul_nonneg Real.pi_pos.le hx) hden.le

/-- Strict positivity of `arctanRate dW x` for `1 < dW` and `0 < x`. -/
theorem arctanRate_pos {dW x : ℝ} (hd : 1 < dW) (hx : 0 < x) : 0 < arctanRate dW x := by
  rw [arctanRate_def]
  have hd0 : 0 < dW := by linarith
  have hden : 0 < 2 * (dW - 1) := by linarith
  refine mul_pos hd0 (Real.arctan_pos.mpr ?_)
  exact div_pos (mul_pos Real.pi_pos hx) hden

/-- Strict monotonicity of `arctanRate dW` on `ℝ` whenever `1 < dW`. -/
theorem strictMono_arctanRate {dW : ℝ} (hd : 1 < dW) : StrictMono (arctanRate dW) := by
  intro x y hxy
  rw [arctanRate_def, arctanRate_def]
  have hd0 : 0 < dW := by linarith
  have hden : 0 < 2 * (dW - 1) := by linarith
  refine mul_lt_mul_of_pos_left (Real.arctan_strictMono ?_) hd0
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy Real.pi_pos) hden

/-- Strict monotonicity of `arctanRate dW` on any subset `s : Set ℝ` whenever `1 < dW`. -/
theorem strictMonoOn_arctanRate {dW : ℝ} (hd : 1 < dW) (s : Set ℝ) :
    StrictMonoOn (arctanRate dW) s :=
  (strictMono_arctanRate hd).strictMonoOn s

/-- Strict upper bound `|arctanRate dW x| < dW * (π / 2)` for `0 < dW`. -/
theorem abs_arctanRate_lt {dW : ℝ} (hd : 0 < dW) (x : ℝ) :
    |arctanRate dW x| < dW * (Real.pi / 2) := by
  rw [arctanRate_def, abs_mul, abs_of_pos hd]
  have harc : |Real.arctan (Real.pi * x / (2 * (dW - 1)))| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  exact mul_lt_mul_of_pos_left harc hd

/-- Upper bound `arctanRate dW x < dW * (π / 2)` for `0 < dW`. -/
theorem arctanRate_lt_mul_pi_div_two {dW : ℝ} (hd : 0 < dW) (x : ℝ) :
    arctanRate dW x < dW * (Real.pi / 2) :=
  (le_abs_self _).trans_lt (abs_arctanRate_lt hd x)

/-- Exact evaluation at `x = dW - 1`: for `dW ≠ 1`, `arctanRate dW (dW - 1) = dW * arctan (π / 2)`.
-/
theorem arctanRate_sub_one {dW : ℝ} (hd : dW ≠ 1) :
    arctanRate dW (dW - 1) = dW * Real.arctan (Real.pi / 2) := by
  have hsub : dW - 1 ≠ 0 := sub_ne_zero.mpr hd
  rw [arctanRate_def]
  congr 2
  field_simp [hsub]

/-- Exact evaluation giving `dW * (π / 4)` occurs at `x = 2 * (dW - 1) / π` when `dW ≠ 1`. -/
theorem arctanRate_eq_mul_pi_div_four {dW : ℝ} (hd : dW ≠ 1) :
    arctanRate dW (2 * (dW - 1) / Real.pi) = dW * (Real.pi / 4) := by
  have hsub : dW - 1 ≠ 0 := sub_ne_zero.mpr hd
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [arctanRate_def]
  have harg : Real.pi * (2 * (dW - 1) / Real.pi) / (2 * (dW - 1)) = 1 := by
    field_simp [hsub, hpi]
  rw [harg, Real.arctan_one]

/-- Note that `arctanRate dW (dW - 1) ≠ dW * (π / 4)` whenever `dW ≠ 0` and `dW ≠ 1`, because
`Real.pi / 2 ≠ 1`. -/
theorem arctanRate_sub_one_ne_mul_pi_div_four {dW : ℝ} (hd0 : dW ≠ 0) (hd1 : dW ≠ 1) :
    arctanRate dW (dW - 1) ≠ dW * (Real.pi / 4) := by
  rw [arctanRate_sub_one hd1]
  intro heq
  have harc : Real.arctan (Real.pi / 2) = Real.pi / 4 := mul_left_cancel₀ hd0 heq
  rw [Real.arctan_eq_pi_div_four] at harc
  have hpi : Real.pi > 3 := Real.pi_gt_three
  linarith

/-- Derivative of `arctanRate dW` at any `x : ℝ`. -/
theorem hasDerivAt_arctanRate (dW x : ℝ) :
    HasDerivAt (arctanRate dW)
      ((dW * Real.pi / (2 * (dW - 1))) / (1 + (Real.pi * x / (2 * (dW - 1))) ^ 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (Real.pi / (2 * (dW - 1))) * y)
      (Real.pi / (2 * (dW - 1))) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.pi / (2 * (dW - 1)))
  have harg : HasDerivAt (fun y : ℝ ↦ Real.pi * y / (2 * (dW - 1)))
      (Real.pi / (2 * (dW - 1))) x := by
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  have harc := (harg.arctan).const_mul dW
  refine harc.congr_deriv ?_
  ring

/-! ### 3. Incidence matrix `J` identities -/

section IncidenceMatrix

/-- Number of susceptible (`S`) nodes inside hyperedge `h` in SISR state `σ`. -/
noncomputable def sisrSusceptibleInEdge {V : Type*} (σ : V → SISRState) (h : Set V) : ℕ :=
  Set.ncard {v : V | v ∈ h ∧ σ v = .S}

theorem sisrSusceptibleInEdge_def {V : Type*} (σ : V → SISRState) (h : Set V) :
    sisrSusceptibleInEdge σ h = Set.ncard {v : V | v ∈ h ∧ σ v = .S} := (rfl)

/-- Indicator vector `x` of infected (`I`) nodes along a vertex enumeration `v : Fin n → V`. -/
def sisrInfectedVec {V : Type*} {n : ℕ} (v : Fin n → V) (σ : V → SISRState) : Fin n → ℝ :=
  fun i ↦ if σ (v i) = .I then 1 else 0

theorem sisrInfectedVec_def {V : Type*} {n : ℕ} (v : Fin n → V) (σ : V → SISRState) :
    sisrInfectedVec v σ = fun i ↦ if σ (v i) = .I then 1 else 0 := (rfl)

@[simp]
theorem sisrInfectedVec_apply {V : Type*} {n : ℕ} (v : Fin n → V) (σ : V → SISRState)
    (i : Fin n) : sisrInfectedVec v σ i = if σ (v i) = .I then 1 else 0 := (rfl)

/-- Indicator vector `y` of susceptible (`S`) nodes along a vertex enumeration `v : Fin n → V`. -/
def sisrSusceptibleVec {V : Type*} {n : ℕ} (v : Fin n → V) (σ : V → SISRState) : Fin n → ℝ :=
  fun i ↦ if σ (v i) = .S then 1 else 0

theorem sisrSusceptibleVec_def {V : Type*} {n : ℕ} (v : Fin n → V) (σ : V → SISRState) :
    sisrSusceptibleVec v σ = fun i ↦ if σ (v i) = .S then 1 else 0 := (rfl)

@[simp]
theorem sisrSusceptibleVec_apply {V : Type*} {n : ℕ} (v : Fin n → V) (σ : V → SISRState)
    (i : Fin n) : sisrSusceptibleVec v σ i = if σ (v i) = .S then 1 else 0 := (rfl)

/-- For a bijective vertex enumeration `v`, `(x ᵥ* J) j` equals the number of infected nodes in
hyperedge `e j`. -/
theorem sisrInfectedVec_vecMul_incidenceMatrix {V : Type*} {n m : ℕ}
    {v : Fin n → V} (hv : Function.Bijective v) (e : Fin m → Set V) (σ : V → SISRState)
    (j : Fin m) :
    (sisrInfectedVec v σ ᵥ* incidenceMatrix v e) j =
      (sisrInfectedInEdge σ (e j) : ℝ) := by
  classical
  let : Fintype V := Fintype.ofEquiv (Fin n) (Equiv.ofBijective v hv)
  have hsum : (sisrInfectedVec v σ ᵥ* incidenceMatrix v e) j =
      ∑ i : Fin n, if v i ∈ e j ∧ σ (v i) = .I then (1 : ℝ) else 0 := by
    simp only [Matrix.vecMul, dotProduct, sisrInfectedVec_apply, incidenceMatrix_apply,
      Set.indicator_apply, Pi.one_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp_all
  rw [hsum]
  have hbij : ∑ i : Fin n, (if v i ∈ e j ∧ σ (v i) = .I then (1 : ℝ) else 0) =
      ∑ u : V, (if u ∈ e j ∧ σ u = .I then (1 : ℝ) else 0) :=
    Fintype.sum_bijective v hv _ _ fun _ ↦ rfl
  rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, sisrInfectedInEdge_def]
  congr 1
  have hset : ({u : V | u ∈ e j ∧ σ u = .I} : Set V) =
      ↑(Finset.univ.filter (fun u : V ↦ u ∈ e j ∧ σ u = .I)) := by
    ext u; simp
  rw [hset, Set.ncard_coe_finset]

/-- For a bijective vertex enumeration `v`, `(y ᵥ* J) j` equals the number of susceptible nodes in
hyperedge `e j`. -/
theorem sisrSusceptibleVec_vecMul_incidenceMatrix {V : Type*} {n m : ℕ}
    {v : Fin n → V} (hv : Function.Bijective v) (e : Fin m → Set V) (σ : V → SISRState)
    (j : Fin m) :
    (sisrSusceptibleVec v σ ᵥ* incidenceMatrix v e) j =
      (sisrSusceptibleInEdge σ (e j) : ℝ) := by
  classical
  let : Fintype V := Fintype.ofEquiv (Fin n) (Equiv.ofBijective v hv)
  have hsum : (sisrSusceptibleVec v σ ᵥ* incidenceMatrix v e) j =
      ∑ i : Fin n, if v i ∈ e j ∧ σ (v i) = .S then (1 : ℝ) else 0 := by
    simp only [Matrix.vecMul, dotProduct, sisrSusceptibleVec_apply, incidenceMatrix_apply,
      Set.indicator_apply, Pi.one_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp_all
  rw [hsum]
  have hbij : ∑ i : Fin n, (if v i ∈ e j ∧ σ (v i) = .S then (1 : ℝ) else 0) =
      ∑ u : V, (if u ∈ e j ∧ σ u = .S then (1 : ℝ) else 0) :=
    Fintype.sum_bijective v hv _ _ fun _ ↦ rfl
  rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    sisrSusceptibleInEdge_def]
  congr 1
  have hset : ({u : V | u ∈ e j ∧ σ u = .S} : Set V) =
      ↑(Finset.univ.filter (fun u : V ↦ u ∈ e j ∧ σ u = .S)) := by
    ext u; simp
  rw [hset, Set.ncard_coe_finset]

/-- For bijective vertex and edge enumerations `v` and `e`, the matrix-vector product
`(J *ᵥ (fun j ↦ f ((x ᵥ* J) j))) i` equals the sum of `f (N_h(σ))` over edges `h` incident to
`v i`. -/
theorem incidenceMatrix_mulVec_comp_vecMul {V : Type*} [Fintype V] (H : Hypergraph V)
    {n m : ℕ} {v : Fin n → V} (hv : Function.Bijective v) {e : Fin m → Set V}
    (he : Set.BijOn e Set.univ (edgeFinset H : Set (Set V))) (f : ℝ → ℝ) (σ : V → SISRState)
    (i : Fin n) :
    (incidenceMatrix v e *ᵥ
        (fun j ↦ f ((sisrInfectedVec v σ ᵥ* incidenceMatrix v e) j))) i =
      ∑ h ∈ incEdgeFinset H (v i), f (sisrInfectedInEdge σ h : ℝ) := by
  classical
  have hrewrite :
      (incidenceMatrix v e *ᵥ
          (fun j ↦ f ((sisrInfectedVec v σ ᵥ* incidenceMatrix v e) j))) i =
        ∑ j : Fin m, if v i ∈ e j then f (sisrInfectedInEdge σ (e j) : ℝ) else 0 := by
    simp only [Matrix.mulVec, dotProduct, incidenceMatrix_apply, Set.indicator_apply, Pi.one_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sisrInfectedVec_vecMul_incidenceMatrix hv e σ j]
    split_ifs <;> simp
  rw [hrewrite, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ e j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    have hj_mem : v i ∈ e j := (Finset.mem_filter.mp hj).2
    have he_edge : e j ∈ edgeFinset H := he.mapsTo (Set.mem_univ j)
    rw [mem_incEdgeFinset]
    exact ⟨mem_edgeFinset.mp he_edge, hj_mem⟩
  · intro j₁ _ j₂ _ h
    exact he.injOn (Set.mem_univ j₁) (Set.mem_univ j₂) h
  · intro h hh
    rw [mem_incEdgeFinset] at hh
    have hh_edge : h ∈ (edgeFinset H : Set (Set V)) := mem_edgeFinset.mpr hh.1
    obtain ⟨j, _, rfl⟩ := he.surjOn hh_edge
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hh.2⟩, rfl⟩

/-- The incidence-matrix Poisson infection probability `1 - exp (-τ * (J *ᵥ ...) i * δt)` agrees
with `poissonStepProb (sisrNodeInfectionRate H (fun k : ℤ ↦ f k) τ σ (v i)) δt`. -/
theorem poissonStepProb_incidenceMatrix_eq {V : Type*} [Fintype V] (H : Hypergraph V)
    {n m : ℕ} {v : Fin n → V} (hv : Function.Bijective v) {e : Fin m → Set V}
    (he : Set.BijOn e Set.univ (edgeFinset H : Set (Set V))) (f : ℝ → ℝ) (τ : ℝ)
    (σ : V → SISRState) (i : Fin n) (δt : ℝ) :
    1 - Real.exp (-τ *
        (incidenceMatrix v e *ᵥ
          (fun j ↦ f ((sisrInfectedVec v σ ᵥ* incidenceMatrix v e) j))) i * δt) =
      poissonStepProb (sisrNodeInfectionRate H (fun k : ℤ ↦ f k) τ σ (v i)) δt := by
  rw [incidenceMatrix_mulVec_comp_vecMul H hv he f σ i, poissonStepProb_def,
    sisrNodeInfectionRate_def]
  congr 2
  have hcast :
      ∑ h ∈ incEdgeFinset H (v i), f ((sisrInfectedInEdge σ h : ℤ) : ℝ) =
        ∑ h ∈ incEdgeFinset H (v i), f (sisrInfectedInEdge σ h : ℝ) := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp
  rw [hcast]
  ring

/-- Sum of `sisrInfectedVec` equals the integer infected count `sisrInfectedCount σ` cast to `ℝ`.
-/
theorem sum_sisrInfectedVec {V : Type*} [Fintype V] {n : ℕ} {v : Fin n → V}
    (hv : Function.Bijective v) (σ : V → SISRState) :
    ∑ i : Fin n, sisrInfectedVec v σ i = (sisrInfectedCount σ : ℝ) := by
  have hbij : ∑ i : Fin n, sisrInfectedVec v σ i =
      ∑ u : V, (if σ u = .I then (1 : ℝ) else 0) :=
    Fintype.sum_bijective v hv _ _ fun _ ↦ rfl
  rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, sisrInfectedCount_def]

/-- Sum of `sisrSusceptibleVec` equals the integer susceptible count `sisrSusceptibleCount σ` cast
to `ℝ`. -/
theorem sum_sisrSusceptibleVec {V : Type*} [Fintype V] {n : ℕ} {v : Fin n → V}
    (hv : Function.Bijective v) (σ : V → SISRState) :
    ∑ i : Fin n, sisrSusceptibleVec v σ i = (sisrSusceptibleCount σ : ℝ) := by
  have hbij : ∑ i : Fin n, sisrSusceptibleVec v σ i =
      ∑ u : V, (if σ u = .S then (1 : ℝ) else 0) :=
    Fintype.sum_bijective v hv _ _ fun _ ↦ rfl
  rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    sisrSusceptibleCount_def]

/-- The deactivated node count equals `n - ∑ i, (x i + y i)` along any bijective vertex
enumeration `v : Fin n → V`. -/
theorem card_sub_sum_sisrInfectedVec_add_sisrSusceptibleVec {V : Type*} [Fintype V] {n : ℕ}
    {v : Fin n → V} (hv : Function.Bijective v) (σ : V → SISRState) :
    (n : ℝ) - ∑ i : Fin n, (sisrInfectedVec v σ i + sisrSusceptibleVec v σ i) =
      (sisrDeactivatedCount σ : ℝ) := by
  have hcard : n = Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_of_bijective hv
  rw [Finset.sum_add_distrib, sum_sisrInfectedVec hv, sum_sisrSusceptibleVec hv, hcard]
  have hsum : (sisrSusceptibleCount σ : ℝ) + (sisrInfectedCount σ : ℝ) +
      (sisrDeactivatedCount σ : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast sisrCounts_sum_eq_card σ
  linarith

end IncidenceMatrix

/-! ### 4. Mean-field closure and closed SISR ODE system -/

section MeanFieldClosure

/-- Finite expectation `∑ ω, X ω * p ω` on a finite sample space `Ω`. -/
def finiteExpectation {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, X ω * p ω

theorem finiteExpectation_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (X : Ω → ℝ) :
    finiteExpectation p X = ∑ ω : Ω, X ω * p ω := (rfl)

/-- Finite covariance `∑ ω, (X ω - E[X]) * (Y ω - E[Y]) * p ω` on a finite sample space `Ω`. -/
def finiteCovariance {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (X Y : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (X ω - finiteExpectation p X) * (Y ω - finiteExpectation p Y) * p ω

theorem finiteCovariance_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (X Y : Ω → ℝ) :
    finiteCovariance p X Y =
      ∑ ω : Ω, (X ω - finiteExpectation p X) * (Y ω - finiteExpectation p Y) * p ω := (rfl)

/-- Exact covariance decomposition `E[X * Y] = E[X] * E[Y] + Cov(X, Y)` whenever `∑ ω, p ω = 1`.
-/
theorem finiteExpectation_mul_eq_add_finiteCovariance {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hsum : ∑ ω : Ω, p ω = 1) (X Y : Ω → ℝ) :
    finiteExpectation p (fun ω ↦ X ω * Y ω) =
      finiteExpectation p X * finiteExpectation p Y + finiteCovariance p X Y := by
  rw [finiteCovariance_def, finiteExpectation_def]
  set ex := finiteExpectation p X
  set ey := finiteExpectation p Y
  have hexp :
      ∑ ω : Ω, (X ω - ex) * (Y ω - ey) * p ω =
        ∑ ω : Ω, (X ω * Y ω * p ω - ex * (Y ω * p ω) - ey * (X ω * p ω) +
          ex * ey * p ω) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ ω : Ω, Y ω * p ω = ey := (rfl)
  have h2 : ∑ ω : Ω, X ω * p ω = ex := (rfl)
  rw [h1, h2, hsum]
  ring

/-- Covariance decomposition for any probability distribution `hp : IsProbDist p`. -/
theorem finiteExpectation_mul_eq_of_isProbDist {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (X Y : Ω → ℝ) :
    finiteExpectation p (fun ω ↦ X ω * Y ω) =
      finiteExpectation p X * finiteExpectation p Y + finiteCovariance p X Y :=
  finiteExpectation_mul_eq_add_finiteCovariance hp.sum_eq_one X Y

/-- Grouping susceptible vertices collapses `∑ v, if σ v = .S then g (I(σ)) else 0` to
`S(σ) * g (I(σ))`. -/
theorem sum_sisrSusceptible_mul_eq_expected {V : Type*} [Fintype V] [DecidableEq V]
    (p : (V → SISRState) → ℝ) (g : ℝ → ℝ) :
    ∑ σ : V → SISRState,
        (∑ v : V, if σ v = .S then g (sisrInfectedCount σ : ℝ) else 0) * p σ =
      ∑ σ : V → SISRState,
        (sisrSusceptibleCount σ : ℝ) * g (sisrInfectedCount σ : ℝ) * p σ := by
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sisrSusceptibleCount_def]

/-- Exact homogeneous-edge reduction: when the `w`-edge and `h`-edge infected counts in each
supported state `σ` match the homogeneous proportions `(dW - 1) / N * I` and `(dH - 1) / N * I`
under `f`, `sisrExpectedSI` reduces to `E[S * (f((dW - 1)/N * I) + f((dH - 1)/N * I))]`. -/
theorem sisrExpectedSI_homogeneous_eq_expected_prod {V : Type*} [Fintype V] [DecidableEq V]
    (B : BiUniformHypergraph V) (f : ℝ → ℝ) (p : (V → SISRState) → ℝ)
    (hW : ∀ σ, p σ ≠ 0 → ∀ v, σ v = .S →
      f (sisrInfectedInEdge σ (B.wPart.part v : Set V) : ℝ) =
        f (((B.dW : ℝ) - 1) / (Fintype.card V : ℝ) * (sisrInfectedCount σ : ℝ)))
    (hH : ∀ σ, p σ ≠ 0 → ∀ v, σ v = .S →
      f (sisrInfectedInEdge σ (B.hPart.part v : Set V) : ℝ) =
        f (((B.dH : ℝ) - 1) / (Fintype.card V : ℝ) * (sisrInfectedCount σ : ℝ))) :
    sisrExpectedSI B.toHypergraph (fun k : ℤ ↦ f k) p =
      finiteExpectation p (fun σ ↦ (sisrSusceptibleCount σ : ℝ) *
        (f (((B.dW : ℝ) - 1) / (Fintype.card V : ℝ) * (sisrInfectedCount σ : ℝ)) +
          f (((B.dH : ℝ) - 1) / (Fintype.card V : ℝ) * (sisrInfectedCount σ : ℝ)))) := by
  rw [sisrExpectedSI_def, finiteExpectation_def,
    ← sum_sisrSusceptible_mul_eq_expected p fun x ↦
      f (((B.dW : ℝ) - 1) / (Fintype.card V : ℝ) * x) +
        f (((B.dH : ℝ) - 1) / (Fintype.card V : ℝ) * x)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hp0 : p σ = 0
  · simp [hp0]
  · rw [B.sisrTotalSI_eq]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hvS
    · simp only [Int.cast_natCast]
      rw [hW σ hp0 v hvS, hH σ hp0 v hvS]
    · rfl

/-- Exact covariance decomposition of `E[S * g(I)]` into `[S] * E[g(I)] + Cov(S, g(I))`. -/
theorem expected_sisrSusceptible_mul_eq_add_covariance {V : Type*} [Fintype V] [DecidableEq V]
    {p : (V → SISRState) → ℝ} (hp : ProbabilityTheory.IsProbDist p) (g : ℝ → ℝ) :
    finiteExpectation p (fun σ ↦ (sisrSusceptibleCount σ : ℝ) * g (sisrInfectedCount σ : ℝ)) =
      sisrExpectedS p * finiteExpectation p (fun σ ↦ g (sisrInfectedCount σ : ℝ)) +
        finiteCovariance p (fun σ ↦ (sisrSusceptibleCount σ : ℝ))
          (fun σ ↦ g (sisrInfectedCount σ : ℝ)) := by
  simpa [sisrExpectedS_def, finiteExpectation_def] using
    finiteExpectation_mul_eq_of_isProbDist hp
      (fun σ ↦ (sisrSusceptibleCount σ : ℝ)) (fun σ ↦ g (sisrInfectedCount σ : ℝ))

/-- Expectation under a Dirac point-mass distribution evaluates directly at `ω₀`. -/
@[simp]
theorem finiteExpectation_dirac {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ω₀ : Ω) (X : Ω → ℝ) :
    finiteExpectation (fun ω ↦ if ω = ω₀ then (1 : ℝ) else 0) X = X ω₀ := by
  simp [finiteExpectation_def]

/-- Covariance under a Dirac point-mass distribution vanishes identically. -/
@[simp]
theorem finiteCovariance_dirac {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ω₀ : Ω) (X Y : Ω → ℝ) :
    finiteCovariance (fun ω ↦ if ω = ω₀ then (1 : ℝ) else 0) X Y = 0 := by
  simp [finiteCovariance_def]

/-- On a Dirac distribution at `σ₀`, the product expectation equals `[S] * g([I])` with zero
closure error. -/
theorem expected_sisrSusceptible_mul_dirac {V : Type*} [Fintype V] [DecidableEq V]
    (σ₀ : V → SISRState) (g : ℝ → ℝ) :
    let p : (V → SISRState) → ℝ := fun σ ↦ if σ = σ₀ then 1 else 0
    finiteExpectation p (fun σ ↦ (sisrSusceptibleCount σ : ℝ) * g (sisrInfectedCount σ : ℝ)) =
      sisrExpectedS p * g (sisrExpectedI p) := by
  intro p
  have hp : ProbabilityTheory.IsProbDist p := ProbabilityTheory.isProbDist_ite_eq σ₀
  have hI : sisrExpectedI p = (sisrInfectedCount σ₀ : ℝ) := by
    simp [sisrExpectedI_def, p]
  have hg : finiteExpectation p (fun σ ↦ g (sisrInfectedCount σ : ℝ)) =
      g (sisrExpectedI p) := by
    rw [hI]
    exact finiteExpectation_dirac σ₀ fun σ ↦ g (sisrInfectedCount σ : ℝ)
  have hcov : finiteCovariance p (fun σ ↦ (sisrSusceptibleCount σ : ℝ))
      (fun σ ↦ g (sisrInfectedCount σ : ℝ)) = 0 := by
    dsimp only [p]
    exact finiteCovariance_dirac σ₀ _ _
  rw [expected_sisrSusceptible_mul_eq_add_covariance hp g, hg, hcov, add_zero]

/-- On a homogeneous-edge Dirac distribution at `σ₀`, `sisrExpectedSI` equals the closed-form
mean-field product `[S] * (f((dW - 1)/N * [I]) + f((dH - 1)/N * [I]))`. -/
theorem sisrExpectedSI_homogeneous_dirac {V : Type*} [Fintype V] [DecidableEq V]
    (B : BiUniformHypergraph V) (f : ℝ → ℝ) (σ₀ : V → SISRState)
    (hW : ∀ v, σ₀ v = .S →
      f (sisrInfectedInEdge σ₀ (B.wPart.part v : Set V) : ℝ) =
        f (((B.dW : ℝ) - 1) / (Fintype.card V : ℝ) * (sisrInfectedCount σ₀ : ℝ)))
    (hH : ∀ v, σ₀ v = .S →
      f (sisrInfectedInEdge σ₀ (B.hPart.part v : Set V) : ℝ) =
        f (((B.dH : ℝ) - 1) / (Fintype.card V : ℝ) * (sisrInfectedCount σ₀ : ℝ))) :
    let p : (V → SISRState) → ℝ := fun σ ↦ if σ = σ₀ then 1 else 0
    sisrExpectedSI B.toHypergraph (fun k : ℤ ↦ f k) p =
      sisrExpectedS p *
        (f (((B.dW : ℝ) - 1) / (Fintype.card V : ℝ) * sisrExpectedI p) +
          f (((B.dH : ℝ) - 1) / (Fintype.card V : ℝ) * sisrExpectedI p)) := by
  intro p
  rw [sisrExpectedSI_homogeneous_eq_expected_prod B f p
    (fun σ hσ v hvS ↦ by
      have hEq : σ = σ₀ := by by_contra hne; exact hσ (by simp [p, hne])
      subst hEq; exact hW v hvS)
    (fun σ hσ v hvS ↦ by
      have hEq : σ = σ₀ := by by_contra hne; exact hσ (by simp [p, hne])
      subst hEq; exact hH v hvS)]
  exact expected_sisrSusceptible_mul_dirac σ₀ fun x ↦
    f (((B.dW : ℝ) - 1) / (Fintype.card V : ℝ) * x) +
      f (((B.dH : ℝ) - 1) / (Fintype.card V : ℝ) * x)

/-- Closed three-compartment SISR mean-field ODE vector field `(ds/dt, di/dt, dd/dt)`. -/
noncomputable def sisrMeanFieldRHS (f : ℝ → ℝ) (τ γ β N dH dW : ℝ) (s i _d : ℝ) :
    ℝ × ℝ × ℝ :=
  (γ * i - τ * s * (f ((dW - 1) / N * i) + f ((dH - 1) / N * i)),
    τ * s * (f ((dW - 1) / N * i) + f ((dH - 1) / N * i)) - (γ + β) * i,
    β * i)

theorem sisrMeanFieldRHS_def (f : ℝ → ℝ) (τ γ β N dH dW s i d : ℝ) :
    sisrMeanFieldRHS f τ γ β N dH dW s i d =
      (γ * i - τ * s * (f ((dW - 1) / N * i) + f ((dH - 1) / N * i)),
        τ * s * (f ((dW - 1) / N * i) + f ((dH - 1) / N * i)) - (γ + β) * i,
        β * i) := (rfl)

@[simp]
theorem sisrMeanFieldRHS_fst (f : ℝ → ℝ) (τ γ β N dH dW s i d : ℝ) :
    (sisrMeanFieldRHS f τ γ β N dH dW s i d).1 =
      γ * i - τ * s * (f ((dW - 1) / N * i) + f ((dH - 1) / N * i)) := (rfl)

@[simp]
theorem sisrMeanFieldRHS_snd_fst (f : ℝ → ℝ) (τ γ β N dH dW s i d : ℝ) :
    (sisrMeanFieldRHS f τ γ β N dH dW s i d).2.1 =
      τ * s * (f ((dW - 1) / N * i) + f ((dH - 1) / N * i)) - (γ + β) * i := (rfl)

@[simp]
theorem sisrMeanFieldRHS_snd_snd (f : ℝ → ℝ) (τ γ β N dH dW s i d : ℝ) :
    (sisrMeanFieldRHS f τ γ β N dH dW s i d).2.2 = β * i := (rfl)

/-- Algebraic conservation law `ds + di + dd = 0` for `sisrMeanFieldRHS`. -/
theorem sisrMeanFieldRHS_sum_eq_zero (f : ℝ → ℝ) (τ γ β N dH dW s i d : ℝ) :
    let rhs := sisrMeanFieldRHS f τ γ β N dH dW s i d
    rhs.1 + rhs.2.1 + rhs.2.2 = 0 := by
  simp only [sisrMeanFieldRHS_fst, sisrMeanFieldRHS_snd_fst, sisrMeanFieldRHS_snd_snd]
  ring

/-- Along any solution of the closed mean-field ODE, the total population derivative vanishes:
`d/dt (s + i + d) = 0`. -/
theorem hasDerivAt_add_sisrMeanField {f : ℝ → ℝ} {τ γ β N dH dW : ℝ} {s i d : ℝ → ℝ} {t : ℝ}
    (hs : HasDerivAt s (sisrMeanFieldRHS f τ γ β N dH dW (s t) (i t) (d t)).1 t)
    (hi : HasDerivAt i (sisrMeanFieldRHS f τ γ β N dH dW (s t) (i t) (d t)).2.1 t)
    (hd : HasDerivAt d (sisrMeanFieldRHS f τ γ β N dH dW (s t) (i t) (d t)).2.2 t) :
    HasDerivAt (fun u ↦ s u + i u + d u) 0 t := by
  have hsum := (hs.add hi).add hd
  refine hsum.congr_deriv ?_
  exact sisrMeanFieldRHS_sum_eq_zero f τ γ β N dH dW (s t) (i t) (d t)

/-- Global conservation of total population `s(t) + i(t) + d(t) = s(0) + i(0) + d(0)` along any
solution on `ℝ`. -/
theorem sisrMeanField_total_const {f : ℝ → ℝ} {τ γ β N dH dW : ℝ} {s i d : ℝ → ℝ}
    (hode : ∀ t,
      HasDerivAt s (sisrMeanFieldRHS f τ γ β N dH dW (s t) (i t) (d t)).1 t ∧
      HasDerivAt i (sisrMeanFieldRHS f τ γ β N dH dW (s t) (i t) (d t)).2.1 t ∧
      HasDerivAt d (sisrMeanFieldRHS f τ γ β N dH dW (s t) (i t) (d t)).2.2 t) (t : ℝ) :
    s t + i t + d t = s 0 + i 0 + d 0 := by
  have hderiv : ∀ u, deriv (fun r ↦ s r + i r + d r) u = 0 := fun u ↦
    let ⟨hs, hi, hd⟩ := hode u
    (hasDerivAt_add_sisrMeanField hs hi hd).deriv
  exact is_const_of_deriv_eq_zero
    (fun u ↦
      let ⟨hs, hi, hd⟩ := hode u
      (hasDerivAt_add_sisrMeanField hs hi hd).differentiableAt)
    hderiv t 0

/-- SIS model recovery (`β = 0`): the deactivated derivative vanishes (`dd = 0`) and `ds + di = 0`.
-/
theorem sisrMeanFieldRHS_sis_limit (f : ℝ → ℝ) (τ γ N dH dW s i d : ℝ) :
    sisrMeanFieldRHS f τ γ 0 N dH dW s i d =
      (γ * i - τ * s * (f ((dW - 1) / N * i) + f ((dH - 1) / N * i)),
        τ * s * (f ((dW - 1) / N * i) + f ((dH - 1) / N * i)) - γ * i,
        0) := by
  simp [sisrMeanFieldRHS_def]

/-- In the SIS limit `β = 0`, the deactivated component derivative vanishes identically. -/
theorem sisrMeanFieldRHS_sis_dd_eq_zero (f : ℝ → ℝ) (τ γ N dH dW s i d : ℝ) :
    (sisrMeanFieldRHS f τ γ 0 N dH dW s i d).2.2 = 0 := by
  simp

/-- SIR model recovery (`γ = 0`): infected individuals do not return to `S`. -/
theorem sisrMeanFieldRHS_sir_limit (f : ℝ → ℝ) (τ β N dH dW s i d : ℝ) :
    sisrMeanFieldRHS f τ 0 β N dH dW s i d =
      (-(τ * s * (f ((dW - 1) / N * i) + f ((dH - 1) / N * i))),
        τ * s * (f ((dW - 1) / N * i) + f ((dH - 1) / N * i)) - β * i,
        β * i) := by
  simp [sisrMeanFieldRHS_def]

/-- Exact steady-state characterization when `β > 0` and `f 0 = 0`: `(s, i, d)` is an
equilibrium of `sisrMeanFieldRHS` if and only if `i = 0`. -/
theorem sisrMeanFieldRHS_eq_zero_iff {f : ℝ → ℝ} (hf0 : f 0 = 0) (τ γ : ℝ) {β : ℝ}
    (hβ : 0 < β) (N dH dW s i d : ℝ) :
    sisrMeanFieldRHS f τ γ β N dH dW s i d = (0, 0, 0) ↔ i = 0 := by
  constructor
  · intro heq
    have hdd : β * i = 0 := by
      have h := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) heq
      simpa [sisrMeanFieldRHS_snd_snd] using h
    exact (mul_eq_zero.mp hdd).resolve_left hβ.ne'
  · rintro rfl
    simp [sisrMeanFieldRHS_def, hf0]

/-- Every point `(s, 0, N - s)` on the disease-free line is an equilibrium of `sisrMeanFieldRHS`
whenever `β > 0` and `f 0 = 0`, and preserves total mass `s + 0 + (N - s) = N`. -/
theorem sisrMeanFieldRHS_equilibrium_line {f : ℝ → ℝ} (hf0 : f 0 = 0) (τ γ : ℝ) {β : ℝ}
    (hβ : 0 < β) (N dH dW s : ℝ) :
    sisrMeanFieldRHS f τ γ β N dH dW s 0 (N - s) = (0, 0, 0) ∧ s + 0 + (N - s) = N :=
  ⟨(sisrMeanFieldRHS_eq_zero_iff hf0 τ γ hβ N dH dW s 0 (N - s)).mpr rfl, by ring⟩

/-- Steady-state characterization instantiated with the nonlinear `arctanRate dW` weight. -/
theorem sisrMeanFieldRHS_arctanRate_eq_zero_iff (τ γ : ℝ) {β : ℝ} (hβ : 0 < β)
    (N dH dW s i d : ℝ) :
    sisrMeanFieldRHS (arctanRate dW) τ γ β N dH dW s i d = (0, 0, 0) ↔ i = 0 :=
  sisrMeanFieldRHS_eq_zero_iff (arctanRate_zero dW) τ γ hβ N dH dW s i d

end MeanFieldClosure

/-! ### 5. Concrete non-vacuity witness on `Fin 6` -/

section NonVacuity

private lemma fin6HPart_unique (a : Fin 6) :
    ∃! t ∈ ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset (Finset (Fin 6))),
      a ∈ t := by
  fin_cases a
  · exact ⟨{0, 1}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> first | rfl | simp at hap⟩
  · exact ⟨{0, 1}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> first | rfl | simp at hap⟩
  · exact ⟨{2, 3}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> first | rfl | simp at hap⟩
  · exact ⟨{2, 3}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> first | rfl | simp at hap⟩
  · exact ⟨{4, 5}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> first | rfl | simp at hap⟩
  · exact ⟨{4, 5}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> first | rfl | simp at hap⟩

private lemma fin6WPart_unique (a : Fin 6) :
    ∃! t ∈ ({({0, 2, 4} : Finset (Fin 6)), {1, 3, 5}} : Finset (Finset (Fin 6))),
      a ∈ t := by
  fin_cases a
  · exact ⟨{0, 2, 4}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> first | rfl | simp at hap⟩
  · exact ⟨{1, 3, 5}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> first | rfl | simp at hap⟩
  · exact ⟨{0, 2, 4}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> first | rfl | simp at hap⟩
  · exact ⟨{1, 3, 5}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> first | rfl | simp at hap⟩
  · exact ⟨{0, 2, 4}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> first | rfl | simp at hap⟩
  · exact ⟨{1, 3, 5}, by simp, fun p ⟨hp, hap⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> first | rfl | simp at hap⟩

/-- Partition of `Fin 6` into three disjoint pairs `{0, 1}`, `{2, 3}`, `{4, 5}` (`dH = 2`). -/
def fin6HPart : Finpartition (Finset.univ : Finset (Fin 6)) :=
  Finpartition.ofExistsUnique
    ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset (Finset (Fin 6)))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ fin6HPart_unique a)
    (by decide)

theorem fin6HPart_parts :
    fin6HPart.parts = ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset (Finset (Fin 6))) :=
  (rfl)

/-- Partition of `Fin 6` into two disjoint triples `{0, 2, 4}`, `{1, 3, 5}` (`dW = 3`). -/
def fin6WPart : Finpartition (Finset.univ : Finset (Fin 6)) :=
  Finpartition.ofExistsUnique
    ({({0, 2, 4} : Finset (Fin 6)), {1, 3, 5}} : Finset (Finset (Fin 6)))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ fin6WPart_unique a)
    (by decide)

theorem fin6WPart_parts :
    fin6WPart.parts = ({({0, 2, 4} : Finset (Fin 6)), {1, 3, 5}} : Finset (Finset (Fin 6))) :=
  (rfl)

/-- Explicit non-degenerate bi-uniform hypergraph on `Fin 6` with `dH = 2` and `dW = 3`. -/
def fin6BiUniform : BiUniformHypergraph (Fin 6) :=
  BiUniformHypergraph.ofStrictLt fin6HPart fin6WPart 2 3
    (fun h hh ↦ by
      rw [fin6HPart_parts] at hh
      rcases Finset.mem_insert.mp hh with rfl | hh
      · decide
      · rcases Finset.mem_insert.mp hh with rfl | hh
        · decide
        · rw [Finset.mem_singleton] at hh; subst hh; decide)
    (fun w hw ↦ by
      rw [fin6WPart_parts] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · decide
      · rw [Finset.mem_singleton] at hw; subst hw; decide)
    (by decide)

@[simp]
theorem fin6BiUniform_dH : fin6BiUniform.dH = 2 := (rfl)

@[simp]
theorem fin6BiUniform_dW : fin6BiUniform.dW = 3 := (rfl)

/-- The `Fin 6` witness satisfies strict rank inequality `dH < dW`. -/
theorem fin6BiUniform_dH_lt_dW : fin6BiUniform.dH < fin6BiUniform.dW := by
  decide

/-- Every vertex in `fin6BiUniform` has hypergraph degree `2`. -/
theorem fin6BiUniform_degree (v : Fin 6) : fin6BiUniform.toHypergraph.degree v = 2 :=
  fin6BiUniform.degree_toHypergraph v

/-- Strict positivity of `arctanRate 3 x` for `x > 0` on the `Fin 6` witness. -/
theorem fin6_arctanRate_pos {x : ℝ} (hx : 0 < x) :
    0 < arctanRate (fin6BiUniform.dW : ℝ) x :=
  arctanRate_pos (by norm_num) hx

/-- Strict monotonicity of `arctanRate 3` on the `Fin 6` witness. -/
theorem fin6_strictMono_arctanRate : StrictMono (arctanRate (fin6BiUniform.dW : ℝ)) :=
  strictMono_arctanRate (by norm_num)

/-- Non-trivial disease-free equilibrium `(4, 0, 2)` on the `Fin 6` model with `s = 4 ≠ 0`. -/
theorem fin6_meanField_nonzero_equilibrium (τ γ : ℝ) {β : ℝ} (hβ : 0 < β) :
    sisrMeanFieldRHS (arctanRate (fin6BiUniform.dW : ℝ)) τ γ β 6 2 3 4 0 2 = (0, 0, 0) ∧
      (4 : ℝ) + 0 + 2 = 6 :=
  ⟨(sisrMeanFieldRHS_arctanRate_eq_zero_iff τ γ hβ 6 2 3 4 0 2).mpr rfl, by norm_num⟩

end NonVacuity

end

end Papers.arxiv_2112_15427
