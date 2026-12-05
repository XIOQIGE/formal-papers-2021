module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2104_06497.Reflexivity

import PaperLib.Analysis.SequenceSpace.JamesOperators
import PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Bases.Dual.BoundedlyComplete
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Main Quantitative Theorems, James–Karlin Equivalences, and Non-Vacuity Benchmarks

This module packages the headline synthesis statements of Section 1, the qualitative James and
James–Karlin characterizations of Section 2.3, and active intended-domain non-reflexive benchmark
witnesses of Chen, Kania, and Ruan, *Quantifying shrinking and boundedly complete bases*
(`arXiv:2104.06497v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Main quantitative syntheses (Section 1, Theorems A–D)**:
   * General and unconditional shrinking bounds (`main_theorem_A`, `main_theorem_A_unconditional`).
   * General and unconditional bounded-completeness bounds (`main_theorem_B`,
     `main_theorem_B_unconditional`).
   * Conditional quantitative reflexivity bounds for boundedly complete and shrinking bases
     (`main_theorem_C_of_isBoundedlyComplete`, `main_theorem_C_of_isShrinking`).
   * Quantitative reflexivity chains without `ℓ_1` or `c_0` copies and the unconditional bidual
     non-separability sandwich (`main_theorem_D_of_no_lp_one`, `main_theorem_D_of_no_c0`,
     `main_theorem_D_bidual_nonseparability`).
2. **Qualitative James and James–Karlin characterizations (Section 2.3, Theorems 2.1–2.4)**:
   * `james_isShrinking_tfae`, `isBoundedlyComplete_iff_dualBasis_isShrinking`,
     `surjective_inclusionInDoubleDual_iff_isBoundedlyComplete_and_isShrinking`,
     `james_isShrinking_unconditional_tfae`, `james_isBoundedlyComplete_unconditional_tfae`, and
     `james_karlin_reflexive_tfae`.
3. **Active intended-domain non-vacuity benchmarks**:
   * `james_summingBasis_boundedlyComplete_nonreflexive_witness` and
     `james_schauderBasis_shrinking_nonreflexive_witness` on `SequenceSpace.JamesSpace ℝ 2`.
   * `c0_unconditionalBasis_no_lp_one_nonreflexive_witness` on `C₀(ℕ, ℝ)`.
   * `lp_one_unconditionalBasis_no_c0_nonreflexive_witness` on `ℓ^1(ℕ, ℝ)`.

## Main declarations (in `Papers.«arxiv-2104.06497»`)

* `main_theorem_A`, `main_theorem_B`, `main_theorem_C_of_isBoundedlyComplete`,
  `main_theorem_C_of_isShrinking`, `main_theorem_A_unconditional`, `main_theorem_B_unconditional`,
  `main_theorem_D_of_no_lp_one`, `main_theorem_D_of_no_c0`, `main_theorem_D_bidual_nonseparability`.
* `james_isShrinking_tfae`, `isBoundedlyComplete_iff_dualBasis_isShrinking`,
  `surjective_inclusionInDoubleDual_iff_isBoundedlyComplete_and_isShrinking`,
  `james_isShrinking_unconditional_tfae`, `james_isBoundedlyComplete_unconditional_tfae`,
  `james_karlin_reflexive_tfae`.
* `james_summingBasis_boundedlyComplete_nonreflexive_witness`,
  `james_schauderBasis_shrinking_nonreflexive_witness`,
  `c0_unconditionalBasis_no_lp_one_nonreflexive_witness`,
  `lp_one_unconditionalBasis_no_c0_nonreflexive_witness`.

## Source correspondence

* `arXiv:2104.06497v1`, Section 1 (Main Theorems A–D, lines 140–206):
  - `\label{Thm:A}`: `main_theorem_A`, `main_theorem_A_unconditional`.
  - `\label{Th:B}`: `main_theorem_B`, `main_theorem_B_unconditional`.
  - `\label{Th:C}` (`\label{item1:thC}`, `\label{item2:thC}`):
    `main_theorem_C_of_isBoundedlyComplete`, `main_theorem_C_of_isShrinking`.
  - `\label{Th:D}` (`\label{item1:ThD}`, `\label{item2:ThD}`, `\label{item3:ThD}`):
    `main_theorem_D_of_no_lp_one`, `main_theorem_D_of_no_c0`,
    `main_theorem_D_bidual_nonseparability`.
* `arXiv:2104.06497v1`, Section 2.3 (James's theorems, lines 258–304):
  - `\label{1.1}`: `james_isShrinking_tfae`, `james_isShrinking_unconditional_tfae`.
  - `\label{1.2}`: `isBoundedlyComplete_iff_dualBasis_isShrinking`,
    `james_isBoundedlyComplete_unconditional_tfae`.
  - `\label{1.3}`: `surjective_inclusionInDoubleDual_iff_isBoundedlyComplete_and_isShrinking`.
  - `\label{1.4}`: `james_karlin_reflexive_tfae`.
* `arXiv:2104.06497v1`, Section 2.2 & Section 5:
  - `james_summingBasis_boundedlyComplete_nonreflexive_witness`,
    `james_schauderBasis_shrinking_nonreflexive_witness`,
    `c0_unconditionalBasis_no_lp_one_nonreflexive_witness`,
    `lp_one_unconditionalBasis_no_c0_nonreflexive_witness`.
-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty Papers.arxiv_2104_06497

/-! ### Section 1 Synthesis: Main Quantitative Theorems A, B, C, and D -/

section MainTheorems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Main quantitative shrinking synthesis for general Schauder bases:
`sh(b) ≤ d̂(B_{X*}, V) ≤ (K + 1) sh(b)` and `bc₂(b*) / (2 K) ≤ sh(b) ≤ K bc₂(b*)`. -/
theorem main_theorem_A (b : SchauderBasis ℝ X) :
    (shrinkingModulus b ≤
        Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
          (coordSpan b : Set (StrongDual ℝ X)) ∧
      Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
          (coordSpan b : Set (StrongDual ℝ X)) ≤
        (basisConstant b + 1) * shrinkingModulus b) ∧
    (bcModulus2 b.dualBasis / (2 * basisConstant b) ≤ shrinkingModulus b ∧
      shrinkingModulus b ≤ basisConstant b * bcModulus2 b.dualBasis) :=
  ⟨shrinkingModulus_directedHausdorffDist_bounds b,
    dualBasis_bcModulus2_shrinkingModulus_bounds b⟩

/-- Main quantitative bounded-completeness synthesis for general Schauder bases:
`sh(b*) ≤ bc₂(b) ≤ 2 K^2 sh(b*)`. -/
theorem main_theorem_B (b : SchauderBasis ℝ X) :
    shrinkingModulus b.dualBasis ≤ bcModulus2 b ∧
      bcModulus2 b ≤ 2 * basisConstant b ^ 2 * shrinkingModulus b.dualBasis :=
  dualBasis_shrinkingModulus_bcModulus2_bounds b

/-- Main quantitative reflexivity bounds when `b` is boundedly complete:
`sh(b) ≤ 4 K^3 wk_X(B_X)` and `wck_X(B_X) ≤ (K + 1) d̂(B_{X*}, V)`. -/
theorem main_theorem_C_of_isBoundedlyComplete {b : SchauderBasis ℝ X}
    (hb : b.IsBoundedlyComplete) :
    shrinkingModulus b ≤
        4 * basisConstant b ^ 3 * NormedSpace.weakNoncompactness ℝ X (Metric.closedBall 0 1) ∧
      NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) ≤ (basisConstant b + 1) *
        Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
          (coordSpan b : Set (StrongDual ℝ X)) :=
  ⟨shrinkingModulus_le_four_mul_basisConstant_pow_three_mul_weakNoncompactness b,
    weakClusterNoncompactness_le_add_one_mul_directedHausdorffDist_of_isBoundedlyComplete hb⟩

/-- Main quantitative reflexivity bounds when `b` is shrinking:
`bc₃(b) ≤ 2 K^2 wk_X(B_X)` and `wck_X(B_X) ≤ (K + 1)^2 bc₂(b)`. -/
theorem main_theorem_C_of_isShrinking {b : SchauderBasis ℝ X} (hb : b.IsShrinking) :
    bcModulus3 b ≤
        2 * basisConstant b ^ 2 * NormedSpace.weakNoncompactness ℝ X (Metric.closedBall 0 1) ∧
      NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) ≤
        (basisConstant b + 1) ^ 2 * bcModulus2 b :=
  ⟨bcModulus3_le_two_mul_basisConstant_sq_mul_weakNoncompactness b,
    weakClusterNoncompactness_le_add_one_sq_mul_bcModulus2_of_isShrinking hb⟩

/-- Main quantitative shrinking chain for unconditional Schauder bases:
`sh(b) / K_u ≤ α_{ℓ_1}(X) ≤ sep(B_{X*}) ≤ d̂(B_{X*}, V)`. -/
theorem main_theorem_A_unconditional (b : UnconditionalSchauderBasis ℕ ℝ X) :
    shrinkingModulus b.toSchauderBasis / b.unconditionalConstant ≤
        isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X ∧
      isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X ≤
        Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ X) 1) ∧
      Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ X) 1) ≤
        Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
          (coordSpan b.toSchauderBasis : Set (StrongDual ℝ X)) := by
  refine ⟨?_, (isoEmbedMeasure_lp_one_nonseparability_bounds b.toSchauderBasis).1,
    (isoEmbedMeasure_lp_one_nonseparability_bounds b.toSchauderBasis).2⟩
  rw [div_le_iff₀ (unconditionalConstant_pos b), mul_comm]
  exact shrinkingModulus_le_unconditionalConstant_mul_isoEmbedMeasure_lp_one b

/-- Main quantitative bounded-completeness synthesis for unconditional Schauder bases:
`α_{c_0}(X) / K_u ≤ bc₁(b) ≤ K_u^3 α_{c_0}(X)`. -/
theorem main_theorem_B_unconditional (b : UnconditionalSchauderBasis ℕ ℝ X) :
    isoEmbedMeasure ℝ C₀(ℕ, ℝ) X / b.unconditionalConstant ≤ bcModulus1 b.toSchauderBasis ∧
      bcModulus1 b.toSchauderBasis ≤ b.unconditionalConstant ^ 3 * isoEmbedMeasure ℝ C₀(ℕ, ℝ) X :=
  isoEmbedMeasure_c0_bcModulus1_bounds b

/-- Main quantitative reflexivity chain for unconditional Schauder bases in Banach spaces with no
closed subspace isomorphic to `ℓ_1`. -/
theorem main_theorem_D_of_no_lp_one (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hl1 : ∀ M : Submodule ℝ X, IsClosed (M : Set X) →
      IsEmpty (M ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)) :
    NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) /
        (b.unconditionalConstant ^ 3 * basisConstant b.toSchauderBasis *
          (basisConstant b.toSchauderBasis + 1) ^ 2) ≤ isoEmbedMeasure ℝ C₀(ℕ, ℝ) X ∧
    isoEmbedMeasure ℝ C₀(ℕ, ℝ) X ≤
      isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (StrongDual ℝ X) ∧
    isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (StrongDual ℝ X) ≤
      NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) :=
  weakClusterNoncompactness_isoEmbedMeasure_c0_bounds_of_no_lp_one b hl1

/-- Main quantitative reflexivity bounds for unconditional Schauder bases in Banach spaces with no
closed subspace isomorphic to `c_0`. -/
theorem main_theorem_D_of_no_c0 (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hc0 : ∀ M : Submodule ℝ X, IsClosed (M : Set X) → IsEmpty (M ≃L[ℝ] C₀(ℕ, ℝ))) :
    NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) /
        (b.unconditionalConstant * (basisConstant b.toSchauderBasis + 1) ^ 2) ≤
      isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X ∧
    isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X ≤
      NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) :=
  weakClusterNoncompactness_isoEmbedMeasure_lp_one_bounds_of_no_c0 b hc0

/-- Main unconditional bidual non-separability sandwich for unconditional Schauder bases. -/
theorem main_theorem_D_bidual_nonseparability (b : UnconditionalSchauderBasis ℕ ℝ X) :
    NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) /
        (b.unconditionalConstant ^ 3 * basisConstant b.toSchauderBasis *
          (basisConstant b.toSchauderBasis + 1) ^ 2) ≤
      Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1) ∧
    Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1) ≤
      NormedSpace.weakNoncompactness ℝ X (Metric.closedBall 0 1) :=
  nonseparability_bidual_bounds b

end MainTheorems

/-! ### Section 2.3: Qualitative James and James–Karlin Characterizations -/

section QualitativeJames

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- James's qualitative shrinking equivalences for a Schauder basis `b` of a real Banach space:
`b.IsShrinking`, `coordSpan b = ⊤`, and `b.dualBasis.IsBoundedlyComplete` are equivalent. -/
theorem james_isShrinking_tfae (b : SchauderBasis ℝ X) :
    List.TFAE [b.IsShrinking, coordSpan b = ⊤, b.dualBasis.IsBoundedlyComplete] := by
  tfae_have 1 ↔ 2 := b.isShrinking_iff
  tfae_have 1 ↔ 3 := b.isShrinking_iff_isBoundedlyComplete_dualBasis
  tfae_finish

/-- James's qualitative bounded-completeness duality: a Schauder basis `b` of a real Banach space
is boundedly complete if and only if its dual basic sequence `b.dualBasis` is shrinking. -/
theorem isBoundedlyComplete_iff_dualBasis_isShrinking (b : SchauderBasis ℝ X) :
    b.IsBoundedlyComplete ↔ b.dualBasis.IsShrinking := by
  rw [← bcModulus2_eq_zero_iff b, ← shrinkingModulus_eq_zero_iff b.dualBasis]
  refine ⟨fun h0 ↦ le_antisymm
      ((dualBasis_shrinkingModulus_le_bcModulus2 b).trans_eq h0)
      (shrinkingModulus_nonneg b.dualBasis),
    fun h0 ↦ le_antisymm ?_ (bcModulus2_nonneg b)⟩
  simpa only [h0, mul_zero] using
    bcModulus2_le_two_mul_basisConstant_sq_mul_dualBasis_shrinkingModulus b

/-- James's basis reflexivity criterion in bounded-complete-and-shrinking order: a real Banach
space with a Schauder basis `b` is reflexive if and only if `b` is both boundedly complete and
shrinking. -/
theorem surjective_inclusionInDoubleDual_iff_isBoundedlyComplete_and_isShrinking
    (b : SchauderBasis ℝ X) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ↔
      b.IsBoundedlyComplete ∧ b.IsShrinking :=
  b.surjective_inclusionInDoubleDual_iff.trans and_comm

/-- James's five-way shrinking characterization for an unconditional Schauder basis `b` of a real
Banach space `X`, connecting `IsShrinking`, `coordSpan = ⊤`, bounded completeness of `dualBasis`,
separability of `StrongDual ℝ X`, and absence of closed subspaces isomorphic to `ℓ_1`. -/
theorem james_isShrinking_unconditional_tfae (b : UnconditionalSchauderBasis ℕ ℝ X) :
    List.TFAE
      [b.toSchauderBasis.IsShrinking,
       coordSpan b.toSchauderBasis = ⊤,
       b.toSchauderBasis.dualBasis.IsBoundedlyComplete,
       TopologicalSpace.SeparableSpace (StrongDual ℝ X),
       ∀ M : Submodule ℝ X, IsClosed (M : Set X) →
         IsEmpty (M ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)] := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := nontrivial_lp_one_real
  obtain ⟨hA1, hA2, hA3⟩ := main_theorem_A_unconditional b
  have hd_le := directedHausdorffDist_le_add_one_mul_shrinkingModulus b.toSchauderBasis
  tfae_have 1 ↔ 2 := b.toSchauderBasis.isShrinking_iff
  tfae_have 1 ↔ 3 := b.toSchauderBasis.isShrinking_iff_isBoundedlyComplete_dualBasis
  tfae_have 1 → 4 := fun hsh ↦ by
    have hsh0 : shrinkingModulus b.toSchauderBasis = 0 :=
      (shrinkingModulus_eq_zero_iff b.toSchauderBasis).mpr hsh
    have hsep0 : Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ X) 1) = 0 :=
      le_antisymm (hA3.trans (hd_le.trans_eq (by rw [hsh0, mul_zero])))
        (Metric.nonseparability_nonneg _)
    exact Metric.nonseparability_closedBall_zero_one_eq_zero_iff.mp hsep0
  tfae_have 4 → 5 := fun hsep ↦ by
    have hsep0 := Metric.nonseparability_closedBall_zero_one_eq_zero_iff.mpr hsep
    have hα0 := le_antisymm (hA2.trans_eq hsep0) isoEmbedMeasure_nonneg
    exact isoEmbedMeasure_eq_zero_iff_forall_isClosed_isEmpty.mp hα0
  tfae_have 5 → 1 := fun hl1 ↦ by
    have hα0 : isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X = 0 :=
      isoEmbedMeasure_eq_zero_iff_forall_isClosed_isEmpty.mpr hl1
    have hsh0 : shrinkingModulus b.toSchauderBasis = 0 :=
      le_antisymm (((div_le_iff₀ (unconditionalConstant_pos b)).mp (hA1.trans_eq hα0)).trans_eq
        (zero_mul _)) (shrinkingModulus_nonneg b.toSchauderBasis)
    exact (shrinkingModulus_eq_zero_iff b.toSchauderBasis).mp hsh0
  tfae_finish

/-- James's three-way bounded-completeness characterization for an unconditional Schauder basis `b`
of a real Banach space `X`, connecting `IsBoundedlyComplete`, shrinking of `dualBasis`, and absence
of closed subspaces isomorphic to `c_0`. -/
theorem james_isBoundedlyComplete_unconditional_tfae (b : UnconditionalSchauderBasis ℕ ℝ X) :
    List.TFAE
      [b.toSchauderBasis.IsBoundedlyComplete,
       b.toSchauderBasis.dualBasis.IsShrinking,
       ∀ M : Submodule ℝ X, IsClosed (M : Set X) → IsEmpty (M ≃L[ℝ] C₀(ℕ, ℝ))] := by
  have : Nontrivial C₀(ℕ, ℝ) := nontrivial_c0_real
  obtain ⟨hB1, hB2⟩ := main_theorem_B_unconditional b
  tfae_have 1 ↔ 2 := isBoundedlyComplete_iff_dualBasis_isShrinking b.toSchauderBasis
  tfae_have 1 ↔ 3 := by
    rw [← bcModulus1_eq_zero_iff b.toSchauderBasis,
      ← isoEmbedMeasure_eq_zero_iff_forall_isClosed_isEmpty]
    refine ⟨fun h0 ↦ le_antisymm ?_ isoEmbedMeasure_nonneg,
      fun h0 ↦ le_antisymm ?_ (bcModulus1_nonneg b.toSchauderBasis)⟩
    · exact ((div_le_iff₀ (unconditionalConstant_pos b)).mp
        (hB1.trans_eq h0)).trans_eq (zero_mul _)
    · simpa only [h0, mul_zero] using hB2
  tfae_finish

/-- The James–Karlin four-way characterization of reflexivity for a real Banach space `X` admitting
an unconditional Schauder basis `b`: reflexivity of `X`, absence of closed copies of `ℓ_1` and
`c_0` in `X`, absence of closed copies of `ℓ_1` in both `X` and `X*`, and separability of the
bidual `X**` are all equivalent. -/
theorem james_karlin_reflexive_tfae (b : UnconditionalSchauderBasis ℕ ℝ X) :
    List.TFAE
      [Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X),
       (∀ M : Submodule ℝ X, IsClosed (M : Set X) →
           IsEmpty (M ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)) ∧
         (∀ M : Submodule ℝ X, IsClosed (M : Set X) → IsEmpty (M ≃L[ℝ] C₀(ℕ, ℝ))),
       (∀ M : Submodule ℝ X, IsClosed (M : Set X) →
           IsEmpty (M ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)) ∧
         (∀ N : Submodule ℝ (StrongDual ℝ X),
           IsClosed (N : Set (StrongDual ℝ X)) → IsEmpty (N ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)),
       TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ X))] := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := nontrivial_lp_one_real
  have hden_pos : 0 < b.unconditionalConstant ^ 3 * basisConstant b.toSchauderBasis *
      (basisConstant b.toSchauderBasis + 1) ^ 2 := by
    have := unconditionalConstant_pos b
    have := basisConstant_pos b.toSchauderBasis
    positivity
  have hrefl_iff_wck0 :
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ↔
        NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) = 0 := by
    refine ⟨NormedSpace.weakClusterNoncompactness_closedBall_eq_zero_of_reflexive, fun h0 ↦ ?_⟩
    by_contra hnot
    linarith [NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hnot]
  tfae_have 1 ↔ 2 :=
    b.surjective_inclusionInDoubleDual_iff_no_zeroAtInfty_no_lp_one.trans and_comm
  tfae_have 1 → 3 := fun hX ↦ by
    have hl1_X := (b.surjective_inclusionInDoubleDual_iff_no_zeroAtInfty_no_lp_one.mp hX).2
    have hX' := TauCeti.surjective_inclusionInDoubleDual_strongDual hX
    exact ⟨hl1_X, fun N hN ↦ ⟨fun eN ↦ lp.not_surjective_inclusionInDoubleDual_one
      (eN.symm.surjective_inclusionInDoubleDual_iff.mpr
        (N.surjective_inclusionInDoubleDual hN hX'))⟩⟩
  tfae_have 3 → 1 := fun ⟨hl1_X, hl1_Xstar⟩ ↦ by
    rw [hrefl_iff_wck0]
    have hα_dual0 : isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (StrongDual ℝ X) = 0 :=
      isoEmbedMeasure_eq_zero_iff_forall_isClosed_isEmpty.mpr hl1_Xstar
    obtain ⟨h1, h2, -⟩ := main_theorem_D_of_no_lp_one b hl1_X
    exact le_antisymm (((div_le_iff₀ hden_pos).mp ((h1.trans h2).trans_eq hα_dual0)).trans_eq
      (zero_mul _)) NormedSpace.weakClusterNoncompactness_nonneg
  tfae_have 1 ↔ 4 := by
    obtain ⟨hb1, hb2⟩ := main_theorem_D_bidual_nonseparability b
    rw [← Metric.nonseparability_closedBall_zero_one_eq_zero_iff]
    refine ⟨fun hX ↦ le_antisymm ?_ (Metric.nonseparability_nonneg _), fun hsep0 ↦ ?_⟩
    · exact hb2.trans_eq (NormedSpace.weakNoncompactness_closedBall_eq_zero_of_reflexive hX)
    · rw [hrefl_iff_wck0]
      exact le_antisymm (((div_le_iff₀ hden_pos).mp (hb1.trans_eq hsep0)).trans_eq (zero_mul _))
        NormedSpace.weakClusterNoncompactness_nonneg
  tfae_finish

end QualitativeJames

/-! ### Active Intended-Domain Joint Non-Vacuity Benchmarks -/

section Witnesses

/-- Joint non-vacuity witness on the quasi-reflexive space `SequenceSpace.JamesSpace ℝ 2`:
`JamesSpace.summingBasis` is boundedly complete while `SequenceSpace.JamesSpace ℝ 2` is
non-reflexive with unit-ball `weakClusterNoncompactness` equal to `1`, activating the conditional
bound `1 ≤ (K + 1) d̂(B_{J*}, V)` strictly above `0`. -/
theorem james_summingBasis_boundedlyComplete_nonreflexive_witness :
    JamesSpace.summingBasis.IsBoundedlyComplete ∧
      ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (SequenceSpace.JamesSpace ℝ 2)) ∧
      NormedSpace.weakClusterNoncompactness ℝ (SequenceSpace.JamesSpace ℝ 2)
        (Metric.closedBall 0 1) = 1 ∧
      (1 : ℝ) ≤ (basisConstant JamesSpace.summingBasis + 1) *
        Metric.directedHausdorffDist
          (Metric.closedBall (0 : StrongDual ℝ (SequenceSpace.JamesSpace ℝ 2)) 1)
          (coordSpan JamesSpace.summingBasis :
            Set (StrongDual ℝ (SequenceSpace.JamesSpace ℝ 2))) := by
  have hbc : JamesSpace.summingBasis.IsBoundedlyComplete :=
    JamesSpace.isBoundedlyComplete_summingBasis
  have hnr : ¬ Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (SequenceSpace.JamesSpace ℝ 2)) :=
    SequenceSpace.JamesSpace.not_surjective_inclusionInDoubleDual ℝ 2
  have hwck : NormedSpace.weakClusterNoncompactness ℝ (SequenceSpace.JamesSpace ℝ 2)
      (Metric.closedBall 0 1) = 1 :=
    NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hnr
  obtain ⟨-, hbnd⟩ := main_theorem_C_of_isBoundedlyComplete hbc
  exact ⟨hbc, hnr, hwck, by simpa only [hwck] using hbnd⟩

/-- Joint non-vacuity witness on the quasi-reflexive space `SequenceSpace.JamesSpace ℝ 2`:
`SequenceSpace.JamesSpace.schauderBasis ℝ 2` is shrinking while `SequenceSpace.JamesSpace ℝ 2` is
non-reflexive with unit-ball `weakClusterNoncompactness` equal to `1`, activating the conditional
bound `1 ≤ (K + 1)^2 bc₂(schauderBasis ℝ 2)` strictly above `0`. -/
theorem james_schauderBasis_shrinking_nonreflexive_witness :
    (SequenceSpace.JamesSpace.schauderBasis ℝ 2).IsShrinking ∧
      ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (SequenceSpace.JamesSpace ℝ 2)) ∧
      NormedSpace.weakClusterNoncompactness ℝ (SequenceSpace.JamesSpace ℝ 2)
        (Metric.closedBall 0 1) = 1 ∧
      (1 : ℝ) ≤ (basisConstant (SequenceSpace.JamesSpace.schauderBasis ℝ 2) + 1) ^ 2 *
        bcModulus2 (SequenceSpace.JamesSpace.schauderBasis ℝ 2) := by
  have hsh : (SequenceSpace.JamesSpace.schauderBasis ℝ 2).IsShrinking :=
    SequenceSpace.JamesSpace.isShrinking_schauderBasis ℝ 2
  have hnr : ¬ Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (SequenceSpace.JamesSpace ℝ 2)) :=
    SequenceSpace.JamesSpace.not_surjective_inclusionInDoubleDual ℝ 2
  have hwck : NormedSpace.weakClusterNoncompactness ℝ (SequenceSpace.JamesSpace ℝ 2)
      (Metric.closedBall 0 1) = 1 :=
    NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hnr
  obtain ⟨-, hbnd⟩ := main_theorem_C_of_isShrinking hsh
  exact ⟨hsh, hnr, hwck, by simpa only [hwck] using hbnd⟩

/-- Joint non-vacuity witness on `C₀(ℕ, ℝ)`: `C₀(ℕ, ℝ)` admits an unconditional basis and contains
no closed subspace isomorphic to `ℓ^1(ℕ, ℝ)`, while `C₀(ℕ, ℝ)` is non-reflexive with
`weakClusterNoncompactness = 1`, `0 < α_{c_0}(C₀(ℕ, ℝ))`, and bidual unit-ball non-separability
equal to `1`. -/
theorem c0_unconditionalBasis_no_lp_one_nonreflexive_witness :
    (∀ M : Submodule ℝ C₀(ℕ, ℝ), IsClosed (M : Set C₀(ℕ, ℝ)) →
      IsEmpty (M ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)) ∧
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ)) ∧
    NormedSpace.weakClusterNoncompactness ℝ C₀(ℕ, ℝ) (Metric.closedBall 0 1) = 1 ∧
    0 < isoEmbedMeasure ℝ C₀(ℕ, ℝ) C₀(ℕ, ℝ) ∧
    Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ))) 1) =
      1 := by
  let b := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)
  have hsep_l1 : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.separableSpace ENNReal.one_ne_top
  have hsep_dual : TopologicalSpace.SeparableSpace (StrongDual ℝ C₀(ℕ, ℝ)) := by
    refine TopologicalSpace.isSeparable_univ_iff.mp ?_
    rw [← (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).surjective.range_eq, ← Set.image_univ]
    exact (TopologicalSpace.isSeparable_univ_iff.mpr hsep_l1).image
      (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).continuous
  have hl1 : ∀ M : Submodule ℝ C₀(ℕ, ℝ), IsClosed (M : Set C₀(ℕ, ℝ)) →
      IsEmpty (M ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) :=
    ((james_isShrinking_unconditional_tfae b).out 4 5).mp hsep_dual
  have hnr : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ)) :=
    ZeroAtInftyContinuousMap.not_surjective_inclusionInDoubleDual
  have hwck : NormedSpace.weakClusterNoncompactness ℝ C₀(ℕ, ℝ) (Metric.closedBall 0 1) = 1 :=
    NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hnr
  obtain ⟨hlow, -, -⟩ := main_theorem_D_of_no_lp_one b hl1
  obtain ⟨hsep_low, -⟩ := main_theorem_D_bidual_nonseparability b
  have hpos : 0 < (1 : ℝ) /
      (b.unconditionalConstant ^ 3 * basisConstant b.toSchauderBasis *
        (basisConstant b.toSchauderBasis + 1) ^ 2) := by
    have := unconditionalConstant_pos b
    have := basisConstant_pos b.toSchauderBasis
    positivity
  have hsep_pos :
      0 < Metric.nonseparability
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ))) 1) :=
    hpos.trans_le (by simpa only [hwck] using hsep_low)
  have hsep_eq :
      Metric.nonseparability
        (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ))) 1) = 1 :=
    Metric.nonseparability_closedBall_zero_one_eq_zero_or_one.resolve_left hsep_pos.ne'
  exact ⟨hl1, hnr, hwck, hpos.trans_le (by simpa only [hwck] using hlow), hsep_eq⟩

/-- Joint non-vacuity witness on `ℓ^1(ℕ, ℝ)`: `ℓ^1(ℕ, ℝ)` admits an unconditional basis and
contains no closed subspace isomorphic to `C₀(ℕ, ℝ)`, while `ℓ^1(ℕ, ℝ)` is non-reflexive with
`weakClusterNoncompactness = 1`, activating the `ℓ_1`-embedding bounds strictly above `0`. -/
theorem lp_one_unconditionalBasis_no_c0_nonreflexive_witness :
    (∀ M : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1), IsClosed (M : Set (lp (fun _ : ℕ ↦ ℝ) 1)) →
      IsEmpty (M ≃L[ℝ] C₀(ℕ, ℝ))) ∧
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
    NormedSpace.weakClusterNoncompactness ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (Metric.closedBall 0 1) = 1 ∧
    0 < isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1) := by
  let b := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 1) ENNReal.one_ne_top
  have hbc : b.toSchauderBasis.IsBoundedlyComplete :=
    lp.isBoundedlyComplete_toSchauderBasis_unconditionalBasis ENNReal.one_ne_top
  have hc0 : ∀ M : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
      IsClosed (M : Set (lp (fun _ : ℕ ↦ ℝ) 1)) → IsEmpty (M ≃L[ℝ] C₀(ℕ, ℝ)) :=
    ((james_isBoundedlyComplete_unconditional_tfae b).out 1 3).mp hbc
  have hnr :
      ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :=
    lp.not_surjective_inclusionInDoubleDual_one
  have hwck :
      NormedSpace.weakClusterNoncompactness ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (Metric.closedBall 0 1) =
        1 :=
    NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hnr
  obtain ⟨hlow, -⟩ := main_theorem_D_of_no_c0 b hc0
  have hpos : 0 < (1 : ℝ) /
      (b.unconditionalConstant * (basisConstant b.toSchauderBasis + 1) ^ 2) := by
    have := unconditionalConstant_pos b
    have := basisConstant_pos b.toSchauderBasis
    positivity
  exact ⟨hc0, hnr, hwck, hpos.trans_le (by simpa only [hwck] using hlow)⟩

end Witnesses

end

end Papers.arxiv_2104_06497
