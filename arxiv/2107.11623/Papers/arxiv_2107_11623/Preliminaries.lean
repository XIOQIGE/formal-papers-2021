/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Goud Boddu, Rahul Jain, Han-Hsuan
   Lin, "On relating one-way classical and quantum communication complexities",
   arXiv:2107.11623, https://arxiv.org/abs/2107.11623, DOI:
   https://doi.org/10.22331/q-2023-05-22-1010. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Probability.MutualInformation
public import PaperLib.Computability.CommunicationComplexity.OneWay
public import PaperLib.InformationTheory.Quantum.ClassicalShadow
public import PaperLib.InformationTheory.Quantum.MaxInformation
public import PaperLib.InformationTheory.Quantum.PrettyGoodMeasurement
public import PaperLib.InformationTheory.Quantum.StabilizerDesign
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-!
# Preliminaries of arXiv:2107.11623

This module provides 1:1 recalls and paper-specific definitions for Section 2 ("Preliminary") of
Boddu, Jain, and Lin, *On relating one-way classical and quantum communication complexities*
(`arXiv:2107.11623`), including:

* Quantum information definitions (Definitions 1–6) and Facts 1–5 (`rhoablessthanrhoaidentity`,
  `fact:mono`, `fact:naimark`, `fact:imax-dim-bound`, `fact:boundnew`).
* Hilbert-space projectors, guessing probability, Pretty Good Measurement (Definitions 7–9),
  and Fact 6 (`thm:pgm-opt`, Renes 2017).
* One-way classical and quantum communication complexity models (Definitions 10–12), Yao's
  principle (Fact 7, `yaofact1`), column sparsity (Definition 13, `def:sparsity`), Markov chains
  (Definition 14, `def:mc`), JRS message compression (Fact 8, `fact:compress`), Markov's
  inequality (Fact 9, `fact:markov`), projector Frobenius-rank identity (Fact 10,
  `factprojfrobrank`), and classical shadow estimation (Fact 11, `hk_trace`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2107_11623

open Matrix Finset Cslib Cslib.Quantum Cslib.Probability
open PaperLib.Quantum PaperLib.Communication
open scoped MatrixOrder ComplexOrder Kronecker Cslib.Probability.PMF

/-! ### Section 2: Quantum Information Definitions and Facts 1–6 -/

/-- Definition 1 (part 1): Squared Frobenius (Schatten-2) norm `‖A‖_F²`. -/
public noncomputable abbrev frobeniusNormSq := @PaperLib.Quantum.frobeniusNormSq

/-- Definition 1 (part 2): Trace distance `Δ(ρ, σ) = ½ ‖ρ - σ‖₁`. -/
public noncomputable abbrev traceDistance := @Cslib.Quantum.traceDistance

/-- Definition 2 (`def:entropy`): von Neumann entropy `S(ρ)` (base-2 scaling of
`Cslib.Quantum.vonNeumannEntropy`). -/
public noncomputable def vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy ρ / Real.log 2

/-- Definition 3 (`def:relentropy`): Quantum relative entropy `D(ρ ‖ σ)` (in nats, from
`Cslib.Quantum.relativeEntropy`). -/
public noncomputable abbrev relativeEntropy := @Cslib.Quantum.relativeEntropy

/-- Definition 4: Max-relative entropy `D_max(ρ ‖ σ) = inf {λ | ρ ≤ 2^λ σ}`. -/
public noncomputable abbrev maxRelativeEntropy := @PaperLib.Quantum.maxRelativeEntropy

/-- Definition 5 (`def:maxinfo`): Max-information `I_max(A : B)_ρ`. -/
public noncomputable abbrev maxInformation := @PaperLib.Quantum.maxInformation

/-- Definition 6 (`def:mutinfo`): Quantum mutual information `I(A : B)_ρ` (in nats) and classical
conditional mutual information `I(A : C | B)`. -/
public noncomputable abbrev quantumMutualInformation := @Cslib.Quantum.mutualInformation

/-- Classical conditional mutual information `I(A : C | B)` (Definition 6). -/
public noncomputable abbrev classicalCondMutualInfo := @Cslib.Probability.PMF.condMutualInfo

/-- Classical–quantum state `ρ_XQ = ∑_x p(x) |x⟩⟨x| ⊗ ρ_x`. -/
public noncomputable abbrev cqState := @PaperLib.Quantum.cqState

/-- Fact 1 (`rhoablessthanrhoaidentity`, part 1): `ρ_XA ≤ 1_X ⊗ ρ_A`. -/
public theorem fact1_cq_le_id_tensor_marginal {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    cqState p ρ ≤ (1 : Matrix X X ℂ) ⊗ₖ partialTraceLeft (cqState p ρ) :=
  PaperLib.Quantum.cqState_le_one_kronecker p hρ

/-- Fact 1 (`rhoablessthanrhoaidentity`, part 2): `ρ_XA ≤ ρ_X ⊗ 1_A`. -/
public theorem fact1_cq_le_marginal_tensor_id {X ι : Type*} [Finite X] [DecidableEq X] [Fintype ι]
    [DecidableEq ι] (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    cqState p ρ ≤ partialTraceRight (cqState p ρ) ⊗ₖ (1 : Matrix ι ι ℂ) :=
  PaperLib.Quantum.cqState_le_kronecker_one p hρ

/-- Fact 2 (`fact:mono`, part 1): Monotonicity of `I_max` under CPTP Kraus channels. -/
public theorem fact2_imax_monotonicity {X ι κ α : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    [DecidableEq ι] [Fintype κ] (s : Finset α) (K : α → Matrix κ ι ℂ)
    (hK : IsKrausChannel s K) {ρ : Matrix (X × ι) (X × ι) ℂ} (hρ : IsDensityMatrix ρ) :
    maxInformation (krausApply s (fun j ↦ (1 : Matrix X X ℂ) ⊗ₖ K j) ρ) ≤
      maxInformation ρ :=
  PaperLib.Quantum.maxInformation_kraus_le s K hK hρ

/-- Fact 2 (`fact:mono`, part 2): `I_max(X : A)_ρ ≤ log₂ |A|` for any cq-state `ρ_XA`. -/
public theorem fact2_imax_le_log_dim {X ι : Type*} [Finite X] [DecidableEq X] [Fintype ι]
    [Nonempty ι] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    maxInformation (cqState p ρ) ≤ ((Real.logb 2 (Fintype.card ι : ℝ) : ℝ) : WithTop ℝ) :=
  PaperLib.Quantum.maxInformation_cqState_le_logb_card p hρ

/-- Fact 3 (`fact:naimark`): Naimark's dilation theorem. -/
public theorem fact3_naimark_dilation {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z]
    [DecidableEq Z] (M : Z → Matrix ι ι ℂ) (hM : ∑ z : Z, (M z)ᴴ * M z = 1) (z₀ : Z) :
    ∃ (U : Matrix (ι × Z) (ι × Z) ℂ), U ∈ unitaryGroup (ι × Z) ℂ ∧
      ∀ (ρ : Matrix ι ι ℂ) (z : Z),
        ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single z z (1 : ℂ) *
          (U * (ρ ⊗ₖ Matrix.single z₀ z₀ (1 : ℂ)) * Uᴴ)).trace =
        (M z * ρ * (M z)ᴴ).trace :=
  PaperLib.Quantum.naimark_dilation M hM z₀

/-- Fact 4 (`fact:imax-dim-bound`, Berta–Christandl–Renner Lemma B.7):
`I_max(A : B)_ρ ≤ 2 log₂ min(|A|, |B|)`. -/
public theorem fact4_imax_le_two_log_min {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) :
    maxInformation ρ ≤
      ((2 * Real.logb 2 (min (Fintype.card ι) (Fintype.card κ) : ℝ) : ℝ) : WithTop ℝ) :=
  PaperLib.Quantum.maxInformation_le_two_mul_logb_min hρ

/-- Fact 5 (`fact:boundnew`): `I_max(X : B D)_ρ ≤ 2 log₂ |D|` when `ρ_XB = ρ_X ⊗ ρ_B`. -/
public theorem fact5_imax_product_marginal {X B D : Type*} [Fintype X] [Fintype B]
    [Fintype D] [Nonempty D]
    {ρ : Matrix (X × B × D) (X × B × D) ℂ} (hρ : IsDensityMatrix ρ)
    (hprod : partialTraceRight (reindex (Equiv.prodAssoc X B D).symm
        (Equiv.prodAssoc X B D).symm ρ) =
      partialTraceRight ρ ⊗ₖ partialTraceLeft
        (partialTraceRight (reindex (Equiv.prodAssoc X B D).symm
          (Equiv.prodAssoc X B D).symm ρ))) :
    maxInformation ρ ≤ ((2 * Real.logb 2 (Fintype.card D : ℝ) : ℝ) : WithTop ℝ) :=
  PaperLib.Quantum.maxInformation_le_two_mul_logb_of_product_marginal hρ hprod

/-- Definition 7 (`def:ProjHilbert`): Orthogonal projector onto a subspace `W ⊆ ℂ^ι`. -/
@[expose] public noncomputable def hilbertProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (EuclideanSpace ℂ ι)) : Matrix ι ι ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis
    (EuclideanSpace.basisFun ι ℂ).toBasis
    W.starProjection.toLinearMap

/-- Definition 8 (part 1): Guessing probability of a POVM `M` on `(p, ρ)`. -/
public noncomputable abbrev guessingProb := @PaperLib.Quantum.guessingProb

/-- Definition 8 (part 2): Optimal guessing probability `p_g^{opt}(X | Q)_ρ`. -/
public noncomputable abbrev optGuessingProb := @PaperLib.Quantum.optGuessingProb

/-- Definition 9 (part 1): Pretty Good Measurement POVM. -/
public noncomputable abbrev pgmPOVM := @PaperLib.Quantum.pgmPOVM

/-- Definition 9 (part 2): PGM guessing probability `p_g^{pgm}(X | Q)_ρ`. -/
public noncomputable abbrev pgmGuessingProb := @PaperLib.Quantum.pgmGuessingProb

/-- Fact 6 (`thm:pgm-opt`, Renes 2017): Optimality of the Pretty Good Measurement,
`p_g^{pgm}(X | Q)_ρ ≥ g(p_g^{opt}(X | Q)_ρ)` where `g(x) = x² + (1 - x)² / (d - 1)`. -/
public theorem fact6_pgm_optimality {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    (hd : 2 ≤ Fintype.card X) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    renesPgmBound (Fintype.card X) (optGuessingProb p ρ) ≤ pgmGuessingProb p ρ hρ :=
  PaperLib.Quantum.pgm_optimality hd p hρ

/-! ### Section 2: One-Way Communication Complexity Definitions and Facts 7–11 -/

/-- Definitions 10–11: Classical one-way public-coin complexity `R¹_ε(f)`. -/
public noncomputable abbrev R1 := @PaperLib.Communication.classicalOneWayComplexity

/-- Definitions 10–11: Distributional classical one-way complexity `R^{1,μ}_ε(f)`. -/
public noncomputable abbrev R1_dist := @PaperLib.Communication.classicalOneWayDistComplexity

/-- Definitions 10–11: Worst-case-`y` distributional classical one-way complexity
`R^{1,μ_X}_ε(f)`. -/
public noncomputable abbrev R1_worstY := @PaperLib.Communication.classicalOneWayWorstYComplexity

/-- Definition 12: Quantum one-way worst-case complexity `Q¹_ε(f)`. -/
public noncomputable abbrev Q1 := @PaperLib.Communication.quantumOneWayComplexity

/-- Definition 12: Distributional quantum one-way complexity `Q^{1,μ}_ε(f)`. -/
public noncomputable abbrev Q1_dist := @PaperLib.Communication.quantumOneWayDistComplexity

/-- Definition 12: Worst-case-`y` distributional quantum one-way complexity `Q^{1,μ_X}_ε(f)`. -/
public noncomputable abbrev Q1_worstY := @PaperLib.Communication.quantumOneWayWorstYComplexity

/-- Definition 12: Entanglement-assisted quantum one-way complexity `Q^{1,*}_ε(f)`. -/
public noncomputable abbrev Q1_star := @PaperLib.Communication.entangledQuantumOneWayComplexity

/-- Definition 12: Distributional entanglement-assisted quantum complexity `Q^{1,μ,*}_ε(f)`. -/
public noncomputable abbrev Q1_star_dist :=
    @PaperLib.Communication.entangledQuantumOneWayDistComplexity

/-- Definition 12: Worst-case-`y` distributional entanglement-assisted complexity
`Q^{1,μ_X,*}_ε(f)`. -/
public noncomputable abbrev Q1_star_worstY :=
    @PaperLib.Communication.entangledQuantumOneWayWorstYComplexity

/-- Fact 7 (`yaofact1`, classical part): Yao's minimax principle `R¹_ε(f) = sup_μ R^{1,μ}_ε(f)`. -/
public theorem fact7_yao_classical {X Y Z : Type*} [Fintype X] [Fintype Y] [Nonempty Z]
    (ε : ℝ) (f : X → Y → Option Z) :
    R1 ε f = ⨆ μ : PMF (X × Y), R1_dist ε f μ :=
  PaperLib.Communication.classicalOneWayComplexity_eq_iSup_distComplexity ε f

/-- Fact 7 (`yaofact1`, quantum averaging direction): `sup_μ Q^{1,μ,*}_ε(f) ≤ Q^{1,*}_ε(f)`. -/
public theorem fact7_yao_quantum_star_ge {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (ε : ℝ) (f : X → Y → Option Z) :
    (⨆ μ : PMF (X × Y), Q1_star_dist ε f μ) ≤ Q1_star ε f := by
  refine iSup_le fun μ ↦ ?_
  refine le_iInf fun ⟨P, hP⟩ ↦ ?_
  have hdist : P.distError f μ ≤ ε := by
    calc
      P.distError f μ = ∑ q : X × Y, (μ q).toReal * P.pointError f q.1 q.2 := rfl
      _ ≤ ∑ q : X × Y, (μ q).toReal * ε :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hP q.1 q.2) ENNReal.toReal_nonneg
      _ = ε := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  exact iInf_le_of_le ⟨P, hdist⟩ le_rfl

/-- Definition 13 (`def:sparsity`): Column sparsity `CS(f) = max_y min(|S^y_0|, |S^y_1|)`
of a partial Boolean function `f : X × Y → {0, 1, ⊥}`. -/
@[expose] public def columnSparsity {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Option Bool) : ℕ :=
  Finset.univ.sup fun y : Y ↦
    min (Finset.univ.filter fun x : X ↦ f x y = some false).card
        (Finset.univ.filter fun x : X ↦ f x y = some true).card

/-- Helper: extracting a concrete witness from `⨅ x : {x // P x}, c x ≤ n` in `ℕ∞`. -/
public theorem enat_iInf_subtype_natCast_le_iff {α : Type*} {P : α → Prop} {c : α → ℕ} {n : ℕ} :
    (⨅ x : {x // P x}, (c x.1 : ℕ∞)) ≤ (n : ℕ∞) ↔ ∃ a, P a ∧ c a ≤ n := by
  classical
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have hge : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ x : {x // P x}, (c x.1 : ℕ∞) :=
      le_iInf fun ⟨a, ha⟩ ↦ Nat.cast_le.mpr (hall a ha)
    have hlt : (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self n)
    exact not_lt_of_ge (hge.trans h) hlt
  · rintro ⟨a, ha, hle⟩
    exact (iInf_le (fun x : {x // P x} ↦ (c x.1 : ℕ∞)) ⟨a, ha⟩).trans (Nat.cast_le.mpr hle)

/-- Helper: upper-bounding an `ℕ∞` subtype infimum by a specific witness. -/
public theorem enat_iInf_subtype_le {α : Type*} {P : α → Prop} {c : α → ℕ∞} {a : α} (ha : P a) :
    (⨅ x : {x // P x}, c x.1) ≤ c a :=
  iInf_le (fun x : {x // P x} ↦ c x.1) ⟨a, ha⟩

/-- Definition 14 (`def:mc`): Classical Markov chain `A ↔ B ↔ C`, i.e., `I(A : C | B) = 0`. -/
public def IsMarkovChain {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (joint : PMF (B × A × C)) : Prop :=
  Cslib.Probability.PMF.condMutualInfo joint = 0

/-- Fact 8 (`fact:compress`, JRS03/JRS05): Rejection-sampling message compression. -/
public theorem fact8_jrs_message_compression {X C : Type*} [Fintype C]
    (cond : X → PMF C) (σ : PMF C) (S : Set X) (k : ℕ) {η : ℝ} (hη : 0 < η)
    (hdom : ∀ x ∈ S, ∀ y : C, (cond x y).toReal ≤ (2 : ℝ) ^ k * (σ y).toReal) :
    let m := jrsExtraBits η
    let N := 2 ^ (k + m)
    ∃ (alice : (Fin N → C) → X → PMF (BitString (k + m)))
      (dec : (Fin N → C) → BitString (k + m) → C),
      ∀ x ∈ S,
        dist (cond x)
          ((PMF.pi (fun _ : Fin N ↦ σ)).bind fun r ↦ (alice r x).map (dec r)) ≤ η :=
  PaperLib.Communication.jrs_rejection_sampling_simulation cond σ S k hη hdom

/-- Fact 9 (`fact:markov`): Markov's inequality for nonnegative real functions on finite PMFs:
`a * Pr[g ≥ a] ≤ E[g]`. -/
public theorem fact9_markov_inequality {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ)
    (hg : ∀ x, 0 ≤ g x) {a : ℝ} (ha : 0 < a) :
    (p.toOuterMeasure {x | a ≤ g x}).toReal ≤ (∑ x : α, (p x).toReal * g x) / a := by
  classical
  rw [le_div_iff₀ ha, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ by
      simp only [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top])]
  have hind : (∑ x : α, ({x | a ≤ g x}.indicator (⇑p) x).toReal) =
      ∑ x ∈ Finset.univ.filter (fun x ↦ a ≤ g x), (p x).toReal := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [hind, Finset.sum_mul]
  calc
    ∑ x ∈ Finset.univ.filter (fun x ↦ a ≤ g x), (p x).toReal * a
        ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ a ≤ g x), (p x).toReal * g x :=
      Finset.sum_le_sum fun x hx ↦
        mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 ENNReal.toReal_nonneg
    _ ≤ ∑ x : α, (p x).toReal * g x :=
      Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hg x)

/-- Fact 10 (`factprojfrobrank`): For any orthogonal projector `Π`, `‖Π‖_F² = rank(Π)`. -/
public theorem fact10_projector_frobenius_sq_eq_rank {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P) :
    frobeniusNormSq P = (P.rank : ℝ) :=
  PaperLib.Quantum.frobeniusNormSq_eq_rank_of_isProjection hH hP

/-- Fact 11 (`hk_trace`, Huang–Kueng–Preskill 2020): Classical shadow trace estimation via random
stabilizer measurements and median-of-means. -/
public theorem fact11_classical_shadow {n : ℕ} {a ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ)
    (ρ : Matrix (BitString n) (BitString n) ℂ) (hρ : IsDensityMatrix ρ)
    (A : Matrix (BitString n) (BitString n) ℂ) (hA : A.IsHermitian)
    (hfrob : frobeniusNormSq A ≤ a) :
    let K := shadowBlocks δ
    let M := shadowBlockSize a ε
    let S := PMF.pi (fun _ : Fin K × Fin M ↦ randomStabMeasurement ρ hρ)
    1 - δ ≤ (S.toOuterMeasure
      {s | |shadowEstimator a ε δ A s - (A * ρ).trace.re| ≤ ε}).toReal :=
  PaperLib.Quantum.classical_shadow_trace_estimation hε hδ0 ρ hρ A hA hfrob

end Papers.arxiv_2107_11623
