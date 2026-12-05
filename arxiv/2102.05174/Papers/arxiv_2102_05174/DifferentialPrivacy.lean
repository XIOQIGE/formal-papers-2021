module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aravind Gollakota, Daniel Liang, "On the
   Hardness of PAC-learning Stabilizer States with Noise", arXiv:2102.05174,
   https://arxiv.org/abs/2102.05174, DOI: https://doi.org/10.22331/q-2022-02-02-640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05174.Defs
public import Papers.arxiv_2102_05174.NoiseTolerance
public import Papers.arxiv_2102_05174.ProductStates
public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Connections to differential privacy

This module formalizes Section 6 of Gollakota–Liang (`arXiv:2102.05174`):

* **Definition 6.1 (`main.tex:543–545`)**: `IsAlphaDPLearner` (pure `(α, 0)`-differential privacy
  with respect to `Cslib.Privacy.HammingAdjacent`) and its pointwise characterization
  `isAlphaDPLearner_iff_pointwise`.
* **Theorem 6.2 (`thm:sq_dp`, `main.tex:549–551`)**: disjoint-block discrete-Laplace SQ simulation
  (`dpSimulateSQ`), exact `(α, 0)`-differential privacy via parallel composition
  (`dpSimulateSQ_isAlphaDPLearner`), Hoeffding + discrete-Laplace accuracy
  (`dpSimulateSQ_accuracy`), and full SQ-to-DP-PAC reductions with explicit sample complexity
  `O(q log(q / δ) (1 / (α τ) + 1 / τ²))` for Boolean SQ learners (`sq_implies_dp_pac`), p-concept
  SQ learners (`pconcept_sq_implies_dp_pac`), and quantum SQ learners (`quantum_sq_implies_dp_pac`).
* **Theorem 6.3 (`main.tex:559–561`)**: copy-level quantum differential privacy (`copyLiftLearner`,
  `copyLiftLearner_isAlphaDP`, `quantum_sq_implies_copy_dp_pac`), replacing classical examples with
  copies of quantum states.
* **Definition 6.4 (`main.tex:565–567`)**: Aaronson–Rothblum quantum differential privacy for
  measurements (`embedQubitChannel`, `SingleQubitNeighbor`, `IsAlphaDPQuantumMeasurement`),
  together with `productState_singleQubitNeighbor` verifying that product states differing on a
  single qubit are single-qubit neighbors via a concrete single-qubit replacement Kraus channel.
* Concrete non-degenerate joint-hypothesis witnesses confirming non-vacuity of the main definitions
  and theorems.
-/

public section

namespace Papers.arxiv_2102_05174

open Matrix Complex Finset
open Cslib Cslib.Quantum Cslib.MachineLearning Cslib.MachineLearning.StatisticalQuery
open Cslib.Privacy Cslib.Probability
open scoped BigOperators ENNReal ComplexOrder MatrixOrder

/-! ### Definition 6.1: Differential privacy for PAC learners -/

/-- **Definition 6.1 (`main.tex:543–545`, Dwork–Roth)**:
a randomized learner `L : (Fin m → Ex) → PMF H` is `α`-differentially private (`α`-DP) if it is
`(α, 0)`-differentially private with respect to single-entry `HammingAdjacent` datasets. -/
@[expose] def IsAlphaDPLearner {m : ℕ} {Ex H : Type*} (L : (Fin m → Ex) → PMF H) (α : ℝ) : Prop :=
  DifferentiallyPrivate HammingAdjacent L α 0

/-- Pointwise characterization matching `main.tex:544`:
`Pr[L(S) = h] ≤ e^α Pr[L(S') = h]` for all Hamming-adjacent datasets `S, S'` and every `h`. -/
theorem isAlphaDPLearner_iff_pointwise {m : ℕ} {Ex H : Type*} (L : (Fin m → Ex) → PMF H) (α : ℝ) :
    IsAlphaDPLearner L α ↔
      ∀ ⦃S S' : Fin m → Ex⦄, HammingAdjacent S S' →
        ∀ h : H, L S h ≤ ENNReal.ofReal (Real.exp α) * L S' h :=
  DifferentiallyPrivate.iff_apply_le

/-! ### Disjoint-block discrete-Laplace SQ simulator (Theorem 6.2) -/

/-- Quantized empirical sum `⌊K · ∑_{j=1}^m φ(x_j, y_j)⌋ ∈ ℤ` on a block of `m` examples. -/
noncomputable def quantizedSum {X : Type} {m : ℕ} (K : ℕ) (φ : Query X)
    (block : Fin m → X × Bool) : ℤ :=
  ⌊(K : ℝ) * ∑ j : Fin m, φ.toFun (block j).1 (block j).2⌋

/-- Changing one example in a block changes `quantizedSum K φ` by at most `2 K`. -/
theorem sensitivity_quantizedSum {X : Type} {m : ℕ} (K : ℕ) (φ : Query X) :
    Sensitivity HammingAdjacent (fun b : Fin m → X × Bool => (quantizedSum K φ b : ℝ))
      (2 * (K : ℝ)) := by
  classical
  intro b₁ b₂ hadj
  by_cases heq : b₁ = b₂
  · subst heq; simp
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp heq
    have hb₂ : b₂ = Function.update b₁ j₀ (b₂ j₀) := hadj.eq_update hj₀
    have hsum_diff : (∑ j : Fin m, φ.toFun (b₁ j).1 (b₁ j).2) -
        (∑ j : Fin m, φ.toFun (b₂ j).1 (b₂ j).2) =
        φ.toFun (b₁ j₀).1 (b₁ j₀).2 - φ.toFun (b₂ j₀).1 (b₂ j₀).2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
      · intro j _ hne
        rw [hb₂, Function.update_of_ne hne, sub_self]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hdiff_le : |(∑ j : Fin m, φ.toFun (b₁ j).1 (b₁ j).2) -
        (∑ j : Fin m, φ.toFun (b₂ j).1 (b₂ j).2)| ≤ 2 := by
      rw [hsum_diff]
      have h1 := abs_le.mp (φ.abs_le_one (b₁ j₀).1 (b₁ j₀).2)
      have h2 := abs_le.mp (φ.abs_le_one (b₂ j₀).1 (b₂ j₀).2)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff_bounds := abs_le.mp hdiff_le
    have hK_nonneg : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hle1 : (K : ℝ) * ∑ j : Fin m, φ.toFun (b₁ j).1 (b₁ j).2 ≤
        (K : ℝ) * ∑ j : Fin m, φ.toFun (b₂ j).1 (b₂ j).2 + ((2 * (K : ℤ) : ℤ) : ℝ) := by
      push_cast; nlinarith
    have hle2 : (K : ℝ) * ∑ j : Fin m, φ.toFun (b₂ j).1 (b₂ j).2 ≤
        (K : ℝ) * ∑ j : Fin m, φ.toFun (b₁ j).1 (b₁ j).2 + ((2 * (K : ℤ) : ℤ) : ℝ) := by
      push_cast; nlinarith
    have hf1 : quantizedSum K φ b₁ ≤ quantizedSum K φ b₂ + 2 * (K : ℤ) := by
      unfold quantizedSum
      simpa only [Int.floor_add_intCast] using Int.floor_mono hle1
    have hf2 : quantizedSum K φ b₂ ≤ quantizedSum K φ b₁ + 2 * (K : ℤ) := by
      unfold quantizedSum
      simpa only [Int.floor_add_intCast] using Int.floor_mono hle2
    have hR1 : (quantizedSum K φ b₁ : ℝ) ≤ (quantizedSum K φ b₂ : ℝ) + 2 * (K : ℝ) := by
      exact_mod_cast hf1
    have hR2 : (quantizedSum K φ b₂ : ℝ) ≤ (quantizedSum K φ b₁ : ℝ) + 2 * (K : ℝ) := by
      exact_mod_cast hf2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Single-block `(α, 0)`-differentially private statistical query answer using discrete Laplace
noise of scale `2 K / α`. -/
noncomputable def dpQueryBlock {X : Type} {m : ℕ} (α : ℝ) (hα : 0 < α) (K : ℕ) (hK : 0 < K)
    (φ : Query X) (block : Fin m → X × Bool) : PMF ℝ :=
  (addNoise (quantizedSum K φ) (discreteLaplace ((2 * (K : ℝ)) / α) (by positivity)) block).map
    fun z : ℤ => (z : ℝ) / ((K : ℝ) * (m : ℝ))

/-- Each single-block query mechanism is `(α, 0)`-differentially private. -/
theorem dpQueryBlock_differentiallyPrivate {X : Type} {m : ℕ} (α : ℝ) (hα : 0 < α) (K : ℕ)
    (hK : 0 < K) (φ : Query X) :
    DifferentiallyPrivate HammingAdjacent (dpQueryBlock α hα K hK φ (m := m)) α 0 :=
  (differentiallyPrivate_addNoise_discreteLaplace (by positivity : (0 : ℝ) < 2 * (K : ℝ))
    (sensitivity_quantizedSum K φ) hα).map (fun z : ℤ => (z : ℝ) / ((K : ℝ) * (m : ℝ)))

/-- Accuracy of a single-block DP query estimator under `m` i.i.d. examples from `exPMF`:
for `K ≥ 3 / τ` and `m ≥ 1`, the answer deviates from the true query expectation `μ` by more than
`τ` with probability at most `2 exp(-m τ² / 18) + 2 exp(-α m τ / 6)`. -/
theorem dpQueryBlock_accuracy {X : Type} [Fintype X] {m : ℕ} (hm : 0 < m)
    {α : ℝ} (hα : 0 < α) {K : ℕ} (hK : 0 < K) {τ : ℝ} (hτ : 0 < τ)
    (hKτ : 3 / τ ≤ (K : ℝ)) (exPMF : PMF (X × Bool)) (φ : Query X) :
    let μ : ℝ := ∑ p : X × Bool, (exPMF p).toReal * φ.toFun p.1 p.2
    ((Probability.PMF.pi fun _ : Fin m => exPMF).bind
      (dpQueryBlock α hα K hK φ)).toOuterMeasure { r | τ < |r - μ| } ≤
      ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * τ ^ 2 / 18)) +
        ENNReal.ofReal (2 * Real.exp (-(α * (m : ℝ) * τ) / 6)) := by
  intro μ
  let P := Probability.PMF.pi fun _ : Fin m => exPMF
  let good : Set (Fin m → X × Bool) :=
    { b | |(∑ j : Fin m, φ.toFun (b j).1 (b j).2) / (m : ℝ) - μ| < τ / 3 }
  have hhoeff : P.toOuterMeasure goodᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * τ ^ 2 / 18)) := by
    have hcompl : goodᶜ =
        { b | τ / 3 ≤ |(∑ j : Fin m, φ.toFun (b j).1 (b j).2) / (m : ℝ) - μ| } := by
      ext b; simp [good]
    rw [hcompl]
    have h := Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := m) exPMF
      (fun p => φ.toFun p.1 p.2) (fun p => φ.abs_le_one p.1 p.2) (γ := τ / 3) (by positivity)
    have hexp : -((m : ℝ) * (τ / 3) ^ 2) / 2 = -(m : ℝ) * τ ^ 2 / 18 := by ring
    rwa [hexp] at h
  have hKm_pos : (0 : ℝ) < (K : ℝ) * (m : ℝ) := by positivity
  have hstep : ∀ b ∈ P.support, b ∈ good →
      (dpQueryBlock α hα K hK φ b).toOuterMeasure { r | τ < |r - μ| } ≤
        ENNReal.ofReal (2 * Real.exp (-(α * (m : ℝ) * τ) / 6)) := by
    intro b _ hb
    dsimp only [good, Set.mem_ofPred_eq] at hb
    let t : ℝ := (2 * (K : ℝ)) / α
    have ht : 0 < t := by positivity
    have hadd : addNoise (quantizedSum K φ) (discreteLaplace t ht) b =
        (discreteLaplace t ht).map (quantizedSum K φ b + ·) := by
      ext r
      rw [addNoise_apply, PMF.map_apply, tsum_eq_single (r - quantizedSum K φ b)]
      · simp
      · intro z hz
        exact ite_eq_right (by omega)
    rw [dpQueryBlock, hadd, PMF.map_comp, PMF.toOuterMeasure_map_apply]
    have hsub : ((fun z : ℤ => ((quantizedSum K φ b + z : ℤ) : ℝ) / ((K : ℝ) * (m : ℝ))) ⁻¹'
        { r | τ < |r - μ| }) ⊆ { z : ℤ | (K : ℝ) * (m : ℝ) * τ / 3 < |(z : ℝ)| } := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
      by_contra hle
      push Not at hle
      set S : ℝ := ∑ j : Fin m, φ.toFun (b j).1 (b j).2
      have hfloor_le : (quantizedSum K φ b : ℝ) ≤ (K : ℝ) * S := Int.floor_le _
      have hlt_floor : (K : ℝ) * S < (quantizedSum K φ b : ℝ) + 1 := Int.lt_floor_add_one _
      have hdisc : |((quantizedSum K φ b : ℝ) - (K : ℝ) * S) / ((K : ℝ) * (m : ℝ))| ≤ τ / 3 := by
        rw [abs_div, abs_of_pos hKm_pos]
        have hnum : |(quantizedSum K φ b : ℝ) - (K : ℝ) * S| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hinv : 1 / ((K : ℝ) * (m : ℝ)) ≤ τ / 3 := by
          rw [div_le_div_iff₀ hKm_pos (by norm_num)]
          have h3 : 3 ≤ (K : ℝ) * τ := (div_le_iff₀ hτ).mp hKτ
          nlinarith
        exact (div_le_div_of_nonneg_right hnum hKm_pos.le).trans hinv
      have hnoise : |(z : ℝ) / ((K : ℝ) * (m : ℝ))| ≤ τ / 3 := by
        rw [abs_div, abs_of_pos hKm_pos, div_le_iff₀ hKm_pos]
        linarith
      have hdecomp : ((quantizedSum K φ b + z : ℤ) : ℝ) / ((K : ℝ) * (m : ℝ)) - μ =
          ((quantizedSum K φ b : ℝ) - (K : ℝ) * S) / ((K : ℝ) * (m : ℝ)) +
            (S / (m : ℝ) - μ) + (z : ℝ) / ((K : ℝ) * (m : ℝ)) := by
        push_cast
        have hK_ne : (K : ℝ) ≠ 0 := by positivity
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        field_simp [hK_ne, hm_ne]
        ring
      have htri : |((quantizedSum K φ b + z : ℤ) : ℝ) / ((K : ℝ) * (m : ℝ)) - μ| ≤
          |((quantizedSum K φ b : ℝ) - (K : ℝ) * S) / ((K : ℝ) * (m : ℝ))| +
            |S / (m : ℝ) - μ| + |(z : ℝ) / ((K : ℝ) * (m : ℝ))| := by
        rw [hdecomp]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    refine ((discreteLaplace t ht).toOuterMeasure.mono hsub).trans ?_
    have htail := discreteLaplace_toOuterMeasure_lt_abs_le t ht (a := (K : ℝ) * (m : ℝ) * τ / 3)
      (by positivity)
    have hcancel : -((K : ℝ) * (m : ℝ) * τ / 3) / t = -(α * (m : ℝ) * τ) / 6 := by
      dsimp only [t]
      have hK_ne : (K : ℝ) ≠ 0 := by positivity
      field_simp [hK_ne, hα.ne']
      ring
    rwa [hcancel] at htail
  exact (Probability.PMF.toOuterMeasure_bind_failure_le P (dpQueryBlock α hα K hK φ) good
    { r | τ < |r - μ| } _ hstep).trans (add_le_add hhoeff le_rfl)

/-- Stateful oracle handler that consumes one disjoint block of `m` examples per statistical query
and returns a discrete-Laplace noisy estimate. -/
noncomputable def dpBlockHandler {X : Type} {m : ℕ} (α : ℝ) (hα : 0 < α) (K : ℕ) (hK : 0 < K)
    (φ : Query X) : StateT (List (Fin m → X × Bool)) PMF ℝ :=
  fun blocks =>
    match blocks with
    | [] => PMF.pure (0, [])
    | b :: rest => (dpQueryBlock α hα K hK φ b).map fun r => (r, rest)

/-- Simulate an adaptive SQ algorithm `A` on a list of disjoint `m`-example blocks. -/
noncomputable def dpSimulateBlocks {X H : Type} {m : ℕ} (α : ℝ) (hα : 0 < α) (K : ℕ) (hK : 0 < K)
    (A : SQAlgorithm X H) (blocks : List (Fin m → X × Bool)) : PMF H :=
  ((OracleComp.interpret (dpBlockHandler α hα K hK) A).run blocks).map Prod.fst

/-- Split a dataset of `q * m` examples into `q` disjoint blocks of size `m`. -/
def splitBlocks {Ex : Type} {q m : ℕ} (S : Fin (q * m) → Ex) : List (Fin m → Ex) :=
  List.ofFn fun t : Fin q => fun j : Fin m => S (finProdFinEquiv (t, j))

/-- The `(α, 0)`-differentially private PAC learner obtained by simulating an adaptive `q`-query SQ
algorithm `A` on `q` disjoint blocks of `m` examples using discrete Laplace noise. -/
noncomputable def dpSimulateSQ {X H : Type} {q m : ℕ} (α : ℝ) (hα : 0 < α) (K : ℕ) (hK : 0 < K)
    (A : SQAlgorithm X H) (S : Fin (q * m) → X × Bool) : PMF H :=
  dpSimulateBlocks α hα K hK A (splitBlocks (q := q) (m := m) S)

private def ListBlockAdj {Ex : Type} {m : ℕ} :
    List (Fin m → Ex) → List (Fin m → Ex) → Prop
  | [], [] => True
  | b₁ :: tl₁, b₂ :: tl₂ => (HammingAdjacent b₁ b₂ ∧ tl₁ = tl₂) ∨ (b₁ = b₂ ∧ ListBlockAdj tl₁ tl₂)
  | _, _ => False

private theorem listBlockAdj_refl {Ex : Type} {m : ℕ} (l : List (Fin m → Ex)) :
    ListBlockAdj l l := by
  induction l with
  | nil => trivial
  | cons b tl ih => exact Or.inr ⟨rfl, ih⟩

private theorem listBlockAdj_ofFn {Ex : Type} {q m : ℕ}
    {f g : Fin q → Fin m → Ex}
    (h : ∃ t₀ : Fin q, HammingAdjacent (f t₀) (g t₀) ∧ ∀ t, t ≠ t₀ → f t = g t) :
    ListBlockAdj (List.ofFn f) (List.ofFn g) := by
  induction q with
  | zero => obtain ⟨t₀, _⟩ := h; exact Fin.elim0 t₀
  | succ q ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    obtain ⟨t₀, ht₀, hrest⟩ := h
    cases t₀ using Fin.cases with
    | zero =>
      left
      refine ⟨ht₀, ?_⟩
      congr 1; funext j; exact hrest j.succ (Fin.succ_ne_zero j)
    | succ t' =>
      right
      refine ⟨hrest 0 (Fin.succ_ne_zero t').symm, ih ⟨t', ht₀, fun j hj => ?_⟩⟩
      exact hrest j.succ fun hc => hj (Fin.succ_injective _ hc)

private theorem listBlockAdj_splitBlocks {Ex : Type} {q m : ℕ} {S₁ S₂ : Fin (q * m) → Ex}
    (h : HammingAdjacent S₁ S₂) :
    ListBlockAdj (splitBlocks (q := q) (m := m) S₁) (splitBlocks (q := q) (m := m) S₂) := by
  by_cases heq : S₁ = S₂
  · subst heq; exact listBlockAdj_refl _
  · obtain ⟨idx, hidx⟩ := Function.ne_iff.mp heq
    let p₀ := finProdFinEquiv.symm idx
    refine listBlockAdj_ofFn ⟨p₀.1, ?_, ?_⟩
    · intro j₁ hj₁ j₂ hj₂
      have heq1 := h hj₁ hj₂
      exact congrArg Prod.snd (finProdFinEquiv.injective heq1)
    · intro t ht
      funext j
      by_contra hne
      have heq1 := h hne hidx
      have hpeq := congrArg finProdFinEquiv.symm heq1
      simp only [Equiv.symm_apply_apply] at hpeq
      exact ht (congrArg Prod.fst hpeq)

private theorem dpSimulateBlocks_pure {X H : Type} {m : ℕ} (α : ℝ) (hα : 0 < α) (K : ℕ)
    (hK : 0 < K) (a : H) (bs : List (Fin m → X × Bool)) :
    dpSimulateBlocks α hα K hK (pure a) bs = PMF.pure a := by
  simp only [dpSimulateBlocks, OracleComp.interpret_pure, StateT.run_pure,
    Probability.PMF.monad_pure_eq_pure, PMF.pure_map]

private theorem dpSimulateBlocks_liftBind_cons {X H : Type} {m : ℕ} (α : ℝ) (hα : 0 < α) (K : ℕ)
    (hK : 0 < K) (φ : Query X) (cont : ℝ → SQAlgorithm X H)
    (b : Fin m → X × Bool) (rest : List (Fin m → X × Bool)) :
    dpSimulateBlocks α hα K hK (OracleComp.query φ >>= cont) (b :: rest) =
      (dpQueryBlock α hα K hK φ b).bind fun r => dpSimulateBlocks α hα K hK (cont r) rest := by
  unfold dpSimulateBlocks
  rw [OracleComp.interpret_bind, OracleComp.interpret_query]
  change PMF.map Prod.fst (((dpQueryBlock α hα K hK φ b).map fun r => (r, rest)).bind
    fun p => (OracleComp.interpret (dpBlockHandler α hα K hK) (cont p.1)).run p.2) = _
  rw [PMF.map_bind, PMF.bind_map]
  rfl

/-- **Parallel composition for adaptive `q`-query SQ simulation**:
on block-adjacent lists of length at least `q`, `dpSimulateBlocks` satisfies exact `(α, 0)`-DP
with zero privacy degradation in `q`. -/
private theorem dpSimulateBlocks_apply_le {X H : Type} {q m : ℕ} {α : ℝ} (hα : 0 < α) {K : ℕ}
    (hK : 0 < K) {A : SQAlgorithm X H} (hq : A.IsQueryBounded q)
    {bs₁ bs₂ : List (Fin m → X × Bool)} (hlen : q ≤ bs₁.length) (hadj : ListBlockAdj bs₁ bs₂)
    (h : H) :
    dpSimulateBlocks α hα K hK A bs₁ h ≤
      ENNReal.ofReal (Real.exp α) * dpSimulateBlocks α hα K hK A bs₂ h := by
  induction hq generalizing bs₁ bs₂ with
  | pure a n =>
    rw [dpSimulateBlocks_pure, dpSimulateBlocks_pure]
    have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp α) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hα.le)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp zero_le
  | liftBind φ cont n _ ih =>
    cases bs₁ with
    | nil => simp at hlen
    | cons b₁ tl₁ =>
      cases bs₂ with
      | nil => cases hadj
      | cons b₂ tl₂ =>
        rw [dpSimulateBlocks_liftBind_cons, dpSimulateBlocks_liftBind_cons,
          PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
        rcases hadj with ⟨hb, htl⟩ | ⟨hb, htl⟩
        · subst htl
          refine tsum_le_tsum fun r => ?_
          rw [← mul_assoc]
          have hdp := (DifferentiallyPrivate.iff_apply_le.mp
            (dpQueryBlock_differentiallyPrivate α hα K hK φ)) hb r
          exact mul_le_mul_of_nonneg_right hdp zero_le
        · subst hb
          refine tsum_le_tsum fun r => ?_
          rw [mul_left_comm]
          have hlen' : n ≤ tl₁.length := by simp at hlen; omega
          exact mul_le_mul_of_nonneg_left (ih r hlen' htl) zero_le

/-- **Differential privacy of `dpSimulateSQ`**:
for any `q`-query adaptive SQ algorithm `A`, `dpSimulateSQ` is an `α`-DP learner on `q * m`
examples (with respect to single-example `HammingAdjacent`). -/
theorem dpSimulateSQ_isAlphaDPLearner {X H : Type} {q m : ℕ} {α : ℝ} (hα : 0 < α) {K : ℕ}
    (hK : 0 < K) {A : SQAlgorithm X H} (hq : A.IsQueryBounded q) :
    IsAlphaDPLearner (dpSimulateSQ (q := q) (m := m) α hα K hK A) α :=
  DifferentiallyPrivate.of_apply_le fun _ _ hadj h =>
    dpSimulateBlocks_apply_le hα hK hq (by simp [splitBlocks]) (listBlockAdj_splitBlocks hadj) h

private theorem pi_splitBlocks_eq {Ex : Type} [Finite Ex] (q m : ℕ) (p : PMF Ex) :
    (Probability.PMF.pi fun _ : Fin (q * m) => p).map (splitBlocks (q := q) (m := m)) =
      (Probability.PMF.pi fun _ : Fin q =>
        Probability.PMF.pi fun _ : Fin m => p).map List.ofFn := by
  classical
  let e : (Fin (q * m) → Ex) ≃ (Fin q → Fin m → Ex) :=
    { toFun := fun S t j => S (finProdFinEquiv (t, j))
      invFun := fun B idx => B (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      left_inv := fun S => by funext idx; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun B => by funext t j; simp only [Equiv.symm_apply_apply] }
  have hmap_e : (Probability.PMF.pi fun _ : Fin (q * m) => p).map e =
      Probability.PMF.pi fun _ : Fin q => Probability.PMF.pi fun _ : Fin m => p := by
    ext B
    rw [PMF.map_apply, tsum_eq_single (e.symm B)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, Probability.PMF.pi_apply]
      rw [← Fintype.prod_prod_type']
      exact (Fintype.prod_equiv finProdFinEquiv _ _ fun x => by
        dsimp only [e, Equiv.coe_fn_symm_mk]
        rw [Equiv.symm_apply_apply]).symm
    · intro S hS
      exact ite_eq_right fun hc => hS (by rw [hc, Equiv.symm_apply_apply])
  have hcomp : splitBlocks (q := q) (m := m) = List.ofFn ∘ e := rfl
  rw [hcomp, ← PMF.map_comp, hmap_e]

private theorem pi_ofFn_succ {B : Type} [Finite B] (k : ℕ) (P : PMF B) :
    (Probability.PMF.pi fun _ : Fin (k + 1) => P).map List.ofFn =
      P.bind fun b => ((Probability.PMF.pi fun _ : Fin k => P).map List.ofFn).map (b :: ·) := by
  classical
  let e : (Fin (k + 1) → B) ≃ B × (Fin k → B) :=
    { toFun := fun f => (f 0, fun i => f i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun f => by funext i; refine Fin.cases (by simp) (fun j => by simp) i
      right_inv := fun ⟨b, g⟩ => by ext <;> simp }
  have hpair : (Probability.PMF.pi fun _ : Fin (k + 1) => P).map e =
      P.bind fun b => (Probability.PMF.pi fun _ : Fin k => P).map fun g => (b, g) := by
    ext ⟨b, g⟩
    rw [PMF.map_apply, tsum_eq_single (e.symm (b, g))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single b]
      · rw [tsum_eq_single g]
        · simp only [↓reduceIte, Probability.PMF.pi_apply, Fin.prod_univ_succ]
          rfl
        · intro g' hg'
          exact ite_eq_right fun hc => hg' (congrArg Prod.snd hc).symm
      · intro b' hb'
        exact mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun a =>
          ite_eq_right fun hc => hb' (congrArg Prod.fst hc).symm)
    · intro f hf
      exact ite_eq_right fun hc => hf (by rw [hc, Equiv.symm_apply_apply])
  have hofFn : (List.ofFn : (Fin (k + 1) → B) → List B) =
      (fun p : B × (Fin k → B) => p.1 :: List.ofFn p.2) ∘ e := by
    funext f
    simp [List.ofFn_succ, e]
  rw [hofFn, ← PMF.map_comp, hpair, PMF.map_bind]
  congr 1; funext b
  rw [PMF.map_comp, PMF.map_comp]
  rfl

/-- **Accuracy union bound for `dpSimulateSQ`**:
if every single-block query fails to lie in `valid φ` with probability at most `pFail`, then
simulating any `q`-query adaptive SQ algorithm `A` on `q * m` i.i.d. examples produces a hypothesis
outside `OracleComp.supportWith valid A` with probability at most `q * pFail`. -/
theorem dpSimulateSQ_accuracy {X H : Type} [Finite X] {q m : ℕ} {α : ℝ} (hα : 0 < α) {K : ℕ}
    (hK : 0 < K) {A : SQAlgorithm X H} (hq : A.IsQueryBounded q)
    (exPMF : PMF (X × Bool)) (valid : Query X → Set ℝ) (pFail : ℝ≥0∞)
    (hquery : ∀ φ : Query X,
      ((Probability.PMF.pi fun _ : Fin m => exPMF).bind
        (dpQueryBlock α hα K hK φ)).toOuterMeasure (valid φ)ᶜ ≤ pFail) :
    ((Probability.PMF.pi fun _ : Fin (q * m) => exPMF).bind
      (dpSimulateSQ (q := q) (m := m) α hα K hK A)).toOuterMeasure
        (OracleComp.supportWith valid A)ᶜ ≤ (q : ℝ≥0∞) * pFail := by
  have hsplit : (Probability.PMF.pi fun _ : Fin (q * m) => exPMF).bind
      (dpSimulateSQ (q := q) (m := m) α hα K hK A) =
      ((Probability.PMF.pi fun _ : Fin q => Probability.PMF.pi fun _ : Fin m => exPMF).map
        List.ofFn).bind (dpSimulateBlocks α hα K hK A) := by
    rw [← pi_splitBlocks_eq, PMF.bind_map]
    rfl
  rw [hsplit]
  clear hsplit
  let Pblock := Probability.PMF.pi fun _ : Fin m => exPMF
  change ((Probability.PMF.pi fun _ : Fin q => Pblock).map List.ofFn |>.bind
    (dpSimulateBlocks α hα K hK A)).toOuterMeasure (OracleComp.supportWith valid A)ᶜ ≤ _
  induction hq with
  | pure a n =>
    have hconst : ((Probability.PMF.pi fun _ : Fin n => Pblock).map List.ofFn).bind
        (dpSimulateBlocks α hα K hK (pure a)) = PMF.pure a := by
      have hfn : dpSimulateBlocks (X := X) (m := m) α hα K hK (pure a) = fun _ => PMF.pure a :=
        funext (dpSimulateBlocks_pure (X := X) (m := m) α hα K hK a)
      rw [hfn]
      exact PMF.bind_const _ _
    rw [hconst, OracleComp.supportWith_pure, PMF.toOuterMeasure_pure_apply,
      ite_eq_right (fun h => h rfl)]
    exact zero_le
  | liftBind φ cont n _ ih =>
    rw [pi_ofFn_succ, PMF.bind_bind]
    have hrew : (Pblock.bind fun b =>
        (((Probability.PMF.pi fun _ : Fin n => Pblock).map List.ofFn).map (b :: ·)).bind
          (dpSimulateBlocks α hα K hK (OracleComp.query φ >>= cont))) =
        (Pblock.bind (dpQueryBlock α hα K hK φ)).bind fun r =>
          ((Probability.PMF.pi fun _ : Fin n => Pblock).map List.ofFn).bind
            (dpSimulateBlocks α hα K hK (cont r)) := by
      rw [PMF.bind_bind]
      congr 1; funext b
      rw [PMF.bind_map]
      simp_rw [Function.comp_def, dpSimulateBlocks_liftBind_cons]
      rw [PMF.bind_comm]
    rw [hrew]
    have hstep : ∀ r ∈ (Pblock.bind (dpQueryBlock α hα K hK φ)).support, r ∈ valid φ →
        (((Probability.PMF.pi fun _ : Fin n => Pblock).map List.ofFn).bind
          (dpSimulateBlocks α hα K hK (cont r))).toOuterMeasure
            (OracleComp.supportWith valid (OracleComp.query φ >>= cont))ᶜ ≤
          (n : ℝ≥0∞) * pFail := by
      intro r _ hr
      have hsub : (OracleComp.supportWith valid (OracleComp.query φ >>= cont))ᶜ ⊆
          (OracleComp.supportWith valid (cont r))ᶜ := by
        intro h hh hmem
        apply hh
        rw [OracleComp.mem_supportWith_bind_iff]
        exact ⟨r, by rwa [OracleComp.supportWith_query], hmem⟩
      exact ((((Probability.PMF.pi fun _ : Fin n => Pblock).map List.ofFn).bind
        (dpSimulateBlocks α hα K hK (cont r))).toOuterMeasure.mono hsub).trans (ih r)
    have hfail := Probability.PMF.toOuterMeasure_bind_failure_le
      (Pblock.bind (dpQueryBlock α hα K hK φ))
      (fun r => ((Probability.PMF.pi fun _ : Fin n => Pblock).map List.ofFn).bind
        (dpSimulateBlocks α hα K hK (cont r)))
      (valid φ) (OracleComp.supportWith valid (OracleComp.query φ >>= cont))ᶜ
      ((n : ℝ≥0∞) * pFail) hstep
    refine hfail.trans ?_
    calc (Pblock.bind (dpQueryBlock α hα K hK φ)).toOuterMeasure (valid φ)ᶜ + (n : ℝ≥0∞) * pFail
        ≤ pFail + (n : ℝ≥0∞) * pFail := add_le_add (hquery φ) le_rfl
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * pFail := by push_cast; ring

/-- Block size `m(q, α, τ, δ)` achieving Hoeffding + discrete-Laplace failure probability at most
`δ / q` per query (`m = O(log(q / δ) (1 / (α τ) + 1 / τ²))`). -/
noncomputable def dpBlockSize (q : ℕ) (α τ δ : ℝ) : ℕ :=
  max 1 (max ⌈(18 / τ ^ 2) * Real.log (4 * (q : ℝ) / δ)⌉₊
    ⌈(6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ)⌉₊)

theorem dpBlockSize_pos (q : ℕ) (α τ δ : ℝ) : 0 < dpBlockSize q α τ δ :=
  Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

/-- Explicit `O(q log(q / δ) (1 / (α τ) + 1 / τ²))` upper bound on total sample complexity
`q * dpBlockSize q α τ δ`. -/
theorem dpSampleComplexity_le {q : ℕ} (hq : 0 < q) {α τ δ : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((q * dpBlockSize q α τ δ : ℕ) : ℝ) ≤
      (q : ℝ) * (2 + (18 / τ ^ 2 + 6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ)) := by
  have hlog : 0 ≤ Real.log (4 * (q : ℝ) / δ) := by
    apply Real.log_nonneg
    rw [one_le_div hδ0]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hm_le : (dpBlockSize q α τ δ : ℝ) ≤
      2 + (18 / τ ^ 2 + 6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ) := by
    unfold dpBlockSize
    have h1 : (1 : ℝ) ≤ 2 + (18 / τ ^ 2 + 6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ) := by
      have : 0 ≤ (18 / τ ^ 2 + 6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ) := by positivity
      linarith
    have h2 : (⌈(18 / τ ^ 2) * Real.log (4 * (q : ℝ) / δ)⌉₊ : ℝ) ≤
        2 + (18 / τ ^ 2 + 6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ) := by
      have hc := (Nat.ceil_lt_add_one
        (by positivity : 0 ≤ (18 / τ ^ 2) * Real.log (4 * (q : ℝ) / δ))).le
      have hnonneg : 0 ≤ (6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ) := by positivity
      linarith
    have h3 : (⌈(6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ)⌉₊ : ℝ) ≤
        2 + (18 / τ ^ 2 + 6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ) := by
      have hc := (Nat.ceil_lt_add_one
        (by positivity : 0 ≤ (6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ))).le
      have hnonneg : 0 ≤ (18 / τ ^ 2) * Real.log (4 * (q : ℝ) / δ) := by positivity
      linarith
    push_cast [Nat.cast_max]
    exact max_le h1 (max_le h2 h3)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg q)

private theorem dpBlockSize_perQuery_bound {q : ℕ} (hq : 0 < q) {α τ δ : ℝ} (hα : 0 < α)
    (hτ : 0 < τ) (hδ0 : 0 < δ) :
    let m := dpBlockSize q α τ δ
    ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * τ ^ 2 / 18)) +
      ENNReal.ofReal (2 * Real.exp (-(α * (m : ℝ) * τ) / 6)) ≤
      ENNReal.ofReal (δ / (q : ℝ)) := by
  intro m
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 : (18 / τ ^ 2) * Real.log (4 * (q : ℝ) / δ) ≤ (m : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    dsimp only [m, dpBlockSize]
    exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : (6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ) ≤ (m : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    dsimp only [m, dpBlockSize]
    exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
  have hexp1 : 2 * Real.exp (-(m : ℝ) * τ ^ 2 / 18) ≤ δ / (2 * (q : ℝ)) := by
    have hle : Real.log (4 * (q : ℝ) / δ) ≤ (m : ℝ) * τ ^ 2 / 18 := by
      have hτ2 : 0 < τ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right h1 (div_nonneg hτ2.le (by norm_num : (0 : ℝ) ≤ 18))
      have hsimp : (18 / τ ^ 2) * Real.log (4 * (q : ℝ) / δ) * (τ ^ 2 / 18) =
          Real.log (4 * (q : ℝ) / δ) := by field_simp [hτ2.ne']
      linarith
    calc 2 * Real.exp (-(m : ℝ) * τ ^ 2 / 18)
        ≤ 2 * Real.exp (-Real.log (4 * (q : ℝ) / δ)) := by
          gcongr; linarith
      _ = 2 * (4 * (q : ℝ) / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / (2 * (q : ℝ)) := by field_simp [hδ0.ne', hqR.ne']; ring
  have hexp2 : 2 * Real.exp (-(α * (m : ℝ) * τ) / 6) ≤ δ / (2 * (q : ℝ)) := by
    have hle : Real.log (4 * (q : ℝ) / δ) ≤ α * (m : ℝ) * τ / 6 := by
      have hατ : 0 < α * τ := by positivity
      have := mul_le_mul_of_nonneg_right h2 (div_nonneg hατ.le (by norm_num : (0 : ℝ) ≤ 6))
      have hsimp : (6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ) * (α * τ / 6) =
          Real.log (4 * (q : ℝ) / δ) := by field_simp [hατ.ne']
      linarith
    calc 2 * Real.exp (-(α * (m : ℝ) * τ) / 6)
        ≤ 2 * Real.exp (-Real.log (4 * (q : ℝ) / δ)) := by
          gcongr; linarith
      _ = 2 * (4 * (q : ℝ) / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / (2 * (q : ℝ)) := by field_simp [hδ0.ne', hqR.ne']; ring
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : δ / (2 * (q : ℝ)) + δ / (2 * (q : ℝ)) = δ / (q : ℝ) := by field_simp [hqR.ne']; ring
  linarith

/-- **Theorem 6.2 (`thm:sq_dp`, p-concept / general SQ version)**:
any `q`-query adaptive p-concept SQ learner with tolerance `τ > 0` and squared loss `≤ ε` yields
an `α`-DP PAC learner with sample complexity `N = q · dpBlockSize q α τ δ`
(`O(q log(q/δ) (1/(ατ) + 1/τ²))`) achieving squared loss `≤ ε` with failure probability `≤ δ`. -/
theorem pconcept_sq_implies_dp_pac {X H : Type} [Fintype X] {A : SQAlgorithm X H}
    {eval : H → X → ℝ} {D : PMF X} {C : Set (X → ℝ)} {q : ℕ} (hq_pos : 0 < q)
    (hq : A.IsQueryBounded q) {τ ε α δ : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hC : ∀ c ∈ C, IsPConcept c) (hA : PConceptSQLearns A eval D C τ ε) :
    let m := dpBlockSize q α τ δ
    let K := max 1 ⌈3 / τ⌉₊
    let L' : (Fin (q * m) → X × Bool) → PMF H :=
      dpSimulateSQ (q := q) (m := m) α hα K (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) A
    IsAlphaDPLearner L' α ∧
      ((q * m : ℕ) : ℝ) ≤
        (q : ℝ) * (2 + (18 / τ ^ 2 + 6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ)) ∧
      ∀ c, ∀ hc : c ∈ C,
        ((Probability.PMF.pi fun _ : Fin (q * m) =>
          pconceptExamplePMF D c (hC c hc)).bind L').toOuterMeasure
            { h | ε < pconceptSqLoss D (eval h) c } ≤ ENNReal.ofReal δ := by
  intro m K L'
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hKτ : 3 / τ ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈3 / τ⌉₊)
  refine ⟨dpSimulateSQ_isAlphaDPLearner hα hK_pos hq,
    dpSampleComplexity_le hq_pos hα hτ hδ0 hδ1, ?_⟩
  intro c hc
  let exPMF := pconceptExamplePMF D c (hC c hc)
  have hquery (φ : Query X) :
      ((Probability.PMF.pi fun _ : Fin m => exPMF).bind
        (dpQueryBlock α hα K hK_pos φ)).toOuterMeasure (pconceptValid D c τ φ)ᶜ ≤
      ENNReal.ofReal (δ / (q : ℝ)) := by
    have hμ : ∑ p : X × Bool, (exPMF p).toReal * φ.toFun p.1 p.2 = pconceptExpect D c φ := by
      rw [pconceptExpect_eq_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_bool, queryCondExpect_eq]
      simp only [exPMF, pconceptExamplePMF_apply, ENNReal.toReal_mul, pconceptLabelPMF_false,
        pconceptLabelPMF_true]
      have h1 : 0 ≤ (1 + c x) / 2 := by linarith [(abs_le.mp (hC c hc x)).1]
      have h2 : 0 ≤ (1 - c x) / 2 := by linarith [(abs_le.mp (hC c hc x)).2]
      rw [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
      change (D x).toReal * ((1 - c x) / 2) * φ x true +
          (D x).toReal * ((1 + c x) / 2) * φ x false = _
      ring
    have hcompl : (pconceptValid D c τ φ)ᶜ = { r | τ < |r - pconceptExpect D c φ| } := by
      ext r; simp only [Set.mem_compl_iff, mem_pconceptValid_iff, Set.mem_ofPred_eq, not_le]
    rw [hcompl, ← hμ]
    exact (dpQueryBlock_accuracy (dpBlockSize_pos q α τ δ) hα hK_pos hτ hKτ exPMF φ).trans
      (dpBlockSize_perQuery_bound hq_pos hα hτ hδ0)
  have hsub : { h | ε < pconceptSqLoss D (eval h) c } ⊆
      (OracleComp.supportWith (pconceptValid D c τ) A)ᶜ := fun h hh hmem =>
    not_le.mpr hh (hA c hc h hmem)
  refine (((Probability.PMF.pi fun _ : Fin (q * m) => exPMF).bind L').toOuterMeasure.mono
    hsub).trans ?_
  refine (dpSimulateSQ_accuracy hα hK_pos hq exPMF (pconceptValid D c τ)
    (ENNReal.ofReal (δ / (q : ℝ))) hquery).trans ?_
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg q),
    mul_div_cancel₀ _ hqR.ne']

/-- **Theorem 6.2 (`thm:sq_dp`, Boolean PAC version)**:
any `q`-query adaptive Boolean SQ learner `A` learning `C` under `D` with tolerance `τ > 0` and
disagreement error `≤ ε` yields an `α`-DP PAC learner `L'` with sample complexity
`N = q · dpBlockSize q α τ δ = O(q log(q/δ) (1/(ατ) + 1/τ²))` achieving disagreement error `≤ ε`
with failure probability at most `δ`. -/
theorem sq_implies_dp_pac {X : Type} [Fintype X] {A : StatisticalQuery.Algorithm X}
    {D : PMF X} {C : Set (X → Bool)} {q : ℕ} (hq_pos : 0 < q) (hq : A.IsQueryBounded q)
    {τ ε α δ : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : Learns A D C τ ε) :
    let m := dpBlockSize q α τ δ
    let K := max 1 ⌈3 / τ⌉₊
    let L' : (Fin (q * m) → X × Bool) → PMF (X → Bool) :=
      dpSimulateSQ (q := q) (m := m) α hα K (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) A
    IsAlphaDPLearner L' α ∧
      ((q * m : ℕ) : ℝ) ≤
        (q : ℝ) * (2 + (18 / τ ^ 2 + 6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ)) ∧
      ∀ c ∈ C,
        ((Probability.PMF.pi fun _ : Fin (q * m) =>
          D.map fun x => (x, c x)).bind L').toOuterMeasure
            { h | ε < disagreement D c h } ≤ ENNReal.ofReal δ := by
  intro m K L'
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hKτ : 3 / τ ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈3 / τ⌉₊)
  refine ⟨dpSimulateSQ_isAlphaDPLearner hα hK_pos hq,
    dpSampleComplexity_le hq_pos hα hτ hδ0 hδ1, ?_⟩
  intro c hc
  let exPMF : PMF (X × Bool) := D.map fun x => (x, c x)
  have hquery (φ : Query X) :
      ((Probability.PMF.pi fun _ : Fin m => exPMF).bind
        (dpQueryBlock α hα K hK_pos φ)).toOuterMeasure (StatisticalQuery.valid D c τ φ)ᶜ ≤
      ENNReal.ofReal (δ / (q : ℝ)) := by
    have hμ : ∑ p : X × Bool, (exPMF p).toReal * φ.toFun p.1 p.2 =
        StatisticalQuery.expect D c φ := by
      classical
      rw [StatisticalQuery.expect, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_bool]
      have hmap (b : Bool) : exPMF (x, b) = if b = c x then D x else 0 := by
        dsimp only [exPMF]
        rw [PMF.map_apply, tsum_eq_single x]
        · by_cases hb : b = c x
          · subst hb; simp
          · simp [hb]
        · intro x' hx'
          exact ite_eq_right fun h => hx' (congrArg Prod.fst h).symm
      rw [hmap true, hmap false]
      cases hcx : c x <;> simp
    have hcompl : (StatisticalQuery.valid D c τ φ)ᶜ =
        { r | τ < |r - StatisticalQuery.expect D c φ| } := by
      ext r; simp [StatisticalQuery.valid]
    rw [hcompl, ← hμ]
    exact (dpQueryBlock_accuracy (dpBlockSize_pos q α τ δ) hα hK_pos hτ hKτ exPMF φ).trans
      (dpBlockSize_perQuery_bound hq_pos hα hτ hδ0)
  have hsub : { h | ε < disagreement D c h } ⊆
      (OracleComp.supportWith (StatisticalQuery.valid D c τ) A)ᶜ := fun h hh hmem =>
    not_le.mpr hh (hA c hc h hmem)
  refine (((Probability.PMF.pi fun _ : Fin (q * m) => exPMF).bind L').toOuterMeasure.mono
    hsub).trans ?_
  refine (dpSimulateSQ_accuracy hα hK_pos hq exPMF (StatisticalQuery.valid D c τ)
    (ENNReal.ofReal (δ / (q : ℝ))) hquery).trans ?_
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg q),
    mul_div_cancel₀ _ hqR.ne']

/-- **Theorem 6.2 (`thm:sq_dp`, quantum measurement-outcome DP version, `main.tex:555`)**:
verbatim quantum analogue where training examples are measurement-outcome pairs `(E_i, Y_i)`. -/
theorem quantum_sq_implies_dp_pac {n q : ℕ} {E : Type} [Fintype E]
    (meas : E → TwoOutcomePOVM n) {A : SQAlgorithm E (QuantumState n)} {D : PMF E}
    {F : Set (QuantumState n)} (hq_pos : 0 < q) (hq : A.IsQueryBounded q)
    {τ ε α δ : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : QuantumSQLearns meas A D F τ ε) :
    let m := dpBlockSize q α τ δ
    let K := max 1 ⌈3 / τ⌉₊
    let L' : (Fin (q * m) → E × Bool) → PMF (QuantumState n) :=
      dpSimulateSQ (q := q) (m := m) α hα K (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) A
    IsAlphaDPLearner L' α ∧
      ((q * m : ℕ) : ℝ) ≤
        (q : ℝ) * (2 + (18 / τ ^ 2 + 6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ)) ∧
      QuantumPACLearns meas L' D F ε (ENNReal.ofReal δ) := by
  intro m K L'
  have hC : ∀ c ∈ (fun ρ : QuantumState n => fun e => quantumPConcept ρ.val (meas e)) '' F,
      IsPConcept c := by
    rintro _ ⟨ρ, _, rfl⟩ e
    exact abs_quantumPConcept_le_one ρ.prop (meas e)
  obtain ⟨hdp, hcomp, hacc⟩ :=
    pconcept_sq_implies_dp_pac hq_pos hq hτ hα hδ0 hδ1 hC hA
  exact ⟨hdp, hcomp, fun ρ hρ => hacc _ ⟨ρ, hρ, rfl⟩⟩

/-! ### Theorem 6.3 (`main.tex:559–561`): Copy-level quantum differential privacy -/

/-- Joint distribution of measurement outcomes obtained by independently drawing `e_t ∼ D` and
measuring copy `S t` with `meas e_t` for each `t : Fin N`. -/
noncomputable def copyMeasurementPMF {n N : ℕ} {E : Type} [Fintype E]
    (meas : E → TwoOutcomePOVM n) (D : PMF E) (S : Fin N → QuantumState n) :
    PMF (Fin N → E × Bool) :=
  Probability.PMF.pi fun t =>
    pconceptExamplePMF D (fun e => quantumPConcept (S t).val (meas e))
      (fun e => abs_quantumPConcept_le_one (S t).prop (meas e))

/-- Copy-level quantum learner: measure each incoming state copy independently with `e_t ∼ D` and
pass the resulting measurement-outcome pairs into a classical DP learner `L'`. -/
noncomputable def copyLiftLearner {n N : ℕ} {E : Type} [Fintype E]
    (meas : E → TwoOutcomePOVM n) (D : PMF E)
    (L' : (Fin N → E × Bool) → PMF (QuantumState n))
    (S : Fin N → QuantumState n) : PMF (QuantumState n) :=
  (copyMeasurementPMF meas D S).bind L'

/-- Lifting an `α`-DP classical measurement-outcome learner to state copies preserves exact
`(α, 0)`-differential privacy with respect to copy-level `HammingAdjacent`. -/
theorem copyLiftLearner_isAlphaDP {n N : ℕ} {E : Type} [Fintype E]
    (meas : E → TwoOutcomePOVM n) (D : PMF E)
    {L' : (Fin N → E × Bool) → PMF (QuantumState n)} {α : ℝ} (hα : 0 ≤ α)
    (hL' : IsAlphaDPLearner L' α) :
    IsAlphaDPLearner (copyLiftLearner meas D L') α := by
  classical
  refine DifferentiallyPrivate.of_apply_le fun S₁ S₂ hadj h => ?_
  by_cases heq : S₁ = S₂
  · subst heq
    have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp α) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hα)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp zero_le
  · obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp heq
    have hS₂ : S₂ = Function.update S₁ t₀ (S₂ t₀) := hadj.eq_update ht₀
    let ex (ρ : QuantumState n) : PMF (E × Bool) :=
      pconceptExamplePMF D (fun e => quantumPConcept ρ.val (meas e))
        (fun e => abs_quantumPConcept_le_one ρ.prop (meas e))
    let restType := { t : Fin N // t ≠ t₀ } → E × Bool
    let merge (r : restType) (x : E × Bool) : Fin N → E × Bool :=
      fun t => if ht : t = t₀ then x else r ⟨t, ht⟩
    let Prest : PMF restType := Probability.PMF.pi fun t : { t : Fin N // t ≠ t₀ } => ex (S₁ t.1)
    have hcopy (S : Fin N → QuantumState n) (s : Fin N → E × Bool) :
        copyMeasurementPMF meas D S s = ∏ t : Fin N, ex (S t) (s t) :=
      Probability.PMF.pi_apply _ _
    have hfactor (S : Fin N → QuantumState n) (hagree : ∀ t, t ≠ t₀ → S t = S₁ t) :
        copyMeasurementPMF meas D S =
          Prest.bind fun r => (ex (S t₀)).map (merge r) := by
      ext s
      rw [PMF.bind_apply]
      let r₀ : restType := fun t => s t.1
      rw [tsum_eq_single r₀]
      · rw [PMF.map_apply, tsum_eq_single (s t₀)]
        · have hm : merge r₀ (s t₀) = s := by
            funext t; dsimp only [merge, r₀]; split_ifs with ht <;> simp [ht]
          rw [hm, ite_eq_left rfl, hcopy, Probability.PMF.pi_apply]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀), mul_comm]
          congr 1
          rw [Finset.prod_subtype (p := fun t => t ≠ t₀) (Finset.univ.erase t₀)
            (fun t => by simp)]
          refine Finset.prod_congr rfl fun t _ => ?_
          rw [hagree t.1 t.2]
        · intro x hx
          exact ite_eq_right fun hc => hx (by
            have := congrFun hc t₀
            simp [merge] at this
            exact this.symm)
      · intro r hr
        have h0 : ((ex (S t₀)).map (merge r)) s = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun x => ite_eq_right fun hc => hr ?_
          funext ⟨t, ht⟩
          have := congrFun hc t
          simp [merge, ht] at this
          exact this.symm
        rw [h0, mul_zero]
    have hagree₂ : ∀ t, t ≠ t₀ → S₂ t = S₁ t := fun t ht => by rw [hS₂, Function.update_of_ne ht]
    rw [copyLiftLearner, copyLiftLearner, hfactor S₁ (fun _ _ => rfl), hfactor S₂ hagree₂,
      PMF.bind_bind, PMF.bind_bind, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun r => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
    have hpt (x₁ x₂ : E × Bool) :
        L' (merge r x₁) h ≤ ENNReal.ofReal (Real.exp α) * L' (merge r x₂) h := by
      have hadj_m : HammingAdjacent (merge r x₁) (merge r x₂) := by
        intro t₁ ht₁ t₂ ht₂
        have h1 : t₁ = t₀ := by
          by_contra hne; exact ht₁ (by simp [merge, hne])
        have h2 : t₂ = t₀ := by
          by_contra hne; exact ht₂ (by simp [merge, hne])
        exact h1.trans h2.symm
      exact (isAlphaDPLearner_iff_pointwise L' α).mp hL' hadj_m h
    calc ∑' x₁, ex (S₁ t₀) x₁ * L' (merge r x₁) h
        = ∑' x₁, ex (S₁ t₀) x₁ * (L' (merge r x₁) h * ∑' x₂, ex (S₂ t₀) x₂) := by
            simp_rw [(ex (S₂ t₀)).tsum_coe, mul_one]
      _ = ∑' x₁, ∑' x₂, ex (S₁ t₀) x₁ * (ex (S₂ t₀) x₂ * L' (merge r x₁) h) := by
            refine tsum_congr fun x₁ => ?_
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun x₂ => by ring
      _ ≤ ∑' x₁, ∑' x₂, ex (S₁ t₀) x₁ *
            (ex (S₂ t₀) x₂ * (ENNReal.ofReal (Real.exp α) * L' (merge r x₂) h)) := by
            refine tsum_le_tsum fun x₁ => tsum_le_tsum fun x₂ => ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hpt x₁ x₂) zero_le) zero_le
      _ = ENNReal.ofReal (Real.exp α) * ∑' x₂, ex (S₂ t₀) x₂ * L' (merge r x₂) h := by
            have hinner (x₁ : E × Bool) :
                (∑' x₂, ex (S₁ t₀) x₁ *
                  (ex (S₂ t₀) x₂ * (ENNReal.ofReal (Real.exp α) * L' (merge r x₂) h))) =
                ex (S₁ t₀) x₁ * (ENNReal.ofReal (Real.exp α) *
                  ∑' x₂, ex (S₂ t₀) x₂ * L' (merge r x₂) h) := by
              rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun x₂ => by ring
            simp_rw [hinner, ENNReal.tsum_mul_right, (ex (S₁ t₀)).tsum_coe, one_mul]

/-- **Theorem 6.3 (`main.tex:559–561`)**:
any `q`-query quantum SQ learner for a class `F` of `n`-qubit states under `D` (tolerance `τ > 0`,
squared loss `≤ ε`) yields a copy-level `α`-DP quantum PAC learner `L_copy` with copy complexity
`N = q · dpBlockSize q α τ δ = O(q log(q / δ) (1 / (α τ) + 1 / τ²))`:
1. `L_copy` is `α`-DP with respect to single-copy `HammingAdjacent` tuples of states;
2. on `N` copies `ρ^{⊗ N}` of any `ρ ∈ F`, `L_copy` outputs a state `σ` with squared loss at most
   `ε` with failure probability at most `δ`. -/
theorem quantum_sq_implies_copy_dp_pac {n q : ℕ} {E : Type} [Fintype E]
    (meas : E → TwoOutcomePOVM n) {A : SQAlgorithm E (QuantumState n)} {D : PMF E}
    {F : Set (QuantumState n)} (hq_pos : 0 < q) (hq : A.IsQueryBounded q)
    {τ ε α δ : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : QuantumSQLearns meas A D F τ ε) :
    let m := dpBlockSize q α τ δ
    let K := max 1 ⌈3 / τ⌉₊
    let L' : (Fin (q * m) → E × Bool) → PMF (QuantumState n) :=
      dpSimulateSQ (q := q) (m := m) α hα K (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) A
    let Lcopy : (Fin (q * m) → QuantumState n) → PMF (QuantumState n) :=
      copyLiftLearner meas D L'
    IsAlphaDPLearner Lcopy α ∧
      ((q * m : ℕ) : ℝ) ≤
        (q : ℝ) * (2 + (18 / τ ^ 2 + 6 / (α * τ)) * Real.log (4 * (q : ℝ) / δ)) ∧
      ∀ ρ ∈ F,
        (Lcopy fun _ => ρ).toOuterMeasure
          { σ | ε < pconceptSqLoss D (fun e => quantumPConcept σ.val (meas e))
              (fun e => quantumPConcept ρ.val (meas e)) } ≤ ENNReal.ofReal δ := by
  intro m K L' Lcopy
  obtain ⟨hdp, hcomp, hpac⟩ := quantum_sq_implies_dp_pac meas hq_pos hq hτ hα hδ0 hδ1 hA
  exact ⟨copyLiftLearner_isAlphaDP meas D hα.le hdp, hcomp, fun ρ hρ => hpac ρ hρ⟩

/-! ### Definition 6.4 (`main.tex:565–567`): Quantum differential privacy for measurements -/

private def qubit1EquivFin2 : (Fin 1 → Bool) ≃ Fin 2 where
  toFun x := boolToFin2 (x 0)
  invFun i _ := fin2ToBool i
  left_inv x := funext fun j => by dsimp only; rw [Subsingleton.elim j 0, fin2ToBool_boolToFin2]
  right_inv i := boolToFin2_fin2ToBool i

/-- Convert a 1-qubit matrix indexed by `Fin 1 → Bool` to a `2 × 2` matrix indexed by `Fin 2`. -/
def qubit1ToFin2 (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r s => M (qubit1EquivFin2.symm r) (qubit1EquivFin2.symm s)

/-- Convert a `2 × 2` matrix indexed by `Fin 2` to a 1-qubit matrix indexed by `Fin 1 → Bool`. -/
def fin2ToQubit1 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun a b => M (qubit1EquivFin2 a) (qubit1EquivFin2 b)

private theorem qubit1ToFin2_fin2ToQubit1 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    qubit1ToFin2 (fin2ToQubit1 M) = M := by
  ext r s; simp [qubit1ToFin2, fin2ToQubit1]

private theorem qubit1ToFin2_one : qubit1ToFin2 1 = 1 := by
  ext r s; simp [qubit1ToFin2, Matrix.one_apply]

private theorem fin2ToQubit1_one : fin2ToQubit1 1 = 1 := by
  ext a b; simp [fin2ToQubit1, Matrix.one_apply]

private theorem qubit1ToFin2_conjTranspose (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    qubit1ToFin2 Mᴴ = (qubit1ToFin2 M)ᴴ := by
  ext r s; rfl

private theorem fin2ToQubit1_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℂ) :
    fin2ToQubit1 Mᴴ = (fin2ToQubit1 M)ᴴ := by
  ext a b; rfl

private theorem qubit1ToFin2_mul (A B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    qubit1ToFin2 (A * B) = qubit1ToFin2 A * qubit1ToFin2 B := by
  ext r s
  simp only [qubit1ToFin2, Matrix.of_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv qubit1EquivFin2 _ _ fun x => by simp

private theorem fin2ToQubit1_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    fin2ToQubit1 (A * B) = fin2ToQubit1 A * fin2ToQubit1 B := by
  ext a b
  simp only [fin2ToQubit1, Matrix.of_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv qubit1EquivFin2 _ _ fun x => by simp).symm

private theorem qubit1ToFin2_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    qubit1ToFin2 (∑ a ∈ s, f a) = ∑ a ∈ s, qubit1ToFin2 (f a) := by
  ext r s; simp [qubit1ToFin2, Matrix.sum_apply]

private theorem fin2ToQubit1_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    fin2ToQubit1 (∑ a ∈ s, f a) = ∑ a ∈ s, fin2ToQubit1 (f a) := by
  ext a b; simp [fin2ToQubit1, Matrix.sum_apply]

/-- Embed a single-qubit Kraus channel `Φ` on qubit `i` of an `n`-qubit system:
Kraus operators are `I^{⊗ i-1} ⊗ K_a ⊗ I^{⊗ n-i}`. -/
def embedQubitChannel (n : ℕ) (i : Fin n) (Φ : KrausChannel 1) : KrausChannel n where
  numKraus := Φ.numKraus
  kraus a := embedQubitMat n i (qubit1ToFin2 (Φ.kraus a))
  trace_preserving := by
    simp_rw [embedQubitMat_conjTranspose, embedQubitMat_mul]
    have hsum : ∀ s : Finset (Fin Φ.numKraus),
        (∑ a ∈ s, embedQubitMat n i ((qubit1ToFin2 (Φ.kraus a))ᴴ * qubit1ToFin2 (Φ.kraus a))) =
          embedQubitMat n i (∑ a ∈ s, (qubit1ToFin2 (Φ.kraus a))ᴴ * qubit1ToFin2 (Φ.kraus a)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, embedQubitMat_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← embedQubitMat_add]
    rw [hsum]
    have htp : (∑ a : Fin Φ.numKraus, (qubit1ToFin2 (Φ.kraus a))ᴴ * qubit1ToFin2 (Φ.kraus a)) =
        1 := by
      simp_rw [← qubit1ToFin2_conjTranspose, ← qubit1ToFin2_mul]
      rw [← qubit1ToFin2_sum, Φ.trace_preserving, qubit1ToFin2_one]
    rw [htp, embedQubitMat_one]

/-- Single-qubit neighbor relation of Aaronson–Rothblum (`main.tex:563`):
two `n`-qubit states `ρ` and `σ` are neighbors if one can be obtained from the other by a quantum
channel (completely positive trace-preserving map) acting on a single qubit `i`. -/
def SingleQubitNeighbor {n : ℕ} (ρ σ : QuantumState n) : Prop :=
  ∃ (i : Fin n) (Φ : KrausChannel 1),
    (embedQubitChannel n i Φ).apply ρ.val = σ.val ∨
      (embedQubitChannel n i Φ).apply σ.val = ρ.val

theorem singleQubitNeighbor_symm {n : ℕ} {ρ σ : QuantumState n}
    (h : SingleQubitNeighbor ρ σ) : SingleQubitNeighbor σ ρ := by
  obtain ⟨i, Φ, hΦ | hΦ⟩ := h
  · exact ⟨i, Φ, Or.inr hΦ⟩
  · exact ⟨i, Φ, Or.inl hΦ⟩

private noncomputable def replaceKraus2 (σ : SingleQubitState) (idx : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let hH := σ.prop.posSemidef.isHermitian
  let ev := hH.eigenvalues
  let U : Matrix (Fin 2) (Fin 2) ℂ := hH.eigenvectorUnitary
  let ab := (finProdFinEquiv (m := 2) (n := 2)).symm idx
  Matrix.of fun r s =>
    ((Real.sqrt (ev ab.1) : ℝ) : ℂ) * U r ab.1 * (if s = ab.2 then (1 : ℂ) else 0)

/-- Single-qubit replacement channel `X ↦ Tr(X) · σ` mapping every single-qubit density matrix to
the fixed single-qubit state `σ`. -/
noncomputable def replaceSingleQubitChannel (σ : SingleQubitState) : KrausChannel 1 where
  numKraus := 4
  kraus idx := fin2ToQubit1 (replaceKraus2 σ idx)
  trace_preserving := by
    let hH := σ.prop.posSemidef.isHermitian
    let ev := hH.eigenvalues
    let U : Matrix (Fin 2) (Fin 2) ℂ := hH.eigenvectorUnitary
    have hev_nonneg (a : Fin 2) : 0 ≤ ev a :=
      σ.prop.posSemidef.eigenvalues_nonneg a
    have hsum_ev : ∑ a : Fin 2, (ev a : ℂ) = 1 := by
      have htr := hH.trace_eq_sum_eigenvalues
      rw [σ.prop.trace_eq_one] at htr
      exact htr.symm
    have hU_ortho (a : Fin 2) : ∑ r : Fin 2, star (U r a) * U r a = 1 := by
      have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
      simpa [Matrix.mul_apply, conjTranspose_apply] using congrFun (congrFun hUU a) a
    have h2 : ∑ idx : Fin 4, (replaceKraus2 σ idx)ᴴ * replaceKraus2 σ idx = 1 := by
      ext p q
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
      let f : Fin 2 × Fin 2 → ℂ := fun ab =>
        ∑ r : Fin 2,
          star (((Real.sqrt (ev ab.1) : ℝ) : ℂ) * U r ab.1 * (if p = ab.2 then 1 else 0)) *
            (((Real.sqrt (ev ab.1) : ℝ) : ℂ) * U r ab.1 * (if q = ab.2 then 1 else 0))
      change ∑ idx : Fin 4, f ((finProdFinEquiv (m := 2) (n := 2)).symm idx) = _
      rw [Equiv.sum_comp (finProdFinEquiv (m := 2) (n := 2)).symm f, Fintype.sum_prod_type]
      have hterm (a b : Fin 2) :
          f (a, b) = (ev a : ℂ) * (if p = b ∧ q = b then 1 else 0) := by
        dsimp only [f]
        have hsq : ((Real.sqrt (ev a) : ℝ) : ℂ) * ((Real.sqrt (ev a) : ℝ) : ℂ) = (ev a : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt (hev_nonneg a)
        by_cases hpb : p = b <;> by_cases hqb : q = b
        · simp only [hpb, hqb, ↓reduceIte, and_self, mul_one, star_mul', RCLike.star_def,
            Complex.conj_ofReal]
          calc ∑ r : Fin 2,
                (((Real.sqrt (ev a) : ℝ) : ℂ) * star (U r a)) *
                  (((Real.sqrt (ev a) : ℝ) : ℂ) * U r a)
              = (((Real.sqrt (ev a) : ℝ) : ℂ) * ((Real.sqrt (ev a) : ℝ) : ℂ)) *
                  ∑ r : Fin 2, star (U r a) * U r a := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ => by ring
            _ = (ev a : ℂ) := by rw [hsq, hU_ortho a, mul_one]
        · simp [hpb, hqb]
        · simp [hpb, hqb]
        · simp [hpb, hqb]
      simp_rw [hterm]
      have hinner (a : Fin 2) :
          (∑ b : Fin 2, (ev a : ℂ) * (if p = b ∧ q = b then 1 else 0)) =
          if p = q then (ev a : ℂ) else 0 := by
        by_cases hpq : p = q
        · subst hpq
          rw [ite_eq_left rfl, Finset.sum_eq_single p]
          · simp
          · intro b _ hbp; simp [Ne.symm hbp]
          · intro h; exact absurd (Finset.mem_univ p) h
        · rw [ite_eq_right hpq]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnot : ¬(p = b ∧ q = b) := fun ⟨h1, h2⟩ => hpq (h1.trans h2.symm)
          simp [hnot]
      simp_rw [hinner]
      by_cases hpq : p = q
      · simp [hpq, hsum_ev]
      · simp [hpq]
    simp_rw [← fin2ToQubit1_conjTranspose, ← fin2ToQubit1_mul]
    rw [← fin2ToQubit1_sum, h2, fin2ToQubit1_one]

theorem replaceSingleQubitChannel_apply (σ : SingleQubitState) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    qubit1ToFin2 ((replaceSingleQubitChannel σ).apply (fin2ToQubit1 X)) = X.trace • σ.val := by
  let hH := σ.prop.posSemidef.isHermitian
  let ev := hH.eigenvalues
  let U : Matrix (Fin 2) (Fin 2) ℂ := hH.eigenvectorUnitary
  have hev_nonneg (a : Fin 2) : 0 ≤ ev a := σ.prop.posSemidef.eigenvalues_nonneg a
  have hspec : σ.val = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    simpa [U, ev, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  rw [KrausChannel.apply_eq, qubit1ToFin2_sum]
  simp_rw [qubit1ToFin2_mul, qubit1ToFin2_conjTranspose, qubit1ToFin2_fin2ToQubit1]
  have h4 : (∑ idx : Fin (replaceSingleQubitChannel σ).numKraus,
      qubit1ToFin2 ((replaceSingleQubitChannel σ).kraus idx) * X *
        (qubit1ToFin2 ((replaceSingleQubitChannel σ).kraus idx))ᴴ) =
      ∑ idx : Fin 4, replaceKraus2 σ idx * X * (replaceKraus2 σ idx)ᴴ := by
    change ∑ idx : Fin 4, qubit1ToFin2 (fin2ToQubit1 (replaceKraus2 σ idx)) * X *
      (qubit1ToFin2 (fin2ToQubit1 (replaceKraus2 σ idx)))ᴴ = _
    simp_rw [qubit1ToFin2_fin2ToQubit1]
  rw [h4]
  ext r s
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul]
  let g : Fin 2 × Fin 2 → ℂ := fun ab =>
    ∑ k : Fin 2,
      (∑ l : Fin 2,
        (((Real.sqrt (ev ab.1) : ℝ) : ℂ) * U r ab.1 * (if l = ab.2 then 1 else 0)) * X l k) *
        star (((Real.sqrt (ev ab.1) : ℝ) : ℂ) * U s ab.1 * (if k = ab.2 then 1 else 0))
  change ∑ idx : Fin 4, g ((finProdFinEquiv (m := 2) (n := 2)).symm idx) = _
  rw [Equiv.sum_comp (finProdFinEquiv (m := 2) (n := 2)).symm g, Fintype.sum_prod_type]
  have hterm (a b : Fin 2) :
      g (a, b) = X b b * (U r a * (ev a : ℂ) * star (U s a)) := by
    dsimp only [g]
    have hsq : ((Real.sqrt (ev a) : ℝ) : ℂ) * ((Real.sqrt (ev a) : ℝ) : ℂ) = (ev a : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (hev_nonneg a)
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, mul_one, star_mul', RCLike.star_def, Complex.conj_ofReal]
        calc (((Real.sqrt (ev a) : ℝ) : ℂ) * U r a * X b b) *
              (((Real.sqrt (ev a) : ℝ) : ℂ) * star (U s a))
            = X b b * (U r a * (((Real.sqrt (ev a) : ℝ) : ℂ) *
                ((Real.sqrt (ev a) : ℝ) : ℂ)) * star (U s a)) := by ring
          _ = X b b * (U r a * (ev a : ℂ) * star (U s a)) := by rw [hsq]
      · intro l _ hlb; simp [hlb]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro k _ hkb; simp [hkb]
    · intro h; exact absurd (Finset.mem_univ b) h
  simp_rw [hterm, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  have hσ_rs : σ.val r s = ∑ a : Fin 2, U r a * (ev a : ℂ) * star (U s a) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, conjTranspose_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
  rw [← hσ_rs]
  rfl

/-- **Product-state neighbor remark (`main.tex:563`)**:
two `n`-qubit product states (`n > 0`) that agree on all qubits except at most one are
`SingleQubitNeighbor`s. -/
theorem productState_singleQubitNeighbor {n : ℕ} (hn : 0 < n)
    {ρ σ : Fin n → SingleQubitState} (hadj : HammingAdjacent ρ σ) :
    SingleQubitNeighbor (productState ρ) (productState σ) := by
  have hi_exists : ∃ i : Fin n, ∀ j, j ≠ i → ρ j = σ j := by
    by_cases heq : ρ = σ
    · subst heq; exact ⟨⟨0, hn⟩, fun _ _ => rfl⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
      refine ⟨i, fun j hji => ?_⟩
      by_contra hne
      exact hji (hadj hne hi)
  obtain ⟨i, hagree⟩ := hi_exists
  let Φ := replaceSingleQubitChannel (σ i)
  refine ⟨i, Φ, Or.inl ?_⟩
  rw [KrausChannel.apply_eq]
  have hsum_eq : (∑ a : Fin (embedQubitChannel n i Φ).numKraus,
      (embedQubitChannel n i Φ).kraus a * (productState ρ).val *
        ((embedQubitChannel n i Φ).kraus a)ᴴ) =
      ∑ a : Fin Φ.numKraus,
        productMatrix (Function.update (fun j => (ρ j).val) i
          (qubit1ToFin2 (Φ.kraus a) * (ρ i).val * (qubit1ToFin2 (Φ.kraus a))ᴴ)) := by
    rw [productState_val]
    change ∑ a : Fin Φ.numKraus,
      embedQubitMat n i (qubit1ToFin2 (Φ.kraus a)) * productMatrix (fun j => (ρ j).val) *
        (embedQubitMat n i (qubit1ToFin2 (Φ.kraus a)))ᴴ = _
    simp_rw [embedQubitMat_conjTranspose, embedQubitMat_mul_productMatrix_mul]
  rw [hsum_eq, productState_val]
  ext x y
  simp only [Matrix.sum_apply, productMatrix_apply]
  have hfactor (a : Fin Φ.numKraus) :
      (∏ j : Fin n,
        Function.update (fun j => (ρ j).val) i
          (qubit1ToFin2 (Φ.kraus a) * (ρ i).val * (qubit1ToFin2 (Φ.kraus a))ᴴ) j
          (boolToFin2 (x j)) (boolToFin2 (y j))) =
      (qubit1ToFin2 (Φ.kraus a) * (ρ i).val * (qubit1ToFin2 (Φ.kraus a))ᴴ)
        (boolToFin2 (x i)) (boolToFin2 (y i)) *
        ∏ j ∈ Finset.univ.erase i, (σ j).val (boolToFin2 (x j)) (boolToFin2 (y j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne hji, hagree j hji]
  simp_rw [hfactor, ← Finset.sum_mul]
  have hch : (∑ a : Fin Φ.numKraus,
      (qubit1ToFin2 (Φ.kraus a) * (ρ i).val * (qubit1ToFin2 (Φ.kraus a))ᴴ)
        (boolToFin2 (x i)) (boolToFin2 (y i))) =
      (σ i).val (boolToFin2 (x i)) (boolToFin2 (y i)) := by
    have h := congrFun (congrFun (replaceSingleQubitChannel_apply (σ i) (ρ i).val)
      (boolToFin2 (x i))) (boolToFin2 (y i))
    rw [KrausChannel.apply_eq, qubit1ToFin2_sum] at h
    simp_rw [qubit1ToFin2_mul, qubit1ToFin2_conjTranspose, qubit1ToFin2_fin2ToQubit1] at h
    rw [(ρ i).prop.trace_eq_one, one_smul] at h
    simpa [Φ, Matrix.sum_apply] using h
  rw [hch]
  exact Finset.mul_prod_erase Finset.univ
    (fun j => (σ j).val (boolToFin2 (x j)) (boolToFin2 (y j))) (Finset.mem_univ i)

/-- **Definition 6.4 (`main.tex:565–567`, Aaronson–Rothblum)**:
a quantum measurement `M` on `n` qubits is `α`-differentially private if for every pair of
`SingleQubitNeighbor` states `ρ, σ` and every outcome `y`,
`Pr[M(ρ) = y] ≤ e^α Pr[M(σ) = y]`. -/
@[expose] def IsAlphaDPQuantumMeasurement {n : ℕ} {Ω : Type*} [Fintype Ω]
    (M : POVM Ω (Fin n → Bool)) (α : ℝ) : Prop :=
  DifferentiallyPrivate SingleQubitNeighbor
    (fun ρ : QuantumState n => M.measureDensity ρ.val ρ.prop) α 0

theorem isAlphaDPQuantumMeasurement_iff_pointwise {n : ℕ} {Ω : Type*} [Fintype Ω]
    (M : POVM Ω (Fin n → Bool)) (α : ℝ) :
    IsAlphaDPQuantumMeasurement M α ↔
      ∀ ⦃ρ σ : QuantumState n⦄, SingleQubitNeighbor ρ σ →
        ∀ y : Ω, M.measureDensity ρ.val ρ.prop y ≤
          ENNReal.ofReal (Real.exp α) * M.measureDensity σ.val σ.prop y :=
  DifferentiallyPrivate.iff_apply_le

/-! ### Non-vacuity witnesses for main definitions and theorems -/

/-- Non-vacuity witness: two distinct 1-qubit computational basis states `|0⟩⟨0|` and `|1⟩⟨1|` are
single-qubit neighbors (`SingleQubitNeighbor`) at trace distance `1`, and the uniform two-outcome
POVM `{(1/2) I, (1/2) I}` is `0`-DP (`IsAlphaDPQuantumMeasurement`). -/
theorem nonvacuity_singleQubitNeighbor_and_dpMeasurement :
    ∃ (ρ σ : QuantumState 1) (M : TwoOutcomePOVM 1),
      ρ ≠ σ ∧
      SingleQubitNeighbor ρ σ ∧
      traceDistance (reducedState 0 ρ).val (reducedState 0 σ).val = 1 ∧
      IsAlphaDPQuantumMeasurement M 0 := by
  let s0 : SingleQubitState := ⟨ofBlochVec (WithLp.toLp 2 ![0, 0, (1 : ℝ)]),
    (isDensityMatrix_ofBlochVec_iff _).mpr (by
      have hsq : ‖(WithLp.toLp 2 ![0, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [bloch_norm_sq_eq_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3))])⟩
  let s1 : SingleQubitState := ⟨ofBlochVec (WithLp.toLp 2 ![0, 0, (-1 : ℝ)]),
    (isDensityMatrix_ofBlochVec_iff _).mpr (by
      have hsq : ‖(WithLp.toLp 2 ![0, 0, (-1 : ℝ)] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [bloch_norm_sq_eq_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, (-1 : ℝ)] : EuclideanSpace ℝ (Fin 3))])⟩
  let ρ : QuantumState 1 := productState fun _ => s0
  let σ : QuantumState 1 := productState fun _ => s1
  let M : TwoOutcomePOVM 1 :=
    { effect := fun _ => (1 / 2 : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      posSemidef := fun _ => Matrix.PosSemidef.one.smul
        (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩)
      sum_effect := by
        rw [Fintype.sum_bool, ← add_smul]
        norm_num }
  have hM_dp : IsAlphaDPQuantumMeasurement M 0 := by
    rw [isAlphaDPQuantumMeasurement_iff_pointwise]
    intro ρ₁ ρ₂ _ b
    simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul, POVM.measureDensity_apply,
      POVM.densityProb, M, Matrix.smul_mul, Matrix.trace_smul,
      ρ₁.prop.trace_eq_one, ρ₂.prop.trace_eq_one, le_rfl]
  have htd : traceDistance (reducedState 0 ρ).val (reducedState 0 σ).val = 1 := by
    rw [reducedState_productState, reducedState_productState,
      traceDistance_singleQubit_eq_half_norm_blochVec, blochVec_ofBlochVec, blochVec_ofBlochVec]
    have hsq : ‖(WithLp.toLp 2 ![0, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3)) -
        WithLp.toLp 2 ![0, 0, (-1 : ℝ)]‖ ^ 2 = 4 := by
      rw [bloch_norm_sq_eq_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]
      norm_num
    have hnorm : ‖(WithLp.toLp 2 ![0, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3)) -
        WithLp.toLp 2 ![0, 0, (-1 : ℝ)]‖ = 2 := by
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![0, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3)) -
        WithLp.toLp 2 ![0, 0, (-1 : ℝ)])]
    rw [hnorm]; norm_num
  have hne : ρ ≠ σ := by
    intro h
    rw [h, traceDistance, sub_self] at htd
    have h0 : (0 : Matrix (Fin 2) (Fin 2) ℂ).traceNorm = 0 := by
      unfold Matrix.traceNorm; simp [CFC.sqrt_zero]
    rw [h0] at htd
    norm_num at htd
  have hadj : HammingAdjacent (fun _ : Fin 1 => s0) (fun _ : Fin 1 => s1) := fun i _ j _ =>
    Subsingleton.elim i j
  exact ⟨ρ, σ, M, hne, productState_singleQubitNeighbor Nat.one_pos hadj, htd, hM_dp⟩

/-- Non-vacuity witness for Theorem 6.2 (`sq_implies_dp_pac`): on `X = Bool` with uniform
distribution and the 2-function class `{id, !·}`, a 1-query SQ learner produces a concrete
`1`-DP PAC learner achieving disagreement error `0` with failure probability at most `1/4`. -/
theorem nonvacuity_sq_implies_dp_pac :
    ∃ (N : ℕ) (L' : (Fin N → Bool × Bool) → PMF (Bool → Bool)),
      IsAlphaDPLearner L' 1 ∧
      ∀ c ∈ ({id, Bool.not} : Set (Bool → Bool)),
        ((Probability.PMF.pi fun _ : Fin N =>
          (PMF.uniformOfFintype Bool).map fun x => (x, c x)).bind L').toOuterMeasure
            { h | 0 < disagreement (PMF.uniformOfFintype Bool) c h } ≤ ENNReal.ofReal (1 / 4) := by
  let φ : Query Bool :=
    { toFun := fun x b => if x = b then 1 else -1
      abs_le_one' := fun x b => by split_ifs <;> norm_num }
  let A : SQAlgorithm Bool (Bool → Bool) := do
    let a ← OracleComp.query φ
    pure (if 0 ≤ a then id else Bool.not)
  have hq : A.IsQueryBounded 1 := by
    dsimp only [A]
    exact ((OracleComp.IsCostBounded.query (spec := StatisticalQuery.spec Bool)
      (cost := fun _ => 1) φ).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  have hA : Learns A (PMF.uniformOfFintype Bool) {id, Bool.not} (1 / 2) 0 := by
    rintro c (rfl | rfl) h hh
    · dsimp only [A] at hh
      rw [OracleComp.mem_supportWith_bind_iff] at hh
      obtain ⟨a, ha, hpure⟩ := hh
      rw [OracleComp.supportWith_query] at ha
      have hEq := OracleComp.eq_of_mem_supportWith_pure hpure
      subst hEq
      have hexp : StatisticalQuery.expect (PMF.uniformOfFintype Bool) id φ = 1 := by
        simp [StatisticalQuery.expect, φ, PMF.uniformOfFintype_apply]
      simp only [StatisticalQuery.valid, Set.mem_ofPred_eq, hexp] at ha
      have ha0 : 0 ≤ a := by linarith [(abs_le.mp ha).1]
      simp [ha0, disagreement]
    · dsimp only [A] at hh
      rw [OracleComp.mem_supportWith_bind_iff] at hh
      obtain ⟨a, ha, hpure⟩ := hh
      rw [OracleComp.supportWith_query] at ha
      have hEq := OracleComp.eq_of_mem_supportWith_pure hpure
      subst hEq
      have hexp : StatisticalQuery.expect (PMF.uniformOfFintype Bool) Bool.not φ = -1 := by
        simp [StatisticalQuery.expect, φ, PMF.uniformOfFintype_apply]
      simp only [StatisticalQuery.valid, Set.mem_ofPred_eq, hexp] at ha
      have ha0 : ¬(0 ≤ a) := by linarith [(abs_le.mp ha).2]
      simp [ha0, disagreement]
  obtain ⟨hdp, _, hacc⟩ :=
    sq_implies_dp_pac (q := 1) Nat.one_pos hq (τ := 1 / 2) (ε := 0) (α := 1) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA
  exact ⟨1 * dpBlockSize 1 1 (1 / 2) (1 / 4), _, hdp, hacc⟩

end Papers.arxiv_2102_05174
