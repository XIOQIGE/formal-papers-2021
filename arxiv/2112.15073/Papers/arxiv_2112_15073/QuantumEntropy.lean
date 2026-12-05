module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15073.Defs
public import Papers.arxiv_2112_15073.GeneralProperties
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Quantum Entropy and Comparison with Kolmogorov–Sinai Entropy

This module formalizes the `μ`-norm quantum entropy `h_U(χ, n)`, `h_U(χ)`, and `h(U)` of a
bounded linear operator `U` on `L²(X, μ)` from Section 1 of the paper, together with the proof that
for the Koopman unitary `U_F` of an invertible measure-preserving transformation `F : X ≃ᵐ X` on
a probability space `(X, μ)`:

* Every `μ`-a.e. partition `χ : AEPartition μ Set.univ` has a strict measurable `Finpartition`
  counterpart `P` whose parts agree with `χ` `μ`-a.e. and whose `n`-step dynamical refinements have
  identical Shannon entropy `quantumPartitionEntropyStep μ U_F χ n = partitionEntropy μ
  (P.dynamicalRefinement F n)`.
* Consequently, the normalized step entropies `n ↦ h_{U_F}(χ, n) / n` converge to `h_{U_F}(χ)`
  (`(\ref{limfrakh})`), and `h(U_F) = h_KS(F)` (`(\ref{UF=F})`).

All statements and proofs hold under standard Lean axioms.

## Source correspondence

* Section 1 (`sec:intro`), equations `(\ref{limfrakh})` and `(\ref{UF=F})`.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set ContinuousLinearMap Filter
open scoped ENNReal Topology

section Definitions

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Operator-norm bound `‖π_{Y_n} U ⋯ U π_{Y_0}‖ ≤ 1` for contractions `‖U‖ ≤ 1`. -/
theorem norm_projWord_le {U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hU : ‖U‖ ≤ 1) :
    ∀ (n : ℕ) (Y : Fin (n + 1) → Set X) (hY : ∀ k, MeasurableSet (Y k)),
      ‖projWord μ U n Y hY‖ ≤ 1
  | 0, Y, hY => by
    rw [projWord_zero]
    exact norm_projSet_le μ (hY 0)
  | n + 1, Y, hY => by
    rw [projWord_succ]
    have h1 := norm_projSet_le μ (hY (Fin.last (n + 1)))
    have h2 := norm_projWord_le hU n (fun k ↦ Y k.castSucc) (fun k ↦ hY k.castSucc)
    calc
      ‖projSet μ (hY (Fin.last (n + 1))) ∘L U ∘L
          projWord μ U n (fun k ↦ Y k.castSucc) (fun k ↦ hY k.castSucc)‖
          ≤ ‖projSet μ (hY (Fin.last (n + 1)))‖ *
              ‖U ∘L projWord μ U n (fun k ↦ Y k.castSucc) (fun k ↦ hY k.castSucc)‖ :=
        opNorm_comp_le _ _
      _ ≤ 1 * (‖U‖ * ‖projWord μ U n (fun k ↦ Y k.castSucc) (fun k ↦ hY k.castSucc)‖) :=
        mul_le_mul h1 (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * 1) := by
        gcongr
      _ = 1 := by ring

/-- The `n`-step quantum partition entropy `h_U(χ, n)`, equal to `0` at `n = 0` and
`-∑_{j ∈ J_{n-1}} ‖X_j‖_μ² log ‖X_j‖_μ²` for `n = N + 1`. -/
def quantumPartitionEntropyStep (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (χ : AEPartition μ Set.univ) : ℕ → ℝ
  | 0 => 0
  | N + 1 =>
    ∑ j : Fin (N + 1) → Fin χ.size,
      Real.negMulLog (muNormSq μ
        (projWord μ U N (fun r ↦ χ.part (j r)) (fun r ↦ χ.measurableSet_part (j r))))

/-- Definitional unfolding of `quantumPartitionEntropyStep`. -/
theorem quantumPartitionEntropyStep_def (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (χ : AEPartition μ Set.univ) (n : ℕ) :
    quantumPartitionEntropyStep μ U χ n =
      match n with
      | 0 => 0
      | N + 1 =>
        ∑ j : Fin (N + 1) → Fin χ.size,
          Real.negMulLog (muNormSq μ
            (projWord μ U N (fun r ↦ χ.part (j r)) (fun r ↦ χ.measurableSet_part (j r)))) := by
  cases n <;> rfl

/-- The `0`-step quantum partition entropy vanishes. -/
@[simp]
theorem quantumPartitionEntropyStep_zero (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (χ : AEPartition μ Set.univ) :
    quantumPartitionEntropyStep μ U χ 0 = 0 := by
  rw [quantumPartitionEntropyStep]

/-- Recursive step formula for `(N + 1)`-step quantum partition entropy. -/
@[simp]
theorem quantumPartitionEntropyStep_succ (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (χ : AEPartition μ Set.univ) (N : ℕ) :
    quantumPartitionEntropyStep μ U χ (N + 1) =
      ∑ j : Fin (N + 1) → Fin χ.size,
        Real.negMulLog (muNormSq μ
          (projWord μ U N (fun r ↦ χ.part (j r)) (fun r ↦ χ.measurableSet_part (j r)))) := by
  rw [quantumPartitionEntropyStep]

/-- Asymptotic quantum partition entropy `h_U(χ) = limsup_{n → ∞} h_U(χ, n) / n`. -/
def quantumPartitionEntropy (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (χ : AEPartition μ Set.univ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ quantumPartitionEntropyStep μ U χ n / (n : ℝ)) Filter.atTop

/-- Definitional unfolding of `quantumPartitionEntropy`. -/
theorem quantumPartitionEntropy_def (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (χ : AEPartition μ Set.univ) :
    quantumPartitionEntropy μ U χ =
      Filter.limsup (fun n : ℕ ↦ quantumPartitionEntropyStep μ U χ n / (n : ℝ))
        Filter.atTop := by
  rw [quantumPartitionEntropy]

/-- Quantum entropy `h(U) = sup_χ h_U(χ) ∈ ℝ≥0∞` of an operator `U` on `L²(X, μ)`. -/
def quantumEntropy (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : ℝ≥0∞ :=
  ⨆ χ : AEPartition μ Set.univ, ENNReal.ofReal (quantumPartitionEntropy μ U χ)

/-- Definitional unfolding of `quantumEntropy`. -/
theorem quantumEntropy_def (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    quantumEntropy μ U =
      ⨆ χ : AEPartition μ Set.univ, ENNReal.ofReal (quantumPartitionEntropy μ U χ) := by
  rw [quantumEntropy]

end Definitions

section Nonnegativity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- On a probability space, every projector word of a contraction has squared `μ`-norm `≤ 1`. -/
theorem muNormSq_projWord_le_one {U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hU : ‖U‖ ≤ 1)
    (n : ℕ) (Y : Fin (n + 1) → Set X) (hY : ∀ k, MeasurableSet (Y k)) :
    muNormSq μ (projWord μ U n Y hY) ≤ 1 := by
  rw [← muNorm_sq]
  have h1 : muNorm μ (projWord μ U n Y hY) ≤ 1 :=
    (muNorm_le_opNorm μ _).trans (norm_projWord_le μ hU n Y hY)
  have h0 : 0 ≤ muNorm μ (projWord μ U n Y hY) := muNorm_nonneg μ _
  nlinarith

/-- Nonnegativity of `quantumPartitionEntropyStep` for any contraction `‖U‖ ≤ 1` on a probability
space. -/
theorem quantumPartitionEntropyStep_nonneg {U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hU : ‖U‖ ≤ 1)
    (χ : AEPartition μ Set.univ) (n : ℕ) :
    0 ≤ quantumPartitionEntropyStep μ U χ n := by
  cases n with
  | zero =>
    simp
  | succ N =>
    rw [quantumPartitionEntropyStep_succ]
    refine Finset.sum_nonneg fun j _ ↦ Real.negMulLog_nonneg (muNormSq_nonneg μ _) ?_
    exact muNormSq_projWord_le_one μ hU N _ _

/-- Nonnegativity of `quantumPartitionEntropy` for any contraction `‖U‖ ≤ 1` on a probability
space. -/
theorem quantumPartitionEntropy_nonneg {U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hU : ‖U‖ ≤ 1)
    (χ : AEPartition μ Set.univ) :
    0 ≤ quantumPartitionEntropy μ U χ := by
  rw [quantumPartitionEntropy_def]
  by_cases hbdd :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ ↦ quantumPartitionEntropyStep μ U χ n / (n : ℝ))
  · exact Filter.le_limsup_of_frequently_le
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦
        div_nonneg (quantumPartitionEntropyStep_nonneg μ hU χ n) (Nat.cast_nonneg n)))
      hbdd
  · rw [Filter.limsup_eq]
    have hempty : {a : ℝ | ∀ᶠ n in Filter.atTop,
        quantumPartitionEntropyStep μ U χ n / (n : ℝ) ≤ a} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ha ↦ hbdd ⟨a, Filter.eventually_map.2 ha⟩
    rw [hempty, Real.sInf_empty]

end Nonnegativity

section DynamicalBridge

private lemma preimageInter_comp_rev {X : Type*} (F : X → X) (n : ℕ)
    (Y : Fin (n + 1) → Set X) :
    preimageInter F n (Y ∘ Fin.rev) = ⋂ r : Fin (n + 1), (F^[r.val]) ⁻¹' (Y r) := by
  rw [preimageInter_eq_iInter]
  refine (Function.Surjective.iInter_comp Fin.rev_surjective _).symm.trans ?_
  refine Set.iInter_congr fun r ↦ ?_
  have hval : n - (Fin.rev r).val = r.val := by
    rw [Fin.val_rev]
    omega
  simp only [Function.comp_apply, Fin.rev_rev, hval]

private lemma sum_parts_preimage {X Y M : Type*} [AddCommMonoid M]
    (P : Finpartition (Set.univ : Set Y)) (f : X → Y) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (P.preimage f).parts, g B = ∑ A ∈ P.parts, g (f ⁻¹' A) := by
  classical
  let s := P.parts.filter fun A ↦ f ⁻¹' A ≠ ∅
  have hbij : ∑ A ∈ s, g (f ⁻¹' A) = ∑ B ∈ (P.preimage f).parts, g B := by
    refine Finset.sum_bij (fun A _ ↦ f ⁻¹' A) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro A hA
      rw [Finset.mem_filter] at hA
      exact Finpartition.mem_parts_preimage_iff.2 ⟨hA.2, A, hA.1, rfl⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_filter] at hA₁ hA₂
      by_contra hne
      have hdisj : Disjoint (f ⁻¹' A₁) (f ⁻¹' A₂) := (P.disjoint hA₁.1 hA₂.1 hne).preimage f
      rw [heq] at hdisj
      exact hA₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hdisj)
    · intro B hB
      obtain ⟨hBne, A, hAP, rfl⟩ := Finpartition.mem_parts_preimage_iff.1 hB
      exact ⟨A, Finset.mem_filter.2 ⟨hAP, hBne⟩, rfl⟩
  have hrest : ∑ A ∈ P.parts.filter (fun A ↦ ¬f ⁻¹' A ≠ ∅), g (f ⁻¹' A) = 0 :=
    Finset.sum_eq_zero fun A hA ↦ by
      rw [Finset.mem_filter, not_not] at hA
      rw [hA.2, hg]
  rw [← hbij, ← Finset.sum_filter_add_sum_filter_not P.parts (fun A ↦ f ⁻¹' A ≠ ∅),
    hrest, add_zero]

private lemma sum_parts_inf {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  classical
  let s := (P.parts ×ˢ Q.parts).filter fun p : Set X × Set X ↦ p.1 ∩ p.2 ≠ ∅
  have hbij : ∑ p ∈ s, g (p.1 ∩ p.2) = ∑ C ∈ (P ⊓ Q).parts, g C := by
    refine Finset.sum_bij (fun p _ ↦ p.1 ∩ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_filter] at hp
      simp only [Finpartition.parts_inf, Set.bot_eq_empty, Finset.mem_erase, Finset.mem_image]
      exact ⟨hp.2, p, hp.1, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      by_contra hne
      have hdisj : Disjoint (p₁.1 ∩ p₁.2) (p₂.1 ∩ p₂.2) := by
        rcases ne_or_eq p₁.1 p₂.1 with h1 | h1
        · exact (P.disjoint hp₁.1.1 hp₂.1.1 h1).mono Set.inter_subset_left Set.inter_subset_left
        · have h2 : p₁.2 ≠ p₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
          exact (Q.disjoint hp₁.1.2 hp₂.1.2 h2).mono Set.inter_subset_right Set.inter_subset_right
      rw [heq] at hdisj
      exact hp₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hdisj)
    · intro C hC
      simp only [Finpartition.parts_inf, Set.bot_eq_empty, Finset.mem_erase,
        Finset.mem_image] at hC
      obtain ⟨hCne, p, hp, rfl⟩ := hC
      exact ⟨p, Finset.mem_filter.2 ⟨hp, hCne⟩, rfl⟩
  have hrest : ∑ p ∈ (P.parts ×ˢ Q.parts).filter (fun p : Set X × Set X ↦ ¬p.1 ∩ p.2 ≠ ∅),
      g (p.1 ∩ p.2) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rw [Finset.mem_filter, not_not] at hp
      rw [hp.2, hg]
  rw [← hbij, ← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not
      (P.parts ×ˢ Q.parts) (fun p : Set X × Set X ↦ p.1 ∩ p.2 ≠ ∅),
    hrest, add_zero]

private lemma sum_parts_of_indexed {X ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (P : Finpartition (Set.univ : Set X)) (B : ι → Set X)
    (hP : ∀ A : Set X, A ∈ P.parts ↔ A ≠ ∅ ∧ ∃ i : ι, B i = A)
    (hB : ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (B i) (B j))
    (g : Set X → M) (hg : g ∅ = 0) :
    ∑ A ∈ P.parts, g A = ∑ i : ι, g (B i) := by
  classical
  let s := Finset.univ.filter fun i : ι ↦ B i ≠ ∅
  have hbij : ∑ i ∈ s, g (B i) = ∑ A ∈ P.parts, g A := by
    refine Finset.sum_bij (fun i _ ↦ B i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact (hP (B i)).2 ⟨hi.2, i, rfl⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_filter] at hi₁ hi₂
      by_contra hne
      have hdisj := hB hne
      rw [heq] at hdisj
      exact hi₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hdisj)
    · intro A hA
      obtain ⟨hAne, i, rfl⟩ := (hP A).1 hA
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hAne⟩, rfl⟩
  have hrest : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬B i ≠ ∅), g (B i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_filter, not_not] at hi
      rw [hi.2, hg]
  rw [← hbij, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ B i ≠ ∅),
    hrest, add_zero]

private lemma sum_dynamicalRefinement_parts_iInter {X ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (P : Finpartition (Set.univ : Set X)) (F : X → X) (B : ι → Set X)
    (hP : ∀ A : Set X, A ∈ P.parts ↔ A ≠ ∅ ∧ ∃ i : ι, B i = A)
    (hB : ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (B i) (B j)) :
    ∀ (n : ℕ) (g : Set X → M), g ∅ = 0 →
      ∑ A ∈ (P.dynamicalRefinement F (n + 1)).parts, g A =
        ∑ j : Fin (n + 1) → ι, g (⋂ r : Fin (n + 1), (F^[r.val]) ⁻¹' (B (j r)))
  | 0, g, hg => by
    rw [Finpartition.dynamicalRefinement_one, sum_parts_of_indexed P B hP hB g hg]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
      (fun j : Fin 1 → ι ↦ g (⋂ r : Fin 1, (F^[r.val]) ⁻¹' (B (j r))))
      (fun i : ι ↦ g (B i)) fun j ↦ ?_).symm
    have hj : (⋂ r : Fin 1, (F^[r.val]) ⁻¹' (B (j r))) = B (j 0) := by
      ext x
      simp [Fin.forall_fin_one]
    rw [hj]
    rfl
  | n + 1, g, hg => by
    rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one,
      sum_parts_inf _ _ g hg]
    have hpre : ∀ D ∈ (P.dynamicalRefinement F (n + 1)).parts,
        ∑ C ∈ (P.preimage (F^[n + 1])).parts, g (D ∩ C) =
          ∑ i : ι, g (D ∩ (F^[n + 1]) ⁻¹' (B i)) := fun D _ ↦ by
      rw [sum_parts_preimage P (F^[n + 1]) (fun C ↦ g (D ∩ C)) (by simp [hg])]
      exact sum_parts_of_indexed P B hP hB (fun A ↦ g (D ∩ (F^[n + 1]) ⁻¹' A)) (by simp [hg])
    rw [Finset.sum_congr rfl hpre, Finset.sum_comm]
    have hih : ∀ i : ι,
        ∑ D ∈ (P.dynamicalRefinement F (n + 1)).parts, g (D ∩ (F^[n + 1]) ⁻¹' (B i)) =
          ∑ j' : Fin (n + 1) → ι,
            g ((⋂ r : Fin (n + 1), (F^[r.val]) ⁻¹' (B (j' r))) ∩ (F^[n + 1]) ⁻¹' (B i)) :=
      fun i ↦ sum_dynamicalRefinement_parts_iInter P F B hP hB n
        (fun D ↦ g (D ∩ (F^[n + 1]) ⁻¹' (B i))) (by simp [hg])
    simp_rw [hih]
    rw [← Fintype.sum_prod_type (f := fun p : ι × (Fin (n + 1) → ι) ↦
      g ((⋂ r : Fin (n + 1), (F^[r.val]) ⁻¹' (B (p.2 r))) ∩ (F^[n + 1]) ⁻¹' (B p.1)))]
    refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ι)) _ _ fun p ↦ ?_
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Fin.snocEquiv_apply,
      Fin.forall_fin_succ', Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]

private lemma sum_dynamicalRefinement_parts {X ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (P : Finpartition (Set.univ : Set X)) (F : X → X) (B : ι → Set X)
    (hP : ∀ A : Set X, A ∈ P.parts ↔ A ≠ ∅ ∧ ∃ i : ι, B i = A)
    (hB : ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (B i) (B j))
    (g : Set X → M) (hg : g ∅ = 0) (n : ℕ) :
    ∑ A ∈ (P.dynamicalRefinement F (n + 1)).parts, g A =
      ∑ j : Fin (n + 1) → ι, g (preimageInter F n (fun r ↦ B (j r))) := by
  rw [sum_dynamicalRefinement_parts_iInter P F B hP hB n g hg]
  refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl ι)) _ _ fun j ↦ ?_
  have hj : (fun r ↦ B (((Equiv.arrowCongr Fin.revPerm (Equiv.refl ι)) j) r)) =
      (fun r ↦ B (j r)) ∘ Fin.rev := by
    ext r
    simp [Equiv.arrowCongr]
  rw [hj, preimageInter_comp_rev]

private lemma preimageInter_ae_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → X} (hF : MeasurePreserving F μ μ) :
    ∀ (n : ℕ) {Y Z : Fin (n + 1) → Set X},
      (∀ k, Y k =ᵐ[μ] Z k) → preimageInter F n Y =ᵐ[μ] preimageInter F n Z
  | 0, Y, Z, hYZ => by
    simpa [preimageInter_zero] using hYZ 0
  | n + 1, Y, Z, hYZ => by
    rw [preimageInter_succ, preimageInter_succ]
    refine (hYZ (Fin.last (n + 1))).inter ?_
    exact hF.quasiMeasurePreserving.preimage_ae_eq
      (preimageInter_ae_eq hF n fun k ↦ hYZ k.castSucc)

private lemma aePartition_size_pos {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (χ : AEPartition μ Set.univ) : 0 < χ.size := by
  refine Nat.pos_of_ne_zero fun hsz ↦ ?_
  have hsum := χ.sum_measure_eq
  have : IsEmpty (Fin χ.size) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
  simp at hsum

private def disjointifyPart {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (χ : AEPartition μ Set.univ) (i : Fin χ.size) : Set X :=
  if i.val = 0 then
    χ.part i ∪ (Set.univ \ ⋃ k, χ.part k)
  else
    χ.part i \ ⋃ k : Fin χ.size, if k < i then χ.part k else ∅

private lemma measurableSet_disjointifyPart {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (χ : AEPartition μ Set.univ) (i : Fin χ.size) :
    MeasurableSet (disjointifyPart χ i) := by
  unfold disjointifyPart
  split_ifs
  · exact (χ.measurableSet_part i).union
      (MeasurableSet.univ.diff (MeasurableSet.iUnion χ.measurableSet_part))
  · refine (χ.measurableSet_part i).diff (MeasurableSet.iUnion fun k ↦ ?_)
    by_cases hk : k < i <;> simp [hk, χ.measurableSet_part]

private lemma disjointifyPart_disjoint {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (χ : AEPartition μ Set.univ) :
    ∀ ⦃i j : Fin χ.size⦄, i ≠ j → Disjoint (disjointifyPart χ i) (disjointifyPart χ j) := by
  have hlt : ∀ ⦃i j : Fin χ.size⦄, i < j →
      Disjoint (disjointifyPart χ i) (disjointifyPart χ j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
    have hj0 : j.val ≠ 0 := by
      exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) hij)
    have hxj' : x ∈ χ.part j ∧ x ∉ ⋃ k : Fin χ.size, if k < j then χ.part k else ∅ := by
      simpa [disjointifyPart, hj0] using hxj
    have hxi_mem : x ∈ χ.part i := by
      by_cases hi0 : i.val = 0
      · have hxu : x ∈ χ.part i ∪ (Set.univ \ ⋃ k, χ.part k) := by
          simpa [disjointifyPart, hi0] using hxi
        rcases hxu with hx | hx
        · exact hx
        · exact False.elim (hx.2 (Set.mem_iUnion.2 ⟨j, hxj'.1⟩))
      · have hx' : x ∈ χ.part i \ ⋃ k : Fin χ.size, if k < i then χ.part k else ∅ := by
          simpa [disjointifyPart, hi0] using hxi
        exact hx'.1
    exact hxj'.2 (Set.mem_iUnion.2 ⟨i, by simp [hij, hxi_mem]⟩)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

private lemma disjointifyPart_cover {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (χ : AEPartition μ Set.univ) (x : X) :
    ∃ i : Fin χ.size, x ∈ disjointifyPart χ i := by
  classical
  by_cases hcov : ∃ k : Fin χ.size, x ∈ χ.part k
  · let S : Finset (Fin χ.size) := Finset.univ.filter fun k ↦ x ∈ χ.part k
    have hS : S.Nonempty := by
      obtain ⟨k, hk⟩ := hcov
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    let i := S.min' hS
    have hi_mem : x ∈ χ.part i := (Finset.mem_filter.1 (S.min'_mem hS)).2
    have hi_min : ∀ k : Fin χ.size, k < i → x ∉ χ.part k := fun k hk hxk ↦
      not_lt_of_ge (S.min'_le k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxk⟩)) hk
    refine ⟨i, ?_⟩
    by_cases hi0 : i.val = 0
    · simp [disjointifyPart, hi0, hi_mem]
    · simp only [disjointifyPart, hi0, ↓reduceIte, Set.mem_sdiff, Set.mem_iUnion, not_exists]
      refine ⟨hi_mem, fun k hk ↦ ?_⟩
      split_ifs at hk with hki
      · exact hi_min k hki hk
      · exact hk
  · refine ⟨⟨0, aePartition_size_pos μ χ⟩, ?_⟩
    simp [disjointifyPart, Set.mem_iUnion, hcov]

private lemma disjointifyPart_ae_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (χ : AEPartition μ Set.univ) (i : Fin χ.size) :
    disjointifyPart χ i =ᵐ[μ] χ.part i := by
  refine MeasureTheory.ae_eq_set.2 ⟨?_, ?_⟩
  · by_cases hi0 : i.val = 0
    · have hsub : disjointifyPart χ i \ χ.part i ⊆ Set.univ \ ⋃ k, χ.part k := by
        intro x hx
        simp only [disjointifyPart, hi0, ↓reduceIte, Set.mem_sdiff, Set.mem_union] at hx
        rcases hx.1 with h | h
        · exact False.elim (hx.2 h)
        · exact h
      exact measure_mono_null hsub χ.ae_cover
    · have hemp : disjointifyPart χ i \ χ.part i = ∅ := by
        ext x
        simp [disjointifyPart, hi0]
      simp [hemp]
  · by_cases hi0 : i.val = 0
    · have hemp : χ.part i \ disjointifyPart χ i = ∅ := by
        ext x
        simp only [disjointifyPart, hi0, ↓reduceIte, Set.mem_sdiff, Set.mem_union,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun hx ↦ Or.inl hx
      simp [hemp]
    · have hsub : χ.part i \ disjointifyPart χ i ⊆
          ⋃ k : Fin χ.size, if k < i then χ.part i ∩ χ.part k else ∅ := by
        intro x hx
        simp only [disjointifyPart, hi0, ↓reduceIte, Set.mem_sdiff, not_and, not_not,
          Set.mem_iUnion] at hx ⊢
        obtain ⟨k, hk⟩ := hx.2 hx.1
        split_ifs at hk with hki
        · exact ⟨k, by simp [hki, hx.1, hk]⟩
        · exact False.elim hk
      refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
      by_cases hki : k < i
      · simp only [hki, ↓reduceIte]
        exact χ.ae_pairwiseDisjoint i k hki.ne'
      · simp [hki]

private noncomputable def disjointifyFinpartition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (χ : AEPartition μ Set.univ) :
    Finpartition (Set.univ : Set X) :=
  let _ : DecidableEq (Set X) := Classical.decEq (Set X)
  Finpartition.ofErase (Finset.univ.image (disjointifyPart χ))
    (Set.PairwiseDisjoint.supIndep fun s hs t ht hst ↦ by
      rw [Finset.coe_image, Set.mem_image] at hs ht
      obtain ⟨i, _, rfl⟩ := hs
      obtain ⟨j, _, rfl⟩ := ht
      have hij : i ≠ j := fun h ↦ hst (by rw [h])
      exact disjointifyPart_disjoint χ hij)
    (by
      rw [Finset.sup_image, Finset.sup_eq_iSup]
      ext x
      simp only [Function.comp_def, id_eq, Set.iSup_eq_iUnion, Set.mem_iUnion,
        Finset.mem_univ, Set.mem_univ, iff_true, exists_true_left]
      exact disjointifyPart_cover μ χ x)

private lemma mem_parts_disjointifyFinpartition_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (χ : AEPartition μ Set.univ) (A : Set X) :
    A ∈ (disjointifyFinpartition μ χ).parts ↔
      A ≠ ∅ ∧ ∃ i : Fin χ.size, disjointifyPart χ i = A := by
  classical
  change A ∈ (Finset.univ.image (disjointifyPart χ)).erase ∅ ↔ _
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]

private lemma measurableSet_disjointifyFinpartition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (χ : AEPartition μ Set.univ) :
    ∀ A ∈ (disjointifyFinpartition μ χ).parts, MeasurableSet A := by
  intro A hA
  obtain ⟨_, i, rfl⟩ := (mem_parts_disjointifyFinpartition_iff μ χ A).1 hA
  exact measurableSet_disjointifyPart χ i

end DynamicalBridge

section MainTheorems

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- For any measurable finite partition `P` of `Set.univ` and measurable automorphism `F`, the
`(N + 1)`-step quantum partition entropy of `U_F` on `AEPartition.ofFinpartition μ P hP` equals the
Shannon entropy `partitionEntropy μ (P.dynamicalRefinement F (N + 1))`. -/
theorem quantumPartitionEntropyStep_koopmanEquiv_ofFinpartition [IsFiniteMeasure μ]
    (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) (N : ℕ) :
    quantumPartitionEntropyStep μ
        (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap
        (AEPartition.ofFinpartition μ P hP) (N + 1) =
      MeasureTheory.partitionEntropy μ (P.dynamicalRefinement F (N + 1)) := by
  rw [quantumPartitionEntropyStep_succ, MeasureTheory.partitionEntropy_def]
  have hpart : ∀ j : Fin (N + 1) → Fin (AEPartition.ofFinpartition μ P hP).size,
      muNormSq μ (projWord μ (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap N
        (fun r ↦ (AEPartition.ofFinpartition μ P hP).part (j r))
        (fun r ↦ (AEPartition.ofFinpartition μ P hP).measurableSet_part (j r))) =
        μ.real (preimageInter F N
          (fun r ↦ (P.parts.equivFin.symm (j r)).1)) := fun j ↦ by
    rw [muNormSq_projWord_koopmanEquiv]
    rfl
  simp_rw [hpart]
  let B : Fin P.parts.card → Set X := fun i ↦ (P.parts.equivFin.symm i).1
  have hP' : ∀ A : Set X, A ∈ P.parts ↔ A ≠ ∅ ∧ ∃ i : Fin P.parts.card, B i = A := by
    intro A
    constructor
    · intro hA
      exact ⟨P.ne_bot hA, P.parts.equivFin ⟨A, hA⟩, by simp [B]⟩
    · rintro ⟨_, i, rfl⟩
      exact (P.parts.equivFin.symm i).2
  have hB : ∀ ⦃i j : Fin P.parts.card⦄, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    refine P.disjoint (P.parts.equivFin.symm i).2 (P.parts.equivFin.symm j).2 ?_
    intro heq
    exact hij (P.parts.equivFin.symm.injective (Subtype.ext heq))
  exact (sum_dynamicalRefinement_parts P F B hP' hB
    (fun A ↦ Real.negMulLog (μ.real A)) (by simp) N).symm

/-- Every `μ`-a.e. partition `χ` on a probability space admits a measurable `Finpartition` `P`
whose dynamical refinements under any measure-preserving automorphism `F` have the exact same
step entropies as `h_{U_F}(χ, n)` for all `n : ℕ`. -/
theorem exists_finpartition_quantumPartitionEntropyStep_koopmanEquiv [IsProbabilityMeasure μ]
    (χ : AEPartition μ Set.univ) :
    ∃ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A),
      ∀ (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) (n : ℕ),
        quantumPartitionEntropyStep μ
            (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap χ n =
          MeasureTheory.partitionEntropy μ (P.dynamicalRefinement F n) := by
  refine ⟨disjointifyFinpartition μ χ, measurableSet_disjointifyFinpartition μ χ,
    fun F hF n ↦ ?_⟩
  cases n with
  | zero =>
    simp
  | succ N =>
    rw [quantumPartitionEntropyStep_succ, MeasureTheory.partitionEntropy_def]
    have hterm : ∀ j : Fin (N + 1) → Fin χ.size,
        Real.negMulLog (muNormSq μ
          (projWord μ (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap N
            (fun r ↦ χ.part (j r)) (fun r ↦ χ.measurableSet_part (j r)))) =
          Real.negMulLog (μ.real (preimageInter F N (fun r ↦ disjointifyPart χ (j r)))) := by
      intro j
      rw [muNormSq_projWord_koopmanEquiv]
      have hae : preimageInter F N (fun r ↦ disjointifyPart χ (j r)) =ᵐ[μ]
          preimageInter F N (fun r ↦ χ.part (j r)) :=
        preimageInter_ae_eq hF N fun r ↦ disjointifyPart_ae_eq χ (j r)
      rw [Measure.real, Measure.real, measure_congr hae]
    simp_rw [hterm]
    exact (sum_dynamicalRefinement_parts (disjointifyFinpartition μ χ) F (disjointifyPart χ)
      (mem_parts_disjointifyFinpartition_iff μ χ) (disjointifyPart_disjoint χ)
      (fun A ↦ Real.negMulLog (μ.real A)) (by simp) N).symm

/-- Subadditivity of `n ↦ h_{U_F}(χ, n)` for the Koopman unitary `U_F` of an invertible
measure-preserving transformation on a probability space. -/
theorem subadditive_quantumPartitionEntropyStep_koopmanEquiv [IsProbabilityMeasure μ]
    (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) (χ : AEPartition μ Set.univ) :
    Subadditive (quantumPartitionEntropyStep μ
      (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap χ) := by
  obtain ⟨P, hP, hstep⟩ := exists_finpartition_quantumPartitionEntropyStep_koopmanEquiv μ χ
  intro m n
  rw [hstep F hF, hstep F hF, hstep F hF]
  exact hF.subadditive_partitionEntropy hP m n

/-- Convergence `(\ref{limfrakh})` for the Koopman operator `U_F`: for every `μ`-a.e. partition
`χ`, the normalized step entropies `h_{U_F}(χ, n) / n` converge to `h_{U_F}(χ)`. -/
theorem tendsto_quantumPartitionEntropyStep_div_koopmanEquiv [IsProbabilityMeasure μ]
    (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) (χ : AEPartition μ Set.univ) :
    Tendsto
      (fun n : ℕ ↦
        quantumPartitionEntropyStep μ
          (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap χ n / (n : ℝ))
      atTop
      (𝓝 (quantumPartitionEntropy μ
        (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap χ)) := by
  obtain ⟨P, hP, hstep⟩ := exists_finpartition_quantumPartitionEntropyStep_koopmanEquiv μ χ
  have ht : Tendsto
      (fun n : ℕ ↦
        quantumPartitionEntropyStep μ
          (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap χ n / (n : ℝ))
      atTop (𝓝 (MeasureTheory.dynamicalPartitionEntropy F μ P)) := by
    simp_rw [hstep F hF]
    exact hF.tendsto_partitionEntropy_div hP
  have hlim :
      quantumPartitionEntropy μ
          (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap χ =
        MeasureTheory.dynamicalPartitionEntropy F μ P := by
    rw [quantumPartitionEntropy_def]
    exact ht.limsup_eq
  rwa [hlim]

/-- Quantum partition entropy of `U_F` on `AEPartition.ofFinpartition μ P hP` equals the classical
dynamical partition entropy `h_μ(F, P)`. -/
theorem quantumPartitionEntropy_koopmanEquiv_ofFinpartition [IsProbabilityMeasure μ]
    (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    quantumPartitionEntropy μ
        (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap
        (AEPartition.ofFinpartition μ P hP) =
      MeasureTheory.dynamicalPartitionEntropy F μ P := by
  have ht : Tendsto
      (fun n : ℕ ↦
        quantumPartitionEntropyStep μ
          (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap
          (AEPartition.ofFinpartition μ P hP) n / (n : ℝ))
      atTop (𝓝 (MeasureTheory.dynamicalPartitionEntropy F μ P)) := by
    refine (hF.tendsto_partitionEntropy_div hP).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
    | succ N =>
      dsimp only
      rw [quantumPartitionEntropyStep_koopmanEquiv_ofFinpartition μ F hF hP N]
  rw [quantumPartitionEntropy_def]
  exact ht.limsup_eq

/-- **Equation `(\ref{UF=F})`**: for any measurable automorphism `F : X ≃ᵐ X` preserving a
probability measure `μ`, the quantum entropy of its Koopman unitary `U_F` equals the
Kolmogorov–Sinai metric entropy `h_KS(F)`. -/
theorem quantumEntropy_koopmanEquiv_eq_kolmogorovSinaiEntropy [IsProbabilityMeasure μ]
    (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) :
    quantumEntropy μ (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap =
      MeasureTheory.kolmogorovSinaiEntropy F μ := by
  rw [quantumEntropy_def, MeasureTheory.kolmogorovSinaiEntropy_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun χ ↦ ?_
    obtain ⟨P, hP, hstep⟩ := exists_finpartition_quantumPartitionEntropyStep_koopmanEquiv μ χ
    have ht : Tendsto
        (fun n : ℕ ↦
          quantumPartitionEntropyStep μ
            (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap χ n / (n : ℝ))
        atTop (𝓝 (MeasureTheory.dynamicalPartitionEntropy F μ P)) := by
      simp_rw [hstep F hF]
      exact hF.tendsto_partitionEntropy_div hP
    have hlim :
        quantumPartitionEntropy μ
            (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap χ =
          MeasureTheory.dynamicalPartitionEntropy F μ P := by
      rw [quantumPartitionEntropy_def]
      exact ht.limsup_eq
    rw [hlim]
    exact le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set X))
      (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
        ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy F μ Q)) P hP
  · refine iSup₂_le fun P hP ↦ ?_
    rw [← quantumPartitionEntropy_koopmanEquiv_ofFinpartition μ F hF hP]
    exact le_iSup (fun χ : AEPartition μ Set.univ ↦
      ENNReal.ofReal (quantumPartitionEntropy μ
        (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap χ))
      (AEPartition.ofFinpartition μ P hP)

end MainTheorems

end Papers.arxiv_2112_15073
