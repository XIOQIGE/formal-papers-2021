module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.BranchingConcentration
public import Papers.arxiv_2108_04112.BranchingSpreading

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-! # Galton–Watson Forest Stopping, Prop. 4.5 Counterexample, and Critical-Thinned Spreading
Formalizes Section 4 (``, L837–1136) of Kryven–Versendaal
(`arXiv:2108.04112`) under standard Lean axioms: Lemma 4.2 (`exists_gwForest_hitting_zero_le_exp`,
`infinitePi_map_lampertiProcess`, `exists_lampertiProcess_hitting_zero_le_exp`,
`exists_randomWalk_sum_le_exp`), Erratum #5 (`exists_prop_exp_growth_gw_counterexample`), and
critical-thinned spreading (`criticalThinnedLaw`, `exists_critical_lazyBranchingCount_pos_lower`,
`critical_ulamHarrisBallSize_ge_le`). -/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Lemma 4.2: Multi-Root Forest Stopping, Lamperti Bridge, and Chernoff Bound -/

/-- Multi-root Galton–Watson forest measure on `Fin x → List ℕ → ℕ` of `x` i.i.d. trees. -/
noncomputable def gwForestMeasure (ν : Measure ℕ) (x : ℕ) : Measure (Fin x → List ℕ → ℕ) :=
  Measure.pi fun _ : Fin x ↦ gwTreeMeasure ν
theorem gwForestMeasure_def (ν : Measure ℕ) (x : ℕ) :
    gwForestMeasure ν x = Measure.pi fun _ : Fin x ↦ gwTreeMeasure ν := by rfl

/-- Probability measure instance for `gwForestMeasure ν x`. -/
instance instIsProbabilityMeasureGwForestMeasure (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (x : ℕ) : IsProbabilityMeasure (gwForestMeasure ν x) := by
  rw [gwForestMeasure_def]; infer_instance

/-- Total generation-`n` population size across the `x` trees in a forest `ω`. -/
def gwForestGenSize {x : ℕ} (ω : Fin x → List ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j : Fin x, ulamHarrisGenSize (ω j) n
theorem gwForestGenSize_def {x : ℕ} (ω : Fin x → List ℕ → ℕ) (n : ℕ) :
    gwForestGenSize ω n = ∑ j : Fin x, ulamHarrisGenSize (ω j) n := by rfl
@[simp, grind =] theorem gwForestGenSize_zero {x : ℕ} (ω : Fin x → List ℕ → ℕ) :
    gwForestGenSize ω 0 = x := by simp [gwForestGenSize_def]

/-- Markov one-step offspring-sum identity for `gwForestGenSize`. -/
theorem gwForestGenSize_succ {x : ℕ} (ω : Fin x → List ℕ → ℕ) (n : ℕ) :
    gwForestGenSize ω (n + 1) = ∑ j : Fin x, ∑ u ∈ ulamHarrisGenFinset (ω j) n, ω j u := by
  simp_rw [gwForestGenSize_def, ulamHarrisGenSize_succ_eq_sum]

private lemma ulamHarrisGenSize_eq_zero_of_le' {ω : List ℕ → ℕ} {m n : ℕ}
    (hm : ulamHarrisGenSize ω m = 0) (hmn : m ≤ n) : ulamHarrisGenSize ω n = 0 := by
  induction hmn with | refl => exact hm | @step k _ ih =>
    rw [ulamHarrisGenSize_apply, Finset.card_eq_zero] at ih
    rw [Nat.succ_eq_add_one, ulamHarrisGenSize_succ_eq_sum, ih, Finset.sum_empty]

/-- Zero absorption for `gwForestGenSize`: once `0`, it stays `0`. -/
theorem gwForestGenSize_eq_zero_of_le {x : ℕ} {ω : Fin x → List ℕ → ℕ} {m n : ℕ}
    (hm : gwForestGenSize ω m = 0) (hmn : m ≤ n) : gwForestGenSize ω n = 0 := by
  rw [gwForestGenSize_def, Finset.sum_eq_zero_iff] at hm ⊢
  exact fun j hj ↦ ulamHarrisGenSize_eq_zero_of_le' (hm j hj) hmn

/-- Measurability of `fun ω ↦ gwForestGenSize ω n`. -/
@[fun_prop] theorem measurable_gwForestGenSize (x n : ℕ) :
    Measurable (fun ω : Fin x → List ℕ → ℕ ↦ gwForestGenSize ω n) := by
  simp_rw [gwForestGenSize_def]; exact Finset.measurable_sum _ fun j _ ↦
    (measurable_ulamHarrisGenSize n).comp (measurable_pi_apply j)

/-- Exact law identification: `gwForestGenSize · n` under `gwForestMeasure ν x` has law
`gwTransitionMeasure ν x n`. -/
theorem gwForestMeasure_map_gwForestGenSize (ν : Measure ℕ) [IsProbabilityMeasure ν] (x n : ℕ) :
    (gwForestMeasure ν x).map (fun ω ↦ gwForestGenSize ω n) = gwTransitionMeasure ν x n := by
  have h1 : Measurable (fun (ω : Fin x → List ℕ → ℕ) (j : Fin x) ↦ ulamHarrisGenSize (ω j) n) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_ulamHarrisGenSize n).comp (measurable_pi_apply j)
  rw [gwForestMeasure_def, show (fun ω : Fin x → List ℕ → ℕ ↦ gwForestGenSize ω n) =
      (fun z : Fin x → ℕ ↦ ∑ j : Fin x, z j) ∘ fun ω j ↦ ulamHarrisGenSize (ω j) n from rfl,
    ← Measure.map_map (measurable_of_countable _) h1,
    Measure.pi_map_pi fun _ ↦ (measurable_ulamHarrisGenSize n).aemeasurable]
  simp_rw [gwTreeMeasure_map_ulamHarrisGenSize ν n]
  rw [Measure.map_sum_pi_eq_convolutionPower, Fintype.card_fin,
    gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure]

/-- Product-absorption identity: the probability that an `x`-tree forest hits zero equals
`(gwExtinctionProb ν) ^ x`. -/
theorem gwForestMeasure_real_exists_gwForestGenSize_eq_zero (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (x : ℕ) :
    (gwForestMeasure ν x).real {ω | ∃ n : ℕ, gwForestGenSize ω n = 0} =
      (gwExtinctionProb ν) ^ x := by
  have hevent : {ω : Fin x → List ℕ → ℕ | ∃ n : ℕ, gwForestGenSize ω n = 0} =
      Set.univ.pi fun _ : Fin x ↦ {η : List ℕ → ℕ | ¬ HasInfiniteUlamHarrisRay η} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]; constructor
    · rintro ⟨n, hn⟩ j; rw [hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos, not_forall]
      rw [gwForestGenSize_def, Finset.sum_eq_zero_iff] at hn; exact ⟨n, by simp [hn j]⟩
    · intro hdead
      choose f hf using fun j ↦ (by
        have hj := hdead j; rw [hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos,
          not_forall] at hj; exact ⟨hj.choose, Nat.eq_zero_of_not_pos hj.choose_spec⟩ :
        ∃ n : ℕ, ulamHarrisGenSize (ω j) n = 0)
      exact ⟨Finset.univ.sup f, by rw [gwForestGenSize_def, Finset.sum_eq_zero_iff]; exact
        fun j hj ↦ ulamHarrisGenSize_eq_zero_of_le' (hf j) (Finset.le_sup hj)⟩
  rw [hevent, Measure.real, gwForestMeasure_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  refine congrArg (· ^ x) ?_
  rw [show {η : List ℕ → ℕ | ¬ HasInfiniteUlamHarrisRay η} = {η | HasInfiniteUlamHarrisRay η}ᶜ
      from rfl, ← Measure.real, probReal_compl_eq_one_sub measurableSet_hasInfiniteUlamHarrisRay,
    gwTreeMeasure_real_hasInfiniteUlamHarrisRay, gwSurvivalProb_def, sub_sub_cancel]

/-- If `0 < ν.real {0}`, then `0 < gwExtinctionProb ν`. -/
theorem gwExtinctionProb_pos_of_singleton_zero_pos (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) : 0 < gwExtinctionProb ν :=
  h0.trans_le ((by simp [TauCeti.Probability.pgf_zero] :
      ν.real {0} = (TauCeti.Probability.pgf id ν)^[1] 0) ▸ gwExtinctionProb_def ν ▸
    le_ciSup (⟨1, by rintro _ ⟨n, rfl⟩; exact (iterate_pgf_zero_mem_Icc ν n).2⟩ :
      BddAbove (Set.range fun n : ℕ ↦ (TauCeti.Probability.pgf id ν)^[n] 0)) 1)

/-- Exact exponential identity for the forest hitting-zero probability when `0 < ν.real {0}`. -/
theorem gwForestMeasure_real_exists_gwForestGenSize_eq_zero_eq_exp (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (h0 : 0 < ν.real {0}) (x : ℕ) :
    (gwForestMeasure ν x).real {ω | ∃ n : ℕ, gwForestGenSize ω n = 0} =
      Real.exp (-(-Real.log (gwExtinctionProb ν)) * (x : ℝ)) := by
  rw [gwForestMeasure_real_exists_gwForestGenSize_eq_zero, neg_neg, mul_comm, Real.exp_nat_mul,
    Real.exp_log (gwExtinctionProb_pos_of_singleton_zero_pos ν h0)]

/-- **Lemma 4.2 (``, forest stopping bound)**:
when `0 < ν.real {0}` and `ν` is supercritical, hitting `0` has probability `≤ exp (-lam * x)`. -/
theorem exists_gwForest_hitting_zero_le_exp (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hsup : IsSupercriticalOffspring ν) :
    ∃ lam > 0, ∀ x : ℕ, 0 < x →
      (gwForestMeasure ν x).real {ω | ∃ n : ℕ, gwForestGenSize ω n = 0} ≤
        Real.exp (-lam * (x : ℝ)) :=
  ⟨-Real.log (gwExtinctionProb ν), neg_pos.mpr (Real.log_neg
    (gwExtinctionProb_pos_of_singleton_zero_pos ν h0)
    (gwExtinctionProb_lt_one_of_isSupercriticalOffspring ν)),
    fun x _ ↦ (gwForestMeasure_real_exists_gwForestGenSize_eq_zero_eq_exp ν h0 x).le⟩

/-- Pathwise random-walk step identity for `lampertiProcess`. -/
theorem lampertiProcess_succ_eq_add_sum_sub (ξ : ℕ → ℕ) (x n : ℕ) :
    (lampertiProcess ξ x (n + 1) : ℤ) = (lampertiProcess ξ x n : ℤ) +
      ∑ r ∈ Finset.range (lampertiProcess ξ x n), ((ξ (lampertiClock ξ x n + r) : ℤ) - 1) := by
  rw [lampertiProcess_succ, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]; ring

private lemma measurable_lampertiClock_and_process (x n : ℕ) :
    Measurable (fun ξ : ℕ → ℕ ↦ lampertiClock ξ x n) ∧
      Measurable (fun ξ : ℕ → ℕ ↦ lampertiProcess ξ x n) := by
  induction n with | zero => simp [lampertiClock_zero] | succ n ih =>
    have hclk : Measurable (fun ξ : ℕ → ℕ ↦ lampertiClock ξ x (n + 1)) := by
      simp_rw [lampertiClock_succ, ← lampertiProcess_apply]; exact ih.1.add ih.2
    refine ⟨hclk, ?_⟩; simp_rw [lampertiProcess_apply, parentWalk_apply]
    exact measurable_countable_index hclk (f := fun c ξ ↦ ((x : ℤ) + ∑ r ∈ Finset.range c,
        ((ξ r : ℤ) - 1)).toNat) fun c ↦ (measurable_of_countable Int.toNat).comp
      (measurable_const.add (Finset.measurable_sum _ fun r _ ↦ ((measurable_of_countable
        (Nat.cast : ℕ → ℤ)).comp (measurable_pi_apply r)).sub measurable_const))

/-- Measurability of `fun ξ ↦ lampertiProcess ξ x n`. -/
@[fun_prop] theorem measurable_lampertiProcess (x n : ℕ) :
    Measurable (fun ξ : ℕ → ℕ ↦ lampertiProcess ξ x n) :=
  (measurable_lampertiClock_and_process x n).2

private lemma lampertiClock_process_congr {x n : ℕ} {ξ₁ ξ₂ : ℕ → ℕ}
    (h : ∀ r < lampertiClock ξ₁ x n, ξ₁ r = ξ₂ r) :
    lampertiClock ξ₂ x n = lampertiClock ξ₁ x n ∧
      lampertiProcess ξ₂ x n = lampertiProcess ξ₁ x n := by
  induction n with | zero => simp [lampertiClock_zero] | succ n ih =>
    have hle := lampertiClock_mono ξ₁ x (Nat.le_succ n)
    have hprev := ih fun r hr ↦ h r (hr.trans_le hle)
    have hwalk : parentWalk ξ₂ (lampertiClock ξ₁ x n) = parentWalk ξ₁ (lampertiClock ξ₁ x n) := by
      simp_rw [parentWalk_apply]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [h r ((Finset.mem_range.mp hr).trans_le hle)]
    refine ⟨by rw [lampertiClock_succ, lampertiClock_succ, hprev.1, hwalk], ?_⟩
    rw [lampertiProcess_succ, lampertiProcess_succ, hprev.1, hprev.2]
    exact Finset.sum_congr rfl fun r hr ↦ (h _ (by
      rw [lampertiClock_succ, ← lampertiProcess_apply]
      exact Nat.add_lt_add_left (Finset.mem_range.mp hr) _)).symm

/-- Exact law bridge from `lampertiProcess` under i.i.d. `ν` to `gwTransitionMeasure ν x n`. -/
theorem infinitePi_map_lampertiProcess (ν : Measure ℕ) [IsProbabilityMeasure ν] (x n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun ξ ↦ lampertiProcess ξ x n) =
      gwTransitionMeasure ν x n := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ k ↦ k) fun _ ↦ measurable_id
  let A (k c s : ℕ) : Set (ℕ → ℕ) := {ξ | lampertiClock ξ x k = c ∧ lampertiProcess ξ x k = s}
  have hA_meas (k c s : ℕ) : MeasurableSet (A k c s) :=
    ((measurable_lampertiClock_and_process x k).1 (measurableSet_singleton c)).inter
      ((measurable_lampertiClock_and_process x k).2 (measurableSet_singleton s))
  have hdisj_c (k s : ℕ) : Pairwise fun c₁ c₂ : ℕ ↦ Disjoint (A k c₁ s) (A k c₂ s) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2)
  have hclaim : ∀ k s : ℕ, ∑' c : ℕ, P (A k c s) = gwTransitionMeasure ν x k {s} := by
    intro k; induction k with
    | zero =>
      intro s; rw [tsum_eq_single 0 fun c hc ↦ by simp [A, hc.symm]]
      rcases eq_or_ne x s with rfl | hxs
      · simp [A, gwTransitionMeasure_zero]
      · simp [A, hxs, gwTransitionMeasure_zero, Measure.dirac_apply' _ (measurableSet_singleton s)]
    | succ k ih =>
      intro s
      have hU : (⋃ c : ℕ, A (k + 1) c s) =
          ⋃ p : ℕ × ℕ, A k p.1 p.2 ∩ {ξ | ∑ r ∈ Finset.range p.2, ξ (p.1 + r) = s} := by
        ext ξ; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, A]
        exact ⟨fun ⟨_, _, hs⟩ ↦ ⟨(lampertiClock ξ x k, lampertiProcess ξ x k), ⟨rfl, rfl⟩,
            by rwa [← lampertiProcess_succ]⟩,
          fun ⟨⟨c', s'⟩, ⟨hc', hs'⟩, hsum⟩ ↦ ⟨c' + s', by rw [lampertiClock_succ,
            ← lampertiProcess_apply, hc', hs'], by rw [lampertiProcess_succ, hc', hs', hsum]⟩⟩
      have hterm (p : ℕ × ℕ) : P (A k p.1 p.2 ∩ {ξ | ∑ r ∈ Finset.range p.2, ξ (p.1 + r) = s}) =
          P (A k p.1 p.2) * (ν.convolutionPower p.2) {s} := by
        let trunc : (↥(Set.Iio p.1) → ℕ) → (ℕ → ℕ) :=
          fun f r ↦ if hr : r < p.1 then f ⟨r, hr⟩ else 0
        have htrunc_meas : Measurable trunc := measurable_pi_iff.mpr fun r ↦ by
          dsimp only [trunc]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
        let B : Set (↥(Set.Iio p.1) → ℕ) := trunc ⁻¹' A k p.1 p.2
        have hB : A k p.1 p.2 = (fun ξ (i : ↥(Set.Iio p.1)) ↦ ξ i.1) ⁻¹' B := by
          ext ξ; simp only [Set.mem_preimage, B]
          have hg {r : ℕ} (hr : r < p.1) : trunc (fun i ↦ ξ i.1) r = ξ r := by simp [trunc, hr]
          exact ⟨fun h ↦ let hc := lampertiClock_process_congr (n := k) (x := x) fun r hr ↦
              (hg (h.1 ▸ hr)).symm; ⟨hc.1.trans h.1, hc.2.trans h.2⟩,
            fun h ↦ let hc := lampertiClock_process_congr (n := k) (x := x) fun r hr ↦ hg (h.1 ▸ hr)
            ⟨hc.1.trans h.1, hc.2.trans h.2⟩⟩
        have hind_pair : (fun ξ (i : ↥(Set.Iio p.1)) ↦ ξ i.1) ⟂ᵢ[P]
            (fun ξ ↦ ∑ r ∈ Finset.range p.2, ξ (p.1 + r)) := by
          rw [show (fun ξ : ℕ → ℕ ↦ ∑ r ∈ Finset.range p.2, ξ (p.1 + r)) = (fun (f : ↥(Set.Ici p.1)
              → ℕ) ↦ ∑ r : Fin p.2, f ⟨p.1 + r.1, Nat.le_add_right _ _⟩) ∘ fun ξ i ↦ ξ i.1 by
            ext ξ; exact (Fin.sum_univ_eq_sum_range (fun r ↦ ξ (p.1 + r)) p.2).symm]
          exact (hind.indepFun_set (Set.Iio p.1) (Set.Ici p.1) (Set.Iio_disjoint_Ici le_rfl)
            fun _ ↦ measurable_pi_apply _).comp measurable_id
            (Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_pi_apply _)
        have hsum_law : P ((fun ξ ↦ ∑ r ∈ Finset.range p.2, ξ (p.1 + r)) ⁻¹' {s}) =
            (ν.convolutionPower p.2) {s} := by
          have hl := (hind.precomp (g := fun r : Fin p.2 ↦ p.1 + r.1) fun _ _ h ↦
            Fin.ext (Nat.add_left_cancel h)).hasLaw_sum_convolutionPower fun r ↦
              ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩
          rw [Fintype.card_fin, ← show (fun ξ : ℕ → ℕ ↦ ∑ r ∈ Finset.range p.2, ξ (p.1 + r)) =
              ∑ r : Fin p.2, fun ξ : ℕ → ℕ ↦ ξ (p.1 + r.1) by
            ext ξ; simp only [Finset.sum_apply]; exact (Fin.sum_univ_eq_sum_range _ _).symm] at hl
          rw [← hl.map_eq, Measure.map_apply (Finset.measurable_sum (Finset.range p.2) fun r _ ↦
            measurable_pi_apply (p.1 + r)) (measurableSet_singleton s)]
        rw [hB, ← hsum_law]; exact hind_pair.measure_inter_preimage_eq_mul B {s}
          (htrunc_meas (hA_meas k p.1 p.2)) (measurableSet_singleton s)
      have hdisj : Pairwise fun p q : ℕ × ℕ ↦ Disjoint (A k p.1 p.2) (A k q.1 q.2) :=
        fun _ _ hpq ↦ Set.disjoint_left.mpr fun _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦
          hpq (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
      have hB_meas (p : ℕ × ℕ) :
          MeasurableSet {ξ : ℕ → ℕ | ∑ r ∈ Finset.range p.2, ξ (p.1 + r) = s} :=
        (Finset.measurable_sum (Finset.range p.2) fun r _ ↦
          measurable_pi_apply (p.1 + r)) (measurableSet_singleton s)
      rw [← measure_iUnion (hdisj_c (k + 1) s) (fun c ↦ hA_meas (k + 1) c s), hU,
        measure_iUnion (fun _ _ hpq ↦ (hdisj hpq).mono Set.inter_subset_left Set.inter_subset_left)
          fun p ↦ (hA_meas k p.1 p.2).inter (hB_meas p)]
      simp_rw [hterm]; rw [tsum_prod', tsum_comm]
      simp_rw [ENNReal.tsum_mul_right, ih, gwTransitionMeasure_succ, compoundRandomSumMeasure_apply]
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [Measure.map_apply (measurable_lampertiProcess x n) (measurableSet_singleton s),
    show (fun ξ : ℕ → ℕ ↦ lampertiProcess ξ x n) ⁻¹' {s} = ⋃ c : ℕ, A n c s by ext ξ; simp [A],
    measure_iUnion (hdisj_c n s) (fun c ↦ hA_meas n c s), hclaim n s]

/-- Exact hitting-zero probability for `lampertiProcess` under i.i.d. `ν`. -/
theorem infinitePi_real_exists_lampertiProcess_eq_zero (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (x : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real {ξ | ∃ n : ℕ, lampertiProcess ξ x n = 0} =
      (gwExtinctionProb ν) ^ x := by
  rw [← gwForestMeasure_real_exists_gwForestGenSize_eq_zero ν x, Measure.real, Measure.real,
    show {ξ : ℕ → ℕ | ∃ n : ℕ, lampertiProcess ξ x n = 0} =
      ⋃ n : ℕ, {ξ | lampertiProcess ξ x n = 0} by ext; simp,
    show {ω : Fin x → List ℕ → ℕ | ∃ n : ℕ, gwForestGenSize ω n = 0} =
      ⋃ n : ℕ, {ω | gwForestGenSize ω n = 0} by ext; simp,
    (monotone_nat_of_le_succ fun n ξ (hξ : lampertiProcess ξ x n = 0) ↦ by
      change lampertiProcess ξ x (n + 1) = 0
      rw [lampertiProcess_succ, hξ, Finset.range_zero, Finset.sum_empty]).measure_iUnion,
    (monotone_nat_of_le_succ fun n ω (hω : gwForestGenSize ω n = 0) ↦
      gwForestGenSize_eq_zero_of_le hω (Nat.le_succ n)).measure_iUnion]
  congr 2; ext n
  change (Measure.infinitePi fun _ : ℕ ↦ ν) ((fun ξ ↦ lampertiProcess ξ x n) ⁻¹' {0}) =
    (gwForestMeasure ν x) ((fun ω ↦ gwForestGenSize ω n) ⁻¹' {0})
  rw [← Measure.map_apply (measurable_lampertiProcess x n) (measurableSet_singleton 0),
    ← Measure.map_apply (measurable_gwForestGenSize x n) (measurableSet_singleton 0),
    infinitePi_map_lampertiProcess, gwForestMeasure_map_gwForestGenSize]

/-- **Lemma 4.2 (``, Lamperti hitting-zero bound)**:
when `0 < ν.real {0}` and `ν` is supercritical, hitting `0` has probability `≤ exp (-lam * x)`. -/
theorem exists_lampertiProcess_hitting_zero_le_exp (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hsup : IsSupercriticalOffspring ν) :
    ∃ lam > 0, ∀ x : ℕ, 0 < x →
      (Measure.infinitePi fun _ : ℕ ↦ ν).real {ξ | ∃ n : ℕ, lampertiProcess ξ x n = 0} ≤
        Real.exp (-lam * (x : ℝ)) := by
  obtain ⟨lam, hlam, hbd⟩ := exists_gwForest_hitting_zero_le_exp ν h0 hsup
  refine ⟨lam, hlam, fun x hx ↦ ?_⟩
  rw [infinitePi_real_exists_lampertiProcess_eq_zero,
    ← gwForestMeasure_real_exists_gwForestGenSize_eq_zero]; exact hbd x hx

/-- **Chernoff lower-tail bound for bounded i.i.d. increments `X_j = N_j - 1`**. -/
theorem exists_randomWalk_sum_le_exp (ν : Measure ℕ) [IsProbabilityMeasure ν] {B : ℕ}
    (hB : ν (Set.Ioi B) = 0) (h0 : 0 < ν.real {0}) (hsup : 1 < offspringMean ν)
    (K : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ∃ lam' ∈ Set.Ioo 0 lam, ∃ β > 0, ∀ (σ m : ℕ), 1 < m → β * Real.log (m : ℝ) ≤ (σ : ℝ) →
      (Measure.pi fun _ : Fin σ ↦ ν).real
          {ξ | ((∑ j : Fin σ, ((ξ j : ℤ) - 1) : ℤ) : ℝ) ≤ (K : ℝ) / lam * Real.log (m : ℝ)} ≤
        (m : ℝ) ^ (-(K : ℝ)) := by
  have hnu_zero {k : ℕ} (hk : k ∉ Finset.range (B + 1)) : ν {k} = 0 := measure_mono_null
    (Set.singleton_subset_iff.mpr (Set.mem_Ioi.mpr (Nat.not_lt.mp (Finset.mem_range.not.mp hk)))) hB
  let P : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range (B + 1), ν.real {k} * s ^ k
  have hP_pgf (s : ℝ) (hs : |s| ≤ 1) : P s = TauCeti.Probability.pgf id ν s :=
    (tsum_eq_sum (f := fun k : ℕ ↦ ν.real {k} * s ^ k) fun k hk ↦ by
      rw [Measure.real_def, hnu_zero hk, ENNReal.toReal_zero, zero_mul]).symm.trans
      (TauCeti.Probability.pgf_eq_tsum ν hs).symm
  have hev : ∀ᶠ s in 𝓝[≠] (1 : ℝ), 0 < (P s - s) / (s - 1) := by
    have hPd : HasDerivAt P (offspringMean ν) 1 := by
      have hmean : ∑ k ∈ Finset.range (B + 1), ν.real {k} * (k : ℝ) = offspringMean ν := by
        rw [offspringMean_def, integral_countable (integrable_natCast_of_Ioi_eq_zero hB _)]
        simp_rw [smul_eq_mul]
        exact (tsum_eq_sum fun k hk ↦ by simp [Measure.real, hnu_zero hk]).symm
      rw [← hmean]; simpa using HasDerivAt.fun_sum (u := Finset.range (B + 1)) fun k _ ↦
        (hasDerivAt_pow k 1).const_mul (ν.real {k})
    have hP1 : P 1 = 1 := by rw [hP_pgf 1 (by norm_num), TauCeti.Probability.pgf_one, probReal_univ]
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp (hPd.sub (hasDerivAt_id 1))).eventually
      (lt_mem_nhds (sub_pos.mpr hsup))] with s hs
    simpa [slope, hP1, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev; obtain ⟨ε, _, hball⟩ := hev
  let t₀ := Real.exp (-lam); let s := max ((1 + t₀) / 2) (1 - ε / 2)
  have ht₀_pos : 0 < t₀ := Real.exp_pos (-lam)
  have ht₀_lt : t₀ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have hs_gt : t₀ < s := lt_max_of_lt_left (by linarith)
  have hs_pos : 0 < s := ht₀_pos.trans hs_gt
  have hs_lt : s < 1 := max_lt (by linarith) (by linarith)
  have hPs_lt : P s < s := by
    have h1 := hball (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_right ((1 + t₀) / 2) (1 - ε / 2)]) hs_lt.ne
    by_contra! hge
    linarith [div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_neg.mpr hs_lt).le]
  have hPs_pos : 0 < P s := h0.trans_le (by
    simpa [P] using Finset.single_le_sum (f := fun k : ℕ ↦ ν.real {k} * s ^ k)
      (fun k _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs_pos.le k))
      (Finset.mem_range.mpr (Nat.succ_pos B)))
  let lam' := -Real.log s; let r := P s / s
  have hlam'_pos : 0 < lam' := neg_pos.mpr (Real.log_neg hs_pos hs_lt)
  have hlam'_lt : lam' < lam := neg_lt.mpr <| (Real.log_exp (-lam)) ▸ Real.log_lt_log ht₀_pos hs_gt
  have hr_pos : 0 < r := div_pos hPs_pos hs_pos
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos ((div_lt_one hs_pos).mpr hPs_lt)
  let β := ((K : ℝ) * (lam' / lam + 1) + 1) / (-Real.log r)
  refine ⟨lam', ⟨hlam'_pos, hlam'_lt⟩, β, div_pos (by positivity) (neg_pos.mpr hlogr_neg),
    fun σ m hm hσ ↦ ?_⟩
  let Pσ := Measure.pi fun _ : Fin σ ↦ ν
  let f : ℕ → ℝ := fun k ↦ Real.exp (-lam' * ((k : ℝ) - 1))
  have hf_int : ∫ k : ℕ, f k ∂ν = r := by
    simp_rw [show ∀ k : ℕ, f k = s ^ k * s⁻¹ from fun k ↦ by
      dsimp only [f, lam']; rw [show -(-Real.log s) * ((k : ℝ) - 1) = (k : ℝ) * Real.log s -
        Real.log s by ring, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hs_pos, div_eq_mul_inv]]
    rw [integral_mul_const]; change (∫ k : ℕ, s ^ (id k) ∂ν) * s⁻¹ = r
    rw [← TauCeti.Probability.pgf_def id ν s, ← hP_pgf s (abs_le.mpr ⟨by linarith, hs_lt.le⟩)]
    dsimp only [r]; rw [div_eq_mul_inv]
  let Y : (Fin σ → ℕ) → ℝ := fun ξ ↦ ∏ j : Fin σ, f (ξ j)
  have hY_eq (ξ : Fin σ → ℕ) :
      Y ξ = Real.exp (-lam' * ((∑ j : Fin σ, ((ξ j : ℤ) - 1) : ℤ) : ℝ)) := by
    dsimp only [Y, f]; rw [← Real.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]
  have hY_int : Integrable Y Pσ := (integrable_const ((Real.exp lam') ^ σ)).mono'
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_of_countable f).comp (measurable_pi_apply j)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ show f (ξ j) ≤
        Real.exp lam' from Real.exp_le_exp.mpr (by
          nlinarith [hlam'_pos, Nat.cast_nonneg (α := ℝ) (ξ j)])).trans_eq (by simp))
  let th := Real.exp (-lam' * ((K : ℝ) / lam * Real.log (m : ℝ)))
  have hexp_le : lam' * (K : ℝ) / lam * Real.log (m : ℝ) + (σ : ℝ) * Real.log r ≤
      -(K : ℝ) * Real.log (m : ℝ) := by
    have hmul' : (σ : ℝ) * Real.log r ≤ -((K : ℝ) * (lam' / lam + 1) + 1) * Real.log (m : ℝ) :=
      (mul_le_mul_of_nonpos_right hσ hlogr_neg.le).trans_eq
        (by dsimp only [β]; field_simp [hlogr_neg.ne])
    linarith [hmul', Real.log_pos (by exact_mod_cast hm : (1 : ℝ) < (m : ℝ)),
      show lam' * (K : ℝ) / lam * Real.log (m : ℝ) + -((K : ℝ) * (lam' / lam + 1) + 1) *
        Real.log (m : ℝ) = -(K : ℝ) * Real.log (m : ℝ) - Real.log (m : ℝ) by ring]
  refine ((measureReal_mono (show {ξ : Fin σ → ℕ | ((∑ j : Fin σ, ((ξ j : ℤ) - 1) : ℤ) : ℝ) ≤
      (K : ℝ) / lam * Real.log (m : ℝ)} ⊆ {ξ | th ≤ Y ξ} from fun ξ hξ ↦ by
    rw [Set.mem_ofPred_eq, hY_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hξ (neg_nonpos.mpr hlam'_pos.le)))
    (measure_ne_top Pσ _)).trans ((le_div_iff₀' (Real.exp_pos _)).mpr
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hY_int th))).trans ?_
  rw [show ∫ ξ, Y ξ ∂Pσ = r ^ σ by
      dsimp only [Y, Pσ]; rw [integral_fintype_prod_eq_prod (fun _ : Fin σ ↦ f)]; simp [hf_int],
    show r ^ σ / th = Real.exp (lam' * (K : ℝ) / lam * Real.log (m : ℝ) + (σ : ℝ) * Real.log r)
      by dsimp only [th]; rw [div_eq_mul_inv, ← Real.exp_neg]; nth_rw 1 [← Real.exp_log hr_pos]
         rw [← Real.exp_nat_mul (Real.log r) σ, ← Real.exp_add]; congr 1; ring]
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq
    (by rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < m), mul_comm])

/-! ### 2. Erratum #5: Counterexample to Proposition 4.5 -/

private lemma ulamHarrisAlive_replicate {ω : List ℕ → ℕ} (h1 : ∀ u : List ℕ, 1 ≤ ω u) (m : ℕ) :
    ulamHarrisAlive ω (List.replicate m 0) = true := by
  induction m with | zero => exact ulamHarrisAlive_nil ω | succ m ih =>
    rw [List.replicate_succ', ulamHarrisAlive_snoc, ih, Bool.true_and, decide_eq_true_eq]
    exact h1 _

private lemma ulamHarrisGenFinset_eq_singleton_replicate {ω : List ℕ → ℕ} {k : ℕ}
    (h1 : ∀ r < k, ω (List.replicate r 0) = 1) :
    ulamHarrisGenFinset ω k = {List.replicate k 0} := by
  induction k with | zero => simp [ulamHarrisGenFinset_zero] | succ k ih =>
    rw [ulamHarrisGenFinset_succ, ih fun r hr ↦ h1 r (Nat.lt_succ_of_lt hr),
      Finset.singleton_biUnion, h1 k (Nat.lt_succ_self k), Finset.range_one,
      Finset.image_singleton, List.replicate_succ']

/-- **Erratum #5 (Proposition 4.5 counterexample)**: for
`ν = binaryOffspringMeasure 0 (1 - 1 / 1000) (1 / 1000)`, `M_n = n`, `τ = 1 / 2`, and `L = 2`,
the tree survives and diverges a.s., yet `P(p(n) ≤ 2 √n) < 1 - 2 exp(-2 √n)` eventually. -/
theorem exists_prop_exp_growth_gw_counterexample :
    ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧ ν (Set.Ioi 2) = 0 ∧ 1 < offspringMean ν ∧
      (gwTreeMeasure ν).real {ω | ∀ n : ℕ, 1 ≤ ulamHarrisGenSize ω n} = 1 ∧
      (gwTreeMeasure ν).real {ω | ∀ M : ℕ, ∃ l : ℕ, M ≤ ulamHarrisGenSize ω l} = 1 ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (gwTreeMeasure ν).real {ω | ((sInf {p : ℕ | n ≤ ulamHarrisGenSize ω p} : ℕ) : ℝ) ≤
            2 * (n : ℝ) ^ (1 / 2 : ℝ)} <
          1 - 2 * Real.exp (-2 * (2 - 1) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
  let p₁ : ℝ := 1 - 1 / 1000; let p₂ : ℝ := 1 / 1000; let ν := binaryOffspringMeasure 0 p₁ p₂
  have hp₁ : 0 ≤ p₁ := (by norm_num [p₁])
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_binaryOffspringMeasure le_rfl hp₁ (by norm_num [p₂]) (by norm_num [p₁, p₂])
  have hB : ν (Set.Ioi 2) = 0 := (by simp [ν, binaryOffspringMeasure_apply])
  have hsup : 1 < offspringMean ν :=
    (by rw [offspringMean_binaryOffspringMeasure le_rfl hp₁ (by norm_num [p₂])]; norm_num [p₁, p₂])
  let P := gwTreeMeasure ν
  have hrep (u : List ℕ) (c : ℕ) : P ((fun ω : List ℕ → ℕ ↦ ω u) ⁻¹' {c}) = ν {c} := by
    rw [← Measure.map_apply (measurable_pi_apply u) (measurableSet_singleton c),
      gwTreeMeasure_map_eval]
  have hind_rep : iIndepFun (fun (r : ℕ) (ω : List ℕ → ℕ) ↦ ω (List.replicate r 0)) P :=
    (iIndepFun_eval_gwTreeMeasure ν).precomp fun a b h ↦ by simpa using congrArg List.length h
  let A : Set (List ℕ → ℕ) := {ω | ∀ u : List ℕ, 1 ≤ ω u}
  have hA_compl : P Aᶜ = 0 := by
    rw [show Aᶜ = ⋃ u : List ℕ, (fun ω : List ℕ → ℕ ↦ ω u) ⁻¹' {0} by ext ω; simp [A]]
    exact measure_iUnion_null fun u ↦ by rw [hrep u 0]; simp [ν, binaryOffspringMeasure_apply]
  have hone {S : Set (List ℕ → ℕ)} (hm : MeasurableSet S) (hc : P Sᶜ = 0) : P.real S = 1 :=
    (eq_sub_of_add_eq (probReal_add_probReal_compl (μ := P) hm)).trans (by simp [Measure.real, hc])
  have halive_all : P.real {ω | ∀ n : ℕ, 1 ≤ ulamHarrisGenSize ω n} = 1 := hone
    (by rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun n ↦ (measurable_ulamHarrisGenSize n) measurableSet_Ici)
    (measure_mono_null (Set.compl_subset_compl.mpr fun ω hω n ↦ by
      rw [ulamHarrisGenSize_apply]; exact Finset.card_pos.mpr
        ⟨List.replicate n 0, mem_ulamHarrisGenFinset.mpr ⟨by simp, ulamHarrisAlive_replicate hω n⟩⟩)
      hA_compl)
  let E_inf : Set (List ℕ → ℕ) := {ω | ∀ N : ℕ, ∃ r ≥ N, ω (List.replicate r 0) = 2}
  have hE_inf_compl : P E_infᶜ = 0 := by
    rw [show E_infᶜ = ⋃ N : ℕ, ⋂ r ≥ N, (fun ω : List ℕ → ℕ ↦ ω (List.replicate r 0)) ⁻¹' {2}ᶜ
      by ext; simp [E_inf]]
    refine measure_iUnion_null fun N ↦ le_antisymm ?_ bot_le
    have h1 (r : ℕ) : P ((fun ω : List ℕ → ℕ ↦ ω (List.replicate r 0)) ⁻¹' {2}ᶜ) =
        1 - ENNReal.ofReal p₂ := by
      rw [Set.preimage_compl, measure_compl ((measurable_pi_apply _) (measurableSet_singleton 2))
        (measure_ne_top P _), measure_univ, hrep _ 2]; simp [ν, binaryOffspringMeasure_apply]
    have htail (K : ℕ) : P (⋂ r ∈ Finset.Ico N (N + K),
        (fun ω : List ℕ → ℕ ↦ ω (List.replicate r 0)) ⁻¹' {2}ᶜ) = (1 - ENNReal.ofReal p₂) ^ K := by
      rw [hind_rep.meas_biInter fun _ _ ↦ ⟨{2}ᶜ, (measurableSet_singleton 2).compl, rfl⟩]
      simp_rw [h1, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
    exact ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_iff.mpr (ENNReal.sub_lt_self
      ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num [p₂])).ne'))
      (Eventually.of_forall fun K ↦ (measure_mono fun ω hω ↦ by
        simp only [Set.mem_iInter, Finset.mem_Ico] at hω ⊢; exact fun r hr ↦ hω r hr.1).trans_eq
        (htail K))
  have hdiv_compl : P {ω : List ℕ → ℕ | ∀ M : ℕ, ∃ l : ℕ, M ≤ ulamHarrisGenSize ω l}ᶜ = 0 := by
    refine measure_mono_null (Set.compl_subset_compl.mpr (show A ∩ E_inf ⊆
        {ω | ∀ M : ℕ, ∃ l : ℕ, M ≤ ulamHarrisGenSize ω l} from fun ω ⟨hωA, hωE⟩ M ↦ by
      have hmono : Monotone (ulamHarrisGenSize ω) := monotone_nat_of_le_succ fun k ↦ by
        rw [ulamHarrisGenSize_succ_eq_sum, ulamHarrisGenSize_apply]
        simpa using Finset.sum_le_sum (s := ulamHarrisGenFinset ω k) fun u _ ↦ hωA u
      induction M with | zero => exact ⟨0, Nat.zero_le _⟩ | succ M ih =>
        rcases ih with ⟨l, hl⟩; rcases hωE l with ⟨r, hr, hr2⟩
        have hu : List.replicate r 0 ∈ ulamHarrisGenFinset ω r :=
          mem_ulamHarrisGenFinset.mpr ⟨by simp, ulamHarrisAlive_replicate hωA r⟩
        have hsum := Finset.sum_le_sum
          (s := (ulamHarrisGenFinset ω r).erase (List.replicate r 0)) fun u _ ↦ hωA u
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu] at hsum
        refine ⟨r + 1, ?_⟩
        rw [ulamHarrisGenSize_succ_eq_sum, ← Finset.add_sum_erase _ _ hu, hr2]
        have hle := hmono hr; simp_rw [ulamHarrisGenSize_apply] at hle hl
        have hpos := Finset.card_pos.mpr ⟨_, hu⟩; omega))
      (by rw [Set.compl_inter]; exact measure_union_null hA_compl hE_inf_compl)
  have hdiv_all : P.real {ω | ∀ M : ℕ, ∃ l : ℕ, M ≤ ulamHarrisGenSize ω l} = 1 := hone
    (by rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun M ↦ by
          rw [Set.ofPred_exists]; exact MeasurableSet.iUnion fun l ↦
            (measurable_ulamHarrisGenSize l) measurableSet_Ici) hdiv_compl
  refine ⟨ν, hprob, hB, hsup, halive_all, hdiv_all, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simp only [← Real.sqrt_eq_rpow]
  let k := Nat.floor (2 * Real.sqrt (n : ℝ))
  let S_n : Set (List ℕ → ℕ) := {ω | ∃ l : ℕ, n ≤ ulamHarrisGenSize ω l}
  let E_k : Set (List ℕ → ℕ) :=
    ⋂ r ∈ Finset.range (k + 1), (fun ω : List ℕ → ℕ ↦ ω (List.replicate r 0)) ⁻¹' {1}
  have hS_n_compl : P S_nᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
    (show {ω | ∀ M, ∃ l, M ≤ ulamHarrisGenSize ω l} ⊆ S_n from fun _ hω ↦ hω n)) hdiv_compl
  have hsub_hit : {ω : List ℕ → ℕ | ((sInf {p : ℕ | n ≤ ulamHarrisGenSize ω p} : ℕ) : ℝ) ≤
      2 * Real.sqrt (n : ℝ)} ⊆ S_nᶜ ∪ E_kᶜ := fun ω hω ↦ by
    by_cases hS : ω ∈ S_n
    · right; intro hEk
      have hge : k + 1 ≤ sInf {p : ℕ | n ≤ ulamHarrisGenSize ω p} := by
        by_contra! h1
        have hm := Nat.sInf_mem (show {p : ℕ | n ≤ ulamHarrisGenSize ω p}.Nonempty from hS)
        rw [Set.mem_ofPred_eq, ulamHarrisGenSize_apply, ulamHarrisGenFinset_eq_singleton_replicate
          (fun j hj ↦ Set.mem_iInter₂.mp hEk j (Finset.mem_range.mpr (by omega))),
          Finset.card_singleton] at hm; omega
      linarith [Set.mem_ofPred_eq.mp hω, (Nat.cast_le (α := ℝ)).mpr hge,
        (by push_cast; exact Nat.lt_floor_add_one _ : 2 * Real.sqrt (n : ℝ) < ((k + 1 : ℕ) : ℝ))]
    · exact Or.inl hS
  have hEk_meas : MeasurableSet E_k := MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet
    fun _ _ ↦ (measurable_pi_apply _) (measurableSet_singleton 1)
  have hEk_prob : P.real E_k = p₁ ^ (k + 1) := by
    rw [Measure.real, hind_rep.meas_biInter fun _ _ ↦ ⟨{1}, measurableSet_singleton 1, rfl⟩]
    simp [fun r ↦ hrep (List.replicate r 0) 1, ν, binaryOffspringMeasure_apply,
      ENNReal.toReal_ofReal hp₁]
  have hupper : P.real {ω | ((sInf {p : ℕ | n ≤ ulamHarrisGenSize ω p} : ℕ) : ℝ) ≤
      2 * Real.sqrt (n : ℝ)} ≤ 1 - p₁ ^ (k + 1) :=
    (measureReal_mono hsub_hit (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans (by
      rw [Measure.real_def P S_nᶜ, hS_n_compl, ENNReal.toReal_zero, zero_add,
        probReal_compl_eq_one_sub hEk_meas, hEk_prob]))
  have hpow_ge : Real.exp (-(k + 1 : ℝ) / 500) ≤ p₁ ^ (k + 1) := by
    have hp1_ge : Real.exp (-1 / 500) ≤ p₁ := by
      rw [neg_div, Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num [p₁]) (by
        linarith [Real.add_one_le_exp (1 / 500), show (p₁ : ℝ)⁻¹ ≤ 1 + 1 / 500 by norm_num [p₁]])
    exact (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring :
      Real.exp (-(k + 1 : ℝ) / 500) = (Real.exp (-1 / 500)) ^ (k + 1)) ▸
      pow_le_pow_left₀ (Real.exp_pos _).le hp1_ge (k + 1)
  have hmul : 2 * Real.exp (-2 * Real.sqrt (n : ℝ)) < Real.exp (-(k + 1 : ℝ) / 500) :=
    (mul_lt_mul_of_pos_right ((by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1).trans
      (Real.exp_lt_exp.mpr (by
        have : (1 : ℝ) < Real.sqrt (n : ℝ) := by
          rw [Real.lt_sqrt (by norm_num), one_pow]; exact_mod_cast (by omega : 1 < n)
        linarith [Nat.floor_le (a := 2 * Real.sqrt (n : ℝ)) (by positivity)] :
        (1 : ℝ) < 2 * Real.sqrt (n : ℝ) - (k + 1 : ℝ) / 500)))
      (Real.exp_pos (-2 * Real.sqrt (n : ℝ)))).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  rw [show (-2 : ℝ) * (2 - 1) * Real.sqrt (n : ℝ) = -2 * Real.sqrt (n : ℝ) by ring]
  exact hupper.trans_lt (by linarith [hmul.trans_le hpow_ge])

/-! ### 3. Critical-Thinned Law, Second Moment `O(n n^{-d/2})`, and Spatial Lower Bound -/

/-- Critical-thinned offspring law obtained from a supercritical law `ν` by scaling by
`1 / offspringMean ν` and placing remaining mass at `0`. -/
noncomputable def criticalThinnedLaw (ν : Measure ℕ) : Measure ℕ :=
  ENNReal.ofReal (1 / offspringMean ν) • ν +
    ENNReal.ofReal (1 - 1 / offspringMean ν) • Measure.dirac 0
theorem criticalThinnedLaw_def (ν : Measure ℕ) :
    criticalThinnedLaw ν = ENNReal.ofReal (1 / offspringMean ν) • ν +
      ENNReal.ofReal (1 - 1 / offspringMean ν) • Measure.dirac 0 := by rfl
@[simp, grind =]
theorem criticalThinnedLaw_apply (ν : Measure ℕ) (A : Set ℕ) :
    criticalThinnedLaw ν A = ENNReal.ofReal (1 / offspringMean ν) * ν A +
      ENNReal.ofReal (1 - 1 / offspringMean ν) * A.indicator 1 0 := by
  simp [criticalThinnedLaw_def]

/-- Probability measure instance for `criticalThinnedLaw ν` when `1 ≤ offspringMean ν`. -/
theorem isProbabilityMeasure_criticalThinnedLaw (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : 1 ≤ offspringMean ν) : IsProbabilityMeasure (criticalThinnedLaw ν) where
  measure_univ := by
    rw [criticalThinnedLaw_apply, measure_univ, mul_one, Set.indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr (div_le_one_of_le₀ hmean (by linarith))),
      add_sub_cancel, ENNReal.ofReal_one]

/-- Boundedness preservation: `criticalThinnedLaw ν` remains supported on `[0, B]`. -/
theorem criticalThinnedLaw_Ioi_eq_zero (ν : Measure ℕ) {B : ℕ} (hB : ν (Set.Ioi B) = 0) :
    criticalThinnedLaw ν (Set.Ioi B) = 0 := by
  rw [criticalThinnedLaw_apply, hB, mul_zero, zero_add,
    Set.indicator_of_notMem (by simp : (0 : ℕ) ∉ Set.Ioi B), mul_zero]

/-- Exact criticality: for bounded `ν` with `1 ≤ offspringMean ν`,
`offspringMean (criticalThinnedLaw ν) = 1`. -/
theorem criticalThinnedLaw_offspringMean_eq_one (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) (hmean : 1 ≤ offspringMean ν) :
    offspringMean (criticalThinnedLaw ν) = 1 := by
  have hpos : 0 < offspringMean ν := by linarith
  rw [offspringMean_def, criticalThinnedLaw_def, integral_add_measure
    ((integrable_natCast_of_Ioi_eq_zero hB _).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / offspringMean ν),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_one_of_le₀ hmean hpos.le)), integral_dirac,
    Nat.cast_zero, smul_eq_mul, mul_zero, add_zero]
  rw [← offspringMean_def, one_div_mul_cancel hpos.ne']

private lemma integrable_lazyStep_of_le_one {d : ℕ} (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (μ : Measure (Fin d → ℤ)) [IsProbabilityMeasure μ] :
    Integrable f μ := (integrable_const (1 : ℝ)).mono'
  (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (hf x).1]; exact (hf x).2)

private lemma lazyLatticePositionMeasure_real_add_singleton' {d : ℕ} (a b : ℕ) (v : Fin d → ℤ) :
    (lazyLatticePositionMeasure d (a + b)).real {v} =
      ∫ x, (lazyLatticePositionMeasure d b).real {v - x} ∂lazyLatticePositionMeasure d a := by
  rw [← integral_indicator_one (measurableSet_singleton v), integral_lazyLatticePositionMeasure_add
    a b (({v} : Set (Fin d → ℤ)).indicator 1) (C := 1) fun x ↦ by
      rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    rw [show (fun y ↦ ({v} : Set (Fin d → ℤ)).indicator 1 (x + y)) = ({v - x} : Set _).indicator 1
        by ext y; simp [Set.indicator_apply, eq_sub_iff_add_eq'],
      integral_indicator_one (measurableSet_singleton (v - x))])

private lemma integral_sq_lazyBranchingCount_eq_sum_crit {d : ℕ} (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {B : ℕ} (hB : ν (Set.Ioi B) = 0)
    (hmean : offspringMean ν = 1) (n : ℕ) (v : Fin d → ℤ) :
    ∫ s, (lazyBranchingCount d n v s : ℝ) ^ 2 ∂lazyBranchingMeasure d ν =
      (lazyLatticePositionMeasure d n).real {v} + (∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂ν) *
        ∑ s ∈ Finset.range n, ∫ x, ((lazyLatticePositionMeasure d (s + 1)).real {v - x}) ^ 2
          ∂lazyLatticePositionMeasure d (n - 1 - s) := by
  let Q := lazyLatticePositionMeasure d; let ν₂ := ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂ν
  let M : ℕ → (Fin d → ℤ) → ℝ := fun m w ↦ (Q m).real {w}
  induction n generalizing v with
  | zero =>
    simp_rw [lazyBranchingCount_zero]
    rw [integral_const, probReal_univ, one_smul, Finset.range_zero, Finset.sum_empty, mul_zero,
      add_zero, lazyLatticePositionMeasure_zero_steps, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton v)]; split_ifs with h <;> simp [h]
  | succ n ih =>
    rw [integral_sq_lazyBranchingCount_succ ν hB n v, hmean, one_mul, one_pow, one_mul]
    simp_rw [ih]
    have hint1 : Integrable (fun x ↦ M n (v - x)) (lazyLatticeStepMeasure d) :=
      integrable_lazyStep_of_le_one _ (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) _
    have hint_s (s : ℕ) : Integrable (fun x ↦ ∫ y, (M (s + 1) (v - x - y)) ^ 2 ∂Q (n - 1 - s))
        (lazyLatticeStepMeasure d) := integrable_lazyStep_of_le_one _ (fun x ↦
      ⟨integral_nonneg fun _ ↦ sq_nonneg _, integral_sq_lazyLatticePositionMeasure_le_one _⟩) _
    rw [integral_add hint1 ((integrable_finsetSum _ fun s _ ↦ hint_s s).const_mul ν₂),
      ← lazyLatticePositionMeasure_real_succ_singleton n v, integral_const_mul,
      integral_finsetSum _ fun s _ ↦ hint_s s, add_assoc]
    congr 1; rw [Finset.sum_range_succ, mul_add]; congr 1
    · refine congrArg (ν₂ * ·) (Finset.sum_congr rfl fun s hs ↦ ?_)
      have hs_lt : s < n := Finset.mem_range.mp hs; dsimp only [Q]
      rw [show (n + 1) - 1 - s = 1 + (n - 1 - s) by omega, ← lazyLatticePositionMeasure_one_step d,
        integral_lazyLatticePositionMeasure_add 1 (n - 1 - s) (fun z ↦ (M (s + 1) (v - z)) ^ 2)
          (C := 1) fun z ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_one₀ measureReal_nonneg measureReal_le_one]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [sub_sub]))
    · rw [show (n + 1) - 1 - n = 0 by omega, lazyLatticePositionMeasure_zero_steps,
        integral_dirac, sub_zero]

/-- **Critical second-moment bound `O(n n^{-d/2})`**: uniform bound on the second moment of
`lazyBranchingCount d n v` under `criticalThinnedLaw ν`. -/
theorem exists_critical_integral_sq_lazyBranchingCount_le {d : ℕ} (hd : 1 ≤ d)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {B : ℕ} (hB : ν (Set.Ioi B) = 0)
    (hsup : 1 < offspringMean ν) :
    ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ v : Fin d → ℤ,
      ∫ s, (lazyBranchingCount d n v s : ℝ) ^ 2 ∂lazyBranchingMeasure d (criticalThinnedLaw ν) ≤
        C₂ * (n : ℝ) * (n : ℝ) ^ (-(d : ℝ) / 2) := by
  let μ' := criticalThinnedLaw ν
  have _ : IsProbabilityMeasure μ' := isProbabilityMeasure_criticalThinnedLaw ν hsup.le
  let ν₂ : ℝ := ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂μ'
  have hν₂_nn : 0 ≤ ν₂ := integral_nonneg fun k ↦ by
    cases k with | zero => simp | succ m => push_cast; simp only [add_sub_cancel_right]; positivity
  obtain ⟨C_sup, hCsup_pos, hsup_bd⟩ := exists_lazyLatticePositionMeasure_real_le hd
  let Q := lazyLatticePositionMeasure d
  refine ⟨(1 + ν₂) * C_sup, by positivity, 1, fun n hn v ↦ ?_⟩
  have hterm_le {s : ℕ} (hs : s < n) :
      ∫ x, ((Q (s + 1)).real {v - x}) ^ 2 ∂Q (n - 1 - s) ≤ C_sup * (n : ℝ) ^ (-(d : ℝ) / 2) :=
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_lazyStep_of_le_one _ (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) _)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [sq]; exact mul_le_of_le_one_left measureReal_nonneg measureReal_le_one)).trans
      ((by simpa [show n - 1 - s + (s + 1) = n by omega] using
        (lazyLatticePositionMeasure_real_add_singleton' (n - 1 - s) (s + 1) v).symm :
        ∫ x, (Q (s + 1)).real {v - x} ∂Q (n - 1 - s) = (Q n).real {v}).symm ▸ hsup_bd n hn v)
  rw [integral_sq_lazyBranchingCount_eq_sum_crit μ' (criticalThinnedLaw_Ioi_eq_zero ν hB)
    (criticalThinnedLaw_offspringMean_eq_one ν hB hsup.le) n v]
  have hQ_le : (Q n).real {v} ≤ C_sup * (n : ℝ) * (n : ℝ) ^ (-(d : ℝ) / 2) := by
    rw [mul_right_comm]; exact (hsup_bd n hn v).trans
      (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hn))
  have hsum_le : ∑ s ∈ Finset.range n, ∫ x, ((Q (s + 1)).real {v - x}) ^ 2 ∂Q (n - 1 - s) ≤
      (n : ℝ) * (C_sup * (n : ℝ) ^ (-(d : ℝ) / 2)) :=
    (Finset.sum_le_sum fun s hs ↦ hterm_le (Finset.mem_range.mp hs)).trans_eq (by simp)
  exact (add_le_add hQ_le (mul_le_mul_of_nonneg_left hsum_le hν₂_nn)).trans_eq (by ring)

/-- **Cauchy–Schwarz critical spatial lower bound**: under `criticalThinnedLaw ν`, hitting `v`
with `‖v‖_1 ≤ √n` at generation `n` has probability at least `c_lb * n ^ (-d / 2 - 1)`. -/
theorem exists_critical_lazyBranchingCount_pos_lower {d : ℕ} (hd : 1 ≤ d)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {B : ℕ} (hB : ν (Set.Ioi B) = 0)
    (hsup : 1 < offspringMean ν) :
    ∃ c_lb > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ v : Fin d → ℤ,
      ((∑ j : Fin d, (v j).natAbs : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) →
        c_lb * (n : ℝ) ^ (-(d : ℝ) / 2 - 1) ≤
          (lazyBranchingMeasure d (criticalThinnedLaw ν)).real
            {s | 1 ≤ lazyBranchingCount d n v s} := by
  let μ' := criticalThinnedLaw ν
  have _ : IsProbabilityMeasure μ' := isProbabilityMeasure_criticalThinnedLaw ν hsup.le
  have hB' : μ' (Set.Ioi B) = 0 := criticalThinnedLaw_Ioi_eq_zero ν hB
  obtain ⟨c, _, hc_pos, _, hdiag⟩ := exists_lazyLatticeWalk_diag_bounds hd
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := exists_lazyLatticeWalk_ball_lower hd
  obtain ⟨C₂, hC₂_pos, N_sq, hsq_bd⟩ :=
    exists_critical_integral_sq_lazyBranchingCount_le hd ν hB hsup
  rw [Filter.eventually_atTop] at hdiag hball; obtain ⟨N₁, hN₁⟩ := hdiag; obtain ⟨N₂, hN₂⟩ := hball
  let c_low := δ₀ * c
  refine ⟨c_low ^ 2 / C₂, by positivity, max N_sq (max N₁ (max N₂ 1)), fun n hn v hv ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P := lazyBranchingMeasure d μ'
  let Z : LazyBranchingSample d → ℝ := fun s ↦ (lazyBranchingCount d n v s : ℝ)
  let E : Set (LazyBranchingSample d) := {s | 1 ≤ lazyBranchingCount d n v s}
  have hE_meas : MeasurableSet E := (measurable_lazyBranchingCount d n v) measurableSet_Ici
  have hZ_mem : MemLp Z 2 P := memLp_two_lazyBranchingCount μ' hB' n v
  have hZ_int : Integrable Z P := hZ_mem.integrable one_le_two
  have hlow : c_low * (n : ℝ) ^ (-(d : ℝ) / 2) ≤ ∫ s, Z s ∂P := by
    rw [integral_lazyBranchingCount μ' hB' n v,
      criticalThinnedLaw_offspringMean_eq_one ν hB hsup.le, one_pow, one_mul]
    exact (mul_le_mul_of_nonneg_left (hN₁ n (by omega)).1 hδ₀_pos.le).trans'
      (by dsimp [c_low]; ring_nf; rfl) |>.trans (hN₂ n (by omega) v hv)
  have hp_pos : 0 < P.real E := lt_of_not_ge fun hp0 ↦ by
    have hae0 : Z =ᵐ[P] 0 := ae_iff.mpr (measure_mono_null (fun s hs ↦ by
      by_contra h; exact hs (by simp [Z, Nat.lt_one_iff.mp (not_le.mp h)]))
      ((measureReal_eq_zero_iff (measure_ne_top P E)).mp (le_antisymm hp0 measureReal_nonneg)))
    linarith [show ∫ s, Z s ∂P = 0 by rw [integral_congr_ae hae0]; exact integral_zero _ _,
      lt_of_lt_of_le (by positivity) hlow]
  have hCS : (∫ s, Z s ∂P) ^ 2 ≤ (∫ s, Z s ^ 2 ∂P) * P.real E := by
    let t := (∫ s, Z s ∂P) / P.real E
    have hpt (s : LazyBranchingSample d) :
        (0 : ℝ) ≤ Z s ^ 2 - 2 * t * Z s + t ^ 2 * E.indicator 1 s := by
      by_cases hs : s ∈ E
      · simp only [Set.indicator_of_mem hs, Pi.one_apply, mul_one]; nlinarith [sq_nonneg (Z s - t)]
      · simp [hs, show Z s = 0 by simp [Z, Nat.lt_one_iff.mp (not_le.mp hs)]]
    have hnn : 0 ≤ ∫ s, Z s ^ 2 - 2 * t * Z s + t ^ 2 * E.indicator 1 s ∂P := integral_nonneg hpt
    rw [integral_add (f := fun s ↦ Z s ^ 2 - 2 * t * Z s) (g := fun s ↦ t ^ 2 * E.indicator 1 s)
        (hZ_mem.integrable_sq.sub (hZ_int.const_mul (2 * t)))
        (((integrable_const (1 : ℝ)).indicator hE_meas).const_mul (t ^ 2)),
      integral_sub hZ_mem.integrable_sq (hZ_int.const_mul (2 * t)), integral_const_mul,
      integral_const_mul, integral_indicator_one hE_meas, sub_add,
      show 2 * t * ∫ s, Z s ∂P - t ^ 2 * P.real E = (∫ s, Z s ∂P) ^ 2 / P.real E by
        dsimp [t]; field_simp [hp_pos.ne']; ring, sub_nonneg] at hnn
    exact (div_le_iff₀ hp_pos).mp hnn
  refine le_of_mul_le_mul_left ((pow_le_pow_left₀ (by positivity) hlow 2).trans
    (hCS.trans (mul_le_mul_of_nonneg_right (hsq_bd n (by omega) v) measureReal_nonneg))
    |>.trans_eq' (by
      rw [show (C₂ * (n : ℝ) * (n : ℝ) ^ (-(d : ℝ) / 2)) *
          (c_low ^ 2 / C₂ * (n : ℝ) ^ (-(d : ℝ) / 2 - 1)) = c_low ^ 2 *
          (((n : ℝ) ^ (-(d : ℝ) / 2 - 1) * (n : ℝ)) * (n : ℝ) ^ (-(d : ℝ) / 2)) by
        field_simp [hC₂_pos.ne'], show (n : ℝ) ^ (-(d : ℝ) / 2 - 1) * (n : ℝ) =
          (n : ℝ) ^ (-(d : ℝ) / 2) by
        nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1; ring]
      ring)) (by positivity)

/-- Markov cap on the total Galton–Watson ball size up to generation `n` under
`criticalThinnedLaw ν`: `P(|B_n| ≥ L) ≤ (n + 1) / L`. -/
theorem critical_ulamHarrisBallSize_ge_le (d : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) (hsup : 1 < offspringMean ν) (n : ℕ) {L : ℝ} (hL : 0 < L) :
    (lazyBranchingMeasure d (criticalThinnedLaw ν)).real
        {s | L ≤ (ulamHarrisBallSize s.1 n : ℝ)} ≤ ((n : ℝ) + 1) / L := by
  let μ' := criticalThinnedLaw ν
  have _ : IsProbabilityMeasure μ' := isProbabilityMeasure_criticalThinnedLaw ν hsup.le
  have _ : HasFiniteOffspringMean μ' :=
    hasFiniteOffspringMean_of_Ioi_eq_zero μ' (criticalThinnedLaw_Ioi_eq_zero ν hB)
  have hint_gen (k : ℕ) :
      Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω k : ℝ)) (gwTreeMeasure μ') :=
    (integrable_map_measure measurable_from_nat.aestronglyMeasurable
      (measurable_ulamHarrisGenSize k).aemeasurable).mp (gwTreeMeasure_map_ulamHarrisGenSize μ' k
        ▸ HasFiniteOffspringMean.integrable_natCast)
  have hball_eq : (fun ω : List ℕ → ℕ ↦ (ulamHarrisBallSize ω n : ℝ)) =
      fun ω ↦ ∑ k ∈ Finset.range (n + 1), (ulamHarrisGenSize ω k : ℝ) := by
    ext ω; rw [ulamHarrisBallSize_eq_sum, Nat.cast_sum]
  have hint_ball : ∫ ω, (ulamHarrisBallSize ω n : ℝ) ∂gwTreeMeasure μ' = (n : ℝ) + 1 := by
    rw [hball_eq, integral_finsetSum _ fun k _ ↦ hint_gen k]
    have heq (k : ℕ) : ∫ ω, (ulamHarrisGenSize ω k : ℝ) ∂gwTreeMeasure μ' = 1 := by
      rw [← integral_map (f := fun z : ℕ ↦ (z : ℝ)) (measurable_ulamHarrisGenSize k).aemeasurable
          measurable_from_nat.aestronglyMeasurable, gwTreeMeasure_map_ulamHarrisGenSize μ' k,
        ← offspringMean_def, offspringMean_gwDescendantMeasure μ' k,
        criticalThinnedLaw_offspringMean_eq_one ν hB hsup.le, one_pow]
    simp [heq]
  rw [Measure.real, lazyBranchingMeasure_def, show {s : LazyBranchingSample d | L ≤
      (ulamHarrisBallSize s.1 n : ℝ)} = {ω | L ≤ (ulamHarrisBallSize ω n : ℝ)} ×ˢ Set.univ by
    ext s; simp, Measure.prod_prod, measure_univ, mul_one]
  exact (le_div_iff₀' hL).mpr (hint_ball ▸ mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (hball_eq ▸ integrable_finsetSum _ fun k _ ↦ hint_gen k) L)

end Papers.arxiv_2108_04112
