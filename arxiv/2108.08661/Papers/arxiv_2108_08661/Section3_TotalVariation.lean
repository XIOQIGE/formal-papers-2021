module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Asymptotic behaviour of
   the first positions of uniform parking functions", arXiv:2108.08661,
   https://arxiv.org/abs/2108.08661, DOI: https://doi.org/10.1017/jpr.2022.131. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08661.Section3_Distinctness
public import PaperLib.Probability.RandomWalk.CyclicExcursion.NonnegPoissonBridge

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Step-Index Monotonicity and Walk-Sum Domination for Conditioned Poisson Excursions

This module formalizes Section 3.2 of Etienne Bellin, *Asymptotic behaviour of the first positions
of uniform parking functions* (`arXiv:2108.08661v1`, `main.tex`):

* `Papers.arxiv_2108_08661.integral_prod_le_of_strictMono_le`: step-index monotonicity
  (`Lemma \ref{decroissance}`) under conditioned `Poisson(1)` excursions via adjacent
  transpositions on `ℰ'_n`.
* `Papers.arxiv_2108_08661.integral_prod_le_of_monotone_le`: Young-inequality extension
  (``) to nondecreasing step indices `j ≤ i`.
* `Papers.arxiv_2108_08661.prod_mul_integral_prod_le_integral_prod_centeredPoissonWalk_add`:
  Proposition 8 (``, ``), dominating
  `i_1 ⋯ i_k E_n[X_{i_1} ⋯ X_{i_k}]` by `E_n[(S_{i_1} + i_1) ⋯ (S_{i_k} + i_k)]`.

## Main declarations

* `Papers.arxiv_2108_08661.integral_prod_le_of_strictMono_le`
* `Papers.arxiv_2108_08661.integral_prod_le_of_monotone_le`
* `Papers.arxiv_2108_08661.prod_mul_integral_prod_le_integral_prod_centeredPoissonWalk_add`

## Source correspondence

* `main.tex` (`arXiv:2108.08661v1`):
  * Section 3.2: Proposition `` (``,
    ``), Lemma ``.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_08661

open Asymptotics Combinatorics Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal NNReal Nat

/-! ### 1. Excursion Step Monotonicity (`Lemma \ref{decroissance}`) and Proposition 8 -/

section MonotonicityAndDomination

private abbrev canonX (n : ℕ) : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i c ↦ c i

private noncomputable def excMeasure (n : ℕ) : Measure (Fin (n + 1) → ℕ) :=
  (poissonPiMeasure (n + 1))[| excursionEvent (canonX n)]

private instance isProbabilityMeasure_excMeasure (n : ℕ) :
    IsProbabilityMeasure (excMeasure n) :=
  isProbabilityMeasure_cond_excursionEvent (iIndepFun_pi_poissonMeasure n)
    (hasLaw_pi_poissonMeasure n)

private noncomputable def excursionFinset (n : ℕ) : Finset (Fin (n + 1) → ℕ) := by
  classical
  exact (Finset.univ.image fun f : Fin (n + 1) → Fin (n + 1) ↦ fun r ↦ (f r).1).filter
    (· ∈ excursionEvent (canonX n))

private lemma mem_excursionFinset_iff {n : ℕ} {c : Fin (n + 1) → ℕ} :
    c ∈ excursionFinset n ↔ c ∈ excursionEvent (canonX n) := by
  classical
  simp only [excursionFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hc
  have hsum : ∑ r : Fin (n + 1), c r = n := (mem_excursionEvent.mp hc).2
  refine ⟨fun r ↦ ⟨c r, ?_⟩, rfl⟩
  have hle : c r ≤ ∑ s : Fin (n + 1), c s :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  omega

private lemma integrable_excMeasure (n : ℕ) (g : (Fin (n + 1) → ℕ) → ℝ) :
    Integrable g (excMeasure n) := by
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ c ∈ excursionFinset n, ‖g c‖) ?_
  rw [ae_iff]
  have hnull : (excMeasure n) (excursionEvent (canonX n))ᶜ = 0 := by
    rw [excMeasure, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.of_discrete]
    simp
  refine measure_mono_null (fun c hc ↦ ?_) hnull
  rw [Set.mem_ofPred_eq, not_le] at hc
  intro hexc
  have hmem : c ∈ excursionFinset n := mem_excursionFinset_iff.mpr hexc
  exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hmem).not_gt hc

private lemma integral_excMeasure_eq_sum (n : ℕ) (g : (Fin (n + 1) → ℕ) → ℝ) :
    ∫ c, g c ∂(excMeasure n) =
      (borelWeight (n + 1))⁻¹ *
        ∑ c ∈ excursionFinset n, g c * (poissonPiMeasure (n + 1)).real {c} := by
  let μ := poissonPiMeasure (n + 1)
  have hbw : μ.real (excursionEvent (canonX n)) = borelWeight (n + 1) :=
    prob_poisson_excursion_eq_borelWeight (iIndepFun_pi_poissonMeasure n)
      (hasLaw_pi_poissonMeasure n)
  have hcond : ∫ c, g c ∂(excMeasure n) =
      (borelWeight (n + 1))⁻¹ * ∫ c in excursionEvent (canonX n), g c ∂μ := by
    rw [excMeasure, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      ← measureReal_def, hbw, smul_eq_mul]
  rw [hcond]
  congr 1
  have hset : excursionEvent (canonX n) = (excursionFinset n : Set (Fin (n + 1) → ℕ)) := by
    ext c; exact mem_excursionFinset_iff.symm
  rw [hset]
  have hfin : ∀ S : Finset (Fin (n + 1) → ℕ),
      IntegrableOn g (S : Set (Fin (n + 1) → ℕ)) μ ∧
        ∫ c in (S : Set (Fin (n + 1) → ℕ)), g c ∂μ = ∑ c ∈ S, g c * μ.real {c} := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have ha_int : IntegrableOn g ({a} : Set (Fin (n + 1) → ℕ)) μ := by
        rw [IntegrableOn, Measure.restrict_singleton]
        exact (integrable_dirac (by simp)).smul_measure (measure_ne_top μ {a})
      have hdisj : Disjoint ({a} : Set (Fin (n + 1) → ℕ)) (S : Set _) :=
        Set.disjoint_singleton_left.mpr (by simpa using ha)
      refine ⟨?_, ?_⟩
      · rw [Finset.coe_insert, Set.insert_eq]
        exact ha_int.union ih.1
      · rw [Finset.coe_insert, Set.insert_eq,
          setIntegral_union hdisj MeasurableSet.of_discrete ha_int ih.1,
          Finset.sum_insert ha, ih.2]
        congr 1
        rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
          ← measureReal_def, mul_comm]
  exact (hfin (excursionFinset n)).2

private lemma walkPrefixSum_nat_sub_one_eq {m : ℕ} (c : Fin m → ℕ) {k : ℕ} (hk : k ≤ m) :
    walkPrefixSum (fun r : Fin m ↦ (c r : ℤ) - 1) k =
      ((∑ r : Fin m with r.1 < k, c r : ℕ) : ℤ) - (k : ℤ) := by
  rw [walkPrefixSum_def]
  have hsum1 : (∑ r : Fin m, if r.1 < k then ((c r : ℤ) - 1) else 0) =
      (∑ r : Fin m, if r.1 < k then (c r : ℤ) else 0) -
        (∑ r : Fin m, if r.1 < k then (1 : ℤ) else 0) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> ring
  have hsum2 : (∑ r : Fin m, if r.1 < k then (c r : ℤ) else 0) =
      ((∑ r : Fin m with r.1 < k, c r : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_filter]
  have hsum3 : (∑ r : Fin m, if r.1 < k then (1 : ℤ) else 0) = (k : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun r : Fin m ↦ r.1 < k) =
        (Finset.range k).attachFin fun j hj ↦ lt_of_lt_of_le (Finset.mem_range.mp hj) hk := by
      ext r; simp [Finset.mem_range]
    rw [hfilt, Finset.card_attachFin, Finset.card_range]
  rw [hsum1, hsum2, hsum3]

private lemma excursionEvent_iff_isFirstHitNeg_one {Ω : Type*} {n : ℕ}
    {X : Fin (n + 1) → Ω → ℕ} {ω : Ω} :
    ω ∈ excursionEvent X ↔
      IsFirstHitNeg (fun r : Fin (n + 1) ↦ (X r ω : ℤ) - 1) 1 := by
  rw [mem_excursionEvent, isFirstHitNeg_iff, walkPrefixSum_self]
  constructor
  · rintro ⟨hbal, hsum⟩
    refine ⟨fun k hk1 hkn ↦ ?_, ?_⟩
    · have hk1' : k - 1 < n := by omega
      have hb := hbal ⟨k - 1, hk1'⟩
      have hidx : (⟨k - 1, hk1'⟩ : Fin n).1 + 1 = k := by simp; omega
      rw [hidx] at hb
      have hfilt_eq : (Finset.univ.filter fun r : Fin (n + 1) ↦ r.1 < k) =
          Finset.univ.filter (· ≤ (⟨k - 1, hk1'⟩ : Fin n).castSucc) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castSucc]
        omega
      rw [walkPrefixSum_nat_sub_one_eq (fun r ↦ X r ω) hkn.le, hfilt_eq]
      have hbZ : (k : ℤ) ≤
          ((∑ i ∈ Finset.univ.filter (· ≤ (⟨k - 1, hk1'⟩ : Fin n).castSucc), X i ω : ℕ) : ℤ) := by
        exact_mod_cast hb
      linarith
    · simp_rw [sub_eq_add_neg]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_neg, mul_one]
      have htot : ∑ i : Fin (n + 1), (X i ω : ℤ) = (n : ℤ) := by exact_mod_cast hsum
      push_cast
      linarith
  · rintro ⟨hpre, htot⟩
    have hsumZ : ∑ i : Fin (n + 1), (X i ω : ℤ) = (n : ℤ) := by
      simp_rw [sub_eq_add_neg] at htot
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_neg, mul_one] at htot
      push_cast at htot
      linarith
    refine ⟨fun k ↦ ?_, by exact_mod_cast hsumZ⟩
    have hkn1 : k.1 + 1 ≤ n + 1 := Nat.add_le_add_right k.isLt.le 1
    have hp := hpre (k.1 + 1) (Nat.succ_pos k.1) (Nat.add_lt_add_right k.isLt 1)
    have hfilt_eq : (Finset.univ.filter fun r : Fin (n + 1) ↦ r.1 < k.1 + 1) =
        Finset.univ.filter (· ≤ k.castSucc) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castSucc]
      omega
    rw [walkPrefixSum_nat_sub_one_eq (fun r ↦ X r ω) hkn1, hfilt_eq] at hp
    exact_mod_cast (show ((k.1 + 1 : ℕ) : ℤ) ≤
      ((∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), X i ω : ℕ) : ℤ) by linarith)

private lemma integral_prod_swap_le {n k a : ℕ} (ha1 : a + 1 < n) {s : Fin k}
    {m : Fin k → ℕ} {i : Fin k → Fin (n + 1)}
    (his : i s = ⟨a + 1, by omega⟩)
    (_hu0_not : (⟨a, by omega⟩ : Fin (n + 1)) ∉ Set.range i)
    {f : ℕ → ℕ → ℝ} (hf0 : ∀ x m', 0 ≤ f x m') (hfz : ∀ m', f 0 m' = 0) :
    let u₀ : Fin (n + 1) := ⟨a, by omega⟩
    let u₁ : Fin (n + 1) := ⟨a + 1, by omega⟩
    let σ := Equiv.swap u₀ u₁
    ∫ c, (∏ r : Fin k, f (c (i r)) (m r)) ∂(excMeasure n) ≤
      ∫ c, (∏ r : Fin k, f (c (σ (i r))) (m r)) ∂(excMeasure n) := by
  intro u₀ u₁ σ
  classical
  rw [integral_excMeasure_eq_sum, integral_excMeasure_eq_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (borelWeight_pos (Nat.succ_pos n)).le)
  let E := excursionFinset n
  let E' := E.filter fun c ↦ 0 < c u₁ ∨ 0 < centeredPoissonWalk (canonX n) a c
  let B := E.filter fun c ↦ ¬ (0 < c u₁ ∨ 0 < centeredPoissonWalk (canonX n) a c)
  have hsplit_lhs : ∑ c ∈ E, (∏ r : Fin k, f (c (i r)) (m r)) *
      (poissonPiMeasure (n + 1)).real {c} =
      (∑ c ∈ E', (∏ r : Fin k, f (c (i r)) (m r)) * (poissonPiMeasure (n + 1)).real {c}) +
      (∑ c ∈ B, (∏ r : Fin k, f (c (i r)) (m r)) * (poissonPiMeasure (n + 1)).real {c}) :=
    (Finset.sum_filter_add_sum_filter_not E _ _).symm
  have hB_zero : ∑ c ∈ B, (∏ r : Fin k, f (c (i r)) (m r)) *
      (poissonPiMeasure (n + 1)).real {c} = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hnot := (Finset.mem_filter.mp hc).2
    have hcu1 : c u₁ = 0 := by omega
    have hprod0 : (∏ r : Fin k, f (c (i r)) (m r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (by rw [his]; exact hcu1 ▸ hfz (m s))
    rw [hprod0, zero_mul]
  have hwalk_swap : ∀ c : Fin (n + 1) → ℕ, ∀ t ≤ n + 1,
      centeredPoissonWalk (canonX n) t (c ∘ σ) =
        if t = a + 1 then
          centeredPoissonWalk (canonX n) a c + ((c u₁ : ℤ) - 1)
        else centeredPoissonWalk (canonX n) t c := by
    intro c t ht
    rw [centeredPoissonWalk_def, walkPrefixSum_nat_sub_one_eq _ ht]
    split_ifs with hta
    · subst hta
      rw [centeredPoissonWalk_def, walkPrefixSum_nat_sub_one_eq _ (by omega)]
      have hdecomp : (Finset.univ.filter fun r : Fin (n + 1) ↦ r.1 < a + 1) =
          insert u₀ (Finset.univ.filter fun r : Fin (n + 1) ↦ r.1 < a) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, u₀]; omega
      have hu0_not_lt : u₀ ∉ Finset.univ.filter fun r : Fin (n + 1) ↦ r.1 < a := by
        simp [u₀]
      rw [hdecomp, Finset.sum_insert hu0_not_lt]
      dsimp only [canonX, Function.comp_apply]
      have hσ0 : σ u₀ = u₁ := Equiv.swap_apply_left u₀ u₁
      have hsum_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ r.1 < a), c (σ r) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ r.1 < a), c r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hlt : r.1 < a := (Finset.mem_filter.mp hr).2
        have hne0 : r ≠ u₀ := fun h ↦ by subst h; simp [u₀] at hlt
        have hne1 : r ≠ u₁ := fun h ↦ by subst h; simp [u₁] at hlt
        simp [σ, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rw [hσ0, hsum_eq]
      push_cast; ring
    · rw [centeredPoissonWalk_def, walkPrefixSum_nat_sub_one_eq _ ht]
      congr 2
      exact_mod_cast (Finset.sum_bij (fun r _ ↦ σ r)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hlt : r.1 < t := (Finset.mem_filter.mp hr).2
          by_cases h0 : r = u₀
          · subst h0; rw [Equiv.swap_apply_left]; simp [u₀, u₁] at hlt ⊢; omega
          · by_cases h1 : r = u₁
            · subst h1; rw [Equiv.swap_apply_right]; simp [u₀, u₁] at hlt ⊢; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hlt⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun r hr ↦ ⟨σ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hlt : r.1 < t := (Finset.mem_filter.mp hr).2
          by_cases h0 : r = u₀
          · subst h0; rw [Equiv.swap_apply_left]; simp [u₀, u₁] at hlt ⊢; omega
          · by_cases h1 : r = u₁
            · subst h1; rw [Equiv.swap_apply_right]; simp [u₀, u₁] at hlt ⊢; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hlt⟩,
          Equiv.swap_apply_self _ _ _⟩)
        (fun _ _ ↦ rfl))
  have hE'_closed : ∀ c ∈ E', c ∘ σ ∈ E' := by
    intro c hc
    obtain ⟨hcE, hcond⟩ := Finset.mem_filter.mp hc
    have hexc : c ∈ excursionEvent (canonX n) := mem_excursionFinset_iff.mp hcE
    have hhit := (excursionEvent_iff_isFirstHitNeg_one.mp hexc).1
    have htot := (excursionEvent_iff_isFirstHitNeg_one.mp hexc).2
    have ha_nn : 0 ≤ centeredPoissonWalk (canonX n) a c :=
      centeredPoissonWalk_nonneg_of_mem_excursionEvent hexc (by omega)
    have hσ_exc : c ∘ σ ∈ excursionEvent (canonX n) := by
      rw [excursionEvent_iff_isFirstHitNeg_one]
      refine ⟨fun t ht1 htn ↦ ?_, ?_⟩
      · have hw := hwalk_swap c t htn.le
        change -1 < centeredPoissonWalk (canonX n) t (c ∘ σ)
        rw [hw]
        split_ifs with hta
        · omega
        · exact hhit t ht1 htn
      · change centeredPoissonWalk (canonX n) (n + 1) (c ∘ σ) = -1
        rw [hwalk_swap c (n + 1) le_rfl, ite_eq_right (by omega)]
        exact htot
    refine Finset.mem_filter.mpr ⟨mem_excursionFinset_iff.mpr hσ_exc, ?_⟩
    by_contra hbad
    push Not at hbad
    have hcu0 : c u₀ = 0 := by
      have : (c ∘ σ) u₁ = 0 := by omega
      simpa [σ] using this
    have hSa0 : centeredPoissonWalk (canonX n) a c = 0 := by
      have hw := hwalk_swap c a (by omega)
      rw [ite_eq_right (by omega)] at hw
      omega
    have hSa1 : centeredPoissonWalk (canonX n) (a + 1) c = -1 := by
      rw [centeredPoissonWalk_succ (canonX n) (by omega), hSa0]
      change 0 + ((c u₀ : ℤ) - 1) = -1
      rw [hcu0]; ring
    have hpos := hhit (a + 1) (Nat.succ_pos a) (by omega)
    change -1 < centeredPoissonWalk (canonX n) (a + 1) c at hpos
    omega
  have hbij_E' : ∑ c ∈ E', (∏ r : Fin k, f (c (i r)) (m r)) *
      (poissonPiMeasure (n + 1)).real {c} =
      ∑ c ∈ E', (∏ r : Fin k, f (c (σ (i r))) (m r)) *
        (poissonPiMeasure (n + 1)).real {c} := by
    refine Finset.sum_bij (fun c _ ↦ c ∘ σ)
      (fun c hc ↦ hE'_closed c hc)
      (fun c₁ _ c₂ _ h ↦ by ext x; simpa [σ] using congrFun h (σ x))
      (fun c hc ↦ ⟨c ∘ σ, hE'_closed c hc, by ext x; simp [σ]⟩)
      (fun c _ ↦ ?_)
    have hmeas : (poissonPiMeasure (n + 1)).real {c ∘ σ} =
        (poissonPiMeasure (n + 1)).real {c} := by
      rw [poissonPiMeasure_real_singleton, poissonPiMeasure_real_singleton]
      congr 1
      exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    rw [hmeas]
    simp only [σ, Function.comp_apply, Equiv.swap_apply_self]
  rw [hsplit_lhs, hB_zero, add_zero, hbij_E']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ ↦
    mul_nonneg (Finset.prod_nonneg fun r _ ↦ hf0 _ _) measureReal_nonneg

/-- **Step-index monotonicity under conditioned excursions**: for `1 ≤ k ≤ n`, strictly increasing
index tuples `i, j : Fin k → Fin (n + 1)` with `j r ≤ i r < n` for all `r`, and any nonnegative
`f : ℕ → ℕ → ℝ` with `f 0 m' = 0`, the conditioned excursion expectation of `∏ r, f (X_{i r}) (m r)`
is bounded above by that of `∏ r, f (X_{j r}) (m r)`. -/
theorem integral_prod_le_of_strictMono_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (m : Fin k → ℕ) {i j : Fin k → Fin (n + 1)}
    (hi : StrictMono i) (hj : StrictMono j)
    (hin : ∀ r, (i r).1 < n) (hjn : ∀ r, (j r).1 < n) (hji : ∀ r, j r ≤ i r)
    {f : ℕ → ℕ → ℝ} (hf0 : ∀ x m', 0 ≤ f x m') (hfz : ∀ m', f 0 m' = 0) :
    ∫ c, (∏ r : Fin k, f (c (i r)) (m r))
        ∂((poissonPiMeasure (n + 1))[| excursionEvent fun i (c : Fin (n + 1) → ℕ) ↦ c i]) ≤
      ∫ c, (∏ r : Fin k, f (c (j r)) (m r))
        ∂((poissonPiMeasure (n + 1))[| excursionEvent fun i (c : Fin (n + 1) → ℕ) ↦ c i]) := by
  have _ := And.intro hk1 (And.intro hkn hjn)
  have hexc_eq :
      ((poissonPiMeasure (n + 1))[| excursionEvent fun i (c : Fin (n + 1) → ℕ) ↦ c i]) =
        excMeasure n := rfl
  rw [hexc_eq]
  let dist : (Fin k → Fin (n + 1)) → ℕ := fun u ↦ ∑ r : Fin k, ((u r).1 - (j r).1)
  have hmain : ∀ d : ℕ, ∀ u : Fin k → Fin (n + 1),
      StrictMono u → (∀ r, (u r).1 < n) → (∀ r, j r ≤ u r) → dist u = d →
      ∫ c, (∏ r : Fin k, f (c (u r)) (m r)) ∂(excMeasure n) ≤
        ∫ c, (∏ r : Fin k, f (c (j r)) (m r)) ∂(excMeasure n) := by
    intro d
    induction d with
    | zero =>
      intro u _ _ hju hd0
      have hueq : u = j := by
        funext r
        have h0 : (u r).1 - (j r).1 = 0 :=
          Finset.sum_eq_zero_iff.mp hd0 r (Finset.mem_univ r)
        have hle : (j r).1 ≤ (u r).1 := hju r
        ext; omega
      rw [hueq]
    | succ d ih =>
      intro u hu hun hju hd
      classical
      let S := Finset.univ.filter fun r : Fin k ↦ j r < u r
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : dist u = 0 := Finset.sum_eq_zero fun r _ ↦ by
          have hnot : ¬ j r < u r := fun hlt ↦ by
            have : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            rw [hemp] at this; exact Finset.notMem_empty r this
          have := hju r
          omega
        omega
      let s := S.min' hSne
      have hs_lt : j s < u s := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hus_pos : 1 ≤ (u s).1 := by
        have : (j s).1 < (u s).1 := hs_lt; omega
      let a := (u s).1 - 1
      have ha1_lt : a + 1 < n := by have := hun s; omega
      let u₀ : Fin (n + 1) := ⟨a, by omega⟩
      let u₁ : Fin (n + 1) := ⟨a + 1, by omega⟩
      have hus_eq : u s = u₁ := by ext; dsimp [u₁, a]; omega
      have hu₀_not : u₀ ∉ Set.range u := by
        rintro ⟨r, hr⟩
        have hru : u r < u s := by rw [hr, hus_eq]; exact Nat.lt_succ_self a
        have hrs : r < s := hu.lt_iff_lt.mp hru
        have hnot_mem : r ∉ S := fun hm ↦ (Finset.min'_le S r hm).not_gt hrs
        have hjr_eq : j r = u r := by
          have : ¬ j r < u r := fun hlt ↦ hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          exact le_antisymm (hju r) (not_lt.mp this)
        have hjrs : j r < j s := hj hrs
        rw [hjr_eq, hr] at hjrs
        have ha_lt : a < (j s).1 := hjrs
        have hj_lt : (j s).1 < (u s).1 := hs_lt
        dsimp [a] at ha_lt; omega
      let σ := Equiv.swap u₀ u₁
      let u' : Fin k → Fin (n + 1) := fun r ↦ σ (u r)
      have hu'_eq : ∀ r : Fin k, u' r = if r = s then u₀ else u r := fun r ↦ by
        dsimp [u', σ]
        by_cases hrs : r = s
        · subst hrs; simp [hus_eq, Equiv.swap_apply_right]
        · simp only [hrs, ↓reduceIte]
          have hne0 : u r ≠ u₀ := fun h ↦ hu₀_not ⟨r, h⟩
          have hne1 : u r ≠ u₁ := fun h ↦ hrs (hu.injective (h.trans hus_eq.symm))
          exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
      have hu'_mono : StrictMono u' := by
        intro r₁ r₂ hr12
        rw [hu'_eq r₁, hu'_eq r₂]
        split_ifs with h1 h2 h3
        · subst h1 h2; exact absurd hr12 (lt_irrefl s)
        · subst h1
          have hlt : u₁ < u r₂ := hus_eq ▸ hu hr12
          exact lt_trans (Nat.lt_succ_self a) hlt
        · subst h3
          have hlt : u r₁ < u₁ := hus_eq ▸ hu hr12
          have hne : u r₁ ≠ u₀ := fun h ↦ hu₀_not ⟨r₁, h⟩
          have : (u r₁).1 < a + 1 := hlt
          have : (u r₁).1 ≠ a := fun h ↦ hne (Fin.ext h)
          change (u r₁).1 < a; omega
        · exact hu hr12
      have hu'_n : ∀ r, (u' r).1 < n := fun r ↦ by
        rw [hu'_eq r]; split_ifs
        · dsimp [u₀]; omega
        · exact hun r
      have hju' : ∀ r, j r ≤ u' r := fun r ↦ by
        rw [hu'_eq r]; split_ifs with hrs
        · subst hrs
          have hj_lt : (j s).1 < (u s).1 := hs_lt
          change (j s).1 ≤ a; dsimp [a]; omega
        · exact hju r
      have hdist' : dist u' = d := by
        have hsum_eq : dist u = dist u' + 1 := by
          dsimp [dist]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
          have herase : ∑ r ∈ Finset.univ.erase s, ((u r).1 - (j r).1) =
              ∑ r ∈ Finset.univ.erase s, ((u' r).1 - (j r).1) :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [hu'_eq r]
              simp only [Finset.ne_of_mem_erase hr, ↓reduceIte]
          rw [herase, hu'_eq s]
          simp only [↓reduceIte]
          have hjs_le : (j s).1 ≤ a := by
            have hj_lt : (j s).1 < (u s).1 := hs_lt
            dsimp [a]; omega
          have hus_val : (u s).1 = a + 1 := by simp [hus_eq, u₁]
          dsimp [u₀]
          omega
        omega
      exact (integral_prod_swap_le ha1_lt hus_eq hu₀_not hf0 hfz).trans
        (ih u' hu'_mono hu'_n hju' hdist')
  exact hmain (dist i) i hi hin hji rfl

private lemma real_pow_mul_le_weighted {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    x ^ m * y ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * x ^ (m + 1) +
      (1 / ((m + 1 : ℕ) : ℝ)) * y ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hm_pos]
  induction m with
  | zero => simp
  | succ m ih =>
    have hcross : 0 ≤ (x - y) * (x ^ (m + 1) - y ^ (m + 1)) := by
      rcases le_total x y with hxy | hyx
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy (m + 1)))
      · exact mul_nonneg (sub_nonneg.mpr hyx)
          (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx (m + 1)))
    have hstep : x ^ (m + 1) * y + x * y ^ (m + 1) ≤ x ^ (m + 2) + y ^ (m + 2) := by
      have : x ^ (m + 2) + y ^ (m + 2) - (x ^ (m + 1) * y + x * y ^ (m + 1)) =
          (x - y) * (x ^ (m + 1) - y ^ (m + 1)) := by ring
      linarith
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hm2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    have hih := ih (by positivity)
    rw [hm1] at hih
    rw [hm2, hm1]
    have hmul := mul_le_mul_of_nonneg_left hih hx
    have h1 : x * (x ^ m * y * ((m : ℝ) + 1)) = x ^ (m + 1) * y * ((m : ℝ) + 1) := by ring
    have h2 : x * ((m : ℝ) * x ^ (m + 1) + 1 * y ^ (m + 1)) =
        (m : ℝ) * x ^ (m + 2) + x * y ^ (m + 1) := by ring
    have hring1 : x ^ (m + 1) * y * ((m : ℝ) + 2) =
        x ^ (m + 1) * y * ((m : ℝ) + 1) + x ^ (m + 1) * y := by ring
    have hring2 : ((m : ℝ) + 1) * x ^ (m + 2) + 1 * y ^ (m + 2) =
        ((m : ℝ) * x ^ (m + 2) + x * y ^ (m + 1)) +
          (x ^ (m + 2) + y ^ (m + 2)) - x * y ^ (m + 1) := by ring
    have hexp : m + 1 + 1 = m + 2 := rfl
    rw [hexp]
    linarith

private lemma sub_add_one_lt_of_not_lt {t k₁ k₂ : ℕ} (ht : t < k₁ + 1 + k₂)
    (h1 : ¬ t < k₁) (h2 : ¬ t = k₁) : t - (k₁ + 1) < k₂ := by
  omega

private lemma integral_prod_pow_young_le {n d : ℕ} {a : ℕ} (ha1 : a + 1 < n) (m : ℕ)
    {w : Fin d → Fin n} (hw_mono : StrictMono w)
    (hw_ne0 : ∀ r, w r ≠ ⟨a, by omega⟩) (hw_ne1 : ∀ r, w r ≠ ⟨a + 1, by omega⟩)
    {p : Fin d → ℕ} (hp1 : ∀ r, 1 ≤ p r) :
    let u₀ : Fin (n + 1) := ⟨a, by omega⟩
    let u₁ : Fin (n + 1) := ⟨a + 1, by omega⟩
    ∫ c, ((c u₀ : ℝ) ^ m * (c u₁ : ℝ) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r)
        ∂(excMeasure n) ≤
      ∫ c, ((c u₀ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r)
        ∂(excMeasure n) := by
  intro u₀ u₁
  have hpt : ∀ c : Fin (n + 1) → ℕ,
      (c u₀ : ℝ) ^ m * (c u₁ : ℝ) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r ≤
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          ((c u₀ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r) +
        (1 / ((m + 1 : ℕ) : ℝ)) *
          ((c u₁ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r) := fun c ↦ by
    have hy := real_pow_mul_le_weighted (Nat.cast_nonneg (c u₀)) (Nat.cast_nonneg (c u₁)) m
    have hp_nn : 0 ≤ ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    calc (c u₀ : ℝ) ^ m * (c u₁ : ℝ) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r
        ≤ (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (c u₀ : ℝ) ^ (m + 1) +
            (1 / ((m + 1 : ℕ) : ℝ)) * (c u₁ : ℝ) ^ (m + 1)) *
            ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r :=
          mul_le_mul_of_nonneg_right hy hp_nn
      _ = _ := by ring
  have hmono_int :
      ∫ c, ((c u₁ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r)
        ∂(excMeasure n) ≤
      ∫ c, ((c u₀ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r)
        ∂(excMeasure n) := by
    let f' : ℕ → ℕ → ℝ := fun x e ↦ if e = 0 then 0 else (x : ℝ) ^ e
    have hf'0 : ∀ x e, 0 ≤ f' x e := fun x e ↦ by dsimp [f']; split_ifs <;> positivity
    have hf'z : ∀ e, f' 0 e = 0 := fun e ↦ by
      dsimp [f']; split_ifs with he0
      · rfl
      · simp [he0]
    have hf'_eq : ∀ x {e : ℕ}, 1 ≤ e → f' x e = (x : ℝ) ^ e := fun x e he1 ↦ by
      dsimp [f']; rw [ite_eq_right]; intro h; omega
    let L := Finset.univ.filter fun r : Fin d ↦ (w r).1 < a
    let R := Finset.univ.filter fun r : Fin d ↦ a + 1 < (w r).1
    have hLR_disj : Disjoint L R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hLR_union : L ∪ R = Finset.univ := by
      ext r
      simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hne0 : (w r).1 ≠ a := fun h ↦ hw_ne0 r (Fin.ext h)
      have hne1 : (w r).1 ≠ a + 1 := fun h ↦ hw_ne1 r (Fin.ext h)
      have hval : (w r).1 < n := (w r).isLt
      omega
    obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = L.card := ⟨L.card, rfl⟩
    obtain ⟨k₂, hk₂⟩ : ∃ k₂, k₂ = R.card := ⟨R.card, rfl⟩
    let eL : Fin k₁ ≃o L := L.orderIsoOfFin hk₁.symm
    let eR : Fin k₂ ≃o R := R.orderIsoOfFin hk₂.symm
    let idx1 : Fin (k₁ + 1 + k₂) → Fin (n + 1) := fun t ↦
      if h1 : t.1 < k₁ then (w (eL ⟨t.1, h1⟩).1).castSucc
      else if h2 : t.1 = k₁ then u₁
      else (w (eR ⟨t.1 - (k₁ + 1), sub_add_one_lt_of_not_lt t.isLt h1 h2⟩).1).castSucc
    let idx0 : Fin (k₁ + 1 + k₂) → Fin (n + 1) := fun t ↦
      if h1 : t.1 < k₁ then (w (eL ⟨t.1, h1⟩).1).castSucc
      else if h2 : t.1 = k₁ then u₀
      else (w (eR ⟨t.1 - (k₁ + 1), sub_add_one_lt_of_not_lt t.isLt h1 h2⟩).1).castSucc
    let exp : Fin (k₁ + 1 + k₂) → ℕ := fun t ↦
      if h1 : t.1 < k₁ then p (eL ⟨t.1, h1⟩).1
      else if h2 : t.1 = k₁ then m + 1
      else p (eR ⟨t.1 - (k₁ + 1), sub_add_one_lt_of_not_lt t.isLt h1 h2⟩).1
    have hidx1_mono : StrictMono idx1 := by
      intro t₁ t₂ ht12
      have hlt : t₁.1 < t₂.1 := ht12
      dsimp only [idx1]
      by_cases h1 : t₁.1 < k₁
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : t₂.1 < k₁
        · simp only [h2, ↓reduceDIte]
          exact hw_mono (eL.strictMono (Fin.lt_def.mpr hlt))
        · by_cases h2e : t₂.1 = k₁
          · simp only [h2e, lt_irrefl, ↓reduceDIte, u₁]
            have hl : (w (eL ⟨t₁.1, h1⟩).1).1 < a := (Finset.mem_filter.mp (eL ⟨t₁.1, h1⟩).2).2
            change (w (eL ⟨t₁.1, h1⟩).1).1 < a + 1; omega
          · simp only [h2, h2e, ↓reduceDIte]
            have hl : (w (eL ⟨t₁.1, h1⟩).1).1 < a := (Finset.mem_filter.mp (eL ⟨t₁.1, h1⟩).2).2
            have hr : a + 1 < (w (eR ⟨t₂.1 - (k₁ + 1),
                sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).1).1 :=
              (Finset.mem_filter.mp (eR ⟨t₂.1 - (k₁ + 1),
                sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).2).2
            change (w (eL ⟨t₁.1, h1⟩).1).1 <
              (w (eR ⟨t₂.1 - (k₁ + 1), sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).1).1; omega
      · by_cases h1e : t₁.1 = k₁
        · have h2 : ¬ t₂.1 < k₁ := by omega
          have h2e : ¬ t₂.1 = k₁ := by omega
          simp only [h1e, h2, h2e, lt_irrefl, ↓reduceDIte, u₁]
          have hr : a + 1 < (w (eR ⟨t₂.1 - (k₁ + 1),
              sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).1).1 :=
            (Finset.mem_filter.mp (eR ⟨t₂.1 - (k₁ + 1),
              sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).2).2
          change a + 1 <
            (w (eR ⟨t₂.1 - (k₁ + 1), sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).1).1; omega
        · have h2 : ¬ t₂.1 < k₁ := by omega
          have h2e : ¬ t₂.1 = k₁ := by omega
          simp only [h1, h1e, h2, h2e, ↓reduceDIte]
          have hgt1 : k₁ + 1 ≤ t₁.1 := by omega
          have hgt2 : k₁ + 1 ≤ t₂.1 := by omega
          exact hw_mono (eR.strictMono (Fin.lt_def.mpr (by dsimp only; omega)))
    have hidx0_mono : StrictMono idx0 := by
      intro t₁ t₂ ht12
      have hlt : t₁.1 < t₂.1 := ht12
      dsimp only [idx0]
      by_cases h1 : t₁.1 < k₁
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : t₂.1 < k₁
        · simp only [h2, ↓reduceDIte]
          exact hw_mono (eL.strictMono (Fin.lt_def.mpr hlt))
        · by_cases h2e : t₂.1 = k₁
          · simp only [h2e, lt_irrefl, ↓reduceDIte, u₀]
            have hl : (w (eL ⟨t₁.1, h1⟩).1).1 < a := (Finset.mem_filter.mp (eL ⟨t₁.1, h1⟩).2).2
            change (w (eL ⟨t₁.1, h1⟩).1).1 < a; omega
          · simp only [h2, h2e, ↓reduceDIte]
            have hl : (w (eL ⟨t₁.1, h1⟩).1).1 < a := (Finset.mem_filter.mp (eL ⟨t₁.1, h1⟩).2).2
            have hr : a + 1 < (w (eR ⟨t₂.1 - (k₁ + 1),
                sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).1).1 :=
              (Finset.mem_filter.mp (eR ⟨t₂.1 - (k₁ + 1),
                sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).2).2
            change (w (eL ⟨t₁.1, h1⟩).1).1 <
              (w (eR ⟨t₂.1 - (k₁ + 1), sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).1).1; omega
      · by_cases h1e : t₁.1 = k₁
        · have h2 : ¬ t₂.1 < k₁ := by omega
          have h2e : ¬ t₂.1 = k₁ := by omega
          simp only [h1e, h2, h2e, lt_irrefl, ↓reduceDIte, u₀]
          have hr : a + 1 < (w (eR ⟨t₂.1 - (k₁ + 1),
              sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).1).1 :=
            (Finset.mem_filter.mp (eR ⟨t₂.1 - (k₁ + 1),
              sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).2).2
          change a <
            (w (eR ⟨t₂.1 - (k₁ + 1), sub_add_one_lt_of_not_lt t₂.isLt h2 h2e⟩).1).1; omega
        · have h2 : ¬ t₂.1 < k₁ := by omega
          have h2e : ¬ t₂.1 = k₁ := by omega
          simp only [h1, h1e, h2, h2e, ↓reduceDIte]
          have hgt1 : k₁ + 1 ≤ t₁.1 := by omega
          have hgt2 : k₁ + 1 ≤ t₂.1 := by omega
          exact hw_mono (eR.strictMono (Fin.lt_def.mpr (by dsimp only; omega)))
    have hidx1_n : ∀ t, (idx1 t).1 < n := fun t ↦ by
      dsimp only [idx1]; split_ifs
      · exact (w _).isLt
      · dsimp [u₁]; omega
      · exact (w _).isLt
    have hidx0_n : ∀ t, (idx0 t).1 < n := fun t ↦ by
      dsimp only [idx0]; split_ifs
      · exact (w _).isLt
      · dsimp [u₀]; omega
      · exact (w _).isLt
    have hidx_le : ∀ t, idx0 t ≤ idx1 t := fun t ↦ by
      dsimp only [idx0, idx1]; split_ifs
      · exact le_rfl
      · exact Fin.le_def.mpr (Nat.le_succ a)
      · exact le_rfl
    have hprod_id : ∀ c : Fin (n + 1) → ℕ,
        (∏ t : Fin (k₁ + 1 + k₂), f' (c (idx1 t)) (exp t)) =
          (c u₁ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r ∧
        (∏ t : Fin (k₁ + 1 + k₂), f' (c (idx0 t)) (exp t)) =
          (c u₀ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r := by
      intro c
      have hfactor : ∀ u : Fin (n + 1),
          (∏ t : Fin (k₁ + 1 + k₂),
            f' (c (if h1 : t.1 < k₁ then (w (eL ⟨t.1, h1⟩).1).castSucc
              else if h2 : t.1 = k₁ then u
              else (w (eR ⟨t.1 - (k₁ + 1),
                sub_add_one_lt_of_not_lt t.isLt h1 h2⟩).1).castSucc)) (exp t)) =
          (c u : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r := by
        intro u
        rw [Fin.prod_univ_add (a := k₁ + 1) (b := k₂), Fin.prod_univ_add (a := k₁) (b := 1)]
        have hleft : (∏ l : Fin k₁,
            f' (c (if h1 : ((l.castAdd 1).castAdd k₂).1 < k₁ then (w (eL ⟨_, h1⟩).1).castSucc
              else if h2 : ((l.castAdd 1).castAdd k₂).1 = k₁ then u
              else (w (eR ⟨_, sub_add_one_lt_of_not_lt
                ((l.castAdd 1).castAdd k₂).isLt h1 h2⟩).1).castSucc))
              (exp ((l.castAdd 1).castAdd k₂))) =
            ∏ l : Fin k₁, (c (w (eL l).1).castSucc : ℝ) ^ p (eL l).1 := by
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          have hl : ((l.castAdd 1).castAdd k₂).1 < k₁ := l.isLt
          have heq_l : (⟨((l.castAdd 1).castAdd k₂).1, hl⟩ : Fin k₁) = l := Fin.ext (by simp)
          simp only [hl, ↓reduceDIte, exp, heq_l, hf'_eq _ (hp1 _)]
        have hmid : (∏ j : Fin 1,
            f' (c (if h1 : ((j.natAdd k₁).castAdd k₂).1 < k₁ then (w (eL ⟨_, h1⟩).1).castSucc
              else if h2 : ((j.natAdd k₁).castAdd k₂).1 = k₁ then u
              else (w (eR ⟨_, sub_add_one_lt_of_not_lt
                ((j.natAdd k₁).castAdd k₂).isLt h1 h2⟩).1).castSucc))
              (exp ((j.natAdd k₁).castAdd k₂))) =
            (c u : ℝ) ^ (m + 1) := by
          rw [Fin.prod_univ_one]
          dsimp only [exp]
          simp [hf'_eq _ (by omega : 1 ≤ m + 1)]
        have hright : (∏ r : Fin k₂,
            f' (c (if h1 : (r.natAdd (k₁ + 1)).1 < k₁ then (w (eL ⟨_, h1⟩).1).castSucc
              else if h2 : (r.natAdd (k₁ + 1)).1 = k₁ then u
              else (w (eR ⟨_, sub_add_one_lt_of_not_lt
                (r.natAdd (k₁ + 1)).isLt h1 h2⟩).1).castSucc))
              (exp (r.natAdd (k₁ + 1)))) =
            ∏ r : Fin k₂, (c (w (eR r).1).castSucc : ℝ) ^ p (eR r).1 := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          dsimp only [exp]
          have hnot1 : ¬ (r.natAdd (k₁ + 1)).1 < k₁ := by simp; omega
          have hnot2 : ¬ (r.natAdd (k₁ + 1)).1 = k₁ := by simp; omega
          have heq_r : (⟨(r.natAdd (k₁ + 1)).1 - (k₁ + 1), by simp⟩ : Fin k₂) = r :=
            Fin.ext (by simp)
          simp only [hnot1, hnot2, ↓reduceDIte, heq_r, hf'_eq _ (hp1 _)]
        rw [hleft, hmid, hright]
        have hL_prod : (∏ l : Fin k₁, (c (w (eL l).1).castSucc : ℝ) ^ p (eL l).1) =
            ∏ r ∈ L, (c (w r).castSucc : ℝ) ^ p r :=
          Finset.prod_bij (fun l _ ↦ (eL l).1) (fun l _ ↦ (eL l).2)
            (fun l₁ _ l₂ _ h ↦ eL.injective (Subtype.ext h))
            (fun r hr ↦ ⟨eL.symm ⟨r, hr⟩, Finset.mem_univ _, by simp⟩)
            (fun _ _ ↦ rfl)
        have hR_prod : (∏ r : Fin k₂, (c (w (eR r).1).castSucc : ℝ) ^ p (eR r).1) =
            ∏ r ∈ R, (c (w r).castSucc : ℝ) ^ p r :=
          Finset.prod_bij (fun r _ ↦ (eR r).1) (fun r _ ↦ (eR r).2)
            (fun r₁ _ r₂ _ h ↦ eR.injective (Subtype.ext h))
            (fun r hr ↦ ⟨eR.symm ⟨r, hr⟩, Finset.mem_univ _, by simp⟩)
            (fun _ _ ↦ rfl)
        rw [hL_prod, hR_prod]
        have hLR : (∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r) =
            (∏ r ∈ L, (c (w r).castSucc : ℝ) ^ p r) *
              (∏ r ∈ R, (c (w r).castSucc : ℝ) ^ p r) := by
          rw [← hLR_union, Finset.prod_union hLR_disj]
        rw [hLR]; ring
      exact ⟨hfactor u₁, hfactor u₀⟩
    have hlem9 := integral_prod_le_of_strictMono_le (k := k₁ + 1 + k₂) (by omega)
      (by
        have hinj : Function.Injective (fun r : Fin d ↦ (w r).1) :=
          fun r₁ r₂ h ↦ hw_mono.injective (Fin.ext h)
        have hk12 : k₁ + k₂ = d := by
          rw [hk₁, hk₂, ← Finset.card_union_of_disjoint hLR_disj, hLR_union, Finset.card_univ,
            Fintype.card_fin]
        have hd1_le_n : d + 1 ≤ n := by
          have hsub : (Finset.univ.image w) ⊆ Finset.univ.erase ⟨a, by omega⟩ := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨hw_ne0 r, Finset.mem_univ _⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hw_mono.injective, Finset.card_univ,
            Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin] at hcard
          omega
        omega)
      exp hidx1_mono hidx0_mono hidx1_n hidx0_n hidx_le hf'0 hf'z
    simp_rw [(hprod_id _).1, (hprod_id _).2] at hlem9
    exact hlem9
  have h1 : ∫ c, ((c u₀ : ℝ) ^ m * (c u₁ : ℝ) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r)
      ∂(excMeasure n) ≤
      ∫ c, (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          ((c u₀ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r) +
        (1 / ((m + 1 : ℕ) : ℝ)) *
          ((c u₁ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r))
      ∂(excMeasure n) :=
    integral_mono (integrable_excMeasure n _) (integrable_excMeasure n _) hpt
  rw [integral_add ((integrable_excMeasure n _).const_mul _)
    ((integrable_excMeasure n _).const_mul _),
    integral_const_mul, integral_const_mul] at h1
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum_w : (m : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) = 1 := by
    have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [this]; field_simp [hm_ne]
  have h2 : (1 / ((m + 1 : ℕ) : ℝ)) *
      ∫ c, ((c u₁ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r)
        ∂(excMeasure n) ≤
    (1 / ((m + 1 : ℕ) : ℝ)) *
      ∫ c, ((c u₀ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r)
        ∂(excMeasure n) :=
    mul_le_mul_of_nonneg_left hmono_int (by positivity)
  have h3 : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) *
      ∫ c, ((c u₀ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r)
        ∂(excMeasure n) +
    (1 / ((m + 1 : ℕ) : ℝ)) *
      ∫ c, ((c u₀ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r)
        ∂(excMeasure n) =
    ∫ c, ((c u₀ : ℝ) ^ (m + 1) * ∏ r : Fin d, (c (w r).castSucc : ℝ) ^ p r)
      ∂(excMeasure n) := by
    rw [← add_mul, hsum_w, one_mul]
  linarith

private lemma integral_prod_prefix_step_le {n t s a : ℕ} (ha1 : a + 1 < n)
    (pre : Fin t → Fin n) (hpre : ∀ r : Fin t, (pre r).1 ≤ a)
    (suf : Fin s → Fin n) (hsuf_mono : StrictMono suf) (hsuf : ∀ r : Fin s, a + 1 < (suf r).1) :
    ∫ c, ((∏ r : Fin t, (c (pre r).castSucc : ℝ)) *
        (c (⟨a + 1, by omega⟩ : Fin n).castSucc : ℝ) *
        ∏ r : Fin s, (c (suf r).castSucc : ℝ)) ∂(excMeasure n) ≤
      ∫ c, ((∏ r : Fin t, (c (pre r).castSucc : ℝ)) *
        (c (⟨a, by omega⟩ : Fin n).castSucc : ℝ) *
        ∏ r : Fin s, (c (suf r).castSucc : ℝ)) ∂(excMeasure n) := by
  classical
  let u₀ : Fin n := ⟨a, by omega⟩
  let u₁ : Fin n := ⟨a + 1, by omega⟩
  let Sa : Finset (Fin t) := Finset.univ.filter fun r : Fin t ↦ pre r = u₀
  let Sother : Finset (Fin t) := Finset.univ.filter fun r : Fin t ↦ pre r ≠ u₀
  let Wpre : Finset (Fin n) := Sother.image pre
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = Wpre.card := ⟨Wpre.card, rfl⟩
  let eW : Fin d₁ ≃o Wpre := Wpre.orderIsoOfFin hd₁.symm
  let w : Fin (d₁ + s) → Fin n := Fin.append (fun q : Fin d₁ ↦ (eW q).1) suf
  let p : Fin (d₁ + s) → ℕ :=
    Fin.append (fun q : Fin d₁ ↦ (Sother.filter fun r : Fin t ↦ pre r = (eW q).1).card)
      (fun _ : Fin s ↦ 1)
  have hw_le_a : ∀ q : Fin d₁, ((eW q).1).1 ≤ a := fun q ↦ by
    obtain ⟨r, _, hrew⟩ := Finset.mem_image.mp (eW q).2
    rw [← hrew]; exact hpre r
  have hw_mono : StrictMono w := by
    intro q₁ q₂ hq12
    have hlt12 : q₁.1 < q₂.1 := hq12
    revert hlt12
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) q₁ <;>
      refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) q₂ <;>
      intro hlt12
    · simp only [w, Fin.append_left]
      exact eW.strictMono (Fin.lt_def.mpr hlt12)
    · simp only [w, Fin.append_left, Fin.append_right]
      have h1 := hw_le_a i₁
      have h2 := hsuf j₂
      change ((eW i₁).1).1 < (suf j₂).1; omega
    · exfalso
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hlt12
      have hi2 := i₂.isLt; omega
    · simp only [w, Fin.append_right]
      simp only [Fin.val_natAdd] at hlt12
      exact hsuf_mono (Fin.lt_def.mpr (by omega))
  have hw_ne0 : ∀ q : Fin (d₁ + s), w q ≠ u₀ := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simp only [w, Fin.append_left]
      obtain ⟨r, hr, hrew⟩ := Finset.mem_image.mp (eW i).2
      rw [← hrew]; exact (Finset.mem_filter.mp hr).2
    · simp only [w, Fin.append_right]
      intro h; have h2 := hsuf j; rw [h] at h2; dsimp [u₀] at h2; omega
  have hw_ne1 : ∀ q : Fin (d₁ + s), w q ≠ u₁ := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simp only [w, Fin.append_left]
      intro h; have h1 := hw_le_a i; rw [h] at h1; dsimp [u₁] at h1; omega
    · simp only [w, Fin.append_right]
      intro h; have h2 := hsuf j; rw [h] at h2; dsimp [u₁] at h2; omega
  have hp1 : ∀ q : Fin (d₁ + s), 1 ≤ p q := by
    refine Fin.addCases (fun i ↦ ?_) (fun _ ↦ ?_)
    · simp only [p, Fin.append_left]
      obtain ⟨r, hr, hrew⟩ := Finset.mem_image.mp (eW i).2
      exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hrew⟩⟩
    · simp [p]
  have hfac : ∀ (c : Fin (n + 1) → ℕ) (x : Fin n),
      (∏ r : Fin t, (c (pre r).castSucc : ℝ)) * (c x.castSucc : ℝ) *
          (∏ r : Fin s, (c (suf r).castSucc : ℝ)) =
        (c u₀.castSucc : ℝ) ^ Sa.card * (c x.castSucc : ℝ) *
          ∏ q : Fin (d₁ + s), (c (w q).castSucc : ℝ) ^ p q := by
    intro c x
    have hsplit : (∏ r : Fin t, (c (pre r).castSucc : ℝ)) =
        (∏ r ∈ Sa, (c (pre r).castSucc : ℝ)) * (∏ r ∈ Sother, (c (pre r).castSucc : ℝ)) := by
      have hunion : Sa ∪ Sother = Finset.univ := by
        ext r
        simp only [Sa, Sother, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em _)
      have hdisj : Disjoint Sa Sother :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      rw [← hunion, Finset.prod_union hdisj]
    have hSa_prod : (∏ r ∈ Sa, (c (pre r).castSucc : ℝ)) = (c u₀.castSucc : ℝ) ^ Sa.card := by
      have hcongr : (∏ r ∈ Sa, (c (pre r).castSucc : ℝ)) = ∏ _r ∈ Sa, (c u₀.castSucc : ℝ) :=
        Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      rw [hcongr, Finset.prod_const]
    have hSother_prod : (∏ r ∈ Sother, (c (pre r).castSucc : ℝ)) =
        ∏ q : Fin d₁, (c (eW q).1.castSucc : ℝ) ^
          (Sother.filter fun r : Fin t ↦ pre r = (eW q).1).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := pre) (t := Wpre)
        (fun r hr ↦ Finset.mem_image_of_mem pre hr)]
      symm
      refine Finset.prod_bij (fun q _ ↦ (eW q).1) (fun q _ ↦ (eW q).2)
        (fun q₁ _ q₂ _ h ↦ eW.injective (Subtype.ext h))
        (fun y hy ↦ ⟨eW.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩)
        (fun q _ ↦ ?_)
      symm
      have hcongr : ∏ r ∈ Sother.filter (fun r ↦ pre r = (eW q).1), (c (pre r).castSucc : ℝ) =
          ∏ _r ∈ Sother.filter (fun r ↦ pre r = (eW q).1), (c (eW q).1.castSucc : ℝ) :=
        Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      rw [hcongr, Finset.prod_const]
    have hw_prod : (∏ q : Fin (d₁ + s), (c (w q).castSucc : ℝ) ^ p q) =
        (∏ q : Fin d₁, (c (eW q).1.castSucc : ℝ) ^
          (Sother.filter fun r : Fin t ↦ pre r = (eW q).1).card) *
        (∏ r : Fin s, (c (suf r).castSucc : ℝ)) := by
      rw [Fin.prod_univ_add (a := d₁) (b := s)]
      simp [w, p]
    rw [hsplit, hSa_prod, hSother_prod, hw_prod]; ring
  have hyoung := integral_prod_pow_young_le ha1 Sa.card hw_mono hw_ne0 hw_ne1 hp1
  have hu0_eq : (⟨a, by omega⟩ : Fin (n + 1)) = u₀.castSucc := Fin.ext rfl
  have hu1_eq : (⟨a + 1, by omega⟩ : Fin (n + 1)) = u₁.castSucc := Fin.ext rfl
  rw [hu0_eq, hu1_eq] at hyoung
  have h1 : ∀ c : Fin (n + 1) → ℕ, (∏ r : Fin t, (c (pre r).castSucc : ℝ)) *
      (c (⟨a + 1, by omega⟩ : Fin n).castSucc : ℝ) *
      (∏ r : Fin s, (c (suf r).castSucc : ℝ)) =
      (c u₀.castSucc : ℝ) ^ Sa.card * (c u₁.castSucc : ℝ) *
      ∏ q : Fin (d₁ + s), (c (w q).castSucc : ℝ) ^ p q := fun c ↦ hfac c u₁
  have h2 : ∀ c : Fin (n + 1) → ℕ, (∏ r : Fin t, (c (pre r).castSucc : ℝ)) *
      (c (⟨a, by omega⟩ : Fin n).castSucc : ℝ) *
      (∏ r : Fin s, (c (suf r).castSucc : ℝ)) =
      (c u₀.castSucc : ℝ) ^ (Sa.card + 1) *
      ∏ q : Fin (d₁ + s), (c (w q).castSucc : ℝ) ^ p q := fun c ↦ by
    rw [hfac c u₀, pow_succ']; ring
  simp_rw [h1, h2]
  exact hyoung

/-- **Monotone-index excursion product inequality**: for `1 ≤ k ≤ n`, `i : Fin k → Fin n` strictly
increasing, and `j : Fin k → Fin n` monotone with `j r ≤ i r`,
`E_n[∏_r X_{(i r).castSucc}] ≤ E_n[∏_r X_{(j r).castSucc}]`. -/
theorem integral_prod_le_of_monotone_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {i j : Fin k → Fin n} (hi : StrictMono i) (hj : Monotone j) (hji : ∀ r, j r ≤ i r) :
    ∫ c, (∏ r : Fin k, (c (i r).castSucc : ℝ))
        ∂((poissonPiMeasure (n + 1))[| excursionEvent fun i (c : Fin (n + 1) → ℕ) ↦ c i]) ≤
      ∫ c, (∏ r : Fin k, (c (j r).castSucc : ℝ))
        ∂((poissonPiMeasure (n + 1))[| excursionEvent fun i (c : Fin (n + 1) → ℕ) ↦ c i]) := by
  have _ := And.intro hk1 hkn
  have hexc_eq :
      ((poissonPiMeasure (n + 1))[| excursionEvent fun i (c : Fin (n + 1) → ℕ) ↦ c i]) =
        excMeasure n := rfl
  rw [hexc_eq]
  let hybrid : ℕ → Fin k → Fin n := fun t r ↦ if r.1 < t then j r else i r
  have hstep : ∀ t : ℕ, t < k →
      ∫ c, (∏ r : Fin k, (c (hybrid t r).castSucc : ℝ)) ∂(excMeasure n) ≤
        ∫ c, (∏ r : Fin k, (c (hybrid (t + 1) r).castSucc : ℝ)) ∂(excMeasure n) := by
    intro t htk
    let r₀ : Fin k := ⟨t, htk⟩
    let s := k - (t + 1)
    have hk_split : k = t + (1 + s) := by omega
    let pre : Fin t → Fin n := fun q ↦ j ⟨q.1, by omega⟩
    let suf : Fin s → Fin n := fun q ↦ i ⟨t + 1 + q.1, by omega⟩
    have hpre : ∀ q : Fin t, (pre q).1 ≤ (j r₀).1 := fun q ↦
      hj (Fin.le_def.mpr (by dsimp [r₀]; omega))
    have hsuf_mono : StrictMono suf := fun q₁ q₂ hq ↦
      hi (Fin.lt_def.mpr (by dsimp; have : q₁.1 < q₂.1 := hq; omega))
    have hsuf : ∀ q : Fin s, (i r₀).1 < (suf q).1 := fun q ↦
      hi (Fin.lt_def.mpr (by dsimp [r₀]; omega))
    have hdecomp : ∀ (u : Fin k → Fin n),
        (∀ q : Fin t, u ⟨q.1, by omega⟩ = pre q) →
        (∀ q : Fin s, u ⟨t + 1 + q.1, by omega⟩ = suf q) →
        ∀ c : Fin (n + 1) → ℕ,
          (∏ r : Fin k, (c (u r).castSucc : ℝ)) =
            (∏ q : Fin t, (c (pre q).castSucc : ℝ)) *
              (c (u r₀).castSucc : ℝ) *
              (∏ q : Fin s, (c (suf q).castSucc : ℝ)) := by
      intro u hup hus c
      rw [← Fintype.prod_equiv (finCongr hk_split.symm)
        (fun q : Fin (t + (1 + s)) ↦ (c (u (finCongr hk_split.symm q)).castSucc : ℝ))
        (fun r : Fin k ↦ (c (u r).castSucc : ℝ))
        (fun _ ↦ rfl),
        Fin.prod_univ_add (a := t) (b := 1 + s),
        Fin.prod_univ_add (a := 1) (b := s),
        Fin.prod_univ_one]
      have hL : (∏ q : Fin t,
          (c (u (finCongr hk_split.symm ((q.castAdd (1 + s))))).castSucc : ℝ)) =
          ∏ q : Fin t, (c (pre q).castSucc : ℝ) :=
        Finset.prod_congr rfl fun q _ ↦ by
          have heq : finCongr hk_split.symm (q.castAdd (1 + s)) = ⟨q.1, by omega⟩ := Fin.ext rfl
          rw [heq, hup q]
      have hM : (c (u (finCongr hk_split.symm (((0 : Fin 1).castAdd s).natAdd t))).castSucc : ℝ) =
          (c (u r₀).castSucc : ℝ) := by
        have heq : finCongr hk_split.symm (((0 : Fin 1).castAdd s).natAdd t) = r₀ :=
          Fin.ext (by simp [r₀])
        rw [heq]
      have hR : (∏ q : Fin s,
          (c (u (finCongr hk_split.symm ((q.natAdd 1).natAdd t))).castSucc : ℝ)) =
          ∏ q : Fin s, (c (suf q).castSucc : ℝ) :=
        Finset.prod_congr rfl fun q _ ↦ by
          have heq : finCongr hk_split.symm ((q.natAdd 1).natAdd t) = ⟨t + 1 + q.1, by omega⟩ :=
            Fin.ext (by simp [add_assoc])
          rw [heq, hus q]
      rw [hL, hM, hR, ← mul_assoc]
    have hht_eq : ∀ c : Fin (n + 1) → ℕ,
        (∏ r : Fin k, (c (hybrid t r).castSucc : ℝ)) =
          (∏ q : Fin t, (c (pre q).castSucc : ℝ)) *
            (c (i r₀).castSucc : ℝ) *
            (∏ q : Fin s, (c (suf q).castSucc : ℝ)) := by
      intro c
      rw [hdecomp (hybrid t)
        (fun q ↦ by dsimp only [hybrid, pre]; simp only [q.isLt, ↓reduceIte])
        (fun q ↦ by
          dsimp only [hybrid, suf]
          have hnot : ¬ t + 1 + q.1 < t := by omega
          simp only [hnot, ↓reduceIte]) c]
      have hr0 : hybrid t r₀ = i r₀ := by
        dsimp only [hybrid, r₀]
        have hnot : ¬ t < t := lt_irrefl t
        simp only [hnot, ↓reduceIte]
      rw [hr0]
    have hht1_eq : ∀ c : Fin (n + 1) → ℕ,
        (∏ r : Fin k, (c (hybrid (t + 1) r).castSucc : ℝ)) =
          (∏ q : Fin t, (c (pre q).castSucc : ℝ)) *
            (c (j r₀).castSucc : ℝ) *
            (∏ q : Fin s, (c (suf q).castSucc : ℝ)) := by
      intro c
      rw [hdecomp (hybrid (t + 1))
        (fun q ↦ by
          dsimp only [hybrid, pre]
          have hlt : q.1 < t + 1 := Nat.lt_succ_of_lt q.isLt
          simp only [hlt, ↓reduceIte])
        (fun q ↦ by
          dsimp only [hybrid, suf]
          have hnot : ¬ t + 1 + q.1 < t + 1 := by omega
          simp only [hnot, ↓reduceIte]) c]
      have hr0 : hybrid (t + 1) r₀ = j r₀ := by
        dsimp only [hybrid, r₀]
        have hlt : t < t + 1 := Nat.lt_succ_self t
        simp only [hlt, ↓reduceIte]
      rw [hr0]
    simp_rw [hht_eq, hht1_eq]
    have hslide : ∀ d : ℕ, ∀ (x : Fin n), (j r₀).1 ≤ x.1 → x ≤ i r₀ →
        x.1 - (j r₀).1 = d →
        ∫ c, ((∏ q : Fin t, (c (pre q).castSucc : ℝ)) *
            (c x.castSucc : ℝ) *
            (∏ q : Fin s, (c (suf q).castSucc : ℝ))) ∂(excMeasure n) ≤
          ∫ c, ((∏ q : Fin t, (c (pre q).castSucc : ℝ)) *
            (c (j r₀).castSucc : ℝ) *
            (∏ q : Fin s, (c (suf q).castSucc : ℝ))) ∂(excMeasure n) := by
      intro d
      induction d with
      | zero =>
        intro x h1 h2 hd0
        have hxi : x.1 ≤ (i r₀).1 := h2
        have hxj : x = j r₀ := Fin.ext (by omega)
        rw [hxj]
      | succ d ih =>
        intro x h1 h2 hd
        have hx_pos : 1 ≤ x.1 := by omega
        let a := x.1 - 1
        have ha1 : a + 1 < n := by have := x.isLt; omega
        have hx_eq : x = ⟨a + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
        have ha_ge : (j r₀).1 ≤ a := by dsimp [a]; omega
        have ha_le : (⟨a, by omega⟩ : Fin n) ≤ i r₀ :=
          Fin.le_def.mpr (by have : x.1 ≤ (i r₀).1 := h2; dsimp [a]; omega)
        have hstep1 := integral_prod_prefix_step_le ha1 pre
          (fun q ↦ le_trans (hpre q) ha_ge) suf hsuf_mono
          (fun q ↦ by have hsq := hsuf q; have hxi : x.1 ≤ (i r₀).1 := h2; dsimp [a]; omega)
        rw [← hx_eq] at hstep1
        exact hstep1.trans (ih ⟨a, by omega⟩ ha_ge ha_le (by dsimp [a]; omega))
    exact hslide ((i r₀).1 - (j r₀).1) (i r₀) (hji r₀) le_rfl rfl
  have hwalk : ∀ t : ℕ, t ≤ k →
      ∫ c, (∏ r : Fin k, (c (i r).castSucc : ℝ)) ∂(excMeasure n) ≤
        ∫ c, (∏ r : Fin k, (c (hybrid t r).castSucc : ℝ)) ∂(excMeasure n) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : hybrid 0 = i := by funext r; simp [hybrid]
      rw [h0]
    | succ t ih =>
      intro htk
      exact (ih (by omega)).trans (hstep t (by omega))
  have hk_eq : hybrid k = j := by
    funext r
    simp [hybrid, r.isLt]
  have hfinal := hwalk k le_rfl
  rwa [hk_eq] at hfinal

/-- **Walk-sum majorization for distinct excursion step products**: for any pairwise distinct
indices `u : Fin k → Fin n` (`Function.Injective u`),
`(∏ r, ((u r).1 + 1)) * E_n[∏ r, X_{(u r).castSucc}] ≤
  E_n[∏ r, (S_{(u r).1 + 1} + ((u r).1 + 1))]`. -/
theorem prod_mul_integral_prod_le_integral_prod_centeredPoissonWalk_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n k : ℕ} {u : Fin k → Fin n}
    (hu : Function.Injective u) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) *
        ∫ ω, (∏ r : Fin k, (X (u r).castSucc ω : ℝ)) ∂(P[| excursionEvent X]) ≤
      ∫ ω, (∏ r : Fin k,
          ((centeredPoissonWalk X ((u r).1 + 1) ω + (((u r).1 + 1 : ℕ) : ℤ) : ℤ) : ℝ))
        ∂(P[| excursionEvent X]) := by
  let _ := hindep.isProbabilityMeasure
  have hXae : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hmap_cond : (P[| excursionEvent X]).map (fun ω i ↦ X i ω) = excMeasure n := by
    refine Measure.ext_of_measureReal_singleton fun c ↦ ?_
    rw [measureReal_def,
      Measure.map_apply_of_aemeasurable (hXae.mono_ac cond_absolutelyContinuous)
        (measurableSet_singleton c),
      ← measureReal_def, cond_excursion_real_preimage hindep hlaw {c}]
    rfl
  have hwalk_eq : ∀ (c : Fin (n + 1) → ℕ) (j : Fin n),
      ((walkPrefixSum (fun r : Fin (n + 1) ↦ (c r : ℤ) - 1) (j.1 + 1) +
        (((j.1 + 1 : ℕ) : ℤ)) : ℤ) : ℝ) =
      ∑ b ∈ Finset.Iic j, (c b.castSucc : ℝ) := fun c j ↦ by
    have hw := walkPrefixSum_centered_add_eq_sum_lt (by omega : j.1 + 1 ≤ n + 1) c
    have hsum_eq : (∑ s : Fin (n + 1) with s.1 < j.1 + 1, c s) =
        ∑ b ∈ Finset.Iic j, c b.castSucc := by
      symm
      refine Finset.sum_nbij (fun b : Fin n ↦ b.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro b hb; simp only [Finset.mem_Iic, Fin.le_def] at hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.lt_succ_of_le hb
      · intro b₁ _ b₂ _ h; exact Fin.castSucc_injective n h
      · intro s hs
        have hs_lt : s.1 < j.1 + 1 := (Finset.mem_filter.mp hs).2
        refine ⟨⟨s.1, by omega⟩, ?_, Fin.ext rfl⟩
        apply Finset.mem_Iic.mpr
        apply Fin.le_def.mpr
        change s.1 ≤ j.1
        omega
    have hcast : ((walkPrefixSum (fun r : Fin (n + 1) ↦ (c r : ℤ) - 1) (j.1 + 1) +
        (((j.1 + 1 : ℕ) : ℤ)) : ℤ) : ℝ) =
        ((∑ s : Fin (n + 1) with s.1 < j.1 + 1, c s : ℕ) : ℝ) := by
      exact_mod_cast hw
    rw [hcast, hsum_eq, Nat.cast_sum]
  have hpush_lhs :
      ∫ ω, (∏ r : Fin k, (X (u r).castSucc ω : ℝ)) ∂(P[| excursionEvent X]) =
      ∫ c, (∏ r : Fin k, (c (u r).castSucc : ℝ)) ∂(excMeasure n) := by
    rw [← hmap_cond,
      integral_map (hXae.mono_ac cond_absolutelyContinuous)
        Measurable.of_discrete.aestronglyMeasurable]
  have hpush_rhs :
      ∫ ω, (∏ r : Fin k,
          ((centeredPoissonWalk X ((u r).1 + 1) ω + (((u r).1 + 1 : ℕ) : ℤ) : ℤ) : ℝ))
        ∂(P[| excursionEvent X]) =
      ∫ c, (∏ r : Fin k, ∑ b ∈ Finset.Iic (u r), (c b.castSucc : ℝ)) ∂(excMeasure n) := by
    rw [← hmap_cond,
      integral_map (hXae.mono_ac cond_absolutelyContinuous)
        Measurable.of_discrete.aestronglyMeasurable]
    congr 1; ext ω; simp only [centeredPoissonWalk_def]
    refine Finset.prod_congr rfl fun r _ ↦ hwalk_eq (fun i ↦ X i ω) (u r)
  rw [hpush_lhs, hpush_rhs]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  have hkn : k ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective u hu
  let σ := Tuple.sort u
  let u' : Fin k → Fin n := u ∘ σ
  have hu'_mono : StrictMono u' :=
    (Tuple.monotone_sort u).strictMono_of_injective (hu.comp σ.injective)
  have hprod_u : (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) =
      ∏ r : Fin k, (((u' r).1 + 1 : ℕ) : ℝ) :=
    (Fintype.prod_equiv σ _ _ fun _ ↦ rfl).symm
  have hint_u : ∫ c, (∏ r : Fin k, (c (u r).castSucc : ℝ)) ∂(excMeasure n) =
      ∫ c, (∏ r : Fin k, (c (u' r).castSucc : ℝ)) ∂(excMeasure n) := by
    congr 1; ext c; exact (Fintype.prod_equiv σ _ _ fun _ ↦ rfl).symm
  have hint_rhs_u :
      ∫ c, (∏ r : Fin k, ∑ b ∈ Finset.Iic (u r), (c b.castSucc : ℝ)) ∂(excMeasure n) =
      ∫ c, (∏ r : Fin k, ∑ b ∈ Finset.Iic (u' r), (c b.castSucc : ℝ)) ∂(excMeasure n) := by
    congr 1; ext c; exact (Fintype.prod_equiv σ _ _ fun _ ↦ rfl).symm
  rw [hprod_u, hint_u, hint_rhs_u]
  let piSet : Finset (Fin k → Fin n) := Fintype.piFinset fun r : Fin k ↦ Finset.Iic (u' r)
  have hpi_card : (piSet.card : ℝ) = ∏ r : Fin k, (((u' r).1 + 1 : ℕ) : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fin.card_Iic, Nat.cast_add, Nat.cast_one]
  have hprod_sum : ∀ c : Fin (n + 1) → ℕ,
      (∏ r : Fin k, ∑ b ∈ Finset.Iic (u' r), (c b.castSucc : ℝ)) =
        ∑ b ∈ piSet, ∏ r : Fin k, (c (b r).castSucc : ℝ) := fun c ↦
    Finset.prod_univ_sum (fun r : Fin k ↦ Finset.Iic (u' r))
      (fun _ (b : Fin n) ↦ (c b.castSucc : ℝ))
  simp_rw [hprod_sum]
  rw [integral_finsetSum piSet fun _ _ ↦ integrable_excMeasure n _, ← hpi_card, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have hbu : ∀ r : Fin k, b r ≤ u' r := fun r ↦
    Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hb r)
  let τ := Tuple.sort b
  let b' : Fin k → Fin n := b ∘ τ
  have hb'_mono : Monotone b' := Tuple.monotone_sort b
  have hb'u : ∀ r : Fin k, b' r ≤ u' r := fun r ↦ by
    by_contra hlt
    rw [not_le] at hlt
    have himg_sub : (Finset.Ici r).image τ ⊆ Finset.Ioi r := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hry : r ≤ y := Finset.mem_Ici.mp hy
      have hchain : u' r < u' (τ y) :=
        lt_of_lt_of_le (hlt.trans_le (hb'_mono hry)) (hbu (τ y))
      refine Finset.mem_Ioi.mpr (lt_of_not_ge fun hle ↦ ?_)
      exact not_lt_of_ge (hu'_mono.monotone hle) hchain
    have hcard_le : (Finset.Ici r).card ≤ (Finset.Ioi r).card := by
      rw [← Finset.card_image_of_injective (Finset.Ici r) τ.injective]
      exact Finset.card_le_card himg_sub
    rw [Fin.card_Ici, Fin.card_Ioi] at hcard_le
    have hrk : r.1 < k := r.isLt
    omega
  have hprod_b : ∫ c, (∏ r : Fin k, (c (b r).castSucc : ℝ)) ∂(excMeasure n) =
      ∫ c, (∏ r : Fin k, (c (b' r).castSucc : ℝ)) ∂(excMeasure n) := by
    congr 1; ext c; exact (Fintype.prod_equiv τ _ _ fun _ ↦ rfl).symm
  rw [hprod_b]
  exact integral_prod_le_of_monotone_le hk1 hkn hu'_mono hb'_mono hb'u

end MonotonicityAndDomination

end Papers.arxiv_2108_08661
