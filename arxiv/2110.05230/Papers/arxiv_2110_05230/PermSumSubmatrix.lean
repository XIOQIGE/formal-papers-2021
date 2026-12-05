module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Ewan Davies, Ross J. Kang, "Packing list‐colorings", arXiv:2110.05230,
   https://arxiv.org/abs/2110.05230, DOI: https://doi.org/10.1002/rsa.21181. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05230.PermSumFibers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Perm

/-!
# Random Permutation Sum Submatrix and Zero-Transversal Bounds

This module proves the main submatrix and zero-transversal tail bounds of Section 7 of
*Packing list-colourings* (`listpack.tex:1068-1071`, `1127-1158`), using standard Lean axioms only:
- `lem_low_probability_nonzero_submatrix`: upper bound on the probability that a fixed `s × t`
  submatrix has no zero entries;
- `cor_low_probability_zerotransversal_sharp` and `cor_low_probability_zerotransversal`: repaired
  zero-transversal failure probability bounds for `0 < ε < 1`;
- `counterexample_cor_low_probability_zerotransversal`: refutation of the literal statement without
  `ε < 1` (at `ε = 4`).
-/

public section

namespace Papers.arxiv_2110_05230

open Finset MeasureTheory ProbabilityTheory Filter

section Helpers

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  let : DecidableEq α := Classical.decEq α
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma card_perm_eval_eq {k : ℕ} (j i : Fin k) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ j = i).card = (k - 1).factorial := by
  have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ j = i).card =
      Fintype.card (Equiv.Perm {x : Fin k // x ≠ j}) := by
    let e : {σ : Equiv.Perm (Fin k) // σ j = i} ≃
        ({x : Fin k // x ≠ j} ≃ {y : Fin k // y ≠ i}) :=
      { toFun := fun ⟨σ, hσ⟩ ↦
          { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, fun h ↦ hx (σ.injective (h.trans hσ.symm))⟩
            invFun := fun ⟨y, hy⟩ ↦ ⟨σ.symm y, fun h ↦ hy (by rw [← hσ, ← h, σ.apply_symm_apply])⟩
            left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (σ.apply_symm_apply y) }
        invFun := fun τ ↦
          ⟨{ toFun := fun x ↦ if hx : x = j then i else (τ ⟨x, hx⟩).1
             invFun := fun y ↦ if hy : y = i then j else (τ.symm ⟨y, hy⟩).1
             left_inv := fun x ↦ by
               by_cases hx : x = j
               · simp [hx]
               · have hne : (τ ⟨x, hx⟩).1 ≠ i := (τ ⟨x, hx⟩).2
                 simp [hx, hne]
             right_inv := fun y ↦ by
               by_cases hy : y = i
               · simp [hy]
               · have hne : (τ.symm ⟨y, hy⟩).1 ≠ j := (τ.symm ⟨y, hy⟩).2
                 simp [hy, hne] }, by simp⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ by
          apply Subtype.ext; ext x
          by_cases hx : x = j
          · simp [hx, hσ]
          · simp [hx]
        right_inv := fun τ ↦ by
          ext ⟨x, hx⟩; simp [hx] }
    have hcard_eq : Fintype.card {x : Fin k // x ≠ j} = Fintype.card {y : Fin k // y ≠ i} := by
      simp [Fintype.card_subtype_compl]
    have h1 := Fintype.card_congr e
    have h2 : Fintype.card ({x : Fin k // x ≠ j} ≃ {y : Fin k // y ≠ i}) =
        Fintype.card (Equiv.Perm {x : Fin k // x ≠ j}) := by
      let e2 : {x : Fin k // x ≠ j} ≃ {y : Fin k // y ≠ i} := Fintype.equivOfCardEq hcard_eq
      exact Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e2.symm)
    rw [← Fintype.card_subtype]
    exact h1.trans h2
  rw [hbij, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_subtype_eq]

private lemma piFinset_real_forall {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Finset α) (hUne : ∀ r, (U r).Nonempty) (S : Finset ι)
    (p : ι → α → Prop) [∀ r, DecidablePred (p r)] :
    (@Measure.uniformOfFinset (ι → α) ⊤ (Fintype.piFinset U)).real {x | ∀ r ∈ S, p r (x r)} =
      ∏ r ∈ S, (((U r).filter (p r)).card : ℝ) / ((U r).card : ℝ) := by
  let _ : MeasurableSpace (ι → α) := ⊤
  have _ : MeasurableSingletonClass (ι → α) := ⟨fun _ ↦ trivial⟩
  rw [Measure.real, Measure.uniformOfFinset_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hfilt_eq : (Fintype.piFinset U).filter (fun x ↦ x ∈ {y | ∀ r ∈ S, p r (y r)}) =
      Fintype.piFinset (fun r ↦ if r ∈ S then (U r).filter (p r) else U r) := by
    ext x
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset]
    constructor
    · intro ⟨hx, hp⟩ r; split_ifs with hr
      · exact Finset.mem_filter.mpr ⟨hx r, hp r hr⟩
      · exact hx r
    · intro h
      refine ⟨fun r ↦ ?_, fun r hr ↦ ?_⟩
      · have hr' := h r; split_ifs at hr' with hr
        · exact (Finset.mem_filter.mp hr').1
        · exact hr'
      · have hr' := h r; simp only [hr, ↓reduceIte] at hr'; exact (Finset.mem_filter.mp hr').2
  trans ((Fintype.piFinset (fun r ↦ if r ∈ S then (U r).filter (p r) else U r)).card : ℝ) /
      ((Fintype.piFinset U).card : ℝ)
  · congr 3; rw [← hfilt_eq]; ext x; simp only [Finset.mem_filter]
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  push_cast
  rw [← Finset.prod_div_distrib]
  have hterm : ∀ r : ι,
      (((if r ∈ S then (U r).filter (p r) else U r).card : ℝ) / ((U r).card : ℝ)) =
      if r ∈ S then (((U r).filter (p r)).card : ℝ) / ((U r).card : ℝ) else 1 := by
    intro r; split_ifs with hr
    · rfl
    · exact div_self (Nat.cast_ne_zero.mpr (hUne r).card_pos.ne')
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1; ext r; simp

end Helpers

section SubmatrixBound

/-- **Lemma `lem:low_probability_nonzero_l*msubmatrix_sumpartialpermutations_l`**
(`listpack.tex:1127-1131`): for every `ε > 0`, for all sufficiently large `k`, every `n : ℕ`,
every fixed `s × t` submatrix `S × T` with `t ≤ s` and `t ≤ k / 4`, and every `δ ∈ [0, 1]`,
the probability that all entries of `sumPermMatrix k n π` on `S × T` are nonzero is at most
`2 * t * exp(-δ^2 / 3 * s * n / k) +
  (2 * exp(-δ^2 / 12 * (1 - δ / 3) * s * n / k) +
    exp(-s * exp(-(1 + ε / 3) * (1 + δ) * n / k))) ^ t`. -/
theorem lem_low_probability_nonzero_submatrix {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ {k : ℕ}, K₀ ≤ k →
      ∀ (n : ℕ) (S T : Finset (Fin k)) {δ : ℝ},
        0 ≤ δ → δ ≤ 1 → T.card ≤ S.card → T.card ≤ k / 4 →
        (uniformPermTupleMeasure k n).real
            {π | ∀ i ∈ S, ∀ j ∈ T, sumPermMatrix k n π i j ≠ 0} ≤
          2 * (T.card : ℝ) * Real.exp (-(δ ^ 2 / 3) * ((S.card : ℝ) * n / k)) +
            (2 * Real.exp (-(δ ^ 2 / 12) * (1 - δ / 3) * ((S.card : ℝ) * n / k)) +
              Real.exp (-(S.card : ℝ) *
                Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k))) ^ T.card := by
  let M₀ : ℕ := Nat.ceil (3 / ε) + 2
  refine ⟨max 4 (2 * M₀), fun {k} hk n S T {δ} hδ0 hδ1 hTS ht4 ↦ ?_⟩
  let _ : MeasurableSpace (Fin n → Equiv.Perm (Fin k)) := ⊤
  have _ : MeasurableSingletonClass (Fin n → Equiv.Perm (Fin k)) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (uniformPermTupleMeasure k n) :=
    uniformPermTupleMeasure_isProbabilityMeasure k n
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk
  have h2M₀ : 2 * M₀ ≤ k := le_trans (le_max_right _ _) hk
  by_cases hTempty : T = ∅
  · subst hTempty
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, pow_zero, zero_add]
    exact measureReal_le_one
  · have hs1 : 1 ≤ S.card :=
      le_trans (Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hTempty)) hTS
    have hpow : Real.exp (-(1 + ε / 3)) ≤
        (1 - 1 / ((k - (T.card - 1) : ℕ) : ℝ)) ^ (k - (T.card - 1)) := by
      set m : ℕ := k - (T.card - 1)
      have hm_ge : M₀ ≤ m := by omega
      have hm2 : 2 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hb_pos : 0 < 1 - 1 / (m : ℝ) := by
        rw [sub_pos, div_lt_one hm_pos]
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hceil : 3 / ε ≤ (m : ℝ) - 1 := by
        have h1 : (Nat.ceil (3 / ε) : ℝ) ≤ (m : ℝ) - 1 := by
          have : Nat.ceil (3 / ε) + 1 ≤ m := by omega
          have : (Nat.ceil (3 / ε) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        exact (Nat.le_ceil (3 / ε)).trans h1
      have hinv : 1 / ((m : ℝ) - 1) ≤ ε / 3 := by
        rw [div_le_div_iff₀ hm1_pos (by norm_num : (0 : ℝ) < 3)]
        have := (div_le_iff₀ hε).mp hceil
        linarith
      have hy : 1 - 1 / (m : ℝ) = ((m : ℝ) / ((m : ℝ) - 1))⁻¹ := by
        field_simp
      have hlog_ge : -(1 / ((m : ℝ) - 1)) ≤ Real.log (1 - 1 / (m : ℝ)) := by
        rw [hy, Real.log_inv]
        have hle := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        have hsub : (m : ℝ) / ((m : ℝ) - 1) - 1 = 1 / ((m : ℝ) - 1) := by field_simp; ring
        linarith
      rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos hb_pos m), Real.log_exp, Real.log_pow]
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hm_pos.le
      have hfrac : (m : ℝ) * -(1 / ((m : ℝ) - 1)) = -(1 + 1 / ((m : ℝ) - 1)) := by
        field_simp; ring
      linarith
    let B : ℝ := 2 * Real.exp (-(δ ^ 2 / 12) * (1 - δ / 3) * ((S.card : ℝ) * n / k)) +
      Real.exp (-(S.card : ℝ) * Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k))
    have hB_nonneg : 0 ≤ B := by positivity
    let Tall : Set (Fin n → Equiv.Perm (Fin k)) := ⋂ j ∈ T, colSumEvent k n S j δ
    have hind : ∀ C : Finset (Fin k), C ⊆ T →
        (uniformPermTupleMeasure k n).real ((⋂ j ∈ C, colNonzeroEvent k n S j) ∩ Tall) ≤
          B ^ C.card := by
      intro C
      induction C using Finset.induction_on with
      | empty => intro _; simp only [Finset.card_empty, pow_zero]; exact measureReal_le_one
      | insert j C hjC ih =>
        intro hCT
        have hjT : j ∈ T := hCT (Finset.mem_insert_self j C)
        have hC_sub : C ⊆ T.erase j := fun c hc ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hjC (h ▸ hc), hCT (Finset.mem_insert_of_mem hc)⟩
        have ihC := ih (fun c hc ↦ hCT (Finset.mem_insert_of_mem hc))
        rw [Finset.card_insert_of_notMem hjC, pow_succ']
        let A := (⋂ c ∈ T.erase j, colSumEvent k n S c δ) ∩ (⋂ c ∈ C, colNonzeroEvent k n S c)
        have hAT_eq : A ∩ colSumEvent k n S j δ = (⋂ c ∈ C, colNonzeroEvent k n S c) ∩ Tall := by
          ext π; simp only [A, Tall, Set.mem_inter_iff, Set.mem_iInter]
          refine ⟨fun ⟨⟨hTer, hQC⟩, hTj⟩ ↦ ⟨hQC, fun c hc ↦ ?_⟩,
            fun ⟨hQC, hTall⟩ ↦
              ⟨⟨fun c hc ↦ hTall c (Finset.mem_of_mem_erase hc), hQC⟩, hTall j hjT⟩⟩
          by_cases hcj : c = j
          · exact hcj ▸ hTj
          · exact hTer c (Finset.mem_erase.mpr ⟨hcj, hc⟩)
        have hQAT_eq : colNonzeroEvent k n S j ∩ (A ∩ colSumEvent k n S j δ) =
            (⋂ c ∈ insert j C, colNonzeroEvent k n S c) ∩ Tall := by
          rw [hAT_eq]; ext π; simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
          exact ⟨fun ⟨hjQ, hQC, hTall⟩ ↦ ⟨fun c hc ↦ hc.elim (fun h ↦ h ▸ hjQ) (hQC c), hTall⟩,
            fun ⟨hQ, hTall⟩ ↦ ⟨hQ j (Or.inl rfl), fun c hc ↦ hQ c (Or.inr hc), hTall⟩⟩
        rw [← hQAT_eq]
        by_cases hpos : 0 < (uniformPermTupleMeasure k n).real (A ∩ colSumEvent k n S j δ)
        · have hA_pos : 0 < (uniformPermTupleMeasure k n).real A :=
            lt_of_lt_of_le hpos (measureReal_mono Set.inter_subset_left)
          have hrel := clm_relationProbabilities_sharp (P := uniformPermTupleMeasure k n)
            (Q := colNonzeroEvent k n S j) (A := A) (T := colSumEvent k n S j δ) trivial hpos
          have hQ_div := (div_le_iff₀ hA_pos).mpr
            (clm_probQiconditionally (n := n) hjT hC_sub hs1 ht4 hδ0 hpow)
          have hT_div := (div_le_iff₀ hA_pos).mpr
            (clm_probTiconditionally (n := n) hjT hC_sub ht4 hδ0 hδ1)
          have hmul := (div_le_iff₀ hpos).mp (show _ ≤ B by dsimp only [B]; linarith)
          exact hmul.trans (by rw [hAT_eq]; exact mul_le_mul_of_nonneg_left ihC hB_nonneg)
        · have hzero : (uniformPermTupleMeasure k n).real (A ∩ colSumEvent k n S j δ) = 0 :=
            le_antisymm (not_lt.mp hpos) measureReal_nonneg
          exact ((measureReal_mono Set.inter_subset_right).trans hzero.le).trans
            (mul_nonneg hB_nonneg (pow_nonneg hB_nonneg _))
    have hQall_eq : {π | ∀ i ∈ S, ∀ j ∈ T, sumPermMatrix k n π i j ≠ 0} =
        ⋂ j ∈ T, colNonzeroEvent k n S j := by
      ext π; simp only [Set.mem_ofPred_eq, Set.mem_iInter, colNonzeroEvent_def]
      exact ⟨fun h j hj i hi ↦ h i hi j hj, fun h i hi j hj ↦ h j hj i hi⟩
    have hTall_compl : (uniformPermTupleMeasure k n).real Tallᶜ ≤
        2 * (T.card : ℝ) * Real.exp (-(δ ^ 2 / 3) * ((S.card : ℝ) * n / k)) := by
      rw [show Tallᶜ = ⋃ j ∈ T, (colSumEvent k n S j δ)ᶜ by ext π; simp [Tall]]
      calc (uniformPermTupleMeasure k n).real (⋃ j ∈ T, (colSumEvent k n S j δ)ᶜ)
          ≤ ∑ j ∈ T, (uniformPermTupleMeasure k n).real (colSumEvent k n S j δ)ᶜ :=
            measureReal_biUnion_finset_le T _
        _ ≤ ∑ _j ∈ T, 2 * Real.exp (-(δ ^ 2 / 3) * ((S.card : ℝ) * n / k)) :=
            Finset.sum_le_sum fun j _ ↦ prob_compl_colSumEvent_le (by omega) S j hδ0 hδ1
        _ = 2 * (T.card : ℝ) * Real.exp (-(δ ^ 2 / 3) * ((S.card : ℝ) * n / k)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hQall_eq]
    calc (uniformPermTupleMeasure k n).real (⋂ j ∈ T, colNonzeroEvent k n S j)
        ≤ (uniformPermTupleMeasure k n).real
            (((⋂ j ∈ T, colNonzeroEvent k n S j) ∩ Tall) ∪ Tallᶜ) :=
          measureReal_mono fun π hπ ↦ by by_cases hT : π ∈ Tall <;> simp [hπ, hT]
      _ ≤ (uniformPermTupleMeasure k n).real ((⋂ j ∈ T, colNonzeroEvent k n S j) ∩ Tall) +
            (uniformPermTupleMeasure k n).real Tallᶜ := measureReal_union_le _ _
      _ ≤ 2 * (T.card : ℝ) * Real.exp (-(δ ^ 2 / 3) * ((S.card : ℝ) * n / k)) + B ^ T.card := by
          linarith [hind T Subset.rfl, hTall_compl]

end SubmatrixBound

section ZeroTransversalBounds

private lemma not_hasZeroTransversal_iff_exists_nonzero_submatrix_eq {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℕ) :
    ¬ HasZeroTransversal M ↔
      ∃ S T : Finset (Fin k), S.card + T.card = k + 1 ∧
        ∀ i ∈ S, ∀ j ∈ T, M i j ≠ 0 := by
  let A : Matrix (Fin k) (Fin k) ℕ := fun i j ↦ if M i j = 0 then 1 else 0
  have hbin : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ by
    dsimp only [A]; split_ifs <;> simp
  have hiff : HasZeroTransversal M ↔ HasOneTransversal A := by
    rw [hasZeroTransversal_iff, hasOneTransversal_iff]
    dsimp only [A]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, fun i ↦ by simp [hσ i]⟩,
      fun ⟨σ, hσ⟩ ↦ ⟨σ, fun i ↦ by
        specialize hσ i; by_cases h : M i (σ i) = 0
        · exact h
        · simp [h] at hσ⟩⟩
  rw [hiff, not_hasOneTransversal_iff_exists_zero_submatrix hbin, Fintype.card_fin]
  have hA0 : ∀ i j, A i j = 0 ↔ M i j ≠ 0 := fun i j ↦ by
    dsimp only [A]; split_ifs with h <;> simp [h]
  simp_rw [hA0]
  constructor
  · rintro ⟨S, T, hcard, hnz⟩
    have hle : k + 1 - T.card ≤ S.card := by
      have hT : T.card ≤ k := by simpa using Finset.card_le_univ T
      omega
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hle
    have hT : T.card ≤ k := by simpa using Finset.card_le_univ T
    exact ⟨S', T, by omega, fun i hi j hj ↦ hnz i (hS'sub hi) j hj⟩
  · rintro ⟨S, T, hcard, hnz⟩
    exact ⟨S, T, by omega, hnz⟩

private lemma choose_le_pow (k r : ℕ) : Nat.choose k r ≤ k ^ r := by
  have h1 : r.factorial * Nat.choose k r = k.descFactorial r :=
    (Nat.descFactorial_eq_factorial_mul_choose k r).symm
  have h2 : k.descFactorial r ≤ k ^ r := Nat.descFactorial_le_pow k r
  have h3 : 1 ≤ r.factorial := Nat.factorial_pos r
  nlinarith

private lemma choose_mul_choose_le_pow {k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (htk : t ≤ k) :
    Nat.choose k t * Nat.choose k (k + 1 - t) ≤ k ^ (2 * t) := by
  have hsymm : Nat.choose k (k + 1 - t) = Nat.choose k (t - 1) := by
    rw [show k + 1 - t = k - (t - 1) by omega]
    exact Nat.choose_symm (by omega)
  rw [hsymm]
  calc Nat.choose k t * Nat.choose k (t - 1)
      ≤ k ^ t * k ^ (t - 1) := Nat.mul_le_mul (choose_le_pow k t) (choose_le_pow k (t - 1))
    _ ≤ k ^ t * k ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))
    _ = k ^ (2 * t) := by rw [← pow_add, two_mul]

private lemma geom_sum_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, r ^ t ≤ r / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1mr]
  have hid : (∑ t ∈ Finset.Icc 1 m, r ^ t) * (1 - r) = r - r ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), add_mul, ih]
      ring
  rw [hid]
  linarith [pow_nonneg hr0 (m + 1)]

private lemma eventually_log_le_mul_rpow {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ c * (n : ℝ) ^ β := by
  have h := (isLittleO_log_rpow_atTop hβ).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2] with n hn hn2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hrpow0 : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg (by positivity) β
  simpa [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hrpow0] using hn

private lemma eventually_le_rpow_nat (C : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ β :=
  ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

private lemma eventually_le_log_nat (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

private lemma inner_base_le_exp_neg_rpow {ε α γ δ : ℝ} {n k s : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hn1 : 1 ≤ n) (hk_pos : (0 : ℝ) < k)
    (hlog_pos : 0 < Real.log (n : ℝ))
    (hα : α = (ε / 2) / (1 + ε / 2)) (hγ : γ = (α - ε / 3) / 2)
    (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_bound : 1 + δ ≤ (1 + ε) / ((1 + ε / 3) * (1 + ε / 2)))
    (hδ_sq : δ ^ 2 = 1 / Real.sqrt (Real.log (n : ℝ)))
    (hk_ge_real : (1 + ε) * (n : ℝ) / Real.log (n : ℝ) ≤ (k : ℝ))
    (hlog4_le : Real.log 4 ≤ (n : ℝ) ^ (ε / 3))
    (hlog2_le : Real.log 2 ≤ (n : ℝ) ^ (ε / 3))
    (hlog_gamma : Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ γ)
    (hn_over_sqrt : (n : ℝ) ^ (1 / 3 : ℝ) * 100 ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))
    (hs : (k : ℝ) / 2 ≤ (s : ℝ)) :
    2 * Real.exp (-(δ ^ 2 / 12) * (1 - δ / 3) * ((s : ℝ) * n / k)) +
      Real.exp (-(s : ℝ) * Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k)) ≤
    Real.exp (-(n : ℝ) ^ (ε / 3)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnε3_le_n13 : (n : ℝ) ^ (ε / 3) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
  have hterm1 : 2 * Real.exp (-(δ ^ 2 / 12) * (1 - δ / 3) * ((s : ℝ) * n / k)) ≤
      (1 / 2 : ℝ) * Real.exp (-(n : ℝ) ^ (ε / 3)) := by
    rw [show (1 / 2 : ℝ) * Real.exp (-(n : ℝ) ^ (ε / 3)) =
      2 * Real.exp (-((n : ℝ) ^ (ε / 3) + Real.log 4)) by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 4), Real.exp_log (by norm_num)]; ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hsk : (1 / 2 : ℝ) ≤ (s : ℝ) / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
    have hcoeff : (1 / 30 : ℝ) ≤ (1 / 12 : ℝ) * (1 - δ / 3) * ((s : ℝ) / (k : ℝ)) := by nlinarith
    have hrate : (1 / 30 : ℝ) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ≤
        (δ ^ 2 / 12) * (1 - δ / 3) * ((s : ℝ) * n / k) := by
      rw [hδ_sq]
      have hrw1 : (1 / Real.sqrt (Real.log (n : ℝ)) / 12) * (1 - δ / 3) * ((s : ℝ) * n / k) =
          ((1 / 12 : ℝ) * (1 - δ / 3) * ((s : ℝ) / (k : ℝ))) *
            ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by ring
      rw [hrw1]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hneg : -(δ ^ 2 / 12) * (1 - δ / 3) * ((s : ℝ) * n / k) =
        -((δ ^ 2 / 12) * (1 - δ / 3) * ((s : ℝ) * n / k)) := by ring
    have hn13_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn_pos.le _
    linarith
  have hterm2 : Real.exp (-(s : ℝ) * Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k)) ≤
      (1 / 2 : ℝ) * Real.exp (-(n : ℝ) ^ (ε / 3)) := by
    rw [show (1 / 2 : ℝ) * Real.exp (-(n : ℝ) ^ (ε / 3)) =
      Real.exp (-((n : ℝ) ^ (ε / 3) + Real.log 2)) by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]; ring]
    refine Real.exp_le_exp.mpr ?_
    have hprod_le : (1 + ε / 3) * (1 + δ) / (1 + ε) ≤ 1 / (1 + ε / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hδ_bound
        (by positivity : 0 ≤ (1 + ε / 3) * (1 + ε / 2))
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    have hexp_ge : (n : ℝ) ^ (-(1 / (1 + ε / 2))) ≤
        Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hnk : (n : ℝ) / (k : ℝ) ≤ Real.log (n : ℝ) / (1 + ε) := by
        rw [div_le_div_iff₀ hk_pos (by positivity : 0 < 1 + ε)]
        have := (div_le_iff₀ hlog_pos).mp hk_ge_real
        linarith
      have h1 : (1 + ε / 3) * (1 + δ) * ((n : ℝ) / (k : ℝ)) ≤
          ((1 + ε / 3) * (1 + δ) / (1 + ε)) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hnk (by positivity : 0 ≤ (1 + ε / 3) * (1 + δ))
        linarith [show (1 + ε / 3) * (1 + δ) * (Real.log (n : ℝ) / (1 + ε)) =
          ((1 + ε / 3) * (1 + δ) / (1 + ε)) * Real.log (n : ℝ) by ring]
      have h2 : ((1 + ε / 3) * (1 + δ) / (1 + ε)) * Real.log (n : ℝ) ≤
          (1 / (1 + ε / 2)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hprod_le hlog_pos.le
      have hrw : -(1 + ε / 3) * (1 + δ) * (n : ℝ) / k =
          -((1 + ε / 3) * (1 + δ) * ((n : ℝ) / (k : ℝ))) := by ring
      rw [hrw]; linarith
    have hs_ge : (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ (s : ℝ) := by
      have h1 : (n : ℝ) / (2 * Real.log (n : ℝ)) ≤
          (1 + ε) * (n : ℝ) / (2 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith
      linarith [show (1 + ε) * (n : ℝ) / (2 * Real.log (n : ℝ)) =
        ((1 + ε) * (n : ℝ) / Real.log (n : ℝ)) / 2 by ring]
    have hprod_ge : (n : ℝ) ^ α / (2 * Real.log (n : ℝ)) ≤
        (s : ℝ) * Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k) := by
      have h1 := mul_le_mul hs_ge hexp_ge (Real.rpow_nonneg hn_pos.le _) (by positivity)
      have hne : (1 : ℝ) + -(1 / (1 + ε / 2)) ≠ 0 := by
        have hlt : 1 / (1 + ε / 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have h2 : (n : ℝ) / (2 * Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 / (1 + ε / 2))) =
          (n : ℝ) ^ α / (2 * Real.log (n : ℝ)) := by
        rw [div_mul_eq_mul_div, ← Real.rpow_one_add' hn_pos.le hne]
        congr 2; rw [hα]; field_simp; ring
      linarith
    have hα_gt : ε / 3 < α := by
      rw [hα, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε / 2)]; nlinarith
    have hfinal : (n : ℝ) ^ (ε / 3) + Real.log 2 ≤ (n : ℝ) ^ α / (2 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * Real.log (n : ℝ))]
      have h1 : ((n : ℝ) ^ (ε / 3) + Real.log 2) * (2 * Real.log (n : ℝ)) ≤
          (2 * (n : ℝ) ^ (ε / 3)) * ((1 / 2 : ℝ) * (n : ℝ) ^ γ) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have h2 : (2 * (n : ℝ) ^ (ε / 3)) * ((1 / 2 : ℝ) * (n : ℝ) ^ γ) =
          (n : ℝ) ^ (ε / 3 + γ) := by
        rw [show (2 * (n : ℝ) ^ (ε / 3)) * ((1 / 2 : ℝ) * (n : ℝ) ^ γ) =
          (n : ℝ) ^ (ε / 3) * (n : ℝ) ^ γ by ring, ← Real.rpow_add hn_pos]
      have h3 : (n : ℝ) ^ (ε / 3 + γ) ≤ (n : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le h1n (by rw [hγ]; linarith)
      linarith
    linarith
  linarith

private lemma tail_pieces_bounds {ε : ℝ} {n k : ℕ}
    (hε1 : ε < 1) (hn4 : 4 ≤ n) (hk16 : 16 ≤ k)
    (hlog_pos : 0 < Real.log (n : ℝ))
    (hlog2 : max 100 ((36 * Real.log 4) ^ 2) ≤ Real.log (n : ℝ))
    (hrpowε3 : max (8 * Real.log 4 + Real.log 40 + 8)
      (max (Real.log 2) (Real.log 80 + Real.log 4)) ≤ (n : ℝ) ^ (ε / 3))
    (hlogε3 : Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (ε / 3))
    (hk_le_real : (k : ℝ) ≤ 3 * (n : ℝ) / Real.log (n : ℝ))
    (hk_le_n : (k : ℝ) ≤ (n : ℝ))
    (hn_over_sqrt : (n : ℝ) ^ (1 / 3 : ℝ) * 100 ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) :
    let E1 : ℝ := 2 * (k : ℝ) * Real.exp (-(n : ℝ) / (6 * Real.sqrt (Real.log (n : ℝ))))
    let E2 : ℝ := Real.exp (-(n : ℝ) ^ (ε / 3))
    let r : ℝ := (k : ℝ) ^ 2 * E2
    (∑ t ∈ Finset.Icc 1 (k / 4), r ^ t ≤ (5 / 4 : ℝ) * r) ∧
      ((4 : ℝ) ^ k * E1 < (0.025 : ℝ) * r) ∧
      ((4 : ℝ) ^ k * E2 ^ (k / 4) < (0.025 : ℝ) * r) := by
  dsimp only
  set E1 : ℝ := 2 * (k : ℝ) * Real.exp (-(n : ℝ) / (6 * Real.sqrt (Real.log (n : ℝ))))
  set E2 : ℝ := Real.exp (-(n : ℝ) ^ (ε / 3))
  set r : ℝ := (k : ℝ) ^ 2 * E2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnε3_le_n13 : (n : ℝ) ^ (ε / 3) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 5 := by
    have hlog5_le2 : Real.log 5 ≤ 2 := by
      have hlt : (5 : ℝ) ≤ Real.exp 2 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr hlt
    have h8_le : (8 : ℝ) ≤ (n : ℝ) ^ (ε / 3) := by
      have := le_trans (le_max_left _ _) hrpowε3
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have : 0 ≤ Real.log 40 := Real.log_nonneg (by norm_num)
      linarith
    have hlog21 : Real.log 5 + 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 3) := by linarith
    have h5k : 5 * (k : ℝ) ^ 2 ≤ Real.exp ((n : ℝ) ^ (ε / 3)) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      calc Real.log (5 * (k : ℝ) ^ 2)
          ≤ Real.log (5 * (n : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) (by nlinarith)
        _ = Real.log 5 + 2 * Real.log (n : ℝ) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
        _ ≤ (n : ℝ) ^ (ε / 3) := hlog21
    dsimp only [r, E2]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hgeom : ∑ t ∈ Finset.Icc 1 (k / 4), r ^ t ≤ (5 / 4 : ℝ) * r := by
    have h1 := geom_sum_Icc_le hr_pos.le (by linarith) (k / 4)
    have h2 : r / (1 - r) ≤ r / (4 / 5 : ℝ) :=
      div_le_div_of_nonneg_left hr_pos.le (by norm_num) (by linarith)
    linarith
  have hE1_total : (4 : ℝ) ^ k * E1 < (0.025 : ℝ) * r := by
    have hk_le_k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
    have h80 : (4 : ℝ) ^ k * (2 * Real.exp (-(n : ℝ) / (6 * Real.sqrt (Real.log (n : ℝ))))) <
        (0.025 : ℝ) * E2 := by
      have hpos_lhs :
          0 < (4 : ℝ) ^ k * (2 * Real.exp (-(n : ℝ) / (6 * Real.sqrt (Real.log (n : ℝ))))) := by
        positivity
      have hpos_rhs : 0 < (0.025 : ℝ) * E2 := by positivity
      rw [← Real.log_lt_log_iff hpos_lhs hpos_rhs]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hlog80 : Real.log 2 - Real.log (0.025 : ℝ) = Real.log 80 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      have h1 : (k : ℝ) * Real.log 4 ≤ (n : ℝ) / (12 * Real.sqrt (Real.log (n : ℝ))) := by
        have hsq_ge : 36 * Real.log 4 ≤ Real.sqrt (Real.log (n : ℝ)) := by
          have := le_trans (le_max_right _ _) hlog2
          have h := Real.sqrt_le_sqrt this
          rwa [Real.sqrt_sq (by positivity : 0 ≤ 36 * Real.log 4)] at h
        have hsq_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
        have hmul1 : (k : ℝ) * Real.log 4 ≤ 3 * Real.log 4 * ((n : ℝ) / Real.log (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hk_le_real
            (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
          linarith [show 3 * (n : ℝ) / Real.log (n : ℝ) * Real.log 4 =
            3 * Real.log 4 * ((n : ℝ) / Real.log (n : ℝ)) by ring]
        have hmul2 : 3 * Real.log 4 * ((n : ℝ) / Real.log (n : ℝ)) ≤
            (n : ℝ) / (12 * Real.sqrt (Real.log (n : ℝ))) := by
          rw [show 3 * Real.log 4 * ((n : ℝ) / Real.log (n : ℝ)) =
            (3 * Real.log 4 * (n : ℝ)) / Real.log (n : ℝ) by ring,
            div_le_div_iff₀ hlog_pos (by positivity)]
          have hsq :
              Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
            Real.mul_self_sqrt hlog_pos.le
          nlinarith [mul_le_mul_of_nonneg_right hsq_ge hsq_pos.le]
        linarith
      have h2 :
          Real.log 80 + (n : ℝ) ^ (ε / 3) < (n : ℝ) / (12 * Real.sqrt (Real.log (n : ℝ))) := by
        have hlog80_le : Real.log 80 ≤ (n : ℝ) ^ (ε / 3) := by
          have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hrpowε3)
          linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
        have hrw12 : (n : ℝ) / (12 * Real.sqrt (Real.log (n : ℝ))) =
            (1 / 12 : ℝ) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by ring
        have : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
        linarith
      have hneg6 : -(n : ℝ) / (6 * Real.sqrt (Real.log (n : ℝ))) =
          -2 * ((n : ℝ) / (12 * Real.sqrt (Real.log (n : ℝ)))) := by ring
      linarith
    have hmul := mul_lt_mul_of_pos_left h80 hk_pos
    have hmul2 : (k : ℝ) * ((0.025 : ℝ) * E2) ≤ (0.025 : ℝ) * r := by
      dsimp only [r]; nlinarith [Real.exp_pos (-(n : ℝ) ^ (ε / 3))]
    have hrw : (4 : ℝ) ^ k * E1 =
        (k : ℝ) *
          ((4 : ℝ) ^ k * (2 * Real.exp (-(n : ℝ) / (6 * Real.sqrt (Real.log (n : ℝ)))))) := by
      dsimp only [E1]; ring
    linarith
  have hLarge_total : (4 : ℝ) ^ k * E2 ^ (k / 4) < (0.025 : ℝ) * r := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    have hsub : (4 : ℝ) ^ k * E2 ^ (k / 4) < (0.025 : ℝ) * E2 := by
      have hpos_lhs : 0 < (4 : ℝ) ^ k * E2 ^ (k / 4) := by positivity
      have hpos_rhs : 0 < (0.025 : ℝ) * E2 := by positivity
      rw [← Real.log_lt_log_iff hpos_lhs hpos_rhs]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hlog40 : -Real.log (0.025 : ℝ) = Real.log 40 := by
        rw [← Real.log_inv]; norm_num
      have hdiv_ge : (k : ℝ) / 8 + 1 ≤ ((k / 4 : ℕ) : ℝ) := by
        have : k + 8 ≤ 8 * (k / 4) := by omega
        have : (k : ℝ) + 8 ≤ 8 * ((k / 4 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hne_ge : 8 * Real.log 4 + Real.log 40 + 8 ≤ (n : ℝ) ^ (ε / 3) :=
        le_trans (le_max_left _ _) hrpowε3
      have hlog40_nonneg : 0 ≤ Real.log 40 := Real.log_nonneg (by norm_num)
      have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hmul :
          ((k : ℝ) / 8 + 1) * (n : ℝ) ^ (ε / 3) ≤ ((k / 4 : ℕ) : ℝ) * (n : ℝ) ^ (ε / 3) :=
        mul_le_mul_of_nonneg_right hdiv_ge (by positivity)
      have h1 : (k : ℝ) * Real.log 4 + Real.log 40 + (n : ℝ) ^ (ε / 3) <
          ((k : ℝ) / 8 + 1) * (n : ℝ) ^ (ε / 3) := by
        have : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
        nlinarith
      linarith
    have hmul : (0.025 : ℝ) * E2 ≤ (0.025 : ℝ) * r := by
      dsimp only [r]; nlinarith [Real.exp_pos (-(n : ℝ) ^ (ε / 3))]
    linarith
  exact ⟨hgeom, hE1_total, hLarge_total⟩

private lemma smallPairs_sum_le {k : ℕ} (hk : 1 ≤ k) (E2 : ℝ) (hE2 : 0 ≤ E2) :
    let AllPairs : Finset (Finset (Fin k) × Finset (Fin k)) :=
      Finset.univ.filter fun p ↦ p.1.card + p.2.card = k + 1 ∧ p.2.card ≤ p.1.card
    let SmallPairs := AllPairs.filter fun p ↦ p.2.card ≤ k / 4
    ∑ p ∈ SmallPairs, E2 ^ p.2.card ≤
      ∑ t ∈ Finset.Icc 1 (k / 4), ((k : ℝ) ^ 2 * E2) ^ t := by
  intro AllPairs SmallPairs
  have hmap : ∀ p ∈ SmallPairs, p.2.card ∈ Finset.Icc 1 (k / 4) := fun p hp ↦ by
    have hAll := (Finset.mem_filter.mp hp).1
    have hcard := (Finset.mem_filter.mp hAll).2.1
    have hS_le : p.1.card ≤ k := by simpa using Finset.card_le_univ p.1
    exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp hp).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htk : t ≤ k := le_trans (Finset.mem_Icc.mp ht).2 (Nat.div_le_self k 4)
  have hconst : ∑ p ∈ SmallPairs.filter (fun p ↦ p.2.card = t), E2 ^ p.2.card =
      ((SmallPairs.filter (fun p ↦ p.2.card = t)).card : ℝ) * E2 ^ t := by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hE2 t)
  have hsub : SmallPairs.filter (fun p ↦ p.2.card = t) ⊆
      (Finset.powersetCard (k + 1 - t) (Finset.univ : Finset (Fin k))) ×ˢ
      (Finset.powersetCard t (Finset.univ : Finset (Fin k))) := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hpT := (Finset.mem_filter.mp hp).2
    have hcard := (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2.1
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hpT⟩⟩
  have hcard_le : (SmallPairs.filter (fun p ↦ p.2.card = t)).card ≤ k ^ (2 * t) := by
    calc (SmallPairs.filter (fun p ↦ p.2.card = t)).card
        ≤ ((Finset.powersetCard (k + 1 - t) Finset.univ) ×ˢ
            (Finset.powersetCard t Finset.univ)).card := Finset.card_le_card hsub
      _ = Nat.choose k t * Nat.choose k (k + 1 - t) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, mul_comm]
      _ ≤ k ^ (2 * t) := choose_mul_choose_le_pow hk ht1 htk
  have hcast : ((SmallPairs.filter (fun p ↦ p.2.card = t)).card : ℝ) ≤ (k : ℝ) ^ (2 * t) := by
    exact_mod_cast hcard_le
  rwa [pow_mul] at hcast

/-- **Repaired Lemma `cor:low_probability_zerotransversal`** (`listpack.tex:1068-1071`):
for `0 < ε < 1` and `n` sufficiently large, with `k = ⌈(1 + ε) * n / log n⌉`, the sum `M` of
`n` independent uniformly random `k × k` permutation matrices fails to have a `0`-transversal
with probability `< 2.6 * (k : ℝ) ^ 2 * Real.exp (- (n : ℝ) ^ (ε / 3))`. -/
theorem cor_low_probability_zerotransversal_sharp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let k : ℕ := Nat.ceil ((1 + ε) * (n : ℝ) / Real.log (n : ℝ))
      (uniformPermTupleMeasure k n).real
          {π | ¬ HasZeroTransversal (sumPermMatrix k n π)} <
        (2.6 : ℝ) * (k : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ (ε / 3)) := by
  classical
  obtain ⟨K₀, hK₀⟩ := lem_low_probability_nonzero_submatrix hε0
  let α : ℝ := (ε / 2) / (1 + ε / 2)
  have hα_gt : ε / 3 < α := by
    dsimp only [α]; rw [lt_div_iff₀ (by linarith : 0 < 1 + ε / 2)]; nlinarith
  let γ : ℝ := (α - ε / 3) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hδ₀_pos : 0 < (1 + ε) / ((1 + ε / 3) * (1 + ε / 2)) - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]; nlinarith
  set δ₀ := min (1 / 2 : ℝ) ((1 + ε) / ((1 + ε / 3) * (1 + ε / 2)) - 1)
  have hδ₀_pos' : 0 < δ₀ := lt_min (by norm_num) hδ₀_pos
  have hev_log1 : ∀ᶠ n : ℕ in atTop, max 16 (δ₀ ^ (-4 : ℝ)) ≤ Real.log (n : ℝ) :=
    eventually_le_log_nat _
  have hev_log2 : ∀ᶠ n : ℕ in atTop, max (100 : ℝ) ((36 * Real.log 4) ^ 2) ≤ Real.log (n : ℝ) :=
    eventually_le_log_nat _
  have hev_k_big : ∀ᶠ n : ℕ in atTop,
      (max K₀ 16 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    filter_upwards [eventually_log_le_mul_rpow (c := 1) (β := (1 / 2 : ℝ)) one_pos (by norm_num),
      eventually_le_rpow_nat (max K₀ 16 : ℝ) (β := (1 / 2 : ℝ)) (by norm_num),
      eventually_ge_atTop 3] with n hlog hrpow hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [le_div_iff₀ hlog_pos]
    have hmul :
        (max K₀ 16 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul hrpow (by linarith) hlog_pos.le (Real.rpow_nonneg (by positivity) _)
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]; norm_num
    linarith
  have hev_log_γ := eventually_log_le_mul_rpow (c := 1 / 4) (β := γ) (by norm_num) hγ_pos
  have hev_rpow_ε3 := eventually_le_rpow_nat (max (8 * Real.log 4 + Real.log 40 + 8)
      (max (Real.log 2) (Real.log 80 + Real.log 4))) (β := ε / 3) (by positivity)
  have hev_log_ε3 :=
    eventually_log_le_mul_rpow (c := 1 / 4) (β := ε / 3) (by norm_num) (by positivity)
  have hev_log_13 := eventually_log_le_mul_rpow (c := 1) (β := (1 / 3 : ℝ)) one_pos (by norm_num)
  have hev_rpow_12 := eventually_le_rpow_nat (200 : ℝ) (β := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hev_log1, hev_log2, hev_k_big, hev_log_γ, hev_rpow_ε3, hev_log_ε3,
    hev_log_13, hev_rpow_12, eventually_ge_atTop 4] with
    n hlog1 hlog2 hkbig hlogγ hrpowε3 hlogε3 hlog13 hrpow12 hn4
  dsimp only
  set k : ℕ := Nat.ceil ((1 + ε) * (n : ℝ) / Real.log (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [le_max_left 16 (δ₀ ^ (-4 : ℝ))]
  have hk_ge_real : (1 + ε) * (n : ℝ) / Real.log (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_ge_max : max K₀ 16 ≤ k := by
    have h1 : (max K₀ 16 : ℝ) ≤ (k : ℝ) := by
      have hmul : (n : ℝ) / Real.log (n : ℝ) ≤ (1 + ε) * (n : ℝ) / Real.log (n : ℝ) := by
        rw [div_le_div_iff_of_pos_right hlog_pos]; nlinarith
      exact hkbig.trans (hmul.trans hk_ge_real)
    exact_mod_cast h1
  have hkK₀ : K₀ ≤ k := le_trans (le_max_left _ _) hk_ge_max
  have hk16 : 16 ≤ k := le_trans (le_max_right _ _) hk_ge_max
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_le_real : (k : ℝ) ≤ 3 * (n : ℝ) / Real.log (n : ℝ) := by
    have hlt : (k : ℝ) < (1 + ε) * (n : ℝ) / Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) :=
      le_trans (by exact_mod_cast (by omega : 1 ≤ max K₀ 16)) hkbig
    have h2 : (1 + ε) * (n : ℝ) / Real.log (n : ℝ) + 1 ≤ 3 * (n : ℝ) / Real.log (n : ℝ) := by
      have h3 : (1 + ε) * (n : ℝ) / Real.log (n : ℝ) ≤ 2 * (n : ℝ) / Real.log (n : ℝ) := by
        rw [div_le_div_iff_of_pos_right hlog_pos]; nlinarith
      have h4 : 2 * (n : ℝ) / Real.log (n : ℝ) + (n : ℝ) / Real.log (n : ℝ) =
          3 * (n : ℝ) / Real.log (n : ℝ) := by ring
      linarith
    linarith
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
    have hlog100 : (100 : ℝ) ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog2
    have : 3 * (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hlog_pos]; nlinarith
    linarith
  set δ : ℝ := (Real.log (n : ℝ)) ^ (-(1 / 4 : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hlog_pos _
  have hδ_le_δ₀ : δ ≤ δ₀ := by
    have h1 : δ₀ ^ (-4 : ℝ) ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog1
    have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδ₀_pos' _) h1
      (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hδ₀_pos'.le] at h2
    simpa [δ] using h2
  have hδ_le_half : δ ≤ 1 / 2 := le_trans hδ_le_δ₀ (min_le_left _ _)
  have hδ_le1 : δ ≤ 1 := by linarith
  have hδ_sq : δ ^ 2 = 1 / Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hlog_pos.le,
      show δ ^ 2 = ((Real.log (n : ℝ)) ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ) by rw [Real.rpow_two],
      ← Real.rpow_mul hlog_pos.le]
    congr 1; norm_num
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have h := Real.rpow_le_rpow hlog_pos.le
      (by linarith : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hn_pos.le] at h
    convert h using 2; norm_num
  have hn_over_sqrt : (n : ℝ) ^ (1 / 3 : ℝ) * 100 ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
    have hsq_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    rw [le_div_iff₀ hsq_pos]
    have h1 : (n : ℝ) ^ (1 / 3 : ℝ) * 100 * Real.sqrt (Real.log (n : ℝ)) ≤
        (n : ℝ) ^ (1 / 3 : ℝ) * 100 * (n : ℝ) ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have h2 : (n : ℝ) ^ (1 / 3 : ℝ) * 100 * (n : ℝ) ^ (1 / 6 : ℝ) =
        100 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      linarith
    have h3 : 100 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      nlinarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
    have h4 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    linarith
  have hnε3_le_n13 : (n : ℝ) ^ (ε / 3) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
  -- Key bound: for any `s ≥ k / 2`, the inner base `B(s) ≤ exp(-n^(ε/3))`.
  have hB_le : ∀ {s : ℕ}, (k : ℝ) / 2 ≤ (s : ℝ) →
      2 * Real.exp (-(δ ^ 2 / 12) * (1 - δ / 3) * ((s : ℝ) * n / k)) +
        Real.exp (-(s : ℝ) * Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k)) ≤
      Real.exp (-(n : ℝ) ^ (ε / 3)) := by
    intro s hs
    have hlog4_le : Real.log 4 ≤ (n : ℝ) ^ (ε / 3) := by
      have h1 : Real.log 80 + Real.log 4 ≤ (n : ℝ) ^ (ε / 3) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hrpowε3)
      have : 0 ≤ Real.log 80 := Real.log_nonneg (by norm_num)
      linarith
    have hlog2_le : Real.log 2 ≤ (n : ℝ) ^ (ε / 3) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hrpowε3)
    have hδ_bound : 1 + δ ≤ (1 + ε) / ((1 + ε / 3) * (1 + ε / 2)) := by
      have := le_trans hδ_le_δ₀ (min_le_right _ _); linarith
    exact inner_base_le_exp_neg_rpow hε0 hε1 (by omega) hk_pos hlog_pos rfl rfl hδ_pos
      hδ_le_half hδ_bound hδ_sq hk_ge_real hlog4_le hlog2_le hlogγ hn_over_sqrt hs
  -- Now bound `P(¬ HasZeroTransversal M)` via Frobenius-König + symmetry + union bound.
  let _ : MeasurableSpace (Fin n → Equiv.Perm (Fin k)) := ⊤
  have _ : MeasurableSingletonClass (Fin n → Equiv.Perm (Fin k)) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (uniformPermTupleMeasure k n) :=
    uniformPermTupleMeasure_isProbabilityMeasure k n
  let Half : Set (Fin n → Equiv.Perm (Fin k)) :=
    {π | ∃ S T : Finset (Fin k), S.card + T.card = k + 1 ∧ T.card ≤ S.card ∧
      ∀ i ∈ S, ∀ j ∈ T, sumPermMatrix k n π i j ≠ 0}
  let invEquiv : Equiv.Perm (Fin n → Equiv.Perm (Fin k)) :=
    { toFun := fun π r ↦ (π r)⁻¹
      invFun := fun π r ↦ (π r)⁻¹
      left_inv := fun π ↦ by ext r i; simp
      right_inv := fun π ↦ by ext r i; simp }
  have hcover : {π | ¬ HasZeroTransversal (sumPermMatrix k n π)} ⊆ Half ∪ invEquiv ⁻¹' Half := by
    intro π hπ
    rw [Set.mem_ofPred_eq, not_hasZeroTransversal_iff_exists_nonzero_submatrix_eq] at hπ
    obtain ⟨S, T, hcard, hnz⟩ := hπ
    by_cases hle : T.card ≤ S.card
    · exact Or.inl ⟨S, T, hcard, hle, hnz⟩
    · refine Or.inr ⟨T, S, by omega, by omega, fun i hi j hj ↦ ?_⟩
      change sumPermMatrix k n (fun r ↦ (π r)⁻¹) i j ≠ 0
      rw [sumPermMatrix_inv_apply]; exact hnz j hj i hi
  have hsymm_bound : (uniformPermTupleMeasure k n).real
      {π | ¬ HasZeroTransversal (sumPermMatrix k n π)} ≤
      2 * (uniformPermTupleMeasure k n).real Half := by
    calc (uniformPermTupleMeasure k n).real {π | ¬ HasZeroTransversal (sumPermMatrix k n π)}
        ≤ (uniformPermTupleMeasure k n).real (Half ∪ invEquiv ⁻¹' Half) := measureReal_mono hcover
      _ ≤ (uniformPermTupleMeasure k n).real Half +
            (uniformPermTupleMeasure k n).real (invEquiv ⁻¹' Half) := measureReal_union_le _ _
      _ = 2 * (uniformPermTupleMeasure k n).real Half := by
          rw [uniformPermTupleMeasure_real_preimage_equiv]; ring
  -- Split `Half` into `T.card ≤ k / 4` (`SmallPairs`) and `k / 4 < T.card` (`LargePairs`).
  let AllPairs : Finset (Finset (Fin k) × Finset (Fin k)) :=
    Finset.univ.filter fun p ↦ p.1.card + p.2.card = k + 1 ∧ p.2.card ≤ p.1.card
  let SmallPairs := AllPairs.filter fun p ↦ p.2.card ≤ k / 4
  let LargePairs := AllPairs.filter fun p ↦ k / 4 < p.2.card
  let subEvent (p : Finset (Fin k) × Finset (Fin k)) : Set (Fin n → Equiv.Perm (Fin k)) :=
    {π | ∀ i ∈ p.1, ∀ j ∈ p.2, sumPermMatrix k n π i j ≠ 0}
  have hHalf_sub : Half ⊆ (⋃ p ∈ SmallPairs, subEvent p) ∪ (⋃ p ∈ LargePairs, subEvent p) := by
    rintro π ⟨S, T, hcard, hle, hnz⟩
    have hmem : (S, T) ∈ AllPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hle⟩
    by_cases ht : T.card ≤ k / 4
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hmem, ht⟩) hnz)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hmem, by dsimp; omega⟩) hnz)
  set E1 : ℝ := 2 * (k : ℝ) * Real.exp (-(n : ℝ) / (6 * Real.sqrt (Real.log (n : ℝ))))
  set E2 : ℝ := Real.exp (-(n : ℝ) ^ (ε / 3))
  have hE1_bound : ∀ (S T : Finset (Fin k)), (k : ℝ) / 2 ≤ (S.card : ℝ) → T.card ≤ k / 4 →
      2 * (T.card : ℝ) * Real.exp (-(δ ^ 2 / 3) * ((S.card : ℝ) * n / k)) ≤ E1 := by
    intro S T hS hT
    refine mul_le_mul (by gcongr; exact_mod_cast (by omega : T.card ≤ k)) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    rw [hδ_sq]
    have hsk : (1 / 2 : ℝ) ≤ (S.card : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    have hrw : (1 / Real.sqrt (Real.log (n : ℝ)) / 3) * ((S.card : ℝ) * n / k) =
        ((1 / 3 : ℝ) * ((S.card : ℝ) / (k : ℝ))) *
          ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by ring
    have hrw2 : (n : ℝ) / (6 * Real.sqrt (Real.log (n : ℝ))) =
        (1 / 6 : ℝ) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by ring
    have hmul : (1 / 6 : ℝ) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ≤
        ((1 / 3 : ℝ) * ((S.card : ℝ) / (k : ℝ))) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hneg1 : -(1 / Real.sqrt (Real.log (n : ℝ)) / 3) * ((S.card : ℝ) * n / k) =
        -((1 / Real.sqrt (Real.log (n : ℝ)) / 3) * ((S.card : ℝ) * n / k)) := by ring
    have hneg2 : -(n : ℝ) / (6 * Real.sqrt (Real.log (n : ℝ))) =
        -((n : ℝ) / (6 * Real.sqrt (Real.log (n : ℝ)))) := by ring
    linarith
  have hsmall_term : ∀ p ∈ SmallPairs,
      (uniformPermTupleMeasure k n).real (subEvent p) ≤ E1 + E2 ^ p.2.card := by
    intro p hp
    have hAll := (Finset.mem_filter.mp hp).1
    have hcard := (Finset.mem_filter.mp hAll).2.1
    have hle := (Finset.mem_filter.mp hAll).2.2
    have ht4 := (Finset.mem_filter.mp hp).2
    have hS : (k : ℝ) / 2 ≤ (p.1.card : ℝ) := by
      have : k ≤ 2 * p.1.card := by omega
      have : (k : ℝ) ≤ 2 * (p.1.card : ℝ) := by exact_mod_cast this
      linarith
    have hlem := hK₀ hkK₀ n p.1 p.2 hδ_pos.le hδ_le1 hle ht4
    have hB := hB_le hS
    exact hlem.trans (add_le_add (hE1_bound p.1 p.2 hS ht4)
      (pow_le_pow_left₀ (by positivity) hB _))
  have hlarge_term : ∀ p ∈ LargePairs,
      (uniformPermTupleMeasure k n).real (subEvent p) ≤ E1 + E2 ^ (k / 4) := by
    intro p hp
    have hAll := (Finset.mem_filter.mp hp).1
    have hcard := (Finset.mem_filter.mp hAll).2.1
    have hle := (Finset.mem_filter.mp hAll).2.2
    have ht4 : k / 4 < p.2.card := (Finset.mem_filter.mp hp).2
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (by omega : k / 4 ≤ p.2.card)
    have hS : (k : ℝ) / 2 ≤ (p.1.card : ℝ) := by
      have : (k : ℝ) ≤ 2 * (p.1.card : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * p.1.card)
      linarith
    have hmono : (uniformPermTupleMeasure k n).real (subEvent p) ≤
        (uniformPermTupleMeasure k n).real (subEvent (p.1, T')) :=
      measureReal_mono fun π hπ i hi j hj ↦ hπ i hi j (hT'sub hj)
    have hlem := hK₀ hkK₀ n p.1 T' hδ_pos.le hδ_le1 (by omega) (by omega)
    have hE1' := hE1_bound p.1 T' hS (by omega)
    rw [hT'card] at hlem hE1'
    exact hmono.trans (hlem.trans (add_le_add hE1'
      (pow_le_pow_left₀ (by positivity) (hB_le hS) _)))
  -- Count `AllPairs.card ≤ 4 ^ k` and `SmallPairs` fiberwise by `t = p.2.card`.
  have hAll_card : (AllPairs.card : ℝ) ≤ (4 : ℝ) ^ k := by
    have h1 : AllPairs.card ≤ Fintype.card (Finset (Fin k) × Finset (Fin k)) :=
      Finset.card_le_univ AllPairs
    have h2 : Fintype.card (Finset (Fin k) × Finset (Fin k)) = 4 ^ k := by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]; norm_num
    exact_mod_cast h1.trans_eq h2
  have hSmall_sum : ∑ p ∈ SmallPairs, E2 ^ p.2.card ≤
      ∑ t ∈ Finset.Icc 1 (k / 4), ((k : ℝ) ^ 2 * E2) ^ t :=
    smallPairs_sum_le (by omega) E2 (Real.exp_pos _).le
  -- Bound the three final pieces: geometric sum, `E1` sum, and `LargePairs` sum.
  set r : ℝ := (k : ℝ) ^ 2 * E2
  obtain ⟨hgeom, hE1_total, hLarge_total⟩ :=
    tail_pieces_bounds hε1 hn4 hk16 hlog_pos hlog2 hrpowε3 hlogε3 hk_le_real hk_le_n hn_over_sqrt
  -- Assemble the union bound for `Half`.
  have hHalf_le : (uniformPermTupleMeasure k n).real Half < (1.3 : ℝ) * r := by
    have h1 : (uniformPermTupleMeasure k n).real Half ≤
        (∑ p ∈ SmallPairs, (uniformPermTupleMeasure k n).real (subEvent p)) +
        (∑ p ∈ LargePairs, (uniformPermTupleMeasure k n).real (subEvent p)) := by
      calc (uniformPermTupleMeasure k n).real Half
          ≤ (uniformPermTupleMeasure k n).real
              ((⋃ p ∈ SmallPairs, subEvent p) ∪ (⋃ p ∈ LargePairs, subEvent p)) :=
            measureReal_mono hHalf_sub
        _ ≤ (uniformPermTupleMeasure k n).real (⋃ p ∈ SmallPairs, subEvent p) +
              (uniformPermTupleMeasure k n).real (⋃ p ∈ LargePairs, subEvent p) :=
            measureReal_union_le _ _
        _ ≤ (∑ p ∈ SmallPairs, (uniformPermTupleMeasure k n).real (subEvent p)) +
              (∑ p ∈ LargePairs, (uniformPermTupleMeasure k n).real (subEvent p)) :=
            add_le_add (measureReal_biUnion_finset_le SmallPairs _)
              (measureReal_biUnion_finset_le LargePairs _)
    have h2 : ∑ p ∈ SmallPairs, (uniformPermTupleMeasure k n).real (subEvent p) ≤
        (SmallPairs.card : ℝ) * E1 + (5 / 4 : ℝ) * r := by
      calc ∑ p ∈ SmallPairs, (uniformPermTupleMeasure k n).real (subEvent p)
          ≤ ∑ p ∈ SmallPairs, (E1 + E2 ^ p.2.card) := Finset.sum_le_sum hsmall_term
        _ = (SmallPairs.card : ℝ) * E1 + ∑ p ∈ SmallPairs, E2 ^ p.2.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (SmallPairs.card : ℝ) * E1 + (5 / 4 : ℝ) * r :=
            add_le_add le_rfl (le_trans hSmall_sum hgeom)
    have h3 : ∑ p ∈ LargePairs, (uniformPermTupleMeasure k n).real (subEvent p) ≤
        (LargePairs.card : ℝ) * E1 + (LargePairs.card : ℝ) * E2 ^ (k / 4) := by
      calc ∑ p ∈ LargePairs, (uniformPermTupleMeasure k n).real (subEvent p)
          ≤ ∑ _p ∈ LargePairs, (E1 + E2 ^ (k / 4)) := Finset.sum_le_sum hlarge_term
        _ = (LargePairs.card : ℝ) * E1 + (LargePairs.card : ℝ) * E2 ^ (k / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_add]
    have hcard_sum : (SmallPairs.card : ℝ) + (LargePairs.card : ℝ) = (AllPairs.card : ℝ) := by
      have hEq : LargePairs = AllPairs.filter (fun p ↦ ¬ p.2.card ≤ k / 4) := by
        ext p; simp only [LargePairs, Finset.mem_filter, not_le]
      rw [hEq]; exact_mod_cast card_filter_add_not AllPairs (fun p ↦ p.2.card ≤ k / 4)
    have hLarge_card : (LargePairs.card : ℝ) ≤ (4 : ℝ) ^ k :=
      le_trans (by exact_mod_cast Finset.card_filter_le AllPairs _) hAll_card
    have hE1_nonneg : 0 ≤ E1 := by positivity
    have hsumE1 : (SmallPairs.card : ℝ) * E1 + (LargePairs.card : ℝ) * E1 ≤ (4 : ℝ) ^ k * E1 := by
      rw [← add_mul, hcard_sum]; exact mul_le_mul_of_nonneg_right hAll_card hE1_nonneg
    have hsumLarge : (LargePairs.card : ℝ) * E2 ^ (k / 4) ≤ (4 : ℝ) ^ k * E2 ^ (k / 4) :=
      mul_le_mul_of_nonneg_right hLarge_card (pow_nonneg (Real.exp_pos _).le _)
    linarith only [h1, h2, h3, hsumE1, hsumLarge, hE1_total, hLarge_total]
  linarith only [hsymm_bound, hHalf_le]

/-- **Repaired Lemma `cor:low_probability_zerotransversal`** (`listpack.tex:1068-1071`):
for `0 < ε < 1` and `n` sufficiently large, with `k = ⌈(1 + ε) * n / log n⌉`, the sum `M` of
`n` independent uniformly random `k × k` permutation matrices fails to have a `0`-transversal
with probability `< 3 * (k : ℝ) ^ 2 * Real.exp (- (n : ℝ) ^ (ε / 3))`. -/
theorem cor_low_probability_zerotransversal {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let k : ℕ := Nat.ceil ((1 + ε) * (n : ℝ) / Real.log (n : ℝ))
      (uniformPermTupleMeasure k n).real
          {π | ¬ HasZeroTransversal (sumPermMatrix k n π)} <
        (3 : ℝ) * (k : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ (ε / 3)) := by
  filter_upwards [cor_low_probability_zerotransversal_sharp hε0 hε1] with n hn
  dsimp only at hn ⊢
  have hnonneg : 0 ≤ ((Nat.ceil ((1 + ε) * (n : ℝ) / Real.log (n : ℝ)) : ℕ) : ℝ) ^ 2 *
      Real.exp (-(n : ℝ) ^ (ε / 3)) := by positivity
  linarith

/-- Counterexample showing literal Lemma `cor:low_probability_zerotransversal`
(`listpack.tex:1068-1071`) is false without `ε < 1` (at `ε = 4`): for every sufficiently
large `n`, the event that the first `k` permutations place a `1` at `(0, j)` for each
`j = 0, ..., k - 1` has probability `(1 / k)^k` and forces row `0` of `sumPermMatrix k n π` to
be all nonzero (so no `0`-transversal exists), whereas `(1 / k)^k ≥ 3 * k^2 * exp(-n^(4/3))`. -/
theorem counterexample_cor_low_probability_zerotransversal :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N,
      let k : ℕ := Nat.ceil ((1 + ε) * (n : ℝ) / Real.log (n : ℝ))
      (3 : ℝ) * (k : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ (ε / 3)) ≤
        (uniformPermTupleMeasure k n).real
          {π | ¬ HasZeroTransversal (sumPermMatrix k n π)} := by
  classical
  refine ⟨4, by norm_num, fun N ↦ ?_⟩
  have hev_log : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ Real.log (n : ℝ) := eventually_le_log_nat 10
  have hev_rpow : ∀ᶠ n : ℕ in atTop, (7 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    eventually_le_rpow_nat 7 (by norm_num)
  have hev_log_n : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
    filter_upwards [eventually_log_le_mul_rpow (c := 1 / 4) (β := 1) (by norm_num) one_pos]
      with n hn
    simpa using hn
  have hev : ∀ᶠ n : ℕ in atTop, N ≤ n ∧ 20 ≤ n ∧ (10 : ℝ) ≤ Real.log (n : ℝ) ∧
      (7 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧ Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 20, hev_log, hev_rpow, hev_log_n]
      with n h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨n, hN, hn20, hlog10, hrpow7, hlogn⟩ := hev.exists
  refine ⟨n, hN, ?_⟩
  dsimp only
  set k : ℕ := Nat.ceil ((1 + 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hk_pos_nat : 1 ≤ k := by
    have : (0 : ℝ) < (1 + 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by positivity
    exact Nat.ceil_pos.mpr this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hk_le_real : (k : ℝ) ≤ 6 * (n : ℝ) / Real.log (n : ℝ) := by
    have hlt : (k : ℝ) < (1 + 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by rw [le_div_iff₀ hlog_pos]; linarith
    have : (1 + 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ) + (n : ℝ) / Real.log (n : ℝ) =
        6 * (n : ℝ) / Real.log (n : ℝ) := by ring
    linarith
  have hk_le_n : k ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by
      have : 6 * (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) := by rw [div_le_iff₀ hlog_pos]; nlinarith
      linarith
    exact_mod_cast this
  -- Event `E`: for every `j : Fin k`, `π ⟨j.1, _⟩ j = ⟨0, _⟩`.
  let row0 : Fin k := ⟨0, hk_pos_nat⟩
  let E : Set (Fin n → Equiv.Perm (Fin k)) :=
    {π | ∀ j : Fin k, π ⟨j.1, lt_of_lt_of_le j.2 hk_le_n⟩ j = row0}
  have hE_sub : E ⊆ {π | ¬ HasZeroTransversal (sumPermMatrix k n π)} := by
    intro π hπ hzt
    rw [hasZeroTransversal_iff] at hzt
    obtain ⟨σ, hσ⟩ := hzt
    have h0 := hσ row0
    have hpos : 0 < sumPermMatrix k n π row0 (σ row0) := by
      rw [sumPermMatrix_apply]
      have hterm :
          permMatrix (π ⟨(σ row0).1, lt_of_lt_of_le (σ row0).2 hk_le_n⟩) row0 (σ row0) = 1 := by
        simp [permMatrix_apply, hπ (σ row0)]
      have hle := Finset.single_le_sum (f := fun r : Fin n ↦ permMatrix (π r) row0 (σ row0))
        (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ ⟨(σ row0).1, lt_of_lt_of_le (σ row0).2 hk_le_n⟩)
      omega
    omega
  -- Compute `(uniformPermTupleMeasure k n).real E = (1 / k) ^ k`.
  have hE_prob : (uniformPermTupleMeasure k n).real E = (1 / (k : ℝ)) ^ k := by
    let U : Fin n → Finset (Equiv.Perm (Fin k)) := fun _ ↦ Finset.univ
    have hUne : ∀ r, (U r).Nonempty := fun _ ↦ Finset.univ_nonempty
    let S : Finset (Fin n) := Finset.univ.filter fun r ↦ r.1 < k
    let q : Fin n → Equiv.Perm (Fin k) → Prop :=
      fun r σ ↦ if h : r.1 < k then σ ⟨r.1, h⟩ = row0 else True
    have hE_eq : E = {π | ∀ r ∈ S, q r (π r)} := by
      ext π; simp only [E, S, q, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h r hr; simp only [hr, ↓reduceDIte]; exact h ⟨r.1, hr⟩
      · intro h j; have := h ⟨j.1, lt_of_lt_of_le j.2 hk_le_n⟩ j.2; simpa [j.2] using this
    have hmeas_eq : uniformPermTupleMeasure k n =
        @Measure.uniformOfFinset (Fin n → Equiv.Perm (Fin k)) ⊤ (Fintype.piFinset U) := by
      rw [uniformPermTupleMeasure_def]
      congr 1
    rw [hE_eq, hmeas_eq, piFinset_real_forall U hUne S q]
    have hfactor : ∀ r ∈ S, (((U r).filter (q r)).card : ℝ) / ((U r).card : ℝ) = 1 / (k : ℝ) := by
      intro r hr
      have hrk : r.1 < k := (Finset.mem_filter.mp hr).2
      have hfilt : (U r).filter (q r) =
          Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ ⟨r.1, hrk⟩ = row0 := by
        ext σ; simp [U, q, hrk]
      rw [hfilt, card_perm_eval_eq]
      have hden : (U r).card = k * (k - 1).factorial := by
        dsimp only [U]; rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        exact (Nat.mul_factorial_pred (by omega)).symm
      rw [hden]; push_cast
      have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have hScard : S.card = k := by
      refine (Finset.card_bij (fun (j : Fin k) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 hk_le_n⟩ : Fin n))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)).symm.trans
        (by rw [Finset.card_univ, Fintype.card_fin])
    rw [Finset.prod_congr rfl hfactor, Finset.prod_const, hScard]
  -- Compare `3 * k^2 * exp(-n^(4/3)) ≤ (1 / k)^k` via logarithms.
  have hcomp : (3 : ℝ) * (k : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ ((4 : ℝ) / 3)) ≤ (1 / (k : ℝ)) ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
      Real.log_pow, one_div, Real.log_inv]
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast hk_le_n)
    have hk_logk : (k : ℝ) * Real.log (k : ℝ) ≤ 6 * (n : ℝ) := by
      have h1 :
          (k : ℝ) * Real.log (k : ℝ) ≤ (6 * (n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul hk_le_real hlogk_le
          (Real.log_nonneg (by exact_mod_cast hk_pos_nat)) (by positivity)
      rwa [div_mul_cancel₀ _ hlog_pos.ne'] at h1
    have hlog3 : Real.log 3 ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have : Real.log 3 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr h3e
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
      linarith
    have hn43 : 7 * (n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by
      have hsplit : (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_one_add' hn_pos.le (by norm_num : (1 : ℝ) + 1 / 3 ≠ 0)]
        congr 1; norm_num
      rw [hsplit]; nlinarith
    linarith
  let _ : MeasurableSpace (Fin n → Equiv.Perm (Fin k)) := ⊤
  have _ : IsProbabilityMeasure (uniformPermTupleMeasure k n) :=
    uniformPermTupleMeasure_isProbabilityMeasure k n
  exact hcomp.trans (hE_prob ▸ measureReal_mono hE_sub)

end ZeroTransversalBounds

end Papers.arxiv_2110_05230
