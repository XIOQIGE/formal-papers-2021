module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Alistarh, Peter Davies, "Collecting
   Coupons is Faster with Friends", arXiv:2112.05830 (v1), https://arxiv.org/abs/2112.05830.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05830.ExtremeRegimes
import Papers.arxiv_2112_05830.Model
import PaperLib.Probability.Combinatorics.CouponCollector

/-!
# Main Upper Bound: Greedy Pairwise Coupon Swapping (`thm:mainub`)

Formalizes Theorem `thm:mainub` (Section 4, lines 205–245) of Alistarh and Davies
(`arXiv:2112.05830v1`): when each collector draws `r_c ≥ 36 (n + (n ln n) / m)` coupons during the
collection phase, `r_e = O(m log(m n))` random pairwise interactions (specifically
`r_e ≥ 6 m ln(m n)` for `m ≥ 2`, and `r_e = 0` for `m = 1`) suffice for all `m` collectors to
obtain a full collection of `n` coupons with probability at least `1 - (m n)⁻¹`.

## Proof structure

1. **Collection-phase analysis (`successful_collection_phase_prob`)**:
   For each coupon `α`, call a collector `v` *bad* if `initialCount ω v α < 2`. Using the
   lower-tail Chernoff bound with `δ = (μ - 1) / μ` (`μ = r_c / n ≥ 36`), each collector is bad
   for `α` with probability at most `exp(-(μ - 1)² / (2 μ)) ≤ exp(1 - μ / 2)`. Union-bounding
   over all subsets of `⌈m / 3⌉` collectors and applying `choose_le_mul_exp_div_pow` shows that
   more than `m / 3` collectors are bad for some coupon `α` with probability at most
   `exp(-4 m - 3 ln n)`.
2. **Greedy pairwise swapping protocol (`greedyExchangeProtocol` & `greedy_protocol_invariant`)**:
   Whenever collectors `u` and `w` interact, for each coupon `α`, if one holds at least `2` copies
   and the other holds `0` copies, the former transfers `1` copy to the latter. Along any
   execution, `(surplusCount s α : ℤ) - (zeroCount s α : ℤ)` is nondecreasing, so after any
   successful collection phase at least `m / 3` collectors continue to hold `≥ 2` copies of `α`
   throughout the exchanging phase.
3. **Exchanging-phase analysis (`greedy_protocol_exchanging_phase_prob` & `main_upper_bound`)**:
   Conditioned on a successful collection phase, in every round each deficient pair `(v, α)`
   (`s v α = 0`) is resolved with probability at least `2 / (3 m)`. Over `r_e ≥ 6 m ln(m n)`
   independent rounds, any fixed pair `(v, α)` survives with probability at most
   `(1 - 2 / (3 m))^r_e ≤ (m n)⁻³`, and union-bounding over all `m n` pairs gives overall success
   probability at least `1 - exp(-4 m - 3 ln n) - (m n)⁻² ≥ 1 - (m n)⁻¹`.

## Main declarations

- `Papers.arxiv_2112_05830.badCount`, `Papers.arxiv_2112_05830.zeroCount`,
  `Papers.arxiv_2112_05830.surplusCount`,
  `Papers.arxiv_2112_05830.SuccessfulCollectionPhase`: collection-phase goodness statistics.
- `Papers.arxiv_2112_05830.successful_collection_phase_prob`: high-probability guarantee for a
  successful collection phase.
- `Papers.arxiv_2112_05830.greedyExchangeProtocol`,
  `Papers.arxiv_2112_05830.greedy_protocol_invariant`: greedy pairwise exchange protocol and
  surplus-collector invariant.
- `Papers.arxiv_2112_05830.greedy_protocol_exchanging_phase_prob`: conditional high-probability
  convergence of the greedy protocol.
- `Papers.arxiv_2112_05830.main_upper_bound`: Theorem `thm:mainub`.

## Source correspondence

`PopCoupon.tex` (`arXiv:2112.05830v1`):
- Section 4, Theorem `thm:mainub` (lines 205–245): `successful_collection_phase_prob`,
  `greedyExchangeProtocol`, `greedy_protocol_invariant`, `greedy_protocol_exchanging_phase_prob`,
  `main_upper_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Finset ProbabilityTheory

namespace Papers.arxiv_2112_05830

/-! ### Collection-Phase Badness Statistics and Probability Bound -/

/-- Number of collectors holding strictly fewer than `2` copies ("bad" collectors) of coupon `α`
in allocation `s`. -/
@[expose] def badCount {m n : ℕ} (s : Fin m → Fin n → ℕ) (α : Fin n) : ℕ :=
  #(Finset.univ.filter fun v : Fin m ↦ s v α < 2)

/-- Number of collectors holding `0` copies of coupon `α` in allocation `s`. -/
@[expose] def zeroCount {m n : ℕ} (s : Fin m → Fin n → ℕ) (α : Fin n) : ℕ :=
  #(Finset.univ.filter fun v : Fin m ↦ s v α = 0)

/-- Number of collectors holding at least `2` copies of coupon `α` in allocation `s`. -/
@[expose] def surplusCount {m n : ℕ} (s : Fin m → Fin n → ℕ) (α : Fin n) : ℕ :=
  #(Finset.univ.filter fun v : Fin m ↦ 2 ≤ s v α)

/-- A collection phase `ω` is *successful* if for every coupon `α`, at most `m / 3` collectors are
bad (`3 * badCount (initialCount ω) α ≤ m`). -/
def SuccessfulCollectionPhase {m n r_c : ℕ} (ω : CollectionOutcome m n r_c) : Prop :=
  ∀ α : Fin n, 3 * badCount (initialCount ω) α ≤ m

/-- Probability that `initialCount ω v α < 2` for every collector `v ∈ S` factors across `S`. -/
private lemma collectionMeasure_real_forall_mem_lt_two {m n r_c : ℕ} [NeZero n]
    (S : Finset (Fin m)) (α : Fin n) :
    (collectionMeasure m n r_c).real
        {ω : CollectionOutcome m n r_c | ∀ v ∈ S, initialCount ω v α < 2} =
      ((couponSampleMeasure (Fin n) r_c).real
        {σ : Fin r_c → Fin n | #(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) < 2}) ^ S.card := by
  classical
  have hset1 :
      {ω : CollectionOutcome m n r_c | ∀ v ∈ S, initialCount ω v α < 2} =
        ((Finset.univ.filter fun ω : CollectionOutcome m n r_c ↦
          ∀ v ∈ S, initialCount ω v α < 2) : Set (CollectionOutcome m n r_c)) := by
    ext ω; simp
  have hset2 :
      {σ : Fin r_c → Fin n | #(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) < 2} =
        ((Finset.univ.filter fun σ : Fin r_c → Fin n ↦
          #(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) < 2) : Set (Fin r_c → Fin n)) := by
    ext σ; simp
  rw [collectionMeasure_def, couponSampleMeasure_def,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, Finset.coe_univ, hset1, hset2,
    Finset.uniformOn_univ_real_finset, Finset.uniformOn_univ_real_finset]
  let B : Finset (Fin r_c → Fin n) :=
    Finset.univ.filter fun σ : Fin r_c → Fin n ↦
      #(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) < 2
  have hcard :
      (Finset.univ.filter fun ω : CollectionOutcome m n r_c ↦
          ∀ v ∈ S, initialCount ω v α < 2).card =
        B.card ^ S.card * (n ^ r_c) ^ (m - S.card) := by
    let e : {ω : CollectionOutcome m n r_c // ∀ v ∈ S, initialCount ω v α < 2} ≃
        (S → B) × ({v : Fin m // v ∉ S} → (Fin r_c → Fin n)) :=
      { toFun := fun ω ↦
          (fun v ↦ ⟨ω.1 v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2 v.1 v.2⟩⟩,
           fun v ↦ ω.1 v.1)
        invFun := fun p ↦
          ⟨fun v ↦ if hv : v ∈ S then (p.1 ⟨v, hv⟩).1 else p.2 ⟨v, hv⟩, by
            intro v hv
            rw [initialCount_def]
            simp only [hv, ↓reduceDIte]
            have hp := (Finset.mem_filter.mp (p.1 ⟨v, hv⟩).2).2
            exact hp⟩
        left_inv := fun ω ↦ by
          ext v t
          by_cases hv : v ∈ S
          · simp [hv]
          · simp [hv]
        right_inv := fun p ↦ by
          refine Prod.ext
            (funext fun v ↦ Subtype.ext (funext fun t ↦ ?_))
            (funext fun v ↦ funext fun t ↦ ?_)
          · have hv : v.1 ∈ S := v.2
            simp [hv]
          · have hv : v.1 ∉ S := v.2
            simp [hv] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hS_le : S.card ≤ m := by simpa using Finset.card_le_univ S
  have hpow_den :
      ((n : ℝ) ^ r_c) ^ m = ((n : ℝ) ^ r_c) ^ S.card * ((n : ℝ) ^ r_c) ^ (m - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hS_le]
  rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, hpow_den]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hden : ((n : ℝ) ^ r_c) ^ (m - S.card) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hden, div_pow]

/-- **Collection-phase high-probability guarantee (`thm:mainub`, lines 209–231)**: if
`r_c ≥ 36 (n + (n ln n) / m)`, then `SuccessfulCollectionPhase` holds with probability at least
`1 - exp(-4 m - 3 ln n)`. -/
theorem successful_collection_phase_prob {m n r_c : ℕ} [NeZero m] [NeZero n]
    (hrc : 36 * ((n : ℝ) + (n : ℝ) * Real.log n / m) ≤ (r_c : ℝ)) :
    1 - Real.exp (-4 * (m : ℝ) - 3 * Real.log n) ≤
      (collectionMeasure m n r_c).real {ω | SuccessfulCollectionPhase ω} := by
  classical
  have : IsProbabilityMeasure (collectionMeasure m n r_c) :=
    isProbabilityMeasure_collectionMeasure m n r_c
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos m)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n)
  have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg hn1
  let μ : ℝ := (1 / (n : ℝ)) * (r_c : ℝ)
  have hμ_ge : 36 * (1 + Real.log n / m) ≤ μ := by
    dsimp only [μ]
    calc
      36 * (1 + Real.log n / m) =
          (1 / (n : ℝ)) * (36 * ((n : ℝ) + (n : ℝ) * Real.log n / m)) := by field_simp
      _ ≤ (1 / (n : ℝ)) * (r_c : ℝ) := mul_le_mul_of_nonneg_left hrc (by positivity)
  have hμ_ge36 : 36 ≤ μ := by
    have : 0 ≤ Real.log n / m := by positivity
    linarith
  have hbad_single : ∀ α : Fin n,
      (couponSampleMeasure (Fin n) r_c).real
          {σ : Fin r_c → Fin n | #(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) < 2} ≤
        Real.exp (1 - μ / 2) := by
    intro α
    let δ : ℝ := (μ - 1) / μ
    have hμ_pos : 0 < μ := by linarith
    have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hμ_pos.le
    have hsub :
        {σ : Fin r_c → Fin n | #(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) < 2} ⊆
          {σ : Fin r_c → Fin n |
            (#(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) : ℝ) ≤ (1 - δ) * μ} := by
      intro σ hσ
      simp only [Set.mem_ofPred_eq] at hσ ⊢
      have hle1 : #(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) ≤ 1 := Nat.lt_succ_iff.mp hσ
      have hle1r : (#(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) : ℝ) ≤ 1 := by
        exact_mod_cast hle1
      have h1d : (1 - δ) * μ = 1 := by
        dsimp only [δ]
        field_simp
        ring
      linarith
    calc
      (couponSampleMeasure (Fin n) r_c).real
          {σ : Fin r_c → Fin n | #(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) < 2}
          ≤ (couponSampleMeasure (Fin n) r_c).real
              {σ : Fin r_c → Fin n |
                (#(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) : ℝ) ≤ (1 - δ) * μ} :=
            measureReal_mono hsub
      _ ≤ Real.exp (-μ * δ ^ 2 / 2) := couponSampleMeasure_real_count_le_exp r_c n α hδ0
      _ ≤ Real.exp (1 - μ / 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hquad : -μ * δ ^ 2 / 2 = 1 - μ / 2 - 1 / (2 * μ) := by
              dsimp only [δ]
              field_simp
              ring
            have hpos_rem : 0 ≤ 1 / (2 * μ) := by positivity
            linarith
  let k₀ : ℕ := m / 3 + 1
  have hk₀_ge : (m : ℝ) / 3 ≤ (k₀ : ℝ) := by
    have : m ≤ 3 * k₀ := by omega
    have : (m : ℝ) ≤ 3 * (k₀ : ℝ) := by exact_mod_cast this
    linarith
  have hm_div_k₀ : (m : ℝ) / (k₀ : ℝ) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : m ≤ 3 * k₀ := by omega
    have : (m : ℝ) ≤ 3 * (k₀ : ℝ) := by exact_mod_cast this
    linarith
  have hlog3_lt : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hbad_coupon : ∀ α : Fin n,
      (collectionMeasure m n r_c).real
          {ω : CollectionOutcome m n r_c | m < 3 * badCount (initialCount ω) α} ≤
        Real.exp (-4 * ((m : ℝ) + Real.log n)) := by
    intro α
    have hcov :
        {ω : CollectionOutcome m n r_c | m < 3 * badCount (initialCount ω) α} ⊆
          ⋃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k₀,
            {ω : CollectionOutcome m n r_c | ∀ v ∈ S, initialCount ω v α < 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, badCount] at hω
      have hk₀_le : k₀ ≤ #(Finset.univ.filter fun v : Fin m ↦ initialCount ω v α < 2) := by
        omega
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk₀_le
      simp only [Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and, exists_prop]
      refine ⟨S, hS_card, fun v hv ↦ ?_⟩
      exact (Finset.mem_filter.mp (hS_sub hv)).2
    have hset_bound : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k₀,
        (collectionMeasure m n r_c).real
            {ω : CollectionOutcome m n r_c | ∀ v ∈ S, initialCount ω v α < 2} ≤
          (Real.exp (1 - μ / 2)) ^ k₀ := by
      intro S hS
      rw [collectionMeasure_real_forall_mem_lt_two S α, (Finset.mem_powersetCard.mp hS).2]
      exact pow_le_pow_left₀ measureReal_nonneg (hbad_single α) k₀
    calc
      (collectionMeasure m n r_c).real
          {ω : CollectionOutcome m n r_c | m < 3 * badCount (initialCount ω) α}
          ≤ (collectionMeasure m n r_c).real
              (⋃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k₀,
                {ω : CollectionOutcome m n r_c | ∀ v ∈ S, initialCount ω v α < 2}) :=
            measureReal_mono (h₂ := MeasureTheory.measure_ne_top _ _) hcov
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k₀,
            (collectionMeasure m n r_c).real
              {ω : CollectionOutcome m n r_c | ∀ v ∈ S, initialCount ω v α < 2} := by
            induction ((Finset.univ : Finset (Fin m)).powersetCard k₀)
                using Finset.induction_on with
            | empty => simp [Measure.real]
            | @insert S T hST ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert hST]
              have hu := MeasureTheory.measureReal_union_le (μ := collectionMeasure m n r_c)
                {ω : CollectionOutcome m n r_c | ∀ v ∈ S, initialCount ω v α < 2}
                (⋃ x ∈ T, {ω : CollectionOutcome m n r_c | ∀ v ∈ x, initialCount ω v α < 2})
              linarith
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard k₀, (Real.exp (1 - μ / 2)) ^ k₀ :=
            Finset.sum_le_sum hset_bound
      _ = (m.choose k₀ : ℝ) * (Real.exp (1 - μ / 2)) ^ k₀ := by
            simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ ((m : ℝ) * Real.exp 1 / (k₀ : ℝ)) ^ k₀ * (Real.exp (1 - μ / 2)) ^ k₀ := by
            gcongr
            exact choose_le_mul_exp_div_pow m k₀ (by positivity)
      _ ≤ (3 * Real.exp 1) ^ k₀ * (Real.exp (1 - μ / 2)) ^ k₀ := by
            gcongr
            calc
              (m : ℝ) * Real.exp 1 / (k₀ : ℝ) = ((m : ℝ) / (k₀ : ℝ)) * Real.exp 1 := by ring
              _ ≤ 3 * Real.exp 1 := mul_le_mul_of_nonneg_right hm_div_k₀ (Real.exp_pos 1).le
      _ = Real.exp ((2 + Real.log 3 - μ / 2) * (k₀ : ℝ)) := by
            have h3e : 3 * Real.exp 1 = Real.exp (1 + Real.log 3) := by
              rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
              ring
            rw [h3e, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            ring
      _ ≤ Real.exp (-4 * ((m : ℝ) + Real.log n)) := by
            refine Real.exp_le_exp.mpr ?_
            have hrate : μ / 3 ≤ μ / 2 - 2 - Real.log 3 := by linarith
            have hprod1 : (2 + Real.log 3 - μ / 2) * (k₀ : ℝ) ≤ -(μ / 3) * (k₀ : ℝ) := by
              nlinarith
            have hprod2 : -(μ / 3) * (k₀ : ℝ) ≤ -(μ / 3) * ((m : ℝ) / 3) := by
              nlinarith
            have hprod3 : -(μ / 3) * ((m : ℝ) / 3) ≤ -4 * ((m : ℝ) + Real.log n) := by
              have hmul_m : 36 * ((m : ℝ) + Real.log n) ≤ μ * (m : ℝ) := by
                calc
                  36 * ((m : ℝ) + Real.log n) =
                      (36 * (1 + Real.log n / m)) * (m : ℝ) := by field_simp
                  _ ≤ μ * (m : ℝ) := mul_le_mul_of_nonneg_right hμ_ge hm_pos.le
              linarith
            linarith
  have hcomp :
      (collectionMeasure m n r_c).real {ω | SuccessfulCollectionPhase ω} =
        1 - (collectionMeasure m n r_c).real {ω | ¬ SuccessfulCollectionPhase ω} := by
    have h := measureReal_add_measureReal_compl (μ := collectionMeasure m n r_c)
      (s := {ω : CollectionOutcome m n r_c | SuccessfulCollectionPhase ω})
      (Set.toFinite _).measurableSet
    have huniv : (collectionMeasure m n r_c).real Set.univ = 1 := by simp [Measure.real]
    have hcompl :
        ({ω : CollectionOutcome m n r_c | SuccessfulCollectionPhase ω}ᶜ) =
          {ω : CollectionOutcome m n r_c | ¬ SuccessfulCollectionPhase ω} := by
      ext ω; simp
    rw [huniv, hcompl] at h
    linarith
  rw [hcomp]
  have hunion :
      {ω : CollectionOutcome m n r_c | ¬ SuccessfulCollectionPhase ω} =
        ⋃ α : Fin n,
          {ω : CollectionOutcome m n r_c | m < 3 * badCount (initialCount ω) α} := by
    ext ω
    simp [SuccessfulCollectionPhase]
  have hfail :
      (collectionMeasure m n r_c).real {ω | ¬ SuccessfulCollectionPhase ω} ≤
        Real.exp (-4 * (m : ℝ) - 3 * Real.log n) := by
    rw [hunion]
    calc
      (collectionMeasure m n r_c).real
          (⋃ α : Fin n, {ω : CollectionOutcome m n r_c | m < 3 * badCount (initialCount ω) α})
          ≤ ∑ α : Fin n,
              (collectionMeasure m n r_c).real
                {ω : CollectionOutcome m n r_c | m < 3 * badCount (initialCount ω) α} :=
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _α : Fin n, Real.exp (-4 * ((m : ℝ) + Real.log n)) :=
            Finset.sum_le_sum fun α _ ↦ hbad_coupon α
      _ = (n : ℝ) * Real.exp (-4 * ((m : ℝ) + Real.log n)) := by
            simp [Fintype.card_fin]
      _ ≤ Real.exp (-4 * (m : ℝ) - 3 * Real.log n) := by
            calc
              (n : ℝ) * Real.exp (-4 * ((m : ℝ) + Real.log n)) =
                  Real.exp (Real.log n) * Real.exp (-4 * ((m : ℝ) + Real.log n)) := by
                rw [Real.exp_log hn_pos]
              _ = Real.exp (Real.log n + -4 * ((m : ℝ) + Real.log n)) := by
                rw [← Real.exp_add]
              _ ≤ Real.exp (-4 * (m : ℝ) - 3 * Real.log n) :=
                Real.exp_le_exp.mpr (by linarith)
  linarith

/-! ### Greedy Pairwise Swapping Protocol and Surplus Invariant -/

/-- Single-step state transition of the greedy pairwise swapping protocol (`thm:mainub`, line 233):
when distinct collectors `u = p.1.1` and `w = p.1.2` interact, for each coupon `α`, if one holds
at least `2` copies and the other holds `0` copies, it transfers `1` copy to the other. -/
@[expose] def greedyStep {m n : ℕ} (s : Fin m → Fin n → ℕ) (p : DistinctCollectorPair m) :
    Fin m → Fin n → ℕ :=
  fun z α ↦
    if z = p.1.1 then
      if 2 ≤ s p.1.1 α ∧ s p.1.2 α = 0 then s p.1.1 α - 1
      else if 2 ≤ s p.1.2 α ∧ s p.1.1 α = 0 then 1
      else s p.1.1 α
    else if z = p.1.2 then
      if 2 ≤ s p.1.1 α ∧ s p.1.2 α = 0 then 1
      else if 2 ≤ s p.1.2 α ∧ s p.1.1 α = 0 then s p.1.2 α - 1
      else s p.1.2 α
    else s z α

/-- The greedy pairwise swapping protocol over `r_e` rounds (`thm:mainub`, line 233). -/
@[expose] def greedyExchangeProtocol (m n r_e : ℕ) : ExchangeProtocol m n r_e where
  step := fun _ s p ↦ greedyStep s p
  valid := fun _ s p ↦ by
    rw [validPairExchange_iff]
    refine ⟨fun z hzu hzw ↦ ?_, fun α ↦ ?_⟩
    · ext α
      simp [greedyStep, hzu, hzw]
    · have hp21 : p.1.2 ≠ p.1.1 := p.2.symm
      simp only [greedyStep, ↓reduceIte, hp21]
      split_ifs <;> omega

/-- One-step monotonicity of non-zero coupon holdings and preservation of `surplusCount - zeroCount`
under `greedyStep` (`thm:mainub`, line 235). -/
private lemma greedyStep_step_invariants {m n : ℕ} (s : Fin m → Fin n → ℕ)
    (p : DistinctCollectorPair m) (α : Fin n) :
    (∀ z : Fin m, 1 ≤ s z α → 1 ≤ greedyStep s p z α) ∧
      ((surplusCount s α : ℤ) - (zeroCount s α : ℤ) ≤
        (surplusCount (greedyStep s p) α : ℤ) - (zeroCount (greedyStep s p) α : ℤ)) := by
  classical
  have hmono : ∀ z : Fin m, 1 ≤ s z α → 1 ≤ greedyStep s p z α := by
    intro z hz
    by_cases hzu : z = p.1.1
    · subst hzu
      simp only [greedyStep, ↓reduceIte]
      split_ifs <;> omega
    · by_cases hzw : z = p.1.2
      · subst hzw
        simp only [greedyStep, p.2.symm, ↓reduceIte]
        split_ifs <;> omega
      · simp [greedyStep, hzu, hzw, hz]
  refine ⟨hmono, ?_⟩
  let u := p.1.1
  let w := p.1.2
  have huw : u ≠ w := p.2
  have hzero_le : zeroCount (greedyStep s p) α ≤ zeroCount s α := by
    simp only [zeroCount]
    refine Finset.card_le_card fun z hz ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    by_contra! hne
    have h1 : 1 ≤ greedyStep s p z α := hmono z (Nat.one_le_iff_ne_zero.mpr hne)
    omega
  by_cases h1 : 2 ≤ s u α ∧ s w α = 0
  · have hw_in : w ∈ Finset.univ.filter fun z : Fin m ↦ s z α = 0 := by
      simp [h1.2]
    have hw_out : w ∉ Finset.univ.filter fun z : Fin m ↦ greedyStep s p z α = 0 := by
      simp [greedyStep, u, w, huw.symm, h1.1, h1.2]
    have hzero_lt : zeroCount (greedyStep s p) α < zeroCount s α := by
      simp only [zeroCount]
      refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ hw_out (hsub hw_in)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      by_contra! hne
      have h1' : 1 ≤ greedyStep s p z α := hmono z (Nat.one_le_iff_ne_zero.mpr hne)
      omega
    have hsurp_ge : surplusCount s α ≤ surplusCount (greedyStep s p) α + 1 := by
      let S_old := Finset.univ.filter fun z : Fin m ↦ 2 ≤ s z α
      let S_new := Finset.univ.filter fun z : Fin m ↦ 2 ≤ greedyStep s p z α
      have hsub : S_old.erase u ⊆ S_new := by
        intro z hz
        simp only [S_old, S_new, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and] at hz ⊢
        rcases hz with ⟨hzu, hz2⟩
        by_cases hzw : z = w
        · subst hzw; omega
        · simp [greedyStep, u, w, hzu, hzw, hz2]
      have hcard_er := Finset.card_le_card hsub
      have hle_er : S_old.card ≤ (S_old.erase u).card + 1 :=
        (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1.1⟩)).ge
      exact le_trans hle_er (Nat.add_le_add_right hcard_er 1)
    omega
  · by_cases h2 : 2 ≤ s w α ∧ s u α = 0
    · have hu_in : u ∈ Finset.univ.filter fun z : Fin m ↦ s z α = 0 := by
        simp [h2.2]
      have hu_out : u ∉ Finset.univ.filter fun z : Fin m ↦ greedyStep s p z α = 0 := by
        simp [greedyStep, u, w, h2.1, h2.2]
      have hzero_lt : zeroCount (greedyStep s p) α < zeroCount s α := by
        simp only [zeroCount]
        refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ hu_out (hsub hu_in)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        by_contra! hne
        have h1' : 1 ≤ greedyStep s p z α := hmono z (Nat.one_le_iff_ne_zero.mpr hne)
        omega
      have hsurp_ge : surplusCount s α ≤ surplusCount (greedyStep s p) α + 1 := by
        let S_old := Finset.univ.filter fun z : Fin m ↦ 2 ≤ s z α
        let S_new := Finset.univ.filter fun z : Fin m ↦ 2 ≤ greedyStep s p z α
        have hsub : S_old.erase w ⊆ S_new := by
          intro z hz
          simp only [S_old, S_new, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
            true_and] at hz ⊢
          rcases hz with ⟨hzw, hz2⟩
          by_cases hzu : z = u
          · subst hzu; omega
          · simp [greedyStep, u, w, hzu, hzw, hz2]
        have hcard_er := Finset.card_le_card hsub
        have hle_er : S_old.card ≤ (S_old.erase w).card + 1 :=
          (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h2.1⟩)).ge
        exact le_trans hle_er (Nat.add_le_add_right hcard_er 1)
      omega
    · have heq_α : ∀ z : Fin m, greedyStep s p z α = s z α := fun z ↦ by
        simp only [greedyStep, u, w] at h1 h2 ⊢
        split_ifs <;> simp_all
      simp only [zeroCount, surplusCount, heq_α]
      exact le_rfl

/-- **Greedy protocol surplus-collector invariant (`thm:mainub`, line 235)**: if `ω₁` is a
successful collection phase, then at every round `k ≤ r_e` of `greedyExchangeProtocol m n r_e` and
for every coupon `α`, at least `m / 3` collectors (`m ≤ 3 * surplusCount ... α`) hold at least `2`
copies of `α`. -/
theorem greedy_protocol_invariant {m n r_c r_e : ℕ} {ω₁ : CollectionOutcome m n r_c}
    (hsucc : SuccessfulCollectionPhase ω₁) (seq : Fin r_e → DistinctCollectorPair m)
    (k : ℕ) (hk : k ≤ r_e) (α : Fin n) :
    m ≤ 3 * surplusCount
      (execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq k hk) α := by
  classical
  have hrec :
      (surplusCount (initialCount ω₁) α : ℤ) - (zeroCount (initialCount ω₁) α : ℤ) ≤
        (surplusCount
            (execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq k hk) α : ℤ) -
          (zeroCount
            (execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq k hk) α : ℤ) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hstep := greedyStep_step_invariants
        (execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq k (Nat.le_of_succ_le hk))
        (seq ⟨k, hk⟩) α
      dsimp only [greedyExchangeProtocol] at hstep
      exact (ih (Nat.le_of_succ_le hk)).trans hstep.2
  have hpart : surplusCount (initialCount ω₁) α + badCount (initialCount ω₁) α = m := by
    simp only [surplusCount, badCount]
    rw [← Finset.card_union_of_disjoint]
    · have huniv :
          ((Finset.univ.filter fun v : Fin m ↦ 2 ≤ initialCount ω₁ v α) ∪
           (Finset.univ.filter fun v : Fin m ↦ initialCount ω₁ v α < 2)) = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2
      omega
  have hzero_le_bad : zeroCount (initialCount ω₁) α ≤ badCount (initialCount ω₁) α := by
    simp only [zeroCount, badCount]
    refine Finset.card_le_card fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  have hbad3 := hsucc α
  omega

/-! ### Conditional Exchanging-Phase Convergence and Main Upper Bound -/

/-- Uniform probability measure on sequences of `r_e` independent random pairwise interactions. -/
@[expose] noncomputable def exchangeMeasure (m r_e : ℕ) :
    Measure (Fin r_e → DistinctCollectorPair m) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin r_e → DistinctCollectorPair m))

/-- Definitional unfolding of `exchangeMeasure`. -/
theorem exchangeMeasure_def (m r_e : ℕ) :
    exchangeMeasure m r_e =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin r_e → DistinctCollectorPair m)) :=
  rfl

/-- **Exchanging-phase high-probability guarantee (`thm:mainub`, lines 237–242)**: for `m ≥ 2` and
`r_e ≥ 6 m ln(m n)`, conditioned on any successful collection phase `ω₁`, executing
`greedyExchangeProtocol m n r_e` completes all collections with probability at least
`1 - (m n)⁻²`. -/
theorem greedy_protocol_exchanging_phase_prob {m n r_c r_e : ℕ} [NeZero n] (hm2 : 2 ≤ m)
    (hre : 6 * (m : ℝ) * Real.log ((m : ℝ) * n) ≤ (r_e : ℝ))
    {ω₁ : CollectionOutcome m n r_c} (hsucc : SuccessfulCollectionPhase ω₁) :
    1 - (1 / ((m : ℝ) * n)) ^ 2 ≤
      (exchangeMeasure m r_e).real
        {seq : Fin r_e → DistinctCollectorPair m |
          AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))} := by
  classical
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmn_pos : (0 : ℝ) < (m : ℝ) * n := mul_pos hm_pos hn_pos
  have hpair_pos : 0 < Fintype.card (DistinctCollectorPair m) := by
    rw [card_distinctCollectorPair]
    exact Nat.mul_pos (by omega) (by omega)
  have : Nonempty (DistinctCollectorPair m) := Fintype.card_pos_iff.mp hpair_pos
  have : IsProbabilityMeasure (exchangeMeasure m r_e) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  have hcomp :
      (exchangeMeasure m r_e).real
          {seq | AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))} =
        1 - (exchangeMeasure m r_e).real
          {seq | ¬ AllFullCollections
            (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))} := by
    have h := measureReal_add_measureReal_compl (μ := exchangeMeasure m r_e)
      (s := {seq : Fin r_e → DistinctCollectorPair m |
        AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))})
      (Set.toFinite _).measurableSet
    have huniv : (exchangeMeasure m r_e).real Set.univ = 1 := by simp [Measure.real]
    have hcompl :
        ({seq : Fin r_e → DistinctCollectorPair m |
          AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))}ᶜ) =
          {seq : Fin r_e → DistinctCollectorPair m |
            ¬ AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))} := by
      ext seq; simp
    rw [huniv, hcompl] at h
    linarith
  rw [hcomp]
  have hunion :
      {seq : Fin r_e → DistinctCollectorPair m |
          ¬ AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))} =
        ⋃ p : Fin m × Fin n,
          {seq : Fin r_e → DistinctCollectorPair m |
            runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq) p.1 p.2 = 0} := by
    ext seq
    simp only [Set.mem_ofPred_eq, allFullCollections_iff, hasFullCollection_iff,
      Set.mem_iUnion, not_forall, Nat.not_le, Nat.lt_one_iff, Prod.exists]
  have hpair_bound : ∀ (v : Fin m) (α : Fin n) (k : ℕ) (hk : k ≤ r_e),
      (exchangeMeasure m r_e).real
          {seq : Fin r_e → DistinctCollectorPair m |
            execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq k hk v α = 0} ≤
        (1 - 2 / (3 * (m : ℝ))) ^ k := by
    intro v α k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    | succ k ih =>
      intro hk
      let hk' : k ≤ r_e := Nat.le_of_succ_le hk
      let E_prev : Finset (Fin r_e → DistinctCollectorPair m) :=
        Finset.univ.filter fun seq ↦
          execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq k hk' v α = 0
      let E_next : Finset (Fin r_e → DistinctCollectorPair m) :=
        Finset.univ.filter fun seq ↦
          execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq (k + 1) hk v α = 0
      have hset_next :
          {seq : Fin r_e → DistinctCollectorPair m |
            execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq (k + 1) hk v α = 0} =
            (E_next : Set (Fin r_e → DistinctCollectorPair m)) := by
        ext seq
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, E_next, Finset.mem_filter,
          Finset.mem_univ, true_and]
      have hset_prev :
          {seq : Fin r_e → DistinctCollectorPair m |
            execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq k hk' v α = 0} =
            (E_prev : Set (Fin r_e → DistinctCollectorPair m)) := by
        ext seq
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, E_prev, Finset.mem_filter,
          Finset.mem_univ, true_and]
      rw [hset_next, exchangeMeasure, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
        Finset.coe_univ, Finset.uniformOn_univ_real_finset]
      have hih := ih hk'
      rw [hset_prev, exchangeMeasure, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
        Finset.coe_univ, Finset.uniformOn_univ_real_finset] at hih
      -- Decompose `E_next` by prefix agreement on rounds `< k`
      let proj : (Fin r_e → DistinctCollectorPair m) → (Fin k → DistinctCollectorPair m) :=
        fun seq t ↦ seq ⟨t.1, Nat.lt_of_lt_of_le t.2 hk'⟩
      have hpref_eq : ∀ (j : ℕ) (hj : j ≤ r_e) (seq₁ seq₂ : Fin r_e → DistinctCollectorPair m),
          (∀ t : Fin j, seq₁ ⟨t.1, Nat.lt_of_lt_of_le t.2 hj⟩ =
            seq₂ ⟨t.1, Nat.lt_of_lt_of_le t.2 hj⟩) →
          execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq₁ j hj =
            execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq₂ j hj := by
        intro j
        induction j with
        | zero => intro _ _ _ _; rfl
        | succ j ihj =>
          intro hj seq₁ seq₂ hproj
          rw [execPrefix_succ, execPrefix_succ]
          have hsub := ihj (Nat.le_of_succ_le hj) seq₁ seq₂ fun t ↦
            hproj ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩
          have hround := hproj ⟨j, Nat.lt_succ_self j⟩
          rw [hsub, hround]
      -- Count how many extensions of each good prefix survive round `k`
      let P_good : Finset (Fin k → DistinctCollectorPair m) :=
        Finset.univ.image proj |>.filter fun pref ↦
          ∃ seq ∈ E_prev, proj seq = pref
      have hE_prev_card :
          E_prev.card = P_good.card * (Fintype.card (DistinctCollectorPair m)) ^ (r_e - k) := by
        let e : {seq : Fin r_e → DistinctCollectorPair m // seq ∈ E_prev} ≃
            {pref : Fin k → DistinctCollectorPair m // pref ∈ P_good} ×
              (Fin (r_e - k) → DistinctCollectorPair m) :=
          { toFun := fun seq ↦
              (⟨proj seq.1, Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨seq.1, Finset.mem_univ _, rfl⟩, ⟨seq.1, seq.2, rfl⟩⟩⟩,
               fun s ↦ seq.1 ⟨k + s.1, by omega⟩)
            invFun := fun q ↦
              ⟨fun t ↦ if h : (t : ℕ) < k then q.1.1 ⟨t, h⟩ else q.2 ⟨(t : ℕ) - k, by omega⟩, by
                obtain ⟨_, ⟨seq₀, hseq₀, hproj₀⟩⟩ := Finset.mem_filter.mp q.1.2
                simp only [E_prev, Finset.mem_filter, Finset.mem_univ, true_and] at hseq₀ ⊢
                have hpeq : ∀ t : Fin k,
                    (if h : (t.1 : ℕ) < k then q.1.1 ⟨t.1, h⟩
                      else q.2 ⟨(t.1 : ℕ) - k, by omega⟩) =
                      seq₀ ⟨t.1, Nat.lt_of_lt_of_le t.2 hk'⟩ := by
                  intro t
                  have ht : (t.1 : ℕ) < k := t.isLt
                  simp only [ht, ↓reduceDIte]
                  exact (congrFun hproj₀ t).symm
                rw [hpref_eq k hk' _ seq₀ hpeq]
                exact hseq₀⟩
            left_inv := fun seq ↦ by
              refine Subtype.ext (funext fun t ↦ ?_)
              by_cases h : (t : ℕ) < k
              · simp [proj, h]
              · simp only [h, ↓reduceDIte]
                exact congrArg seq.1 (Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp h)))
            right_inv := fun q ↦ by
              refine Prod.ext (Subtype.ext (funext fun s ↦ ?_)) (funext fun s ↦ ?_)
              · simp [proj, s.isLt]
              · have hnot : ¬ (k + s.1 < k) := by omega
                simp only [hnot, ↓reduceDIte]
                exact congrArg q.2 (Fin.ext (by dsimp; omega)) }
        have hcongr := Fintype.card_congr e
        rw [← Fintype.card_coe, hcongr, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      -- Elements of `E_next` project into `P_good` and avoid `2 * G` hitting pairs at step `k`
      let C := Fintype.card (DistinctCollectorPair m)
      have hE_next_card :
          (E_next.card : ℝ) ≤ (P_good.card : ℝ) * ((1 - 2 / (3 * (m : ℝ))) * (C : ℝ)) *
            (C : ℝ) ^ (r_e - (k + 1)) := by
        -- Partition `E_next` by `proj seq ∈ P_good`
        have hsub_P : ∀ seq ∈ E_next, proj seq ∈ P_good := by
          intro seq hseq
          have hseq' := (Finset.mem_filter.mp hseq).2
          rw [execPrefix_succ] at hseq'
          have hv0_prev :
              execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq k hk' v α = 0 := by
            by_contra! hne
            have h1 := (greedyStep_step_invariants
              (execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq k hk')
              (seq ⟨k, hk⟩) α).1 v (Nat.one_le_iff_ne_zero.mpr hne)
            dsimp only [greedyExchangeProtocol] at hseq'
            exact absurd hseq' (Nat.ne_of_gt h1)
          have hmem_prev : seq ∈ E_prev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_prev⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨seq, Finset.mem_univ _, rfl⟩, ⟨seq, hmem_prev, rfl⟩⟩
        have hpart :
            E_next = P_good.biUnion fun pref ↦ E_next.filter fun seq ↦ proj seq = pref := by
          ext seq
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun h ↦ ⟨proj seq, hsub_P seq h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
        have hdisj : (↑P_good : Set (Fin k → DistinctCollectorPair m)).PairwiseDisjoint
            fun pref ↦ E_next.filter fun seq ↦ proj seq = pref := by
          intro p₁ _ p₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro seq h₁ h₂
          simp only [Finset.mem_filter] at h₁ h₂
          exact hne (h₁.2.symm.trans h₂.2)
        rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
        have hfib_le : ∀ pref ∈ P_good,
            ((E_next.filter fun seq ↦ proj seq = pref).card : ℝ) ≤
              ((1 - 2 / (3 * (m : ℝ))) * (C : ℝ)) * (C : ℝ) ^ (r_e - (k + 1)) := by
          intro pref hpref
          obtain ⟨_, ⟨seq₀, hseq₀, hproj₀⟩⟩ := Finset.mem_filter.mp hpref
          let s_k := execPrefix (greedyExchangeProtocol m n r_e) (initialCount ω₁) seq₀ k hk'
          have hv0 : s_k v α = 0 := (Finset.mem_filter.mp hseq₀).2
          let G : Finset (Fin m) := Finset.univ.filter fun u : Fin m ↦ 2 ≤ s_k u α
          have hG3 : m ≤ 3 * G.card := greedy_protocol_invariant hsucc seq₀ k hk' α
          have hv_not_G : v ∉ G := by simp [G, hv0]
          let GoodPairs : Finset (DistinctCollectorPair m) :=
            Finset.univ.filter fun q : DistinctCollectorPair m ↦
              (q.1.1 = v ∧ q.1.2 ∈ G) ∨ (q.1.2 = v ∧ q.1.1 ∈ G)
          have hGood_card : GoodPairs.card = 2 * G.card := by
            let e_gp : (G ⊕ G) ≃ {q : DistinctCollectorPair m // q ∈ GoodPairs} :=
              { toFun := fun x ↦
                  match x with
                  | Sum.inl u =>
                    ⟨⟨(v, u.1), fun h : v = u.1 ↦ hv_not_G (h ▸ u.2)⟩, by
                      simp [GoodPairs, u.2]⟩
                  | Sum.inr u =>
                    ⟨⟨(u.1, v), fun h : u.1 = v ↦ hv_not_G (h.symm ▸ u.2)⟩, by
                      simp [GoodPairs, u.2]⟩
                invFun := fun q ↦
                  if h : q.1.1.1 = v then
                    Sum.inl ⟨q.1.1.2, by
                      have hq := (Finset.mem_filter.mp q.2).2
                      rcases hq with ⟨_, hu⟩ | ⟨hv2, _⟩
                      · exact hu
                      · exact absurd (h.trans hv2.symm) q.1.2⟩
                  else
                    Sum.inr ⟨q.1.1.1, by
                      have hq := (Finset.mem_filter.mp q.2).2
                      rcases hq with ⟨hv1, _⟩ | ⟨_, hu⟩
                      · exact absurd hv1 h
                      · exact hu⟩
                left_inv := fun x ↦ by
                  rcases x with u | u
                  · simp
                  · have huv : u.1 ≠ v := fun h ↦ hv_not_G (h ▸ u.2)
                    simp [huv]
                right_inv := fun q ↦ by
                  apply Subtype.ext
                  apply Subtype.ext
                  dsimp only
                  split_ifs with h
                  · exact Prod.ext h.symm rfl
                  · have hq := (Finset.mem_filter.mp q.2).2
                    rcases hq with ⟨hv1, _⟩ | ⟨hv2, _⟩
                    · exact absurd hv1 h
                    · exact Prod.ext rfl hv2.symm }
            have hcongr := Fintype.card_congr e_gp
            simp only [Fintype.card_sum, Fintype.card_subtype,
              Finset.filter_mem_eq_inter, Finset.univ_inter] at hcongr
            omega
          let BadPairs : Finset (DistinctCollectorPair m) := Finset.univ \ GoodPairs
          have hBad_card : BadPairs.card = C - 2 * G.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hGood_card]
          have hfib_nat :
              (E_next.filter fun seq ↦ proj seq = pref).card ≤
                BadPairs.card * C ^ (r_e - (k + 1)) := by
            let f :
                {seq : Fin r_e → DistinctCollectorPair m //
                  seq ∈ E_next.filter fun seq ↦ proj seq = pref} →
                BadPairs × (Fin (r_e - (k + 1)) → DistinctCollectorPair m) :=
              fun seq ↦
                (⟨seq.1 ⟨k, hk⟩, by
                  rw [Finset.mem_sdiff]
                  refine ⟨Finset.mem_univ _, fun hgp ↦ ?_⟩
                  obtain ⟨hnext, hproj⟩ := Finset.mem_filter.mp seq.2
                  have h1 : greedyStep s_k (seq.1 ⟨k, hk⟩) v α = 0 := by
                    have h0 := (Finset.mem_filter.mp hnext).2
                    rw [execPrefix_succ, hpref_eq k hk' seq.1 seq₀ fun t ↦
                      congrFun (hproj.trans hproj₀.symm) t] at h0
                    exact h0
                  have hgp' := (Finset.mem_filter.mp hgp).2
                  dsimp only [greedyStep] at h1
                  rcases hgp' with ⟨hq1, hq2⟩ | ⟨hq2, hq1⟩
                  · have hu2 : 2 ≤ s_k (seq.1 ⟨k, hk⟩).1.2 α := (Finset.mem_filter.mp hq2).2
                    split_ifs at h1 <;> omega
                  · have hu2 : 2 ≤ s_k (seq.1 ⟨k, hk⟩).1.1 α := (Finset.mem_filter.mp hq1).2
                    split_ifs at h1 <;> omega⟩,
                 fun s ↦ seq.1 ⟨k + 1 + s.1, by omega⟩)
            have hf_inj : Function.Injective f := by
              intro seq₁ seq₂ heq
              refine Subtype.ext (funext fun t ↦ ?_)
              obtain ⟨_, hp₁⟩ := Finset.mem_filter.mp seq₁.2
              obtain ⟨_, hp₂⟩ := Finset.mem_filter.mp seq₂.2
              by_cases htk : (t : ℕ) < k
              · exact congrFun (hp₁.trans hp₂.symm) ⟨t, htk⟩
              · by_cases hteq : (t : ℕ) = k
                · have htfin : t = ⟨k, hk⟩ := Fin.ext hteq
                  subst htfin
                  exact Subtype.ext_iff.mp (Prod.ext_iff.mp heq).1
                · have hgt : k + 1 ≤ (t : ℕ) := by omega
                  have htfin : t = ⟨k + 1 + ((t : ℕ) - (k + 1)), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [htfin]
                  exact congrFun (Prod.ext_iff.mp heq).2 ⟨(t : ℕ) - (k + 1), by omega⟩
            have hst :
                (E_next.filter fun seq ↦ proj seq = pref).card =
                  Fintype.card {seq // seq ∈ E_next.filter fun seq ↦ proj seq = pref} := by
              rw [Fintype.card_subtype]
              simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
            calc
              (E_next.filter fun seq ↦ proj seq = pref).card
                  = Fintype.card {seq // seq ∈ E_next.filter fun seq ↦ proj seq = pref} := hst
              _ ≤ Fintype.card (BadPairs × (Fin (r_e - (k + 1)) → DistinctCollectorPair m)) :=
                      Fintype.card_le_of_injective f hf_inj
              _ = BadPairs.card * C ^ (r_e - (k + 1)) := by
                      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
          have hfib_real :
              ((E_next.filter fun seq ↦ proj seq = pref).card : ℝ) ≤
                (BadPairs.card : ℝ) * (C : ℝ) ^ (r_e - (k + 1)) := by
            exact_mod_cast hfib_nat
          have hBad_real : (BadPairs.card : ℝ) ≤ (1 - 2 / (3 * (m : ℝ))) * (C : ℝ) := by
            have h2GC : 2 * G.card ≤ C := by
              have hC_eq : C = m * (m - 1) := card_distinctCollectorPair m
              have hG_le : G.card ≤ m - 1 := by
                have hsub_er : G ⊆ Finset.univ.erase v := by
                  intro u hu
                  exact Finset.mem_erase.mpr ⟨fun h ↦ hv_not_G (h ▸ hu), Finset.mem_univ _⟩
                have := Finset.card_le_card hsub_er
                simpa using this
              rw [hC_eq]
              nlinarith
            rw [hBad_card, Nat.cast_sub h2GC]
            have hC_real : (C : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
              have hC_eq : C = m * (m - 1) := card_distinctCollectorPair m
              rw [hC_eq, Nat.cast_mul, Nat.cast_sub (by omega)]
              ring
            have hG_real : (m : ℝ) ≤ 3 * (G.card : ℝ) := by exact_mod_cast hG3
            have hC_le_m2 : (C : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
              rw [hC_real]
              nlinarith
            have hfrac : (2 / (3 * (m : ℝ))) * (C : ℝ) ≤ 2 * (G.card : ℝ) := by
              calc
                (2 / (3 * (m : ℝ))) * (C : ℝ) ≤ (2 / (3 * (m : ℝ))) * ((m : ℝ) * (m : ℝ)) :=
                  mul_le_mul_of_nonneg_left hC_le_m2 (by positivity)
                _ = (2 / 3) * (m : ℝ) := by field_simp
                _ ≤ 2 * (G.card : ℝ) := by linarith
            push_cast
            linarith
          exact hfib_real.trans (mul_le_mul_of_nonneg_right hBad_real (by positivity))
        calc
          ∑ pref ∈ P_good, ((E_next.filter fun seq ↦ proj seq = pref).card : ℝ)
              ≤ ∑ _pref ∈ P_good,
                  ((1 - 2 / (3 * (m : ℝ))) * (C : ℝ)) * (C : ℝ) ^ (r_e - (k + 1)) :=
                Finset.sum_le_sum hfib_le
          _ = (P_good.card : ℝ) * ((1 - 2 / (3 * (m : ℝ))) * (C : ℝ)) *
                (C : ℝ) ^ (r_e - (k + 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                ring
      have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hpair_pos
      have hpow_k : (C : ℝ) ^ (r_e - k) = (C : ℝ) * (C : ℝ) ^ (r_e - (k + 1)) := by
        have hsub : r_e - k = (r_e - (k + 1)) + 1 := by omega
        rw [hsub, pow_succ']
      have hcard_univ : (Fintype.card (Fin r_e → DistinctCollectorPair m) : ℝ) = (C : ℝ) ^ r_e := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [hcard_univ]
      have hstep_div :
          (E_next.card : ℝ) / (C : ℝ) ^ r_e ≤
            (1 - 2 / (3 * (m : ℝ))) * ((E_prev.card : ℝ) / (C : ℝ) ^ r_e) := by
        rw [div_le_iff₀ (by positivity)]
        have hprev_real : (E_prev.card : ℝ) = (P_good.card : ℝ) * (C : ℝ) ^ (r_e - k) := by
          exact_mod_cast hE_prev_card
        calc
          (E_next.card : ℝ) ≤ (P_good.card : ℝ) * ((1 - 2 / (3 * (m : ℝ))) * (C : ℝ)) *
              (C : ℝ) ^ (r_e - (k + 1)) := hE_next_card
          _ = (1 - 2 / (3 * (m : ℝ))) *
              ((P_good.card : ℝ) * ((C : ℝ) * (C : ℝ) ^ (r_e - (k + 1)))) := by ring
          _ = (1 - 2 / (3 * (m : ℝ))) * (E_prev.card : ℝ) := by rw [← hpow_k, ← hprev_real]
          _ = (1 - 2 / (3 * (m : ℝ))) * ((E_prev.card : ℝ) / (C : ℝ) ^ r_e) * (C : ℝ) ^ r_e := by
              field_simp
      rw [hcard_univ] at hih
      calc
        (E_next.card : ℝ) / (C : ℝ) ^ r_e
            ≤ (1 - 2 / (3 * (m : ℝ))) * ((E_prev.card : ℝ) / (C : ℝ) ^ r_e) := hstep_div
        _ ≤ (1 - 2 / (3 * (m : ℝ))) * (1 - 2 / (3 * (m : ℝ))) ^ k :=
              mul_le_mul_of_nonneg_left hih (by
                have : 2 / (3 * (m : ℝ)) ≤ 1 := by
                  rw [div_le_one (by positivity)]
                  linarith
                linarith)
        _ = (1 - 2 / (3 * (m : ℝ))) ^ (k + 1) := by rw [pow_succ']
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hsingle : ∀ p : Fin m × Fin n,
      (exchangeMeasure m r_e).real
          {seq : Fin r_e → DistinctCollectorPair m |
            runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq) p.1 p.2 = 0} ≤
        (1 / ((m : ℝ) * n)) ^ 3 := by
    intro p
    have hbase0 : 0 ≤ 1 - 2 / (3 * (m : ℝ)) := by
      have : 2 / (3 * (m : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    calc
      (exchangeMeasure m r_e).real
          {seq : Fin r_e → DistinctCollectorPair m |
            runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq) p.1 p.2 = 0}
          ≤ (1 - 2 / (3 * (m : ℝ))) ^ r_e := hpair_bound p.1 p.2 r_e le_rfl
      _ ≤ (Real.exp (-(2 / (3 * (m : ℝ))))) ^ r_e :=
            pow_le_pow_left₀ hbase0 (one_sub_le_exp_neg _) r_e
      _ = Real.exp (-(2 / (3 * (m : ℝ))) * r_e) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
      _ ≤ Real.exp (-4 * Real.log ((m : ℝ) * n)) := by
            refine Real.exp_le_exp.mpr ?_
            have hdiv : 4 * Real.log ((m : ℝ) * n) ≤ (2 / (3 * (m : ℝ))) * r_e := by
              calc
                4 * Real.log ((m : ℝ) * n) =
                    (2 / (3 * (m : ℝ))) * (6 * (m : ℝ) * Real.log ((m : ℝ) * n)) := by
                  field_simp
                  ring
                _ ≤ (2 / (3 * (m : ℝ))) * (r_e : ℝ) :=
                    mul_le_mul_of_nonneg_left hre (by positivity)
            linarith
      _ ≤ Real.exp (-3 * Real.log ((m : ℝ) * n)) := by
            refine Real.exp_le_exp.mpr ?_
            have hlog0 : 0 ≤ Real.log ((m : ℝ) * n) := Real.log_nonneg (by
              have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
              have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n)
              nlinarith)
            linarith
      _ = (Real.exp (-Real.log ((m : ℝ) * n))) ^ (3 : ℕ) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
      _ = (1 / ((m : ℝ) * n)) ^ 3 := by
            rw [Real.exp_neg, Real.exp_log hmn_pos, one_div]
  have hfail :
      (exchangeMeasure m r_e).real
          {seq | ¬ AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))} ≤
        (1 / ((m : ℝ) * n)) ^ 2 := by
    rw [hunion]
    calc
      (exchangeMeasure m r_e).real
          (⋃ p : Fin m × Fin n,
            {seq : Fin r_e → DistinctCollectorPair m |
              runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq) p.1 p.2 = 0})
          ≤ ∑ p : Fin m × Fin n,
              (exchangeMeasure m r_e).real
                {seq : Fin r_e → DistinctCollectorPair m |
                  runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq) p.1 p.2 = 0} :=
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin m × Fin n, (1 / ((m : ℝ) * n)) ^ 3 :=
            Finset.sum_le_sum fun p _ ↦ hsingle p
      _ = ((m : ℝ) * n) * (1 / ((m : ℝ) * n)) ^ 3 := by
            simp [Fintype.card_prod, Fintype.card_fin]
      _ = (1 / ((m : ℝ) * n)) ^ 2 := by field_simp
  linarith

/-- **Theorem `thm:mainub` (Main Upper Bound)**: if `r_c ≥ 36 (n + (n ln n) / m)`, then there
exists `r_e = O(m log(m n))` (specifically `r_e = 0` when `m = 1`, and
`r_e = ⌈6 m ln(m n)⌉` when `m ≥ 2`) and a valid pairwise exchange protocol `P` such that all `m`
collectors obtain full collections of `n` coupons with probability at least `1 - (m n)⁻¹`. -/
theorem main_upper_bound {m n r_c : ℕ} [NeZero m] [NeZero n]
    (hrc : 36 * ((n : ℝ) + (n : ℝ) * Real.log n / m) ≤ (r_c : ℝ)) :
    ∃ (r_e : ℕ) (P : ExchangeProtocol m n r_e),
      (r_e : ℝ) ≤ 6 * (m : ℝ) * Real.log ((m : ℝ) * n) + 1 ∧
      1 - 1 / ((m : ℝ) * n) ≤
        (protocolMeasure m n r_c r_e).real
          {ω : ProtocolOutcome m n r_c r_e | AllFullCollections (runProtocol P ω)} := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmn_pos : (0 : ℝ) < (m : ℝ) * n := mul_pos hm_pos hn_pos
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨0, greedyExchangeProtocol 1 n 0, ?_, ?_⟩
    · simp only [CharP.cast_eq_zero, Nat.cast_one, one_mul]
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
        exact_mod_cast Nat.one_le_of_lt (NeZero.pos n))
      linarith
    · have hmap :
          (protocolMeasure 1 n r_c 0).map Prod.fst = collectionMeasure 1 n r_c := by
        rw [protocolMeasure_def, collectionMeasure_def]
        ext S hS
        rw [Measure.map_apply (measurable_of_finite _) hS,
          ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
          ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
          Finset.coe_univ, Finset.coe_univ]
        let F₂ : Finset (ProtocolOutcome 1 n r_c 0) := Finset.univ.filter fun ω ↦ ω.1 ∈ S
        let F₁ : Finset (CollectionOutcome 1 n r_c) := Finset.univ.filter fun ω ↦ ω ∈ S
        have hpre : Prod.fst ⁻¹' S = (F₂ : Set (ProtocolOutcome 1 n r_c 0)) := by
          ext ω; simp [F₂]
        have hSfin : S = (F₁ : Set (CollectionOutcome 1 n r_c)) := by ext ω; simp [F₁]
        rw [hpre, hSfin]
        simp only [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.univ,
          Set.univ_inter, Measure.count_apply_finset, Measure.count_univ,
          ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          pow_zero, mul_one]
        have hcard : F₂.card = F₁.card := by
          refine Finset.card_bij (fun ω _ ↦ ω.1) (fun ω hω ↦ ?_)
            (fun ω₁ _ ω₂ _ h ↦ Prod.ext h (Subsingleton.elim _ _))
            (fun ω₁ hω₁ ↦ ⟨(ω₁, fun t ↦ Fin.elim0 t), ?_, rfl⟩)
          · simp only [F₂, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
            exact hω
          · simp only [F₂, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hω₁ ⊢
            exact hω₁
        rw [hcard]
      have hpreE :
          {ω : ProtocolOutcome 1 n r_c 0 |
              AllFullCollections (runProtocol (greedyExchangeProtocol 1 n 0) ω)} =
            Prod.fst ⁻¹'
              {ω₁ : CollectionOutcome 1 n r_c | AllFullCollections (initialCount ω₁)} := by
        ext ω
        simp only [runProtocol_def, execPrefix_zero, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [hpreE, Measure.real_def,
        ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
        ← Measure.real_def, hmap]
      have hrc' : 2 * (n : ℝ) * Real.log ((1 : ℕ) * (n : ℝ)) ≤ (r_c : ℝ) := by
        simp only [Nat.cast_one, one_mul, div_one] at hrc ⊢
        have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
          exact_mod_cast Nat.one_le_of_lt (NeZero.pos n))
        linarith
      exact no_exchange_upper_bound hrc'
  · have hm2 : 2 ≤ m := by
      have := NeZero.pos m
      omega
    let r_e : ℕ := Nat.ceil (6 * (m : ℝ) * Real.log ((m : ℝ) * n))
    have hmn1 : (1 : ℝ) ≤ (m : ℝ) * n := by
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n)
      nlinarith
    have hre_ge : 6 * (m : ℝ) * Real.log ((m : ℝ) * n) ≤ (r_e : ℝ) := Nat.le_ceil _
    have hre_le : (r_e : ℝ) ≤ 6 * (m : ℝ) * Real.log ((m : ℝ) * n) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg hmn1))).le
    refine ⟨r_e, greedyExchangeProtocol m n r_e, hre_le, ?_⟩
    have hpair_pos : 0 < Fintype.card (DistinctCollectorPair m) := by
      rw [card_distinctCollectorPair]
      exact Nat.mul_pos (by omega) (by omega)
    have : Nonempty (DistinctCollectorPair m) := Fintype.card_pos_iff.mp hpair_pos
    have : IsProbabilityMeasure (protocolMeasure m n r_c r_e) :=
      TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
    have hcomp :
        (protocolMeasure m n r_c r_e).real
            {ω : ProtocolOutcome m n r_c r_e |
              AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) ω)} =
          1 - (protocolMeasure m n r_c r_e).real
            {ω : ProtocolOutcome m n r_c r_e |
              ¬ AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) ω)} := by
      have h := measureReal_add_measureReal_compl (μ := protocolMeasure m n r_c r_e)
        (s := {ω : ProtocolOutcome m n r_c r_e |
          AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) ω)})
        (Set.toFinite _).measurableSet
      have huniv : (protocolMeasure m n r_c r_e).real Set.univ = 1 := by simp [Measure.real]
      have hcompl :
          ({ω : ProtocolOutcome m n r_c r_e |
            AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) ω)}ᶜ) =
            {ω : ProtocolOutcome m n r_c r_e |
              ¬ AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) ω)} := by
        ext ω; simp
      rw [huniv, hcompl] at h
      linarith
    rw [hcomp]
    -- Split failure event into collection failure or successful collection with exchange failure
    let C := Fintype.card (DistinctCollectorPair m)
    let E_col_fail : Finset (CollectionOutcome m n r_c) :=
      Finset.univ.filter fun ω₁ ↦ ¬ SuccessfulCollectionPhase ω₁
    let E_col_succ : Finset (CollectionOutcome m n r_c) :=
      Finset.univ.filter fun ω₁ ↦ SuccessfulCollectionPhase ω₁
    let E_all_fail : Finset (ProtocolOutcome m n r_c r_e) :=
      Finset.univ.filter fun ω ↦
        ¬ AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) ω)
    have hset_all :
        {ω : ProtocolOutcome m n r_c r_e |
            ¬ AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) ω)} =
          (E_all_fail : Set (ProtocolOutcome m n r_c r_e)) := by
      ext ω; simp [E_all_fail]
    have hset_col :
        {ω₁ : CollectionOutcome m n r_c | ¬ SuccessfulCollectionPhase ω₁} =
          (E_col_fail : Set (CollectionOutcome m n r_c)) := by
      ext ω₁; simp [E_col_fail]
    have hcol_prob := successful_collection_phase_prob hrc
    have hcol_fail_prob :
        (E_col_fail.card : ℝ) / ((n : ℝ) ^ r_c) ^ m ≤
          Real.exp (-4 * (m : ℝ) - 3 * Real.log n) := by
      have h1 : (collectionMeasure m n r_c).real
          {ω₁ : CollectionOutcome m n r_c | ¬ SuccessfulCollectionPhase ω₁} ≤
            Real.exp (-4 * (m : ℝ) - 3 * Real.log n) := by
        have h := measureReal_add_measureReal_compl (μ := collectionMeasure m n r_c)
          (s := {ω₁ : CollectionOutcome m n r_c | SuccessfulCollectionPhase ω₁})
          (Set.toFinite _).measurableSet
        have huniv : (collectionMeasure m n r_c).real Set.univ = 1 := by simp [Measure.real]
        have hcompl :
            ({ω₁ : CollectionOutcome m n r_c | SuccessfulCollectionPhase ω₁}ᶜ) =
              {ω₁ : CollectionOutcome m n r_c | ¬ SuccessfulCollectionPhase ω₁} := by
          ext ω₁; simp
        rw [huniv, hcompl] at h
        linarith [hcol_prob]
      rw [hset_col, collectionMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
        Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow] at h1
      exact h1
    have hcard_split :
        (E_all_fail.card : ℝ) ≤
          (E_col_fail.card : ℝ) * (C : ℝ) ^ r_e +
            (((n : ℝ) ^ r_c) ^ m) * ((1 / ((m : ℝ) * n)) ^ 2 * (C : ℝ) ^ r_e) := by
      have hsub_u : E_all_fail ⊆
          (E_col_fail ×ˢ Finset.univ) ∪
            (E_col_succ.biUnion fun ω₁ ↦
              (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                ¬ AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))).image
                fun seq ↦ (ω₁, seq)) := by
        intro ω hω
        simp only [E_all_fail, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        rw [Finset.mem_union]
        by_cases hsucc : SuccessfulCollectionPhase ω.1
        · right
          simp only [E_col_succ, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image]
          exact ⟨ω.1, hsucc, ω.2, hω, Prod.mk.eta⟩
        · left
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc⟩, Finset.mem_univ _⟩
      have hcard_u := Finset.card_le_card hsub_u
      have hcard_u2 := hcard_u.trans (Finset.card_union_le _ _)
      have hdisj : (↑E_col_succ : Set (CollectionOutcome m n r_c)).PairwiseDisjoint
          fun ω₁ ↦
            (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              ¬ AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))).image
              fun seq ↦ (ω₁, seq) := by
        intro ω₁ _ ω₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro ω h₁ h₂
        simp only [Finset.mem_image, Finset.mem_filter] at h₁ h₂
        obtain ⟨s₁, _, rfl⟩ := h₁
        obtain ⟨s₂, _, heq⟩ := h₂
        exact hne (Prod.ext_iff.mp heq).1.symm
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Finset.card_biUnion hdisj] at hcard_u2
      have hcard_u2_real :
          (E_all_fail.card : ℝ) ≤
            (E_col_fail.card : ℝ) * (C : ℝ) ^ r_e +
              ∑ ω₁ ∈ E_col_succ,
                (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                  ¬ AllFullCollections
                    (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))).image
                  fun seq ↦ (ω₁, seq)).card : ℝ) := by
        exact_mod_cast hcard_u2
      have hsum_succ :
          ∑ ω₁ ∈ E_col_succ,
            (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              ¬ AllFullCollections
                (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))).image
              fun seq ↦ (ω₁, seq)).card : ℝ) ≤
            (((n : ℝ) ^ r_c) ^ m) * ((1 / ((m : ℝ) * n)) ^ 2 * (C : ℝ) ^ r_e) := by
        have hterm : ∀ ω₁ ∈ E_col_succ,
            (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              ¬ AllFullCollections
                (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))).image
              fun seq ↦ (ω₁, seq)).card : ℝ) ≤
              (1 / ((m : ℝ) * n)) ^ 2 * (C : ℝ) ^ r_e := by
          intro ω₁ hω₁
          have hsucc := (Finset.mem_filter.mp hω₁).2
          have himg_le :
              ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                ¬ AllFullCollections
                  (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))).image
                fun seq ↦ (ω₁, seq)).card ≤
                (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                  ¬ AllFullCollections
                    (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))).card :=
            Finset.card_image_le
          have hex := greedy_protocol_exchanging_phase_prob hm2 hre_ge hsucc
          have : IsProbabilityMeasure (exchangeMeasure m r_e) :=
            TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
          have hex_fail :
              (exchangeMeasure m r_e).real
                  {seq : Fin r_e → DistinctCollectorPair m |
                    ¬ AllFullCollections
                      (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))} ≤
                (1 / ((m : ℝ) * n)) ^ 2 := by
            have h := measureReal_add_measureReal_compl (μ := exchangeMeasure m r_e)
              (s := {seq : Fin r_e → DistinctCollectorPair m |
                AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))})
              (Set.toFinite _).measurableSet
            have huniv : (exchangeMeasure m r_e).real Set.univ = 1 := by simp [Measure.real]
            have hcompl :
                ({seq : Fin r_e → DistinctCollectorPair m |
                  AllFullCollections (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))}ᶜ) =
                  {seq : Fin r_e → DistinctCollectorPair m |
                    ¬ AllFullCollections
                      (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))} := by
              ext seq; simp
            rw [huniv, hcompl] at h
            linarith
          have hset_ex :
              {seq : Fin r_e → DistinctCollectorPair m |
                  ¬ AllFullCollections
                    (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))} =
                ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                  ¬ AllFullCollections
                    (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))) :
                  Set (Fin r_e → DistinctCollectorPair m)) := by
            ext seq; simp
          rw [hset_ex, exchangeMeasure, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
            Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_fun,
            Fintype.card_fin, Nat.cast_pow] at hex_fail
          have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hpair_pos
          have himg_real :
              (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                ¬ AllFullCollections
                  (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))).image
                fun seq ↦ (ω₁, seq)).card : ℝ) ≤
                ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                  ¬ AllFullCollections
                    (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))).card : ℝ) := by
            exact_mod_cast himg_le
          rw [div_le_iff₀ (by positivity)] at hex_fail
          linarith
        calc
          ∑ ω₁ ∈ E_col_succ,
              (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                ¬ AllFullCollections
                  (runProtocol (greedyExchangeProtocol m n r_e) (ω₁, seq))).image
                fun seq ↦ (ω₁, seq)).card : ℝ)
              ≤ ∑ _ω₁ ∈ E_col_succ, (1 / ((m : ℝ) * n)) ^ 2 * (C : ℝ) ^ r_e :=
                Finset.sum_le_sum hterm
          _ = (E_col_succ.card : ℝ) * ((1 / ((m : ℝ) * n)) ^ 2 * (C : ℝ) ^ r_e) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((n : ℝ) ^ r_c) ^ m) * ((1 / ((m : ℝ) * n)) ^ 2 * (C : ℝ) ^ r_e) := by
                gcongr
                have hle_u : E_col_succ.card ≤ Fintype.card (CollectionOutcome m n r_c) :=
                  Finset.card_le_univ _
                rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
                  Fintype.card_fin] at hle_u
                exact_mod_cast hle_u
      linarith
    rw [hset_all, protocolMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    push_cast
    have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hpair_pos
    have hden_pos : (0 : ℝ) < ((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e := by positivity
    have hfail_tot :
        (E_all_fail.card : ℝ) / (((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e) ≤
          Real.exp (-4 * (m : ℝ) - 3 * Real.log n) + (1 / ((m : ℝ) * n)) ^ 2 := by
      calc
        (E_all_fail.card : ℝ) / (((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e)
            ≤ ((E_col_fail.card : ℝ) * (C : ℝ) ^ r_e +
                (((n : ℝ) ^ r_c) ^ m) * ((1 / ((m : ℝ) * n)) ^ 2 * (C : ℝ) ^ r_e)) /
                (((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e) :=
              div_le_div_of_nonneg_right hcard_split hden_pos.le
        _ = (E_col_fail.card : ℝ) / ((n : ℝ) ^ r_c) ^ m + (1 / ((m : ℝ) * n)) ^ 2 := by
              field_simp
        _ ≤ Real.exp (-4 * (m : ℝ) - 3 * Real.log n) + (1 / ((m : ℝ) * n)) ^ 2 := by
              linarith
    -- Numerical inequality: `exp(-4 m - 3 ln n) + (m n)⁻² ≤ (m n)⁻¹` for `m ≥ 2, n ≥ 1`
    have hexp_le : Real.exp (-4 * (m : ℝ) - 3 * Real.log n) ≤ 1 / (2 * ((m : ℝ) * n)) := by
      have hm_exp : 2 * (m : ℝ) ≤ Real.exp (4 * (m : ℝ)) := by
        linarith [Real.add_one_le_exp (4 * (m : ℝ))]
      have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n)
        calc
          (n : ℝ) = (n : ℝ) * 1 := by ring
          _ ≤ (n : ℝ) * ((n : ℝ) * (n : ℝ)) := by nlinarith
          _ = (n : ℝ) ^ (3 : ℕ) := by ring
      have hexp3 : Real.exp (3 * Real.log n) = (n : ℝ) ^ (3 : ℕ) := by
        rw [show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
      have hprod_le : 2 * ((m : ℝ) * n) ≤ Real.exp (4 * (m : ℝ) + 3 * Real.log n) := by
        rw [Real.exp_add, hexp3]
        nlinarith [Real.exp_pos (4 * (m : ℝ))]
      rw [show -4 * (m : ℝ) - 3 * Real.log n = -(4 * (m : ℝ) + 3 * Real.log n) by ring,
        Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hprod_le
    have hsq_le : (1 / ((m : ℝ) * n)) ^ 2 ≤ 1 / (2 * ((m : ℝ) * n)) := by
      have h2mn : 2 ≤ (m : ℝ) * n := by
        have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n)
        nlinarith
      calc
        (1 / ((m : ℝ) * n)) ^ 2 = 1 / (((m : ℝ) * n) * ((m : ℝ) * n)) := by ring
        _ ≤ 1 / (2 * ((m : ℝ) * n)) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hhalf : 1 / (2 * ((m : ℝ) * n)) + 1 / (2 * ((m : ℝ) * n)) = 1 / ((m : ℝ) * n) := by ring
    dsimp only [C] at hfail_tot
    linarith

end Papers.arxiv_2112_05830
