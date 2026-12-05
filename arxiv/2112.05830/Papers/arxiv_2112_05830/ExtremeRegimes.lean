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

public import PaperLib.Probability.Combinatorics.CouponCollector
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2112_05830.Model

/-!
# Preliminaries and Extreme Exchange Regimes (`r_e = 0` and `r_e = ∞`)

Formalizes Sections 1.2, 2, and 3 of Alistarh and Davies (`arXiv:2112.05830v1`):
1. **Preliminaries (Section 1.2)**:
   - Lower-tail multiplicative Chernoff bound `chernoff_lower_tail_bernoulli` (Lemma `lem:Chernoff`)
     for sums of independent `{0, 1}`-valued random variables, plus binomial specializations
     for single-collector and pooled coupon counts under `collectionMeasure`.
   - Erdős–Rényi / Motwani–Raghavan Gumbel limit theorem `motwani_raghavan_coupon_limit`
     (Statement `st:lb`).
2. **No Exchanges (`r_e = 0`, Section 2)**:
   - `no_exchange_upper_bound`: `r_c ≥ 2 n ln(m n)` suffices to succeed with probability at least
     `1 - (m n)⁻¹`.
   - `no_exchange_lower_bound`: for `n ≥ 2`, `r_c = Ω(n log(m n))` is necessary to succeed with
     any positive constant probability `ε > 0`.
3. **Unlimited Exchanges (`r_e = ∞`, Section 3)**:
   - `unlimited_exchange_upper_bound`: `r_c ≥ 16 (n + (n ln n) / m)` suffices for all `m`
     collectors to be able to complete their collections via pairwise exchanges with probability at
     least `1 - 1 / n`.
   - `unlimited_exchange_lower_bound`: `r_c = Ω(n + (n log n) / m)` is necessary to succeed with
     any positive constant probability `ε > 0`.

## Main declarations

- `Papers.arxiv_2112_05830.chernoff_lower_tail_bernoulli`: Lemma `lem:Chernoff`.
- `Papers.arxiv_2112_05830.couponSampleMeasure_real_count_le_exp`,
  `Papers.arxiv_2112_05830.collectionMeasure_real_initialCount_le_exp`,
  `Papers.arxiv_2112_05830.collectionMeasure_real_totalCount_le_exp`: lower-tail Chernoff bounds
  for coupon counts.
- `Papers.arxiv_2112_05830.motwani_raghavan_coupon_limit`: Statement `st:lb`.
- `Papers.arxiv_2112_05830.no_exchange_upper_bound`: Section 2 upper bound (`r_e = 0`).
- `Papers.arxiv_2112_05830.no_exchange_lower_bound`: Section 2 lower bound (`r_e = 0`).
- `Papers.arxiv_2112_05830.unlimited_exchange_upper_bound`: Section 3 upper bound (`r_e = ∞`).
- `Papers.arxiv_2112_05830.unlimited_exchange_lower_bound`: Section 3 lower bound (`r_e = ∞`).

## Source correspondence

`PopCoupon.tex` (`arXiv:2112.05830v1`):
- Section 1.2, Lemma `lem:Chernoff` (lines 115–119): `chernoff_lower_tail_bernoulli`.
- Section 2, Statement `st:lb` (lines 127–132): `motwani_raghavan_coupon_limit`.
- Section 2, Lemma (lines 137–143): `no_exchange_upper_bound`.
- Section 2, Lemma (lines 145–165): `no_exchange_lower_bound`.
- Section 3, Lemma (lines 172–186): `unlimited_exchange_upper_bound`.
- Section 3, Lemma (lines 188–195): `unlimited_exchange_lower_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Finset Filter Topology ProbabilityTheory

namespace Papers.arxiv_2112_05830

/-! ### Section 1.2: Chernoff Bound and Motwani–Raghavan Gumbel Limit -/

/-- **Lemma `lem:Chernoff` (Lower-tail Chernoff bound)**: if `Z₁, …, Zₜ` are independent random
variables taking values in `{0, 1}` with sum `Z` and expected value `μ = ∑ i, P[Z i]`, then for
every `δ ∈ [0, 1]`, `P(Z ≤ (1 - δ) μ) ≤ exp(-δ² μ / 2)`. -/
theorem chernoff_lower_tail_bernoulli {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ι → Ω → ℝ}
    (h_indep : iIndepFun Z P) (hZ : ∀ i : ι, AEMeasurable (Z i) P)
    (h01 : ∀ (i : ι) (ω : Ω), Z i ω = 0 ∨ Z i ω = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | ∑ i : ι, Z i ω ≤ (1 - δ) * (∑ i : ι, P[Z i])} ≤
      Real.exp (-(δ ^ 2 * (∑ i : ι, P[Z i])) / 2) := by
  have hmem : ∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rcases h01 i ω with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
  have h := h_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    (fun i _ ↦ hZ i) hmem hδ.1
  have hring : -(∑ i : ι, P[Z i]) * δ ^ 2 / 2 = -(δ ^ 2 * (∑ i : ι, P[Z i])) / 2 := by ring
  rwa [hring] at h

/-- Exact cardinality of sequences `ω : Fin N → Fin n` in which coupon `α : Fin n` occurs on the
exact index subset `S : Finset (Fin N)`. -/
private lemma card_filter_eq_coupon_fiber {N n : ℕ} (α : Fin n) (S : Finset (Fin N)) :
    #(Finset.univ.filter fun ω : Fin N → Fin n ↦
        (Finset.univ.filter fun t : Fin N ↦ ω t = α) = S) =
      (n - 1) ^ (N - S.card) := by
  classical
  let β := {c : Fin n // c ≠ α}
  have hβ_card : Fintype.card β = n - 1 := by
    simp [β, Fintype.card_subtype_compl]
  let e : {ω : Fin N → Fin n // (Finset.univ.filter fun t : Fin N ↦ ω t = α) = S} ≃
      ({t : Fin N // t ∉ S} → β) :=
    { toFun := fun ω t ↦
        ⟨ω.1 t.1, by
          intro h
          have htS : t.1 ∈ Finset.univ.filter fun s : Fin N ↦ ω.1 s = α := by simp [h]
          rw [ω.2] at htS
          exact t.2 htS⟩
      invFun := fun f ↦
        ⟨fun t ↦ if ht : t ∈ S then α else (f ⟨t, ht⟩).1, by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with ht
          · simp [ht]
          · exact ⟨fun h ↦ absurd h (f ⟨t, ht⟩).2, fun h ↦ absurd h ht⟩⟩
      left_inv := fun ω ↦ by
        ext t
        by_cases ht : t ∈ S
        · simp only [ht, ↓reduceDIte]
          have ht' : t ∈ Finset.univ.filter fun s : Fin N ↦ ω.1 s = α := by rwa [ω.2]
          exact congrArg Fin.val (Finset.mem_filter.mp ht').2.symm
        · simp [ht]
      right_inv := fun f ↦ by
        ext t
        simp [t.2] }
  have hcongr := Fintype.card_congr e
  simp only [Fintype.card_subtype, Fintype.card_fun, hβ_card] at hcongr
  have hcompl : #{x : Fin N | x ∉ S} = N - #S := by
    have heq : (Finset.univ.filter fun x : Fin N ↦ x ∉ S) = Finset.univ \ S := by
      ext x; simp
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rwa [hcompl] at hcongr

/-- Exact binomial distribution of the count of coupon `α` under `couponSampleMeasure (Fin n) N`. -/
theorem couponSampleMeasure_real_count_le_eq_binomial (N n b : ℕ) [NeZero n] (α : Fin n) :
    (couponSampleMeasure (Fin n) N).real
        {ω : Fin N → Fin n | #(Finset.univ.filter fun t : Fin N ↦ ω t = α) ≤ b} =
      Bin(N, ⟨1 / (n : ℝ), by positivity,
        div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n))
          (Nat.cast_nonneg n)⟩).real (Set.Iic b) := by
  classical
  let p : unitInterval := ⟨1 / (n : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n)) (Nat.cast_nonneg n)⟩
  change (couponSampleMeasure (Fin n) N).real _ = Bin(N, p).real (Set.Iic b)
  rw [binomial_real_Iic_eq_sum]
  have hset :
      {ω : Fin N → Fin n | #(Finset.univ.filter fun t : Fin N ↦ ω t = α) ≤ b} =
        ((Finset.univ.filter fun ω : Fin N → Fin n ↦
          #(Finset.univ.filter fun t : Fin N ↦ ω t = α) ≤ b) : Set (Fin N → Fin n)) := by
    ext ω; simp
  rw [couponSampleMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, hset, Finset.uniformOn_univ_real_finset]
  have hpart :
      (Finset.univ.filter fun ω : Fin N → Fin n ↦
          #(Finset.univ.filter fun t : Fin N ↦ ω t = α) ≤ b) =
        (Finset.range (b + 1)).biUnion fun k ↦
          ((Finset.univ : Finset (Fin N)).powersetCard k).biUnion fun S ↦
            Finset.univ.filter fun ω : Fin N → Fin n ↦
              (Finset.univ.filter fun t : Fin N ↦ ω t = α) = S := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      refine ⟨#(Finset.univ.filter fun t : Fin N ↦ ω t = α), hle,
        Finset.univ.filter fun t : Fin N ↦ ω t = α, rfl, rfl⟩
    · rintro ⟨k, hkb, S, rfl, rfl⟩
      exact hkb
  have hdisj_k :
      (↑(Finset.range (b + 1)) : Set ℕ).PairwiseDisjoint fun k ↦
        ((Finset.univ : Finset (Fin N)).powersetCard k).biUnion fun S ↦
          Finset.univ.filter fun ω : Fin N → Fin n ↦
            (Finset.univ.filter fun t : Fin N ↦ ω t = α) = S := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ω h₁ h₂
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter] at h₁ h₂
    obtain ⟨S₁, ⟨_, hk₁⟩, _, hS₁⟩ := h₁
    obtain ⟨S₂, ⟨_, hk₂⟩, _, hS₂⟩ := h₂
    rw [← hS₁] at hk₁
    rw [← hS₂] at hk₂
    exact hne (hk₁.symm.trans hk₂)
  rw [hpart, Finset.card_biUnion hdisj_k]
  have hterm : ∀ k ∈ Finset.range (b + 1),
      (((Finset.univ : Finset (Fin N)).powersetCard k).biUnion fun S ↦
          Finset.univ.filter fun ω : Fin N → Fin n ↦
            (Finset.univ.filter fun t : Fin N ↦ ω t = α) = S).card =
        N.choose k * (n - 1) ^ (N - k) := by
    intro k _
    have hdisj_S :
        (↑((Finset.univ : Finset (Fin N)).powersetCard k) : Set (Finset (Fin N))).PairwiseDisjoint
          fun S ↦ Finset.univ.filter fun ω : Fin N → Fin n ↦
            (Finset.univ.filter fun t : Fin N ↦ ω t = α) = S := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ω h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
    rw [Finset.card_biUnion hdisj_S]
    have hfib : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        (Finset.univ.filter fun ω : Fin N → Fin n ↦
            (Finset.univ.filter fun t : Fin N ↦ ω t = α) = S).card =
          (n - 1) ^ (N - k) := by
      intro S hS
      rw [card_filter_eq_coupon_fiber, (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm, Fintype.card_fun, Fintype.card_fin, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  by_cases hkN : k ≤ N
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have h1n : 1 ≤ n := NeZero.pos n
    have hpowN : (n : ℝ) ^ N = (n : ℝ) ^ k * (n : ℝ) ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkN]
    have hsub_eq : 1 - (p : ℝ) = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub h1n]
      simp only [p, Nat.cast_one]
      field_simp
    simp only [Fintype.card_fin]
    push_cast
    rw [hsub_eq, hpowN, div_pow, one_pow, div_pow]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkN)]
    simp

/-- Lower-tail multiplicative Chernoff bound for the number of occurrences of coupon `α` in `N`
uniform draws from `Fin n`. -/
theorem couponSampleMeasure_real_count_le_exp (N n : ℕ) [NeZero n] (α : Fin n) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (couponSampleMeasure (Fin n) N).real
        {ω : Fin N → Fin n |
          (#(Finset.univ.filter fun t : Fin N ↦ ω t = α) : ℝ) ≤
            (1 - δ) * ((1 / (n : ℝ)) * N)} ≤
      Real.exp (-((1 / (n : ℝ)) * N) * δ ^ 2 / 2) := by
  let μ : ℝ := (1 / (n : ℝ)) * N
  let p : unitInterval := ⟨1 / (n : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n)) (Nat.cast_nonneg n)⟩
  by_cases hneg : (1 - δ) * μ < 0
  · have hemp :
        {ω : Fin N → Fin n |
          (#(Finset.univ.filter fun t : Fin N ↦ ω t = α) : ℝ) ≤ (1 - δ) * μ} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h0 : (0 : ℝ) ≤ #(Finset.univ.filter fun t : Fin N ↦ ω t = α) := Nat.cast_nonneg _
      linarith
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le
  · push Not at hneg
    let b : ℕ := Nat.floor ((1 - δ) * μ)
    have hset1 :
        {ω : Fin N → Fin n |
          (#(Finset.univ.filter fun t : Fin N ↦ ω t = α) : ℝ) ≤ (1 - δ) * μ} =
          {ω : Fin N → Fin n | #(Finset.univ.filter fun t : Fin N ↦ ω t = α) ≤ b} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact (Nat.le_floor_iff hneg).symm
    have hset2 : (Set.Iic b : Set ℕ) = {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * N)} := by
      ext k
      simp only [Set.mem_Iic, Set.mem_ofPred_eq, p]
      exact Nat.le_floor_iff hneg
    rw [hset1, couponSampleMeasure_real_count_le_eq_binomial N n b α]
    change Bin(N, p).real (Set.Iic b) ≤ Real.exp (-((p : ℝ) * N) * δ ^ 2 / 2)
    rw [hset2]
    exact binomial_real_le_one_sub_mul_le_exp N p hδ

/-- Projecting `collectionMeasure m n r_c` onto a single collector `v : Fin m` yields the uniform
single-collector sample measure `couponSampleMeasure (Fin n) r_c`. -/
lemma collectionMeasure_map_eval (m n r_c : ℕ) [NeZero m] [NeZero n] (v : Fin m) :
    (collectionMeasure m n r_c).map (fun ω : CollectionOutcome m n r_c ↦ ω v) =
      couponSampleMeasure (Fin n) r_c := by
  classical
  let proj : CollectionOutcome m n r_c → (Fin r_c → Fin n) := fun ω ↦ ω v
  change (collectionMeasure m n r_c).map proj = couponSampleMeasure (Fin n) r_c
  rw [collectionMeasure_def, couponSampleMeasure_def]
  ext S hS
  rw [Measure.map_apply (measurable_of_finite _) hS,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, Finset.coe_univ]
  let F₂ : Finset (CollectionOutcome m n r_c) := Finset.univ.filter fun ω ↦ proj ω ∈ S
  let F₁ : Finset (Fin r_c → Fin n) := Finset.univ.filter fun ω ↦ ω ∈ S
  have hpre : proj ⁻¹' S = (F₂ : Set (CollectionOutcome m n r_c)) := by ext ω; simp [F₂]
  have hSfin : S = (F₁ : Set (Fin r_c → Fin n)) := by ext ω; simp [F₁]
  rw [hpre, hSfin]
  simp only [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.univ,
    Set.univ_inter, Measure.count_apply_finset, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hcard_fib_nat : F₂.card = F₁.card * (n ^ r_c) ^ (m - 1) := by
    let e : {ω : CollectionOutcome m n r_c // proj ω ∈ S} ≃
        {ω : Fin r_c → Fin n // ω ∈ S} × ({u : Fin m // u ≠ v} → (Fin r_c → Fin n)) :=
      { toFun := fun ω ↦ (⟨ω.1 v, ω.2⟩, fun u ↦ ω.1 u.1)
        invFun := fun p ↦
          ⟨fun u ↦ if hu : u = v then p.1.1 else p.2 ⟨u, hu⟩, by
            simp [proj]⟩
        left_inv := fun ω ↦ by
          ext u t
          by_cases hu : u = v
          · subst hu; simp
          · simp [hu]
        right_inv := fun p ↦ by
          ext
          · simp
          · next u t => simp [u.2] }
    have hcongr := Fintype.card_congr e
    simp only [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin] at hcongr
    have hneq : #{x : Fin m | x ≠ v} = m - 1 := by
      have heq : (Finset.univ.filter fun x : Fin m ↦ x ≠ v) = Finset.univ.erase v := by
        ext x; simp [ne_comm]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    rwa [hneq] at hcongr
  have hcard_fib :
      (F₂.card : ENNReal) = (F₁.card : ENNReal) * ((n : ENNReal) ^ r_c) ^ (m - 1) := by
    exact_mod_cast hcard_fib_nat
  rw [hcard_fib]
  push_cast
  have hm1 : 1 ≤ m := NeZero.pos m
  have hpow_m : ((n : ENNReal) ^ r_c) ^ m =
      (n : ENNReal) ^ r_c * ((n : ENNReal) ^ r_c) ^ (m - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hm1, pow_add, pow_one]
  have hn_ne0 : (n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hne0 : ((n : ENNReal) ^ r_c) ^ (m - 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hn_ne0)
  have hnetop : ((n : ENNReal) ^ r_c) ^ (m - 1) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
  rw [hpow_m, ENNReal.mul_inv (Or.inr hnetop) (Or.inr hne0)]
  calc
    ((n : ENNReal) ^ r_c)⁻¹ * (((n : ENNReal) ^ r_c) ^ (m - 1))⁻¹ *
        ((F₁.card : ENNReal) * ((n : ENNReal) ^ r_c) ^ (m - 1))
        = ((n : ENNReal) ^ r_c)⁻¹ * (F₁.card : ENNReal) *
            ((((n : ENNReal) ^ r_c) ^ (m - 1))⁻¹ * ((n : ENNReal) ^ r_c) ^ (m - 1)) := by ring
    _ = ((n : ENNReal) ^ r_c)⁻¹ * (F₁.card : ENNReal) := by
        rw [ENNReal.inv_mul_cancel hne0 hnetop, mul_one]

/-- Lower-tail multiplicative Chernoff bound for a single collector's initial count
`initialCount ω v α` under `collectionMeasure m n r_c`. -/
theorem collectionMeasure_real_initialCount_le_exp (m n r_c : ℕ) [NeZero m] [NeZero n]
    (v : Fin m) (α : Fin n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (collectionMeasure m n r_c).real
        {ω : CollectionOutcome m n r_c |
          (initialCount ω v α : ℝ) ≤ (1 - δ) * ((1 / (n : ℝ)) * r_c)} ≤
      Real.exp (-((1 / (n : ℝ)) * r_c) * δ ^ 2 / 2) := by
  let E : Set (Fin r_c → Fin n) :=
    {σ : Fin r_c → Fin n |
      (#(Finset.univ.filter fun t : Fin r_c ↦ σ t = α) : ℝ) ≤ (1 - δ) * ((1 / (n : ℝ)) * r_c)}
  have hpreE :
      {ω : CollectionOutcome m n r_c |
          (initialCount ω v α : ℝ) ≤ (1 - δ) * ((1 / (n : ℝ)) * r_c)} =
        (fun ω : CollectionOutcome m n r_c ↦ ω v) ⁻¹' E := by
    ext ω; simp [E, initialCount_def]
  rw [hpreE, Measure.real_def,
    ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
    ← Measure.real_def, collectionMeasure_map_eval]
  exact couponSampleMeasure_real_count_le_exp r_c n α hδ

/-- Pushing `collectionMeasure m n r_c` forward along any equivalence
`e : CollectionOutcome m n r_c ≃ (Fin (m * r_c) → Fin n)` yields
`couponSampleMeasure (Fin n) (m * r_c)`. -/
private lemma collectionMeasure_map_equiv (m n r_c : ℕ)
    (e : CollectionOutcome m n r_c ≃ (Fin (m * r_c) → Fin n)) :
    (collectionMeasure m n r_c).map e = couponSampleMeasure (Fin n) (m * r_c) := by
  classical
  rw [collectionMeasure_def, couponSampleMeasure_def]
  ext S hS
  rw [Measure.map_apply (measurable_of_finite _) hS,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, Finset.coe_univ]
  let F₂ : Finset (CollectionOutcome m n r_c) := Finset.univ.filter fun ω ↦ e ω ∈ S
  let F₁ : Finset (Fin (m * r_c) → Fin n) := Finset.univ.filter fun σ ↦ σ ∈ S
  have hpre : e ⁻¹' S = (F₂ : Set (CollectionOutcome m n r_c)) := by ext ω; simp [F₂]
  have hSfin : S = (F₁ : Set (Fin (m * r_c) → Fin n)) := by ext σ; simp [F₁]
  rw [hpre, hSfin]
  simp only [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.univ,
    Set.univ_inter, Measure.count_apply_finset, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hcard_eq : F₂.card = F₁.card := by
    refine Finset.card_bij (fun ω _ ↦ e ω) (fun ω hω ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun σ hσ ↦ ⟨e.symm σ, ?_, e.apply_symm_apply σ⟩)
    · simp only [F₂, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact hω
    · simp only [F₂, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simpa using hσ
  rw [hcard_eq, ← pow_mul, mul_comm r_c m]

/-- Lower-tail multiplicative Chernoff bound for the total number of copies
`∑ v : Fin m, initialCount ω v α` of coupon `α` across all `m` collectors under
`collectionMeasure m n r_c`. -/
theorem collectionMeasure_real_totalCount_le_exp (m n r_c : ℕ) [NeZero n]
    (α : Fin n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (collectionMeasure m n r_c).real
        {ω : CollectionOutcome m n r_c |
          ((∑ v : Fin m, initialCount ω v α : ℕ) : ℝ) ≤
            (1 - δ) * ((1 / (n : ℝ)) * (m * r_c))} ≤
      Real.exp (-((1 / (n : ℝ)) * (m * r_c)) * δ ^ 2 / 2) := by
  classical
  let e : CollectionOutcome m n r_c ≃ (Fin (m * r_c) → Fin n) :=
    (Equiv.curry (Fin m) (Fin r_c) (Fin n)).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (Fin n)))
  have hmap : (collectionMeasure m n r_c).map e = couponSampleMeasure (Fin n) (m * r_c) :=
    collectionMeasure_map_equiv m n r_c e
  have hcount : ∀ ω : CollectionOutcome m n r_c,
      #(Finset.univ.filter fun idx : Fin (m * r_c) ↦ e ω idx = α) =
        ∑ v : Fin m, initialCount ω v α := by
    intro ω
    have hbij :
        #(Finset.univ.filter fun idx : Fin (m * r_c) ↦ e ω idx = α) =
          #(Finset.univ.filter fun p : Fin m × Fin r_c ↦ ω p.1 p.2 = α) := by
      refine Finset.card_bij (fun idx _ ↦ finProdFinEquiv.symm idx) (fun idx hidx ↦ ?_)
        (fun _ _ _ _ h ↦ finProdFinEquiv.symm.injective h)
        (fun p hp ↦ ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.trans_apply,
          Equiv.arrowCongr_apply, Equiv.curry_symm_apply] at hidx ⊢
        exact hidx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.trans_apply,
          Equiv.arrowCongr_apply, Equiv.curry_symm_apply, Function.comp_apply, Equiv.refl_apply,
          finProdFinEquiv.symm_apply_apply]
        exact hp
    rw [hbij]
    have hsig :
        #(Finset.univ.filter fun p : Fin m × Fin r_c ↦ ω p.1 p.2 = α) =
          #(Finset.univ.sigma fun v : Fin m ↦ Finset.univ.filter fun t : Fin r_c ↦ ω v t = α) := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_)
        (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦ by cases h; rfl)
        (fun ⟨v, t⟩ hvt ↦ ⟨(v, t), ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hvt
        simp [hvt]
    rw [hsig, Finset.card_sigma]
    rfl
  let E : Set (Fin (m * r_c) → Fin n) :=
    {σ : Fin (m * r_c) → Fin n |
      (#(Finset.univ.filter fun idx : Fin (m * r_c) ↦ σ idx = α) : ℝ) ≤
        (1 - δ) * ((1 / (n : ℝ)) * (m * r_c))}
  have hpreE :
      {ω : CollectionOutcome m n r_c |
          ((∑ v : Fin m, initialCount ω v α : ℕ) : ℝ) ≤
            (1 - δ) * ((1 / (n : ℝ)) * (m * r_c))} =
        e ⁻¹' E := by
    ext ω
    simp [E, hcount ω]
  rw [hpreE, Measure.real_def,
    ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
    ← Measure.real_def, hmap]
  have hle := couponSampleMeasure_real_count_le_exp (m * r_c) n α hδ
  have hE :
      E = {σ : Fin (m * r_c) → Fin n |
        (#(Finset.univ.filter fun idx : Fin (m * r_c) ↦ σ idx = α) : ℝ) ≤
          (1 - δ) * ((1 / (n : ℝ)) * ((m * r_c : ℕ) : ℝ))} := by
    ext σ
    simp only [E, Set.mem_ofPred_eq, Nat.cast_mul]
  rw [hE]
  exact hle.trans (le_of_eq (by push_cast; ring))

private lemma tendsto_floor_mul_log_add_sub_div (d : ℝ) :
    Tendsto (fun n : ℕ ↦
        ((Nat.floor ((n : ℝ) * (Real.log n + d)) : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ))
      atTop (nhds d) := by
  have hlo : Tendsto (fun n : ℕ ↦ d - 1 / (n : ℝ)) atTop (nhds (d - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp (-d)) + 2)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_gt : Real.exp (-d) < n := by
      have : (Nat.ceil (Real.exp (-d)) : ℝ) + 2 ≤ n := by exact_mod_cast hn
      linarith [Nat.le_ceil (Real.exp (-d))]
    have hlog_ge : -d ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr hn_gt.le
    have harg_nonneg : 0 ≤ (n : ℝ) * (Real.log n + d) := by
      have : 0 ≤ Real.log n + d := by linarith
      positivity
    have hfloor_gt : (n : ℝ) * (Real.log n + d) - 1 <
        (Nat.floor ((n : ℝ) * (Real.log n + d)) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) * (Real.log n + d))]
    have hmul : (d - 1 / (n : ℝ)) * (n : ℝ) ≤
        ((Nat.floor ((n : ℝ) * (Real.log n + d)) : ℝ) - (n : ℝ) * Real.log n) := by
      calc
        (d - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * (Real.log n + d) - 1 - (n : ℝ) * Real.log n := by
          field_simp
          ring
        _ ≤ (Nat.floor ((n : ℝ) * (Real.log n + d)) : ℝ) - (n : ℝ) * Real.log n := by linarith
    exact (le_div_iff₀ hn_pos).mpr hmul
  · filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp (-d)) + 2)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_gt : Real.exp (-d) < n := by
      have : (Nat.ceil (Real.exp (-d)) : ℝ) + 2 ≤ n := by exact_mod_cast hn
      linarith [Nat.le_ceil (Real.exp (-d))]
    have hlog_ge : -d ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr hn_gt.le
    have harg_nonneg : 0 ≤ (n : ℝ) * (Real.log n + d) := by
      have : 0 ≤ Real.log n + d := by linarith
      positivity
    have hfloor_le : (Nat.floor ((n : ℝ) * (Real.log n + d)) : ℝ) ≤
        (n : ℝ) * (Real.log n + d) := Nat.floor_le harg_nonneg
    rw [div_le_iff₀ hn_pos]
    linarith

/-- **Statement `st:lb` (Motwani–Raghavan / Erdős–Rényi Gumbel limit)**: for any real constant `c`,
in the classical single-collector coupon problem on `n` coupons, the probability of completing a
full collection within `⌊n (ln n - c)⌋` samples converges to `exp(-exp c)` as `n → ∞`, while the
probability of still missing at least one coupon after `⌊n (ln n + c)⌋` samples converges to
`1 - exp(-exp(-c))`. -/
theorem motwani_raghavan_coupon_limit (c : ℝ) :
    Tendsto (fun n : ℕ ↦
        (couponSampleMeasure (Fin (n + 1)) (Nat.floor (((n + 1 : ℕ) : ℝ) *
          (Real.log (n + 1) - c)))).real {ω | Function.Surjective ω})
      atTop (nhds (Real.exp (-Real.exp c))) ∧
    Tendsto (fun n : ℕ ↦
        (couponSampleMeasure (Fin (n + 1)) (Nat.floor (((n + 1 : ℕ) : ℝ) *
          (Real.log (n + 1) + c)))).real {ω | ¬ Function.Surjective ω})
      atTop (nhds (1 - Real.exp (-Real.exp (-c)))) := by
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun n : ℕ ↦
        ((Nat.floor ((n : ℝ) * (Real.log n - c)) : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ))
        atTop (nhds (-c)) := by
      simpa [sub_eq_add_neg] using tendsto_floor_mul_log_add_sub_div (-c)
    have hfn :
        (fun n : ℕ ↦
          (couponSampleMeasure (Fin (n + 1)) (Nat.floor (((n + 1 : ℕ) : ℝ) *
            (Real.log (n + 1) - c)))).real {ω | Function.Surjective ω}) =
        (fun n : ℕ ↦
          (couponSampleMeasure (Fin (n + 1)) (Nat.floor (((n + 1 : ℕ) : ℝ) *
            (Real.log ↑(n + 1) - c)))).real {ω | Function.Surjective ω}) := by
      ext n
      rw [Nat.cast_add, Nat.cast_one]
    rw [hfn]
    exact tendsto_couponSampleMeasure_real_surjective
      (r := fun n : ℕ ↦ Nat.floor ((n : ℝ) * (Real.log n - c))) c h1
  · have hfn :
        (fun n : ℕ ↦
          (couponSampleMeasure (Fin (n + 1)) (Nat.floor (((n + 1 : ℕ) : ℝ) *
            (Real.log (n + 1) + c)))).real {ω | ¬ Function.Surjective ω}) =
        (fun n : ℕ ↦
          (couponSampleMeasure (Fin (n + 1)) (Nat.floor (((n + 1 : ℕ) : ℝ) *
            (Real.log ↑(n + 1) + c)))).real {ω | ¬ Function.Surjective ω}) := by
      ext n
      rw [Nat.cast_add, Nat.cast_one]
    rw [hfn]
    exact tendsto_couponSampleMeasure_real_not_surjective
      (r := fun n : ℕ ↦ Nat.floor ((n : ℝ) * (Real.log n + c))) c
      (tendsto_floor_mul_log_add_sub_div c)

/-! ### Section 2: No Exchanges (`r_e = 0`) -/

/-- **Section 2 Upper Bound (`r_e = 0`)**: if no exchanges are permitted (`r_e = 0`) and
`r_c ≥ 2 n ln(m n)`, then all `m` collectors obtain a full collection of `n` coupons during the
collection phase with probability at least `1 - (m n)⁻¹`. -/
theorem no_exchange_upper_bound {m n r_c : ℕ} [NeZero m] [NeZero n]
    (hrc : 2 * (n : ℝ) * Real.log ((m : ℝ) * n) ≤ (r_c : ℝ)) :
    1 - 1 / ((m : ℝ) * n) ≤
      (collectionMeasure m n r_c).real {ω | AllFullCollections (initialCount ω)} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmn_pos : (0 : ℝ) < (m : ℝ) * n := mul_pos hm_pos hn_pos
  have hcomp :
      (collectionMeasure m n r_c).real {ω | AllFullCollections (initialCount ω)} =
        1 - (collectionMeasure m n r_c).real {ω | ¬ AllFullCollections (initialCount ω)} := by
    have h := measureReal_add_measureReal_compl (μ := collectionMeasure m n r_c)
      (s := {ω : CollectionOutcome m n r_c | AllFullCollections (initialCount ω)})
      (Set.toFinite _).measurableSet
    have huniv : (collectionMeasure m n r_c).real Set.univ = 1 := by simp [Measure.real]
    have hcompl :
        ({ω : CollectionOutcome m n r_c | AllFullCollections (initialCount ω)}ᶜ) =
          {ω : CollectionOutcome m n r_c | ¬ AllFullCollections (initialCount ω)} := by
      ext ω; simp
    rw [huniv, hcompl] at h
    linarith
  rw [hcomp]
  have hunion :
      {ω : CollectionOutcome m n r_c | ¬ AllFullCollections (initialCount ω)} =
        ⋃ p : Fin m × Fin n,
          {ω : CollectionOutcome m n r_c | initialCount ω p.1 p.2 = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, allFullCollections_iff, hasFullCollection_iff,
      Set.mem_iUnion, not_forall, Nat.not_le, Nat.lt_one_iff, Prod.exists]
  have hsingle : ∀ p : Fin m × Fin n,
      (collectionMeasure m n r_c).real
          {ω : CollectionOutcome m n r_c | initialCount ω p.1 p.2 = 0} ≤
        (1 / ((m : ℝ) * n)) ^ 2 := by
    intro p
    have hpre :
        {ω : CollectionOutcome m n r_c | initialCount ω p.1 p.2 = 0} =
          (fun ω : CollectionOutcome m n r_c ↦ ω p.1) ⁻¹'
            {σ : Fin r_c → Fin n | p.2 ∉ Set.range σ} := by
      ext ω
      simp [initialCount_def, Finset.filter_eq_empty_iff]
    rw [hpre, Measure.real_def,
      ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      ← Measure.real_def, collectionMeasure_map_eval, couponSampleMeasure_real_notMem_range]
    simp only [Fintype.card_fin]
    have hbase0 : 0 ≤ 1 - 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n)) hn_pos.le
      linarith
    calc
      (1 - 1 / (n : ℝ)) ^ r_c ≤ (Real.exp (-(1 / (n : ℝ)))) ^ r_c :=
        pow_le_pow_left₀ hbase0 (one_sub_le_exp_neg (1 / (n : ℝ))) r_c
      _ = Real.exp (-(1 / (n : ℝ)) * r_c) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ Real.exp (-2 * Real.log ((m : ℝ) * n)) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv : 2 * Real.log ((m : ℝ) * n) ≤ (1 / (n : ℝ)) * r_c := by
          calc
            2 * Real.log ((m : ℝ) * n) =
                (2 * (n : ℝ) * Real.log ((m : ℝ) * n)) * (1 / (n : ℝ)) := by field_simp
            _ ≤ (r_c : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hrc (by positivity)
            _ = (1 / (n : ℝ)) * r_c := by ring
        linarith
      _ = (Real.exp (-Real.log ((m : ℝ) * n))) ^ (2 : ℕ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ = (1 / ((m : ℝ) * n)) ^ 2 := by
        rw [Real.exp_neg, Real.exp_log hmn_pos, one_div]
  have hfail :
      (collectionMeasure m n r_c).real {ω | ¬ AllFullCollections (initialCount ω)} ≤
        1 / ((m : ℝ) * n) := by
    rw [hunion]
    calc
      (collectionMeasure m n r_c).real
          (⋃ p : Fin m × Fin n, {ω : CollectionOutcome m n r_c | initialCount ω p.1 p.2 = 0})
          ≤ ∑ p : Fin m × Fin n,
              (collectionMeasure m n r_c).real
                {ω : CollectionOutcome m n r_c | initialCount ω p.1 p.2 = 0} :=
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin m × Fin n, (1 / ((m : ℝ) * n)) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ hsingle p
      _ = ((m : ℝ) * n) * (1 / ((m : ℝ) * n)) ^ 2 := by
            simp [Fintype.card_prod, Fintype.card_fin]
      _ = 1 / ((m : ℝ) * n) := by field_simp
  linarith

/-- Product factorization of the event that every collector receives coupon `α` during the
collection phase. -/
private lemma collectionMeasure_real_forall_mem_range (m n r_c : ℕ)
    (α : Fin n) :
    (collectionMeasure m n r_c).real
        {ω : CollectionOutcome m n r_c | ∀ v : Fin m, α ∈ Set.range (ω v)} =
      ((couponSampleMeasure (Fin n) r_c).real {σ : Fin r_c → Fin n | α ∈ Set.range σ}) ^ m := by
  classical
  have hset1 :
      {ω : CollectionOutcome m n r_c | ∀ v : Fin m, α ∈ Set.range (ω v)} =
        ((Finset.univ.filter fun ω : CollectionOutcome m n r_c ↦
          ∀ v : Fin m, α ∈ Set.range (ω v)) : Set (CollectionOutcome m n r_c)) := by
    ext ω; simp
  have hset2 :
      {σ : Fin r_c → Fin n | α ∈ Set.range σ} =
        ((Finset.univ.filter fun σ : Fin r_c → Fin n ↦ α ∈ Set.range σ) :
          Set (Fin r_c → Fin n)) := by
    ext σ; simp
  rw [collectionMeasure_def, couponSampleMeasure_def,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, Finset.coe_univ, hset1, hset2,
    Finset.uniformOn_univ_real_finset, Finset.uniformOn_univ_real_finset]
  have hcard :
      (Finset.univ.filter fun ω : CollectionOutcome m n r_c ↦
          ∀ v : Fin m, α ∈ Set.range (ω v)).card =
        (Finset.univ.filter fun σ : Fin r_c → Fin n ↦ α ∈ Set.range σ).card ^ m := by
    let e : {ω : CollectionOutcome m n r_c // ∀ v : Fin m, α ∈ Set.range (ω v)} ≃
        (Fin m → {σ : Fin r_c → Fin n // α ∈ Set.range σ}) :=
      { toFun := fun ω v ↦ ⟨ω.1 v, ω.2 v⟩
        invFun := fun f ↦ ⟨fun v ↦ (f v).1, fun v ↦ (f v).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcongr := Fintype.card_congr e
    simp only [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at hcongr
    exact hcongr
  simp only [hcard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]

/-- **Section 2 Lower Bound (`r_e = 0`)**: for `n ≥ 2` and any constant target probability `ε > 0`,
`r_c = Ω(n log(m n))` samples per collector are necessary to succeed without exchanges with
probability at least `ε`. -/
theorem no_exchange_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧ ∀ (m n r_c : ℕ) [NeZero m] [NeZero n],
      2 ≤ n → N₀ ≤ m * n → (r_c : ℝ) ≤ c * (n : ℝ) * Real.log ((m : ℝ) * n) →
      (collectionMeasure m n r_c).real {ω | AllFullCollections (initialCount ω)} < ε := by
  classical
  obtain ⟨c₁, N₁, hc₁, hN₁, hGumbel⟩ := exists_couponSampleMeasure_real_surjective_lt hε
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let c : ℝ := min (1 / (4 * Real.log 4)) (1 / 4)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  let B_m : ℕ := Nat.ceil ((Real.log (2 / ε) + 1) ^ 2) + 4
  let B_n : ℕ := max N₁ (Nat.ceil (Real.exp (2 * c₁)) + 2)
  let N₀ : ℕ := (max B_m B_n) ^ 2 + 2
  refine ⟨c, N₀, hc_pos, by omega, fun m n r_c _ _ hn2 hmn hrc ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  by_cases hnm : n ≤ m
  · have hm_ge : B_m ≤ m := by
      by_contra! hlt
      have hm_le : m ≤ max B_m B_n := le_trans (Nat.le_of_lt hlt) (le_max_left _ _)
      have hprod : m * n ≤ (max B_m B_n) ^ 2 := by
        calc
          m * n ≤ m * m := Nat.mul_le_mul_left m hnm
          _ = m ^ 2 := by ring
          _ ≤ (max B_m B_n) ^ 2 := Nat.pow_le_pow_left hm_le 2
      omega
    have hm_ge4 : 4 ≤ m := by omega
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hlogm_pos : 0 < Real.log m := Real.log_pos hm_gt1
    have hlog_mn : Real.log ((m : ℝ) * n) ≤ 2 * Real.log m := by
      rw [Real.log_mul hm_pos.ne' hn_pos.ne']
      have hle : Real.log n ≤ Real.log m := Real.log_le_log hn_pos (by exact_mod_cast hnm)
      linarith
    have hrc_m : (r_c : ℝ) ≤ (1 / (2 * Real.log 4)) * (n : ℝ) * Real.log m := by
      have hc_le : c ≤ 1 / (4 * Real.log 4) := min_le_left _ _
      calc
        (r_c : ℝ) ≤ c * (n : ℝ) * Real.log ((m : ℝ) * n) := hrc
        _ ≤ (1 / (4 * Real.log 4)) * (n : ℝ) * (2 * Real.log m) := by
          have h1 : c * (n : ℝ) ≤ (1 / (4 * Real.log 4)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hc_le hn_pos.le
          have h2 : c * (n : ℝ) * Real.log ((m : ℝ) * n) ≤
              (1 / (4 * Real.log 4)) * (n : ℝ) * Real.log ((m : ℝ) * n) :=
            mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by
              have : (1 : ℝ) ≤ (m : ℝ) * n := by
                have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
                have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
                nlinarith
              exact this))
          exact h2.trans (mul_le_mul_of_nonneg_left hlog_mn (by positivity))
        _ = (1 / (2 * Real.log 4)) * (n : ℝ) * Real.log m := by ring
    let α₀ : Fin n := ⟨0, NeZero.pos n⟩
    have hsub :
        {ω : CollectionOutcome m n r_c | AllFullCollections (initialCount ω)} ⊆
          {ω : CollectionOutcome m n r_c | ∀ v : Fin m, α₀ ∈ Set.range (ω v)} := by
      intro ω hω v
      have h1 : 1 ≤ initialCount ω v α₀ :=
        (hasFullCollection_iff (initialCount ω) v).mp
          ((allFullCollections_iff (initialCount ω)).mp hω v) α₀
      rw [initialCount_def, Finset.one_le_card] at h1
      obtain ⟨t, ht⟩ := h1
      exact ⟨t, (Finset.mem_filter.mp ht).2⟩
    have hmiss :
        (Real.sqrt m)⁻¹ ≤
          (couponSampleMeasure (Fin n) r_c).real {σ : Fin r_c → Fin n | α₀ ∉ Set.range σ} := by
      rw [couponSampleMeasure_real_notMem_range, Fintype.card_fin]
      have hx0 : 0 ≤ 1 / (n : ℝ) := by positivity
      have hx1 : 1 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos two_pos]
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hbase := four_rpow_neg_le_one_sub hx0 hx1
      have hpow : ((4 : ℝ) ^ (-(1 / (n : ℝ)))) ^ r_c ≤ (1 - 1 / (n : ℝ)) ^ r_c :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase r_c
      rw [← Real.rpow_natCast ((4 : ℝ) ^ (-(1 / (n : ℝ)))) r_c,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at hpow
      have hexp_ge : -Real.log m / (2 * Real.log 4) ≤ -(1 / (n : ℝ)) * (r_c : ℝ) := by
        have hdiv : (r_c : ℝ) / (n : ℝ) ≤ Real.log m / (2 * Real.log 4) := by
          rw [div_le_iff₀ hn_pos]
          calc
            (r_c : ℝ) ≤ (1 / (2 * Real.log 4)) * (n : ℝ) * Real.log m := hrc_m
            _ = Real.log m / (2 * Real.log 4) * (n : ℝ) := by ring
        have heq1 : -(1 / (n : ℝ)) * (r_c : ℝ) = -((r_c : ℝ) / (n : ℝ)) := by ring
        have heq2 : -Real.log m / (2 * Real.log 4) = -(Real.log m / (2 * Real.log 4)) := by ring
        rw [heq1, heq2]
        exact neg_le_neg hdiv
      have hrpow_mono :
          (4 : ℝ) ^ (-Real.log m / (2 * Real.log 4)) ≤
            (4 : ℝ) ^ (-(1 / (n : ℝ)) * (r_c : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
      have h4_eq : (4 : ℝ) ^ (-Real.log m / (2 * Real.log 4)) = (Real.sqrt m)⁻¹ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        have harg : Real.log 4 * (-Real.log m / (2 * Real.log 4)) = Real.log m * -(1 / 2 : ℝ) := by
          field_simp
        rw [harg, ← Real.rpow_def_of_pos hm_pos, Real.rpow_neg hm_pos.le, Real.sqrt_eq_rpow]
      exact (h4_eq ▸ hrpow_mono).trans hpow
    have hhit :
        (couponSampleMeasure (Fin n) r_c).real {σ : Fin r_c → Fin n | α₀ ∈ Set.range σ} ≤
          1 - (Real.sqrt m)⁻¹ := by
      have h := measureReal_add_measureReal_compl (μ := couponSampleMeasure (Fin n) r_c)
        (s := {σ : Fin r_c → Fin n | α₀ ∈ Set.range σ}) (Set.toFinite _).measurableSet
      have huniv : (couponSampleMeasure (Fin n) r_c).real Set.univ = 1 := by simp [Measure.real]
      have hcompl :
          ({σ : Fin r_c → Fin n | α₀ ∈ Set.range σ}ᶜ) =
            {σ : Fin r_c → Fin n | α₀ ∉ Set.range σ} := by
        ext σ; simp
      rw [huniv, hcompl] at h
      linarith
    have hhit_nonneg :
        0 ≤ (couponSampleMeasure (Fin n) r_c).real {σ : Fin r_c → Fin n | α₀ ∈ Set.range σ} :=
      measureReal_nonneg
    have hsqrt_gt : Real.log (2 / ε) + 1 < Real.sqrt m := by
      have hm_real : (Real.log (2 / ε) + 1) ^ 2 + 1 ≤ (m : ℝ) := by
        have h1 : (Nat.ceil ((Real.log (2 / ε) + 1) ^ 2) : ℝ) + 4 ≤ (m : ℝ) := by
          exact_mod_cast hm_ge
        linarith [Nat.le_ceil ((Real.log (2 / ε) + 1) ^ 2)]
      have hsq : (Real.log (2 / ε) + 1) ^ 2 < (Real.sqrt m) ^ 2 := by
        rw [Real.sq_sqrt hm_pos.le]
        linarith
      nlinarith [Real.sqrt_nonneg m]
    calc
      (collectionMeasure m n r_c).real {ω | AllFullCollections (initialCount ω)}
          ≤ (collectionMeasure m n r_c).real {ω | ∀ v : Fin m, α₀ ∈ Set.range (ω v)} :=
            measureReal_mono hsub
      _ = ((couponSampleMeasure (Fin n) r_c).real {σ | α₀ ∈ Set.range σ}) ^ m :=
            collectionMeasure_real_forall_mem_range m n r_c α₀
      _ ≤ (1 - (Real.sqrt m)⁻¹) ^ m := pow_le_pow_left₀ hhit_nonneg hhit m
      _ ≤ (Real.exp (-(Real.sqrt m)⁻¹)) ^ m := by
            have hbase0 : 0 ≤ 1 - (Real.sqrt m)⁻¹ := by
              have : 1 ≤ Real.sqrt m := by
                have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
                simpa using Real.sqrt_le_sqrt this
              have : (Real.sqrt m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
              linarith
            exact pow_le_pow_left₀ hbase0 (one_sub_le_exp_neg _) m
      _ = Real.exp (-(Real.sqrt m)⁻¹ * m) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
      _ = Real.exp (-Real.sqrt m) := by
            congr 1
            have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
            have hmul : (Real.sqrt m)⁻¹ * m = Real.sqrt m := by
              rw [inv_mul_eq_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hm_pos.le]
            linarith
      _ < ε := by
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hε]
            have h2ε : 2 / ε < Real.exp (Real.sqrt m) := by
              have hlt : Real.log (2 / ε) < Real.sqrt m := by linarith
              exact (Real.log_lt_iff_lt_exp (by positivity)).mp hlt
            have h12 : 1 / ε < 2 / ε := div_lt_div_of_pos_right (by norm_num) hε
            rw [one_div] at h12
            exact h12.trans h2ε
  · push Not at hnm
    have hn_ge : B_n ≤ n := by
      by_contra! hlt
      have hn_le : n ≤ max B_m B_n := le_trans (Nat.le_of_lt hlt) (le_max_right _ _)
      have hm_le : m ≤ max B_m B_n := le_trans (Nat.le_of_lt hnm) hn_le
      have hprod : m * n ≤ (max B_m B_n) ^ 2 := by
        calc
          m * n ≤ (max B_m B_n) * (max B_m B_n) := Nat.mul_le_mul hm_le hn_le
          _ = (max B_m B_n) ^ 2 := by ring
      omega
    have hn_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn_ge
    have hn_exp : Nat.ceil (Real.exp (2 * c₁)) + 2 ≤ n := le_trans (le_max_right _ _) hn_ge
    have hlog_mn : Real.log ((m : ℝ) * n) ≤ 2 * Real.log n := by
      rw [Real.log_mul hm_pos.ne' hn_pos.ne']
      have hle : Real.log m ≤ Real.log n := Real.log_le_log hm_pos (by exact_mod_cast hnm.le)
      linarith
    have hlogn_ge : 2 * c₁ ≤ Real.log n := by
      have hn_gt : Real.exp (2 * c₁) < n := by
        have : (Nat.ceil (Real.exp (2 * c₁)) : ℝ) + 2 ≤ n := by exact_mod_cast hn_exp
        linarith [Nat.le_ceil (Real.exp (2 * c₁))]
      exact (Real.le_log_iff_exp_le hn_pos).mpr hn_gt.le
    have hrc_n : (r_c : ℝ) ≤ (n : ℝ) * (Real.log n - c₁) := by
      have hc_le : c ≤ 1 / 4 := min_le_right _ _
      have hmn1 : (1 : ℝ) ≤ (m : ℝ) * n := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
        nlinarith
      calc
        (r_c : ℝ) ≤ c * (n : ℝ) * Real.log ((m : ℝ) * n) := hrc
        _ ≤ (1 / 4) * (n : ℝ) * (2 * Real.log n) := by
          have h1 : c * (n : ℝ) ≤ (1 / 4) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hc_le hn_pos.le
          have h2 : c * (n : ℝ) * Real.log ((m : ℝ) * n) ≤
              (1 / 4) * (n : ℝ) * Real.log ((m : ℝ) * n) :=
            mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hmn1)
          exact h2.trans (mul_le_mul_of_nonneg_left hlog_mn (by positivity))
        _ = (n : ℝ) * ((1 / 2) * Real.log n) := by ring
        _ ≤ (n : ℝ) * (Real.log n - c₁) :=
          mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
    let v₀ : Fin m := ⟨0, NeZero.pos m⟩
    have hsub :
        {ω : CollectionOutcome m n r_c | AllFullCollections (initialCount ω)} ⊆
          (fun ω : CollectionOutcome m n r_c ↦ ω v₀) ⁻¹'
            {σ : Fin r_c → Fin n | Function.Surjective σ} := by
      intro ω hω α
      have h1 : 1 ≤ initialCount ω v₀ α :=
        (hasFullCollection_iff (initialCount ω) v₀).mp
          ((allFullCollections_iff (initialCount ω)).mp hω v₀) α
      rw [initialCount_def, Finset.one_le_card] at h1
      obtain ⟨t, ht⟩ := h1
      exact ⟨t, (Finset.mem_filter.mp ht).2⟩
    calc
      (collectionMeasure m n r_c).real {ω | AllFullCollections (initialCount ω)}
          ≤ (collectionMeasure m n r_c).real
              ((fun ω : CollectionOutcome m n r_c ↦ ω v₀) ⁻¹'
                {σ : Fin r_c → Fin n | Function.Surjective σ}) :=
            measureReal_mono hsub
      _ = (couponSampleMeasure (Fin n) r_c).real {σ | Function.Surjective σ} := by
            rw [Measure.real_def,
              ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
              ← Measure.real_def, collectionMeasure_map_eval]
      _ < ε := hGumbel n r_c hn_N₁ hrc_n

/-! ### Section 3: Unlimited Exchanges (`r_e = ∞`) -/

/-- **Section 3 Upper Bound (`r_e = ∞`)**: if unlimited pairwise exchanges are allowed and
`r_c ≥ 16 (n + (n ln n) / m)`, then with probability at least `1 - 1 / n` there exists a valid
pairwise exchange protocol completing every collector's collection. -/
theorem unlimited_exchange_upper_bound {m n r_c : ℕ} [NeZero m] [NeZero n]
    (hrc : 16 * ((n : ℝ) + (n : ℝ) * Real.log n / m) ≤ (r_c : ℝ)) :
    1 - 1 / (n : ℝ) ≤
      (collectionMeasure m n r_c).real
        {ω : CollectionOutcome m n r_c |
          ∃ (r_e : ℕ) (P : ExchangeProtocol m n r_e) (seq : Fin r_e → DistinctCollectorPair m),
            AllFullCollections (execPrefix P (initialCount ω) seq r_e le_rfl)} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos m)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n)
  have hevent :
      {ω : CollectionOutcome m n r_c |
          ∃ (r_e : ℕ) (P : ExchangeProtocol m n r_e) (seq : Fin r_e → DistinctCollectorPair m),
            AllFullCollections (execPrefix P (initialCount ω) seq r_e le_rfl)} =
        {ω : CollectionOutcome m n r_c | ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α} := by
    ext ω
    exact completable_via_exchanges_iff (initialCount ω)
  rw [hevent]
  have hcomp :
      (collectionMeasure m n r_c).real
          {ω : CollectionOutcome m n r_c | ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α} =
        1 - (collectionMeasure m n r_c).real
          {ω : CollectionOutcome m n r_c | ¬ ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α} := by
    have h := measureReal_add_measureReal_compl (μ := collectionMeasure m n r_c)
      (s := {ω : CollectionOutcome m n r_c | ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α})
      (Set.toFinite _).measurableSet
    have huniv : (collectionMeasure m n r_c).real Set.univ = 1 := by simp [Measure.real]
    have hcompl :
        ({ω : CollectionOutcome m n r_c | ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α}ᶜ) =
          {ω : CollectionOutcome m n r_c | ¬ ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α} := by
      ext ω; simp
    rw [huniv, hcompl] at h
    linarith
  rw [hcomp]
  have hunion :
      {ω : CollectionOutcome m n r_c | ¬ ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α} =
        ⋃ α : Fin n,
          {ω : CollectionOutcome m n r_c | ∑ v : Fin m, initialCount ω v α < m} := by
    ext ω
    simp
  let μ : ℝ := (1 / (n : ℝ)) * ((m * r_c : ℕ) : ℝ)
  have hμ_ge : 16 * ((m : ℝ) + Real.log n) ≤ μ := by
    dsimp only [μ]
    push_cast
    calc
      16 * ((m : ℝ) + Real.log n) =
          (1 / (n : ℝ)) * ((m : ℝ) * (16 * ((n : ℝ) + (n : ℝ) * Real.log n / m))) := by
        field_simp
      _ ≤ (1 / (n : ℝ)) * ((m : ℝ) * (r_c : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrc hm_pos.le) (by positivity)
  have hsingle : ∀ α : Fin n,
      (collectionMeasure m n r_c).real
          {ω : CollectionOutcome m n r_c | ∑ v : Fin m, initialCount ω v α < m} ≤
        (1 / (n : ℝ)) ^ 2 := by
    intro α
    have hsub :
        {ω : CollectionOutcome m n r_c | ∑ v : Fin m, initialCount ω v α < m} ⊆
          {ω : CollectionOutcome m n r_c |
            ((∑ v : Fin m, initialCount ω v α : ℕ) : ℝ) ≤ (1 - 1 / 2) * μ} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hlt : ((∑ v : Fin m, initialCount ω v α : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hω
      have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
      linarith
    have hch := collectionMeasure_real_totalCount_le_exp m n r_c α (δ := 1 / 2) (by norm_num)
    have hsetEq :
        {ω : CollectionOutcome m n r_c |
          ((∑ v : Fin m, initialCount ω v α : ℕ) : ℝ) ≤ (1 - 1 / 2) * μ} =
        {ω : CollectionOutcome m n r_c |
          ((∑ v : Fin m, initialCount ω v α : ℕ) : ℝ) ≤
            (1 - (1 / 2 : ℝ)) * ((1 / (n : ℝ)) * (m * r_c))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, μ, Nat.cast_mul]
    calc
      (collectionMeasure m n r_c).real
          {ω : CollectionOutcome m n r_c | ∑ v : Fin m, initialCount ω v α < m}
          ≤ (collectionMeasure m n r_c).real
              {ω : CollectionOutcome m n r_c |
                ((∑ v : Fin m, initialCount ω v α : ℕ) : ℝ) ≤ (1 - 1 / 2) * μ} :=
            measureReal_mono hsub
      _ ≤ Real.exp (-((1 / (n : ℝ)) * (m * r_c)) * (1 / 2 : ℝ) ^ 2 / 2) := by
            rw [hsetEq]
            exact hch
      _ = Real.exp (-μ * (1 / 2) ^ 2 / 2) := by
            dsimp only [μ]
            push_cast
            ring
      _ ≤ Real.exp (-2 * Real.log n) := by
            refine Real.exp_le_exp.mpr ?_
            linarith
      _ = (Real.exp (-Real.log n)) ^ (2 : ℕ) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
      _ = (1 / (n : ℝ)) ^ 2 := by
            rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
  have hfail :
      (collectionMeasure m n r_c).real
          {ω : CollectionOutcome m n r_c | ¬ ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α} ≤
        1 / (n : ℝ) := by
    rw [hunion]
    calc
      (collectionMeasure m n r_c).real
          (⋃ α : Fin n, {ω : CollectionOutcome m n r_c | ∑ v : Fin m, initialCount ω v α < m})
          ≤ ∑ α : Fin n,
              (collectionMeasure m n r_c).real
                {ω : CollectionOutcome m n r_c | ∑ v : Fin m, initialCount ω v α < m} :=
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _α : Fin n, (1 / (n : ℝ)) ^ 2 := Finset.sum_le_sum fun α _ ↦ hsingle α
      _ = (n : ℝ) * (1 / (n : ℝ)) ^ 2 := by simp [Fintype.card_fin]
      _ = 1 / (n : ℝ) := by field_simp
  linarith

/-- **Section 3 Lower Bound (`r_e = ∞`)**: for any positive constant success probability `ε > 0`,
`r_c = Ω(n + (n log n) / m)` samples per collector are necessary to complete all `m` collections
even when unlimited exchanges (`r_e = ∞`) are permitted. -/
theorem unlimited_exchange_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧ ∀ (m n r_c : ℕ) [NeZero m] [NeZero n],
      N₀ ≤ n → (r_c : ℝ) ≤ c * ((n : ℝ) + (n : ℝ) * Real.log n / m) →
      (collectionMeasure m n r_c).real
        {ω : CollectionOutcome m n r_c |
          ∃ (r_e : ℕ) (P : ExchangeProtocol m n r_e) (seq : Fin r_e → DistinctCollectorPair m),
            AllFullCollections (execPrefix P (initialCount ω) seq r_e le_rfl)} < ε := by
  classical
  obtain ⟨c₁, N₁, hc₁, hN₁, hGumbel⟩ := exists_couponSampleMeasure_real_surjective_lt hε
  let c : ℝ := 1 / 4
  have hc_pos : 0 < c := by norm_num [c]
  let N₀ : ℕ := max N₁ (Nat.ceil (Real.exp (2 * c₁)) + 2)
  refine ⟨c, N₀, hc_pos, le_trans hN₁ (le_max_left _ _), fun m n r_c _ _ hn hrc ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hevent :
      {ω : CollectionOutcome m n r_c |
          ∃ (r_e : ℕ) (P : ExchangeProtocol m n r_e) (seq : Fin r_e → DistinctCollectorPair m),
            AllFullCollections (execPrefix P (initialCount ω) seq r_e le_rfl)} =
        {ω : CollectionOutcome m n r_c | ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α} := by
    ext ω
    exact completable_via_exchanges_iff (initialCount ω)
  rw [hevent]
  by_cases hm_log : Real.log n < (m : ℝ)
  · have hdiv_lt : (n : ℝ) * Real.log n / m < (n : ℝ) := by
      rw [div_lt_iff₀ hm_pos]
      exact mul_lt_mul_of_pos_left hm_log hn_pos
    have hrc_lt : (r_c : ℝ) < (n : ℝ) := by
      have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by
        have : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_trans hN₁ (le_max_left _ _)) hn
        linarith)
      calc
        (r_c : ℝ) ≤ (1 / 4) * ((n : ℝ) + (n : ℝ) * Real.log n / m) := hrc
        _ ≤ (1 / 4) * ((n : ℝ) + (n : ℝ)) := by linarith
        _ < (n : ℝ) := by linarith
    have hemp :
        {ω : CollectionOutcome m n r_c | ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      have hsum_ge : m * n ≤ ∑ α : Fin n, ∑ v : Fin m, initialCount ω v α := by
        calc
          m * n = ∑ _α : Fin n, m := by simp [Nat.mul_comm]
          _ ≤ ∑ α : Fin n, ∑ v : Fin m, initialCount ω v α :=
            Finset.sum_le_sum fun α _ ↦ hall α
      have hsum_eq : ∑ α : Fin n, ∑ v : Fin m, initialCount ω v α = m * r_c := by
        rw [Finset.sum_comm]
        have hv : ∀ v : Fin m, ∑ α : Fin n, initialCount ω v α = r_c := by
          intro v
          simp only [initialCount_def]
          rw [← Finset.card_biUnion]
          · have huniv : ((Finset.univ : Finset (Fin n)).biUnion fun α : Fin n ↦
                Finset.univ.filter fun t : Fin r_c ↦ ω v t = α) = Finset.univ := by
              ext t
              simp
            rw [huniv, Finset.card_univ, Fintype.card_fin]
          · intro α₁ _ α₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro t ht₁ ht₂
            simp only [Finset.mem_filter] at ht₁ ht₂
            exact hne (ht₁.2.symm.trans ht₂.2)
        simp [hv]
      have hle_nat : n ≤ r_c := Nat.le_of_mul_le_mul_left (hsum_eq ▸ hsum_ge) (NeZero.pos m)
      have hle_real : (n : ℝ) ≤ (r_c : ℝ) := by exact_mod_cast hle_nat
      linarith
    rw [hemp, measureReal_empty]
    exact hε
  · push Not at hm_log
    have hn_le_div : (n : ℝ) ≤ (n : ℝ) * Real.log n / m := by
      rw [le_div_iff₀ hm_pos]
      exact mul_le_mul_of_nonneg_left hm_log hn_pos.le
    have hlogn_ge : 2 * c₁ ≤ Real.log n := by
      have hn_exp : Nat.ceil (Real.exp (2 * c₁)) + 2 ≤ n := le_trans (le_max_right _ _) hn
      have hn_gt : Real.exp (2 * c₁) < n := by
        have : (Nat.ceil (Real.exp (2 * c₁)) : ℝ) + 2 ≤ n := by exact_mod_cast hn_exp
        linarith [Nat.le_ceil (Real.exp (2 * c₁))]
      exact (Real.le_log_iff_exp_le hn_pos).mpr hn_gt.le
    have htot_le : ((m * r_c : ℕ) : ℝ) ≤ (n : ℝ) * (Real.log n - c₁) := by
      push_cast
      calc
        (m : ℝ) * (r_c : ℝ) ≤ (m : ℝ) * ((1 / 4) * ((n : ℝ) + (n : ℝ) * Real.log n / m)) :=
          mul_le_mul_of_nonneg_left hrc hm_pos.le
        _ ≤ (m : ℝ) * ((1 / 4) * ((n : ℝ) * Real.log n / m + (n : ℝ) * Real.log n / m)) := by
          gcongr
        _ = (1 / 2) * ((n : ℝ) * Real.log n) := by
          field_simp
          ring
        _ ≤ (n : ℝ) * (Real.log n - c₁) := by
          have : (1 / 2) * Real.log n ≤ Real.log n - c₁ := by linarith
          calc
            (1 / 2) * ((n : ℝ) * Real.log n) = (n : ℝ) * ((1 / 2) * Real.log n) := by ring
            _ ≤ (n : ℝ) * (Real.log n - c₁) := mul_le_mul_of_nonneg_left this hn_pos.le
    let e : CollectionOutcome m n r_c ≃ (Fin (m * r_c) → Fin n) :=
      (Equiv.curry (Fin m) (Fin r_c) (Fin n)).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (Fin n)))
    have hmap : (collectionMeasure m n r_c).map e = couponSampleMeasure (Fin n) (m * r_c) :=
      collectionMeasure_map_equiv m n r_c e
    have hsub :
        {ω : CollectionOutcome m n r_c | ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α} ⊆
          e ⁻¹' {σ : Fin (m * r_c) → Fin n | Function.Surjective σ} := by
      intro ω hω α
      have hm_le : m ≤ ∑ v : Fin m, initialCount ω v α := hω α
      have h1_le : 1 ≤ ∑ v : Fin m, initialCount ω v α :=
        le_trans (Nat.one_le_of_lt (NeZero.pos m)) hm_le
      obtain ⟨v, _, hv_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h1_le)
      rw [initialCount_def, Finset.card_ne_zero] at hv_pos
      obtain ⟨t, ht⟩ := hv_pos
      refine ⟨finProdFinEquiv (v, t), ?_⟩
      have ht' : ω v t = α := (Finset.mem_filter.mp ht).2
      change e ω (finProdFinEquiv (v, t)) = α
      simp only [e, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
        finProdFinEquiv.symm_apply_apply, Equiv.curry_symm_apply, Function.comp_apply,
        Function.uncurry_apply_pair]
      exact ht'
    calc
      (collectionMeasure m n r_c).real
          {ω : CollectionOutcome m n r_c | ∀ α : Fin n, m ≤ ∑ v : Fin m, initialCount ω v α}
          ≤ (collectionMeasure m n r_c).real
              (e ⁻¹' {σ : Fin (m * r_c) → Fin n | Function.Surjective σ}) :=
            measureReal_mono hsub
      _ = (couponSampleMeasure (Fin n) (m * r_c)).real {σ | Function.Surjective σ} := by
            rw [Measure.real_def,
              ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
              ← Measure.real_def, hmap]
      _ < ε := hGumbel n (m * r_c) (le_trans (le_max_left _ _) hn) htot_le

end Papers.arxiv_2112_05830
