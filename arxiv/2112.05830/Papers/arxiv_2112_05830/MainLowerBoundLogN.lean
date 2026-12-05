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

public import Papers.arxiv_2112_05830.MainUpperBound
import Papers.arxiv_2112_05830.ExtremeRegimes
import Papers.arxiv_2112_05830.Model
import PaperLib.Probability.Combinatorics.CouponCollector

/-!
# Exchange Lower Bound in `m log n` (`lem:mainlb1`)

Formalizes Lemma `lem:mainlb1` (Section 4, lines 249–263) of Alistarh and Davies
(`arXiv:2112.05830v1`): if `r_c ≤ (1 / 4) n ln n`, then `r_e = Ω(m log n)` exchanging rounds are
necessary to complete all `m` collections with high probability `1 - 1 / n`.

## Proof structure

1. **Single-collector isolation probability (`exchangeMeasure_real_not_involved_single`)**:
   For `m ≥ 4` and `r_e ≤ (1 / 8) m ln n`, in each independent round a fixed collector `v` is
   avoided with probability `(m - 2) / m = 1 - 2 / m ≥ 4 ^ (-2 / m)`, so `v` participates in zero
   exchanges across all `r_e` rounds with probability at least `n ^ (-1 / 2)`.
2. **Lemma `lem:mainlb1` (`main_lower_bound_log_n`)**:
   - When `m < 4`, the `m` collectors draw at most `(3 / 4) n ln n` coupons in total during the
     collection phase, so by `exists_couponSampleMeasure_real_surjective_lt` at least one coupon is
     completely absent from the system with probability `> 1 / 2 ≥ 1 / n`.
   - When `m ≥ 4`, collector `v₀` obtains a full collection during the collection phase with
     probability `q < 1 / 2`; conditioned on `v₀` missing a coupon after collection, `v₀` remains
     isolated with probability at least `n ^ (-1 / 2)`, giving overall success probability at most
     `q + (1 - q) (1 - n ^ (-1 / 2)) < 1 - 1 / n` for all sufficiently large `n`.

## Main declarations

- `Papers.arxiv_2112_05830.exchangeMeasure_real_not_involved_single`: isolation lower bound for a
  single collector over `r_e` random pairwise interactions.
- `Papers.arxiv_2112_05830.main_lower_bound_log_n`: Lemma `lem:mainlb1`.

## Source correspondence

`PopCoupon.tex` (`arXiv:2112.05830v1`):
- Section 4, Lemma `lem:mainlb1` (lines 249–263): `exchangeMeasure_real_not_involved_single`,
  `main_lower_bound_log_n`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Finset ProbabilityTheory

namespace Papers.arxiv_2112_05830

/-- **Single-collector isolation bound (`lem:mainlb1`, lines 255–256)**: for `m ≥ 4`, `n ≥ 1`, and
`r_e ≤ (1 / 8) m ln n`, a fixed collector `v` is not involved in any of the `r_e` random pairwise
interactions with probability at least `n ^ (-1 / 2) = (Real.sqrt n)⁻¹`. -/
theorem exchangeMeasure_real_not_involved_single {m n r_e : ℕ} [NeZero n] (hm4 : 4 ≤ m)
    (hre : (r_e : ℝ) ≤ (1 / 8) * (m : ℝ) * Real.log n) (v : Fin m) :
    (Real.sqrt n)⁻¹ ≤
      (exchangeMeasure m r_e).real
        {seq : Fin r_e → DistinctCollectorPair m |
          ∀ i : Fin r_e, v ≠ (seq i).1.1 ∧ v ≠ (seq i).1.2} := by
  classical
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let Good : Finset (DistinctCollectorPair m) :=
    Finset.univ.filter fun q : DistinctCollectorPair m ↦ v ≠ q.1.1 ∧ v ≠ q.1.2
  have hGood_card : Good.card = (m - 1) * (m - 2) := by
    let V' := {u : Fin m // u ≠ v}
    have hV'_card : Fintype.card V' = m - 1 := by
      have heq : (Finset.univ.filter fun u : Fin m ↦ u ≠ v) = Finset.univ.erase v := by
        ext u; simp [ne_comm]
      rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
    let e : {q : DistinctCollectorPair m // q ∈ Good} ≃
        {p : V' × V' // p.1.1 ≠ p.2.1} :=
      { toFun := fun q ↦
          have hq := (Finset.mem_filter.mp q.2).2
          ⟨(⟨q.1.1.1, hq.1.symm⟩, ⟨q.1.1.2, hq.2.symm⟩), q.1.2⟩
        invFun := fun p ↦
          ⟨⟨(p.1.1.1, p.1.2.1), p.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.1.1.2.symm, p.1.2.2.symm⟩⟩⟩
        left_inv := fun q ↦ Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
        right_inv := fun p ↦ Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) }
    have hcongr := Fintype.card_congr e
    rw [Fintype.card_subtype] at hcongr
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hcongr
    have hpair_v' : Fintype.card {p : V' × V' // p.1.1 ≠ p.2.1} = (m - 1) * (m - 2) := by
      have heq : {p : V' × V' // p.1.1 ≠ p.2.1} ≃
          {p : Fin (m - 1) × Fin (m - 1) // p.1 ≠ p.2} :=
        Equiv.subtypeEquiv (Equiv.prodCongr (Fintype.equivFinOfCardEq hV'_card)
          (Fintype.equivFinOfCardEq hV'_card)) fun _ ↦
          not_congr (Subtype.ext_iff.symm.trans
            (Fintype.equivFinOfCardEq hV'_card).injective.eq_iff.symm)
      rw [Fintype.card_congr heq, Fintype.card_subtype]
      have hcard_f := card_distinctCollectorPair (m - 1)
      rw [Fintype.card_subtype] at hcard_f
      exact hcard_f
    exact hcongr.trans hpair_v'
  have hset :
      {seq : Fin r_e → DistinctCollectorPair m |
          ∀ i : Fin r_e, v ≠ (seq i).1.1 ∧ v ≠ (seq i).1.2} =
        ((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
          ∀ i : Fin r_e, v ≠ (seq i).1.1 ∧ v ≠ (seq i).1.2) :
          Set (Fin r_e → DistinctCollectorPair m)) := by
    ext seq; simp
  have hcard_seq :
      (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
          ∀ i : Fin r_e, v ≠ (seq i).1.1 ∧ v ≠ (seq i).1.2).card =
        Good.card ^ r_e := by
    let e : {seq : Fin r_e → DistinctCollectorPair m //
          ∀ i : Fin r_e, v ≠ (seq i).1.1 ∧ v ≠ (seq i).1.2} ≃
        (Fin r_e → {q : DistinctCollectorPair m // q ∈ Good}) :=
      { toFun := fun seq i ↦ ⟨seq.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, seq.2 i⟩⟩
        invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (Finset.mem_filter.mp (f i).2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcongr := Fintype.card_congr e
    simp only [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin,
      Finset.filter_mem_eq_inter, Finset.univ_inter] at hcongr
    exact hcongr
  rw [hset, exchangeMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, Finset.uniformOn_univ_real_finset, hcard_seq, hGood_card, Fintype.card_fun,
    Fintype.card_fin, card_distinctCollectorPair m, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  have hratio : ((↑((m - 1) * (m - 2)) : ℝ) / (↑(m * (m - 1)) : ℝ)) = 1 - 2 / (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      linarith
    field_simp
  rw [hratio]
  have hx0 : 0 ≤ 2 / (m : ℝ) := by positivity
  have hx1 : 2 / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm_pos two_pos]
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    linarith
  have hbase := four_rpow_neg_le_one_sub hx0 hx1
  have hpow : ((4 : ℝ) ^ (-(2 / (m : ℝ)))) ^ r_e ≤ (1 - 2 / (m : ℝ)) ^ r_e :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase r_e
  rw [← Real.rpow_natCast ((4 : ℝ) ^ (-(2 / (m : ℝ)))) r_e,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at hpow
  have hexp_ge : -Real.log n / (2 * Real.log 4) ≤ -(2 / (m : ℝ)) * (r_e : ℝ) := by
    have hdiv : 2 * (r_e : ℝ) / (m : ℝ) ≤ Real.log n / (2 * Real.log 4) := by
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      rw [div_le_iff₀ hm_pos]
      calc
        2 * (r_e : ℝ) ≤ 2 * ((1 / 8) * (m : ℝ) * Real.log n) := by linarith
        _ = (1 / 4) * Real.log n * (m : ℝ) := by ring
        _ ≤ (Real.log n / (2 * Real.log 4)) * (m : ℝ) := by
          have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by
            exact_mod_cast Nat.one_le_of_lt (NeZero.pos n))
          have hcoef : (1 / 4) * Real.log n ≤ Real.log n / (2 * Real.log 4) := by
            rw [le_div_iff₀ (by positivity)]
            have hlog4_le2 : Real.log 4 ≤ 2 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have h1 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
              have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
                rw [← Real.exp_add]; norm_num
              nlinarith [Real.exp_pos 1]
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoef hm_pos.le
    have heq1 : -(2 / (m : ℝ)) * (r_e : ℝ) = -(2 * (r_e : ℝ) / (m : ℝ)) := by ring
    have heq2 : -Real.log n / (2 * Real.log 4) = -(Real.log n / (2 * Real.log 4)) := by ring
    rw [heq1, heq2]
    exact neg_le_neg hdiv
  have hrpow_mono :
      (4 : ℝ) ^ (-Real.log n / (2 * Real.log 4)) ≤ (4 : ℝ) ^ (-(2 / (m : ℝ)) * (r_e : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  have h4_eq : (4 : ℝ) ^ (-Real.log n / (2 * Real.log 4)) = (Real.sqrt n)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlog4_ne : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have harg : Real.log 4 * (-Real.log n / (2 * Real.log 4)) = Real.log n * -(1 / 2 : ℝ) := by
      field_simp
    rw [harg, ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  exact (h4_eq ▸ hrpow_mono).trans hpow

/-- **Lemma `lem:mainlb1`**: if `r_c ≤ (1 / 4) n ln n`, then `r_e = Ω(m log n)` exchanging rounds
are necessary to complete all `m` collections with probability at least `1 - 1 / n`. -/
theorem main_lower_bound_log_n :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧ ∀ (m n r_c r_e : ℕ) [NeZero m] [NeZero n],
      N₀ ≤ n → (r_c : ℝ) ≤ (1 / 4) * (n : ℝ) * Real.log n →
      (r_e : ℝ) ≤ c * (m : ℝ) * Real.log n →
      ∀ P : ExchangeProtocol m n r_e,
        (protocolMeasure m n r_c r_e).real
          {ω : ProtocolOutcome m n r_c r_e | AllFullCollections (runProtocol P ω)} <
          1 - 1 / (n : ℝ) := by
  classical
  obtain ⟨c₁, N₁, hc₁, hN₁, hGumbel⟩ :=
    exists_couponSampleMeasure_real_surjective_lt (by norm_num : (0 : ℝ) < 1 / 2)
  let c : ℝ := 1 / 8
  let N₀ : ℕ := max N₁ (max (Nat.ceil (Real.exp (4 * c₁)) + 2) 17)
  refine ⟨c, N₀, by norm_num [c], by omega, fun m n r_c r_e _ _ hn hrc hre P ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn17 : 17 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn17r : (17 : ℝ) ≤ n := by exact_mod_cast hn17
  have hn_exp : Nat.ceil (Real.exp (4 * c₁)) + 2 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hlogn_ge : 4 * c₁ ≤ Real.log n := by
    have hn_gt : Real.exp (4 * c₁) < n := by
      have : (Nat.ceil (Real.exp (4 * c₁)) : ℝ) + 2 ≤ n := by exact_mod_cast hn_exp
      linarith [Nat.le_ceil (Real.exp (4 * c₁))]
    exact (Real.le_log_iff_exp_le hn_pos).mpr hn_gt.le
  have hhalf_lt : (1 / 2 : ℝ) < 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 17 := one_div_le_one_div_of_le (by norm_num) hn17r
    linarith
  by_cases hm4 : m < 4
  · by_cases hemp_ex : m = 1 ∧ 0 < r_e
    · rcases hemp_ex with ⟨rfl, hre_pos⟩
      have hcard0 : Fintype.card (ProtocolOutcome 1 n r_c r_e) = 0 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, card_distinctCollectorPair 1]
        simp [Nat.ne_of_gt hre_pos]
      have : IsEmpty (ProtocolOutcome 1 n r_c r_e) := Fintype.card_eq_zero_iff.mp hcard0
      have hzero : (protocolMeasure 1 n r_c r_e).real
          {ω : ProtocolOutcome 1 n r_c r_e | AllFullCollections (runProtocol P ω)} = 0 := by
        simp [Measure.real, Measure.eq_zero_of_isEmpty]
      linarith
    · push Not at hemp_ex
      have hpair_or_zero : 0 < Fintype.card (DistinctCollectorPair m) ^ r_e := by
        by_cases hre0 : r_e = 0
        · subst hre0; simp
        · have hm_ne1 : m ≠ 1 := fun h ↦ by have := hemp_ex h; omega
          rw [card_distinctCollectorPair]
          have := NeZero.pos m
          exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
      have : Nonempty (ProtocolOutcome m n r_c r_e) := by
        rw [← Fintype.card_pos_iff, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
        exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (NeZero.pos n))) hpair_or_zero
      have : IsProbabilityMeasure (protocolMeasure m n r_c r_e) :=
        TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
      let e : CollectionOutcome m n r_c ≃ (Fin (m * r_c) → Fin n) :=
        (Equiv.curry (Fin m) (Fin r_c) (Fin n)).symm.trans
          (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (Fin n)))
      have hsub :
          {ω : ProtocolOutcome m n r_c r_e | AllFullCollections (runProtocol P ω)} ⊆
            (fun ω : ProtocolOutcome m n r_c r_e ↦ e ω.1) ⁻¹'
              {σ : Fin (m * r_c) → Fin n | Function.Surjective σ} := by
        intro ω hω α
        have hsum_ge : m ≤ ∑ v : Fin m, initialCount ω.1 v α := by
          calc
            m = ∑ _v : Fin m, 1 := by simp
            _ ≤ ∑ v : Fin m, runProtocol P ω v α :=
              Finset.sum_le_sum fun v _ ↦
                (hasFullCollection_iff (runProtocol P ω) v).mp
                  ((allFullCollections_iff (runProtocol P ω)).mp hω v) α
            _ = ∑ v : Fin m, initialCount ω.1 v α := sum_runProtocol_eq P ω α
        have h1_le : 1 ≤ ∑ v : Fin m, initialCount ω.1 v α :=
          le_trans (Nat.one_le_of_lt (NeZero.pos m)) hsum_ge
        obtain ⟨v, _, hv_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h1_le)
        rw [initialCount_def, Finset.card_ne_zero] at hv_pos
        obtain ⟨t, ht⟩ := hv_pos
        refine ⟨finProdFinEquiv (v, t), ?_⟩
        have ht' : ω.1 v t = α := (Finset.mem_filter.mp ht).2
        change e ω.1 (finProdFinEquiv (v, t)) = α
        simp only [e, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
          finProdFinEquiv.symm_apply_apply, Equiv.curry_symm_apply, Function.comp_apply]
        exact ht'
      have hmap :
          (protocolMeasure m n r_c r_e).map (fun ω : ProtocolOutcome m n r_c r_e ↦ e ω.1) =
            couponSampleMeasure (Fin n) (m * r_c) := by
        rw [protocolMeasure_def, couponSampleMeasure_def]
        ext S hS
        rw [Measure.map_apply (measurable_of_finite _) hS,
          ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
          ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
          Finset.coe_univ, Finset.coe_univ]
        let F₂ : Finset (ProtocolOutcome m n r_c r_e) := Finset.univ.filter fun ω ↦ e ω.1 ∈ S
        let F₁ : Finset (Fin (m * r_c) → Fin n) := Finset.univ.filter fun σ ↦ σ ∈ S
        have hpre : (fun ω : ProtocolOutcome m n r_c r_e ↦ e ω.1) ⁻¹' S =
            (F₂ : Set (ProtocolOutcome m n r_c r_e)) := by
          ext ω; simp [F₂]
        have hSfin : S = (F₁ : Set (Fin (m * r_c) → Fin n)) := by ext σ; simp [F₁]
        rw [hpre, hSfin]
        simp only [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.univ,
          Set.univ_inter, Measure.count_apply_finset, Measure.count_univ,
          ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_mul, Nat.cast_pow]
        let C := Fintype.card (DistinctCollectorPair m)
        have hcard_fib : F₂.card = F₁.card * C ^ r_e := by
          let eqv : {ω : ProtocolOutcome m n r_c r_e // ω ∈ F₂} ≃
              {σ : Fin (m * r_c) → Fin n // σ ∈ F₁} × (Fin r_e → DistinctCollectorPair m) :=
            { toFun := fun ω ↦
                (⟨e ω.1.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp ω.2).2⟩⟩, ω.1.2)
              invFun := fun p ↦
                ⟨(e.symm p.1.1, p.2), Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by
                    have hp := (Finset.mem_filter.mp p.1.2).2
                    simpa using hp⟩⟩
              left_inv := fun ω ↦ Subtype.ext (Prod.ext (e.symm_apply_apply ω.1.1) rfl)
              right_inv := fun p ↦
                Prod.ext (Subtype.ext (e.apply_symm_apply p.1.1)) rfl }
          have hcongr := Fintype.card_congr eqv
          rw [← Fintype.card_coe, hcongr, Fintype.card_prod, Fintype.card_coe,
            Fintype.card_fun, Fintype.card_fin]
        rw [hcard_fib, Nat.cast_mul, Nat.cast_pow, ← pow_mul, mul_comm r_c m]
        have hC_ne : ((C : ENNReal) ^ r_e) ≠ 0 := by
          have : 0 < C ^ r_e := hpair_or_zero
          exact_mod_cast Nat.ne_of_gt this
        have hC_top : ((C : ENNReal) ^ r_e) ≠ ⊤ :=
          ENNReal.pow_ne_top (ENNReal.natCast_ne_top C)
        dsimp only [C] at hC_ne hC_top ⊢
        simp only [ENat.toENNReal_mul, ENat.toENNReal_pow, ENat.toENNReal_coe]
        rw [ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
            (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))),
          mul_assoc _ ((↑(Fintype.card (DistinctCollectorPair m)) : ENNReal) ^ r_e)⁻¹,
          mul_left_comm ((↑(Fintype.card (DistinctCollectorPair m)) : ENNReal) ^ r_e)⁻¹ (↑(#F₁)),
          ENNReal.inv_mul_cancel hC_ne hC_top, mul_one]
      have htot_le : ((m * r_c : ℕ) : ℝ) ≤ (n : ℝ) * (Real.log n - c₁) := by
        have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
        push_cast
        calc
          (m : ℝ) * (r_c : ℝ) ≤ 3 * ((1 / 4) * (n : ℝ) * Real.log n) := by
            have h1 : (m : ℝ) * (r_c : ℝ) ≤ 3 * (r_c : ℝ) :=
              mul_le_mul_of_nonneg_right hm3 (Nat.cast_nonneg r_c)
            linarith
          _ = (n : ℝ) * ((3 / 4) * Real.log n) := by ring
          _ ≤ (n : ℝ) * (Real.log n - c₁) :=
            mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
      calc
        (protocolMeasure m n r_c r_e).real
            {ω : ProtocolOutcome m n r_c r_e | AllFullCollections (runProtocol P ω)}
            ≤ (protocolMeasure m n r_c r_e).real
                ((fun ω : ProtocolOutcome m n r_c r_e ↦ e ω.1) ⁻¹'
                  {σ : Fin (m * r_c) → Fin n | Function.Surjective σ}) :=
              measureReal_mono hsub
        _ = (couponSampleMeasure (Fin n) (m * r_c)).real {σ | Function.Surjective σ} := by
              rw [Measure.real_def,
                ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
                ← Measure.real_def, hmap]
        _ < 1 / 2 := hGumbel n (m * r_c) (le_trans (le_max_left _ _) hn) htot_le
        _ < 1 - 1 / (n : ℝ) := hhalf_lt
  · push Not at hm4
    have hpair_pos : 0 < Fintype.card (DistinctCollectorPair m) := by
      rw [card_distinctCollectorPair]
      exact Nat.mul_pos (by omega) (by omega)
    have : Nonempty (DistinctCollectorPair m) := Fintype.card_pos_iff.mp hpair_pos
    have : IsProbabilityMeasure (protocolMeasure m n r_c r_e) :=
      TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
    let v₀ : Fin m := ⟨0, NeZero.pos m⟩
    let C := Fintype.card (DistinctCollectorPair m)
    let G_col : Finset (CollectionOutcome m n r_c) :=
      Finset.univ.filter fun ω₁ ↦ HasFullCollection (initialCount ω₁) v₀
    let B_col : Finset (CollectionOutcome m n r_c) :=
      Finset.univ.filter fun ω₁ ↦ ¬ HasFullCollection (initialCount ω₁) v₀
    let E_win : Finset (ProtocolOutcome m n r_c r_e) :=
      Finset.univ.filter fun ω ↦ AllFullCollections (runProtocol P ω)
    have hset_win :
        {ω : ProtocolOutcome m n r_c r_e | AllFullCollections (runProtocol P ω)} =
          (E_win : Set (ProtocolOutcome m n r_c r_e)) := by
      ext ω; simp [E_win]
    -- Probability `q` that `v₀` already has a full collection after collection phase
    let q : ℝ := (G_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m
    have hq_eq :
        q = (couponSampleMeasure (Fin n) r_c).real
          {σ : Fin r_c → Fin n | Function.Surjective σ} := by
      have hset_g :
          (G_col : Set (CollectionOutcome m n r_c)) =
            (fun ω₁ : CollectionOutcome m n r_c ↦ ω₁ v₀) ⁻¹'
              {σ : Fin r_c → Fin n | Function.Surjective σ} := by
        ext ω₁
        simp only [Finset.mem_coe, G_col, Finset.mem_filter, Finset.mem_univ, true_and,
          hasFullCollection_iff, Set.mem_preimage, Set.mem_ofPred_eq, Function.Surjective,
          initialCount_def, Finset.one_le_card, Finset.Nonempty]
      have h1 : (collectionMeasure m n r_c).real (G_col : Set (CollectionOutcome m n r_c)) = q := by
        rw [collectionMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
          Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
      rw [← h1, hset_g, Measure.real_def,
        ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
        ← Measure.real_def, collectionMeasure_map_eval]
    have hrc_n : (r_c : ℝ) ≤ (n : ℝ) * (Real.log n - c₁) := by
      calc
        (r_c : ℝ) ≤ (1 / 4) * (n : ℝ) * Real.log n := hrc
        _ = (n : ℝ) * ((1 / 4) * Real.log n) := by ring
        _ ≤ (n : ℝ) * (Real.log n - c₁) :=
          mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
    have hq_lt : q < 1 / 2 := by
      rw [hq_eq]
      exact hGumbel n r_c (le_trans (le_max_left _ _) hn) hrc_n
    have hq_nonneg : 0 ≤ q := by dsimp only [q]; positivity
    -- Isolation probability for `v₀` in the exchanging phase
    have hiso := exchangeMeasure_real_not_involved_single hm4 (by simpa [c] using hre) v₀
    let Iso : Finset (Fin r_e → DistinctCollectorPair m) :=
      Finset.univ.filter fun seq ↦ ∀ i : Fin r_e, v₀ ≠ (seq i).1.1 ∧ v₀ ≠ (seq i).1.2
    have hset_iso :
        {seq : Fin r_e → DistinctCollectorPair m |
            ∀ i : Fin r_e, v₀ ≠ (seq i).1.1 ∧ v₀ ≠ (seq i).1.2} =
          (Iso : Set (Fin r_e → DistinctCollectorPair m)) := by
      ext seq; simp [Iso]
    rw [hset_iso, exchangeMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow] at hiso
    have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hpair_pos
    have hiso_card :
        ((C : ℝ) ^ r_e - (Iso.card : ℝ)) ≤ (1 - (Real.sqrt n)⁻¹) * (C : ℝ) ^ r_e := by
      dsimp only [C] at hC_pos ⊢
      rw [le_div_iff₀ (pow_pos hC_pos r_e)] at hiso
      rw [sub_mul, one_mul]
      exact sub_le_sub_left hiso _
    -- Count winning outcomes by splitting `ω.1 ∈ G_col` vs `ω.1 ∈ B_col`
    have hcard_win :
        (E_win.card : ℝ) ≤
          (G_col.card : ℝ) * (C : ℝ) ^ r_e +
            (B_col.card : ℝ) * ((1 - (Real.sqrt n)⁻¹) * (C : ℝ) ^ r_e) := by
      have hsub_u : E_win ⊆
          (G_col ×ˢ Finset.univ) ∪
            (B_col.biUnion fun ω₁ ↦
              (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                AllFullCollections (runProtocol P (ω₁, seq))).image fun seq ↦ (ω₁, seq)) := by
        intro ω hω
        simp only [E_win, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        rw [Finset.mem_union]
        by_cases hg : HasFullCollection (initialCount ω.1) v₀
        · left
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, Finset.mem_univ _⟩
        · right
          simp only [B_col, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image]
          exact ⟨ω.1, hg, ω.2, hω, Prod.mk.eta⟩
      have hcard_u := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
      have hdisj : (↑B_col : Set (CollectionOutcome m n r_c)).PairwiseDisjoint
          fun ω₁ ↦
            (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              AllFullCollections (runProtocol P (ω₁, seq))).image fun seq ↦ (ω₁, seq) := by
        intro ω₁ _ ω₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro ω h₁ h₂
        simp only [Finset.mem_image, Finset.mem_filter] at h₁ h₂
        obtain ⟨s₁, _, rfl⟩ := h₁
        obtain ⟨s₂, _, heq⟩ := h₂
        exact hne (Prod.ext_iff.mp heq).1.symm
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Finset.card_biUnion hdisj] at hcard_u
      have hcard_u_real :
          (E_win.card : ℝ) ≤
            (G_col.card : ℝ) * (C : ℝ) ^ r_e +
              ∑ ω₁ ∈ B_col,
                (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                  AllFullCollections (runProtocol P (ω₁, seq))).image
                  fun seq ↦ (ω₁, seq)).card : ℝ) := by
        exact_mod_cast hcard_u
      have hsum_b :
          ∑ ω₁ ∈ B_col,
            (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              AllFullCollections (runProtocol P (ω₁, seq))).image
              fun seq ↦ (ω₁, seq)).card : ℝ) ≤
            (B_col.card : ℝ) * ((1 - (Real.sqrt n)⁻¹) * (C : ℝ) ^ r_e) := by
        have hterm : ∀ ω₁ ∈ B_col,
            (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
              AllFullCollections (runProtocol P (ω₁, seq))).image
              fun seq ↦ (ω₁, seq)).card : ℝ) ≤
              (1 - (Real.sqrt n)⁻¹) * (C : ℝ) ^ r_e := by
          intro ω₁ hω₁
          have hb := (Finset.mem_filter.mp hω₁).2
          have hsub_ex :
              (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                AllFullCollections (runProtocol P (ω₁, seq))) ⊆
                Finset.univ \ Iso := by
            intro seq hseq
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun hiso_seq ↦ ?_⟩
            have hnot_inv := (Finset.mem_filter.mp hiso_seq).2
            have heq_v0 : runProtocol P (ω₁, seq) v₀ = initialCount ω₁ v₀ :=
              runProtocol_eq_initial_of_not_involved P (ω₁, seq) v₀ hnot_inv
            have hfull_v0 : HasFullCollection (runProtocol P (ω₁, seq)) v₀ :=
              (allFullCollections_iff (runProtocol P (ω₁, seq))).mp
                (Finset.mem_filter.mp hseq).2 v₀
            rw [hasFullCollection_iff, heq_v0, ← hasFullCollection_iff] at hfull_v0
            exact hb hfull_v0
          have hcard_ex :
              (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                AllFullCollections (runProtocol P (ω₁, seq))).image
                fun seq ↦ (ω₁, seq)).card) ≤
                C ^ r_e - Iso.card := by
            calc
              _ ≤ (Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                    AllFullCollections (runProtocol P (ω₁, seq))).card := Finset.card_image_le
              _ ≤ (Finset.univ \ Iso).card := Finset.card_le_card hsub_ex
              _ = C ^ r_e - Iso.card := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                  Fintype.card_fun, Fintype.card_fin]
          have hcard_ex_real :
              (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                AllFullCollections (runProtocol P (ω₁, seq))).image
                fun seq ↦ (ω₁, seq)).card : ℝ) ≤
                (C : ℝ) ^ r_e - (Iso.card : ℝ) := by
            have hiso_le : Iso.card ≤ C ^ r_e := by
              have := Finset.card_le_univ Iso
              rwa [Fintype.card_fun, Fintype.card_fin] at this
            have h1 : (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                AllFullCollections (runProtocol P (ω₁, seq))).image
                fun seq ↦ (ω₁, seq)).card : ℝ) ≤ ↑(C ^ r_e - Iso.card) := by
              exact_mod_cast hcard_ex
            rwa [Nat.cast_sub hiso_le, Nat.cast_pow] at h1
          linarith
        calc
          ∑ ω₁ ∈ B_col,
              (((Finset.univ.filter fun seq : Fin r_e → DistinctCollectorPair m ↦
                AllFullCollections (runProtocol P (ω₁, seq))).image
                fun seq ↦ (ω₁, seq)).card : ℝ)
              ≤ ∑ _ω₁ ∈ B_col, (1 - (Real.sqrt n)⁻¹) * (C : ℝ) ^ r_e :=
                Finset.sum_le_sum hterm
          _ = (B_col.card : ℝ) * ((1 - (Real.sqrt n)⁻¹) * (C : ℝ) ^ r_e) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hB_card : (B_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m = 1 - q := by
      have hpart : G_col.card + B_col.card = (n ^ r_c) ^ m := by
        have hu : G_col ∪ B_col = Finset.univ := by
          ext ω₁
          simp only [G_col, B_col, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
          exact iff_true_intro (em _)
        have hd : Disjoint G_col B_col := by
          rw [Finset.disjoint_left]
          intro ω₁ h1 h2
          simp only [G_col, B_col, Finset.mem_filter] at h1 h2
          exact h2.2 h1.2
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
      have hpart_r : (G_col.card : ℝ) + (B_col.card : ℝ) = ((n : ℝ) ^ r_c) ^ m := by
        exact_mod_cast hpart
      have hden_ne : ((n : ℝ) ^ r_c) ^ m ≠ 0 := by positivity
      dsimp only [q]
      field_simp
      linarith
    rw [hset_win, protocolMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.coe_univ, Finset.uniformOn_univ_real_finset, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    push_cast
    have hden_pos : (0 : ℝ) < ((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e := by positivity
    have hwin_le :
        (E_win.card : ℝ) / (((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e) ≤
          q + (1 - q) * (1 - (Real.sqrt n)⁻¹) := by
      calc
        (E_win.card : ℝ) / (((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e)
            ≤ ((G_col.card : ℝ) * (C : ℝ) ^ r_e +
                (B_col.card : ℝ) * ((1 - (Real.sqrt n)⁻¹) * (C : ℝ) ^ r_e)) /
                (((n : ℝ) ^ r_c) ^ m * (C : ℝ) ^ r_e) :=
              div_le_div_of_nonneg_right hcard_win hden_pos.le
        _ = ((G_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m) +
              ((B_col.card : ℝ) / ((n : ℝ) ^ r_c) ^ m) * (1 - (Real.sqrt n)⁻¹) := by
              field_simp
        _ = q + (1 - q) * (1 - (Real.sqrt n)⁻¹) := by rw [hB_card]
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.mpr hsqrt_pos
    have h2sqrt : 2 * Real.sqrt n < (n : ℝ) := by
      have hsq : (2 * Real.sqrt n) ^ 2 < (n : ℝ) ^ 2 := by
        calc
          (2 * Real.sqrt n) ^ 2 = 4 * (Real.sqrt n) ^ 2 := by ring
          _ = 4 * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
          _ < (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hgap : 1 / (n : ℝ) < (1 / 2) * (Real.sqrt n)⁻¹ := by
      calc
        1 / (n : ℝ) < 1 / (2 * Real.sqrt n) := one_div_lt_one_div_of_lt (by positivity) h2sqrt
        _ = (1 / 2) * (Real.sqrt n)⁻¹ := by ring
    have hprod_gt : (1 / 2) * (Real.sqrt n)⁻¹ < (1 - q) * (Real.sqrt n)⁻¹ :=
      mul_lt_mul_of_pos_right (by linarith) hinv_pos
    have hform : q + (1 - q) * (1 - (Real.sqrt n)⁻¹) = 1 - (1 - q) * (Real.sqrt n)⁻¹ := by ring
    dsimp only [C] at hwin_le
    linarith

end Papers.arxiv_2112_05830
