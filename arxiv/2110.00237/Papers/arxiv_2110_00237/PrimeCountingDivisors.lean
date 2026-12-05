module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prapanpong Pongsriiam,
   "Sums of divisors on arithmetic progressions", arXiv:2110.00237v1 (main.tex, 2021-10-01),
   https://arxiv.org/abs/2110.00237v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2110_00237.SmallExponent

/-!
# Prime Divisor Counting Functions on Arithmetic Progressions

This module formalizes the prime-divisor-counting ($\omega$ and $\Omega$) analogue of the
small-exponent divisor-sum comparison on arithmetic progressions from Prapanpong Pongsriiam,
*"Sums of divisors on arithmetic progressions"* (`arXiv:2110.00237v1`, `main.tex`, 2021-10-01).
Under the non-proportionality condition $a, c > 0$ and $a d \neq b c$, the canonical sequence
`Papers.arxiv_2110_00237.apDivisorZeroSeq` yields
$\omega(a n_k + b) / \omega(c n_k + d) \to 0$ and $\Omega(a n_k + b) / \Omega(c n_k + d) \to 0$,
and hence $\liminf = 0$ and $\limsup = \infty$ in `EReal` for both ratios.

## Main declarations

* `Papers.arxiv_2110_00237.tendsto_omega_Omega_div_apDivisorZeroSeq`: convergence to `0` of both
  $\omega(a n_k + b) / \omega(c n_k + d)$ and $\Omega(a n_k + b) / \Omega(c n_k + d)$ along
  `Papers.arxiv_2110_00237.apDivisorZeroSeq`.
* `Papers.arxiv_2110_00237.omega_Omega_div_small_exp`: existence of the strictly increasing
  positive witness sequence $(n_k)$ together with $\liminf = 0$ and $\limsup = \infty$ in `EReal`
  for both $\omega(a n + b) / \omega(c n + d)$ and $\Omega(a n + b) / \Omega(c n + d)$.

## Source correspondence

`main.tex` (`arXiv:2110.00237v1`, 2021-10-01, Section 2, lines 597–617):
* Theorem 2.21 (lines 597–617):
  `Papers.arxiv_2110_00237.tendsto_omega_Omega_div_apDivisorZeroSeq`,
  `Papers.arxiv_2110_00237.omega_Omega_div_small_exp`.
-/

public section

namespace Papers.arxiv_2110_00237

open ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

private lemma cardDistinctFactors_le_cardFactors (n : ℕ) : ω n ≤ Ω n := by
  rw [cardDistinctFactors_eq_length_dedup_primeFactorsList, cardFactors_apply]
  exact (List.dedup_sublist n.primeFactorsList).length_le

private lemma cardDistinctFactors_le_of_dvd {m n : ℕ} (hm : m ∣ n) (hn : n ≠ 0) :
    ω m ≤ ω n := by
  simp only [cardDistinctFactors_eq_card_primeFactors]
  exact Finset.card_le_card (Nat.primeFactors_mono hm hn)

private lemma cardFactors_le_of_dvd {m n : ℕ} (hm : m ∣ n) (hn : n ≠ 0) :
    Ω m ≤ Ω n := by
  obtain ⟨u, rfl⟩ := hm
  have hm0 : m ≠ 0 := fun h0 ↦ hn (by simp [h0])
  have hu0 : u ≠ 0 := fun h0 ↦ hn (by simp [h0])
  rw [cardFactors_mul hm0 hu0]
  exact Nat.le_add_right _ _

private lemma tendsto_card_primesLE_filter_notMem_atTop (S : Finset ℕ) :
    Filter.Tendsto (fun k ↦ ((Nat.primesLE k).filter (· ∉ S)).card)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp Nat.tendsto_primeCounting (B + S.card)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsub : Nat.primesLE k ⊆ (Nat.primesLE k).filter (· ∉ S) ∪ S := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact Finset.mem_union_right _ hpS
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpS⟩)
  have hcard_le : Nat.primeCounting k ≤ ((Nat.primesLE k).filter (· ∉ S)).card + S.card := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hBk := hK k hk
  omega

private lemma tendsto_natCast_div_apDivisorZeroSeq
    (f : ℕ → ℕ) (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c)
    {B : ℝ}
    (hupper : ∀ k : ℕ,
      (f (a * apDivisorZeroSeq a b c d ha hc hne k + b) : ℝ) ≤ B)
    (hlower : ∀ k : ℕ,
      (((Nat.primesLE k).filter (· ∉ c.primeFactors)).card : ℝ) ≤
        (f (c * apDivisorZeroSeq a b c d ha hc hne k + d) : ℝ)) :
    Filter.Tendsto
      (fun k ↦ (f (a * apDivisorZeroSeq a b c d ha hc hne k + b) : ℝ) /
        (f (c * apDivisorZeroSeq a b c d ha hc hne k + d) : ℝ))
      Filter.atTop (nhds 0) := by
  let T : ℕ → ℕ := fun k ↦ ((Nat.primesLE k).filter (· ∉ c.primeFactors)).card
  have hT_tend : Filter.Tendsto T Filter.atTop Filter.atTop :=
    tendsto_card_primesLE_filter_notMem_atTop c.primeFactors
  have hT_real : Filter.Tendsto (fun k ↦ (T k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hT_tend
  have hbound_tend : Filter.Tendsto (fun k ↦ B / (T k : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp hT_real).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Filter.Eventually.of_forall fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [(Filter.tendsto_atTop.mp hT_tend) 1] with k hk1
  have hT_pos : (0 : ℝ) < (T k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_nonneg : 0 ≤ B := (Nat.cast_nonneg _).trans (hupper k)
  exact div_le_div₀ hB_nonneg (hupper k) hT_pos (hlower k)

/-- For all `a, b, c, d : ℕ` with `0 < a`, `0 < c`, and `a * d ≠ b * c`, both
`ω(a * apDivisorZeroSeq ... k + b) / ω(c * apDivisorZeroSeq ... k + d)` and
`Ω(a * apDivisorZeroSeq ... k + b) / Ω(c * apDivisorZeroSeq ... k + d)` converge to `0` as
`k → ∞`. -/
theorem tendsto_omega_Omega_div_apDivisorZeroSeq
    (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c) :
    Filter.Tendsto
        (fun k ↦ (ω (a * apDivisorZeroSeq a b c d ha hc hne k + b) : ℝ) /
          (ω (c * apDivisorZeroSeq a b c d ha hc hne k + d) : ℝ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k ↦ (Ω (a * apDivisorZeroSeq a b c d ha hc hne k + b) : ℝ) /
          (Ω (c * apDivisorZeroSeq a b c d ha hc hne k + d) : ℝ))
        Filter.atTop (nhds 0) := by
  let n : ℕ → ℕ := apDivisorZeroSeq a b c d ha hc hne
  let detNat : ℕ := Int.natAbs ((a : ℤ) * d - b * c)
  have hdet_ne : detNat ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    intro h0
    apply hne
    rw [← Int.natCast_inj]
    push_cast
    exact sub_eq_zero.mp h0
  have hω_upper : ∀ k : ℕ, (ω (a * n k + b) : ℝ) ≤ (ω detNat + 1 : ℝ) := by
    intro k
    obtain ⟨δ, _, q, hδ_pos, hδ_dvd, hq_pr, hδ_lt_q, _, hanb, _⟩ :=
      apDivisorZeroSeq_spec a b c d ha hc hne k
    have hnot_dvd : ¬ q ∣ δ := Nat.not_dvd_of_pos_of_lt hδ_pos hδ_lt_q
    have hcop : δ.Coprime q := (hq_pr.coprime_iff_not_dvd.mpr hnot_dvd).symm
    have hω_eq : ω (a * n k + b) = ω δ + 1 := by
      rw [hanb, cardDistinctFactors_mul hcop, cardDistinctFactors_apply_prime hq_pr]
    have hω_le : ω δ ≤ ω detNat := cardDistinctFactors_le_of_dvd hδ_dvd hdet_ne
    exact_mod_cast (by omega : ω (a * n k + b) ≤ ω detNat + 1)
  have hΩ_upper : ∀ k : ℕ, (Ω (a * n k + b) : ℝ) ≤ (Ω detNat + 1 : ℝ) := by
    intro k
    obtain ⟨δ, _, q, hδ_pos, hδ_dvd, hq_pr, _, _, hanb, _⟩ :=
      apDivisorZeroSeq_spec a b c d ha hc hne k
    have hΩ_eq : Ω (a * n k + b) = Ω δ + 1 := by
      rw [hanb, cardFactors_mul (by omega) hq_pr.ne_zero, cardFactors_apply_prime hq_pr]
    have hΩ_le : Ω δ ≤ Ω detNat := cardFactors_le_of_dvd hδ_dvd hdet_ne
    exact_mod_cast (by omega : Ω (a * n k + b) ≤ Ω detNat + 1)
  have hω_lower : ∀ k : ℕ,
      (((Nat.primesLE k).filter (· ∉ c.primeFactors)).card : ℝ) ≤
        (ω (c * n k + d) : ℝ) := by
    intro k
    obtain ⟨_, y, _, _, _, _, _, _, _, hcnd⟩ := apDivisorZeroSeq_spec a b c d ha hc hne k
    have hnk_pos : 1 ≤ n k := apDivisorZeroSeq_pos a b c d ha hc hne k
    have hcnd_ne : c * n k + d ≠ 0 := by
      have : 1 ≤ c * n k := Nat.mul_pos hc hnk_pos
      omega
    let T : Finset ℕ := (Nat.primesLE k).filter (· ∉ c.primeFactors)
    let m : ℕ := ∏ p ∈ T, p
    have hm_pf : m.primeFactors = T :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hm_sub : T ⊆ (c * n k + d).primeFactors := by
      rw [← hm_pf]
      exact Nat.primeFactors_mono (hcnd ▸ dvd_mul_right m y) hcnd_ne
    have hcard_le : T.card ≤ ω (c * n k + d) := by
      rw [cardDistinctFactors_eq_card_primeFactors]
      exact Finset.card_le_card hm_sub
    exact_mod_cast hcard_le
  have hΩ_lower : ∀ k : ℕ,
      (((Nat.primesLE k).filter (· ∉ c.primeFactors)).card : ℝ) ≤
        (Ω (c * n k + d) : ℝ) := by
    intro k
    have h1 := hω_lower k
    have h2 : (ω (c * n k + d) : ℝ) ≤ (Ω (c * n k + d) : ℝ) :=
      Nat.cast_le.mpr (cardDistinctFactors_le_cardFactors _)
    exact h1.trans h2
  exact ⟨tendsto_natCast_div_apDivisorZeroSeq ω a b c d ha hc hne hω_upper hω_lower,
    tendsto_natCast_div_apDivisorZeroSeq Ω a b c d ha hc hne hΩ_upper hΩ_lower⟩

private lemma liminf_coe_eq_zero_of_subseq {f : ℕ → ℝ} (hf_nonneg : ∀ k, 0 ≤ f k)
    {n : ℕ → ℕ} (hn_mono : StrictMono n)
    (hlim : Filter.Tendsto (fun k ↦ f (n k)) Filter.atTop (nhds 0)) :
    Filter.liminf (fun k : ℕ ↦ (f k : EReal)) Filter.atTop = 0 := by
  have hge : (0 : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (f k : EReal)) Filter.atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall fun k ↦ EReal.coe_nonneg.mpr (hf_nonneg k))
  have hcoe : Filter.Tendsto (fun k ↦ (f (n k) : EReal)) Filter.atTop (nhds (0 : EReal)) := by
    simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr hlim
  have hle : Filter.liminf (fun k : ℕ ↦ (f k : EReal)) Filter.atTop ≤ 0 := by
    calc Filter.liminf (fun k : ℕ ↦ (f k : EReal)) Filter.atTop
        ≤ Filter.liminf (fun k ↦ (f (n k) : EReal)) Filter.atTop :=
          Filter.Tendsto.liminf_le_liminf_comp (u := fun k ↦ (f k : EReal)) hn_mono.tendsto_atTop
      _ = 0 := hcoe.liminf_eq
  exact le_antisymm hle hge

private lemma limsup_coe_eq_top_of_subseq {f : ℕ → ℝ} {m : ℕ → ℕ} (hm_mono : StrictMono m)
    (hlim : Filter.Tendsto (fun k ↦ f (m k)) Filter.atTop Filter.atTop) :
    Filter.limsup (fun k : ℕ ↦ (f k : EReal)) Filter.atTop = ⊤ := by
  have hcoe : Filter.Tendsto (fun k ↦ (f (m k) : EReal)) Filter.atTop (nhds (⊤ : EReal)) :=
    EReal.tendsto_coe_nhds_top_iff.mpr hlim
  have hge : (⊤ : EReal) ≤ Filter.limsup (fun k : ℕ ↦ (f k : EReal)) Filter.atTop := by
    calc (⊤ : EReal)
        = Filter.limsup (fun k ↦ (f (m k) : EReal)) Filter.atTop := hcoe.limsup_eq.symm
      _ ≤ Filter.limsup (fun k ↦ (f k : EReal)) Filter.atTop :=
          Filter.Tendsto.limsup_comp_le_limsup (u := fun k ↦ (f k : EReal)) hm_mono.tendsto_atTop
  exact top_unique hge

private lemma tendsto_natCast_div_atTop_of_subseq_tendsto_zero
    {f : ℕ → ℕ} {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c) {m : ℕ → ℕ}
    (hm_mono : StrictMono m) (hm_pos : ∀ k, 1 ≤ m k)
    (hf_pos : ∀ n : ℕ, 1 < n → 0 < f n)
    (hrec_tend : Filter.Tendsto
      (fun k ↦ (f (c * m k + d) : ℝ) / (f (a * m k + b) : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦ (f (a * m k + b) : ℝ) / (f (c * m k + d) : ℝ))
      Filter.atTop Filter.atTop := by
  have hev_pos : ∀ᶠ k in Filter.atTop,
      0 < (f (c * m k + d) : ℝ) / (f (a * m k + b) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hm_gt : 1 < m k := (hm_pos 0).trans_lt (hm_mono hk)
    have ha_gt : 1 < a * m k + b := by
      have : 1 < a * m k := by nlinarith
      omega
    have hc_gt : 1 < c * m k + d := by
      have : 1 < c * m k := by nlinarith
      omega
    exact div_pos (Nat.cast_pos.mpr (hf_pos _ hc_gt)) (Nat.cast_pos.mpr (hf_pos _ ha_gt))
  have hwithin : Filter.Tendsto
      (fun k ↦ (f (c * m k + d) : ℝ) / (f (a * m k + b) : ℝ))
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrec_tend hev_pos
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hwithin

/-- For all `a, b, c, d : ℕ` with `0 < a`, `0 < c`, and `a * d ≠ b * c`:
(i) there exists a strictly increasing sequence `(n k)` of positive integers such that
`ω(a * n k + b) / ω(c * n k + d) → 0` and `Ω(a * n k + b) / Ω(c * n k + d) → 0`;
(ii) `liminf_{k → ∞} ω(a * k + b) / ω(c * k + d) = 0` and
`liminf_{k → ∞} Ω(a * k + b) / Ω(c * k + d) = 0` in `EReal`;
(iii) `limsup_{k → ∞} ω(a * k + b) / ω(c * k + d) = ⊤` and
`limsup_{k → ∞} Ω(a * k + b) / Ω(c * k + d) = ⊤` in `EReal`. -/
theorem omega_Omega_div_small_exp
    (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c) :
    (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 1 ≤ n k) ∧
      Filter.Tendsto
        (fun k ↦ (ω (a * n k + b) : ℝ) / (ω (c * n k + d) : ℝ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k ↦ (Ω (a * n k + b) : ℝ) / (Ω (c * n k + d) : ℝ))
        Filter.atTop (nhds 0)) ∧
    (Filter.liminf
        (fun k : ℕ ↦ (((ω (a * k + b) : ℝ) / (ω (c * k + d) : ℝ) : ℝ) : EReal))
        Filter.atTop = 0 ∧
      Filter.liminf
        (fun k : ℕ ↦ (((Ω (a * k + b) : ℝ) / (Ω (c * k + d) : ℝ) : ℝ) : EReal))
        Filter.atTop = 0) ∧
    (Filter.limsup
        (fun k : ℕ ↦ (((ω (a * k + b) : ℝ) / (ω (c * k + d) : ℝ) : ℝ) : EReal))
        Filter.atTop = ⊤ ∧
      Filter.limsup
        (fun k : ℕ ↦ (((Ω (a * k + b) : ℝ) / (Ω (c * k + d) : ℝ) : ℝ) : EReal))
        Filter.atTop = ⊤) := by
  obtain ⟨hω_tend, hΩ_tend⟩ := tendsto_omega_Omega_div_apDivisorZeroSeq a b c d ha hc hne
  have hne' : c * b ≠ d * a := fun h ↦ hne (by linarith)
  obtain ⟨hω_rec, hΩ_rec⟩ := tendsto_omega_Omega_div_apDivisorZeroSeq c d a b hc ha hne'
  let m : ℕ → ℕ := apDivisorZeroSeq c d a b hc ha hne'
  have hm_mono : StrictMono m := apDivisorZeroSeq_strictMono c d a b hc ha hne'
  have hm_pos : ∀ k, 1 ≤ m k := apDivisorZeroSeq_pos c d a b hc ha hne'
  have hω_top : Filter.Tendsto
      (fun k ↦ (ω (a * m k + b) : ℝ) / (ω (c * m k + d) : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_div_atTop_of_subseq_tendsto_zero ha hc hm_mono hm_pos
      (fun _ hn ↦ cardDistinctFactors_pos.mpr hn) hω_rec
  have hΩ_top : Filter.Tendsto
      (fun k ↦ (Ω (a * m k + b) : ℝ) / (Ω (c * m k + d) : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_div_atTop_of_subseq_tendsto_zero ha hc hm_mono hm_pos
      (fun _ hn ↦ cardFactors_pos_iff_one_lt.mpr hn) hΩ_rec
  refine ⟨⟨apDivisorZeroSeq a b c d ha hc hne,
      apDivisorZeroSeq_strictMono a b c d ha hc hne,
      apDivisorZeroSeq_pos a b c d ha hc hne, hω_tend, hΩ_tend⟩,
    ⟨liminf_coe_eq_zero_of_subseq (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (apDivisorZeroSeq_strictMono a b c d ha hc hne) hω_tend,
      liminf_coe_eq_zero_of_subseq (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (apDivisorZeroSeq_strictMono a b c d ha hc hne) hΩ_tend⟩,
    ⟨limsup_coe_eq_top_of_subseq hm_mono hω_top,
      limsup_coe_eq_top_of_subseq hm_mono hΩ_top⟩⟩

end Papers.arxiv_2110_00237
