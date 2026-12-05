module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Winterhof, Zibi Xiao, "Binary
   Sequences Derived From Differences of Consecutive Primitive Roots", arXiv:2105.08003,
   https://arxiv.org/abs/2105.08003, DOI: https://doi.org/10.1109/tit.2021.3088143. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2105_08003.Defs
public import Papers.arxiv_2105_08003.PatternLowerBound
public import Papers.arxiv_2105_08003.SignPatterns
public import Papers.arxiv_2105_08003.TotientAsymptotics
import Papers.arxiv_2105_08003.HeuristicTables
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balance and Pattern Distribution of Primitive-Root Difference Sequences

This module proves Theorems 1 and 2, their specializations to large, small, and typical
values of `φ(p - 1)` (Remarks 1–3 and the §2.2 remark), the balanced consecutive-root sequence
`(t_n)`, and the §4 undesirable-density imbalance corollary. All proofs hold under standard Lean
axioms.

## Main declarations

* Binomial identity: `card_filter_weight_eq_choose`, `sum_choose_patternProb_eq_one`,
  `sum_patternProb_eq_one`.
* Theorems 1–2: `eventually_abs_patternCount_sub_le`, `patternCount_isLittleO`,
  `tendsto_patternCount_div_sub`, `exists_patternCount_eq_add_isLittleO`,
  `symbolCount_one_isLittleO`, `symbolCount_zero_isLittleO`, `tendsto_symbolCount_one_div_sub`,
  `tendsto_symbolCount_zero_div_sub`, `exists_symbolCount_eq_add_isLittleO`.
* Filter transfers, Remarks 1–3 & §4: `tendsto_patternCount_div_of_tendsto_density`,
  `primRootDensity_bounds_of_fermat_prime`, `primRootDensity_bounds_of_safe_prime`,
  `tendsto_primRootDensity_fermat_or_safe`, `tendsto_counts_fermat_or_safe`,
  `primRootConsecSeq`, `consecSymbolCount`, `tendsto_consecSymbolCount_one_div_of_large`,
  `exists_strictMono_primes_small_density_balanced`, `tendsto_typical_symbolCount_and_patternCount`,
  `eventually_undesirable_density_counts`.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §2.1 (``,
  lines 105–201, ``), §2.2 (``, lines 203–252), and §4 (line 400).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08003

open scoped Papers.arxiv_2105_08003

private lemma eventually_primes_ge (N : ℕ) :
    ∀ᶠ p : Nat.Primes in Filter.atTop, N ≤ (p : ℕ) := by
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes N
  exact Filter.eventually_atTop.mpr ⟨⟨p₀, hp₀_prime⟩, fun p hp ↦ hp₀_ge.trans hp⟩

private lemma eventually_primes_of_nat {P : ℕ → Prop}
    (h : ∀ᶠ p : ℕ in Filter.atTop, p.Prime → P p) :
    ∀ᶠ p : Nat.Primes in Filter.atTop, P (p : ℕ) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes N
  exact Filter.eventually_atTop.mpr ⟨⟨p₀, hp₀_prime⟩, fun p hp ↦ hN _ (hp₀_ge.trans hp) p.2⟩

private lemma tendsto_const_div_add_one_nat (c : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ c / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  refine Filter.eventually_atTop.mpr ⟨⌈|c| / ε⌉₊, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hceil : |c| / ε < ((k + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hk)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk_pos]
  exact (div_lt_iff₀ hk_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hceil])

/-! ### 1. Binomial partition and probability sum identity -/

/-- The number of binary patterns `a : Fin ℓ → ZMod 2` of Hamming weight `w` equals
`Nat.choose ℓ w`. -/
theorem card_filter_weight_eq_choose (ℓ w : ℕ) :
    (Finset.univ.filter (fun a : Fin ℓ → ZMod 2 ↦
      (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card = w)).card = Nat.choose ℓ w := by
  classical
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have hbij :
      (Finset.univ.filter (fun a : Fin ℓ → ZMod 2 ↦
        (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card = w)).card =
        ((Finset.univ : Finset (Fin ℓ)).powersetCard w).card := by
    refine Finset.card_bij (fun a _ ↦ Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1))
      (fun _ ha ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp ha).2⟩)
      (fun a₁ _ a₂ _ heq ↦ funext fun i ↦ by
        have hiff : a₁ i = 1 ↔ a₂ i = 1 := by
          simpa [Finset.mem_filter] using congrArg (fun S : Finset (Fin ℓ) ↦ i ∈ S) heq
        rcases h01 (a₁ i) with h1 | h1 <;> rcases h01 (a₂ i) with h2 | h2 <;> simp_all)
      (fun S hS ↦ by
        rw [Finset.mem_powersetCard] at hS
        have hfilt : Finset.univ.filter
            (fun i : Fin ℓ ↦ (if i ∈ S then (1 : ZMod 2) else 0) = 1) = S := by
          ext i; simp [hne]
        exact ⟨fun i ↦ if i ∈ S then 1 else 0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfilt]; exact hS.2⟩, hfilt⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Binomial probability sum identity over weights `0 ≤ w ≤ ℓ`. -/
theorem sum_choose_patternProb_eq_one (ℓ : ℕ) {η : ℝ} (hη : η ≠ 2) :
    ∑ w ∈ Finset.range (ℓ + 1),
      (Nat.choose ℓ w : ℝ) * (1 / (2 - η)) ^ w * ((1 - η) / (2 - η)) ^ (ℓ - w) = 1 := by
  have h2η : 2 - η ≠ 0 := sub_ne_zero.mpr hη.symm
  have hsum : (1 / (2 - η) + (1 - η) / (2 - η)) ^ ℓ = 1 := by
    rw [← add_div, show 1 + (1 - η) = 2 - η by ring, div_self h2η, one_pow]
  rw [add_pow] at hsum; exact (Finset.sum_congr rfl fun w _ ↦ by ring).trans hsum

/-- The pattern-probability weights over all `2^ℓ` binary patterns `a : Fin ℓ → ZMod 2` sum to
`1` whenever `η ≠ 2`. -/
theorem sum_patternProb_eq_one (ℓ : ℕ) {η : ℝ} (hη : η ≠ 2) :
    ∑ a : Fin ℓ → ZMod 2,
      (1 / (2 - η)) ^ (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
        ((1 - η) / (2 - η)) ^
          (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card) = 1 := by
  let wt : (Fin ℓ → ZMod 2) → ℕ := fun a ↦ (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card
  have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin ℓ → ZMod 2)), wt a ∈ Finset.range (ℓ + 1) := by
    intro a _; rw [Finset.mem_range]
    have hle : wt a ≤ ℓ := by
      simpa [wt, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin ℓ)) _
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ w ∈ Finset.range (ℓ + 1),
      (∑ a ∈ Finset.univ.filter (fun a : Fin ℓ → ZMod 2 ↦ wt a = w),
        (1 / (2 - η)) ^ wt a * ((1 - η) / (2 - η)) ^ (ℓ - wt a)) =
        (Nat.choose ℓ w : ℝ) * (1 / (2 - η)) ^ w * ((1 - η) / (2 - η)) ^ (ℓ - w) := fun w _ ↦ by
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2], Finset.sum_const,
      card_filter_weight_eq_choose ℓ w, nsmul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl hterm]; exact sum_choose_patternProb_eq_one ℓ hη

/-! ### 2. Theorem 2: Pattern distribution -/

/-- Asymptotic error bound for `patternCount (p : ℕ) a` (`1 ≤ ℓ`): for any `ε > 0`, eventually
`|N_ℓ(a) - (1 / (2 - η))^w ((1 - η) / (2 - η))^(ℓ - w) * T| ≤ ε * T`. -/
theorem eventually_abs_patternCount_sub_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2) :
    ∀ ε > (0 : ℝ), ∀ᶠ p : Nat.Primes in Filter.atTop,
      |(patternCount (p : ℕ) a : ℝ) -
          (1 / (2 - primRootDensity (p : ℕ))) ^
              (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
            ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ))) ^
              (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card) *
            (primRootPeriod (p : ℕ) : ℝ)| ≤
        ε * (primRootPeriod (p : ℕ) : ℝ) := by
  intro ε hε
  set δ : ℝ := ε / (2 : ℝ) ^ (ℓ + 1)
  have hδ : 0 < δ := by positivity
  have hall : ∀ᶠ p : Nat.Primes in Filter.atTop, ∀ b : Fin ℓ → ZMod 2,
      (((1 / (2 - primRootDensity (p : ℕ))) ^
            (Finset.univ.filter (fun i : Fin ℓ ↦ b i = 1)).card *
          ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ))) ^
            (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ b i = 1)).card) - δ) *
        (primRootPeriod (p : ℕ) : ℝ)) ≤ (patternCount (p : ℕ) b : ℝ) :=
    Filter.eventually_all.mpr fun b ↦ eventually_patternCount_ge hℓ b δ hδ
  filter_upwards [hall, eventually_primes_ge 3] with p hp hp3
  let main : (Fin ℓ → ZMod 2) → ℝ := fun b ↦
    (1 / (2 - primRootDensity (p : ℕ))) ^
        (Finset.univ.filter (fun i : Fin ℓ ↦ b i = 1)).card *
      ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ))) ^
        (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ b i = 1)).card)
  set T : ℝ := (primRootPeriod (p : ℕ) : ℝ)
  have hT_nonneg : 0 ≤ T := Nat.cast_nonneg _
  have ha := hp a
  have hδT : δ * T ≤ ε * T :=
    mul_le_mul_of_nonneg_right (div_le_self hε.le (one_le_pow₀ (by norm_num))) hT_nonneg
  have hsum_count :
      (patternCount (p : ℕ) a : ℝ) +
        ∑ b ∈ Finset.univ.erase a, (patternCount (p : ℕ) b : ℝ) ≤ T := by
    have hsum_real :
        (∑ b : Fin ℓ → ZMod 2, (patternCount (p : ℕ) b : ℝ)) ≤ (primRootPeriod (p : ℕ) : ℝ) := by
      exact_mod_cast (sum_patternCount (p : ℕ) ℓ ▸
        (by omega : primRootPeriod (p : ℕ) + 1 - ℓ ≤ primRootPeriod (p : ℕ)))
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsum_real
  have hsum_main : main a + ∑ b ∈ Finset.univ.erase a, main b = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    exact sum_patternProb_eq_one ℓ (by linarith [primRootDensity_lt_half hp3])
  have hsum_lhs : (1 - main a) * T - ((Finset.univ.erase a).card : ℝ) * δ * T ≤
      ∑ b ∈ Finset.univ.erase a, (patternCount (p : ℕ) b : ℝ) := by
    have h1 : ∑ b ∈ Finset.univ.erase a, (main b - δ) * T ≤
        ∑ b ∈ Finset.univ.erase a, (patternCount (p : ℕ) b : ℝ) :=
      Finset.sum_le_sum fun b _ ↦ hp b
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      nsmul_eq_mul] at h1
    rw [show ∑ b ∈ Finset.univ.erase a, main b = 1 - main a by linarith] at h1
    linarith
  have hcard_δ : ((Finset.univ.erase a).card : ℝ) * δ ≤ ε := by
    have h1 : ((Finset.univ.erase a).card : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      exact_mod_cast Finset.card_erase_le.trans_eq
        (by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin])
    have h3 : (2 : ℝ) ^ ℓ * δ = ε / 2 := by dsimp [δ]; rw [pow_succ]; field_simp
    linarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  have hmul := mul_le_mul_of_nonneg_right hcard_δ hT_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 2 (`isLittleO` form)**: `patternCount (p : ℕ) a` equals the predicted main term
plus `o(primRootPeriod p)` as `p → ∞`. -/
theorem patternCount_isLittleO {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2) :
    (fun p : Nat.Primes ↦ (patternCount (p : ℕ) a : ℝ) -
        (1 / (2 - primRootDensity (p : ℕ))) ^
            (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
          ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ))) ^
            (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card) *
          (primRootPeriod (p : ℕ) : ℝ)) =o[Filter.atTop]
      (fun p : Nat.Primes ↦ (primRootPeriod (p : ℕ) : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [eventually_abs_patternCount_sub_le hℓ a c hc] with p hp
  have hnn : (0 : ℝ) ≤ (primRootPeriod (p : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]; exact hp

/-- **Theorem 2 (`Tendsto` ratio form)**: the normalized pattern frequency `N_ℓ(a) / T` minus
its density main term converges to `0` as `p → ∞`. -/
theorem tendsto_patternCount_div_sub {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2) :
    Filter.Tendsto
      (fun p : Nat.Primes ↦
        (patternCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ) -
          (1 / (2 - primRootDensity (p : ℕ))) ^
              (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
            ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ))) ^
              (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_abs_patternCount_sub_le hℓ a (ε / 2) (by positivity),
    eventually_primes_ge 5] with p hp hp5
  have hT_pos : (0 : ℝ) < (primRootPeriod (p : ℕ) : ℝ) := by
    exact_mod_cast primRootPeriod_pos_of_five_le hp5
  set main : ℝ := (1 / (2 - primRootDensity (p : ℕ))) ^
      (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
    ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ))) ^
      (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card)
  have hdiv_eq : (patternCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ) - main =
      ((patternCount (p : ℕ) a : ℝ) - main * (primRootPeriod (p : ℕ) : ℝ)) /
        (primRootPeriod (p : ℕ) : ℝ) := by field_simp [hT_pos.ne']
  rw [Real.dist_eq, sub_zero, hdiv_eq, abs_div, abs_of_pos hT_pos]
  linarith [(div_le_iff₀ hT_pos).mpr hp]

/-- **Theorem 2 (`(main + o(1)) * T` form)**: there exists `r = o(1)` such that eventually
`N_ℓ(a) = ((1 / (2 - η))^w ((1 - η) / (2 - η))^(ℓ - w) + r p) * T`. -/
theorem exists_patternCount_eq_add_isLittleO {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2) :
    ∃ r : Nat.Primes → ℝ,
      r =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ p : Nat.Primes in Filter.atTop,
        (patternCount (p : ℕ) a : ℝ) =
          ((1 / (2 - primRootDensity (p : ℕ))) ^
              (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
            ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ))) ^
              (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card) + r p) *
            (primRootPeriod (p : ℕ) : ℝ) := by
  let r : Nat.Primes → ℝ := fun p ↦
    (patternCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ) -
      (1 / (2 - primRootDensity (p : ℕ))) ^
          (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
        ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ))) ^
          (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card)
  refine ⟨r, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_patternCount_div_sub hℓ a)) c hc] with p hp
    rw [Real.norm_eq_abs, norm_one, mul_one]; simpa [r, Real.dist_eq] using hp.le
  · filter_upwards [eventually_primes_ge 5] with p hp5
    have hT_pos : (0 : ℝ) < (primRootPeriod (p : ℕ) : ℝ) := by
      exact_mod_cast primRootPeriod_pos_of_five_le hp5
    dsimp [r]; field_simp [hT_pos.ne']; ring

/-! ### 3. Theorem 1: Balance of `1`s and `0`s -/

private lemma card_filter_singleton_one :
    (Finset.univ.filter (fun i : Fin 1 ↦ (![1] : Fin 1 → ZMod 2) i = 1)).card = 1 := by decide

private lemma card_filter_singleton_zero :
    (Finset.univ.filter (fun i : Fin 1 ↦ (![0] : Fin 1 → ZMod 2) i = 1)).card = 0 := by decide

/-- **Theorem 1 (`isLittleO` form for `1`s)**: `symbolCount (p : ℕ) 1` equals
`(1 / (2 - η)) * T + o(T)`. -/
theorem symbolCount_one_isLittleO :
    (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) 1 : ℝ) -
        (1 / (2 - primRootDensity (p : ℕ))) * (primRootPeriod (p : ℕ) : ℝ)) =o[Filter.atTop]
      (fun p : Nat.Primes ↦ (primRootPeriod (p : ℕ) : ℝ)) := by
  simpa [patternCount_singleton, card_filter_singleton_one] using
    patternCount_isLittleO (by omega : 1 ≤ 1) (![1] : Fin 1 → ZMod 2)

/-- **Theorem 1 (`isLittleO` form for `0`s)**: `symbolCount (p : ℕ) 0` equals
`((1 - η) / (2 - η)) * T + o(T)`. -/
theorem symbolCount_zero_isLittleO :
    (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) 0 : ℝ) -
        ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ))) *
          (primRootPeriod (p : ℕ) : ℝ)) =o[Filter.atTop]
      (fun p : Nat.Primes ↦ (primRootPeriod (p : ℕ) : ℝ)) := by
  simpa [patternCount_singleton, card_filter_singleton_zero] using
    patternCount_isLittleO (by omega : 1 ≤ 1) (![0] : Fin 1 → ZMod 2)

/-- **Theorem 1 (`Tendsto` ratio form for `1`s)**: `N(1) / T - 1 / (2 - η) → 0`. -/
theorem tendsto_symbolCount_one_div_sub :
    Filter.Tendsto
      (fun p : Nat.Primes ↦
        (symbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ) -
          1 / (2 - primRootDensity (p : ℕ)))
      Filter.atTop (nhds 0) := by
  simpa [patternCount_singleton, card_filter_singleton_one] using
    tendsto_patternCount_div_sub (by omega : 1 ≤ 1) (![1] : Fin 1 → ZMod 2)

/-- **Theorem 1 (`Tendsto` ratio form for `0`s)**: `N(0) / T - (1 - η) / (2 - η) → 0`. -/
theorem tendsto_symbolCount_zero_div_sub :
    Filter.Tendsto
      (fun p : Nat.Primes ↦
        (symbolCount (p : ℕ) 0 : ℝ) / (primRootPeriod (p : ℕ) : ℝ) -
          (1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ)))
      Filter.atTop (nhds 0) := by
  simpa [patternCount_singleton, card_filter_singleton_zero] using
    tendsto_patternCount_div_sub (by omega : 1 ≤ 1) (![0] : Fin 1 → ZMod 2)

/-- **Theorem 1 (`(main + o(1)) * T` form)**: simultaneous asymptotic formulas for `N(1)` and
`N(0)` along `Nat.Primes`. -/
theorem exists_symbolCount_eq_add_isLittleO :
    ∃ r₁ r₀ : Nat.Primes → ℝ,
      r₁ =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
      r₀ =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ p : Nat.Primes in Filter.atTop,
        (symbolCount (p : ℕ) 1 : ℝ) =
          (1 / (2 - primRootDensity (p : ℕ)) + r₁ p) * (primRootPeriod (p : ℕ) : ℝ) ∧
        (symbolCount (p : ℕ) 0 : ℝ) =
          ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ)) + r₀ p) *
            (primRootPeriod (p : ℕ) : ℝ) := by
  obtain ⟨r₁, hr₁o, hr₁eq⟩ :=
    exists_patternCount_eq_add_isLittleO (by omega : 1 ≤ 1) (![1] : Fin 1 → ZMod 2)
  obtain ⟨r₀, hr₀o, hr₀eq⟩ :=
    exists_patternCount_eq_add_isLittleO (by omega : 1 ≤ 1) (![0] : Fin 1 → ZMod 2)
  refine ⟨r₁, r₀, hr₁o, hr₀o, ?_⟩
  filter_upwards [hr₁eq, hr₀eq] with p hp1 hp0
  simp only [patternCount_singleton, card_filter_singleton_one, card_filter_singleton_zero,
    Nat.sub_self, Nat.sub_zero, pow_one, pow_zero, mul_one, one_mul] at hp1 hp0
  exact ⟨hp1, hp0⟩

/-! ### 4. Filter transfer lemmas and Remarks 1–3 -/

/-- General filter transfer for patterns: along any filter `F ≤ Filter.atTop` on which
`primRootDensity (p : ℕ) → L` with `L < 2`, `N_ℓ(a) / T` converges to
`(1 / (2 - L)) ^ w * ((1 - L) / (2 - L)) ^ (ℓ - w)`. -/
theorem tendsto_patternCount_div_of_tendsto_density {F : Filter Nat.Primes}
    (hF : F ≤ Filter.atTop) {L : ℝ} (hL : L < 2)
    (hη : Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ)) F (nhds L))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2) :
    Filter.Tendsto
      (fun p : Nat.Primes ↦ (patternCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
      F
      (nhds ((1 / (2 - L)) ^ (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
        ((1 - L) / (2 - L)) ^
          (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card))) := by
  have h2L : 2 - L ≠ 0 := by linarith
  have h_den := (tendsto_const_nhds (x := (2 : ℝ))).sub hη
  have h_one := (tendsto_const_nhds (x := (1 : ℝ))).div h_den h2L
  have h_zero := ((tendsto_const_nhds (x := (1 : ℝ))).sub hη).div h_den h2L
  set w := (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card
  have h_add := ((tendsto_patternCount_div_sub hℓ a).mono_left hF).add
    ((h_one.pow w).mul (h_zero.pow (ℓ - w)))
  rw [zero_add] at h_add; simpa only [w, Pi.div_apply, sub_add_cancel] using h_add

/-- General filter transfer for `1`s: along `F ≤ Filter.atTop` with `primRootDensity → L < 2`,
`N(1) / T → 1 / (2 - L)`. -/
theorem tendsto_symbolCount_one_div_of_tendsto_density {F : Filter Nat.Primes}
    (hF : F ≤ Filter.atTop) {L : ℝ} (hL : L < 2)
    (hη : Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ)) F (nhds L)) :
    Filter.Tendsto
      (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
      F (nhds (1 / (2 - L))) := by
  simpa [patternCount_singleton, card_filter_singleton_one] using
    tendsto_patternCount_div_of_tendsto_density hF hL hη (by omega : 1 ≤ 1)
      (![1] : Fin 1 → ZMod 2)

/-- General filter transfer for `0`s: along `F ≤ Filter.atTop` with `primRootDensity → L < 2`,
`N(0) / T → (1 - L) / (2 - L)`. -/
theorem tendsto_symbolCount_zero_div_of_tendsto_density {F : Filter Nat.Primes}
    (hF : F ≤ Filter.atTop) {L : ℝ} (hL : L < 2)
    (hη : Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ)) F (nhds L)) :
    Filter.Tendsto
      (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) 0 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
      F (nhds ((1 - L) / (2 - L))) := by
  simpa [patternCount_singleton, card_filter_singleton_zero] using
    tendsto_patternCount_div_of_tendsto_density hF hL hη (by omega : 1 ≤ 1)
      (![0] : Fin 1 → ZMod 2)

/-! #### Remark 1: Large `φ(p - 1)`, Fermat and safe primes, and `(t_n)` -/

/-- For large `φ(p - 1)` (`primRootDensity → 1 / 2`), `N(1) / T → 2 / 3`. -/
theorem tendsto_symbolCount_one_div_of_large {F : Filter Nat.Primes}
    (hF : F ≤ Filter.atTop)
    (hη : Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ)) F (nhds (1 / 2))) :
    Filter.Tendsto
      (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
      F (nhds (2 / 3)) := by
  have h := tendsto_symbolCount_one_div_of_tendsto_density hF (by norm_num) hη
  norm_num at h; exact h

/-- For large `φ(p - 1)` (`primRootDensity → 1 / 2`), `N(0) / T → 1 / 3`. -/
theorem tendsto_symbolCount_zero_div_of_large {F : Filter Nat.Primes}
    (hF : F ≤ Filter.atTop)
    (hη : Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ)) F (nhds (1 / 2))) :
    Filter.Tendsto
      (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) 0 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
      F (nhds (1 / 3)) := by
  have h := tendsto_symbolCount_zero_div_of_tendsto_density hF (by norm_num) hη
  norm_num at h; exact h

/-- For large `φ(p - 1)` (`primRootDensity → 1 / 2`), `N_ℓ(a) / T` converges to
`(2 / 3) ^ w * (1 / 3) ^ (ℓ - w)`. -/
theorem tendsto_patternCount_div_of_large {F : Filter Nat.Primes}
    (hF : F ≤ Filter.atTop)
    (hη : Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ)) F (nhds (1 / 2)))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2) :
    Filter.Tendsto
      (fun p : Nat.Primes ↦ (patternCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
      F
      (nhds ((2 / 3 : ℝ) ^ (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
        (1 / 3 : ℝ) ^ (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card))) := by
  have h := tendsto_patternCount_div_of_tendsto_density hF (by norm_num) hη hℓ a
  norm_num at h; exact h

/-- Deterministic primitive-root density bounds for any Fermat prime `p = 2^s + 1` (`s ≥ 1`). -/
theorem primRootDensity_bounds_of_fermat_prime {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (hp : p = 2 ^ s + 1) :
    1 / 2 - 2 / (p : ℝ) ≤ primRootDensity p ∧ primRootDensity p < 1 / 2 := by
  have hp3 : 3 ≤ p := by have : 2 ≤ 2 ^ s := Nat.le_self_pow (by omega) 2; omega
  have htot := (totient_sub_one_eq_div_two_iff hp3).mpr ⟨s, hs, hp⟩
  have h2tot : 2 * Nat.totient (p - 1) = p - 1 := by
    obtain ⟨m, rfl⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega); omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have htotR : 2 * (Nat.totient (p - 1) : ℝ) = (p : ℝ) - 1 := by
    have h1 : (2 * Nat.totient (p - 1) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h2tot
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
  have hdens : primRootDensity p = 1 / 2 - 1 / (2 * (p : ℝ)) := by
    rw [primRootDensity_def]; field_simp [hp_pos.ne']; linarith
  have hle : 1 / (2 * (p : ℝ)) ≤ 2 / (p : ℝ) :=
    (div_le_div_iff₀ (by positivity) hp_pos).mpr (by linarith)
  rw [hdens]; exact ⟨by linarith, by linarith [show 0 < 1 / (2 * (p : ℝ)) by positivity]⟩

/-- Deterministic primitive-root density bounds for any safe prime `p ≥ 7`. -/
theorem primRootDensity_bounds_of_safe_prime {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hq : ((p - 1) / 2).Prime) :
    1 / 2 - 2 / (p : ℝ) ≤ primRootDensity p ∧ primRootDensity p < 1 / 2 := by
  have htot := totient_sub_one_eq_of_safe_prime hp7 hq
  have h2tot : 2 * Nat.totient (p - 1) = p - 3 := by
    obtain ⟨m, rfl⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega); omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have htotR : 2 * (Nat.totient (p - 1) : ℝ) = (p : ℝ) - 3 := by
    have h1 : (2 * Nat.totient (p - 1) : ℝ) = ((p - 3 : ℕ) : ℝ) := by exact_mod_cast h2tot
    rwa [Nat.cast_sub (by omega)] at h1
  have hdens : primRootDensity p = 1 / 2 - 3 / (2 * (p : ℝ)) := by
    rw [primRootDensity_def]; field_simp [hp_pos.ne']; linarith
  have hle : 3 / (2 * (p : ℝ)) ≤ 2 / (p : ℝ) :=
    (div_le_div_iff₀ (by positivity) hp_pos).mpr (by linarith)
  rw [hdens]; exact ⟨by linarith, by linarith [show 0 < 3 / (2 * (p : ℝ)) by positivity]⟩

/-- Along the filter `Filter.atTop ⊓ Filter.principal S` of Fermat or safe primes,
`primRootDensity (p : ℕ)` converges to `1 / 2`. -/
theorem tendsto_primRootDensity_fermat_or_safe :
    Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ))
      (Filter.atTop ⊓ Filter.principal {p : Nat.Primes |
        (∃ s ≥ 1, (p : ℕ) = 2 ^ s + 1) ∨ (((p : ℕ) - 1) / 2).Prime})
      (nhds (1 / 2)) := by
  let S : Set Nat.Primes :=
    {p : Nat.Primes | (∃ s ≥ 1, (p : ℕ) = 2 ^ s + 1) ∨ (((p : ℕ) - 1) / 2).Prime}
  let F : Filter Nat.Primes := Filter.atTop ⊓ Filter.principal S
  have hF_top : F ≤ Filter.atTop := inf_le_left
  have h_mem : ∀ᶠ p : Nat.Primes in F, p ∈ S :=
    Filter.mem_inf_of_right (Filter.mem_principal_self S)
  have h_ge7 : ∀ᶠ p : Nat.Primes in F, 7 ≤ (p : ℕ) := (eventually_primes_ge 7).filter_mono hF_top
  have h_low : ∀ᶠ p : Nat.Primes in F, 1 / 2 - 2 / ((p : ℕ) : ℝ) ≤ primRootDensity (p : ℕ) := by
    filter_upwards [h_mem, h_ge7] with p hpS hp7
    rcases hpS with ⟨s, hs, hpf⟩ | hqs
    · exact (primRootDensity_bounds_of_fermat_prime hs hpf).1
    · exact (primRootDensity_bounds_of_safe_prime hp7 hqs).1
  have h_high : ∀ᶠ p : Nat.Primes in F, primRootDensity (p : ℕ) ≤ 1 / 2 := by
    filter_upwards [h_ge7] with p hp7
    exact (primRootDensity_lt_half (by omega : 3 ≤ (p : ℕ))).le
  have h_div : Filter.Tendsto (fun p : Nat.Primes ↦ 2 / ((p : ℕ) : ℝ)) F (nhds 0) := by
    have h_to_top : Filter.Tendsto (fun p : Nat.Primes ↦ (p : ℕ) - 1) F Filter.atTop :=
      Filter.tendsto_atTop.mpr fun B ↦ by
        filter_upwards [(eventually_primes_ge (B + 1)).filter_mono hF_top] with p hp; omega
    refine ((tendsto_const_div_add_one_nat 2).comp h_to_top).congr' ?_
    filter_upwards [h_ge7] with p hp7
    dsimp [Function.comp]; congr 1; exact_mod_cast (by omega : (p : ℕ) - 1 + 1 = (p : ℕ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h_div)
    tendsto_const_nhds h_low h_high

/-- Specialization of large-`φ(p - 1)` balance and pattern limits to the Fermat-or-safe-prime
filter `Filter.atTop ⊓ Filter.principal S`. -/
theorem tendsto_counts_fermat_or_safe {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2) :
    let F := Filter.atTop ⊓ Filter.principal {p : Nat.Primes |
      (∃ s ≥ 1, (p : ℕ) = 2 ^ s + 1) ∨ (((p : ℕ) - 1) / 2).Prime}
    Filter.Tendsto
        (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
        F (nhds (2 / 3)) ∧
      Filter.Tendsto
        (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) 0 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
        F (nhds (1 / 3)) ∧
      Filter.Tendsto
        (fun p : Nat.Primes ↦ (patternCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
        F (nhds ((2 / 3 : ℝ) ^ (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
          (1 / 3 : ℝ) ^ (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card))) :=
  ⟨tendsto_symbolCount_one_div_of_large inf_le_left tendsto_primRootDensity_fermat_or_safe,
   tendsto_symbolCount_zero_div_of_large inf_le_left tendsto_primRootDensity_fermat_or_safe,
   tendsto_patternCount_div_of_large inf_le_left tendsto_primRootDensity_fermat_or_safe hℓ a⟩

/-- The `T`-periodic binary sequence `(t_n)` over `ZMod 2` taking value `1` on the first period
whenever consecutive primitive roots satisfy `g_{n+2} = g_{n+1} + 1` and `0` otherwise. -/
noncomputable def primRootConsecSeq (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod 2 :=
  if hT : 0 < primRootPeriod p then
    let m := n % primRootPeriod p
    have hm : m < primRootPeriod p := Nat.mod_lt n hT
    have hm0 : m < Nat.totient (p - 1) := by rw [primRootPeriod_def] at hm; omega
    have hm1 : m + 1 < Nat.totient (p - 1) := by rw [primRootPeriod_def] at hm; omega
    if orderedPrimRoot p ⟨m + 1, hm1⟩ = orderedPrimRoot p ⟨m, hm0⟩ + 1 then 1 else 0
  else 0

theorem primRootConsecSeq_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    primRootConsecSeq p n =
      if hT : 0 < primRootPeriod p then
        let m := n % primRootPeriod p
        have hm : m < primRootPeriod p := Nat.mod_lt n hT
        have hm0 : m < Nat.totient (p - 1) := by rw [primRootPeriod_def] at hm; omega
        have hm1 : m + 1 < Nat.totient (p - 1) := by rw [primRootPeriod_def] at hm; omega
        if orderedPrimRoot p ⟨m + 1, hm1⟩ = orderedPrimRoot p ⟨m, hm0⟩ + 1 then 1 else 0
      else 0 := by rfl

/-- `primRootConsecSeq p` is periodic with period `primRootPeriod p`. -/
theorem primRootConsecSeq_periodic (p : ℕ) [Fact p.Prime] :
    Function.Periodic (primRootConsecSeq p) (primRootPeriod p) := fun n ↦ by
  by_cases hT : 0 < primRootPeriod p
  · simp only [primRootConsecSeq_def, hT, ↓reduceDIte, Nat.add_mod_right]
  · rw [show primRootPeriod p = 0 by omega, add_zero]

@[simp]
theorem primRootConsecSeq_apply_of_lt {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : n < primRootPeriod p) :
    primRootConsecSeq p n =
      if orderedPrimRoot p ⟨n + 1, by rw [primRootPeriod_def] at hn; omega⟩ =
          orderedPrimRoot p ⟨n, by rw [primRootPeriod_def] at hn; omega⟩ + 1
      then 1 else 0 := by
  have hT : 0 < primRootPeriod p := by omega
  simp only [primRootConsecSeq_def, hT, ↓reduceDIte]
  have hmod : n % primRootPeriod p = n := Nat.mod_eq_of_lt hn
  have hf0 : ∀ h, (⟨n % primRootPeriod p, h⟩ : Fin (Nat.totient (p - 1))) =
      ⟨n, by rw [primRootPeriod_def] at hn; omega⟩ := fun _ ↦ Fin.ext hmod
  have hf1 : ∀ h, (⟨n % primRootPeriod p + 1, h⟩ : Fin (Nat.totient (p - 1))) =
      ⟨n + 1, by rw [primRootPeriod_def] at hn; omega⟩ := fun _ ↦
    Fin.ext (by dsimp only; rw [hmod])
  rw [hf0, hf1]

/-- Count `N_t(a)` of occurrences of `a ∈ ZMod 2` in one period of `primRootConsecSeq p`. -/
noncomputable def consecSymbolCount (p : ℕ) [Fact p.Prime] (a : ZMod 2) : ℕ :=
  ((Finset.range (primRootPeriod p)).filter (fun n ↦ primRootConsecSeq p n = a)).card

theorem consecSymbolCount_def (p : ℕ) [Fact p.Prime] (a : ZMod 2) :
    consecSymbolCount p a =
      ((Finset.range (primRootPeriod p)).filter (fun n ↦ primRootConsecSeq p n = a)).card := by
  rfl

/-- The counts of `0` and `1` in one period of `primRootConsecSeq p` sum to `primRootPeriod p`. -/
theorem consecSymbolCount_zero_add_consecSymbolCount_one (p : ℕ) [Fact p.Prime] :
    consecSymbolCount p 0 + consecSymbolCount p 1 = primRootPeriod p := by
  classical
  rw [consecSymbolCount_def, consecSymbolCount_def]
  set s₀ := (Finset.range (primRootPeriod p)).filter (fun n ↦ primRootConsecSeq p n = 0)
  set s₁ := (Finset.range (primRootPeriod p)).filter (fun n ↦ primRootConsecSeq p n = 1)
  have hdisj : Disjoint s₀ s₁ := Finset.disjoint_left.mpr fun n hn₀ hn₁ ↦ by
    rw [Finset.mem_filter] at hn₀ hn₁; exact absurd (hn₀.2.symm.trans hn₁.2) (by decide)
  have hunion : s₀ ∪ s₁ = Finset.range (primRootPeriod p) := by
    ext n; simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter, ← and_or_left]
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    simp [h01 (primRootConsecSeq p n)]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

/-- The count `N_t(1)` of `1`s in one period of `primRootConsecSeq p` equals `M(1, 1)`. -/
theorem consecSymbolCount_one_eq_signPatternCount (p : ℕ) [Fact p.Prime] :
    consecSymbolCount p 1 = signPatternCount p (![1, 1] : Fin 2 → ℤ) := by
  have heq : gapSignPattern 0 = (![1, 1] : Fin 2 → ℤ) := by funext i; fin_cases i <;> simp
  rw [← heq, signPatternCount_gapSignPattern 0, consecSymbolCount_def]
  congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hn ↦ ?_
  have hn1 : n + 1 < Nat.totient (p - 1) := by have := primRootPeriod_add_one p; omega
  have hmono : orderedPrimRoot p ⟨n, Nat.lt_of_succ_lt hn1⟩ < orderedPrimRoot p ⟨n + 1, hn1⟩ :=
    (orderedPrimRoot p).strictMono (Fin.mk_lt_mk.mpr (by omega))
  rw [primRootConsecSeq_apply_of_lt hn]
  constructor
  · intro hite; refine ⟨hn1, ?_⟩
    split_ifs at hite with heq'
    · omega
    · exact absurd hite (by decide)
  · rintro ⟨_, hsub⟩
    have heq' : orderedPrimRoot p ⟨n + 1, by rw [primRootPeriod_def] at hn; omega⟩ =
        orderedPrimRoot p ⟨n, by rw [primRootPeriod_def] at hn; omega⟩ + 1 := by omega
    simp [heq']

private lemma isLittleO_two_log_log :
    (fun p : Nat.Primes ↦ ((fun _ : ℕ ↦ (2 : ℕ)) (p : ℕ) : ℝ)) =o[Filter.atTop]
      (fun p : Nat.Primes ↦ Real.log (Real.log ((p : ℕ) : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [eventually_primes_ge (max (⌈Real.exp (Real.exp (2 / c))⌉₊ + 1) 16)] with p hp
  have hp_gt : Real.exp (Real.exp (2 / c)) < ((p : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_le ((le_max_left _ _).trans hp))
  have hll_gt : 2 / c < Real.log (Real.log ((p : ℕ) : ℝ)) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hp_gt; rw [Real.log_exp] at h1
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
    abs_of_pos (lt_trans (by positivity) hll_gt)]
  have h1 := (div_lt_iff₀ hc).mp hll_gt; norm_num at h1 ⊢; linarith

private lemma eventually_rpow_three_fourths_le_mul_period {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : Nat.Primes in Filter.atTop,
      ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ δ * (primRootPeriod (p : ℕ) : ℝ) := by
  obtain ⟨c, hc_pos, hc_ev⟩ := exists_primRootPeriod_ge_div_log_log
  filter_upwards [eventually_primes_of_nat hc_ev,
    eventually_primes_ge (max (⌈(8 / (c * δ)) ^ 8⌉₊ + 1) 16)] with p hp_tot hpK
  have hp16 : 16 ≤ (p : ℕ) := (le_max_right _ _).trans hpK
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by positivity
  have hlog_pos : 0 < Real.log ((p : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < (p : ℕ)))
  have hll_pos : 0 < Real.log (Real.log ((p : ℕ) : ℝ)) := by
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hle16 := Real.log_le_log (by norm_num) (by exact_mod_cast hp16 : (16 : ℝ) ≤ (p : ℕ))
    exact Real.log_pos (by linarith [Real.log_two_gt_d9])
  have hll_le : Real.log (Real.log ((p : ℕ) : ℝ)) ≤ 8 * ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 8) := by
    have hlog_eq := Real.log_rpow hp_pos ((1 : ℝ) / 8)
    linarith [Real.log_le_sub_one_of_pos hlog_pos,
      Real.log_le_sub_one_of_pos (by positivity : 0 < ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 8))]
  have hp18_ge : 8 / (c * δ) ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 8) := by
    have h8 : ((8 / (c * δ)) ^ 8) ^ ((1 : ℝ) / 8) = 8 / (c * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hle_p : (8 / (c * δ)) ^ 8 ≤ ((p : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le ((le_max_left _ _).trans hpK))
    exact h8.symm.trans_le (Real.rpow_le_rpow (by positivity) hle_p (by norm_num))
  have h1 : (8 : ℝ) * ((p : ℕ) : ℝ) ^ ((7 : ℝ) / 8) ≤ δ * (c * ((p : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hp18_ge
      (by positivity : 0 ≤ (c * δ) * ((p : ℕ) : ℝ) ^ ((7 : ℝ) / 8))
    rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hc_pos.ne' hδ.ne')] at hmul
    have hpow : ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 8) * ((p : ℕ) : ℝ) ^ ((7 : ℝ) / 8) = (p : ℕ) := by
      rw [← Real.rpow_add hp_pos, show (1 : ℝ) / 8 + 7 / 8 = 1 by norm_num, Real.rpow_one]
    calc (8 : ℝ) * ((p : ℕ) : ℝ) ^ ((7 : ℝ) / 8)
        ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 8) * ((c * δ) * ((p : ℕ) : ℝ) ^ ((7 : ℝ) / 8)) := hmul
      _ = (c * δ) * (((p : ℕ) : ℝ) ^ ((1 : ℝ) / 8) * ((p : ℕ) : ℝ) ^ ((7 : ℝ) / 8)) := by ring
      _ = δ * (c * ((p : ℕ) : ℝ)) := by rw [hpow]; ring
  have h2 : ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * Real.log (Real.log ((p : ℕ) : ℝ)) ≤
      δ * (c * ((p : ℕ) : ℝ)) :=
    ((mul_le_mul_of_nonneg_left hll_le (by positivity)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hp_pos]; norm_num)).trans h1
  have h3 : ((p : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤
      δ * (c * ((p : ℕ) : ℝ) / Real.log (Real.log ((p : ℕ) : ℝ))) := by
    rw [mul_div_assoc', le_div_iff₀ hll_pos]; exact h2
  exact h3.trans (mul_le_mul_of_nonneg_left hp_tot hδ.le)

/-- Unconditional asymptotic limit for `N_t(1) / T`: `consecSymbolCount p 1 / T - η(p) → 0`. -/
theorem tendsto_consecSymbolCount_one_div_sub :
    Filter.Tendsto
      (fun p : Nat.Primes ↦
        (consecSymbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ) -
          primRootDensity (p : ℕ))
      Filter.atTop (nhds 0) := by
  have hcz := eventually_abs_signPatternCount_sub_le_rpow (B := fun _ ↦ 2) isLittleO_two_log_log
    (δ := (1 : ℝ) / 4) (by norm_num)
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hcz, eventually_rpow_three_fourths_le_mul_period (by positivity : 0 < ε / 2),
    eventually_primes_ge 5, tendsto_primRootPeriod_atTop.eventually_gt_atTop
      (Nat.ceil (2 / ε) + 1)] with p hp_cz hrpow hp5 hpT
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.2.pos
  have hT_pos : (0 : ℝ) < (primRootPeriod (p : ℕ) : ℝ) := by
    exact_mod_cast primRootPeriod_pos_of_five_le hp5
  have hsign_err := hp_cz 2 (by omega) (by omega) (![1, 1] : Fin 2 → ℤ)
    (fun i ↦ by fin_cases i <;> simp)
  rw [show (Finset.univ.filter (fun i : Fin 2 ↦ (![1, 1] : Fin 2 → ℤ) i = 1)).card = 2 by decide,
    Nat.sub_self, pow_zero, mul_one, show (1 : ℝ) / 2 + 1 / 4 = 3 / 4 by norm_num] at hsign_err
  have hpη_eq : ((p : ℕ) : ℝ) * primRootDensity (p : ℕ) = (primRootPeriod (p : ℕ) : ℝ) + 1 := by
    rw [primRootDensity_def, mul_div_cancel₀ _ hp_pos.ne']
    exact_mod_cast (primRootPeriod_add_one (p : ℕ)).symm
  have hη_div_T : primRootDensity (p : ℕ) / (primRootPeriod (p : ℕ) : ℝ) < ε / 2 := by
    have hT_gt : 2 / ε < (primRootPeriod (p : ℕ) : ℝ) := (Nat.le_ceil _).trans_lt
      (by exact_mod_cast (by omega : ⌈2 / ε⌉₊ < primRootPeriod (p : ℕ)))
    have h1 : (1 / 2 : ℝ) / (primRootPeriod (p : ℕ) : ℝ) < ε / 4 :=
      (div_lt_iff₀ hT_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hT_gt])
    have hlt := div_lt_div_of_pos_right (primRootDensity_lt_half (p := (p : ℕ)) (by omega)) hT_pos
    exact hlt.trans (by linarith)
  have hdiff_id :
      (consecSymbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ) - primRootDensity (p : ℕ) =
        ((signPatternCount (p : ℕ) (![1, 1] : Fin 2 → ℤ) : ℝ) -
            ((p : ℕ) : ℝ) * primRootDensity (p : ℕ) ^ 2) / (primRootPeriod (p : ℕ) : ℝ) +
          primRootDensity (p : ℕ) / (primRootPeriod (p : ℕ) : ℝ) := by
    rw [consecSymbolCount_one_eq_signPatternCount,
      show ((p : ℕ) : ℝ) * primRootDensity (p : ℕ) ^ 2 =
        primRootDensity (p : ℕ) * (primRootPeriod (p : ℕ) : ℝ) + primRootDensity (p : ℕ) from by
        rw [sq, ← mul_assoc, hpη_eq]; ring]
    field_simp [hT_pos.ne']; ring
  rw [Real.dist_eq, sub_zero, hdiff_id]
  have hterm1 : |((signPatternCount (p : ℕ) (![1, 1] : Fin 2 → ℤ) : ℝ) -
      ((p : ℕ) : ℝ) * primRootDensity (p : ℕ) ^ 2) / (primRootPeriod (p : ℕ) : ℝ)| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos hT_pos, div_le_iff₀ hT_pos]; exact hsign_err.trans hrpow
  have hterm2 : |primRootDensity (p : ℕ) / (primRootPeriod (p : ℕ) : ℝ)| < ε / 2 := by
    rw [abs_of_pos (div_pos (primRootDensity_pos (p : ℕ)) hT_pos)]; exact hη_div_T
  linarith [abs_add_le
    (((signPatternCount (p : ℕ) (![1, 1] : Fin 2 → ℤ) : ℝ) -
        ((p : ℕ) : ℝ) * primRootDensity (p : ℕ) ^ 2) / (primRootPeriod (p : ℕ) : ℝ))
    (primRootDensity (p : ℕ) / (primRootPeriod (p : ℕ) : ℝ))]

/-- For large `φ(p - 1)` (`primRootDensity → 1 / 2`), the modified sequence `(t_n)` is essentially
balanced: `N_t(1) / T → 1 / 2` and `N_t(0) / T → 1 / 2`. -/
theorem tendsto_consecSymbolCount_one_div_of_large {F : Filter Nat.Primes}
    (hF : F ≤ Filter.atTop)
    (hη : Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ)) F (nhds (1 / 2))) :
    Filter.Tendsto
        (fun p : Nat.Primes ↦
          (consecSymbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
        F (nhds (1 / 2)) ∧
      Filter.Tendsto
        (fun p : Nat.Primes ↦
          (consecSymbolCount (p : ℕ) 0 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
        F (nhds (1 / 2)) := by
  have h1 : Filter.Tendsto
      (fun p : Nat.Primes ↦ (consecSymbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
      F (nhds (1 / 2)) := by
    have hadd := (tendsto_consecSymbolCount_one_div_sub.mono_left hF).add hη
    rw [zero_add] at hadd; simpa only [sub_add_cancel] using hadd
  refine ⟨h1, ?_⟩
  have h0_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  norm_num at h0_sub
  refine h0_sub.congr' ?_
  filter_upwards [(eventually_primes_ge 5).filter_mono hF] with p hp5
  have hT_pos : (0 : ℝ) < (primRootPeriod (p : ℕ) : ℝ) := by
    exact_mod_cast primRootPeriod_pos_of_five_le hp5
  have hsum : (consecSymbolCount (p : ℕ) 0 : ℝ) + (consecSymbolCount (p : ℕ) 1 : ℝ) =
      (primRootPeriod (p : ℕ) : ℝ) := by
    exact_mod_cast consecSymbolCount_zero_add_consecSymbolCount_one (p : ℕ)
  field_simp [hT_pos.ne']; linarith

/-! #### Remark 2: Small `φ(p - 1)` -/

/-- For small `φ(p - 1)` (`primRootDensity → 0`), both `N(1) / T` and `N(0) / T` converge to
`1 / 2`. -/
theorem tendsto_symbolCount_div_of_small {F : Filter Nat.Primes} (hF : F ≤ Filter.atTop)
    (hη : Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ)) F (nhds 0))
    (a : ZMod 2) :
    Filter.Tendsto
      (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
      F (nhds (1 / 2)) := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 a with rfl | rfl
  · have h := tendsto_symbolCount_zero_div_of_tendsto_density hF (by norm_num) hη
    norm_num at h; exact h
  · have h := tendsto_symbolCount_one_div_of_tendsto_density hF (by norm_num) hη
    norm_num at h; exact h

/-- For small `φ(p - 1)` (`primRootDensity → 0`), every length-`ℓ` pattern frequency `N_ℓ(a) / T`
converges to `(1 / 2) ^ ℓ`. -/
theorem tendsto_patternCount_div_of_small {F : Filter Nat.Primes} (hF : F ≤ Filter.atTop)
    (hη : Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ)) F (nhds 0))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2) :
    Filter.Tendsto
      (fun p : Nat.Primes ↦ (patternCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
      F (nhds ((1 / 2 : ℝ) ^ ℓ)) := by
  set w := (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card
  have hw_le : w ≤ ℓ := by
    simpa [w, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin ℓ)) _
  have h := tendsto_patternCount_div_of_tendsto_density hF (by norm_num) hη hℓ a
  norm_num at h; rwa [← pow_add, Nat.add_sub_cancel' hw_le] at h

private lemma exists_prime_density_lt (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, primRootDensity (p : ℕ) < ε ∧ N < (p : ℕ) := by
  obtain ⟨p, ⟨hp, hdens⟩, hpN⟩ := (infinite_primes_primRootDensity_lt hε).exists_gt N
  exact ⟨⟨p, hp⟩, hdens, hpN⟩

private noncomputable def smallDensityPrimeAux : ℕ → Nat.Primes
  | 0 => Classical.choose (exists_prime_density_lt 0 one_pos)
  | k + 1 => Classical.choose
    (exists_prime_density_lt (smallDensityPrimeAux k : ℕ)
      (by positivity : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ)))

private lemma smallDensityPrimeAux_lt_succ (k : ℕ) :
    (smallDensityPrimeAux k : ℕ) < (smallDensityPrimeAux (k + 1) : ℕ) := by
  dsimp [smallDensityPrimeAux]
  exact (Classical.choose_spec (exists_prime_density_lt (smallDensityPrimeAux k : ℕ)
    (by positivity : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ)))).2

private lemma smallDensityPrimeAux_density_lt :
    ∀ k : ℕ, primRootDensity (smallDensityPrimeAux k : ℕ) < 1 / ((k + 1 : ℕ) : ℝ)
  | 0 => by
    dsimp [smallDensityPrimeAux]
    simpa using (Classical.choose_spec (exists_prime_density_lt 0 one_pos)).1
  | k + 1 => by
    dsimp [smallDensityPrimeAux]
    exact (Classical.choose_spec (exists_prime_density_lt (smallDensityPrimeAux k : ℕ)
      (by positivity : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ)))).1

private lemma tendsto_smallDensityPrimeAux_density :
    Filter.Tendsto (fun k ↦ primRootDensity (smallDensityPrimeAux k : ℕ))
      Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_const_div_add_one_nat 1)
    (fun k ↦ (primRootDensity_pos (smallDensityPrimeAux k : ℕ)).le)
    (fun k ↦ (smallDensityPrimeAux_density_lt k).le)

/-- Existence of a strictly increasing sequence of primes `p : ℕ → Nat.Primes` realizing
`primRootDensity (p k) → 0`, along which `(s_n)` is asymptotically balanced (`N(a)/T → 1/2`) and
every length-`ℓ` pattern attains uniform frequency `(1 / 2) ^ ℓ`. -/
theorem exists_strictMono_primes_small_density_balanced :
    ∃ p : ℕ → Nat.Primes,
      StrictMono p ∧
      Filter.Tendsto (fun k ↦ primRootDensity (p k : ℕ)) Filter.atTop (nhds 0) ∧
      (∀ a : ZMod 2,
        Filter.Tendsto
          (fun k ↦ (symbolCount (p k : ℕ) a : ℝ) / (primRootPeriod (p k : ℕ) : ℝ))
          Filter.atTop (nhds (1 / 2))) ∧
      (∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ a : Fin ℓ → ZMod 2,
        Filter.Tendsto
          (fun k ↦ (patternCount (p k : ℕ) a : ℝ) / (primRootPeriod (p k : ℕ) : ℝ))
          Filter.atTop (nhds ((1 / 2 : ℝ) ^ ℓ))) := by
  have hk_le : ∀ k : ℕ, k ≤ (smallDensityPrimeAux k : ℕ) := fun k ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.lt_of_le_of_lt ih (smallDensityPrimeAux_lt_succ k)
  have hF : Filter.map smallDensityPrimeAux Filter.atTop ≤ Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨(B : ℕ), fun k hk ↦ hk.trans (hk_le k)⟩
  exact ⟨smallDensityPrimeAux, strictMono_nat_of_lt_succ smallDensityPrimeAux_lt_succ,
    tendsto_smallDensityPrimeAux_density,
    fun a ↦ tendsto_symbolCount_div_of_small hF tendsto_smallDensityPrimeAux_density a,
    fun hℓ a ↦ tendsto_patternCount_div_of_small hF tendsto_smallDensityPrimeAux_density hℓ a⟩

/-! #### Remark 3: Typical `φ(p - 1)` -/

/-- For typical `φ(p - 1)` (`primRootDensity → (1 / 2) * ∏_{r > 2} (1 - r⁻²) = 4 / π²`),
`N(1) / T` and `N(0) / T` converge to `1 / (2 - 4 / π²)` and `(1 - 4 / π²) / (2 - 4 / π²)`,
and `N_ℓ(a) / T` converges to their weighted product, lying inside the three-decimal enclosures
`(0.627, 0.628)` and `(0.372, 0.373)` eventually along `F`. -/
theorem tendsto_typical_symbolCount_and_patternCount {F : Filter Nat.Primes}
    (hF : F ≤ Filter.atTop)
    (hη : Filter.Tendsto (fun p : Nat.Primes ↦ primRootDensity (p : ℕ)) F
      (nhds ((1 / 2 : ℝ) *
        ∏' r : {r : ℕ // r.Prime ∧ 2 < r}, (1 - 1 / ((r : ℕ) : ℝ) ^ 2))))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2) :
    Filter.Tendsto
        (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
        F (nhds (1 / (2 - 4 / Real.pi ^ 2))) ∧
      Filter.Tendsto
        (fun p : Nat.Primes ↦ (symbolCount (p : ℕ) 0 : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
        F (nhds ((1 - 4 / Real.pi ^ 2) / (2 - 4 / Real.pi ^ 2))) ∧
      Filter.Tendsto
        (fun p : Nat.Primes ↦ (patternCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ))
        F (nhds ((1 / (2 - 4 / Real.pi ^ 2)) ^
            (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
          ((1 - 4 / Real.pi ^ 2) / (2 - 4 / Real.pi ^ 2)) ^
            (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card))) ∧
      (∀ᶠ p : Nat.Primes in F,
        (0.627 : ℝ) < (symbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ) ∧
        (symbolCount (p : ℕ) 1 : ℝ) / (primRootPeriod (p : ℕ) : ℝ) < 0.628) ∧
      (∀ᶠ p : Nat.Primes in F,
        (0.372 : ℝ) < (symbolCount (p : ℕ) 0 : ℝ) / (primRootPeriod (p : ℕ) : ℝ) ∧
        (symbolCount (p : ℕ) 0 : ℝ) / (primRootPeriod (p : ℕ) : ℝ) < 0.373) ∧
      (∀ᶠ p : Nat.Primes in F,
        (0.627 : ℝ) ^ (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
            (0.372 : ℝ) ^ (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card) <
          (patternCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ) ∧
        (patternCount (p : ℕ) a : ℝ) / (primRootPeriod (p : ℕ) : ℝ) <
          (0.628 : ℝ) ^ (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
            (0.373 : ℝ) ^ (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card)) := by
  rw [half_mul_tprod_odd_primes_one_sub_inv_sq] at hη
  have hpi_lt : 4 / Real.pi ^ 2 < 2 := by
    have h3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have ht1 := tendsto_symbolCount_one_div_of_tendsto_density hF hpi_lt hη
  have ht0 := tendsto_symbolCount_zero_div_of_tendsto_density hF hpi_lt hη
  have htp := tendsto_patternCount_div_of_tendsto_density hF hpi_lt hη hℓ a
  obtain ⟨h1_gt, h1_lt⟩ := typical_one_density_bounds
  obtain ⟨h0_gt, h0_lt⟩ := typical_zero_density_bounds
  set w := (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card
  have hprod_bounds :
      (0.627 : ℝ) ^ w * (0.372 : ℝ) ^ (ℓ - w) <
          (1 / (2 - 4 / Real.pi ^ 2)) ^ w *
            ((1 - 4 / Real.pi ^ 2) / (2 - 4 / Real.pi ^ 2)) ^ (ℓ - w) ∧
        (1 / (2 - 4 / Real.pi ^ 2)) ^ w *
            ((1 - 4 / Real.pi ^ 2) / (2 - 4 / Real.pi ^ 2)) ^ (ℓ - w) <
          (0.628 : ℝ) ^ w * (0.373 : ℝ) ^ (ℓ - w) := by
    rcases Nat.eq_zero_or_pos w with hw0 | hw_pos
    · have hℓw_pos : 0 < ℓ - 0 := by omega
      simp only [hw0, pow_zero, one_mul]
      exact ⟨pow_lt_pow_left₀ h0_gt (by positivity) hℓw_pos.ne',
        pow_lt_pow_left₀ h0_lt (by positivity) hℓw_pos.ne'⟩
    · refine ⟨mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (pow_lt_pow_left₀ h1_gt (by positivity) hw_pos.ne')
        (pow_le_pow_left₀ (by positivity) h0_gt.le (ℓ - w)) (by positivity) (by positivity),
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (pow_lt_pow_left₀ h1_lt (by positivity) hw_pos.ne')
        (pow_le_pow_left₀ (by positivity) h0_lt.le (ℓ - w)) (by positivity) (by positivity)⟩
  refine ⟨ht1, ht0, htp,
    (ht1.eventually (lt_mem_nhds h1_gt)).and (ht1.eventually (gt_mem_nhds h1_lt)),
    (ht0.eventually (lt_mem_nhds h0_gt)).and (ht0.eventually (gt_mem_nhds h0_lt)),
    (htp.eventually (lt_mem_nhds hprod_bounds.1)).and
      (htp.eventually (gt_mem_nhds hprod_bounds.2))⟩

/-! ### 5. Section 4 undesirable-density asymptotic corollary -/

/-- Asymptotic imbalance bounds for primes with large primitive-root density `1 / 3 ≤ η(p)`:
for any `ε > 0`, eventually `(3 / 5 - ε) * T ≤ N(1)`, `(9 / 25 - ε) * T ≤ N_2(11)`, and
`N_2(00) ≤ (4 / 25 + ε) * T`. -/
theorem eventually_undesirable_density_counts {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Nat.Primes in Filter.atTop,
      1 / 3 ≤ primRootDensity (p : ℕ) →
        (3 / 5 - ε) * (primRootPeriod (p : ℕ) : ℝ) ≤ (symbolCount (p : ℕ) 1 : ℝ) ∧
        (9 / 25 - ε) * (primRootPeriod (p : ℕ) : ℝ) ≤
          (patternCount (p : ℕ) (![1, 1] : Fin 2 → ZMod 2) : ℝ) ∧
        (patternCount (p : ℕ) (![0, 0] : Fin 2 → ZMod 2) : ℝ) ≤
          (4 / 25 + ε) * (primRootPeriod (p : ℕ) : ℝ) := by
  have h1 := eventually_abs_patternCount_sub_le (by omega : 1 ≤ 1) (![1] : Fin 1 → ZMod 2) ε hε
  have h11 := eventually_abs_patternCount_sub_le (by omega : 1 ≤ 2)
    (![1, 1] : Fin 2 → ZMod 2) ε hε
  have h00 := eventually_abs_patternCount_sub_le (by omega : 1 ≤ 2)
    (![0, 0] : Fin 2 → ZMod 2) ε hε
  filter_upwards [h1, h11, h00, eventually_primes_ge 3] with p hp1 hp11 hp00 hp3 hη_ge
  obtain ⟨hb1, hb11, hb00⟩ :=
    undesirable_density_threshold_bounds hη_ge (primRootDensity_lt_half hp3)
  have hT_nonneg : 0 ≤ (primRootPeriod (p : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [patternCount_singleton, card_filter_singleton_one, Nat.sub_self, pow_one, pow_zero,
    mul_one] at hp1
  rw [show (Finset.univ.filter (fun i : Fin 2 ↦ (![1, 1] : Fin 2 → ZMod 2) i = 1)).card = 2 by
    decide, Nat.sub_self, pow_zero, mul_one] at hp11
  rw [show (Finset.univ.filter (fun i : Fin 2 ↦ (![0, 0] : Fin 2 → ZMod 2) i = 1)).card = 0 by
    decide, Nat.sub_zero, pow_zero, one_mul] at hp00
  have hp1_low := (abs_le.mp hp1).1
  have hp11_low := (abs_le.mp hp11).1
  have hp00_high := (abs_le.mp hp00).2
  refine ⟨by linarith [mul_le_mul_of_nonneg_right hb1 hT_nonneg],
    by linarith [mul_le_mul_of_nonneg_right hb11 hT_nonneg],
    by linarith [mul_le_mul_of_nonneg_right hb00 hT_nonneg]⟩

end Papers.arxiv_2105_08003
