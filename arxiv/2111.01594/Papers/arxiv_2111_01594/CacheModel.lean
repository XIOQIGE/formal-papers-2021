module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01594.Model

/-!
# RANDOM(m) Cache Replacement Model and Product-Form Stationary Law

Formalization of the heterogeneous list-based `RANDOM(m)` cache replacement model, steady-state
error metric, product-form stationary distribution, and exact per-object marginal probabilities
from Section 5.1 and Appendix C.1 of
Allmeier and Gast (`arXiv:2111.01594v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01594.randomCacheRate2`, `Papers.arxiv_2111_01594.randomCachePop`,
  `Papers.arxiv_2111_01594.randomCachePop_configRate_swap`,
  `Papers.arxiv_2111_01594.isRateBounded_randomCachePop`,
  `Papers.arxiv_2111_01594.sum_randomCachePop_drift_obj_eq_zero`,
  `Papers.arxiv_2111_01594.randomCachePop_drift_eq`,
  `Papers.arxiv_2111_01594.cacheMethodError`: `RANDOM(m)` cache model, swap transition rate,
  linear-capacity rate bound, occupancy conservation, drift, and steady-state error metric.
* `Papers.arxiv_2111_01594.IsCacheAdmissible`, `Papers.arxiv_2111_01594.cacheWeight`,
  `Papers.arxiv_2111_01594.cacheNormConst`, `Papers.arxiv_2111_01594.cacheNormConst_zero`,
  `Papers.arxiv_2111_01594.cacheNormConst_comp_perm`,
  `Papers.arxiv_2111_01594.cacheStationaryDist`,
  `Papers.arxiv_2111_01594.cacheStationaryMeasure`,
  `Papers.arxiv_2111_01594.isJumpReversible_randomCachePop`,
  `Papers.arxiv_2111_01594.isJumpInvariant_randomCachePop`,
  `Papers.arxiv_2111_01594.cacheNormConst_succ`,
  `Papers.arxiv_2111_01594.sum_cacheStationaryDist_obj_zero`,
  `Papers.arxiv_2111_01594.sum_cacheStationaryDist_obj_succ`: admissible configurations,
  product-form stationary law, detailed balance, jump invariance, partition-function recurrence,
  and exact per-object stationary marginals for arbitrary objects via transpositions.

## Source correspondence & errata

* Section 5.1:
  `randomCacheRate2` through `cacheMethodError_eq_zero_iff`.
* Appendix C.1: `IsCacheAdmissible`
  through `sum_cacheStationaryDist_obj_succ`.
* Appendix C.1 (`draft.tex:1145`, `arXiv:2111.01594v1`) states "with the convention that
  $C(\mathbf{m}, n) = 0$ if $\mathbf{m} = \mathbf{0}$ or if $\sum_s m_s > n$". By definition
  (`draft.tex:1137`), $C(\mathbf{0}, n) = 1$ (`cacheNormConst_zero`), and substituting $0$ for
  $C(\mathbf{0}, 1)$ on $n = 2$, $\ell = 1$, $\mathbf{m} = (1)$, $\boldsymbol{\lambda} = (1, 2)$
  yields $1 \ne 3 = C((1), 2)$ (`errata_cacheNormConst_zero_counterexample`); the zero boundary
  applies when $m_j = 0$ prior to decrementing $\mathbf{m} - \mathbf{e}_j$ (`if 1 ≤ m j` in
  `cacheNormConst_succ`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_01594

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

section CacheHelpers

variable {n : ℕ} {S : Type*}

private lemma cache_sum_Icc_one_two (F : ℕ → ℝ) : ∑ d ∈ Finset.Icc 1 2, F d = F 1 + F 2 := by
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]

private lemma cache_updateTuple_two (cfg : Fin n → S) (κ : Fin 2 → Fin n) (s' : Fin 2 → S) :
    updateTuple cfg κ s' = Function.update (Function.update cfg (κ 0) (s' 0)) (κ 1) (s' 1) := by
  rw [updateTuple_succ, updateTuple_succ, updateTuple_zero]; rfl

private lemma cache_sum_fin_two {α : Type*} [Fintype α] (F : (Fin 2 → α) → ℝ) :
    ∑ f : Fin 2 → α, F f = ∑ a : α, ∑ b : α, F ![a, b] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv α) F (fun p ↦ F ![p.1, p.2]) fun f ↦ ?_
  congr 1; ext i; fin_cases i <;> rfl

private lemma cache_sum_dite_pred {m : ℕ} (s : Fin (m + 1))
    (F : (u : Fin (m + 1)) → u.val + 1 = s.val → ℝ) :
    (∑ u : Fin (m + 1), if h : u.val + 1 = s.val then F u h else 0) =
      if hs0 : 0 < s.val then
        F ⟨s.val - 1, by have := s.isLt; omega⟩ (by dsimp; omega)
      else 0 := by
  by_cases hs0 : 0 < s.val
  · simp only [hs0, ↓reduceDIte]
    let u₀ : Fin (m + 1) := ⟨s.val - 1, by have := s.isLt; omega⟩
    have hu₀ : u₀.val + 1 = s.val := by dsimp [u₀]; omega
    rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ ?_) (by simp)]
    · simp only [hu₀, ↓reduceDIte]; rfl
    · simp only [show ¬ (u.val + 1 = s.val) from fun h ↦ hu (Fin.ext (by dsimp [u₀]; omega)),
        ↓reduceDIte]
  · simp only [hs0, ↓reduceDIte]
    exact Finset.sum_eq_zero fun u _ ↦ by
      simp only [show ¬ (u.val + 1 = s.val) from fun h ↦ hs0 (by omega), ↓reduceDIte]

private lemma cache_sum_dite_succ {m : ℕ} (s : Fin (m + 1))
    (F : (u : Fin (m + 1)) → s.val + 1 = u.val → ℝ) :
    (∑ u : Fin (m + 1), if h : s.val + 1 = u.val then F u h else 0) =
      if hsl : s.val < m then F ⟨s.val + 1, by omega⟩ rfl else 0 := by
  by_cases hsl : s.val < m
  · simp only [hsl, ↓reduceDIte]
    let u₀ : Fin (m + 1) := ⟨s.val + 1, by omega⟩
    rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ ?_) (by simp)]
    · simp only [show s.val + 1 = u₀.val from rfl, ↓reduceDIte]
    · simp only [show ¬ (s.val + 1 = u.val) from fun h ↦ hu (Fin.ext h.symm), ↓reduceDIte]
  · simp only [hsl, ↓reduceDIte]
    exact Finset.sum_eq_zero fun u _ ↦ by
      simp only [show ¬ (s.val + 1 = u.val) from fun h ↦ hsl (by have := u.isLt; omega),
        ↓reduceDIte]

end CacheHelpers

/-! ### 1. List-Based `RANDOM(m)` Cache Replacement Model -/

section RandomCacheModel

variable {n ℓ : ℕ}

/-- Pairwise swap rate parameter `r₂` of the list-based `RANDOM(m)` cache replacement model on
state space `Fin (ℓ + 1)` (`0` outside cache, `j.succ` for cache list `j + 1` of capacity `m j`,
Section 5.1). -/
def randomCacheRate2 (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    (k₁ k₂ : Fin n) (s₁ s₂ s₁' s₂' : Fin (ℓ + 1)) : ℝ :=
  if k₁ = k₂ ∨ s₁' ≠ s₂ ∨ s₂' ≠ s₁ then 0
  else if h₁₂ : s₁.val + 1 = s₂.val then (n : ℝ) * (lam k₁ / (m ⟨s₁.val, by omega⟩ : ℝ))
  else if h₂₁ : s₂.val + 1 = s₁.val then (n : ℝ) * (lam k₂ / (m ⟨s₂.val, by omega⟩ : ℝ))
  else 0

/-- Definitional expansion of `randomCacheRate2`. -/
theorem randomCacheRate2_def (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    (k₁ k₂ : Fin n) (s₁ s₂ s₁' s₂' : Fin (ℓ + 1)) :
    randomCacheRate2 lam m k₁ k₂ s₁ s₂ s₁' s₂' =
      if k₁ = k₂ ∨ s₁' ≠ s₂ ∨ s₂' ≠ s₁ then 0
      else if h₁₂ : s₁.val + 1 = s₂.val then (n : ℝ) * (lam k₁ / (m ⟨s₁.val, by omega⟩ : ℝ))
      else if h₂₁ : s₂.val + 1 = s₁.val then (n : ℝ) * (lam k₂ / (m ⟨s₂.val, by omega⟩ : ℝ))
      else 0 := rfl

@[simp] theorem randomCacheRate2_castSucc_succ (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) (j : Fin ℓ) :
    randomCacheRate2 lam m k₁ k₂ j.castSucc j.succ j.succ j.castSucc =
      (n : ℝ) * (lam k₁ / (m j : ℝ)) := by simp [randomCacheRate2, hne]

@[simp] theorem randomCacheRate2_succ_castSucc (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) (j : Fin ℓ) :
    randomCacheRate2 lam m k₁ k₂ j.succ j.castSucc j.castSucc j.succ =
      (n : ℝ) * (lam k₂ / (m j : ℝ)) := by simp [randomCacheRate2, hne]; omega

/-- Nonnegativity of `randomCacheRate2` for nonnegative request rates `lam`. -/
theorem randomCacheRate2_nonneg {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ)
    (k₁ k₂ : Fin n) (s₁ s₂ s₁' s₂' : Fin (ℓ + 1)) :
    0 ≤ randomCacheRate2 lam m k₁ k₂ s₁ s₂ s₁' s₂' := by
  rw [randomCacheRate2_def]
  split_ifs <;> first | exact le_rfl |
    exact mul_nonneg (Nat.cast_nonneg n) (div_nonneg (hlam _) (Nat.cast_nonneg _))

/-- `randomCacheRate2` vanishes when both slots refer to the same object `k`. -/
theorem randomCacheRate2_diag_obj (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    (k : Fin n) (s₁ s₂ s₁' s₂' : Fin (ℓ + 1)) :
    randomCacheRate2 lam m k k s₁ s₂ s₁' s₂' = 0 := by simp [randomCacheRate2]

/-- `randomCacheRate2` vanishes on state self-transitions `(s₁, s₂) → (s₁, s₂)`. -/
theorem randomCacheRate2_diag_state (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    (k₁ k₂ : Fin n) (s₁ s₂ : Fin (ℓ + 1)) :
    randomCacheRate2 lam m k₁ k₂ s₁ s₂ s₁ s₂ = 0 := by
  rw [randomCacheRate2_def]; by_cases hs : s₁ = s₂ <;> [subst hs; skip] <;> simp [*]

/-- Pairwise permutation symmetry of `randomCacheRate2`. -/
theorem randomCacheRate2_symm (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    (k₁ k₂ : Fin n) (s₁ s₂ s₁' s₂' : Fin (ℓ + 1)) :
    randomCacheRate2 lam m k₂ k₁ s₂ s₁ s₂' s₁' = randomCacheRate2 lam m k₁ k₂ s₁ s₂ s₁' s₂' := by
  rw [randomCacheRate2_def, randomCacheRate2_def]
  have hor : (k₂ = k₁ ∨ s₂' ≠ s₁ ∨ s₁' ≠ s₂) ↔ (k₁ = k₂ ∨ s₁' ≠ s₂ ∨ s₂' ≠ s₁) := by
    rw [eq_comm (a := k₂), or_comm (a := s₂' ≠ s₁)]
  by_cases h0 : k₁ = k₂ ∨ s₁' ≠ s₂ ∨ s₂' ≠ s₁
  · simp [hor.mpr h0, h0]
  · simp only [hor.not.mpr h0, h0, ↓reduceIte]
    by_cases h12 : s₁.val + 1 = s₂.val
    · simp [h12, show ¬ (s₂.val + 1 = s₁.val) by omega]
    · by_cases h21 : s₂.val + 1 = s₁.val <;> simp [h12, h21]

/-- Heterogeneous pairwise population model ($d_{\max} = 2$) for the list-based `RANDOM(m)` cache
replacement policy (Section 5.1). -/
def randomCachePop (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ) :
    HeterogeneousPopulation n (Fin (ℓ + 1)) 2 :=
  HeterogeneousPopulation.ofPairwise
    (fun _ _ _ ↦ 0) (randomCacheRate2 lam m) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl)
    (randomCacheRate2_nonneg hlam m) (randomCacheRate2_diag_obj lam m)
    (randomCacheRate2_diag_state lam m) (randomCacheRate2_symm lam m)

/-- Definitional expansion of `randomCachePop`. -/
theorem randomCachePop_def (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ) :
    randomCachePop lam hlam m =
      HeterogeneousPopulation.ofPairwise
        (fun _ _ _ ↦ 0) (randomCacheRate2 lam m) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl)
        (randomCacheRate2_nonneg hlam m) (randomCacheRate2_diag_obj lam m)
        (randomCacheRate2_diag_state lam m) (randomCacheRate2_symm lam m) := rfl

@[simp] theorem randomCachePop_rate_one (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ)
    (κ : Fin 1 → Fin n) (s s' : Fin 1 → Fin (ℓ + 1)) :
    (randomCachePop lam hlam m).rate 1 κ s s' = 0 := by
  rw [randomCachePop_def, HeterogeneousPopulation.ofPairwise_rate_one]

@[simp] theorem randomCachePop_rate_two (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ)
    (κ : Fin 2 → Fin n) (s s' : Fin 2 → Fin (ℓ + 1)) :
    (randomCachePop lam hlam m).rate 2 κ s s' =
      randomCacheRate2 lam m (κ 0) (κ 1) (s 0) (s 1) (s' 0) (s' 1) := by
  rw [randomCachePop_def, HeterogeneousPopulation.ofPairwise_rate_two]

private lemma randomCachePop_configRate_of_ne (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (m : Fin ℓ → ℕ) {cfg cfg' : Fin n → Fin (ℓ + 1)} (hne : cfg ≠ cfg') :
    (randomCachePop lam hlam m).configRate cfg cfg' =
      ∑ u₁ : Fin n, ∑ u₂ : Fin n,
        if Function.update (Function.update cfg u₁ (cfg u₂)) u₂ (cfg u₁) = cfg' then
          (1 / (2 * (n : ℝ))) *
            randomCacheRate2 lam m u₁ u₂ (cfg u₁) (cfg u₂) (cfg u₂) (cfg u₁)
        else 0 := by
  rw [HeterogeneousPopulation.configRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    cache_sum_Icc_one_two]
  have hd1 : (∑ κ : Fin 1 → Fin n, ∑ s : Fin 1 → Fin (ℓ + 1), ∑ s' : Fin 1 → Fin (ℓ + 1),
      if updateTuple cfg κ s' = cfg' then
        (randomCachePop lam hlam m).channelFlux κ s s' (binaryState cfg)
      else 0) = 0 := by simp [HeterogeneousPopulation.channelFlux_def, randomCachePop_rate_one]
  rw [hd1, zero_add, cache_sum_fin_two]
  refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
  rw [cache_sum_fin_two, Finset.sum_eq_single (cfg u₁) (fun s₁ _ hs₁ ↦ ?_) (by simp)]
  · rw [Finset.sum_eq_single (cfg u₂) (fun s₂ _ hs₂ ↦ ?_) (by simp), cache_sum_fin_two]
    · rw [Finset.sum_eq_single (cfg u₂) (fun s₁' _ hs₁' ↦ ?_) (by simp)]
      · rw [Finset.sum_eq_single (cfg u₁) (fun s₂' _ hs₂' ↦ ?_) (by simp)]
        · rw [cache_updateTuple_two, HeterogeneousPopulation.channelFlux_binaryState,
            randomCachePop_rate_two]
          have hall : ∀ a : Fin 2, cfg (![u₁, u₂] a) = ![cfg u₁, cfg u₂] a := fun a ↦ by
            fin_cases a <;> rfl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]; simp
        · rw [HeterogeneousPopulation.channelFlux_binaryState, randomCachePop_rate_two]
          simp [randomCacheRate2, hs₂']
      · refine Finset.sum_eq_zero fun s₂' _ ↦ ?_
        rw [HeterogeneousPopulation.channelFlux_binaryState, randomCachePop_rate_two]
        simp [randomCacheRate2, hs₁']
    · refine Finset.sum_eq_zero fun s' _ ↦ ?_
      rw [HeterogeneousPopulation.channelFlux_binaryState]
      exact ite_eq_right_iff.mpr fun _ ↦
        ite_eq_right_iff.mpr fun hcfg ↦ absurd (hcfg 1).symm hs₂
  · refine Finset.sum_eq_zero fun s₂ _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
    rw [HeterogeneousPopulation.channelFlux_binaryState]
    exact ite_eq_right_iff.mpr fun _ ↦
      ite_eq_right_iff.mpr fun hcfg ↦ absurd (hcfg 0).symm hs₁

/-- Exact configuration transition rate $\lambda_k / m_{j+1}$ for swapping object $k$ at level
`j.castSucc` with object $k_1$ at level `j.succ` (Section 5.1). -/
theorem randomCachePop_configRate_swap (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ)
    (cfg : Fin n → Fin (ℓ + 1)) {k k₁ : Fin n} (hne : k ≠ k₁) (j : Fin ℓ)
    (hk : cfg k = j.castSucc) (hk₁ : cfg k₁ = j.succ) :
    (randomCachePop lam hlam m).configRate cfg
      (Function.update (Function.update cfg k j.succ) k₁ j.castSucc) = lam k / (m j : ℝ) := by
  set cfg' := Function.update (Function.update cfg k j.succ) k₁ j.castSucc
  have hcfg'_k : cfg' k = j.succ := by simp [cfg', Function.update_of_ne hne]
  have hcfg'_k₁ : cfg' k₁ = j.castSucc := by simp [cfg']
  have hjs_ne : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
  have hcfg_ne : cfg ≠ cfg' := fun h ↦ hjs_ne (hk ▸ hcfg'_k ▸ congrFun h k)
  rw [randomCachePop_configRate_of_ne lam hlam m hcfg_ne]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  have hinner : ∀ u₁ : Fin n, u₁ ≠ k → u₁ ≠ k₁ →
      (∑ u₂ : Fin n, if Function.update (Function.update cfg u₁ (cfg u₂)) u₂ (cfg u₁) = cfg' then
        (1 / (2 * (n : ℝ))) * randomCacheRate2 lam m u₁ u₂ (cfg u₁) (cfg u₂) (cfg u₂) (cfg u₁)
      else 0) = 0 := fun u₁ hu₁k hu₁k₁ ↦ Finset.sum_eq_zero fun u₂ _ ↦ by
    split_ifs with hup
    · by_cases hu₂ : u₁ = u₂
      · simp [hu₂, randomCacheRate2_diag_obj]
      · by_cases hst : cfg u₁ = cfg u₂
        · rw [hst, randomCacheRate2_diag_state, mul_zero]
        · have hat_u₁ : Function.update (Function.update cfg u₁ (cfg u₂)) u₂ (cfg u₁) u₁ =
              cfg u₂ := by simp [Function.update_of_ne hu₂]
          have hcfg'_u₁ : cfg' u₁ = cfg u₁ := by
            simp [cfg', Function.update_of_ne hu₁k₁, Function.update_of_ne hu₁k]
          rw [hup, hcfg'_u₁] at hat_u₁; exact absurd hat_u₁ hst
    · rfl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩),
    Finset.sum_eq_zero fun u₁ hu₁ ↦ hinner u₁
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu₁))
      (Finset.ne_of_mem_erase hu₁), add_zero]
  have hpartner : ∀ (a b : Fin n), a ≠ b → cfg b ≠ cfg' b →
      Function.update (Function.update cfg a (cfg b)) b (cfg a) = cfg' →
      (∑ u₂ : Fin n,
        if Function.update (Function.update cfg a (cfg u₂)) u₂ (cfg a) = cfg' then
          (1 / (2 * (n : ℝ))) * randomCacheRate2 lam m a u₂ (cfg a) (cfg u₂) (cfg u₂) (cfg a)
        else 0) =
      (1 / (2 * (n : ℝ))) * randomCacheRate2 lam m a b (cfg a) (cfg b) (cfg b) (cfg a) :=
    fun a b hab hcb hup_ab ↦ by
      rw [Finset.sum_eq_single b (fun u₂ _ hu₂ ↦ ?_) (by simp)]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hup_ab h
      · refine ite_eq_right_iff.mpr fun hup ↦ ?_
        by_cases hau : a = u₂
        · simp [hau, randomCacheRate2_diag_obj]
        · have hat_b : Function.update (Function.update cfg a (cfg u₂)) u₂ (cfg a) b = cfg b := by
            simp [Function.update_of_ne hu₂.symm, Function.update_of_ne hab.symm]
          rw [hup] at hat_b; exact absurd hat_b.symm hcb
  have hk_ne : cfg k ≠ cfg' k := by rw [hk, hcfg'_k]; exact hjs_ne
  have hk₁_ne : cfg k₁ ≠ cfg' k₁ := by rw [hk₁, hcfg'_k₁]; exact hjs_ne.symm
  rw [hpartner k k₁ hne hk₁_ne (by rw [hk, hk₁]),
    hpartner k₁ k hne.symm hk_ne (by rw [hk, hk₁, Function.update_comm hne.symm]),
    hk, hk₁, randomCacheRate2_castSucc_succ lam m hne j,
    randomCacheRate2_succ_castSucc lam m hne.symm j]
  field_simp; ring

/-- Under bounded request rates $\lambda_k \le \lambda_{\max}$ and linear list capacities
$m_j \ge c_{\min} n$ ($c_{\min} > 0$), `randomCachePop` satisfies the uniform rate bound
`IsRateBounded (lamMax / cMin)` (Section 5.1). -/
theorem isRateBounded_randomCachePop {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ}
    {lamMax cMin : ℝ} (hlamMax : 0 ≤ lamMax) (hcMin : 0 < cMin)
    (hlam_le : ∀ k, lam k ≤ lamMax) (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ)) :
    (randomCachePop lam hlam m).IsRateBounded (lamMax / cMin) := by
  have hrBar : 0 ≤ lamMax / cMin := div_nonneg hlamMax hcMin.le
  rw [randomCachePop_def]
  refine HeterogeneousPopulation.isRateBounded_ofPairwise _ _ _ _ _ _ hrBar
    (fun _ _ _ ↦ hrBar) fun k₁ k₂ s₁ s₂ s₁' s₂' ↦ ?_
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k₁.isLt)
  have hbound : ∀ (k : Fin n) (j : Fin ℓ), (n : ℝ) * (lam k / (m j : ℝ)) ≤ lamMax / cMin :=
    fun k j ↦ calc (n : ℝ) * (lam k / (m j : ℝ))
        = ((n : ℝ) * lam k) / (m j : ℝ) := (mul_div_assoc _ _ _).symm
      _ ≤ ((n : ℝ) * lamMax) / (cMin * (n : ℝ)) :=
          div_le_div₀ (mul_nonneg hn_pos.le hlamMax)
            (mul_le_mul_of_nonneg_left (hlam_le k) hn_pos.le) (mul_pos hcMin hn_pos) (hm_ge j)
      _ = lamMax / cMin := by rw [mul_comm cMin, mul_div_mul_left _ _ hn_pos.ne']
  rw [randomCacheRate2_def]
  split_ifs <;> [exact hrBar; exact hbound k₁ _; exact hbound k₂ _; exact hrBar]

/-- List-occupancy conservation $\sum_{k=1}^n f_{(k, s)}(x) = 0$ for every state $s$ and every
vector $x \in \mathbb{R}^{n \times (\ell + 1)}$ (Section 5.1). -/
theorem sum_randomCachePop_drift_obj_eq_zero (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (m : Fin ℓ → ℕ) (x : Fin n × Fin (ℓ + 1) → ℝ) (s : Fin (ℓ + 1)) :
    ∑ k : Fin n, (randomCachePop lam hlam m).drift x (k, s) = 0 := by
  simp_rw [HeterogeneousPopulation.drift_apply]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun κ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun st _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun st' _ ↦ ?_
  rw [← Finset.mul_sum]
  rcases (show d = 1 ∨ d = 2 by have := Finset.mem_Icc.mp hd; omega) with rfl | rfl
  · rw [HeterogeneousPopulation.channelFlux_def, randomCachePop_rate_one]; ring
  · by_cases hsw : st' 0 = st 1 ∧ st' 1 = st 0
    · have hb : ∀ (u : Fin n) (t : Fin (ℓ + 1)),
          (∑ k : Fin n, basisVec u t (k, s)) = if s = t then 1 else 0 := fun u t ↦ by
        rw [Finset.sum_eq_single u (fun k _ hk ↦ by simp [Prod.ext_iff, hk]) (by simp)]
        simp [Prod.ext_iff]
      have hdisp : (∑ k : Fin n, channelDisp κ st st' (k, s)) = 0 := by
        simp_rw [channelDisp_apply, Fin.sum_univ_two]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          hb, hb, hb, hb, hsw.1, hsw.2]; ring
      rw [hdisp, mul_zero]
    · have hr0 : randomCacheRate2 lam m (κ 0) (κ 1) (st 0) (st 1) (st' 0) (st' 1) = 0 := by
        rw [randomCacheRate2_def]
        simp [show κ 0 = κ 1 ∨ st' 0 ≠ st 1 ∨ st' 1 ≠ st 0 by tauto]
      rw [HeterogeneousPopulation.channelFlux_def, randomCachePop_rate_two, hr0]; ring

private lemma randomCacheRate2_swap_eq (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    {k k₂ : Fin n} (hne : k ≠ k₂) (s₁ s₂ : Fin (ℓ + 1)) :
    randomCacheRate2 lam m k k₂ s₁ s₂ s₂ s₁ =
      (if h12 : s₁.val + 1 = s₂.val then (n : ℝ) * (lam k / (m ⟨s₁.val, by omega⟩ : ℝ)) else 0) +
      (if h21 : s₂.val + 1 = s₁.val then
        (n : ℝ) * (lam k₂ / (m ⟨s₂.val, by omega⟩ : ℝ)) else 0) := by
  rw [randomCacheRate2_def]
  simp only [hne, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  by_cases h12 : s₁.val + 1 = s₂.val
  · simp only [h12, show ¬ (s₂.val + 1 = s₁.val) by omega, ↓reduceDIte, add_zero]
  · by_cases h21 : s₂.val + 1 = s₁.val <;> simp only [h12, h21, ↓reduceDIte, zero_add, add_zero]

private lemma randomCachePop_drift_sum (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ)
    (x : Fin n × Fin (ℓ + 1) → ℝ) (k : Fin n) (s : Fin (ℓ + 1)) :
    (randomCachePop lam hlam m).drift x (k, s) =
      (1 / (n : ℝ)) * ∑ k₂ : Fin n, ∑ s₁ : Fin (ℓ + 1), ∑ s₂ : Fin (ℓ + 1),
        randomCacheRate2 lam m k k₂ s₁ s₂ s₂ s₁ * x (k, s₁) * x (k₂, s₂) *
          (basisVec k s₂ (k, s) - basisVec k s₁ (k, s)) := by
  rw [HeterogeneousPopulation.drift_apply, cache_sum_Icc_one_two]
  have hd1 : (∑ κ : Fin 1 → Fin n, ∑ st : Fin 1 → Fin (ℓ + 1), ∑ st' : Fin 1 → Fin (ℓ + 1),
      (randomCachePop lam hlam m).channelFlux κ st st' x * channelDisp κ st st' (k, s)) = 0 := by
    simp [HeterogeneousPopulation.channelFlux_def, randomCachePop_rate_one]
  rw [hd1, zero_add]
  let term (k₁ k₂ : Fin n) (s₁ s₂ : Fin (ℓ + 1)) : ℝ :=
    (1 / (2 * (n : ℝ))) * randomCacheRate2 lam m k₁ k₂ s₁ s₂ s₂ s₁ *
      (x (k₁, s₁) * x (k₂, s₂)) * (basisVec k₁ s₂ (k, s) - basisVec k₁ s₁ (k, s))
  have hexp : (∑ κ : Fin 2 → Fin n, ∑ st : Fin 2 → Fin (ℓ + 1), ∑ st' : Fin 2 → Fin (ℓ + 1),
      (randomCachePop lam hlam m).channelFlux κ st st' x * channelDisp κ st st' (k, s)) =
      (∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ s₁ : Fin (ℓ + 1), ∑ s₂ : Fin (ℓ + 1), term k₁ k₂ s₁ s₂) +
      (∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ s₁ : Fin (ℓ + 1), ∑ s₂ : Fin (ℓ + 1), term k₂ k₁ s₂ s₁) := by
    rw [cache_sum_fin_two]
    simp_rw [cache_sum_fin_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [Finset.sum_eq_single s₂ (fun s₁' _ hs₁' ↦ ?_) (by simp)]
    · rw [Finset.sum_eq_single s₁ (fun s₂' _ hs₂' ↦ ?_) (by simp)]
      · rw [HeterogeneousPopulation.channelFlux_def, randomCachePop_rate_two, channelDisp_apply,
          Fin.prod_univ_two, Fin.sum_univ_two]
        simp only [Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, term,
          randomCacheRate2_symm lam m k₁ k₂ s₁ s₂ s₂ s₁]; ring
      · simp [HeterogeneousPopulation.channelFlux_def, randomCacheRate2, hs₂']
    · exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [HeterogeneousPopulation.channelFlux_def, randomCacheRate2, hs₁']
  have hswap : (∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ s₁ : Fin (ℓ + 1), ∑ s₂ : Fin (ℓ + 1),
      term k₂ k₁ s₂ s₁) =
      ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ s₁ : Fin (ℓ + 1), ∑ s₂ : Fin (ℓ + 1), term k₁ k₂ s₁ s₂ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsingle : (∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ s₁ : Fin (ℓ + 1), ∑ s₂ : Fin (ℓ + 1),
      term k₁ k₂ s₁ s₂) =
      ∑ k₂ : Fin n, ∑ s₁ : Fin (ℓ + 1), ∑ s₂ : Fin (ℓ + 1), term k k₂ s₁ s₂ :=
    Finset.sum_eq_single k (fun k₁ _ hk₁ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [term, hk₁.symm]) (by simp)
  rw [hexp, hswap, hsingle]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring

/-- Explicit polynomial formula for the `RANDOM(m)` drift $f_{(k, s)}(x)$ on any vector $x$
satisfying the list-capacity constraints $\sum_{k_1} x_{(k_1, j+1)} = m_{j+1}$ with nonzero list
capacities (Section 5.1). -/
theorem randomCachePop_drift_eq (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ)
    (hm : ∀ j : Fin ℓ, m j ≠ 0) {x : Fin n × Fin (ℓ + 1) → ℝ}
    (hx_cap : ∀ j : Fin ℓ, ∑ k₁ : Fin n, x (k₁, j.succ) = (m j : ℝ))
    (k : Fin n) (s : Fin (ℓ + 1)) :
    (randomCachePop lam hlam m).drift x (k, s) =
      (if hs0 : 0 < s.val then
        lam k * x (k, ⟨s.val - 1, by omega⟩) -
          ∑ k₁ : Fin n, (lam k₁ / (m ⟨s.val - 1, by omega⟩ : ℝ)) *
            x (k₁, ⟨s.val - 1, by omega⟩) * x (k, s)
      else 0) +
      (if hsl : s.val < ℓ then
        (∑ k₁ : Fin n, (lam k₁ / (m ⟨s.val, hsl⟩ : ℝ)) *
          x (k₁, s) * x (k, ⟨s.val + 1, by omega⟩)) - lam k * x (k, s)
      else 0) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  rw [randomCachePop_drift_sum]
  have hpair : ∀ k₂ : Fin n,
      (∑ s₁ : Fin (ℓ + 1), ∑ s₂ : Fin (ℓ + 1),
        randomCacheRate2 lam m k k₂ s₁ s₂ s₂ s₁ * x (k, s₁) * x (k₂, s₂) *
          (basisVec k s₂ (k, s) - basisVec k s₁ (k, s))) =
      (n : ℝ) * ((if hs0 : 0 < s.val then
        (lam k / (m ⟨s.val - 1, by omega⟩ : ℝ)) * x (k, ⟨s.val - 1, by omega⟩) * x (k₂, s) -
          (lam k₂ / (m ⟨s.val - 1, by omega⟩ : ℝ)) * x (k₂, ⟨s.val - 1, by omega⟩) * x (k, s)
      else 0) +
      (if hsl : s.val < ℓ then
        (lam k₂ / (m ⟨s.val, hsl⟩ : ℝ)) * x (k₂, s) * x (k, ⟨s.val + 1, by omega⟩) -
          (lam k / (m ⟨s.val, hsl⟩ : ℝ)) * x (k, s) * x (k₂, ⟨s.val + 1, by omega⟩)
      else 0)) := fun k₂ ↦ by
    by_cases hk₂ : k = k₂
    · subst hk₂; simp [randomCacheRate2_diag_obj]
    · have hsplit : ∀ s₁ s₂ : Fin (ℓ + 1),
          randomCacheRate2 lam m k k₂ s₁ s₂ s₂ s₁ * x (k, s₁) * x (k₂, s₂) *
            (basisVec k s₂ (k, s) - basisVec k s₁ (k, s)) =
          (if s₂ = s then randomCacheRate2 lam m k k₂ s₁ s s s₁ * x (k, s₁) * x (k₂, s) else 0) -
          (if s₁ = s then randomCacheRate2 lam m k k₂ s s₂ s₂ s * x (k, s) * x (k₂, s₂) else 0) :=
        fun s₁ s₂ ↦ by
          by_cases h1 : s₁ = s <;> by_cases h2 : s₂ = s
          · subst h1; subst h2; simp [randomCacheRate2_diag_state]
          · subst h1; simp [h2, Prod.ext_iff, Ne.symm h2]
          · subst h2; simp [h1, Prod.ext_iff, Ne.symm h1]
          · simp [h1, h2, Prod.ext_iff, Ne.symm h1, Ne.symm h2]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      have hadj : ∀ u : Fin (ℓ + 1), randomCacheRate2 lam m k k₂ u s s u =
          (if h12 : u.val + 1 = s.val then (n : ℝ) * (lam k / (m ⟨u.val, by omega⟩ : ℝ)) else 0) +
          (if h21 : s.val + 1 = u.val then (n : ℝ) * (lam k₂ / (m ⟨s.val, by omega⟩ : ℝ)) else 0) :=
        fun u ↦ randomCacheRate2_swap_eq lam m hk₂ u s
      have hadj' : ∀ u : Fin (ℓ + 1), randomCacheRate2 lam m k k₂ s u u s =
          (if h12 : s.val + 1 = u.val then (n : ℝ) * (lam k / (m ⟨s.val, by omega⟩ : ℝ)) else 0) +
          (if h21 : u.val + 1 = s.val then (n : ℝ) * (lam k₂ / (m ⟨u.val, by omega⟩ : ℝ)) else 0) :=
        fun u ↦ randomCacheRate2_swap_eq lam m hk₂ s u
      have hin : (∑ s₁ : Fin (ℓ + 1), ∑ s₂ : Fin (ℓ + 1),
          if s₂ = s then randomCacheRate2 lam m k k₂ s₁ s s s₁ * x (k, s₁) * x (k₂, s) else 0) =
          (if hs0 : 0 < s.val then (n : ℝ) * (lam k / (m ⟨s.val - 1, by omega⟩ : ℝ)) *
            x (k, ⟨s.val - 1, by omega⟩) * x (k₂, s) else 0) +
          (if hsl : s.val < ℓ then (n : ℝ) * (lam k₂ / (m ⟨s.val, hsl⟩ : ℝ)) *
            x (k, ⟨s.val + 1, by omega⟩) * x (k₂, s) else 0) := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hadj, add_mul,
          Finset.sum_add_distrib]
        simp_rw [show ∀ (p : Prop) [Decidable p] (f : p → ℝ) (a b : ℝ),
          (dite p f fun _ ↦ 0) * a * b = dite p (fun h ↦ f h * a * b) fun _ ↦ 0
          by intros; split_ifs <;> ring]
        rw [cache_sum_dite_pred, cache_sum_dite_succ]
      have hout : (∑ s₁ : Fin (ℓ + 1), ∑ s₂ : Fin (ℓ + 1),
          if s₁ = s then randomCacheRate2 lam m k k₂ s s₂ s₂ s * x (k, s) * x (k₂, s₂) else 0) =
          (if hsl : s.val < ℓ then (n : ℝ) * (lam k / (m ⟨s.val, hsl⟩ : ℝ)) *
            x (k, s) * x (k₂, ⟨s.val + 1, by omega⟩) else 0) +
          (if hs0 : 0 < s.val then (n : ℝ) * (lam k₂ / (m ⟨s.val - 1, by omega⟩ : ℝ)) *
            x (k, s) * x (k₂, ⟨s.val - 1, by omega⟩) else 0) := by
        rw [Finset.sum_eq_single s (fun s₁ _ hs₁ ↦ by simp [hs₁]) (by simp)]
        simp only [↓reduceIte, hadj', add_mul, Finset.sum_add_distrib]
        simp_rw [show ∀ (p : Prop) [Decidable p] (f : p → ℝ) (a b : ℝ),
          (dite p f fun _ ↦ 0) * a * b = dite p (fun h ↦ f h * a * b) fun _ ↦ 0
          by intros; split_ifs <;> ring]
        rw [cache_sum_dite_succ, cache_sum_dite_pred]
      rw [hin, hout]; split_ifs <;> ring
  simp_rw [hpair, ← Finset.mul_sum, one_div, inv_mul_cancel_left₀ hn_ne, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hs0
    · let j : Fin ℓ := ⟨s.val - 1, by omega⟩
      have hcap : (∑ k₂ : Fin n, x (k₂, s)) = (m j : ℝ) := by
        rw [← (Fin.ext (by dsimp [j]; omega) : j.succ = s), hx_cap j]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcap]
      change (lam k / (m j : ℝ)) * x (k, ⟨s.val - 1, by omega⟩) * (m j : ℝ) - _ = _
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hm j))]
    · simp
  · split_ifs with hsl
    · let j : Fin ℓ := ⟨s.val, hsl⟩
      have hcap : (∑ k₂ : Fin n, x (k₂, ⟨s.val + 1, by omega⟩)) = (m j : ℝ) := hx_cap j
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcap]
      change _ - (lam k / (m j : ℝ)) * x (k, s) * (m j : ℝ) = _
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hm j))]
    · simp

/-- Per-object steady-state average approximation error
$\mathrm{Error}(\mathrm{method}) = \frac{1}{n} \sum_{k, s}
|\pi^{\mathrm{method}}_{(k, s)} - \pi^{\mathrm{exact}}_{(k, s)}|$
(`\label{eq:cache_error}`, Section 5.1). -/
def cacheMethodError (piMethod piExact : Fin n × Fin (ℓ + 1) → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (ℓ + 1), |piMethod (k, s) - piExact (k, s)|

/-- Definitional expansion of `cacheMethodError`. -/
theorem cacheMethodError_def (piMethod piExact : Fin n × Fin (ℓ + 1) → ℝ) :
    cacheMethodError piMethod piExact =
      (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (ℓ + 1), |piMethod (k, s) - piExact (k, s)| := rfl

@[simp] theorem cacheMethodError_self (pi : Fin n × Fin (ℓ + 1) → ℝ) :
    cacheMethodError pi pi = 0 := by simp [cacheMethodError]

/-- Symmetry `cacheMethodError pi₁ pi₂ = cacheMethodError pi₂ pi₁`. -/
theorem cacheMethodError_comm (pi₁ pi₂ : Fin n × Fin (ℓ + 1) → ℝ) :
    cacheMethodError pi₁ pi₂ = cacheMethodError pi₂ pi₁ := by
  simp_rw [cacheMethodError_def, abs_sub_comm]

/-- Nonnegativity $0 \le \mathrm{Error}(\mathrm{method})$ of `cacheMethodError`. -/
theorem cacheMethodError_nonneg (piMethod piExact : Fin n × Fin (ℓ + 1) → ℝ) :
    0 ≤ cacheMethodError piMethod piExact :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Triangle inequality for `cacheMethodError`. -/
theorem cacheMethodError_triangle (pi₁ pi₂ pi₃ : Fin n × Fin (ℓ + 1) → ℝ) :
    cacheMethodError pi₁ pi₃ ≤ cacheMethodError pi₁ pi₂ + cacheMethodError pi₂ pi₃ := by
  rw [cacheMethodError_def, cacheMethodError_def, cacheMethodError_def, ← mul_add,
    ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ ↦ abs_sub_le (pi₁ (k, s)) (pi₂ (k, s)) (pi₃ (k, s))

/-- On nonempty object populations ($n > 0$), `cacheMethodError piMethod piExact = 0` holds if and
only if `piMethod = piExact`. -/
theorem cacheMethodError_eq_zero_iff (hn : 0 < n)
    (piMethod piExact : Fin n × Fin (ℓ + 1) → ℝ) :
    cacheMethodError piMethod piExact = 0 ↔ piMethod = piExact := by
  have hc : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [cacheMethodError_def, mul_eq_zero, or_iff_right hc,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun s _ ↦ abs_nonneg _]
  refine ⟨fun h ↦ funext fun ⟨k, s⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
    abs_nonneg (piMethod (k, s') - piExact (k, s'))).mp (h k (Finset.mem_univ k))
  exact sub_eq_zero.mp (abs_eq_zero.mp (hk s (Finset.mem_univ s)))

end RandomCacheModel

/-! ### 2. Product-Form Stationary Distribution and Recurrence -/

section CacheStationary

variable {n ℓ : ℕ}

/-- Admissibility of a cache configuration `cfg : Fin n → Fin (ℓ + 1)` for list capacities `m`:
every cache list `j.succ` contains exactly `m j` objects (Appendix C.1). -/
def IsCacheAdmissible (m : Fin ℓ → ℕ) (cfg : Fin n → Fin (ℓ + 1)) : Prop :=
  ∀ j : Fin ℓ, (Finset.univ.filter fun k : Fin n ↦ cfg k = j.succ).card = m j

/-- Definitional expansion of `IsCacheAdmissible`. -/
theorem isCacheAdmissible_def (m : Fin ℓ → ℕ) (cfg : Fin n → Fin (ℓ + 1)) :
    IsCacheAdmissible m cfg =
      (∀ j : Fin ℓ, (Finset.univ.filter fun k : Fin n ↦ cfg k = j.succ).card = m j) := rfl

@[simp, grind =] theorem isCacheAdmissible_iff {m : Fin ℓ → ℕ} {cfg : Fin n → Fin (ℓ + 1)} :
    IsCacheAdmissible m cfg ↔
      ∀ j : Fin ℓ, (Finset.univ.filter fun k : Fin n ↦ cfg k = j.succ).card = m j := Iff.rfl

/-- Decidability of `IsCacheAdmissible m`. -/
instance instDecidablePredIsCacheAdmissible (m : Fin ℓ → ℕ) :
    DecidablePred (IsCacheAdmissible (n := n) m) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

private lemma card_univ_eq_sum_fibers {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) :
    Fintype.card α = ∑ b : β, (Finset.univ.filter fun a : α ↦ f a = b).card := by
  simpa using Finset.card_eq_sum_card_fiberwise
    (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)

private lemma isCacheAdmissible_comp_perm {m : Fin ℓ → ℕ} (cfg : Fin n → Fin (ℓ + 1))
    (σ : Equiv.Perm (Fin n)) :
    IsCacheAdmissible m (cfg ∘ σ) ↔ IsCacheAdmissible m cfg := by
  rw [isCacheAdmissible_iff, isCacheAdmissible_iff]
  refine forall_congr' fun j ↦ ?_
  simp_rw [Finset.card_filter, Function.comp_apply]
  rw [Equiv.sum_comp σ fun u ↦ if cfg u = j.succ then 1 else 0]

/-- Any `IsCacheAdmissible m` configuration satisfies $\sum_{j=1}^\ell m_j \le n$. -/
theorem sum_le_of_isCacheAdmissible {m : Fin ℓ → ℕ} {cfg : Fin n → Fin (ℓ + 1)}
    (h : IsCacheAdmissible m cfg) : ∑ j : Fin ℓ, m j ≤ n := by
  have hpart := card_univ_eq_sum_fibers cfg
  rw [Fintype.card_fin, Fin.sum_univ_succ] at hpart
  simp_rw [isCacheAdmissible_iff.mp h] at hpart; omega

/-- Whenever $\sum_{j=1}^\ell m_j \le n$, there exists an `IsCacheAdmissible m` configuration on
`Fin n` (Appendix C.1). -/
theorem exists_isCacheAdmissible {m : Fin ℓ → ℕ} (hm : ∑ j : Fin ℓ, m j ≤ n) :
    ∃ cfg : Fin n → Fin (ℓ + 1), IsCacheAdmissible m cfg := by
  induction ℓ with
  | zero => exact ⟨fun _ ↦ 0, fun j ↦ j.elim0⟩
  | succ ℓ ih =>
    rw [Fin.sum_univ_castSucc] at hm
    obtain ⟨cfg₀, hcfg₀⟩ := ih (Nat.le_trans (Nat.le_add_right _ _) hm)
    have hpart := card_univ_eq_sum_fibers cfg₀
    rw [Fintype.card_fin, Fin.sum_univ_succ] at hpart
    simp_rw [isCacheAdmissible_iff.mp hcfg₀] at hpart
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq
      (show m (Fin.last ℓ) ≤ (Finset.univ.filter fun k : Fin n ↦ cfg₀ k = 0).card by omega)
    refine ⟨fun k ↦ if k ∈ A then (Fin.last ℓ).succ else (cfg₀ k).castSucc, fun j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [show (Finset.univ.filter fun k : Fin n ↦
          (if k ∈ A then (Fin.last ℓ).succ else (cfg₀ k).castSucc) = (Fin.last ℓ).succ) = A by
        ext k; by_cases hkA : k ∈ A <;> simp [hkA], hA_card]
    · rw [show (Finset.univ.filter fun k : Fin n ↦
          (if k ∈ A then (Fin.last ℓ).succ else (cfg₀ k).castSucc) = i.castSucc.succ) =
          Finset.univ.filter fun k : Fin n ↦ cfg₀ k = i.succ by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_castSucc]
        by_cases hkA : k ∈ A
        · simp only [hkA, ↓reduceIte, (Finset.mem_filter.mp (hA_sub hkA)).2]
          exact iff_of_false (Fin.castSucc_ne_last i.succ).symm (Fin.succ_ne_zero i).symm
        · simp only [hkA, ↓reduceIte, Fin.castSucc_inj], hcfg₀ i]

/-- Unnormalized product-form weight $\prod_{k=1}^n \lambda_k^{S_k}$ of a cache configuration
(Appendix C.1). -/
def cacheWeight (lam : Fin n → ℝ) (cfg : Fin n → Fin (ℓ + 1)) : ℝ :=
  ∏ k : Fin n, (lam k) ^ (cfg k).val

/-- Definitional expansion of `cacheWeight`. -/
theorem cacheWeight_def (lam : Fin n → ℝ) (cfg : Fin n → Fin (ℓ + 1)) :
    cacheWeight lam cfg = ∏ k : Fin n, (lam k) ^ (cfg k).val := rfl

private lemma cacheWeight_comp_perm (lam : Fin n → ℝ) (cfg : Fin n → Fin (ℓ + 1))
    (σ : Equiv.Perm (Fin n)) :
    cacheWeight (lam ∘ σ) (cfg ∘ σ) = cacheWeight lam cfg := by
  rw [cacheWeight_def, cacheWeight_def]
  exact Equiv.prod_comp σ fun u ↦ (lam u) ^ (cfg u).val

/-- Nonnegativity of `cacheWeight` when all $\lambda_k \ge 0$. -/
theorem cacheWeight_nonneg {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (cfg : Fin n → Fin (ℓ + 1)) : 0 ≤ cacheWeight lam cfg :=
  Finset.prod_nonneg fun k _ ↦ pow_nonneg (hlam k) _

/-- Strict positivity of `cacheWeight` when all $\lambda_k > 0$. -/
theorem cacheWeight_pos {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    (cfg : Fin n → Fin (ℓ + 1)) : 0 < cacheWeight lam cfg :=
  Finset.prod_pos fun k _ ↦ pow_pos (hlam k) _

/-- Normalizing partition function $C(\mathbf{m}, n) = \sum_{\mathrm{cfg}\text{ admissible}}
\prod_{k=1}^n \lambda_k^{\mathrm{cfg}_k}$ (Appendix C.1). -/
def cacheNormConst (n : ℕ) (lam : Fin n → ℝ) (m : Fin ℓ → ℕ) : ℝ :=
  ∑ cfg : Fin n → Fin (ℓ + 1), if IsCacheAdmissible m cfg then cacheWeight lam cfg else 0

/-- Definitional expansion of `cacheNormConst`. -/
theorem cacheNormConst_def (n : ℕ) (lam : Fin n → ℝ) (m : Fin ℓ → ℕ) :
    cacheNormConst n lam m =
      ∑ cfg : Fin n → Fin (ℓ + 1), if IsCacheAdmissible m cfg then cacheWeight lam cfg else 0 :=
  rfl

/-- Nonnegativity of `cacheNormConst` when $\lambda_k \ge 0$. -/
theorem cacheNormConst_nonneg {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ) :
    0 ≤ cacheNormConst n lam m := by
  rw [cacheNormConst_def]; refine Finset.sum_nonneg fun cfg _ ↦ ?_
  split_ifs <;> [exact cacheWeight_nonneg hlam cfg; exact le_rfl]

/-- When $\sum_j m_j > n$, no admissible configuration exists and $C(\mathbf{m}, n) = 0$
(Appendix C.1). -/
theorem cacheNormConst_eq_zero_of_lt_sum (lam : Fin n → ℝ) {m : Fin ℓ → ℕ}
    (hm : n < ∑ j : Fin ℓ, m j) : cacheNormConst n lam m = 0 := by
  rw [cacheNormConst_def]
  exact Finset.sum_eq_zero fun cfg _ ↦
    ite_eq_right_iff.mpr fun hadm ↦ absurd (sum_le_of_isCacheAdmissible hadm) (not_le.mpr hm)

/-- For the zero capacity vector $\mathbf{m} = \mathbf{0}$, the unique admissible configuration is
the empty-cache configuration $\mathbf{S} = \mathbf{0}$ of weight $1$, so $C(\mathbf{0}, n) = 1$
(Appendix C.1). -/
@[simp] theorem cacheNormConst_zero (n : ℕ) (lam : Fin n → ℝ) :
    cacheNormConst n lam (0 : Fin ℓ → ℕ) = 1 := by
  rw [cacheNormConst_def, Finset.sum_eq_single (0 : Fin n → Fin (ℓ + 1)) (fun cfg _ hcfg ↦ ?_)
    (by simp)]
  · have hadm : IsCacheAdmissible (0 : Fin ℓ → ℕ) (0 : Fin n → Fin (ℓ + 1)) := fun j ↦ by
      simp [Fin.ext_iff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hadm h, cacheWeight_def]; simp
  · refine ite_eq_right_iff.mpr fun hadm ↦ absurd ?_ hcfg
    ext k; change (cfg k).val = 0; by_contra hk0
    let j : Fin ℓ := ⟨(cfg k).val - 1, by have := (cfg k).isLt; omega⟩
    have hj : cfg k = j.succ := Fin.ext (by dsimp [j]; omega)
    have hpos : 0 < (Finset.univ.filter fun u : Fin n ↦ cfg u = j.succ).card :=
      Finset.card_pos.mpr ⟨k, by simp [hj]⟩
    have hzero : (Finset.univ.filter fun u : Fin n ↦ cfg u = j.succ).card = 0 :=
      isCacheAdmissible_iff.mp hadm j
    omega

/-- Invariance of `cacheNormConst` under any permutation $\sigma$ of the object indices
(Appendix C.1). -/
theorem cacheNormConst_comp_perm (n : ℕ) (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    cacheNormConst n (lam ∘ σ) m = cacheNormConst n lam m := by
  rw [cacheNormConst_def, cacheNormConst_def]
  refine (Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin (ℓ + 1))))
    (fun cfg' ↦ if IsCacheAdmissible m cfg' then cacheWeight (lam ∘ σ) cfg' else 0)
    (fun cfg ↦ if IsCacheAdmissible m cfg then cacheWeight lam cfg else 0)
    fun cfg' ↦ ?_)
  have hcomp : cfg' = (cfg' ∘ σ.symm) ∘ σ := by ext u; simp
  conv_lhs => rw [hcomp]
  exact ite_congr (propext (isCacheAdmissible_comp_perm (cfg' ∘ σ.symm) σ))
    (fun _ ↦ cacheWeight_comp_perm lam (cfg' ∘ σ.symm) σ) (fun _ ↦ rfl)

/-- Strict positivity $0 < C(\mathbf{m}, n)$ whenever $\lambda_k > 0$ and $\sum_j m_j \le n$. -/
theorem cacheNormConst_pos {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k) {m : Fin ℓ → ℕ}
    (hm : ∑ j : Fin ℓ, m j ≤ n) : 0 < cacheNormConst n lam m := by
  obtain ⟨cfg₀, hcfg₀⟩ := exists_isCacheAdmissible hm
  rw [cacheNormConst_def]
  refine Finset.sum_pos' (fun cfg _ ↦ ?_) ⟨cfg₀, Finset.mem_univ cfg₀, ?_⟩
  · split_ifs <;> [exact cacheWeight_nonneg (fun k ↦ (hlam k).le) cfg; exact le_rfl]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcfg₀ h]; exact cacheWeight_pos hlam cfg₀

/-- Product-form stationary probability distribution $\pi(\mathrm{cfg})$ of the `RANDOM(m)` cache
model on admissible configurations (Appendix C.1). -/
def cacheStationaryDist (lam : Fin n → ℝ) (m : Fin ℓ → ℕ) (cfg : Fin n → Fin (ℓ + 1)) : ℝ :=
  if IsCacheAdmissible m cfg then cacheWeight lam cfg / cacheNormConst n lam m else 0

/-- Definitional expansion of `cacheStationaryDist`. -/
theorem cacheStationaryDist_def (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    (cfg : Fin n → Fin (ℓ + 1)) :
    cacheStationaryDist lam m cfg =
      if IsCacheAdmissible m cfg then cacheWeight lam cfg / cacheNormConst n lam m else 0 := rfl

private lemma cacheStationaryDist_comp_perm (lam : Fin n → ℝ) (m : Fin ℓ → ℕ)
    (cfg : Fin n → Fin (ℓ + 1)) (σ : Equiv.Perm (Fin n)) :
    cacheStationaryDist (lam ∘ σ) m (cfg ∘ σ) = cacheStationaryDist lam m cfg := by
  rw [cacheStationaryDist_def, cacheStationaryDist_def]
  exact ite_congr (propext (isCacheAdmissible_comp_perm cfg σ))
    (fun _ ↦ by rw [cacheWeight_comp_perm, cacheNormConst_comp_perm]) (fun _ ↦ rfl)

/-- Pointwise nonnegativity of `cacheStationaryDist` for $\lambda_k \ge 0$. -/
theorem cacheStationaryDist_nonneg {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ)
    (cfg : Fin n → Fin (ℓ + 1)) : 0 ≤ cacheStationaryDist lam m cfg := by
  rw [cacheStationaryDist_def]
  split_ifs <;> [exact div_nonneg (cacheWeight_nonneg hlam cfg) (cacheNormConst_nonneg hlam m);
    exact le_rfl]

/-- Probability normalization $\sum_{\mathrm{cfg}} \pi(\mathrm{cfg}) = 1$ whenever
$0 < C(\mathbf{m}, n)$ (Appendix C.1). -/
theorem sum_cacheStationaryDist_eq_one {lam : Fin n → ℝ} {m : Fin ℓ → ℕ}
    (hC : 0 < cacheNormConst n lam m) :
    ∑ cfg : Fin n → Fin (ℓ + 1), cacheStationaryDist lam m cfg = 1 := by
  have hrew : ∀ cfg : Fin n → Fin (ℓ + 1), cacheStationaryDist lam m cfg =
      (if IsCacheAdmissible m cfg then cacheWeight lam cfg else 0) / cacheNormConst n lam m :=
    fun cfg ↦ by rw [cacheStationaryDist_def]; split_ifs <;> simp
  simp_rw [hrew, ← Finset.sum_div, ← cacheNormConst_def]; exact div_self hC.ne'

private lemma measure_finset_sum_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Discrete stationary measure on `Fin n → Fin (ℓ + 1)` weighted by `cacheStationaryDist lam m`
(Appendix C.1). -/
def cacheStationaryMeasure (lam : Fin n → ℝ) (m : Fin ℓ → ℕ) :
    Measure (Fin n → Fin (ℓ + 1)) :=
  ∑ cfg : Fin n → Fin (ℓ + 1),
    ENNReal.ofReal (cacheStationaryDist lam m cfg) • Measure.dirac cfg

/-- Definitional expansion of `cacheStationaryMeasure`. -/
theorem cacheStationaryMeasure_def (lam : Fin n → ℝ) (m : Fin ℓ → ℕ) :
    cacheStationaryMeasure lam m =
      ∑ cfg : Fin n → Fin (ℓ + 1),
        ENNReal.ofReal (cacheStationaryDist lam m cfg) • Measure.dirac cfg := rfl

/-- `cacheStationaryMeasure lam m` is always a finite measure. -/
instance instIsFiniteMeasureCacheStationaryMeasure (lam : Fin n → ℝ) (m : Fin ℓ → ℕ) :
    IsFiniteMeasure (cacheStationaryMeasure lam m) := by
  rw [cacheStationaryMeasure_def]; refine ⟨?_⟩
  rw [measure_finset_sum_apply]; exact ENNReal.sum_lt_top.mpr fun cfg _ ↦ by simp

/-- Singleton mass `(cacheStationaryMeasure lam m).real {cfg}` recovers
`cacheStationaryDist lam m cfg` when $\lambda_k \ge 0$. -/
theorem cacheStationaryMeasure_real_singleton {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (m : Fin ℓ → ℕ) (cfg : Fin n → Fin (ℓ + 1)) :
    (cacheStationaryMeasure lam m).real {cfg} = cacheStationaryDist lam m cfg := by
  rw [measureReal_def, cacheStationaryMeasure_def, measure_finset_sum_apply,
    Finset.sum_eq_single cfg (fun c _ hc ↦ by simp [Ne.symm hc]) (by simp)]
  simp [ENNReal.toReal_ofReal (cacheStationaryDist_nonneg hlam m cfg)]

/-- `cacheStationaryMeasure lam m` is a probability measure whenever $\lambda_k \ge 0$ and
$0 < C(\mathbf{m}, n)$. -/
theorem isProbabilityMeasure_cacheStationaryMeasure {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    {m : Fin ℓ → ℕ} (hC : 0 < cacheNormConst n lam m) :
    IsProbabilityMeasure (cacheStationaryMeasure lam m) := by
  refine ⟨?_⟩; rw [cacheStationaryMeasure_def, measure_finset_sum_apply]
  simp_rw [show ∀ cfg : Fin n → Fin (ℓ + 1),
      (ENNReal.ofReal (cacheStationaryDist lam m cfg) • Measure.dirac cfg) Set.univ =
        ENNReal.ofReal (cacheStationaryDist lam m cfg) from fun _ ↦ by simp,
    ← ENNReal.ofReal_sum_of_nonneg fun cfg _ ↦ cacheStationaryDist_nonneg hlam m cfg,
    sum_cacheStationaryDist_eq_one hC, ENNReal.ofReal_one]

/-- Every nonzero transition rate of `randomCachePop` arises from swapping two distinct objects
between adjacent levels `j.castSucc` and `j.succ`. -/
theorem exists_swap_of_randomCachePop_configRate_ne_zero {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {cfg cfg' : Fin n → Fin (ℓ + 1)}
    (hrate : (randomCachePop lam hlam m).configRate cfg cfg' ≠ 0) :
    ∃ (k k₁ : Fin n) (j : Fin ℓ),
      k ≠ k₁ ∧ cfg k = j.castSucc ∧ cfg k₁ = j.succ ∧
        cfg' = Function.update (Function.update cfg k j.succ) k₁ j.castSucc := by
  have hne : cfg ≠ cfg' := fun h ↦ by subst h; exact hrate (by simp)
  rw [randomCachePop_configRate_of_ne lam hlam m hne] at hrate
  obtain ⟨u₁, -, hu₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrate
  obtain ⟨u₂, -, hu₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu₁
  split_ifs at hu₂ with hup
  · have hr2 : randomCacheRate2 lam m u₁ u₂ (cfg u₁) (cfg u₂) (cfg u₂) (cfg u₁) ≠ 0 :=
      fun h ↦ hu₂ (by rw [h, mul_zero])
    rw [randomCacheRate2_def] at hr2
    by_cases hu12 : u₁ = u₂
    · simp [hu12] at hr2
    · simp only [hu12, ne_eq, not_true_eq_false, or_self, ↓reduceIte] at hr2
      by_cases h12 : (cfg u₁).val + 1 = (cfg u₂).val
      · let j : Fin ℓ := ⟨(cfg u₁).val, by omega⟩
        have hj2 : cfg u₂ = j.succ := Fin.ext h12.symm
        exact ⟨u₁, u₂, j, hu12, rfl, hj2, by rw [← hup, hj2]; rfl⟩
      · simp only [h12, ↓reduceDIte] at hr2
        by_cases h21 : (cfg u₂).val + 1 = (cfg u₁).val
        · let j : Fin ℓ := ⟨(cfg u₂).val, by omega⟩
          have hj1 : cfg u₁ = j.succ := Fin.ext h21.symm
          exact ⟨u₂, u₁, j, Ne.symm hu12, rfl, hj1,
            by rw [← hup, hj1, Function.update_comm hu12]; rfl⟩
        · simp [h21] at hr2
  · exact absurd rfl hu₂

/-- Swapping the states of two objects preserves `IsCacheAdmissible m`. -/
theorem isCacheAdmissible_swap {m : Fin ℓ → ℕ} (cfg : Fin n → Fin (ℓ + 1)) (k k₁ : Fin n) :
    IsCacheAdmissible m (Function.update (Function.update cfg k (cfg k₁)) k₁ (cfg k)) ↔
      IsCacheAdmissible m cfg := by
  have hcomp : Function.update (Function.update cfg k (cfg k₁)) k₁ (cfg k) =
      cfg ∘ Equiv.swap k k₁ := by
    ext u; by_cases hu1 : u = k₁
    · subst hu1; simp
    · by_cases huk : u = k
      · subst huk; simp [Function.update_of_ne hu1]
      · simp [Function.update_of_ne hu1, Function.update_of_ne huk,
          Equiv.swap_apply_of_ne_of_ne huk hu1]
  rw [hcomp, isCacheAdmissible_comp_perm]

private lemma swap_detailed_balance_step (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (m : Fin ℓ → ℕ) {cfg cfg' : Fin n → Fin (ℓ + 1)} {k k₁ : Fin n} {j : Fin ℓ}
    (hne : k ≠ k₁) (hk : cfg k = j.castSucc) (hk₁ : cfg k₁ = j.succ)
    (hcfg' : cfg' = Function.update (Function.update cfg k j.succ) k₁ j.castSucc) :
    cacheWeight lam cfg * (randomCachePop lam hlam m).configRate cfg cfg' =
      cacheWeight lam cfg' * (randomCachePop lam hlam m).configRate cfg' cfg := by
  have hcfg'_k₁ : cfg' k₁ = j.castSucc := by simp [hcfg']
  have hcfg'_k : cfg' k = j.succ := by simp [hcfg', Function.update_of_ne hne]
  have hrev : cfg = Function.update (Function.update cfg' k₁ j.succ) k j.castSucc := by
    ext u; by_cases huk : u = k
    · subst huk; simp [hk]
    · by_cases huk₁ : u = k₁
      · subst huk₁; simp [Function.update_of_ne huk, hk₁]
      · simp [hcfg', Function.update_of_ne huk, Function.update_of_ne huk₁]
  have hr_fwd : (randomCachePop lam hlam m).configRate cfg cfg' = lam k / (m j : ℝ) := by
    rw [hcfg']; exact randomCachePop_configRate_swap lam hlam m cfg hne j hk hk₁
  have hr_bwd : (randomCachePop lam hlam m).configRate cfg' cfg = lam k₁ / (m j : ℝ) := by
    conv_lhs => rw [hrev]
    exact randomCachePop_configRate_swap lam hlam m cfg' hne.symm j hcfg'_k₁ hcfg'_k
  rw [hr_fwd, hr_bwd, cacheWeight_def, cacheWeight_def,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩)]
  have hrest : (∏ u ∈ (Finset.univ.erase k).erase k₁, lam u ^ (cfg' u).val) =
      ∏ u ∈ (Finset.univ.erase k).erase k₁, lam u ^ (cfg u).val :=
    Finset.prod_congr rfl fun u hu ↦ by
      simp [hcfg', Function.update_of_ne (Finset.ne_of_mem_erase hu),
        Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu))]
  rw [hrest, hk, hk₁, hcfg'_k, hcfg'_k₁, Fin.val_castSucc, Fin.val_succ, pow_succ, pow_succ]
  ring

/-- Unnormalized detailed balance
`cacheWeight lam cfg * K(cfg, cfg') = cacheWeight lam cfg' * K(cfg', cfg)` for the `RANDOM(m)`
cache Markov chain (Appendix C.1). -/
theorem cacheWeight_mul_randomCachePop_configRate_comm (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (m : Fin ℓ → ℕ) (cfg cfg' : Fin n → Fin (ℓ + 1)) :
    cacheWeight lam cfg * (randomCachePop lam hlam m).configRate cfg cfg' =
      cacheWeight lam cfg' * (randomCachePop lam hlam m).configRate cfg' cfg := by
  by_cases h1 : (randomCachePop lam hlam m).configRate cfg cfg' ≠ 0
  · obtain ⟨k, k₁, j, hne, hk, hk₁, hcfg'⟩ :=
      exists_swap_of_randomCachePop_configRate_ne_zero hlam h1
    exact swap_detailed_balance_step lam hlam m hne hk hk₁ hcfg'
  · push Not at h1
    by_cases h2 : (randomCachePop lam hlam m).configRate cfg' cfg ≠ 0
    · obtain ⟨k, k₁, j, hne, hk, hk₁, hcfg⟩ :=
        exists_swap_of_randomCachePop_configRate_ne_zero hlam h2
      exact (swap_detailed_balance_step lam hlam m hne hk hk₁ hcfg).symm
    · push Not at h2; rw [h1, h2, mul_zero, mul_zero]

/-- Normalized detailed balance
`cacheStationaryDist lam m cfg * K(cfg, cfg') = cacheStationaryDist lam m cfg' * K(cfg', cfg)`
for the `RANDOM(m)` cache Markov chain (Appendix C.1). -/
theorem cacheStationaryDist_mul_randomCachePop_configRate_comm (lam : Fin n → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ) (cfg cfg' : Fin n → Fin (ℓ + 1)) :
    cacheStationaryDist lam m cfg * (randomCachePop lam hlam m).configRate cfg cfg' =
      cacheStationaryDist lam m cfg' * (randomCachePop lam hlam m).configRate cfg' cfg := by
  have hstep : ∀ {c c' : Fin n → Fin (ℓ + 1)},
      (randomCachePop lam hlam m).configRate c c' ≠ 0 →
        cacheStationaryDist lam m c * (randomCachePop lam hlam m).configRate c c' =
          cacheStationaryDist lam m c' * (randomCachePop lam hlam m).configRate c' c :=
    fun {c c'} hr ↦ by
      obtain ⟨k, k₁, j, _, hk, hk₁, hEq⟩ :=
        exists_swap_of_randomCachePop_configRate_ne_zero hlam hr
      have hadm : IsCacheAdmissible m c ↔ IsCacheAdmissible m c' := by
        rw [hEq, show Function.update (Function.update c k j.succ) k₁ j.castSucc =
            Function.update (Function.update c k (c k₁)) k₁ (c k) by rw [hk, hk₁]]
        exact (isCacheAdmissible_swap c k k₁).symm
      rw [cacheStationaryDist_def, cacheStationaryDist_def]
      by_cases hc : IsCacheAdmissible m c
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
          ite_eq_left_iff.mpr fun h ↦ absurd (hadm.mp hc) h, div_mul_eq_mul_div,
          div_mul_eq_mul_div, cacheWeight_mul_randomCachePop_configRate_comm lam hlam m c c']
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc,
          ite_eq_right_iff.mpr fun h ↦ absurd (hadm.mpr h) hc, zero_mul, zero_mul]
  by_cases hr : (randomCachePop lam hlam m).configRate cfg cfg' ≠ 0
  · exact hstep hr
  · push Not at hr
    by_cases hr' : (randomCachePop lam hlam m).configRate cfg' cfg ≠ 0
    · exact (hstep hr').symm
    · push Not at hr'; rw [hr, hr', mul_zero, mul_zero]

/-- Reversibility (`ProbabilityTheory.IsJumpReversible`) of the `RANDOM(m)` configuration Markov
chain with respect to `cacheStationaryMeasure lam m` (Appendix C.1). -/
theorem isJumpReversible_randomCachePop {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (m : Fin ℓ → ℕ) :
    IsJumpReversible (cacheStationaryMeasure lam m) (randomCachePop lam hlam m).configRate := by
  intro cfg cfg' _
  rw [cacheStationaryMeasure_real_singleton hlam m cfg,
    cacheStationaryMeasure_real_singleton hlam m cfg']
  exact cacheStationaryDist_mul_randomCachePop_configRate_comm lam hlam m cfg cfg'

/-- Jump stationarity (`ProbabilityTheory.IsJumpInvariant`) of `cacheStationaryMeasure lam m` for
the `RANDOM(m)` configuration Markov chain (Appendix C.1). -/
theorem isJumpInvariant_randomCachePop {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (m : Fin ℓ → ℕ) :
    IsJumpInvariant (cacheStationaryMeasure lam m) (randomCachePop lam hlam m).configRate :=
  (isJumpReversible_randomCachePop hlam m).isJumpInvariant

/-- Semigroup expectation stationarity of `cacheStationaryDist lam m` under `ctmcExpect` at all
times `t : ℝ` (Appendix C.1). -/
theorem sum_cacheStationaryDist_mul_ctmcExpect {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (m : Fin ℓ → ℕ) (t : ℝ) (g : (Fin n → Fin (ℓ + 1)) → ℝ) :
    ∑ cfg : Fin n → Fin (ℓ + 1),
      cacheStationaryDist lam m cfg * (randomCachePop lam hlam m).ctmcExpect cfg t g =
    ∑ cfg : Fin n → Fin (ℓ + 1), cacheStationaryDist lam m cfg * g cfg := by
  have hint : ∀ f : (Fin n → Fin (ℓ + 1)) → ℝ, (∫ cfg, f cfg ∂cacheStationaryMeasure lam m) =
      ∑ cfg : Fin n → Fin (ℓ + 1), cacheStationaryDist lam m cfg * f cfg := fun f ↦ by
    simpa [smul_eq_mul, cacheStationaryMeasure_real_singleton hlam m] using
      integral_fintype (μ := cacheStationaryMeasure lam m) (f := f) Integrable.of_finite
  have hinv := (isJumpInvariant_randomCachePop hlam m).integral_jumpSemigroup t g
  rw [hint, hint] at hinv; simpa [HeterogeneousPopulation.ctmcExpect_def] using hinv

private lemma card_filter_snocCfg (cfg₀ : Fin n → Fin (ℓ + 1)) (s t : Fin (ℓ + 1)) :
    (Finset.univ.filter fun k : Fin (n + 1) ↦
      Fin.snoc (α := fun _ ↦ Fin (ℓ + 1)) cfg₀ s k = t).card =
      (Finset.univ.filter fun k : Fin n ↦ cfg₀ k = t).card + (if s = t then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_last]
  simp_rw [Fin.snoc_castSucc, ← Finset.card_filter]

private lemma cacheWeight_snocCfg (lam : Fin (n + 1) → ℝ) (cfg₀ : Fin n → Fin (ℓ + 1))
    (s : Fin (ℓ + 1)) :
    cacheWeight lam (Fin.snoc cfg₀ s) =
      (lam (Fin.last n)) ^ s.val * cacheWeight (lam ∘ Fin.castSucc) cfg₀ := by
  rw [cacheWeight_def, Fin.prod_univ_castSucc, Fin.snoc_last]
  simp_rw [Fin.snoc_castSucc]; rw [mul_comm, ← cacheWeight_def]; rfl

private lemma sum_cacheWeight_last_eq (lam : Fin (n + 1) → ℝ) (m : Fin ℓ → ℕ)
    (s : Fin (ℓ + 1)) :
    (∑ cfg : Fin (n + 1) → Fin (ℓ + 1),
      if cfg (Fin.last n) = s then
        if IsCacheAdmissible m cfg then cacheWeight lam cfg else 0
      else 0) =
    ∑ cfg₀ : Fin n → Fin (ℓ + 1),
      if IsCacheAdmissible m (Fin.snoc cfg₀ s) then cacheWeight lam (Fin.snoc cfg₀ s) else 0 := by
  let e : Fin (ℓ + 1) × (Fin n → Fin (ℓ + 1)) ≃ (Fin (n + 1) → Fin (ℓ + 1)) :=
    Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin (ℓ + 1)
  rw [← Fintype.sum_equiv e _ (fun cfg ↦
      if cfg (Fin.last n) = s then
        if IsCacheAdmissible m cfg then cacheWeight lam cfg else 0
      else 0) (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun cfg₀ _ ↦ ?_
  rw [Finset.sum_eq_single s (fun s' _ hs' ↦ ?_) (by simp)]
  · change (if Fin.snoc (α := fun _ ↦ Fin (ℓ + 1)) cfg₀ s (Fin.last n) = s then _ else 0) = _
    rw [Fin.snoc_last]; simp only [↓reduceIte]; rfl
  · change (if Fin.snoc (α := fun _ ↦ Fin (ℓ + 1)) cfg₀ s' (Fin.last n) = s then _ else 0) = 0
    rw [Fin.snoc_last]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs'

private lemma sum_cacheWeight_snoc_zero (lam : Fin (n + 1) → ℝ) (m : Fin ℓ → ℕ) :
    (∑ cfg₀ : Fin n → Fin (ℓ + 1),
      if IsCacheAdmissible m (Fin.snoc cfg₀ 0) then cacheWeight lam (Fin.snoc cfg₀ 0) else 0) =
    cacheNormConst n (lam ∘ Fin.castSucc) m := by
  rw [cacheNormConst_def]; refine Finset.sum_congr rfl fun cfg₀ _ ↦ ?_
  have hadm : IsCacheAdmissible m (Fin.snoc cfg₀ 0) ↔ IsCacheAdmissible m cfg₀ := by
    rw [isCacheAdmissible_iff, isCacheAdmissible_iff]
    exact forall_congr' fun j ↦ by
      rw [card_filter_snocCfg, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j),
        add_zero]
  by_cases h : IsCacheAdmissible m cfg₀
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hadm.mpr h) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h hn, cacheWeight_snocCfg]; simp
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hadm.mp hp) h,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

private lemma sum_cacheWeight_snoc_succ (lam : Fin (n + 1) → ℝ) (m : Fin ℓ → ℕ) (j : Fin ℓ) :
    (∑ cfg₀ : Fin n → Fin (ℓ + 1),
      if IsCacheAdmissible m (Fin.snoc cfg₀ j.succ) then
        cacheWeight lam (Fin.snoc cfg₀ j.succ)
      else 0) =
    if 1 ≤ m j then
      (lam (Fin.last n)) ^ (j.val + 1) *
        cacheNormConst n (lam ∘ Fin.castSucc) (Function.update m j (m j - 1))
    else 0 := by
  by_cases hmj : 1 ≤ m j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmj h, cacheNormConst_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun cfg₀ _ ↦ ?_
    have hadm : IsCacheAdmissible m (Fin.snoc cfg₀ j.succ) ↔
        IsCacheAdmissible (Function.update m j (m j - 1)) cfg₀ := by
      rw [isCacheAdmissible_iff, isCacheAdmissible_iff]
      refine forall_congr' fun i ↦ ?_
      rw [card_filter_snocCfg]
      by_cases hij : j = i
      · subst hij; simp only [↓reduceIte, Function.update_self]; omega
      · simp [show j.succ ≠ i.succ from fun h ↦ hij (Fin.succ_inj.mp h),
          Function.update_of_ne (Ne.symm hij)]
    by_cases h : IsCacheAdmissible (Function.update m j (m j - 1)) cfg₀
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hadm.mpr h) hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h hn, cacheWeight_snocCfg, Fin.val_succ]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hadm.mp hp) h,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp h, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmj]
    refine Finset.sum_eq_zero fun cfg₀ _ ↦ ite_eq_right_iff.mpr fun hadm ↦ ?_
    have hj := isCacheAdmissible_iff.mp hadm j
    rw [card_filter_snocCfg] at hj; simp only [↓reduceIte] at hj; omega

/-- Normalizing-constant recurrence
$C(\mathbf{m}, n + 1) = C(\mathbf{m}, n) + \sum_{j=1}^\ell \mathbf{1}_{\{m_j \ge 1\}}
\lambda_{n+1}^j C(\mathbf{m} - \mathbf{e}_j, n)$ (Appendix C.1). -/
theorem cacheNormConst_succ (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : Fin ℓ → ℕ) :
    cacheNormConst (n + 1) lam m =
      cacheNormConst n (lam ∘ Fin.castSucc) m +
        ∑ j : Fin ℓ, if 1 ≤ m j then
          (lam (Fin.last n)) ^ (j.val + 1) *
            cacheNormConst n (lam ∘ Fin.castSucc) (Function.update m j (m j - 1))
        else 0 := by
  have hpart : cacheNormConst (n + 1) lam m =
      ∑ s : Fin (ℓ + 1), ∑ cfg : Fin (n + 1) → Fin (ℓ + 1),
        if cfg (Fin.last n) = s then
          if IsCacheAdmissible m cfg then cacheWeight lam cfg else 0
        else 0 := by
    rw [Finset.sum_comm, cacheNormConst_def]; exact Finset.sum_congr rfl fun cfg _ ↦ by simp
  rw [hpart, Fin.sum_univ_succ, sum_cacheWeight_last_eq, sum_cacheWeight_snoc_zero]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_cacheWeight_last_eq, sum_cacheWeight_snoc_succ]

private lemma sum_cacheStationaryDist_last_eq (lam : Fin (n + 1) → ℝ) (m : Fin ℓ → ℕ)
    (s : Fin (ℓ + 1)) :
    (∑ cfg : Fin (n + 1) → Fin (ℓ + 1),
      if cfg (Fin.last n) = s then cacheStationaryDist lam m cfg else 0) =
    (∑ cfg₀ : Fin n → Fin (ℓ + 1),
      if IsCacheAdmissible m (Fin.snoc cfg₀ s) then cacheWeight lam (Fin.snoc cfg₀ s) else 0) /
      cacheNormConst (n + 1) lam m := by
  simp_rw [show ∀ cfg : Fin (n + 1) → Fin (ℓ + 1),
      (if cfg (Fin.last n) = s then cacheStationaryDist lam m cfg else 0) =
        (if cfg (Fin.last n) = s then
          if IsCacheAdmissible m cfg then cacheWeight lam cfg else 0
        else 0) / cacheNormConst (n + 1) lam m from fun cfg ↦ by
      rw [cacheStationaryDist_def]; split_ifs <;> simp,
    ← Finset.sum_div, sum_cacheWeight_last_eq]

/-- Exact stationary miss probability for the last object `Fin.last n` (state `0` outside the
cache, Appendix C.1). -/
theorem sum_cacheStationaryDist_last_zero (lam : Fin (n + 1) → ℝ) (m : Fin ℓ → ℕ) :
    (∑ cfg : Fin (n + 1) → Fin (ℓ + 1),
      if cfg (Fin.last n) = 0 then cacheStationaryDist lam m cfg else 0) =
    cacheNormConst n (lam ∘ Fin.castSucc) m / cacheNormConst (n + 1) lam m := by
  rw [sum_cacheStationaryDist_last_eq, sum_cacheWeight_snoc_zero]

/-- Exact stationary marginal probability $\pi^{\mathrm{exact}}_{n+1, j+1} =
\lambda_{n+1}^{j+1} C(\mathbf{m} - \mathbf{e}_{j+1}, n) / C(\mathbf{m}, n + 1)$ for object
`Fin.last n` to occupy cache list `j.succ` when $1 \le m_j$ (Appendix C.1). -/
theorem sum_cacheStationaryDist_last_succ (lam : Fin (n + 1) → ℝ) (m : Fin ℓ → ℕ) (j : Fin ℓ)
    (hmj : 1 ≤ m j) :
    (∑ cfg : Fin (n + 1) → Fin (ℓ + 1),
      if cfg (Fin.last n) = j.succ then cacheStationaryDist lam m cfg else 0) =
    (lam (Fin.last n)) ^ (j.val + 1) *
      cacheNormConst n (lam ∘ Fin.castSucc) (Function.update m j (m j - 1)) /
        cacheNormConst (n + 1) lam m := by
  rw [sum_cacheStationaryDist_last_eq, sum_cacheWeight_snoc_succ,
    ite_eq_left_iff.mpr fun h ↦ absurd hmj h]

private lemma sum_cacheStationaryDist_obj_eq_last (lam : Fin (n + 1) → ℝ) (m : Fin ℓ → ℕ)
    (k : Fin (n + 1)) (s : Fin (ℓ + 1)) :
    (∑ cfg : Fin (n + 1) → Fin (ℓ + 1),
      if cfg k = s then cacheStationaryDist lam m cfg else 0) =
    ∑ cfg' : Fin (n + 1) → Fin (ℓ + 1),
      if cfg' (Fin.last n) = s then
        cacheStationaryDist (lam ∘ Equiv.swap k (Fin.last n)) m cfg'
      else 0 := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap k (Fin.last n)
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin (ℓ + 1))))
    (fun cfg ↦ if cfg k = s then cacheStationaryDist lam m cfg else 0)
    (fun cfg' ↦ if cfg' (Fin.last n) = s then cacheStationaryDist (lam ∘ σ) m cfg' else 0)
    fun cfg ↦ ?_
  have hcomp : (Equiv.arrowCongr σ (Equiv.refl (Fin (ℓ + 1)))) cfg = cfg ∘ σ := by ext u; simp [σ]
  rw [hcomp, show (cfg ∘ σ) (Fin.last n) = cfg k by simp [σ], cacheStationaryDist_comp_perm]

/-- Exact stationary miss probability $\pi^{\mathrm{exact}}_{k, 0} =
C(\mathbf{m}, n) / C(\mathbf{m}, n + 1)$ for an arbitrary object `k : Fin (n + 1)` obtained by
transposing `k` with `Fin.last n` (Appendix C.1). -/
theorem sum_cacheStationaryDist_obj_zero (lam : Fin (n + 1) → ℝ) (m : Fin ℓ → ℕ)
    (k : Fin (n + 1)) :
    (∑ cfg : Fin (n + 1) → Fin (ℓ + 1),
      if cfg k = 0 then cacheStationaryDist lam m cfg else 0) =
    cacheNormConst n (lam ∘ Equiv.swap k (Fin.last n) ∘ Fin.castSucc) m /
      cacheNormConst (n + 1) lam m := by
  rw [sum_cacheStationaryDist_obj_eq_last, sum_cacheStationaryDist_last_zero,
    cacheNormConst_comp_perm, Function.comp_assoc]

/-- Exact stationary marginal probability $\pi^{\mathrm{exact}}_{k, j+1} =
\lambda_k^{j+1} C(\mathbf{m} - \mathbf{e}_{j+1}, n) / C(\mathbf{m}, n + 1)$ for an arbitrary object
`k : Fin (n + 1)` to occupy cache list `j.succ` when $1 \le m_j$, obtained by transposing `k` with
`Fin.last n` (`\label{eq:cache_exact}`, Appendix C.1). -/
theorem sum_cacheStationaryDist_obj_succ (lam : Fin (n + 1) → ℝ) (m : Fin ℓ → ℕ)
    (k : Fin (n + 1)) (j : Fin ℓ) (hmj : 1 ≤ m j) :
    (∑ cfg : Fin (n + 1) → Fin (ℓ + 1),
      if cfg k = j.succ then cacheStationaryDist lam m cfg else 0) =
    (lam k) ^ (j.val + 1) *
      cacheNormConst n (lam ∘ Equiv.swap k (Fin.last n) ∘ Fin.castSucc)
        (Function.update m j (m j - 1)) / cacheNormConst (n + 1) lam m := by
  rw [sum_cacheStationaryDist_obj_eq_last, sum_cacheStationaryDist_last_succ _ _ j hmj,
    cacheNormConst_comp_perm, Function.comp_assoc]; simp [Function.comp_apply]

/-- Concrete witness for the boundary convention remark in Appendix C.1: on $n = 2$ objects and
$\ell = 1$ cache list with $\mathbf{m} = (1)$ and strictly positive popularities
$\boldsymbol{\lambda} = (1, 2)$, the zero-capacity base constant is $C(\mathbf{0}, 1) = 1 \ne 0$
and $C((1), 2) = 3$, whereas replacing $C(\mathbf{0}, 1)$ by $0$ in the one-step recurrence gives
$1 \ne 3$. -/
theorem errata_cacheNormConst_zero_counterexample :
    let lam : Fin 2 → ℝ := ![1, 2]
    let m : Fin 1 → ℕ := ![1]
    (∀ k, 0 < lam k) ∧ (∑ j : Fin 1, m j ≤ 2) ∧
      cacheNormConst 1 (lam ∘ Fin.castSucc) (0 : Fin 1 → ℕ) = 1 ∧
      cacheNormConst 1 (lam ∘ Fin.castSucc) (0 : Fin 1 → ℕ) ≠ 0 ∧
      cacheNormConst 2 lam m = 3 ∧
      cacheNormConst 1 (lam ∘ Fin.castSucc) m + (lam (Fin.last 1)) ^ 1 * 0 = 1 ∧
      cacheNormConst 1 (lam ∘ Fin.castSucc) m + (lam (Fin.last 1)) ^ 1 * 0 ≠
        cacheNormConst 2 lam m := by
  intro lam m
  have hlam : ∀ k, 0 < lam k := fun k ↦ by fin_cases k <;> norm_num [lam]
  have hc0 : cacheNormConst 1 (lam ∘ Fin.castSucc) (0 : Fin 1 → ℕ) = 1 :=
    cacheNormConst_zero 1 (lam ∘ Fin.castSucc)
  have hupd : Function.update m 0 (m 0 - 1) = (0 : Fin 1 → ℕ) := by ext j; fin_cases j; simp [m]
  have hm0 : 1 ≤ m 0 := by simp [m]
  have hc1_m : cacheNormConst 1 (lam ∘ Fin.castSucc) m = 1 := by
    rw [cacheNormConst_succ 0 (lam ∘ Fin.castSucc) m,
      cacheNormConst_eq_zero_of_lt_sum _ (by decide), Fin.sum_univ_one,
      ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hupd, cacheNormConst_zero,
      show (lam ∘ Fin.castSucc) (Fin.last 0) = 1 by simp [lam, Fin.last]]; norm_num
  have hc2_m : cacheNormConst 2 lam m = 3 := by
    rw [cacheNormConst_succ 1 lam m, hc1_m, Fin.sum_univ_one,
      ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hupd, hc0,
      show lam (Fin.last 1) = 2 by simp [lam, Fin.last]]; norm_num
  exact ⟨hlam, by decide, hc0, by norm_num [hc0], hc2_m, by rw [hc1_m]; ring,
    by rw [hc1_m, hc2_m]; norm_num⟩

end CacheStationary

end Papers.arxiv_2111_01594
