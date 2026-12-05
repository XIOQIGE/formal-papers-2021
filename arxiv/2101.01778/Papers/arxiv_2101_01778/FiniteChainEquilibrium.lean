module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Spatial Parrondo games and
   an interacting particle system", arXiv:2101.01778, https://arxiv.org/abs/2101.01778. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_01778.Defs

/-!
# Finite-Volume Markov Chains, Unichain Ergodicity, and Equilibrium Mean Profit `\eqref{mean-limit}`

This module formalizes the finite-volume Markov chain properties from Section 3
(``) of Choi (2021):
1. Row-stochasticity of the one-step transition matrices $\mathbf{P}_{A'}$, $\mathbf{P}_B$, and
   $\mathbf{P}_{C'}$ on $\Sigma_N$.
2. Unichain ergodicity (`Matrix.IsUnichain`) of $\mathbf{P}_{C'}$ for every $N \ge 3$,
   $\gamma \in (0, 1)$, and $p_m \in [0, 1]$, guaranteeing a unique stationary probability
   distribution $\pi^N$.
3. Cyclic shift-invariance of $\pi^N$ (`shift_invariant_stationary_transMatCPrime`) and the exact
   two-dimensional marginal formula `\eqref{mean-limit}` (lines 376–377) for
   $\mu^N_{(\gamma, 1 - \gamma)'}$.

## Main declarations

- `Papers.arxiv_2101_01778.isStochasticMatrix_transMatAPrime`,
  `Papers.arxiv_2101_01778.isStochasticMatrix_transMatB`,
  `Papers.arxiv_2101_01778.isStochasticMatrix_transMatCPrime`: stochasticity of the one-step
  transition matrices on $\Sigma_N$.
- `Papers.arxiv_2101_01778.isUnichain_transMatCPrime`: unichain ergodicity of $\mathbf{P}_{C'}$
  on $\Sigma_N$ for $N \ge 3$ and $\gamma \in (0, 1)$.
- `Papers.arxiv_2101_01778.shiftConfig`,
  `Papers.arxiv_2101_01778.shift_invariant_stationary_transMatCPrime`: cyclic shift invariance
  of the unique stationary distribution $\pi^N$.
- `Papers.arxiv_2101_01778.expected_profit_eq_meanProfitRandomFin`: exact marginal formula
  `\eqref{mean-limit}` for $\mu^N_{(\gamma, 1 - \gamma)'}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`):
- Section 1 & 3 (lines 84–99, 314–325): `isStochasticMatrix_transMatAPrime`,
  `isStochasticMatrix_transMatB`, `isStochasticMatrix_transMatCPrime`.
- Section 3 `` (lines 374–382): `isUnichain_transMatCPrime`,
  `shift_invariant_stationary_transMatCPrime`, `expected_profit_eq_meanProfitRandomFin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01778

open MeasureTheory ProbabilityTheory

noncomputable section

/-! ### Stochasticity and unichain ergodicity of the finite-volume Markov chains -/

section FiniteChainAndMeanLimit

/-- $\mathbf{P}_{A'}$ is a row-stochastic matrix on $\Sigma_N$ whenever $1 \le N$. -/
theorem isStochasticMatrix_transMatAPrime {N : ℕ} (hN : 1 ≤ N) :
    IsStochasticMatrix (transMatAPrime N) := by
  rw [isStochasticMatrix_iff]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun η ξ ↦ ?_, fun η ↦ ?_⟩
  · rw [transMatAPrime_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ ?_)
    split_ifs <;> positivity
  · simp only [transMatAPrime_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsum1 : ∀ a : Bool,
        (∑ ξ : PlayerSite N → Bool, ∑ x : PlayerSite N,
          if transferFin N x a η = ξ then (1 : ℝ) else 0) = (N : ℝ) := by
      intro a
      rw [Finset.sum_comm]
      simp [card_playerFinset hN]
    rw [hsum1 false, hsum1 true]
    field_simp
    ring

/-- $\mathbf{P}_B$ is a row-stochastic matrix on $\Sigma_N$ whenever $1 \le N$ and
$p_m \in [0, 1]$ for all $m \in \{0, 1, 2, 3\}$. -/
theorem isStochasticMatrix_transMatB {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 1 ≤ N) :
    IsStochasticMatrix (transMatB p N) := by
  rw [isStochasticMatrix_iff]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrate : ∀ x η, rateBFin p N x η ∈ Set.Icc (0 : ℝ) 1 := by
    intro x η
    rw [rateBFin_apply]
    have hm := hp (neighborCodeFin N x η)
    split_ifs <;> constructor <;> linarith [hm.1, hm.2]
  refine ⟨fun η ξ ↦ ?_, fun η ↦ ?_⟩
  · rw [transMatB_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ ?_)
    have hr := hrate x η
    refine add_nonneg (mul_nonneg (by linarith [hr.2]) ?_) (mul_nonneg hr.1 ?_) <;>
      split_ifs <;> norm_num
  · simp only [transMatB_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsum1 : (∑ ξ : PlayerSite N → Bool, ∑ x : PlayerSite N,
        (1 - rateBFin p N x η) * (if η = ξ then 1 else 0)) =
        ∑ x : PlayerSite N, (1 - rateBFin p N x η) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp
    have hsum2 : (∑ ξ : PlayerSite N → Bool, ∑ x : PlayerSite N,
        rateBFin p N x η * (if flipAt x η = ξ then 1 else 0)) =
        ∑ x : PlayerSite N, rateBFin p N x η := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    simp [card_playerFinset hN]
    field_simp

/-- $\mathbf{P}_{C'} = \gamma \mathbf{P}_{A'} + (1 - \gamma) \mathbf{P}_B$ is row-stochastic
whenever $1 \le N$, $\gamma \in [0, 1]$, and $p_m \in [0, 1]$. -/
theorem isStochasticMatrix_transMatCPrime {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    IsStochasticMatrix (transMatCPrime p γ N) := by
  have hA := (isStochasticMatrix_iff _).mp (isStochasticMatrix_transMatAPrime hN)
  have hB := (isStochasticMatrix_iff _).mp (isStochasticMatrix_transMatB hp hN)
  rw [isStochasticMatrix_iff]
  refine ⟨fun η ξ ↦ ?_, fun η ↦ ?_⟩
  · rw [transMatCPrime_apply]
    exact add_nonneg (mul_nonneg hγ.1 (hA.1 η ξ)) (mul_nonneg (by linarith [hγ.2]) (hB.1 η ξ))
  · simp only [transMatCPrime_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hA.2 η, hB.2 η]
    ring

private def singleOneConfig (N : ℕ) : PlayerSite N → Bool :=
  fun z ↦ decide (z.1 = 0)

private theorem iter_circSucc_to_right {N : ℕ} (x : PlayerSite N) :
    ∀ (d : ℕ), rightIndex N - x.1 = (d : ℤ) →
      ((circSucc N)^[d] x).1 = rightIndex N := by
  intro d
  induction d generalizing x with
  | zero =>
    intro hd
    change x.1 = rightIndex N
    omega
  | succ d ih =>
    intro hd
    have hx := (mem_playerFinset_iff N x.1).mp x.2
    have hne : x.1 ≠ rightIndex N := by omega
    rw [Function.iterate_succ_apply]
    refine ih (circSucc N x) ?_
    rw [circSucc_val_of_ne x hne]
    omega

private theorem iter_circSucc_from_left {N : ℕ} (hN : 1 ≤ N) (y : PlayerSite N) :
    ∀ (d : ℕ), y.1 - leftIndex N = (d : ℤ) →
      ((circSucc N)^[d] ⟨leftIndex N, (mem_playerFinset_iff N (leftIndex N)).mpr
        ⟨le_rfl,
         by have := leftIndex_nonpos hN; have := rightIndex_nonneg hN; omega⟩⟩).1 = y.1 := by
  intro d
  induction d generalizing y with
  | zero =>
    intro hd
    change leftIndex N = y.1
    omega
  | succ d ih =>
    intro hd
    have hy := (mem_playerFinset_iff N y.1).mp y.2
    let y0 : PlayerSite N := ⟨y.1 - 1, (mem_playerFinset_iff N (y.1 - 1)).mpr
      ⟨by omega, by omega⟩⟩
    have hy0 : ((circSucc N)^[d] ⟨leftIndex N, (mem_playerFinset_iff N (leftIndex N)).mpr
        ⟨le_rfl, by have := leftIndex_nonpos hN; have := rightIndex_nonneg hN; omega⟩⟩).1 = y0.1 :=
      ih y0 (by dsimp [y0]; omega)
    rw [Function.iterate_succ_apply']
    have hsub : (circSucc N)^[d] ⟨leftIndex N, (mem_playerFinset_iff N (leftIndex N)).mpr
        ⟨le_rfl, by have := leftIndex_nonpos hN; have := rightIndex_nonneg hN; omega⟩⟩ = y0 :=
      Subtype.ext hy0
    rw [hsub, circSucc_val_of_ne y0 (by dsimp [y0]; omega)]
    dsimp [y0]
    omega

private theorem exists_iter_circSucc_eq {N : ℕ} (hN : 1 ≤ N) (x y : PlayerSite N) :
    ∃ k : ℕ, (circSucc N)^[k] x = y := by
  have hx := (mem_playerFinset_iff N x.1).mp x.2
  have hy := (mem_playerFinset_iff N y.1).mp y.2
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : ℕ, rightIndex N - x.1 = (d₁ : ℤ) :=
    ⟨(rightIndex N - x.1).toNat, by omega⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂ : ℕ, y.1 - leftIndex N = (d₂ : ℤ) :=
    ⟨(y.1 - leftIndex N).toNat, by omega⟩
  refine ⟨d₂ + 1 + d₁, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
  have h1 : (circSucc N)^[d₁] x =
      ⟨rightIndex N, (mem_playerFinset_iff N (rightIndex N)).mpr
        ⟨by have := leftIndex_nonpos hN; have := rightIndex_nonneg hN; omega, le_rfl⟩⟩ :=
    Subtype.ext (iter_circSucc_to_right x d₁ hd₁)
  rw [h1]
  have h2 : circSucc N ⟨rightIndex N, (mem_playerFinset_iff N (rightIndex N)).mpr
      ⟨by have := leftIndex_nonpos hN; have := rightIndex_nonneg hN; omega, le_rfl⟩⟩ =
      ⟨leftIndex N, (mem_playerFinset_iff N (leftIndex N)).mpr
        ⟨le_rfl, by have := leftIndex_nonpos hN; have := rightIndex_nonneg hN; omega⟩⟩ := by
    ext; exact circSucc_val_of_eq _ rfl
  rw [h2]
  exact Subtype.ext (iter_circSucc_from_left hN y d₂ hd₂)

private theorem transMatCPrime_pos_of_transferFin_true {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {N : ℕ} (hN : 3 ≤ N) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    0 < transMatCPrime p γ N η (transferFin N x true η) := by
  have hStochB := (isStochasticMatrix_iff _).mp (isStochasticMatrix_transMatB hp (by omega : 1 ≤ N))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA : 0 < transMatAPrime N η (transferFin N x true η) := by
    rw [transMatAPrime_apply]
    refine mul_pos (by positivity) ?_
    refine Finset.sum_pos' (fun y _ ↦ by split_ifs <;> positivity) ⟨x, Finset.mem_univ x, ?_⟩
    exact add_pos_of_nonneg_of_pos (by split_ifs <;> norm_num) (by simp)
  rw [transMatCPrime_apply]
  exact add_pos_of_pos_of_nonneg (mul_pos hγ0 hA) (mul_nonneg (by linarith) (hStochB.1 η _))

private theorem pow_transMatCPrime_nonneg {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {N : ℕ} (hN : 3 ≤ N) (n : ℕ) (η ξ : PlayerSite N → Bool) :
    0 ≤ (transMatCPrime p γ N ^ n) η ξ := by
  have hStoch := (isStochasticMatrix_iff _).mp
    (isStochasticMatrix_transMatCPrime hp ⟨by linarith, by linarith⟩ (by omega : 1 ≤ N))
  induction n generalizing η ξ with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun ζ _ ↦ mul_nonneg (ih η ζ) (hStoch.1 ζ ξ)

private theorem pow_transMatCPrime_pos_trans {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {N : ℕ} (hN : 3 ≤ N) {m n : ℕ} {η ζ ξ : PlayerSite N → Bool}
    (h1 : 0 < (transMatCPrime p γ N ^ m) η ζ)
    (h2 : 0 < (transMatCPrime p γ N ^ n) ζ ξ) :
    0 < (transMatCPrime p γ N ^ (m + n)) η ξ := by
  rw [pow_add, Matrix.mul_apply]
  refine Finset.sum_pos' (fun ω _ ↦ mul_nonneg
    (pow_transMatCPrime_nonneg hp hγ0 hγ1 hN m η ω)
    (pow_transMatCPrime_nonneg hp hγ0 hγ1 hN n ω ξ))
    ⟨ζ, Finset.mem_univ ζ, mul_pos h1 h2⟩

private def trueCount {N : ℕ} (η : PlayerSite N → Bool) : ℕ :=
  (Finset.univ.filter fun x : PlayerSite N ↦ η x = true).card

private theorem transferFin_true_single_shift {N : ℕ} (hN : 3 ≤ N) (x : PlayerSite N) :
    transferFin N x true (fun z ↦ decide (z = x)) = fun z ↦ decide (z = circSucc N x) := by
  ext z
  rw [transferFin_true_apply hN]
  by_cases hz1 : z = x
  · subst hz1; simp [(circSucc_ne_self hN z).symm]
  · by_cases hz2 : z = circSucc N x
    · subst hz2; simp [hz1]
    · simp [hz1, hz2]

private theorem reaches_singleOne_of_single {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {N : ℕ} (hN : 3 ≤ N) (x : PlayerSite N) :
    ∃ n : ℕ, 0 < (transMatCPrime p γ N ^ n) (fun z ↦ decide (z = x)) (singleOneConfig N) := by
  let x₀ : PlayerSite N := ⟨0, (mem_playerFinset_iff N 0).mpr
    ⟨leftIndex_nonpos (by omega), rightIndex_nonneg (by omega)⟩⟩
  have hsingle0 : (fun z : PlayerSite N ↦ decide (z = x₀)) = singleOneConfig N := by
    ext z; simp [singleOneConfig, x₀, Subtype.ext_iff]
  obtain ⟨k, hk⟩ := exists_iter_circSucc_eq (by omega : 1 ≤ N) x x₀
  have hstep : ∀ (m : ℕ) (y : PlayerSite N),
      0 < (transMatCPrime p γ N ^ m) (fun z ↦ decide (z = y))
        (fun z ↦ decide (z = (circSucc N)^[m] y)) := by
    intro m
    induction m with
    | zero =>
      intro y
      rw [Function.iterate_zero_apply, pow_zero, Matrix.one_apply_eq]
      norm_num
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply, show m + 1 = 1 + m by omega]
      refine pow_transMatCPrime_pos_trans hp hγ0 hγ1 hN (m := 1) (n := m) ?_ (ih (circSucc N y))
      rw [pow_one, ← transferFin_true_single_shift hN y]
      exact transMatCPrime_pos_of_transferFin_true hp hγ0 hγ1 hN y _
  refine ⟨k, ?_⟩
  rw [← hsingle0, ← hk]
  exact hstep k x

private theorem exists_reaches_smaller_trueCount {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {N : ℕ} (hN : 3 ≤ N) (η : PlayerSite N → Bool) (hw : 2 ≤ trueCount η) :
    ∃ (n : ℕ) (η' : PlayerSite N → Bool),
      trueCount η' < trueCount η ∧ 0 < (transMatCPrime p γ N ^ n) η η' := by
  have hgt : 1 < (Finset.univ.filter fun x : PlayerSite N ↦ η x = true).card := by
    change 2 ≤ (Finset.univ.filter fun x : PlayerSite N ↦ η x = true).card at hw
    omega
  obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_filter] at hx hz
  obtain ⟨k, hk⟩ := exists_iter_circSucc_eq (by omega : 1 ≤ N) x z
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Function.iterate_zero_apply] at hk
    exact hxz hk
  suffices h : ∀ (d : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool),
      0 < d → η x = true → η ((circSucc N)^[d] x) = true → ((circSucc N)^[d] x) ≠ x →
      ∃ (n : ℕ) (η' : PlayerSite N → Bool),
        trueCount η' < trueCount η ∧ 0 < (transMatCPrime p γ N ^ n) η η' from
    h k x η hkpos hx.2 (hk ▸ hz.2) (hk ▸ hxz.symm)
  intro d
  induction d with
  | zero => intro _ _ hd; omega
  | succ d ih =>
    intro x η _ hxtrue hztrue hne
    by_cases hsucc : η (circSucc N x) = true
    · refine ⟨1, transferFin N x true η, ?_, ?_⟩
      · have hsub : (Finset.univ.filter fun y : PlayerSite N ↦ transferFin N x true η y = true) ⊂
            (Finset.univ.filter fun y : PlayerSite N ↦ η y = true) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter, transferFin_true_apply hN] at hy
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ y, ?_⟩
            rcases hy with ⟨_, hyval⟩
            split_ifs at hyval with hy1 hy2
            · subst hy2; exact hsucc
            · exact hyval
          · have hmem : x ∈ Finset.univ.filter (fun y : PlayerSite N ↦ η y = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxtrue⟩
            rw [← heq, Finset.mem_filter, transferFin_true_apply hN] at hmem
            simp at hmem
        exact Finset.card_lt_card hsub
      · rw [pow_one]
        exact transMatCPrime_pos_of_transferFin_true hp hγ0 hγ1 hN x η
    · have hdpos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        rw [Function.iterate_one] at hztrue
        exact hsucc hztrue
      have hne1 : circSucc N x ≠ x := circSucc_ne_self hN x
      have hne2 : (circSucc N)^[d + 1] x ≠ circSucc N x := by
        intro heq
        rw [heq] at hztrue
        exact hsucc hztrue
      have hstep : transferFin N x true η ((circSucc N)^[d] (circSucc N x)) = true := by
        rw [transferFin_true_apply hN, ← Function.iterate_succ_apply]
        simp only [hne, ↓reduceIte, hne2, hztrue]
      have hstep_succ : transferFin N x true η (circSucc N x) = true := by
        rw [transferFin_true_apply hN]
        simp [hne1]
      have hcard_eq : trueCount (transferFin N x true η) = trueCount η := by
        unfold trueCount
        have h1 : (Finset.univ.filter fun y : PlayerSite N ↦ transferFin N x true η y = true) =
            insert (circSucc N x)
              ((Finset.univ.filter fun y : PlayerSite N ↦ η y = true).erase x) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, transferFin_true_apply hN]
          by_cases hyx : y = x
          · subst hyx; simp [hne1.symm]
          · by_cases hys : y = circSucc N x
            · subst hys; simp [hyx]
            · simp [hyx, hys]
        rw [h1, Finset.card_insert_of_notMem, Finset.card_erase_add_one]
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxtrue⟩
        · simp [hsucc]
      obtain ⟨n, η', hlt, hpos⟩ := ih (circSucc N x) (transferFin N x true η)
        hdpos hstep_succ hstep (by rw [← Function.iterate_succ_apply]; exact hne2)
      refine ⟨1 + n, η', by omega, ?_⟩
      refine pow_transMatCPrime_pos_trans hp hγ0 hγ1 hN (m := 1) (n := n) ?_ hpos
      rw [pow_one]
      exact transMatCPrime_pos_of_transferFin_true hp hγ0 hγ1 hN x η

/-- For every $N \ge 3$, $\gamma \in (0, 1)$, and $p_m \in [0, 1]$, the $N$-player random-mixture
Markov chain $\mathbf{P}_{C'}$ is unichain (`Matrix.IsUnichain`), hence admits a unique
stationary probability distribution $\pi^N$. -/
theorem isUnichain_transMatCPrime {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {N : ℕ} (hN : 3 ≤ N) :
    (transMatCPrime p γ N).IsUnichain := by
  have hStoch := isStochasticMatrix_transMatCPrime hp ⟨by linarith, by linarith⟩ (by omega : 1 ≤ N)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨singleOneConfig N, fun η ↦ ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, trueCount η = w := ⟨trueCount η, rfl⟩
  induction w using Nat.strong_induction_on generalizing η with
  | _ w ih =>
    rcases Nat.lt_trichotomy w 1 with hw0 | hw1 | hw2
    · have hwzero : trueCount η = 0 := by omega
      have hfalse : η = fun _ ↦ false := by
        ext z
        by_contra htrue
        have hmem : z ∈ Finset.univ.filter (fun y : PlayerSite N ↦ η y = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, Bool.not_eq_false _ |>.mp htrue⟩
        have hpos := Finset.card_pos.mpr ⟨z, hmem⟩
        unfold trueCount at hwzero
        omega
      let x₀ : PlayerSite N := ⟨0, (mem_playerFinset_iff N 0).mpr
        ⟨leftIndex_nonpos (by omega), rightIndex_nonneg (by omega)⟩⟩
      let xPred : PlayerSite N := circPred N x₀
      have htr : transferFin N xPred true η = singleOneConfig N := by
        ext z
        rw [hfalse, transferFin_true_apply hN]
        have hsucc_pred : circSucc N xPred = x₀ := circSucc_circPred N x₀
        have hne_pred : x₀ ≠ xPred := (circPred_ne_self hN x₀).symm
        by_cases hz : z = xPred
        · subst z
          have hxp0 : xPred.1 ≠ 0 := fun h0 ↦ hne_pred (Subtype.ext h0.symm)
          simp only [singleOneConfig, ↓reduceIte]
          exact (decide_eq_false hxp0).symm
        · by_cases hz0 : z = x₀
          · subst z
            have hx0_ne : x₀ ≠ xPred := hne_pred
            have hx0_val : x₀.1 = 0 := rfl
            simp only [singleOneConfig, hsucc_pred, hx0_ne, ↓reduceIte, hx0_val, decide_true]
          · have hzv : z.1 ≠ 0 := fun h0 ↦ hz0 (Subtype.ext h0)
            simp only [singleOneConfig, hsucc_pred, hz, hz0, ↓reduceIte]
            exact (decide_eq_false hzv).symm
      refine ⟨1, ?_⟩
      rw [pow_one, ← htr]
      exact transMatCPrime_pos_of_transferFin_true hp hγ0 hγ1 hN xPred η
    · have hwone : trueCount η = 1 := hw ▸ hw1
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hwone
      have hη : η = fun z ↦ decide (z = x) := by
        ext z
        have hmem : z ∈ Finset.univ.filter (fun y : PlayerSite N ↦ η y = true) ↔ z = x := by
          rw [hx, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hz : η z <;> simp_all
      rw [hη]
      exact reaches_singleOne_of_single hp hγ0 hγ1 hN x
    · obtain ⟨n, η', hlt, hpos⟩ := exists_reaches_smaller_trueCount hp hγ0 hγ1 hN η
        (by omega : 2 ≤ trueCount η)
      obtain ⟨m, hm⟩ := ih (trueCount η') (hw ▸ hlt) η' rfl
      exact ⟨n + m, pow_transMatCPrime_pos_trans hp hγ0 hγ1 hN hpos hm⟩

/-- Cyclic shift map on $\Sigma_N$: $(\sigma \eta)(x) := \eta(x + 1)$. -/
def shiftConfig (N : ℕ) (η : PlayerSite N → Bool) : PlayerSite N → Bool :=
  fun x ↦ η (circSucc N x)

private theorem shiftConfig_apply (N : ℕ) (η : PlayerSite N → Bool) (x : PlayerSite N) :
    shiftConfig N η x = η (circSucc N x) := rfl

private def unshiftConfig (N : ℕ) (η : PlayerSite N → Bool) : PlayerSite N → Bool :=
  fun x ↦ η (circPred N x)

private theorem shiftConfig_unshiftConfig (N : ℕ) (η : PlayerSite N → Bool) :
    shiftConfig N (unshiftConfig N η) = η := by
  ext x; simp [shiftConfig, unshiftConfig]

private theorem unshiftConfig_shiftConfig (N : ℕ) (η : PlayerSite N → Bool) :
    unshiftConfig N (shiftConfig N η) = η := by
  ext x; simp [shiftConfig, unshiftConfig]

private theorem shiftConfig_transferFin {N : ℕ} (hN : 3 ≤ N) (x : PlayerSite N) (a : Bool)
    (η : PlayerSite N → Bool) :
    shiftConfig N (transferFin N x a η) = transferFin N (circPred N x) a (shiftConfig N η) := by
  ext y
  cases a
  · simp only [shiftConfig, transferFin_false_apply]
    have h1 : circSucc N y = circPred N x ↔ y = circPred N (circPred N x) :=
      ⟨fun h ↦ by simpa using congrArg (circPred N) h, fun h ↦ by simp [h]⟩
    have h2 : circSucc N y = x ↔ y = circPred N x :=
      ⟨fun h ↦ by simpa using congrArg (circPred N) h, fun h ↦ by simp [h]⟩
    simp [h1, h2]
  · simp only [shiftConfig, transferFin_true_apply hN]
    have h1 : circSucc N y = x ↔ y = circPred N x :=
      ⟨fun h ↦ by simpa using congrArg (circPred N) h, fun h ↦ by simp [h]⟩
    have h2 : circSucc N y = circSucc N x ↔ y = circSucc N (circPred N x) :=
      ⟨fun h ↦ by simpa using congrArg (circPred N) h, fun h ↦ by simp [h]⟩
    simp [h1, h2]

private theorem shiftConfig_flipAt (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    shiftConfig N (flipAt x η) = flipAt (circPred N x) (shiftConfig N η) := by
  ext y
  by_cases hy : y = circPred N x
  · subst hy; simp [shiftConfig]
  · have hne : circSucc N y ≠ x := fun h ↦ hy (by simpa using congrArg (circPred N) h)
    simp [shiftConfig, flipAt_of_ne _ hy, flipAt_of_ne _ hne]

private theorem rateBFin_shiftConfig (p : Fin 4 → ℝ) (N : ℕ) (x : PlayerSite N)
    (η : PlayerSite N → Bool) :
    rateBFin p N (circPred N x) (shiftConfig N η) = rateBFin p N x η := by
  simp [rateBFin_apply, neighborCodeFin_apply, shiftConfig]

private theorem transMatCPrime_shiftConfig (p : Fin 4 → ℝ) (γ : ℝ) {N : ℕ} (hN : 3 ≤ N)
    (η ξ : PlayerSite N → Bool) :
    transMatCPrime p γ N (shiftConfig N η) (shiftConfig N ξ) = transMatCPrime p γ N η ξ := by
  have hinj : Function.Injective (shiftConfig N) :=
    Function.LeftInverse.injective (unshiftConfig_shiftConfig N)
  have hA : transMatAPrime N (shiftConfig N η) (shiftConfig N ξ) = transMatAPrime N η ξ := by
    simp only [transMatAPrime_apply]
    congr 1
    refine Finset.sum_bij (fun x _ ↦ circSucc N x) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ h ↦ by simpa using congrArg (circPred N) h)
      (fun y _ ↦ ⟨circPred N y, Finset.mem_univ _, circSucc_circPred N y⟩)
      (fun x _ ↦ ?_)
    have h1 : transferFin N x false (shiftConfig N η) = shiftConfig N ξ ↔
        transferFin N (circSucc N x) false η = ξ := by
      have hs := shiftConfig_transferFin hN (circSucc N x) false η
      rw [circPred_circSucc] at hs
      rw [← hs, hinj.eq_iff]
    have h2 : transferFin N x true (shiftConfig N η) = shiftConfig N ξ ↔
        transferFin N (circSucc N x) true η = ξ := by
      have hs := shiftConfig_transferFin hN (circSucc N x) true η
      rw [circPred_circSucc] at hs
      rw [← hs, hinj.eq_iff]
    simp only [h1, h2]
  have hB : transMatB p N (shiftConfig N η) (shiftConfig N ξ) = transMatB p N η ξ := by
    simp only [transMatB_apply]
    congr 1
    refine Finset.sum_bij (fun x _ ↦ circSucc N x) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ h ↦ by simpa using congrArg (circPred N) h)
      (fun y _ ↦ ⟨circPred N y, Finset.mem_univ _, circSucc_circPred N y⟩)
      (fun x _ ↦ ?_)
    have hr : rateBFin p N x (shiftConfig N η) = rateBFin p N (circSucc N x) η := by
      have h := rateBFin_shiftConfig p N (circSucc N x) η
      rwa [circPred_circSucc] at h
    have hf : flipAt x (shiftConfig N η) = shiftConfig N ξ ↔
        flipAt (circSucc N x) η = ξ := by
      have hs := shiftConfig_flipAt N (circSucc N x) η
      rw [circPred_circSucc] at hs
      rw [← hs, hinj.eq_iff]
    simp only [hr, hf, hinj.eq_iff]
  simp only [transMatCPrime_apply, hA, hB]

/-- The unique stationary distribution $\pi^N$ of $\mathbf{P}_{C'}$ is cyclic shift-invariant:
$\pi^N(\sigma \eta) = \pi^N(\eta)$ for every $\eta \in \Sigma_N$. -/
theorem shift_invariant_stationary_transMatCPrime {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {N : ℕ} (hN : 3 ≤ N) (η : PlayerSite N → Bool) :
    (isUnichain_transMatCPrime hp hγ0 hγ1 hN).stationary (shiftConfig N η) =
      (isUnichain_transMatCPrime hp hγ0 hγ1 hN).stationary η := by
  let hu := isUnichain_transMatCPrime hp hγ0 hγ1 hN
  let πShift : (PlayerSite N → Bool) → ℝ := fun ζ ↦ hu.stationary (shiftConfig N ζ)
  have hprob : IsProbDist πShift := by
    have h0 := (isProbDist_iff).mp hu.isProbDist_stationary
    rw [isProbDist_iff]
    refine ⟨fun ζ ↦ h0.1 (shiftConfig N ζ), ?_⟩
    rw [← h0.2]
    refine Finset.sum_bij (fun ζ _ ↦ shiftConfig N ζ) (fun _ _ ↦ Finset.mem_univ _)
      (fun ζ₁ _ ζ₂ _ h ↦ Function.LeftInverse.injective (unshiftConfig_shiftConfig N) h)
      (fun ω _ ↦ ⟨unshiftConfig N ω, Finset.mem_univ _, shiftConfig_unshiftConfig N ω⟩)
      (fun _ _ ↦ rfl)
  have hstat : IsStationaryMeasure (transMatCPrime p γ N) πShift := by
    have h0 := (isStationaryMeasure_iff _ _).mp hu.isStationaryMeasure_stationary
    rw [isStationaryMeasure_iff]
    ext ξ
    have hξ := congrFun h0 (shiftConfig N ξ)
    simp only [Matrix.vecMul, dotProduct] at hξ ⊢
    dsimp only [πShift]
    rw [← hξ]
    refine Finset.sum_bij (fun ζ _ ↦ shiftConfig N ζ) (fun _ _ ↦ Finset.mem_univ _)
      (fun ζ₁ _ ζ₂ _ h ↦ Function.LeftInverse.injective (unshiftConfig_shiftConfig N) h)
      (fun ω _ ↦ ⟨unshiftConfig N ω, Finset.mem_univ _, shiftConfig_unshiftConfig N ω⟩)
      (fun ζ _ ↦ ?_)
    rw [transMatCPrime_shiftConfig p γ hN ζ ξ]
  exact congrFun (hu.eq_stationary hprob hstat) η

private theorem marginal_at_site_eq_marginalNegOneOneFin {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {N : ℕ} (hN : 3 ≤ N) (z : PlayerSite N) (bNeg1 b1 : Bool) :
    (∑ η : PlayerSite N → Bool,
      if η (circPred N z) = bNeg1 ∧ η (circSucc N z) = b1 then
        (isUnichain_transMatCPrime hp hγ0 hγ1 hN).stationary η
      else 0) =
      marginalNegOneOneFin hN (isUnichain_transMatCPrime hp hγ0 hγ1 hN).stationary bNeg1 b1 := by
  let hu := isUnichain_transMatCPrime hp hγ0 hγ1 hN
  let s0 : PlayerSite N := ⟨0, (mem_playerFinset_iff N 0).mpr
    ⟨leftIndex_nonpos (by omega), rightIndex_nonneg (by omega)⟩⟩
  have hshift_iter : ∀ (k : ℕ) (η : PlayerSite N → Bool),
      hu.stationary ((shiftConfig N)^[k] η) = hu.stationary η := by
    intro k
    induction k with
    | zero => intro η; rfl
    | succ k ih =>
      intro η
      rw [Function.iterate_succ_apply']
      exact (shift_invariant_stationary_transMatCPrime hp hγ0 hγ1 hN _).trans (ih η)
  have heval_iter : ∀ (k : ℕ) (η : PlayerSite N → Bool) (y : PlayerSite N),
      ((shiftConfig N)^[k] η) y = η ((circSucc N)^[k] y) := by
    intro k
    induction k with
    | zero => intro η y; rfl
    | succ k ih =>
      intro η y
      rw [Function.iterate_succ_apply, ih (shiftConfig N η) y, shiftConfig_apply,
        Function.iterate_succ_apply']
  obtain ⟨k, hk⟩ := exists_iter_circSucc_eq (by omega : 1 ≤ N) s0 z
  have hne0L : s0.1 ≠ leftIndex N := by have := leftIndex_le_neg_one hN; dsimp [s0]; omega
  have hne0R : s0.1 ≠ rightIndex N := by have := one_le_rightIndex hN; dsimp [s0]; omega
  have hpred0 : circPred N s0 = ⟨-1, (mem_playerFinset_iff N (-1)).mpr
      ⟨leftIndex_le_neg_one hN, by have := one_le_rightIndex hN; omega⟩⟩ := by
    ext; rw [circPred_val_of_ne s0 hne0L]; rfl
  have hsucc0 : circSucc N s0 = ⟨1, (mem_playerFinset_iff N 1).mpr
      ⟨by have := leftIndex_le_neg_one hN; omega, one_le_rightIndex hN⟩⟩ := by
    ext; rw [circSucc_val_of_ne s0 hne0R]; rfl
  have hpredz : (circSucc N)^[k] (circPred N s0) = circPred N z := by
    have hcomm : ∀ m y, (circSucc N)^[m] (circPred N y) = circPred N ((circSucc N)^[m] y) := by
      intro m
      induction m with
      | zero => intro y; rfl
      | succ m ihm =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm,
          circSucc_circPred, circPred_circSucc]
    rw [hcomm, hk]
  have hsuccz : (circSucc N)^[k] (circSucc N s0) = circSucc N z := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hk]
  rw [marginalNegOneOneFin_apply, ← hpred0, ← hsucc0]
  have hleft : ∀ m, Function.LeftInverse ((unshiftConfig N)^[m]) ((shiftConfig N)^[m]) := by
    intro m η
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        unshiftConfig_shiftConfig, ih]
  have hright : ∀ m, Function.RightInverse ((unshiftConfig N)^[m]) ((shiftConfig N)^[m]) := by
    intro m η
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        shiftConfig_unshiftConfig, ih]
  refine Finset.sum_bij (fun η _ ↦ (shiftConfig N)^[k] η) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ (hleft k).injective h)
    (fun ω _ ↦ ⟨(unshiftConfig N)^[k] ω, Finset.mem_univ _, hright k ω⟩)
    (fun η _ ↦ ?_)
  rw [heval_iter, heval_iter, hpredz, hsuccz, hshift_iter]

/-- For $p \in [0, 1]^4$, $\gamma \in (0, 1)$, and $N \ge 3$, under the unique stationary
distribution $\pi^N$ of `transMatCPrime p γ N`, the equilibrium expected profit per turn equals
`meanProfitRandomFin p γ hN π^N`. -/
theorem expected_profit_eq_meanProfitRandomFin {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {N : ℕ} (hN : 3 ≤ N) :
    (1 - γ) * ∑ η : PlayerSite N → Bool,
      (isUnichain_transMatCPrime hp hγ0 hγ1 hN).stationary η *
        ((1 / (N : ℝ)) * ∑ z : PlayerSite N, (2 * p (neighborCodeFin N z η) - 1)) =
      meanProfitRandomFin p γ hN (isUnichain_transMatCPrime hp hγ0 hγ1 hN).stationary := by
  let πN := (isUnichain_transMatCPrime hp hγ0 hγ1 hN).stationary
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsite : ∀ z : PlayerSite N,
      (∑ η : PlayerSite N → Bool, πN η * (2 * p (neighborCodeFin N z η) - 1)) =
        marginalNegOneOneFin hN πN false false * (2 * p 0 - 1) +
        marginalNegOneOneFin hN πN false true * (2 * p 1 - 1) +
        marginalNegOneOneFin hN πN true false * (2 * p 2 - 1) +
        marginalNegOneOneFin hN πN true true * (2 * p 3 - 1) := by
    intro z
    rw [← marginal_at_site_eq_marginalNegOneOneFin hp hγ0 hγ1 hN z false false,
      ← marginal_at_site_eq_marginalNegOneOneFin hp hγ0 hγ1 hN z false true,
      ← marginal_at_site_eq_marginalNegOneOneFin hp hγ0 hγ1 hN z true false,
      ← marginal_at_site_eq_marginalNegOneOneFin hp hγ0 hγ1 hN z true true]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have hfin0 : (⟨2 * 0 + 0, by omega⟩ : Fin 4) = 0 := rfl
    have hfin1 : (⟨2 * 0 + 1, by omega⟩ : Fin 4) = 1 := rfl
    have hfin2 : (⟨2 * 1 + 0, by omega⟩ : Fin 4) = 2 := rfl
    have hfin3 : (⟨2 * 1 + 1, by omega⟩ : Fin 4) = 3 := rfl
    cases hb1 : η (circPred N z) <;> cases hb2 : η (circSucc N z)
    · simp only [neighborCodeFin_apply, hb1, hb2, Bool.false_eq_true,
        ↓reduceIte, hfin0, and_self, and_false, false_and]
      ring
    · simp only [neighborCodeFin_apply, hb1, hb2, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, hfin1, and_self, true_and, false_and]
      ring
    · simp only [neighborCodeFin_apply, hb1, hb2, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, hfin2, and_self, and_false, false_and]
      ring
    · simp only [neighborCodeFin_apply, hb1, hb2, Bool.true_eq_false,
        ↓reduceIte, hfin3, and_self, false_and, and_false]
      ring
  rw [meanProfitRandomFin_apply]
  congr 1
  calc
    ∑ η : PlayerSite N → Bool,
        πN η * ((1 / (N : ℝ)) * ∑ z : PlayerSite N, (2 * p (neighborCodeFin N z η) - 1))
      = (1 / (N : ℝ)) * ∑ z : PlayerSite N,
          ∑ η : PlayerSite N → Bool, πN η * (2 * p (neighborCodeFin N z η) - 1) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun η _ ↦ by ring
    _ = (1 / (N : ℝ)) * ∑ _z : PlayerSite N,
          (marginalNegOneOneFin hN πN false false * (2 * p 0 - 1) +
           marginalNegOneOneFin hN πN false true * (2 * p 1 - 1) +
           marginalNegOneOneFin hN πN true false * (2 * p 2 - 1) +
           marginalNegOneOneFin hN πN true true * (2 * p 3 - 1)) := by
        congr 1
        exact Finset.sum_congr rfl fun z _ ↦ hsite z
    _ = marginalNegOneOneFin hN πN false false * (2 * p 0 - 1) +
        marginalNegOneOneFin hN πN false true * (2 * p 1 - 1) +
        marginalNegOneOneFin hN πN true false * (2 * p 2 - 1) +
        marginalNegOneOneFin hN πN true true * (2 * p 3 - 1) := by
        simp [card_playerFinset (by omega : 1 ≤ N)]
        field_simp

end FiniteChainAndMeanLimit

end

end Papers.arxiv_2101_01778
