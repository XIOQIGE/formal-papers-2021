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
public import «Papers».arxiv_2101_01778.PeriodicChainUnichain
public import «Papers».arxiv_2101_01778.FellerSemigroup
public import «Papers».arxiv_2101_01778.LiggettErgodicity
public import «Papers».arxiv_2101_01778.RandomMixtureLimit

import «Papers».arxiv_2101_01778.CylinderPreGenerator
import «Papers».arxiv_2101_01778.PeriodicGeneratorLimit

/-!
# Convergence of Equilibrium Means for Periodic Pattern $(A')^r B^s$ (Theorem 4)

This module proves Theorem 4 (``) of Choi (2021): for fixed integers
$r, s \ge 1$ and $\gamma := r / (r + s)$, if the infinite-volume interacting particle system with
generator $\Omega_{C'} := \gamma \Omega_{A'} + (1 - \gamma) \Omega_B$ is ergodic with unique
stationary distribution $\pi^\gamma$, then:

1. The embedded stationary distributions `statProbPeriodicFin` of the periodic-pattern Markov
   chains $\mathbf{P}_{A'}^r \mathbf{P}_B^s$ converge weakly to $\pi^\gamma$ via `\eqref{Omega^N}`
   and Liggett's Proposition I.2.14 (`tendsto_of_forall_integral_preGenerator_tendsto_zero`).
2. The periodic mean profit per turn `\eqref{mu^N}` differs from the $(-1, 1)$-marginal profit
   `meanProfitRandomFin p γ hN π^N` by at most $(10r + 6s) / N$.
3. Consequently, $\lim_{N \to \infty} \mu^N_{[r, s]'} = \mu_{(\gamma, 1 - \gamma)'}$.

## Main declarations

- `Papers.arxiv_2101_01778.statProbPeriodicFin`: embedded stationary probability measure of
  $\mathbf{P}_{A'}^r \mathbf{P}_B^s$.
- `Papers.arxiv_2101_01778.sum_stationary_mul_discGenPeriodic_eq_zero`: stationary annihilator
  for `discGenPeriodic`.
- `Papers.arxiv_2101_01778.tendsto_statProbPeriodicFin`: weak convergence $\pi^N \to \pi^\gamma$.
- `Papers.arxiv_2101_01778.abs_meanProfitPeriodicFin_sub_meanProfitRandomFin_le`: uniform
  $O(N^{-1})$ expansion bound for `\eqref{mu^N}`.
- `Papers.arxiv_2101_01778.tendsto_meanProfitPeriodicFin`,
  `Papers.arxiv_2101_01778.tendsto_meanProfitPeriodicFin_of_ergodicityCondition`: Theorem 4
  (``) and its parameter-region corollary via Theorem 1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`), Section 3
(``, lines 516–551, Theorem 4 `` and `\eqref{mu^N}`).

## Formalization Notes

Theorem 4 in `main.tex` (line 524) cites `\eqref{Omega_C'2}` (line 519), which prints a misprinted
factor $\gamma$ in place of $\gamma / 2$ before the exclusion term
$\sum_x [f({}_x \eta_{x+1}) - f(\eta)]$; here `cPrimeSemigroup` uses the corrected generator
`infGenCPrime` matching `\eqref{Omega-C'}` (line 159) and `\eqref{Omega^N}` (line 513). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_01778

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

noncomputable section

/-! ### Weak convergence of periodic stationary distributions $\pi^N \to \pi^\gamma$ -/

section PeriodicWeakConvergence

/-- Embedded probability measure $\pi^N$ of the unique stationary distribution of the
periodic-pattern chain $\mathbf{P}_{A'}^r \mathbf{P}_B^s$ ($r, s \ge 1$, $N \ge 3$). -/
def statProbPeriodicFin {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hN : 3 ≤ N) :
    ProbabilityMeasure (ℤ → Bool) :=
  embedProbMeasure N
    (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).stationary
    (stationary_periodic_isProbDist hp hr hs hN)

/-- Stationary annihilator identity for `discGenPeriodic`:
$\sum_{\eta_0 \in \Sigma_N} \pi(\eta_0) (\Omega^N_{[r, s]'} g)(\eta_0) = 0$ for any stationary
measure $\pi$ of $\mathbf{P}_{A'}^r \mathbf{P}_B^s$. -/
theorem sum_stationary_mul_discGenPeriodic_eq_zero {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s N : ℕ} (hN : 1 ≤ N)
    {π : (PlayerSite N → Bool) → ℝ}
    (hπ : IsStationaryMeasure (transMatAPrime N ^ r * transMatB p N ^ s) π)
    (g : (PlayerSite N → Bool) → ℝ) :
    ∑ η₀ : PlayerSite N → Bool, π η₀ * discGenPeriodic p r s N g η₀ = 0 := by
  have hStoch := isStochasticMatrix_transMatAPrime_pow_mul_transMatB_pow hp hN r s
  have hzero := sum_stationary_mul_row_sub_eq_zero hStoch hπ g
  have hrew : ∀ η₀ : PlayerSite N → Bool,
      π η₀ * discGenPeriodic p r s N g η₀ =
        ((N : ℝ) / ((r : ℝ) + (s : ℝ))) *
          (π η₀ * ∑ η₁ : PlayerSite N → Bool,
            (transMatAPrime N ^ r * transMatB p N ^ s) η₀ η₁ * (g η₁ - g η₀)) := fun η₀ ↦ by
    rw [discGenPeriodic_apply]
    have hsum : (∑ η₁ : PlayerSite N → Bool,
        (g η₁ - g η₀) * (transMatAPrime N ^ r * transMatB p N ^ s) η₀ η₁) =
        ∑ η₁ : PlayerSite N → Bool,
          (transMatAPrime N ^ r * transMatB p N ^ s) η₀ η₁ * (g η₁ - g η₀) :=
      Finset.sum_congr rfl fun η₁ _ ↦ mul_comm _ _
    rw [hsum]
    ring
  simp_rw [hrew, ← Finset.mul_sum, hzero, mul_zero]

private theorem tendsto_integral_preGenerator_statProbPeriodicFin_zero {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (f : (preGenerator p ((r : ℝ) / ((r : ℝ) + (s : ℝ)))).domain) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, preGenerator p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) f ω ∂
          (statProbPeriodicFin hp hr hs (by omega : 3 ≤ n + 3) : Measure (ℤ → Bool)))
      atTop (𝓝 0) := by
  let γ : ℝ := (r : ℝ) / ((r : ℝ) + (s : ℝ))
  have hf_mem : (f : C(ℤ → Bool, ℝ)) ∈ cylinderSubmodule := by
    rw [← preGenerator_domain p γ]
    exact f.2
  obtain ⟨L, hfL⟩ := mem_cylinderSet_iff.mp (mem_cylinderSubmodule_iff.mp hf_mem)
  obtain ⟨C, hC⟩ := exists_const_abs_discGenPeriodic_psiN_sub_le_of_support p hp hr hs hfL
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hlimC : Tendsto (fun n : ℕ ↦ C' / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
    exact tendsto_const_nhds.div_atTop hnat
  refine squeeze_zero_norm' ?_ hlimC
  filter_upwards [eventually_ge_atTop (2 * (L + 2) + 1)] with n hn
  have hN : 2 * (L + 2) + 4 ≤ n + 3 := by omega
  have h3N : 3 ≤ n + 3 := by omega
  let πN := (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs h3N).stationary
  have hprob := stationary_periodic_isProbDist hp hr hs h3N
  have hstat := stationary_periodic_isStationary hp hr hs h3N
  have hzero : ∑ η : PlayerSite (n + 3) → Bool,
      πN η * discGenPeriodic p r s (n + 3) (psiN (n + 3) (f : C(ℤ → Bool, ℝ))) η = 0 :=
    sum_stationary_mul_discGenPeriodic_eq_zero hp (by omega) hstat _
  have hint :
      ∫ ω, preGenerator p γ f ω ∂(statProbPeriodicFin hp hr hs h3N : Measure (ℤ → Bool)) =
        ∑ η : PlayerSite (n + 3) → Bool,
          πN η * (psiN (n + 3) (infGenCPrime p γ (L + 1) (f : C(ℤ → Bool, ℝ))) η -
            discGenPeriodic p r s (n + 3) (psiN (n + 3) (f : C(ℤ → Bool, ℝ))) η) := by
    rw [statProbPeriodicFin, integral_embedProbMeasure]
    have hpsi : ∀ η : PlayerSite (n + 3) → Bool,
        psiN (n + 3) (preGenerator p γ f) η =
          psiN (n + 3) (infGenCPrime p γ (L + 1) (f : C(ℤ → Bool, ℝ))) η := fun η ↦ by
      rw [psiN_apply, psiN_apply]
      exact preGenerator_apply_of_hasCylinderSupport p γ f hfL (embedConfig (n + 3) η)
    dsimp only [πN] at hzero ⊢
    simp_rw [hpsi, mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
  rw [Real.norm_eq_abs, hint]
  calc |∑ η : PlayerSite (n + 3) → Bool,
          πN η * (psiN (n + 3) (infGenCPrime p γ (L + 1) (f : C(ℤ → Bool, ℝ))) η -
            discGenPeriodic p r s (n + 3) (psiN (n + 3) (f : C(ℤ → Bool, ℝ))) η)|
      ≤ ∑ η : PlayerSite (n + 3) → Bool,
          |πN η * (psiN (n + 3) (infGenCPrime p γ (L + 1) (f : C(ℤ → Bool, ℝ))) η -
            discGenPeriodic p r s (n + 3) (psiN (n + 3) (f : C(ℤ → Bool, ℝ))) η)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ η : PlayerSite (n + 3) → Bool, πN η * (C' / ((n + 3 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun η _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hprob.1 η), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left
          ((hC (n + 3) hN η).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity)))
          (hprob.1 η)
    _ = (∑ η : PlayerSite (n + 3) → Bool, πN η) * (C' / ((n + 3 : ℕ) : ℝ)) := by
        rw [Finset.sum_mul]
    _ = C' / ((n + 3 : ℕ) : ℝ) := by rw [hprob.2, one_mul]

/-- Weak convergence $\pi^N \to \pi^\gamma$ of the periodic-pattern stationary distributions
assuming uniqueness of the invariant probability measure for `cPrimeSemigroup`. -/
theorem tendsto_statProbPeriodicFin_of_existsUnique {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {π : ProbabilityMeasure (ℤ → Bool)}
    (huniq : ∃! π₀ : ProbabilityMeasure (ℤ → Bool),
      IsInvariantProbMeasure
        (cPrimeSemigroup p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hp
          (by positivity)
          (div_le_one_of_le₀ (by linarith) (by positivity))).toStronglyContinuousSemigroup
        π₀)
    (hπ : IsInvariantProbMeasure
      (cPrimeSemigroup p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hp
        (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))).toStronglyContinuousSemigroup
      π) :
    Tendsto
      (fun n : ℕ ↦ statProbPeriodicFin hp hr hs (by omega : 3 ≤ n + 3))
      atTop (𝓝 π) :=
  tendsto_of_forall_integral_preGenerator_tendsto_zero hp
    (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) huniq hπ _
    (tendsto_integral_preGenerator_statProbPeriodicFin_zero hp hr hs)

/-- Weak convergence $\pi^N \to \pi^\gamma$ of the periodic-pattern stationary distributions
when `cPrimeSemigroup` is ergodic with invariant probability measure $\pi^\gamma$. -/
theorem tendsto_statProbPeriodicFin {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hErg : IsErgodicSemigroup
      (cPrimeSemigroup p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hp
        (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))).toStronglyContinuousSemigroup)
    {π : ProbabilityMeasure (ℤ → Bool)}
    (hπ : IsInvariantProbMeasure
      (cPrimeSemigroup p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hp
        (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))).toStronglyContinuousSemigroup
      π) :
    Tendsto
      (fun n : ℕ ↦ statProbPeriodicFin hp hr hs (by omega : 3 ≤ n + 3))
      atTop (𝓝 π) :=
  tendsto_statProbPeriodicFin_of_existsUnique hp hr hs
    hErg.existsUnique_isInvariantProbMeasure hπ

end PeriodicWeakConvergence

/-! ### Expansion `\eqref{mu^N}` and $O(N^{-1})$ profit approximation -/

section PeriodicProfitEstimate

private theorem iter_circSucc_to_right_per {N : ℕ} (x : PlayerSite N) :
    ∀ (d : ℕ), rightIndex N - x.1 = (d : ℤ) →
      ((circSucc N)^[d] x).1 = rightIndex N := by
  intro d
  induction d generalizing x with
  | zero => intro hd; change x.1 = rightIndex N; omega
  | succ d ih =>
    intro hd
    have hx := (mem_playerFinset_iff N x.1).mp x.2
    have hne : x.1 ≠ rightIndex N := by omega
    rw [Function.iterate_succ_apply]
    refine ih (circSucc N x) ?_
    rw [circSucc_val_of_ne x hne]
    omega

private theorem iter_circSucc_from_left_per {N : ℕ} (hN : 1 ≤ N) (y : PlayerSite N) :
    ∀ (d : ℕ), y.1 - leftIndex N = (d : ℤ) →
      ((circSucc N)^[d] ⟨leftIndex N, (mem_playerFinset_iff N (leftIndex N)).mpr
        ⟨le_rfl,
         by have := leftIndex_nonpos hN; have := rightIndex_nonneg hN; omega⟩⟩).1 = y.1 := by
  intro d
  induction d generalizing y with
  | zero => intro hd; change leftIndex N = y.1; omega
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

private theorem exists_iter_circSucc_eq_per {N : ℕ} (hN : 1 ≤ N) (x y : PlayerSite N) :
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
    Subtype.ext (iter_circSucc_to_right_per x d₁ hd₁)
  rw [h1]
  have h2 : circSucc N ⟨rightIndex N, (mem_playerFinset_iff N (rightIndex N)).mpr
      ⟨by have := leftIndex_nonpos hN; have := rightIndex_nonneg hN; omega, le_rfl⟩⟩ =
      ⟨leftIndex N, (mem_playerFinset_iff N (leftIndex N)).mpr
        ⟨le_rfl, by have := leftIndex_nonpos hN; have := rightIndex_nonneg hN; omega⟩⟩ := by
    ext; exact circSucc_val_of_eq _ rfl
  rw [h2]
  exact Subtype.ext (iter_circSucc_from_left_per hN y d₂ hd₂)

private theorem sum_neighborCode_eq_meanProfitRandomFin {p : Fin 4 → ℝ} {γ : ℝ}
    {N : ℕ} (hN : 3 ≤ N) {π : (PlayerSite N → Bool) → ℝ}
    (hshift : ∀ η : PlayerSite N → Bool, π (fun x ↦ η (circSucc N x)) = π η) :
    (1 - γ) * ∑ η : PlayerSite N → Bool,
        π η * ((1 / (N : ℝ)) * ∑ z : PlayerSite N, (2 * p (neighborCodeFin N z η) - 1)) =
      meanProfitRandomFin p γ hN π := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let shiftK : ℕ → (PlayerSite N → Bool) → (PlayerSite N → Bool) :=
    fun k η x ↦ η ((circSucc N)^[k] x)
  let unshiftK : ℕ → (PlayerSite N → Bool) → (PlayerSite N → Bool) :=
    fun k η x ↦ η ((circPred N)^[k] x)
  have hpred_succ : ∀ (k : ℕ) (x : PlayerSite N), (circPred N)^[k] ((circSucc N)^[k] x) = x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply (circPred N) k, Function.iterate_succ_apply' (circSucc N) k,
        circPred_circSucc, ih]
  have hsucc_pred : ∀ (k : ℕ) (x : PlayerSite N), (circSucc N)^[k] ((circPred N)^[k] x) = x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply (circSucc N) k, Function.iterate_succ_apply' (circPred N) k,
        circSucc_circPred, ih]
  have hleft : ∀ k, Function.LeftInverse (unshiftK k) (shiftK k) := fun k η ↦
    funext fun x ↦ by dsimp [unshiftK, shiftK]; rw [hsucc_pred]
  have hright : ∀ k, Function.RightInverse (unshiftK k) (shiftK k) := fun k η ↦
    funext fun x ↦ by dsimp [unshiftK, shiftK]; rw [hpred_succ]
  have hshiftK : ∀ k η, π (shiftK k η) = π η := by
    intro k
    induction k with
    | zero => intro η; rfl
    | succ k ih =>
      intro η
      have hcomp : shiftK (k + 1) η = fun x ↦ (shiftK k η) (circSucc N x) :=
        funext fun x ↦ congrArg η (Function.iterate_succ_apply (circSucc N) k x)
      rw [hcomp, hshift, ih]
  let s0 : PlayerSite N := ⟨0, (mem_playerFinset_iff N 0).mpr
    ⟨leftIndex_nonpos (by omega), rightIndex_nonneg (by omega)⟩⟩
  have hne0L : s0.1 ≠ leftIndex N := by have := leftIndex_le_neg_one hN; dsimp [s0]; omega
  have hne0R : s0.1 ≠ rightIndex N := by have := one_le_rightIndex hN; dsimp [s0]; omega
  have hpred0 : circPred N s0 = ⟨-1, (mem_playerFinset_iff N (-1)).mpr
      ⟨leftIndex_le_neg_one hN, by have := one_le_rightIndex hN; omega⟩⟩ := by
    ext; rw [circPred_val_of_ne s0 hne0L]; rfl
  have hsucc0 : circSucc N s0 = ⟨1, (mem_playerFinset_iff N 1).mpr
      ⟨by have := leftIndex_le_neg_one hN; omega, one_le_rightIndex hN⟩⟩ := by
    ext; rw [circSucc_val_of_ne s0 hne0R]; rfl
  have hmarg : ∀ (z : PlayerSite N) (bNeg1 b1 : Bool),
      (∑ η : PlayerSite N → Bool,
        if η (circPred N z) = bNeg1 ∧ η (circSucc N z) = b1 then π η else 0) =
        marginalNegOneOneFin hN π bNeg1 b1 := by
    intro z bNeg1 b1
    obtain ⟨k, hk⟩ := exists_iter_circSucc_eq_per (by omega : 1 ≤ N) s0 z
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
    refine Finset.sum_bij (fun η _ ↦ shiftK k η) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ (hleft k).injective h)
      (fun ω _ ↦ ⟨unshiftK k ω, Finset.mem_univ _, hright k ω⟩)
      (fun η _ ↦ ?_)
    have heq : (if shiftK k η (circPred N s0) = bNeg1 ∧ shiftK k η (circSucc N s0) = b1
          then π (shiftK k η) else 0) =
        (if η (circPred N z) = bNeg1 ∧ η (circSucc N z) = b1 then π η else 0) := by
      simp only [shiftK, hpredz, hsuccz, hshiftK]
    exact heq.symm
  have hsite : ∀ z : PlayerSite N,
      (∑ η : PlayerSite N → Bool, π η * (2 * p (neighborCodeFin N z η) - 1)) =
        marginalNegOneOneFin hN π false false * (2 * p 0 - 1) +
        marginalNegOneOneFin hN π false true * (2 * p 1 - 1) +
        marginalNegOneOneFin hN π true false * (2 * p 2 - 1) +
        marginalNegOneOneFin hN π true true * (2 * p 3 - 1) := by
    intro z
    rw [← hmarg z false false, ← hmarg z false true, ← hmarg z true false, ← hmarg z true true]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have hfin0 : (⟨2 * 0 + 0, by omega⟩ : Fin 4) = 0 := rfl
    have hfin1 : (⟨2 * 0 + 1, by omega⟩ : Fin 4) = 1 := rfl
    have hfin2 : (⟨2 * 1 + 0, by omega⟩ : Fin 4) = 2 := rfl
    have hfin3 : (⟨2 * 1 + 1, by omega⟩ : Fin 4) = 3 := rfl
    cases hb1 : η (circPred N z) <;> cases hb2 : η (circSucc N z)
    · simp only [neighborCodeFin_apply, hb1, hb2, Bool.false_eq_true, ↓reduceIte, hfin0,
        and_self, and_false, false_and]
      ring
    · simp only [neighborCodeFin_apply, hb1, hb2, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, hfin1, and_self, true_and, false_and]
      ring
    · simp only [neighborCodeFin_apply, hb1, hb2, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, hfin2, and_self, and_false, false_and]
      ring
    · simp only [neighborCodeFin_apply, hb1, hb2, Bool.true_eq_false, ↓reduceIte, hfin3,
        and_self, false_and, and_false]
      ring
  rw [meanProfitRandomFin_apply]
  congr 1
  calc ∑ η : PlayerSite N → Bool,
          π η * ((1 / (N : ℝ)) * ∑ z : PlayerSite N, (2 * p (neighborCodeFin N z η) - 1))
      = (1 / (N : ℝ)) * ∑ z : PlayerSite N,
          ∑ η : PlayerSite N → Bool, π η * (2 * p (neighborCodeFin N z η) - 1) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun η _ ↦ by ring
    _ = (1 / (N : ℝ)) * ∑ _z : PlayerSite N,
          (marginalNegOneOneFin hN π false false * (2 * p 0 - 1) +
           marginalNegOneOneFin hN π false true * (2 * p 1 - 1) +
           marginalNegOneOneFin hN π true false * (2 * p 2 - 1) +
           marginalNegOneOneFin hN π true true * (2 * p 3 - 1)) := by
          congr 1
          exact Finset.sum_congr rfl fun z _ ↦ hsite z
    _ = marginalNegOneOneFin hN π false false * (2 * p 0 - 1) +
        marginalNegOneOneFin hN π false true * (2 * p 1 - 1) +
        marginalNegOneOneFin hN π true false * (2 * p 2 - 1) +
        marginalNegOneOneFin hN π true true * (2 * p 3 - 1) := by
          simp [card_playerFinset (by omega : 1 ≤ N)]
          field_simp

private def goodSitePair (r v N : ℕ) (z : PlayerSite N) :
    Finset ((Fin r → PlayerSite N) × (Fin v → PlayerSite N)) :=
  Finset.univ.filter fun q ↦ (∀ i, q.1 i ∉ nbhd5Finset N z) ∧ (∀ j, q.2 j ∉ nbhd3Finset N z)

private theorem card_sdiff_goodSitePair_le {r v N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    (z : PlayerSite N) :
    ((Finset.univ \ goodSitePair r v N z).card : ℝ) ≤
      (5 * (r : ℝ) + 3 * (v : ℝ)) * (N : ℝ) ^ (r + v - 1) := by
  let UA := Finset.univ.biUnion fun i : Fin r ↦
    Finset.univ.filter fun q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N) ↦
      q.1 i ∈ nbhd5Finset N z
  let UB := Finset.univ.biUnion fun j : Fin v ↦
    Finset.univ.filter fun q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N) ↦
      q.2 j ∈ nbhd3Finset N z
  have hsub : Finset.univ \ goodSitePair r v N z ⊆ UA ∪ UB := by
    intro q hq
    rw [Finset.mem_sdiff] at hq
    have hnot : ¬ ((∀ i, q.1 i ∉ nbhd5Finset N z) ∧ (∀ j, q.2 j ∉ nbhd3Finset N z)) :=
      fun h ↦ hq.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [not_and_or] at hnot
    rcases hnot with hL | hR
    · push Not at hL
      obtain ⟨i, hi⟩ := hL
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    · push Not at hR
      obtain ⟨j, hj⟩ := hR
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  have hnb5 : (nbhd5Finset N z).card ≤ 5 := by
    have hsub5 : nbhd5Finset N z ⊆
        {circPred N (circPred N z), circPred N z, z, circSucc N z, circSucc N (circSucc N z)} :=
      fun _ hw ↦ by simpa [mem_nbhd5Finset] using hw
    refine (Finset.card_le_card hsub5).trans ?_
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hnb3 : (nbhd3Finset N z).card ≤ 3 := by
    have hsub3 : nbhd3Finset N z ⊆ {circPred N z, z, circSucc N z} :=
      fun _ hw ↦ by simpa [mem_nbhd3Finset] using hw
    exact (Finset.card_le_card hsub3).trans (le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp))))
  have hcard_inl : ∀ i : Fin r,
      (Finset.univ.filter fun q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N) ↦
        q.1 i ∈ nbhd5Finset N z).card ≤ 5 * N ^ (r + v - 1) := by
    intro i
    let F := Finset.univ.filter fun q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N) ↦
      q.1 i ∈ nbhd5Finset N z
    let g : ↥F → ↥(nbhd5Finset N z) × (({l : Fin r // l ≠ i} → PlayerSite N) ×
        (Fin v → PlayerSite N)) := fun q ↦
      (⟨q.1.1 i, (Finset.mem_filter.mp q.2).2⟩, (fun l ↦ q.1.1 l.1, q.1.2))
    have hginj : Function.Injective g := fun q₁ q₂ heq ↦ Subtype.ext (by
      have h0 : q₁.1.1 i = q₂.1.1 i := congrArg (fun t ↦ t.1.1) heq
      have h1 : (fun l : {l : Fin r // l ≠ i} ↦ q₁.1.1 l.1) = fun l ↦ q₂.1.1 l.1 :=
        congrArg (fun t ↦ t.2.1) heq
      have h2 : q₁.1.2 = q₂.1.2 := congrArg (fun t ↦ t.2.2) heq
      refine Prod.ext (funext fun l ↦ ?_) h2
      by_cases hl : l = i
      · exact hl ▸ h0
      · exact congrFun h1 ⟨l, hl⟩)
    have hsub_card : Fintype.card {l : Fin r // l ≠ i} = r - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase i) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hcle := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_coe F, Fintype.card_prod, Fintype.card_coe, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, hsub_card, Fintype.card_fin, card_playerSite hN,
      ← pow_add, show r - 1 + v = r + v - 1 by omega] at hcle
    exact hcle.trans (Nat.mul_le_mul_right _ hnb5)
  have hcard_inr : ∀ j : Fin v,
      (Finset.univ.filter fun q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N) ↦
        q.2 j ∈ nbhd3Finset N z).card ≤ 3 * N ^ (r + v - 1) := by
    intro j
    let F := Finset.univ.filter fun q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N) ↦
      q.2 j ∈ nbhd3Finset N z
    let g : ↥F → ↥(nbhd3Finset N z) × ((Fin r → PlayerSite N) ×
        ({l : Fin v // l ≠ j} → PlayerSite N)) := fun q ↦
      (⟨q.1.2 j, (Finset.mem_filter.mp q.2).2⟩, (q.1.1, fun l ↦ q.1.2 l.1))
    have hginj : Function.Injective g := fun q₁ q₂ heq ↦ Subtype.ext (by
      have h0 : q₁.1.2 j = q₂.1.2 j := congrArg (fun t ↦ t.1.1) heq
      have h1 : q₁.1.1 = q₂.1.1 := congrArg (fun t ↦ t.2.1) heq
      have h2 : (fun l : {l : Fin v // l ≠ j} ↦ q₁.1.2 l.1) = fun l ↦ q₂.1.2 l.1 :=
        congrArg (fun t ↦ t.2.2) heq
      refine Prod.ext h1 (funext fun l ↦ ?_)
      by_cases hl : l = j
      · exact hl ▸ h0
      · exact congrFun h2 ⟨l, hl⟩)
    have hsub_card : Fintype.card {l : Fin v // l ≠ j} = v - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase j) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hv1 : 1 ≤ v := Nat.pos_of_ne_zero fun h ↦ by subst h; exact j.elim0
    have hcle := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_coe F, Fintype.card_prod, Fintype.card_coe, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, hsub_card, Fintype.card_fin, card_playerSite hN,
      ← pow_add, show r + (v - 1) = r + v - 1 by omega] at hcle
    exact hcle.trans (Nat.mul_le_mul_right _ hnb3)
  have hUA : UA.card ≤ 5 * r * N ^ (r + v - 1) := by
    refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_card_nsmul _ _
      (5 * N ^ (r + v - 1)) fun i _ ↦ hcard_inl i) ?_)
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)
  have hUB : UB.card ≤ 3 * v * N ^ (r + v - 1) := by
    refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_card_nsmul _ _
      (3 * N ^ (r + v - 1)) fun j _ ↦ hcard_inr j) ?_)
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)
  have hnat : (Finset.univ \ goodSitePair r v N z).card ≤ (5 * r + 3 * v) * N ^ (r + v - 1) :=
    le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by nlinarith))
  exact_mod_cast hnat

private theorem goodSitePair_neighborCodeFin_eq {r v N : ℕ} (hN : 3 ≤ N)
    {z : PlayerSite N} {q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N)}
    (hq : q ∈ goodSitePair r v N z) (a : Fin r → Bool) (b : Fin v → Bool)
    (η₀ : PlayerSite N → Bool) :
    neighborCodeFin N z (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀)) =
      neighborCodeFin N z η₀ := by
  rw [goodSitePair, Finset.mem_filter] at hq
  have hnot5 : ∀ i (w : PlayerSite N), w ∈ nbhd3Finset N z →
      q.1 i ≠ w ∧ q.1 i ≠ circPred N w ∧ q.1 i ≠ circSucc N w := by
    intro i w hw
    have hx := hq.2.1 i
    simp only [mem_nbhd5Finset, mem_nbhd3Finset, not_or] at hx hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨hx.2.1, hx.1, by simpa using hx.2.2.1⟩
    · exact ⟨hx.2.2.1, hx.2.1, hx.2.2.2.1⟩
    · exact ⟨hx.2.2.2.1, by simpa using hx.2.2.1, hx.2.2.2.2⟩
  have heq_w : ∀ w ∈ nbhd3Finset N z,
      seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀) w = η₀ w := fun w hw ↦ by
    have hy : ∀ j, b j = false ∨ q.2 j ≠ w := fun j ↦ Or.inr fun heq ↦
      hq.2.2 j (heq ▸ hw)
    rw [seqFlipFin_eq_of_forall hy, seqTransferFin_eq_of_forall hN (fun i ↦ hnot5 i w hw)]
  simp only [neighborCodeFin_apply,
    heq_w (circPred N z) (by simp), heq_w (circSucc N z) (by simp)]

/-- Uniform $O(N^{-1})$ expansion error comparing `meanProfitPeriodicFin` with
`meanProfitRandomFin` at mixing parameter $\gamma := r / (r + s)$ for $p \in [0, 1]^4$,
$r \ge 1$, $s \ge 1$, and $N \ge 3$: the absolute difference is at most $(10r + 6s) / N$. -/
theorem abs_meanProfitPeriodicFin_sub_meanProfitRandomFin_le {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hN : 3 ≤ N) :
    |meanProfitPeriodicFin p r s N
        (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).stationary -
      meanProfitRandomFin p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hN
        (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).stationary| ≤
      (10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ) := by
  let πN := (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs hN).stationary
  have hprob := stationary_periodic_isProbDist hp hr hs hN
  have h1N : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr h1N
  have hrs_pos : (0 : ℝ) < (r : ℝ) + (s : ℝ) := by positivity
  have hscore_bnd : ∀ m : Fin 4, |2 * p m - 1| ≤ 1 := fun m ↦ by
    have hm := hp m
    rw [abs_le]
    constructor <;> linarith [hm.1, hm.2]
  let A_N : ℝ := ∑ η₀ : PlayerSite N → Bool,
    πN η₀ * ((1 / (N : ℝ)) * ∑ z : PlayerSite N, (2 * p (neighborCodeFin N z η₀) - 1))
  have hrand : meanProfitRandomFin p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hN πN =
      (1 / ((r : ℝ) + (s : ℝ))) * ∑ _v ∈ Finset.range s, A_N := by
    rw [← sum_neighborCode_eq_meanProfitRandomFin hN
        (stationary_periodic_comp_circSucc hp hr hs hN),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcoeff : 1 - (r : ℝ) / ((r : ℝ) + (s : ℝ)) = (s : ℝ) / ((r : ℝ) + (s : ℝ)) := by
      field_simp; ring
    rw [hcoeff]
    dsimp [A_N]
    ring
  have hv_step : ∀ v ∈ Finset.range s,
      |(∑ η : PlayerSite N → Bool,
          (∑ η₀ : PlayerSite N → Bool,
            πN η₀ * ((transMatAPrime N ^ r * transMatB p N ^ v) η₀ η)) *
            ((1 / (N : ℝ)) * ∑ z : PlayerSite N, (2 * p (neighborCodeFin N z η) - 1))) - A_N| ≤
        (10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ) := by
    intro v hv
    have hvlt : v < s := Finset.mem_range.mp hv
    let F : (PlayerSite N → Bool) → ℝ := fun η ↦
      (1 / (N : ℝ)) * ∑ z : PlayerSite N, (2 * p (neighborCodeFin N z η) - 1)
    have hlhs_swap :
        (∑ η : PlayerSite N → Bool,
          (∑ η₀ : PlayerSite N → Bool,
            πN η₀ * ((transMatAPrime N ^ r * transMatB p N ^ v) η₀ η)) * F η) =
          ∑ η₀ : PlayerSite N → Bool,
            πN η₀ * ∑ η : PlayerSite N → Bool,
              (transMatAPrime N ^ r * transMatB p N ^ v) η₀ η * F η := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η₀ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ ↦ by ring
    have hη0_diff : ∀ η₀ : PlayerSite N → Bool,
        |(∑ η : PlayerSite N → Bool,
            (transMatAPrime N ^ r * transMatB p N ^ v) η₀ η * F η) - F η₀| ≤
          (10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ) := by
      intro η₀
      have hinner :
          (∑ η : PlayerSite N → Bool,
            (transMatAPrime N ^ r * transMatB p N ^ v) η₀ η * F η) =
            (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + v))) *
              ∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
                ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                  seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                    F (seqFlipFin N y b (seqTransferFin N x a η₀)) := by
        simp_rw [transMatAPrime_pow_mul_transMatB_pow_apply p r v N η₀, mul_assoc,
          ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hunit : F η₀ =
          (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + v))) *
            ∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
              ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                seqFlipWeight p N y b (seqTransferFin N x a η₀) * F η₀ := by
        have hsum_one :
            (∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
              ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                seqFlipWeight p N y b (seqTransferFin N x a η₀)) =
              (2 : ℝ) ^ r * (N : ℝ) ^ (r + v) := by
          have hswap : ∀ a : Fin r → Bool,
              (∑ b : Fin v → Bool, ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                seqFlipWeight p N y b (seqTransferFin N x a η₀)) =
              ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                ∑ b : Fin v → Bool, seqFlipWeight p N y b (seqTransferFin N x a η₀) := by
            intro a
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
          simp_rw [hswap, seqFlipWeight_sum_eq_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, card_playerSite h1N, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          push_cast
          rw [← pow_add]
        simp_rw [← Finset.sum_mul]
        rw [hsum_one, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
      have hswap_z :
          (∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
            ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
              seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                (F (seqFlipFin N y b (seqTransferFin N x a η₀)) - F η₀)) =
            (1 / (N : ℝ)) * ∑ z : PlayerSite N,
              ∑ q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N),
                ∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
                  seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
                    ((2 * p (neighborCodeFin N z
                        (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀))) - 1) -
                      (2 * p (neighborCodeFin N z η₀) - 1)) := by
        have hFsub : ∀ η : PlayerSite N → Bool, F η - F η₀ =
            (1 / (N : ℝ)) * ∑ z : PlayerSite N,
              ((2 * p (neighborCodeFin N z η) - 1) - (2 * p (neighborCodeFin N z η₀) - 1)) := by
          intro η
          dsimp only [F]
          rw [← mul_sub, ← Finset.sum_sub_distrib]
        simp_rw [hFsub, mul_left_comm (seqFlipWeight _ _ _ _ _) (1 / (N : ℝ)), ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        have hs1 : ∀ (a : Fin r → Bool) (b : Fin v → Bool) (x : Fin r → PlayerSite N),
            (∑ y : Fin v → PlayerSite N, ∑ z : PlayerSite N,
              seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                ((2 * p (neighborCodeFin N z (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                  (2 * p (neighborCodeFin N z η₀) - 1))) =
              ∑ z : PlayerSite N, ∑ y : Fin v → PlayerSite N,
                seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                  ((2 * p (neighborCodeFin N z (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                    (2 * p (neighborCodeFin N z η₀) - 1)) := fun _ _ _ ↦ Finset.sum_comm
        simp_rw [hs1]
        have hs2 : ∀ (a : Fin r → Bool) (b : Fin v → Bool),
            (∑ x : Fin r → PlayerSite N, ∑ z : PlayerSite N, ∑ y : Fin v → PlayerSite N,
              seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                ((2 * p (neighborCodeFin N z (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                  (2 * p (neighborCodeFin N z η₀) - 1))) =
              ∑ z : PlayerSite N, ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                  ((2 * p (neighborCodeFin N z (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                    (2 * p (neighborCodeFin N z η₀) - 1)) := fun _ _ ↦ Finset.sum_comm
        simp_rw [hs2]
        have hs3 : ∀ a : Fin r → Bool,
            (∑ b : Fin v → Bool, ∑ z : PlayerSite N,
                ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
              seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                ((2 * p (neighborCodeFin N z (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                  (2 * p (neighborCodeFin N z η₀) - 1))) =
              ∑ z : PlayerSite N, ∑ b : Fin v → Bool,
                ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                  seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                    ((2 * p (neighborCodeFin N z
                        (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                      (2 * p (neighborCodeFin N z η₀) - 1)) := fun _ ↦ Finset.sum_comm
        simp_rw [hs3]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Fintype.sum_prod_type]
        have hr1 :
            (∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                ∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
              seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                ((2 * p (neighborCodeFin N z (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                  (2 * p (neighborCodeFin N z η₀) - 1))) =
              ∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
                ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                  seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                    ((2 * p (neighborCodeFin N z
                        (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                      (2 * p (neighborCodeFin N z η₀) - 1)) := by
          have hr_b : ∀ (x : Fin r → PlayerSite N) (a : Fin r → Bool),
              (∑ y : Fin v → PlayerSite N, ∑ b : Fin v → Bool,
                seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                  ((2 * p (neighborCodeFin N z
                      (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                    (2 * p (neighborCodeFin N z η₀) - 1))) =
                ∑ b : Fin v → Bool, ∑ y : Fin v → PlayerSite N,
                  seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                    ((2 * p (neighborCodeFin N z
                        (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                      (2 * p (neighborCodeFin N z η₀) - 1)) := fun _ _ ↦ Finset.sum_comm
          have hr_a : ∀ x : Fin r → PlayerSite N,
              (∑ y : Fin v → PlayerSite N, ∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
                seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                  ((2 * p (neighborCodeFin N z
                      (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                    (2 * p (neighborCodeFin N z η₀) - 1))) =
                ∑ a : Fin r → Bool, ∑ y : Fin v → PlayerSite N, ∑ b : Fin v → Bool,
                  seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                    ((2 * p (neighborCodeFin N z
                        (seqFlipFin N y b (seqTransferFin N x a η₀))) - 1) -
                      (2 * p (neighborCodeFin N z η₀) - 1)) := fun _ ↦ Finset.sum_comm
          simp_rw [hr_a]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp_rw [hr_b _ a]
          exact Finset.sum_comm
        exact hr1.symm
      have hdiff_eq :
          (∑ η : PlayerSite N → Bool,
            (transMatAPrime N ^ r * transMatB p N ^ v) η₀ η * F η) - F η₀ =
            (1 / (N : ℝ)) * ∑ z : PlayerSite N,
              (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + v))) *
                ∑ q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N),
                  ∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
                    seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
                      ((2 * p (neighborCodeFin N z
                          (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀))) - 1) -
                        (2 * p (neighborCodeFin N z η₀) - 1)) := by
        rw [hinner, hunit, ← mul_sub]
        have hcomb :
            (∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
              ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                  F (seqFlipFin N y b (seqTransferFin N x a η₀))) -
            (∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
              ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                seqFlipWeight p N y b (seqTransferFin N x a η₀) * F η₀) =
              ∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
                ∑ x : Fin r → PlayerSite N, ∑ y : Fin v → PlayerSite N,
                  seqFlipWeight p N y b (seqTransferFin N x a η₀) *
                    (F (seqFlipFin N y b (seqTransferFin N x a η₀)) - F η₀) := by
          simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
        rw [hcomb, hswap_z, mul_left_comm, Finset.mul_sum]
      have hz_bnd : ∀ z : PlayerSite N,
          |(1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + v))) *
            ∑ q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N),
              ∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
                seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
                  ((2 * p (neighborCodeFin N z
                      (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀))) - 1) -
                    (2 * p (neighborCodeFin N z η₀) - 1))| ≤
            (10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ) := by
        intro z
        let term : (Fin r → PlayerSite N) × (Fin v → PlayerSite N) → ℝ := fun q ↦
          ∑ a : Fin r → Bool, ∑ b : Fin v → Bool,
            seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
              ((2 * p (neighborCodeFin N z
                  (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀))) - 1) -
                (2 * p (neighborCodeFin N z η₀) - 1))
        have hgood : ∀ q ∈ goodSitePair r v N z, term q = 0 := fun q hq ↦
          Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
            rw [goodSitePair_neighborCodeFin_eq hN hq a b η₀, sub_self, mul_zero]
        have hbad_q : ∀ q, |term q| ≤ (2 : ℝ) ^ r * 2 := fun q ↦ by
          calc |term q|
              ≤ ∑ a : Fin r → Bool, |∑ b : Fin v → Bool,
                  seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
                    ((2 * p (neighborCodeFin N z
                        (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀))) - 1) -
                      (2 * p (neighborCodeFin N z η₀) - 1))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _a : Fin r → Bool, (2 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
                calc |∑ b : Fin v → Bool, _|
                    ≤ ∑ b : Fin v → Bool,
                        |seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) *
                          ((2 * p (neighborCodeFin N z
                              (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀))) - 1) -
                            (2 * p (neighborCodeFin N z η₀) - 1))| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ b : Fin v → Bool,
                        seqFlipWeight p N q.2 b (seqTransferFin N q.1 a η₀) * 2 :=
                      Finset.sum_le_sum fun b _ ↦ by
                        rw [abs_mul, abs_of_nonneg (seqFlipWeight_nonneg hp N _ _ _)]
                        refine mul_le_mul_of_nonneg_left ?_ (seqFlipWeight_nonneg hp N _ _ _)
                        exact le_trans (abs_sub _ _)
                          (by linarith [hscore_bnd (neighborCodeFin N z
                              (seqFlipFin N q.2 b (seqTransferFin N q.1 a η₀))),
                            hscore_bnd (neighborCodeFin N z η₀)])
                  _ = 2 := by rw [← Finset.sum_mul, seqFlipWeight_sum_eq_one, one_mul]
            _ = (2 : ℝ) ^ r * 2 := by simp [Finset.sum_const, Fintype.card_bool]
        have hsplit : (∑ q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N), term q) =
            ∑ q ∈ Finset.univ \ goodSitePair r v N z, term q := by
          rw [← Finset.sum_sdiff (Finset.subset_univ (goodSitePair r v N z)),
            Finset.sum_eq_zero hgood, add_zero]
        have hcbad := card_sdiff_goodSitePair_le (v := v) hr h1N z
        have hpow : (N : ℝ) ^ (r + v) = (N : ℝ) * (N : ℝ) ^ (r + v - 1) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r + v ≠ 0)
          rw [hm, pow_succ', Nat.succ_sub_one]
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + v)))]
        change (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + v))) *
            |∑ q : (Fin r → PlayerSite N) × (Fin v → PlayerSite N), term q| ≤ _
        rw [hsplit]
        calc (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + v))) *
              |∑ q ∈ Finset.univ \ goodSitePair r v N z, term q|
            ≤ (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + v))) *
                ∑ q ∈ Finset.univ \ goodSitePair r v N z, |term q| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + v))) *
                ((Finset.univ \ goodSitePair r v N z).card * ((2 : ℝ) ^ r * 2)) :=
              mul_le_mul_of_nonneg_left
                ((Finset.sum_le_sum fun q _ ↦ hbad_q q).trans_eq (by simp)) (by positivity)
          _ ≤ (1 / ((2 : ℝ) ^ r * (N : ℝ) ^ (r + v))) *
                (((5 * (r : ℝ) + 3 * (v : ℝ)) * (N : ℝ) ^ (r + v - 1)) *
                  ((2 : ℝ) ^ r * 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcbad (by positivity)) (by positivity)
          _ = (10 * (r : ℝ) + 6 * (v : ℝ)) / (N : ℝ) := by rw [hpow]; field_simp; ring
          _ ≤ (10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hNpos.le
              have hvreal : (v : ℝ) ≤ (s : ℝ) := by exact_mod_cast hvlt.le
              linarith
      rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
      calc (1 / (N : ℝ)) * |∑ z : PlayerSite N, _|
          ≤ (1 / (N : ℝ)) * ∑ z : PlayerSite N, |_| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (N : ℝ)) * ∑ _z : PlayerSite N, ((10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hz_bnd z) (by positivity)
        _ = (10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ) := by
            simp [card_playerFinset h1N]
            field_simp
    rw [hlhs_swap]
    dsimp [A_N]
    rw [← Finset.sum_sub_distrib]
    calc |∑ η₀ : PlayerSite N → Bool,
            (πN η₀ * ∑ η : PlayerSite N → Bool,
                (transMatAPrime N ^ r * transMatB p N ^ v) η₀ η * F η - πN η₀ * F η₀)|
        ≤ ∑ η₀ : PlayerSite N → Bool,
            |πN η₀ * ((∑ η : PlayerSite N → Bool,
                (transMatAPrime N ^ r * transMatB p N ^ v) η₀ η * F η) - F η₀)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun η₀ _ ↦ by rw [← mul_sub])
      _ ≤ ∑ η₀ : PlayerSite N → Bool, πN η₀ * ((10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ)) :=
          Finset.sum_le_sum fun η₀ _ ↦ by
            rw [abs_mul, abs_of_nonneg (hprob.1 η₀)]
            exact mul_le_mul_of_nonneg_left (hη0_diff η₀) (hprob.1 η₀)
      _ = (10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ) := by rw [← Finset.sum_mul, hprob.2, one_mul]
  rw [meanProfitPeriodicFin_apply, hrand, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / ((r : ℝ) + (s : ℝ)))]
  calc (1 / ((r : ℝ) + (s : ℝ))) * |∑ v ∈ Finset.range s, _|
      ≤ (1 / ((r : ℝ) + (s : ℝ))) * ∑ v ∈ Finset.range s, |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((r : ℝ) + (s : ℝ))) *
          ∑ _v ∈ Finset.range s, ((10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv_step) (by positivity)
    _ = ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * ((10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 1 * ((10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) hrs_pos.le) (by positivity)
    _ = (10 * (r : ℝ) + 6 * (s : ℝ)) / (N : ℝ) := one_mul _

end PeriodicProfitEstimate

/-! ### Theorem 4 (``) and parameter-space corollary -/

section TheoremFourPeriodicLimit

/-- For $p \in [0, 1]^4$ and integers $r, s \ge 1$ with $\gamma := r / (r + s)$, if
`cPrimeSemigroup p γ` has a unique invariant probability measure $\pi$, then the periodic-pattern
mean profits `meanProfitPeriodicFin p r s (n + 3) stationary` converge as $n \to \infty$ to
`meanProfitInf p γ π`. -/
theorem tendsto_meanProfitPeriodicFin_of_existsUnique {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {π : ProbabilityMeasure (ℤ → Bool)}
    (huniq : ∃! π₀ : ProbabilityMeasure (ℤ → Bool),
      IsInvariantProbMeasure
        (cPrimeSemigroup p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hp
          (by positivity)
          (div_le_one_of_le₀ (by linarith) (by positivity))).toStronglyContinuousSemigroup
        π₀)
    (hπ : IsInvariantProbMeasure
      (cPrimeSemigroup p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hp
        (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))).toStronglyContinuousSemigroup
      π) :
    Tendsto
      (fun n : ℕ ↦
        meanProfitPeriodicFin p r s (n + 3)
          (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs
            (by omega : 3 ≤ n + 3)).stationary)
      atTop
      (𝓝 (meanProfitInf p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) (π : Measure (ℤ → Bool)))) := by
  let γ : ℝ := (r : ℝ) / ((r : ℝ) + (s : ℝ))
  have hmain : Tendsto
      (fun n : ℕ ↦
        meanProfitRandomFin p γ (by omega : 3 ≤ n + 3)
          (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs
            (by omega : 3 ≤ n + 3)).stationary)
      atTop (𝓝 (meanProfitInf p γ (π : Measure (ℤ → Bool)))) := by
    refine (tendsto_meanProfitInf_of_tendsto p γ
      (tendsto_statProbPeriodicFin_of_existsUnique hp hr hs huniq hπ)).congr fun n ↦ ?_
    rw [statProbPeriodicFin, meanProfitInf_embedProbMeasure]
  have herr : Tendsto
      (fun n : ℕ ↦
        meanProfitPeriodicFin p r s (n + 3)
          (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs
            (by omega : 3 ≤ n + 3)).stationary -
        meanProfitRandomFin p γ (by omega : 3 ≤ n + 3)
          (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs
            (by omega : 3 ≤ n + 3)).stationary)
      atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ (10 * (r : ℝ) + 6 * (s : ℝ)) / ((n + 3 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
    refine squeeze_zero_norm (fun n ↦ ?_) hnat
    exact abs_meanProfitPeriodicFin_sub_meanProfitRandomFin_le hp hr hs (by omega : 3 ≤ n + 3)
  simpa only [add_sub_cancel, add_zero] using hmain.add herr

/-- For $p \in [0, 1]^4$ and integers $r, s \ge 1$ with $\gamma := r / (r + s)$, if
`cPrimeSemigroup p γ` is ergodic (`IsErgodicSemigroup`) with invariant probability measure $\pi$
(`IsInvariantProbMeasure`), then the periodic-pattern equilibrium mean profits converge as
$N = n + 3 \to \infty$ to `meanProfitInf p γ π`. -/
theorem tendsto_meanProfitPeriodicFin {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hErg : IsErgodicSemigroup
      (cPrimeSemigroup p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hp
        (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))).toStronglyContinuousSemigroup)
    {π : ProbabilityMeasure (ℤ → Bool)}
    (hπ : IsInvariantProbMeasure
      (cPrimeSemigroup p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hp
        (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))).toStronglyContinuousSemigroup
      π) :
    Tendsto
      (fun n : ℕ ↦
        meanProfitPeriodicFin p r s (n + 3)
          (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs
            (by omega : 3 ≤ n + 3)).stationary)
      atTop
      (𝓝 (meanProfitInf p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) (π : Measure (ℤ → Bool)))) :=
  tendsto_meanProfitPeriodicFin_of_existsUnique hp hr hs
    hErg.existsUnique_isInvariantProbMeasure hπ

/-- Whenever $p \in [0, 1]^4$, $r, s \ge 1$, and `ergodicityCondition p (r / (r + s))` holds,
`cPrimeSemigroup` at $\gamma = r / (r + s)$ admits an invariant probability measure $\pi$ and the
periodic-pattern equilibrium mean profits converge as $N = n + 3 \to \infty$ to
`meanProfitInf p γ π`. -/
theorem tendsto_meanProfitPeriodicFin_of_ergodicityCondition {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hCond : ergodicityCondition p ((r : ℝ) / ((r : ℝ) + (s : ℝ)))) :
    ∃ π : ProbabilityMeasure (ℤ → Bool),
      IsInvariantProbMeasure
        (cPrimeSemigroup p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) hp
          (by positivity)
          (div_le_one_of_le₀ (by linarith) (by positivity))).toStronglyContinuousSemigroup
        π ∧
      Tendsto
        (fun n : ℕ ↦
          meanProfitPeriodicFin p r s (n + 3)
            (isUnichain_transMatAPrime_pow_mul_transMatB_pow hp hr hs
              (by omega : 3 ≤ n + 3)).stationary)
        atTop
        (𝓝 (meanProfitInf p ((r : ℝ) / ((r : ℝ) + (s : ℝ))) (π : Measure (ℤ → Bool)))) := by
  have hErg := cPrimeSemigroup_ergodic hp
    (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) hCond
  obtain ⟨π, hπ, -⟩ := hErg.existsUnique_isInvariantProbMeasure
  exact ⟨π, hπ, tendsto_meanProfitPeriodicFin hp hr hs hErg hπ⟩

end TheoremFourPeriodicLimit

end

end Papers.arxiv_2101_01778
