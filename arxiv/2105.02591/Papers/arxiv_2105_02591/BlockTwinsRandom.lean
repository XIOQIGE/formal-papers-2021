module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Tight multiple twins in permutations", arXiv:2105.02591,
   https://arxiv.org/abs/2105.02591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_2105_02591.TwinIndependence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Asymptotic Length of Block Multiple Twins in Random Permutations

Formalization of Subsection `5.1` (`\ref{Theorem Block Twins Random}`) of Dudek, Grytczuk, and
Ruciński (*Tight multiple twins in permutations*, `arXiv:2105.02591`), establishing the
asymptotically almost sure (a.a.s.) order of magnitude of the longest block $r$-twins in a uniform
random permutation $\Pi_n \in S_n$ for every fixed integer $r \ge 2$ under standard Lean axioms:

1. **Finite-space moment bounds (`MomentBounds`)**: union bound (`prob_exists_mem_le_sum_prob`)
   and second-moment Chebyshev bound (`prob_forall_notMem_le_chebyshev`) on `Equiv.Perm (Fin n)`.
2. **Asymptotic helpers (`AsymptoticHelpers`)**: growth rates, Stirling factorial bounds
   (`factorial_ge_pow_div_exp`, `eventually_exp_mul_log_sub_ge`,
   `eventually_factorial_pow_le`), and an a.a.s. floor-sandwich criterion
   (`aas_div_L_near_of_floor_bounds`).
3. **Block $r$-twins (`btPerm_aas`, Theorem `5.1` / `\ref{Theorem Block Twins Random}`)**:
   $$bt^{(r)}(\Pi_n) = \left(\frac{r}{r - 1} + o(1)\right) \frac{\log n}{\log \log n}
   \quad \text{a.a.s.}$$
   Proved via the first-moment method (Markov's inequality) on $X(k^+)$ using `\eqref{1|k!}`
   (`prob_twinEvent_eq`) and Stirling's lower bound, together with the second-moment method
   (Chebyshev's inequality) on $X(k^-)$ using Lemma `\ref{ABCD}` (`prob_twinEvent_inter_eq` for
   $s \in \{r - 1, r\}$ and `prob_twinEvent_inter_le_of_le` for $s \le r - 2$).

## Main declarations

- `prob_exists_mem_le_sum_prob`, `prob_forall_notMem_le_chebyshev`
- `tendsto_log_div_log_log_atTop`, `eventually_two_mul_r_mul_floor_le`, `factorial_ge_pow_div_exp`,
  `eventually_exp_mul_log_sub_ge`, `eventually_factorial_pow_le`, `tendsto_exp_neg_mul_log_zero`,
  `tendsto_exp_neg_lllog_plus_llog_zero`, `aas_div_L_near_of_floor_bounds`
- `finsetOrderEmb_map_emb`
- `btPerm_aas` (Theorem `5.1` / `\ref{Theorem Block Twins Random}`)

## Source correspondence

- `main.tex` (`arXiv:2105.02591`): Section 5 (``),
  Subsection `5.1` (Theorem `\ref{Theorem Block Twins Random}`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2105_02591

/-- Discrete measurable space on `Equiv.Perm (Fin n)` for finite probability calculations. -/
local instance instMeasurableSpacePermBlockRand (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-! ### 1. Finite-Space First and Second Moment Bounds -/

section MomentBounds

private lemma card_filter_mem_eq_sum_ite {α : Type*} [DecidableEq α] (U S : Finset α)
    (hSU : S ⊆ U) : #S = ∑ x ∈ U, if x ∈ S then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSU,
    Finset.sum_const, smul_eq_mul, mul_one]

/-- First-moment (union) bound on `Equiv.Perm (Fin n)`. -/
lemma prob_exists_mem_le_sum_prob {n : ℕ} {ι : Type*} (I : Finset ι)
    (E : ι → Set (Equiv.Perm (Fin n))) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {π : Equiv.Perm (Fin n) | ∃ i ∈ I, π ∈ E i} ≤
      ∑ i ∈ I, (Equiv.Perm.uniformMeasure (Fin n)).real (E i) := by
  have heq : {π : Equiv.Perm (Fin n) | ∃ i ∈ I, π ∈ E i} = ⋃ i ∈ I, E i := by
    ext π; simp
  rw [heq]
  exact measureReal_biUnion_finset_le I E

/-- Second-moment (Chebyshev) bound on `Equiv.Perm (Fin n)`. -/
lemma prob_forall_notMem_le_chebyshev {n : ℕ} {ι : Type*} (I : Finset ι)
    (E : ι → Set (Equiv.Perm (Fin n)))
    (hμ_pos : 0 < ∑ i ∈ I, (Equiv.Perm.uniformMeasure (Fin n)).real (E i)) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {π : Equiv.Perm (Fin n) | ∀ i ∈ I, π ∉ E i} ≤
      ((∑ i ∈ I, ∑ j ∈ I, (Equiv.Perm.uniformMeasure (Fin n)).real (E i ∩ E j)) -
        (∑ i ∈ I, (Equiv.Perm.uniformMeasure (Fin n)).real (E i)) ^ 2) /
      (∑ i ∈ I, (Equiv.Perm.uniformMeasure (Fin n)).real (E i)) ^ 2 := by
  classical
  let AllPerm := (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let ZeroSet := AllPerm.filter fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ I, π ∉ E i
  let Ev : ι → Finset (Equiv.Perm (Fin n)) := fun i ↦ AllPerm.filter fun π ↦ π ∈ E i
  have hmem_Ev : ∀ (i : ι) (π : Equiv.Perm (Fin n)), π ∈ Ev i ↔ π ∈ E i := fun i π ↦ by
    simp [Ev, AllPerm]
  let X : Equiv.Perm (Fin n) → ℝ := fun π ↦ ((I.filter fun i ↦ π ∈ E i).card : ℝ)
  let N : ℝ := (n.factorial : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let μ : ℝ := ∑ i ∈ I, (Equiv.Perm.uniformMeasure (Fin n)).real (E i)
  let S₂ : ℝ := ∑ i ∈ I, ∑ j ∈ I, (Equiv.Perm.uniformMeasure (Fin n)).real (E i ∩ E j)
  have hX_nat : ∀ π : Equiv.Perm (Fin n),
      #(I.filter fun i ↦ π ∈ E i) = ∑ i ∈ I, if π ∈ Ev i then (1 : ℕ) else 0 := fun π ↦ by
    have h1 : #(I.filter fun i ↦ π ∈ E i) = ∑ i ∈ I, if π ∈ E i then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hpi : π ∈ E i
    · have hmem : π ∈ Ev i := (hmem_Ev i π).mpr hpi; simp [hpi, hmem]
    · have hmem : π ∉ Ev i := fun h ↦ hpi ((hmem_Ev i π).mp h); simp [hpi, hmem]
  have hX_zero : ∀ π ∈ ZeroSet, X π = 0 := fun π hπ ↦ by
    dsimp only [X]; rw [hX_nat]
    have h0 : ∑ i ∈ I, (if π ∈ Ev i then (1 : ℕ) else 0) = 0 := Finset.sum_eq_zero fun i hi ↦
      ite_eq_right (fun h ↦ absurd ((hmem_Ev i π).mp h) ((Finset.mem_filter.mp hπ).2 i hi))
    rw [h0, Nat.cast_zero]
  have hsum_X : ∑ π ∈ AllPerm, X π = N * μ := by
    have hnat : ∑ π ∈ AllPerm, #(I.filter fun i ↦ π ∈ E i) = ∑ i ∈ I, #(Ev i) := by
      simp_rw [hX_nat]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦
        (card_filter_mem_eq_sum_ite AllPerm (Ev i) (Finset.filter_subset _ _)).symm
    have hcast : ∑ π ∈ AllPerm, X π = ∑ i ∈ I, (#(Ev i) : ℝ) := by
      have hc : ((∑ π ∈ AllPerm, #(I.filter fun i ↦ π ∈ E i) : ℕ) : ℝ) =
          ((∑ i ∈ I, #(Ev i) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [X] using hc
    have hμ_eq : μ = (∑ i ∈ I, (#(Ev i) : ℝ)) / N := by
      have hset_i : ∀ i : ι, E i = (Ev i : Set (Equiv.Perm (Fin n))) := fun i ↦ by
        ext π; exact (hmem_Ev i π).symm
      dsimp only [μ, N]
      simp_rw [hset_i, Equiv.Perm.uniformMeasure_real_finset, Fintype.card_fin, ← Finset.sum_div]
    rw [hcast, hμ_eq, mul_div_cancel₀ _ hN_pos.ne']
  have hsum_X2 : ∑ π ∈ AllPerm, (X π) ^ 2 = N * S₂ := by
    have hnat : ∑ π ∈ AllPerm, (#(I.filter fun i ↦ π ∈ E i)) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, #(Ev i ∩ Ev j) := by
      calc
        ∑ π ∈ AllPerm, (#(I.filter fun i ↦ π ∈ E i)) ^ 2
            = ∑ π ∈ AllPerm, ∑ i ∈ I, ∑ j ∈ I, if π ∈ Ev i ∩ Ev j then (1 : ℕ) else 0 := by
                refine Finset.sum_congr rfl fun π _ ↦ ?_
                rw [sq, hX_nat, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases hpi : π ∈ Ev i <;> by_cases hpj : π ∈ Ev j <;> simp [hpi, hpj]
        _ = ∑ i ∈ I, ∑ π ∈ AllPerm, ∑ j ∈ I, if π ∈ Ev i ∩ Ev j then (1 : ℕ) else 0 :=
              Finset.sum_comm
        _ = ∑ i ∈ I, ∑ j ∈ I, ∑ π ∈ AllPerm, if π ∈ Ev i ∩ Ev j then (1 : ℕ) else 0 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i ∈ I, ∑ j ∈ I, #(Ev i ∩ Ev j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
                (card_filter_mem_eq_sum_ite AllPerm (Ev i ∩ Ev j)
                  (Finset.inter_subset_left.trans (Finset.filter_subset _ _))).symm
    have hcast : ∑ π ∈ AllPerm, (X π) ^ 2 = ∑ i ∈ I, ∑ j ∈ I, (#(Ev i ∩ Ev j) : ℝ) := by
      have hc : ((∑ π ∈ AllPerm, (#(I.filter fun i ↦ π ∈ E i)) ^ 2 : ℕ) : ℝ) =
          ((∑ i ∈ I, ∑ j ∈ I, #(Ev i ∩ Ev j) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [X] using hc
    have hS2_eq : S₂ = (∑ i ∈ I, ∑ j ∈ I, (#(Ev i ∩ Ev j) : ℝ)) / N := by
      have hset_ij : ∀ i j : ι, E i ∩ E j = ((Ev i ∩ Ev j : Finset (Equiv.Perm (Fin n))) :
          Set (Equiv.Perm (Fin n))) := fun i j ↦ by ext π; simp [hmem_Ev]
      dsimp only [S₂, N]
      simp_rw [hset_ij, Equiv.Perm.uniformMeasure_real_finset, Fintype.card_fin, ← Finset.sum_div]
    rw [hcast, hS2_eq, mul_div_cancel₀ _ hN_pos.ne']
  have hall_card : (#AllPerm : ℝ) = N := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hvar_bound : (#ZeroSet : ℝ) * μ ^ 2 ≤ N * (S₂ - μ ^ 2) := by
    calc
      (#ZeroSet : ℝ) * μ ^ 2 = ∑ π ∈ ZeroSet, (X π - μ) ^ 2 := by
        rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [hX_zero π hπ]),
          Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ π ∈ AllPerm, (X π - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ = (∑ π ∈ AllPerm, (X π) ^ 2) - 2 * μ * (∑ π ∈ AllPerm, X π) + (#AllPerm : ℝ) * μ ^ 2 := by
        rw [Finset.sum_congr rfl (fun π _ ↦ by ring : ∀ π ∈ AllPerm,
          (X π - μ) ^ 2 = (X π) ^ 2 - 2 * μ * X π + μ ^ 2),
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
      _ = N * (S₂ - μ ^ 2) := by rw [hsum_X2, hsum_X, hall_card]; ring
  have hset_zero : {π : Equiv.Perm (Fin n) | ∀ i ∈ I, π ∉ E i} =
      (ZeroSet : Set (Equiv.Perm (Fin n))) := by ext π; simp [ZeroSet, AllPerm]
  rw [hset_zero, Equiv.Perm.uniformMeasure_real_finset, Fintype.card_fin]
  change (#ZeroSet : ℝ) / N ≤ (S₂ - μ ^ 2) / μ ^ 2
  rw [div_le_div_iff₀ hN_pos (sq_pos_of_pos hμ_pos)]
  nlinarith

end MomentBounds

/-! ### 2. Common Asymptotic Helpers -/

section AsymptoticHelpers

private lemma tendsto_log_div_self_zero :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private lemma tendsto_log_sq_div_self_zero :
    Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero

private lemma tendsto_log_log_sq_div_log_zero :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n) ^ 2 / Real.log n) atTop (𝓝 0) :=
  tendsto_log_sq_div_self_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- `Real.log n / Real.log (Real.log n) → ∞` as `n → ∞`. -/
lemma tendsto_log_div_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)) atTop atTop := by
  have hinv : Tendsto (fun x : ℝ ↦ (Real.log x / x)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero <| by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_log_div_self_zero, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx)
  exact (hinv.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr
    fun n ↦ by simp [inv_div]

private lemma tendsto_log_log_log_div_log_log_zero :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log n)) / Real.log (Real.log n))
      atTop (𝓝 0) :=
  tendsto_log_div_self_zero.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma tendsto_L_div_self_zero :
    Tendsto (fun n : ℕ ↦ (Real.log n / Real.log (Real.log n)) / (n : ℝ)) atTop (𝓝 0) := by
  have hllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ ↦ (Real.log n / (n : ℝ)) * (1 / Real.log (Real.log n)))
      atTop (𝓝 0) := by
    simpa using (tendsto_log_div_self_zero.comp tendsto_natCast_atTop_atTop).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hllog_top)
  exact h1.congr fun n ↦ by ring

/-- Eventually `2 * r * ⌊c * L(n)⌋₊ ≤ n`. -/
lemma eventually_two_mul_r_mul_floor_le {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      2 * r * ⌊c * (Real.log n / Real.log (Real.log n))⌋₊ ≤ n := by
  have hpos : (0 : ℝ) < 1 / (2 * (r : ℝ) * c) :=
    div_pos zero_lt_one (mul_pos (mul_pos two_pos (Nat.cast_pos.mpr hr)) hc)
  filter_upwards [tendsto_L_div_self_zero.eventually (eventually_le_nhds hpos),
    eventually_ge_atTop (3 : ℕ)] with n hsmall hn3
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1_le_logn : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith [Real.exp_one_lt_d9]
  have hk_le : (⌊c * (Real.log n / Real.log (Real.log n))⌋₊ : ℝ) ≤
      c * (Real.log n / Real.log (Real.log n)) :=
    Nat.floor_le (mul_nonneg hc.le
      (div_nonneg (zero_le_one.trans h1_le_logn) (Real.log_nonneg h1_le_logn)))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h1 := (div_le_iff₀ hn_pos).mp hsmall
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (r : ℝ) * c)
  have hcancel : (2 * (r : ℝ) * c) * (1 / (2 * (r : ℝ) * c)) = 1 :=
    mul_one_div_cancel (mul_ne_zero (mul_ne_zero two_ne_zero hr_pos.ne') hc.ne')
  have hreal : ((2 * r * ⌊c * (Real.log n / Real.log (Real.log n))⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast; nlinarith
  exact_mod_cast hreal

/-- Stirling lower bound `(k / e)^k ≤ k!` for all `k : ℕ`. -/
lemma factorial_ge_pow_div_exp (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) := by
      rw [Real.one_le_sqrt]
      nlinarith [Real.two_le_pi, show (1 : ℝ) ≤ k by exact_mod_cast hk]
    calc
      ((k : ℝ) / Real.exp 1) ^ k = 1 * ((k : ℝ) / Real.exp 1) ^ k := (one_mul _).symm
      _ ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)
      _ ≤ (k.factorial : ℝ) := Stirling.le_factorial_stirling k

/-- Upper-threshold asymptotic inequality for `k_plus n = ⌊(c + δ / 2) * L n⌋₊ + 1`. -/
lemma eventually_exp_mul_log_sub_ge {c a δ B : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hδ : 0 < δ) :
    let L : ℕ → ℝ := fun n ↦ Real.log n / Real.log (Real.log n)
    let k_plus : ℕ → ℕ := fun n ↦ ⌊(c + δ / 2) * L n⌋₊ + 1
    let η := a * (δ / 2)
    ∀ᶠ n : ℕ in atTop,
      (a * c + η / 2) * Real.log n ≤ a * (k_plus n : ℝ) * (Real.log (k_plus n) - B) := by
  intro L k_plus η
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hL_top : Tendsto L atTop atTop := tendsto_log_div_log_log_atTop
  let η₂ : ℝ := (η / 2) / (a * c + η)
  have hη₂_pos : 0 < η₂ := by positivity
  let M : ℝ := |Real.log (c + δ / 2)| + |B|
  have h3 : ∀ᶠ n : ℕ in atTop,
      (Real.log (Real.log (Real.log n)) + M) / Real.log (Real.log n) ≤ η₂ := by
    have hc0 : Tendsto (fun n : ℕ ↦
        Real.log (Real.log (Real.log n)) / Real.log (Real.log n) +
          M / Real.log (Real.log n)) atTop (𝓝 0) := by
      simpa using tendsto_log_log_log_div_log_log_zero.add (tendsto_const_nhds.div_atTop hllog_top)
    filter_upwards [hc0.eventually (eventually_le_nhds hη₂_pos)] with n hn
    rwa [add_div]
  filter_upwards [hL_top.eventually (eventually_ge_atTop (1 / (c + δ / 2))),
    hllog_top.eventually (eventually_ge_atTop 1), h3, eventually_ge_atTop (2 : ℕ)] with
    n hnL hnll hnM hn2
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hllogn_pos : 0 < Real.log (Real.log n) := by linarith
  have hL_pos : 0 < L n := div_pos hlogn_pos hllogn_pos
  have hk_gt : (c + δ / 2) * L n < (k_plus n : ℝ) := by
    dsimp only [k_plus]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have h1_le_cL : 1 ≤ (c + δ / 2) * L n := by
    have hmul := mul_le_mul_of_nonneg_left hnL (by positivity : 0 ≤ c + δ / 2)
    rwa [mul_one_div_cancel (by positivity)] at hmul
  have hlogk_ge : (1 - η₂) * Real.log (Real.log n) ≤ Real.log (k_plus n) - B := by
    have h1 := Real.log_le_log (by positivity) hk_gt.le
    rw [Real.log_mul (by positivity) hL_pos.ne', Real.log_div hlogn_pos.ne' hllogn_pos.ne'] at h1
    have hM_le : Real.log (Real.log (Real.log n)) + M ≤ η₂ * Real.log (Real.log n) :=
      (div_le_iff₀ hllogn_pos).mp hnM
    have hneg_lc : -|Real.log (c + δ / 2)| ≤ Real.log (c + δ / 2) := neg_abs_le _
    have hB_le : B ≤ |B| := le_abs_self _
    dsimp only [M] at hM_le
    linarith
  have hac_pos : 0 < a * c := by positivity
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hacη : a * c + η ≠ 0 := by positivity
  have hη_ident : (a * c + η) * (1 - η₂) = a * c + η / 2 := by
    dsimp only [η₂]; field_simp [hacη]; ring
  have hnn : 0 ≤ (1 - η₂) * Real.log (Real.log n) := by
    have : η₂ ≤ 1 := by dsimp only [η₂]; rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hak_ge : (a * c + η) * L n ≤ a * (k_plus n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk_gt.le ha.le
    dsimp only [η]; linarith
  calc
    (a * c + η / 2) * Real.log n
        = ((a * c + η) * (1 - η₂)) * (L n * Real.log (Real.log n)) := by
          dsimp only [L]; rw [hη_ident, div_mul_cancel₀ _ hllogn_pos.ne']
    _ = ((a * c + η) * L n) * ((1 - η₂) * Real.log (Real.log n)) := by ring
    _ ≤ (a * (k_plus n : ℝ)) * (Real.log (k_plus n) - B) :=
          mul_le_mul hak_ge hlogk_ge hnn (by positivity)

/-- Lower-threshold factorial bound for `k_minus n = ⌊c * L n⌋₊`. -/
lemma eventually_factorial_pow_le {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    let L : ℕ → ℝ := fun n ↦ Real.log n / Real.log (Real.log n)
    let k_minus : ℕ → ℕ := fun n ↦ ⌊c * L n⌋₊
    let A : ℝ := (m : ℝ) * c
    ∀ᶠ n : ℕ in atTop,
      1 ≤ k_minus n ∧ (k_minus n : ℝ) ≤ Real.log n ∧
      ((k_minus n).factorial : ℝ) ^ m ≤
        Real.exp (A * Real.log n -
          (A / 2) * (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n))) := by
  intro L k_minus A
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hlllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log n))) atTop atTop :=
    Real.tendsto_log_atTop.comp hllog_top
  filter_upwards [tendsto_log_div_log_log_atTop.eventually (eventually_ge_atTop (2 / c)),
    hllog_top.eventually (eventually_ge_atTop (max 2 c)),
    hlllog_top.eventually (eventually_ge_atTop (2 * Real.log c)),
    eventually_ge_atTop (2 : ℕ)] with n hnL hnll hn_logc hn2
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hllogn_pos : 0 < Real.log (Real.log n) :=
    lt_of_lt_of_le two_pos ((le_max_left 2 c).trans hnll)
  have hL_pos : 0 < L n := div_pos hlogn_pos hllogn_pos
  have hk_le_cL : (k_minus n : ℝ) ≤ c * L n := Nat.floor_le (by positivity)
  have hk_gt : c * L n - 1 < (k_minus n : ℝ) := Nat.sub_one_lt_floor _
  have h2_le_cL : 2 ≤ c * L n := by
    have hmul := mul_le_mul_of_nonneg_left hnL hc.le
    rwa [mul_div_cancel₀ 2 hc.ne'] at hmul
  have hk_ge_one : 1 ≤ k_minus n := by
    have : (1 : ℝ) < (k_minus n : ℝ) := by linarith
    exact_mod_cast this.le
  have hk_pos : (0 : ℝ) < k_minus n := Nat.cast_pos.mpr hk_ge_one
  have hk_le_logn : (k_minus n : ℝ) ≤ Real.log n := by
    have hc_le : c ≤ Real.log (Real.log n) := (le_max_right 2 c).trans hnll
    have hdiv_le : c * L n ≤ Real.log n := by
      dsimp only [L]; rw [mul_div_assoc', div_le_iff₀ hllogn_pos]; nlinarith
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hA_pos : 0 < A := by positivity
  refine ⟨hk_ge_one, hk_le_logn, ?_⟩
  have hfac_nat : ((k_minus n).factorial : ℝ) ≤ (k_minus n : ℝ) ^ (k_minus n) := by
    exact_mod_cast Nat.factorial_le_pow (k_minus n)
  have hpow_nat : ((k_minus n).factorial : ℝ) ^ m ≤ (k_minus n : ℝ) ^ (m * k_minus n) := by
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hfac_nat m
  have hexp_le : (((m * k_minus n : ℕ) : ℝ)) ≤ A * L n := by
    rw [Nat.cast_mul]; dsimp only [A]; nlinarith
  have hlogk_le : Real.log (k_minus n) ≤
      Real.log (Real.log n) - (1 / 2) * Real.log (Real.log (Real.log n)) := by
    have h1 := Real.log_le_log hk_pos hk_le_cL
    rw [Real.log_mul hc.ne' hL_pos.ne', Real.log_div hlogn_pos.ne' hllogn_pos.ne'] at h1
    linarith
  have hlogk_nn : 0 ≤ Real.log (k_minus n) := Real.log_nonneg (by exact_mod_cast hk_ge_one)
  have hlog_prod : (((m * k_minus n : ℕ) : ℝ)) * Real.log (k_minus n) ≤
      A * Real.log n -
        (A / 2) * (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) := by
    calc
      (((m * k_minus n : ℕ) : ℝ)) * Real.log (k_minus n)
          ≤ (A * L n) * Real.log (k_minus n) := mul_le_mul_of_nonneg_right hexp_le hlogk_nn
      _ ≤ (A * L n) * (Real.log (Real.log n) - (1 / 2) * Real.log (Real.log (Real.log n))) :=
            mul_le_mul_of_nonneg_left hlogk_le (by positivity)
      _ = A * Real.log n -
            (A / 2) * (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) := by
            dsimp only [L]
            have hne : Real.log (Real.log n) ≠ 0 := hllogn_pos.ne'
            field_simp [hne]
  calc
    ((k_minus n).factorial : ℝ) ^ m ≤ (k_minus n : ℝ) ^ (m * k_minus n) := hpow_nat
    _ = Real.exp ((((m * k_minus n : ℕ) : ℝ)) * Real.log (k_minus n)) := by
          rw [← Real.rpow_natCast (k_minus n : ℝ), Real.rpow_def_of_pos hk_pos, mul_comm]
    _ ≤ Real.exp (A * Real.log n -
          (A / 2) * (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n))) :=
          Real.exp_le_exp.mpr hlog_prod

/-- Exponential decay `exp (-η * log n) → 0` for `η > 0`. -/
lemma tendsto_exp_neg_mul_log_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ Real.exp (-η * Real.log n)) atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hneg : Tendsto (fun n : ℕ ↦ -η * Real.log n) atTop atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp (hlog_top.const_mul_atTop hη)).congr
      fun n ↦ by dsimp only [Function.comp]; ring
  exact Real.tendsto_exp_atBot.comp hneg

/-- Exponential decay of `exp (-a * log n * log log log n / log log n + b * log log n)`. -/
lemma tendsto_exp_neg_lllog_plus_llog_zero {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦
      Real.exp (-a * (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) +
        b * Real.log (Real.log n))) atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hlllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log n))) atTop atTop :=
    Real.tendsto_log_atTop.comp hllog_top
  have harg : Tendsto (fun n : ℕ ↦
      -a * (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) +
        b * Real.log (Real.log n)) atTop atBot := by
    have hfactor : Tendsto (fun n : ℕ ↦
        (Real.log n / Real.log (Real.log n)) *
          (-a * Real.log (Real.log (Real.log n)) +
            b * (Real.log (Real.log n) ^ 2 / Real.log n))) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ ↦ -a * Real.log (Real.log (Real.log n))) atTop atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp (hlllog_top.const_mul_atTop ha)).congr
          fun n ↦ by dsimp only [Function.comp]; ring
      have h2 : Tendsto (fun n : ℕ ↦ b * (Real.log (Real.log n) ^ 2 / Real.log n))
          atTop (𝓝 0) := by
        simpa using tendsto_log_log_sq_div_log_zero.const_mul b
      exact tendsto_log_div_log_log_atTop.atTop_mul_atBot₀ (h1.atBot_add h2)
    refine hfactor.congr' ?_
    filter_upwards [hlog_top.eventually (eventually_gt_atTop 0),
      hllog_top.eventually (eventually_gt_atTop 0)] with n hlogn_pos hllogn_pos
    field_simp [hlogn_pos.ne', hllogn_pos.ne']
  exact Real.tendsto_exp_atBot.comp harg

/-- Sandwich criterion for `Aas` convergence of `f n / (Real.log n / Real.log (Real.log n))` to
`c` using floor thresholds `k_minus` and `k_plus`. -/
lemma aas_div_L_near_of_floor_bounds (f : ∀ n : ℕ, Equiv.Perm (Fin n) → ℕ)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hlow_aas : Aas fun n : ℕ ↦
      {π : Equiv.Perm (Fin n) | ⌊c * (Real.log n / Real.log (Real.log n))⌋₊ ≤ f n π})
    (hhigh_aas : Aas fun n : ℕ ↦
      {π : Equiv.Perm (Fin n) |
        f n π < ⌊(c + min (ε / 2) (1 / 2) / 2) * (Real.log n / Real.log (Real.log n))⌋₊ + 1}) :
    Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) |
      |(f n π : ℝ) / (Real.log n / Real.log (Real.log n)) - c| < ε} := by
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let L : ℕ → ℝ := fun n ↦ Real.log n / Real.log (Real.log n)
  let k₁ : ℕ → ℕ := fun n ↦ ⌊c * L n⌋₊
  let k₂ : ℕ → ℕ := fun n ↦ ⌊(c + δ / 2) * L n⌋₊ + 1
  have hk₁_ev : ∀ᶠ n : ℕ in atTop, (c - δ) * L n ≤ (k₁ n : ℝ) := by
    filter_upwards [tendsto_log_div_log_log_atTop.eventually (eventually_ge_atTop (2 / δ))]
      with n hnL
    change 2 / δ ≤ L n at hnL
    have hmul := mul_le_mul_of_nonneg_left hnL hδ_pos.le
    rw [mul_div_cancel₀ 2 hδ_pos.ne'] at hmul
    linarith [Nat.sub_one_lt_floor (c * L n)]
  have hk₂_ev : ∀ᶠ n : ℕ in atTop, (k₂ n : ℝ) ≤ (c + δ) * L n := by
    filter_upwards [tendsto_log_div_log_log_atTop.eventually (eventually_ge_atTop (4 / δ))]
      with n hnL
    change 4 / δ ≤ L n at hnL
    have hL_nn : 0 ≤ L n := (lt_of_lt_of_le (by positivity) hnL).le
    have hmul := mul_le_mul_of_nonneg_left hnL hδ_pos.le
    have hcancel : δ * (4 / δ) = 4 := mul_div_cancel₀ 4 hδ_pos.ne'
    dsimp only [k₂]; rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ (c + δ / 2) * L n by positivity)]
  have hcomb : Aas fun n : ℕ ↦
      {π : Equiv.Perm (Fin n) | k₁ n ≤ f n π} ∩ {π : Equiv.Perm (Fin n) | f n π < k₂ n} :=
    hlow_aas.inter hhigh_aas
  apply aas_of_compl_tendsto_zero
  have hcompl_comb : Tendsto (fun n : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin n)).real
      ({π : Equiv.Perm (Fin n) | k₁ n ≤ f n π} ∩ {π : Equiv.Perm (Fin n) | f n π < k₂ n})ᶜ)
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin n)).real
        ({π : Equiv.Perm (Fin n) | k₁ n ≤ f n π} ∩ {π : Equiv.Perm (Fin n) | f n π < k₂ n})ᶜ) =
        fun n : ℕ ↦ 1 - (Equiv.Perm.uniformMeasure (Fin n)).real
          ({π : Equiv.Perm (Fin n) | k₁ n ≤ f n π} ∩ {π : Equiv.Perm (Fin n) | f n π < k₂ n}) := by
      ext n; rw [measureReal_compl MeasurableSpace.measurableSet_top, probReal_univ]
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcompl_comb
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hk₁_ev, hk₂_ev, tendsto_log_div_log_log_atTop.eventually (eventually_gt_atTop 0)]
    with n hk₁ hk₂ hLn
  refine measureReal_mono (fun π hπ ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff] at hπ ⊢
  intro ⟨hlo, hhi⟩
  apply hπ
  rw [abs_lt]
  have hlo' : (c - δ) * L n ≤ (f n π : ℝ) := hk₁.trans (Nat.cast_le.mpr hlo)
  have hhi' : (f n π : ℝ) < (c + δ) * L n := lt_of_lt_of_le (Nat.cast_lt.mpr hhi) hk₂
  dsimp only [L] at hLn hlo' hhi'
  exact ⟨by have := (le_div_iff₀ hLn).mpr hlo'; linarith,
    by have := (div_lt_iff₀ hLn).mpr hhi'; linarith⟩

end AsymptoticHelpers

/-! ### 3. Block Twins in Random Permutations (`\ref{Theorem Block Twins Random}`) -/

section BlockTwinsRandom

private def IsKSpread (n r k : ℕ) (t : Fin r → Fin n) : Prop :=
  (∀ j : Fin (r - 1), (t ⟨j.1, by omega⟩).1 + k ≤ (t ⟨j.1 + 1, by omega⟩).1) ∧
  (∀ hr : 1 ≤ r, (t ⟨r - 1, by omega⟩).1 + k ≤ n)

private instance instDecidableIsKSpread (n r k : ℕ) (t : Fin r → Fin n) :
    Decidable (IsKSpread n r k t) :=
  instDecidableAnd

private lemma isKSpread_sep {n r k : ℕ} {t : Fin r → Fin n}
    (ht : IsKSpread n r k t) {a b : Fin r} (hab : a < b) :
    (t a).1 + k ≤ (t b).1 := by
  have hab' : a.1 < b.1 := hab
  have hstep : ∀ d : ℕ, ∀ hb : a.1 + 1 + d < r, (t a).1 + k ≤ (t ⟨a.1 + 1 + d, hb⟩).1 := by
    intro d; induction d with
    | zero => intro hb; exact ht.1 ⟨a.1, by omega⟩
    | succ d ih =>
      intro hb
      have hprev := ih (by omega)
      have hnext := ht.1 ⟨a.1 + 1 + d, by omega⟩
      have heq1 : (⟨(⟨a.1 + 1 + d, by omega⟩ : Fin r).1, by omega⟩ : Fin r) =
          ⟨a.1 + 1 + d, by omega⟩ := Fin.ext rfl
      have heq2 : (⟨(⟨a.1 + 1 + d, by omega⟩ : Fin r).1 + 1, by omega⟩ : Fin r) =
          ⟨a.1 + 1 + (d + 1), hb⟩ := Fin.ext (by dsimp only; omega)
      rw [heq1, heq2] at hnext
      omega
  have hidx : (⟨a.1 + 1 + (b.1 - a.1 - 1), by omega⟩ : Fin r) = b :=
    Fin.ext (by dsimp only; omega)
  exact hidx ▸ hstep (b.1 - a.1 - 1) (by omega)

private lemma isKSpread_bound {n r k : ℕ} {t : Fin r → Fin n}
    (ht : IsKSpread n r k t) (a : Fin r) : (t a).1 + k ≤ n := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 a)
  let last : Fin r := ⟨r - 1, by omega⟩
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt a.2) with heq | hlt
  · have ha : a = last := Fin.ext heq; rw [ha]; exact ht.2 hr
  · have hsep := isKSpread_sep ht (a := a) (b := last) (Fin.mk_lt_mk.mpr hlt)
    have hlast := ht.2 hr; dsimp only [last] at hsep hlast; omega

private noncomputable def blockFamily {n r k : ℕ} (t : Fin r → Fin n) (ht : IsKSpread n r k t) :
    DisjointKFamily n r k where
  sets a := Finset.univ.map (shiftEmb (t a).1 (isKSpread_bound ht a)).toEmbedding
  card_eq a := by simp
  pairwise_disjoint a b hab := by
    rw [Finset.disjoint_left]
    rintro x hxa hxb
    rcases Finset.mem_map.mp hxa with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hxb with ⟨j, _, hj⟩
    simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply, Fin.ext_iff] at hj
    have hi : i.1 < k := i.2
    have hjk : j.1 < k := j.2
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have := isKSpread_sep ht hlt; omega
    · exact hab heq
    · have := isKSpread_sep ht hgt; omega

private lemma strictMono_fin_eq {k : ℕ} {α : Type*} [LinearOrder α]
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (hrng : Set.range f = Set.range g) : f = g := by
  have hnat : ∀ (m : ℕ) (hm : m < k), f ⟨m, hm⟩ = g ⟨m, hm⟩ := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      obtain ⟨l, hl⟩ := hrng ▸ Set.mem_range_self (⟨m, hm⟩ : Fin k)
      rcases lt_trichotomy l.1 m with hlm | hlm | hml
      · have heq := ih l.1 hlm l.isLt; rw [← heq] at hl
        exact absurd (hf.injective hl)
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · have hleq : l = ⟨m, hm⟩ := Fin.ext hlm; subst hleq; exact hl.symm
      · obtain ⟨q, hq⟩ := hrng.symm ▸ Set.mem_range_self (⟨m, hm⟩ : Fin k)
        have hfq : f q < f ⟨m, hm⟩ := by rw [hq, ← hl]; exact hg (Fin.mk_lt_mk.mpr hml)
        have hqm : q.1 < m := Fin.mk_lt_mk.mp (hf.lt_iff_lt.mp hfq)
        have heq := ih q.1 hqm q.isLt; rw [heq] at hq
        exact absurd (hg.injective hq)
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  ext x; exact hnat x.1 x.isLt

/-- The canonical order-embedding enumerating the image of an order-embedding `e : Fin k ↪o Fin n`
equals `e`. -/
lemma finsetOrderEmb_map_emb {n k : ℕ} (e : Fin k ↪o Fin n)
    (hcard : #(Finset.univ.map e.toEmbedding) = k) :
    finsetOrderEmb (Finset.univ.map e.toEmbedding) hcard = e := by
  have hrng : Set.range (finsetOrderEmb (Finset.univ.map e.toEmbedding) hcard) = Set.range e := by
    rw [range_finsetOrderEmb, Finset.coe_map, Finset.coe_univ, Set.image_univ]; rfl
  exact DFunLike.ext' (strictMono_fin_eq (finsetOrderEmb _ _).strictMono e.strictMono hrng)

private lemma hasBlockRTwins_iff_exists_kSpread {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin n)) :
    HasBlockRTwins π r k ↔
      ∃ (t : Fin r → Fin n) (ht : IsKSpread n r k t), π ∈ twinEvent (blockFamily t ht) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨emb, hblk, hdisj, hsim⟩
    have hex : ∀ a : Fin r, ∃ (s : ℕ) (hs : s + k ≤ n), emb a = shiftEmb s hs :=
      fun a ↦ exists_shiftEmb_of_isBlockEmb hk (hblk a)
    let s : Fin r → ℕ := fun a ↦ (hex a).choose
    have hs_bound : ∀ a : Fin r, s a + k ≤ n := fun a ↦ (hex a).choose_spec.1
    have hs_eq : ∀ a : Fin r, emb a = shiftEmb (s a) (hs_bound a) := fun a ↦ (hex a).choose_spec.2
    have hs_inj : Function.Injective s := by
      intro a b hab; by_contra hne
      have hk0 : Fin k := ⟨0, hk⟩
      have h2 : emb a hk0 ∈ Set.range (emb b) := ⟨hk0, Fin.ext (by
        rw [hs_eq a, hs_eq b]; simp only [shiftEmb_apply]; omega)⟩
      exact Set.disjoint_left.mp (hdisj a b hne) (Set.mem_range_self hk0) h2
    let σ : Equiv.Perm (Fin r) := Tuple.sort s
    have hσ_mono : StrictMono (s ∘ σ) :=
      (Tuple.monotone_sort s).strictMono_of_injective (hs_inj.comp σ.injective)
    let t : Fin r → Fin n := fun a ↦ ⟨s (σ a), by have := hs_bound (σ a); omega⟩
    have ht : IsKSpread n r k t := by
      refine ⟨fun j ↦ ?_, fun _ ↦ hs_bound (σ ⟨r - 1, by omega⟩)⟩
      dsimp only [t]
      have hlt : s (σ ⟨j.1, by omega⟩) < s (σ ⟨j.1 + 1, by omega⟩) :=
        hσ_mono (Fin.mk_lt_mk.mpr (by omega))
      by_contra hnot
      let i₀ : Fin k := ⟨s (σ ⟨j.1 + 1, by omega⟩) - s (σ ⟨j.1, by omega⟩), by omega⟩
      have hne : σ ⟨j.1, by omega⟩ ≠ σ ⟨j.1 + 1, by omega⟩ :=
        σ.injective.ne (Fin.ne_of_val_ne (by dsimp only; omega))
      have hmem2 : emb (σ ⟨j.1, by omega⟩) i₀ ∈ Set.range (emb (σ ⟨j.1 + 1, by omega⟩)) :=
        ⟨⟨0, hk⟩, Fin.ext (by
          rw [hs_eq _, hs_eq _]; simp only [shiftEmb_apply, i₀]; omega)⟩
      exact Set.disjoint_left.mp (hdisj _ _ hne) (Set.mem_range_self i₀) hmem2
    refine ⟨t, ht, fun a b ↦ ?_⟩
    have hemb_eq : ∀ c : Fin r,
        finsetOrderEmb ((blockFamily t ht).sets c) ((blockFamily t ht).card_eq c) =
          emb (σ c) := fun c ↦ by
      have hshift : shiftEmb (t c).1 (isKSpread_bound ht c) = emb (σ c) := (hs_eq (σ c)).symm
      have hset : (blockFamily t ht).sets c = Finset.univ.map (emb (σ c)).toEmbedding := by
        dsimp only [blockFamily]; rw [hshift]
      have hrange : Set.range (finsetOrderEmb ((blockFamily t ht).sets c)
          ((blockFamily t ht).card_eq c)) = Set.range (emb (σ c)) := by
        rw [range_finsetOrderEmb, hset, Finset.coe_map, Finset.coe_univ, Set.image_univ]; rfl
      exact DFunLike.ext'
        (strictMono_fin_eq (finsetOrderEmb _ _).strictMono (emb (σ c)).strictMono hrange)
    rw [hemb_eq a, hemb_eq b]; exact hsim (σ a) (σ b)
  · rintro ⟨t, ht, hmem⟩
    refine ⟨fun a ↦ shiftEmb (t a).1 (isKSpread_bound ht a),
      fun a ↦ isBlockEmb_shiftEmb _ _, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
    · rw [Set.disjoint_left]
      rintro x ⟨i, rfl⟩ ⟨j, hj⟩
      exact Finset.disjoint_left.mp ((blockFamily t ht).pairwise_disjoint a b hab)
        (Finset.mem_map_of_mem _ (Finset.mem_univ i))
        (hj ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j))
    · dsimp only
      rw [← finsetOrderEmb_map_emb (shiftEmb (t a).1 (isKSpread_bound ht a))
          ((blockFamily t ht).card_eq a),
        ← finsetOrderEmb_map_emb (shiftEmb (t b).1 (isKSpread_bound ht b))
          ((blockFamily t ht).card_eq b)]
      exact hmem a b

/-- Lower bound on the number of `k`-spread `r`-tuples in `Fin n`. -/
private lemma card_kSpread_ge {n r k : ℕ} (hr : 1 ≤ r) (hkn : 2 * r * k ≤ n) :
    ((n / (2 * r)) ^ r : ℕ) ≤
      #((Finset.univ : Finset (Fin r → Fin n)).filter fun t ↦ IsKSpread n r k t) := by
  let m : ℕ := n / (2 * r)
  have hm_mul : 2 * r * m ≤ n := Nat.mul_div_le n (2 * r)
  have hkm : k ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * r)).mpr (by linarith)
  let emb : (Fin r → Fin m) → (Fin r → Fin n) := fun y a ↦
    ⟨2 * a.1 * m + (y a).1, by
      have hya : (y a).1 < m := (y a).2
      have h1 : 2 * (a.1 + 1) * m ≤ 2 * r * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 a.2)
      nlinarith⟩
  have hemb_inj : Function.Injective emb := fun y₁ y₂ heq ↦ by
    ext a; have hv := congrArg Fin.val (congrFun heq a); dsimp only [emb] at hv; omega
  have hsub : (Finset.univ : Finset (Fin r → Fin m)).image emb ⊆
      (Finset.univ : Finset (Fin r → Fin n)).filter fun t ↦ IsKSpread n r k t := by
    rintro _ hy
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j ↦ ?_, fun _ ↦ ?_⟩
    · dsimp only [emb]
      have hyj : (y ⟨j.1, by omega⟩).1 < m := (y ⟨j.1, by omega⟩).2
      have h1 : 2 * (j.1 + 1) * m = 2 * j.1 * m + 2 * m := by ring
      omega
    · dsimp only [emb]
      have hyr : (y ⟨r - 1, by omega⟩).1 < m := (y ⟨r - 1, by omega⟩).2
      have hr_eq : 2 * (r - 1) * m + 2 * m = 2 * r * m := by
        have : r - 1 + 1 = r := by omega
        calc 2 * (r - 1) * m + 2 * m = 2 * (r - 1 + 1) * m := by ring
          _ = 2 * r * m := by rw [this]
      omega
  calc
    (n / (2 * r)) ^ r = #((Finset.univ : Finset (Fin r → Fin m)).image emb) := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    _ ≤ #((Finset.univ : Finset (Fin r → Fin n)).filter fun t ↦ IsKSpread n r k t) :=
      Finset.card_le_card hsub

/-- First-moment upper bound on `P(HasBlockRTwins Π_n r k)`. -/
private lemma prob_hasBlockRTwins_le {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {π : Equiv.Perm (Fin n) | HasBlockRTwins π r k} ≤
      (n : ℝ) ^ r / ((k.factorial : ℝ) ^ (r - 1)) := by
  let P := Equiv.Perm.uniformMeasure (Fin n)
  let I := (Finset.univ : Finset (Fin r → Fin n)).filter fun t ↦ IsKSpread n r k t
  let E : (Fin r → Fin n) → Set (Equiv.Perm (Fin n)) := fun t ↦
    if ht : IsKSpread n r k t then twinEvent (blockFamily t ht) else ∅
  have hsub : {π : Equiv.Perm (Fin n) | HasBlockRTwins π r k} ⊆
      {π : Equiv.Perm (Fin n) | ∃ t ∈ I, π ∈ E t} := by
    intro π hπ
    rw [Set.mem_ofPred_eq, hasBlockRTwins_iff_exists_kSpread hr hk] at hπ
    obtain ⟨t, ht, hmem⟩ := hπ
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, ?_⟩
    dsimp only [E]; rwa [dite_eq_left_of_eq_true (eq_true ht)]
  have hcardI : (#I : ℝ) ≤ (n : ℝ) ^ r := by
    have hnat : #I ≤ n ^ r := (Finset.card_le_univ _).trans_eq (by simp)
    exact_mod_cast hnat
  calc
    P.real {π : Equiv.Perm (Fin n) | HasBlockRTwins π r k}
        ≤ P.real {π : Equiv.Perm (Fin n) | ∃ t ∈ I, π ∈ E t} :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ t ∈ I, P.real (E t) := prob_exists_mem_le_sum_prob I E
    _ = ∑ _t ∈ I, 1 / ((k.factorial : ℝ) ^ (r - 1)) := by
          refine Finset.sum_congr rfl fun t htI ↦ ?_
          have ht : IsKSpread n r k t := (Finset.mem_filter.mp htI).2
          dsimp only [E]; rw [dite_eq_left_of_eq_true (eq_true ht), prob_twinEvent_eq hr]
    _ = (#I : ℝ) / ((k.factorial : ℝ) ^ (r - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (n : ℝ) ^ r / ((k.factorial : ℝ) ^ (r - 1)) :=
          div_le_div_of_nonneg_right hcardI (by positivity)

private noncomputable def disjointBlockCount {n r k : ℕ}
    (t t' : Fin r → Fin n) (ht : IsKSpread n r k t) (ht' : IsKSpread n r k t') : ℕ :=
  #((Finset.univ : Finset (Fin r)).filter fun j : Fin r ↦
    Disjoint ((blockFamily t ht).sets j)
      (Finset.univ.biUnion fun l : Fin r ↦ (blockFamily t' ht').sets l))

private lemma disjointBlockCount_le {n r k : ℕ}
    (t t' : Fin r → Fin n) (ht : IsKSpread n r k t) (ht' : IsKSpread n r k t') :
    disjointBlockCount t t' ht ht' ≤ r :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)

/-- Joint probability bounds for two `k`-spread `r`-tuples via Lemma `\ref{ABCD}`. -/
private lemma prob_twinEvent_blockFamily_inter {n r k : ℕ} (hr : 2 ≤ r)
    (t t' : Fin r → Fin n) (ht : IsKSpread n r k t) (ht' : IsKSpread n r k t') :
    let s := disjointBlockCount t t' ht ht'
    (r - 1 ≤ s →
      (Equiv.Perm.uniformMeasure (Fin n)).real
          (twinEvent (blockFamily t ht) ∩ twinEvent (blockFamily t' ht')) =
        (Equiv.Perm.uniformMeasure (Fin n)).real (twinEvent (blockFamily t ht)) *
          (Equiv.Perm.uniformMeasure (Fin n)).real (twinEvent (blockFamily t' ht'))) ∧
    (s ≤ r - 2 →
      (Equiv.Perm.uniformMeasure (Fin n)).real
          (twinEvent (blockFamily t ht) ∩ twinEvent (blockFamily t' ht')) ≤
        ((k.factorial : ℝ) ^ (s + r - 1))⁻¹) := by
  classical
  let U' : Finset (Fin n) := Finset.univ.biUnion fun l : Fin r ↦ (blockFamily t' ht').sets l
  let S : Finset (Fin r) := (Finset.univ : Finset (Fin r)).filter fun j : Fin r ↦
    Disjoint ((blockFamily t ht).sets j) U'
  let s : ℕ := #S
  have hs_le : s ≤ r := disjointBlockCount_le t t' ht ht'
  let Sc : Finset (Fin r) := Finset.univ \ S
  have hSc_card : #Sc = r - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let e₁ : Fin s ≃o S := S.orderIsoOfFin rfl
  let e₂ : Fin (r - s) ≃o Sc := Sc.orderIsoOfFin hSc_card
  let σ : Fin r → Fin r := fun j ↦
    if hj : j.1 < s then (e₁ ⟨j.1, hj⟩).1 else (e₂ ⟨j.1 - s, by omega⟩).1
  have hσ_inj : Function.Injective σ := by
    intro j₁ j₂ heq
    dsimp only [σ] at heq
    by_cases hj₁ : j₁.1 < s <;> by_cases hj₂ : j₂.1 < s
    · rw [dite_eq_left_of_eq_true (eq_true hj₁), dite_eq_left_of_eq_true (eq_true hj₂)] at heq
      exact Fin.ext (Fin.mk.inj (e₁.injective (Subtype.ext heq)))
    · rw [dite_eq_left_of_eq_true (eq_true hj₁), dite_eq_right_of_eq_false (eq_false hj₂)] at heq
      have hm1 : (e₁ ⟨j₁.1, hj₁⟩).1 ∈ S := (e₁ ⟨j₁.1, hj₁⟩).2
      have hm2 : (e₂ ⟨j₂.1 - s, by omega⟩).1 ∈ Finset.univ \ S := (e₂ ⟨j₂.1 - s, by omega⟩).2
      rw [← heq] at hm2
      exact absurd hm1 (Finset.mem_sdiff.mp hm2).2
    · rw [dite_eq_right_of_eq_false (eq_false hj₁), dite_eq_left_of_eq_true (eq_true hj₂)] at heq
      have hm1 : (e₂ ⟨j₁.1 - s, by omega⟩).1 ∈ Finset.univ \ S := (e₂ ⟨j₁.1 - s, by omega⟩).2
      have hm2 : (e₁ ⟨j₂.1, hj₂⟩).1 ∈ S := (e₁ ⟨j₂.1, hj₂⟩).2
      rw [heq] at hm1
      exact absurd hm2 (Finset.mem_sdiff.mp hm1).2
    · rw [dite_eq_right_of_eq_false (eq_false hj₁), dite_eq_right_of_eq_false (eq_false hj₂)] at heq
      have h2 := Fin.mk.inj (e₂.injective (Subtype.ext heq))
      exact Fin.ext (by omega)
  have hσ_surj : Function.Surjective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩ |>.2
  let fam₀ : DisjointKFamily n r k :=
    { sets := fun j ↦ (blockFamily t ht).sets (σ j)
      card_eq := fun j ↦ (blockFamily t ht).card_eq (σ j)
      pairwise_disjoint := fun j₁ j₂ hne ↦
        (blockFamily t ht).pairwise_disjoint _ _ (fun h ↦ hne (hσ_inj h)) }
  have hfam₀_ev : twinEvent fam₀ = twinEvent (blockFamily t ht) := by
    ext π
    simp only [mem_twinEvent_iff, fam₀]
    refine ⟨fun h j₁ j₂ ↦ ?_, fun h j₁ j₂ ↦ h (σ j₁) (σ j₂)⟩
    obtain ⟨a₁, rfl⟩ := hσ_surj j₁
    obtain ⟨a₂, rfl⟩ := hσ_surj j₂
    exact h a₁ a₂
  let A : Fin 2 → DisjointKFamily n r k := fun idx ↦
    Fin.cases fam₀ (fun _ : Fin 1 ↦ blockFamily t' ht') idx
  have hinter_eq : twinEvent (blockFamily t ht) ∩ twinEvent (blockFamily t' ht') =
      ⋂ idx : Fin 2, twinEvent (A idx) := by
    rw [← hfam₀_ev]
    ext π
    simp only [Set.mem_inter_iff, Set.mem_iInter, A]
    refine ⟨fun ⟨h0, h1⟩ idx ↦ Fin.cases h0 (fun _ ↦ h1) idx, fun hall ↦ ⟨hall 0, hall 1⟩⟩
  have htail_eq : (⋂ i : Fin 1, twinEvent (A i.succ)) = twinEvent (blockFamily t' ht') := by
    ext π; simp [A]
  have hdisj_pref : ∀ (j : Fin s) (i : Fin 1) (l : Fin r),
      Disjoint ((A 0).sets ⟨j.1, by omega⟩) ((A i.succ).sets l) := by
    intro j _ l
    have hσj : σ ⟨j.1, by omega⟩ = (e₁ j).1 := by
      dsimp only [σ]; exact dite_eq_left_of_eq_true (eq_true j.2)
    change Disjoint ((blockFamily t ht).sets (σ ⟨j.1, by omega⟩)) ((blockFamily t' ht').sets l)
    rw [hσj]
    exact Finset.disjoint_of_subset_right
      (Finset.subset_biUnion_of_mem (fun m : Fin r ↦ (blockFamily t' ht').sets m)
        (Finset.mem_univ l))
      (Finset.mem_filter.mp (e₁ j).2).2
  refine ⟨fun hsr ↦ ?_, fun hsr ↦ ?_⟩
  · have h1 := prob_twinEvent_inter_eq (n := n) (r := r) (t := 1) (k := k) (s := s)
      hr hsr hs_le A hdisj_pref
    rw [htail_eq, ← one_div, ← prob_twinEvent_eq hr fam₀] at h1
    simpa only [hinter_eq, hfam₀_ev] using h1
  · have hsr' : s ≤ r - 2 := hsr
    have h1 := prob_twinEvent_inter_le_of_le (n := n) (r := r) (t := 1) (k := k) (s := s)
      (by omega : 1 ≤ r) (by omega : s ≤ r - 1) A hdisj_pref
    rw [← hinter_eq, htail_eq, prob_twinEvent_eq hr (blockFamily t' ht'), one_div] at h1
    have hexp : disjointBlockCount t t' ht ht' + r - 1 = s + (r - 1) := by
      change s + r - 1 = s + (r - 1); omega
    rw [hexp, pow_add, mul_inv]
    exact h1

/-- Canonical encoding of a starting index `(t j).1` overlapping one of the blocks of `t'`. -/
private noncomputable def overlapCode {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (t' : Fin r → Fin n) (t : Fin r → Fin n) (j : Fin r) : Fin (2 * r * k) :=
  if h : ∃ l : Fin r, (t' l).1 + 1 - k ≤ (t j).1 ∧ (t j).1 < (t' l).1 + k then
    ⟨(h.choose).1 * (2 * k) + ((t j).1 - ((t' h.choose).1 + 1 - k)), by
      obtain ⟨hl_lo, hl_hi⟩ := h.choose_spec
      have hl_lt : (h.choose).1 < r := (h.choose).2
      have hkl : (t j).1 - ((t' h.choose).1 + 1 - k) < 2 * k := by omega
      have h1 : ((h.choose).1 + 1) * (2 * k) ≤ r * (2 * k) := Nat.mul_le_mul_right _ hl_lt
      have h2 : r * (2 * k) = 2 * r * k := by ring
      have h3 : (h.choose).1 * (2 * k) + 2 * k ≤ 2 * r * k := by linarith
      omega⟩
  else
    ⟨0, by nlinarith⟩

private lemma overlapCode_inj {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (t' : Fin r → Fin n) {t₁ t₂ : Fin r → Fin n} {j : Fin r}
    (h₁ : ∃ l : Fin r, (t' l).1 + 1 - k ≤ (t₁ j).1 ∧ (t₁ j).1 < (t' l).1 + k)
    (h₂ : ∃ l : Fin r, (t' l).1 + 1 - k ≤ (t₂ j).1 ∧ (t₂ j).1 < (t' l).1 + k)
    (heq : overlapCode hr hk t' t₁ j = overlapCode hr hk t' t₂ j) :
    (t₁ j).1 = (t₂ j).1 := by
  have hv := congrArg Fin.val heq
  dsimp only [overlapCode] at hv
  rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)] at hv
  dsimp only at hv
  set l₁ := h₁.choose
  set l₂ := h₂.choose
  have hl₁ : (t' l₁).1 + 1 - k ≤ (t₁ j).1 ∧ (t₁ j).1 < (t' l₁).1 + k := h₁.choose_spec
  have hl₂ : (t' l₂).1 + 1 - k ≤ (t₂ j).1 ∧ (t₂ j).1 < (t' l₂).1 + k := h₂.choose_spec
  have hl_eq : l₁ = l₂ := by
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : l₁.1 * (2 * k) + 2 * k ≤ l₂.1 * (2 * k) := by
        have := Nat.mul_le_mul_right (2 * k) hlt; linarith
      omega
    · have h1 : l₂.1 * (2 * k) + 2 * k ≤ l₁.1 * (2 * k) := by
        have := Nat.mul_le_mul_right (2 * k) hgt; linarith
      omega
  rw [hl_eq] at hv hl₁
  have hlt1 : (t₁ j).1 - ((t' l₂).1 + 1 - k) < 2 * k := by omega
  omega

/-- Upper bound on the number of `k`-spread `r`-tuples `t` having `s` blocks disjoint from `t'`. -/
private lemma card_kSpread_with_disjointCount_le {n r k s : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (t' : Fin r → Fin n) (ht' : IsKSpread n r k t') :
    #((Finset.univ : Finset (Fin r → Fin n)).filter fun t ↦
      ∃ ht : IsKSpread n r k t, disjointBlockCount t t' ht ht' = s) ≤
      2 ^ r * n ^ s * (2 * r * k) ^ (r - s) := by
  classical
  let U' : Finset (Fin n) := Finset.univ.biUnion fun l : Fin r ↦ (blockFamily t' ht').sets l
  let F := (Finset.univ : Finset (Fin r → Fin n)).filter fun t ↦
    ∃ ht : IsKSpread n r k t, disjointBlockCount t t' ht ht' = s
  let SubType := (Finset.univ : Finset (Fin r)).powersetCard s
  let Target := SubType ×ˢ ((Finset.univ : Finset (Fin s → Fin n)) ×ˢ
    (Finset.univ : Finset (Fin (r - s) → Fin (2 * r * k))))
  have hcode_bound : ∀ (t : Fin r → Fin n) (ht : IsKSpread n r k t) (j : Fin r),
      ¬ Disjoint ((blockFamily t ht).sets j) U' →
      ∃ l : Fin r, (t' l).1 + 1 - k ≤ (t j).1 ∧ (t j).1 < (t' l).1 + k := by
    intro t ht j hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hxj, hxU'⟩ := hnd
    obtain ⟨l, _, hxl⟩ := Finset.mem_biUnion.mp hxU'
    dsimp only [blockFamily] at hxj hxl
    rw [Finset.mem_map] at hxj hxl
    rcases hxj with ⟨a, _, rfl⟩
    rcases hxl with ⟨b, _, hb_eq⟩
    simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply, Fin.ext_iff] at hb_eq
    have ha : a.1 < k := a.2
    have hb : b.1 < k := b.2
    exact ⟨l, by omega, by omega⟩
  have hS_iso : ∀ (m : ℕ) (A B : Finset (Fin r)) (hAB : A = B) (hA : #A = m) (hB : #B = m)
      (x : Fin m), (A.orderIsoOfFin hA x).1 = (B.orderIsoOfFin hB x).1 := by
    intro m A B hAB; subst hAB; intro _ _ _; rfl
  let encode : F → Target := fun tf ↦
    have htf : ∃ ht : IsKSpread n r k tf.1, disjointBlockCount tf.1 t' ht ht' = s :=
      (Finset.mem_filter.mp tf.2).2
    let ht : IsKSpread n r k tf.1 := htf.choose
    let S : Finset (Fin r) := (Finset.univ : Finset (Fin r)).filter fun j : Fin r ↦
      Disjoint ((blockFamily tf.1 ht).sets j) U'
    have hS : #S = s := htf.choose_spec
    have hSc : #(Finset.univ \ S) = r - s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hS]
    let g_in : Fin s → Fin n := fun a ↦ tf.1 ((S.orderIsoOfFin hS a).1)
    let g_out : Fin (r - s) → Fin (2 * r * k) := fun b ↦
      overlapCode hr hk t' tf.1 ((Finset.univ \ S).orderIsoOfFin hSc b).1
    ⟨(S, (g_in, g_out)),
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
  have hencode_inj : Function.Injective encode := by
    intro tf₁ tf₂ heq
    ext j
    have hval := congrArg Subtype.val heq
    have hS_eq : (encode tf₁).1.1 = (encode tf₂).1.1 := congrArg Prod.fst hval
    have hgin_eq : (encode tf₁).1.2.1 = (encode tf₂).1.2.1 :=
      congrArg (fun p : _ × _ ↦ p.1) (congrArg Prod.snd hval)
    have hgout_eq : (encode tf₁).1.2.2 = (encode tf₂).1.2.2 :=
      congrArg (fun p : _ × _ ↦ p.2) (congrArg Prod.snd hval)
    have htf₁ : ∃ ht : IsKSpread n r k tf₁.1, disjointBlockCount tf₁.1 t' ht ht' = s :=
      (Finset.mem_filter.mp tf₁.2).2
    have htf₂ : ∃ ht : IsKSpread n r k tf₂.1, disjointBlockCount tf₂.1 t' ht ht' = s :=
      (Finset.mem_filter.mp tf₂.2).2
    let S₁ := (encode tf₁).1.1
    let S₂ := (encode tf₂).1.1
    have hS₁ : #S₁ = s := htf₁.choose_spec
    have hS₂ : #S₂ = s := htf₂.choose_spec
    by_cases hj : j ∈ S₁
    · let a : Fin s := (S₁.orderIsoOfFin hS₁).symm ⟨j, hj⟩
      have ha₁ : (S₁.orderIsoOfFin hS₁ a).1 = j :=
        congrArg Subtype.val ((S₁.orderIsoOfFin hS₁).apply_symm_apply ⟨j, hj⟩)
      have ha₂ : (S₂.orderIsoOfFin hS₂ a).1 = j :=
        (hS_iso s S₁ S₂ hS_eq hS₁ hS₂ a).symm.trans ha₁
      have hga := congrFun hgin_eq a
      change tf₁.1 (S₁.orderIsoOfFin hS₁ a).1 = tf₂.1 (S₂.orderIsoOfFin hS₂ a).1 at hga
      rw [ha₁, ha₂] at hga
      exact congrArg Fin.val hga
    · have hj₂ : j ∉ S₂ := by
        change j ∉ (encode tf₂).1.1; rw [← hS_eq]; exact hj
      have hjc₁ : j ∈ Finset.univ \ S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
      have hjc₂ : j ∈ Finset.univ \ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj₂⟩
      have hSc₁ : #(Finset.univ \ S₁) = r - s := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hS₁]
      have hSc₂ : #(Finset.univ \ S₂) = r - s := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hS₂]
      let b : Fin (r - s) := ((Finset.univ \ S₁).orderIsoOfFin hSc₁).symm ⟨j, hjc₁⟩
      have hb₁ : ((Finset.univ \ S₁).orderIsoOfFin hSc₁ b).1 = j :=
        congrArg Subtype.val (((Finset.univ \ S₁).orderIsoOfFin hSc₁).apply_symm_apply ⟨j, hjc₁⟩)
      have hb₂ : ((Finset.univ \ S₂).orderIsoOfFin hSc₂ b).1 = j :=
        (hS_iso (r - s) (Finset.univ \ S₁) (Finset.univ \ S₂)
          (congrArg (Finset.univ \ ·) hS_eq) hSc₁ hSc₂ b).symm.trans hb₁
      have hgb := congrFun hgout_eq b
      change overlapCode hr hk t' tf₁.1 ((Finset.univ \ S₁).orderIsoOfFin hSc₁ b).1 =
        overlapCode hr hk t' tf₂.1 ((Finset.univ \ S₂).orderIsoOfFin hSc₂ b).1 at hgb
      rw [hb₁, hb₂] at hgb
      have hnd₁ : ¬ Disjoint ((blockFamily tf₁.1 htf₁.choose).sets j) U' := fun hd ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
      have hnd₂ : ¬ Disjoint ((blockFamily tf₂.1 htf₂.choose).sets j) U' := fun hd ↦
        hj₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
      exact overlapCode_inj hr hk t'
        (hcode_bound tf₁.1 htf₁.choose j hnd₁) (hcode_bound tf₂.1 htf₂.choose j hnd₂) hgb
  have hcard_le : #F ≤ #Target := by
    rw [← Fintype.card_coe F, ← Fintype.card_coe Target]
    exact Fintype.card_le_of_injective encode hencode_inj
  have htarget_card : #Target ≤ 2 ^ r * n ^ s * (2 * r * k) ^ (r - s) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hchoose : r.choose s ≤ 2 ^ r := by
      by_cases hsr : s ≤ r
      · calc
          r.choose s ≤ ∑ i ∈ Finset.range (r + 1), r.choose i :=
            Finset.single_le_sum (f := fun i ↦ r.choose i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hsr))
          _ = 2 ^ r := Nat.sum_range_choose r
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    exact (Nat.mul_le_mul_right _ hchoose).trans_eq (by ring)
  exact hcard_le.trans htarget_card

/-- Second-moment upper bound on `P(¬ HasBlockRTwins Π_n r k)` when `2 * r * k ≤ n`. -/
private lemma prob_not_hasBlockRTwins_le {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hkn : 2 * r * k ≤ n) (hn : 4 * r ≤ n) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {π : Equiv.Perm (Fin n) | ¬ HasBlockRTwins π r k} ≤
      ((4 * r : ℝ) ^ r * (4 * r * (k : ℝ)) ^ r * ((k.factorial : ℝ) ^ (r - 1)) / (n : ℝ) ^ r) *
        ∑ s ∈ Finset.range (r - 1), ((n : ℝ) / (k.factorial : ℝ)) ^ s := by
  let P := Equiv.Perm.uniformMeasure (Fin n)
  let I := (Finset.univ : Finset (Fin r → Fin n)).filter fun t ↦ IsKSpread n r k t
  let E : (Fin r → Fin n) → Set (Equiv.Perm (Fin n)) := fun t ↦
    if ht : IsKSpread n r k t then twinEvent (blockFamily t ht) else ∅
  have hEt : ∀ (t : Fin r → Fin n) (ht : IsKSpread n r k t),
      E t = twinEvent (blockFamily t ht) := fun t ht ↦ dite_eq_left_of_eq_true (eq_true ht)
  have hsub : {π : Equiv.Perm (Fin n) | ¬ HasBlockRTwins π r k} ⊆
      {π : Equiv.Perm (Fin n) | ∀ t ∈ I, π ∉ E t} := by
    intro π hπ t htI hmem
    apply hπ
    rw [hasBlockRTwins_iff_exists_kSpread hr hk]
    have ht : IsKSpread n r k t := (Finset.mem_filter.mp htI).2
    exact ⟨t, ht, hEt t ht ▸ hmem⟩
  let μ : ℝ := ∑ t ∈ I, P.real (E t)
  let S₂ : ℝ := ∑ t ∈ I, ∑ t' ∈ I, P.real (E t ∩ E t')
  have hμ_eq : μ = (#I : ℝ) / ((k.factorial : ℝ) ^ (r - 1)) := by
    have hterm : ∀ t ∈ I, P.real (E t) = 1 / ((k.factorial : ℝ) ^ (r - 1)) := fun t htI ↦ by
      rw [hEt t (Finset.mem_filter.mp htI).2, prob_twinEvent_eq hr]
    dsimp only [μ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcardI_ge : ((n : ℝ) / (4 * r : ℝ)) ^ r ≤ (#I : ℝ) := by
    have hnat : ((n / (2 * r)) ^ r : ℕ) ≤ #I := card_kSpread_ge (by omega) hkn
    have hdiv_ge : (n : ℝ) / (4 * r : ℝ) ≤ (n / (2 * r) : ℕ) := by
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have h1 : (n : ℝ) ≤ ((n / (2 * r) + 1 : ℕ) : ℝ) * (2 * (r : ℝ)) := by
        have hnat1 : n ≤ (n / (2 * r) + 1) * (2 * r) := by
          have := Nat.lt_mul_div_succ n (by omega : 0 < 2 * r); linarith
        exact_mod_cast hnat1
      rw [Nat.cast_add, Nat.cast_one] at h1
      have h4r : (4 : ℝ) * r ≤ (n : ℝ) := by exact_mod_cast hn
      have hq_ge1 : (1 : ℝ) ≤ (n / (2 * r) : ℕ) := by
        exact_mod_cast (Nat.div_pos (by omega) (by omega) : 1 ≤ n / (2 * r))
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact (pow_le_pow_left₀ (by positivity) hdiv_ge r).trans (by exact_mod_cast hnat)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfac_pow_pos : (0 : ℝ) < (k.factorial : ℝ) ^ (r - 1) :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (r - 1)
  have hμ_ge : ((n : ℝ) / (4 * r : ℝ)) ^ r / ((k.factorial : ℝ) ^ (r - 1)) ≤ μ := by
    rw [hμ_eq]; exact div_le_div_of_nonneg_right hcardI_ge hfac_pow_pos.le
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
  have hvar_le : S₂ - μ ^ 2 ≤
      μ * ∑ s ∈ Finset.range (r - 1),
        (4 * r * (k : ℝ)) ^ r * ((n : ℝ) / (k.factorial : ℝ)) ^ s := by
    have hS₂_swap : S₂ = ∑ t' ∈ I, ∑ t ∈ I, P.real (E t ∩ E t') := Finset.sum_comm
    have hμ2 : μ ^ 2 = ∑ t' ∈ I, ∑ t ∈ I, P.real (E t) * P.real (E t') := by
      rw [sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t' _ ↦ Finset.sum_mul _ _ _
    rw [hS₂_swap, hμ2, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hinner_le : ∀ t' ∈ I,
        (∑ t ∈ I, (P.real (E t ∩ E t') - P.real (E t) * P.real (E t'))) ≤
        ∑ s ∈ Finset.range (r - 1),
          (2 ^ r * (n : ℝ) ^ s * (2 * r * (k : ℝ)) ^ (r - s)) *
            ((k.factorial : ℝ) ^ (s + r - 1))⁻¹ := by
      intro t' ht'I
      have ht' : IsKSpread n r k t' := (Finset.mem_filter.mp ht'I).2
      let cnt : (Fin r → Fin n) → ℕ := fun t ↦
        if ht : IsKSpread n r k t then disjointBlockCount t t' ht ht' else 0
      have hcnt_eq : ∀ (t : Fin r → Fin n) (ht : IsKSpread n r k t),
          cnt t = disjointBlockCount t t' ht ht' := fun t ht ↦ dite_eq_left_of_eq_true (eq_true ht)
      have hmaps : ∀ t ∈ I, cnt t ∈ Finset.range (r + 1) := fun t htI ↦ by
        have ht : IsKSpread n r k t := (Finset.mem_filter.mp htI).2
        rw [hcnt_eq t ht, Finset.mem_range]
        exact Nat.lt_succ_of_le (disjointBlockCount_le t t' ht ht')
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hrange_split : Finset.range (r + 1) =
          Finset.range (r - 1) ∪ Finset.Ico (r - 1) (r + 1) := by
        ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj_rng : Disjoint (Finset.range (r - 1)) (Finset.Ico (r - 1) (r + 1)) := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        rw [Finset.mem_range] at hs1; rw [Finset.mem_Ico] at hs2; omega
      rw [hrange_split, Finset.sum_union hdisj_rng]
      have htail_zero : ∑ s ∈ Finset.Ico (r - 1) (r + 1),
          ∑ t ∈ I.filter (fun t ↦ cnt t = s),
            (P.real (E t ∩ E t') - P.real (E t) * P.real (E t')) ≤ 0 := by
        refine Finset.sum_nonpos fun s hs ↦ Finset.sum_nonpos fun t ht_f ↦ ?_
        rw [Finset.mem_filter] at ht_f
        have ht : IsKSpread n r k t := (Finset.mem_filter.mp ht_f.1).2
        have hsr : r - 1 ≤ disjointBlockCount t t' ht ht' := by
          rw [← hcnt_eq t ht, ht_f.2]; exact (Finset.mem_Ico.mp hs).1
        rw [hEt t ht, hEt t' ht', (prob_twinEvent_blockFamily_inter hr t t' ht ht').1 hsr, sub_self]
      have hhead_le : ∑ s ∈ Finset.range (r - 1),
          ∑ t ∈ I.filter (fun t ↦ cnt t = s),
            (P.real (E t ∩ E t') - P.real (E t) * P.real (E t')) ≤
          ∑ s ∈ Finset.range (r - 1),
            (2 ^ r * (n : ℝ) ^ s * (2 * r * (k : ℝ)) ^ (r - s)) *
              ((k.factorial : ℝ) ^ (s + r - 1))⁻¹ := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hsr : s ≤ r - 2 := by rw [Finset.mem_range] at hs; omega
        have hterm_le : ∀ t ∈ I.filter (fun t ↦ cnt t = s),
            P.real (E t ∩ E t') - P.real (E t) * P.real (E t') ≤
              ((k.factorial : ℝ) ^ (s + r - 1))⁻¹ := by
          intro t ht_f
          rw [Finset.mem_filter] at ht_f
          have ht : IsKSpread n r k t := (Finset.mem_filter.mp ht_f.1).2
          have hcnt_s : disjointBlockCount t t' ht ht' = s := (hcnt_eq t ht).symm.trans ht_f.2
          have h1 := (prob_twinEvent_blockFamily_inter hr t t' ht ht').2 (hcnt_s ▸ hsr)
          rw [hcnt_s] at h1
          rw [hEt t ht, hEt t' ht']
          have hnn : 0 ≤ P.real (twinEvent (blockFamily t ht)) *
              P.real (twinEvent (blockFamily t' ht')) :=
            mul_nonneg measureReal_nonneg measureReal_nonneg
          linarith
        have hfib_sub : I.filter (fun t ↦ cnt t = s) ⊆
            (Finset.univ : Finset (Fin r → Fin n)).filter fun t ↦
              ∃ ht : IsKSpread n r k t, disjointBlockCount t t' ht ht' = s := by
          intro t ht_f
          rw [Finset.mem_filter] at ht_f ⊢
          have ht : IsKSpread n r k t := (Finset.mem_filter.mp ht_f.1).2
          exact ⟨Finset.mem_univ _, ht, (hcnt_eq t ht).symm.trans ht_f.2⟩
        have hfib_card : (#(I.filter (fun t ↦ cnt t = s)) : ℝ) ≤
            2 ^ r * (n : ℝ) ^ s * (2 * r * (k : ℝ)) ^ (r - s) := by
          have hnat := (Finset.card_le_card hfib_sub).trans
            (card_kSpread_with_disjointCount_le (by omega) hk t' ht')
          have hc : (#(I.filter (fun t ↦ cnt t = s)) : ℝ) ≤
              ((2 ^ r * n ^ s * (2 * r * k) ^ (r - s) : ℕ) : ℝ) := by exact_mod_cast hnat
          simpa using hc
        calc
          ∑ t ∈ I.filter (fun t ↦ cnt t = s),
              (P.real (E t ∩ E t') - P.real (E t) * P.real (E t'))
              ≤ ∑ _t ∈ I.filter (fun t ↦ cnt t = s), ((k.factorial : ℝ) ^ (s + r - 1))⁻¹ :=
                Finset.sum_le_sum hterm_le
          _ = (#(I.filter (fun t ↦ cnt t = s)) : ℝ) * ((k.factorial : ℝ) ^ (s + r - 1))⁻¹ := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 ^ r * (n : ℝ) ^ s * (2 * r * (k : ℝ)) ^ (r - s)) *
                ((k.factorial : ℝ) ^ (s + r - 1))⁻¹ :=
                mul_le_mul_of_nonneg_right hfib_card (by positivity)
      linarith
    have hsum_swap : ∑ _t' ∈ I, ∑ s ∈ Finset.range (r - 1),
        (2 ^ r * (n : ℝ) ^ s * (2 * r * (k : ℝ)) ^ (r - s)) *
          ((k.factorial : ℝ) ^ (s + r - 1))⁻¹ =
        μ * ∑ s ∈ Finset.range (r - 1),
          (2 ^ r * (2 * r * (k : ℝ)) ^ (r - s)) * ((n : ℝ) / (k.factorial : ℝ)) ^ s := by
      rw [Finset.sum_const, nsmul_eq_mul, hμ_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsr : s ≤ r - 2 := by rw [Finset.mem_range] at hs; omega
      have hexp1 : s + r - 1 = s + (r - 1) := by omega
      rw [hexp1, pow_add, div_pow, div_eq_mul_inv, mul_inv]; ring
    have hterm_simp : ∀ s ∈ Finset.range (r - 1),
        (2 ^ r * (2 * r * (k : ℝ)) ^ (r - s)) * ((n : ℝ) / (k.factorial : ℝ)) ^ s ≤
        (4 * r * (k : ℝ)) ^ r * ((n : ℝ) / (k.factorial : ℝ)) ^ s := by
      intro s _
      have h2rk_ge : (1 : ℝ) ≤ 2 * r * (k : ℝ) := by
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have hpow_rk : (2 * r * (k : ℝ)) ^ (r - s) ≤ (2 * r * (k : ℝ)) ^ r :=
        pow_le_pow_right₀ h2rk_ge (Nat.sub_le r s)
      have hprod_le : (2 : ℝ) ^ r * (2 * r * (k : ℝ)) ^ (r - s) ≤ (4 * r * (k : ℝ)) ^ r :=
        (mul_le_mul_of_nonneg_left hpow_rk (by positivity)).trans_eq
          (by rw [← mul_pow]; congr 1; ring)
      exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
    exact (Finset.sum_le_sum hinner_le).trans
      (hsum_swap.le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_simp) hμ_pos.le))
  have hcheb : P.real {π : Equiv.Perm (Fin n) | ¬ HasBlockRTwins π r k} ≤ (S₂ - μ ^ 2) / μ ^ 2 :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (prob_forall_notMem_le_chebyshev I E hμ_pos)
  let B := ∑ s ∈ Finset.range (r - 1), (4 * r * (k : ℝ)) ^ r * ((n : ℝ) / (k.factorial : ℝ)) ^ s
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1 : (S₂ - μ ^ 2) / μ ^ 2 ≤ B / μ := by
    rw [sq, div_mul_eq_div_div, div_le_div_iff₀ hμ_pos hμ_pos, div_mul_cancel₀ _ hμ_pos.ne', ← sq]
    exact hvar_le.trans_eq (mul_comm μ B)
  have h2 : B / μ ≤ B / (((n : ℝ) / (4 * r : ℝ)) ^ r / ((k.factorial : ℝ) ^ (r - 1))) :=
    div_le_div_of_nonneg_left hB_nonneg (by positivity) hμ_ge
  have h3 : B / (((n : ℝ) / (4 * r : ℝ)) ^ r / ((k.factorial : ℝ) ^ (r - 1))) =
      ((4 * r : ℝ) ^ r * (4 * r * (k : ℝ)) ^ r * ((k.factorial : ℝ) ^ (r - 1)) / (n : ℝ) ^ r) *
        ∑ s ∈ Finset.range (r - 1), ((n : ℝ) / (k.factorial : ℝ)) ^ s := by
    have hB_eq : B = ((4 * r * (k : ℝ)) ^ r) *
        ∑ s ∈ Finset.range (r - 1), ((n : ℝ) / (k.factorial : ℝ)) ^ s := by
      dsimp only [B]; rw [← Finset.mul_sum]
    rw [hB_eq, div_pow, div_div_eq_mul_div, div_div_eq_mul_div]; ring
  exact hcheb.trans (h1.trans (h2.trans_eq h3))

/-- **Theorem `5.1` (`\ref{Theorem Block Twins Random}`)**: for every fixed integer `r ≥ 2`, a
uniform random permutation $\Pi_n \in S_n$ satisfies
$$bt^{(r)}(\Pi_n) = \left(\frac{r}{r - 1} + o(1)\right) \frac{\log n}{\log \log n}$$
asymptotically almost surely as $n \to \infty$. -/
theorem btPerm_aas {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) |
      |(btPerm r π : ℝ) / (Real.log n / Real.log (Real.log n)) - (r : ℝ) / ((r : ℝ) - 1)| < ε} := by
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let c : ℝ := (r : ℝ) / ((r : ℝ) - 1)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hc_pos : 0 < c := by positivity
  let L : ℕ → ℝ := fun n ↦ Real.log n / Real.log (Real.log n)
  let k_minus : ℕ → ℕ := fun n ↦ ⌊c * L n⌋₊
  let k_plus : ℕ → ℕ := fun n ↦ ⌊(c + δ / 2) * L n⌋₊ + 1
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hhigh_aas : Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) | btPerm r π < k_plus n} := by
    apply aas_of_compl_tendsto_zero
    let η₁ : ℝ := ((r : ℝ) - 1) * (δ / 2)
    have hη₁_pos : 0 < η₁ := by positivity
    have hlog_ev := eventually_exp_mul_log_sub_ge hc_pos hr1_pos hδ_pos (B := 1)
    have hbound : ∀ᶠ n : ℕ in atTop,
        (Equiv.Perm.uniformMeasure (Fin n)).real
          {π : Equiv.Perm (Fin n) | btPerm r π < k_plus n}ᶜ ≤
          Real.exp (-(η₁ / 2) * Real.log n) := by
      filter_upwards [hlog_ev, eventually_ge_atTop (2 : ℕ)] with n hlog_den hn2
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hk_ge_one : 1 ≤ k_plus n := Nat.le_add_left 1 _
      have hk_pos : (0 : ℝ) < k_plus n := Nat.cast_pos.mpr hk_ge_one
      have hident : ((r : ℝ) - 1) * c = (r : ℝ) := by
        dsimp only [c]; field_simp [hr1_pos.ne']
      have hstir_pow : Real.exp (((r - 1 : ℕ) : ℝ) * (k_plus n : ℝ) * (Real.log (k_plus n) - 1)) ≤
          ((k_plus n).factorial : ℝ) ^ (r - 1) := by
        have h1 : (((k_plus n : ℝ) / Real.exp 1) ^ (k_plus n)) ^ (r - 1) ≤
            ((k_plus n).factorial : ℝ) ^ (r - 1) :=
          pow_le_pow_left₀ (by positivity) (factorial_ge_pow_div_exp (k_plus n)) (r - 1)
        have h2 : Real.exp (((r - 1 : ℕ) : ℝ) * (k_plus n : ℝ) * (Real.log (k_plus n) - 1)) =
            (((k_plus n : ℝ) / Real.exp 1) ^ (k_plus n)) ^ (r - 1) := by
          rw [← pow_mul, ← Real.rpow_natCast ((k_plus n : ℝ) / Real.exp 1),
            Real.rpow_def_of_pos (by positivity), Real.log_div hk_pos.ne' (Real.exp_ne_zero 1),
            Real.log_exp, Nat.cast_mul]
          congr 1; ring
        rwa [h2]
      have hset_eq : {π : Equiv.Perm (Fin n) | btPerm r π < k_plus n}ᶜ =
          {π : Equiv.Perm (Fin n) | HasBlockRTwins π r (k_plus n)} := by
        ext π
        change ¬ (btPerm r π < k_plus n) ↔ HasBlockRTwins π r (k_plus n)
        rw [btPerm_lt_iff (by omega) hk_ge_one, not_not]
      rw [hset_eq]
      calc
        (Equiv.Perm.uniformMeasure (Fin n)).real
            {π : Equiv.Perm (Fin n) | HasBlockRTwins π r (k_plus n)}
            ≤ (n : ℝ) ^ r / (((k_plus n).factorial : ℝ) ^ (r - 1)) :=
              prob_hasBlockRTwins_le hr hk_ge_one
        _ ≤ (n : ℝ) ^ r /
              Real.exp (((r - 1 : ℕ) : ℝ) * (k_plus n : ℝ) * (Real.log (k_plus n) - 1)) :=
              div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hstir_pow
        _ ≤ (n : ℝ) ^ r / Real.exp (((r : ℝ) + η₁ / 2) * Real.log n) := by
              have hexp_le : ((r : ℝ) + η₁ / 2) * Real.log n ≤
                  ((r - 1 : ℕ) : ℝ) * (k_plus n : ℝ) * (Real.log (k_plus n) - 1) := by
                rw [hr1_cast]
                conv_lhs => rw [← hident]
                dsimp only [η₁, k_plus, L]
                exact hlog_den
              exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
                (Real.exp_le_exp.mpr hexp_le)
        _ = Real.exp (-(η₁ / 2) * Real.log n) := by
              rw [← Real.rpow_natCast (n : ℝ) r, Real.rpow_def_of_pos hn_pos, ← Real.exp_sub]
              congr 1; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_neg_mul_log_zero (half_pos hη₁_pos))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
  have hlow_aas : Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) | k_minus n ≤ btPerm r π} := by
    apply aas_of_compl_tendsto_zero
    let C_r : ℝ := (4 * (r : ℝ)) ^ r * (4 * (r : ℝ)) ^ r * (r : ℝ)
    have hC_pos : 0 < C_r := by positivity
    have hfac_ev := eventually_factorial_pow_le hc_pos (by omega : 1 ≤ r - 1)
    let c₁ : ℝ := (1 + c) / 2
    let δ₁ : ℝ := (c - 1) / 2
    have hc_gt1 : 1 < c := by dsimp only [c]; rw [one_lt_div hr1_pos]; linarith
    have hc₁_pos : 0 < c₁ := by positivity
    have hδ₁_pos : 0 < δ₁ := by positivity
    have hlow_stirling := eventually_exp_mul_log_sub_ge hc₁_pos one_pos hδ₁_pos (B := 1)
    have hbound : ∀ᶠ n : ℕ in atTop,
        (Equiv.Perm.uniformMeasure (Fin n)).real
          {π : Equiv.Perm (Fin n) | k_minus n ≤ btPerm r π}ᶜ ≤
          C_r * Real.exp (-(r : ℝ) / 2 *
            (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) +
            2 * (r : ℝ) * Real.log (Real.log n)) := by
      filter_upwards [hfac_ev, hlow_stirling,
        tendsto_log_div_log_log_atTop.eventually (eventually_ge_atTop (4 / δ₁)),
        eventually_two_mul_r_mul_floor_le (by omega : 1 ≤ r) hc_pos,
        eventually_ge_atTop (max (4 * r) 3)] with n ⟨hk1, hkle, hfac_pow⟩ hst_low hnL hkn_nat hn_big
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hk_pos : (0 : ℝ) < k_minus n := Nat.cast_pos.mpr hk1
      have hA_eq : ((r - 1 : ℕ) : ℝ) * c = (r : ℝ) := by
        rw [hr1_cast]; dsimp only [c]; field_simp [hr1_pos.ne']
      have hfac_ge_n : (n : ℝ) ≤ ((k_minus n).factorial : ℝ) := by
        have h1 : 4 ≤ δ₁ * L n := by
          have := mul_le_mul_of_nonneg_left hnL hδ₁_pos.le
          rwa [mul_div_cancel₀ 4 hδ₁_pos.ne'] at this
        have hfl_ge : (c₁ + δ₁ / 2) * L n + 1 ≤ (k_minus n : ℝ) := by
          have hgt : c * L n - 1 < (k_minus n : ℝ) := Nat.sub_one_lt_floor _
          dsimp only [c₁, δ₁, L] at *; linarith
        have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn_big
        have h1_le_logn : 1 ≤ Real.log n := by
          rw [Real.le_log_iff_exp_le hn_pos]; linarith [Real.exp_one_lt_d9]
        have hL_nn : 0 ≤ L n := div_nonneg hlogn_pos.le (Real.log_nonneg h1_le_logn)
        have hfl_lt : ((⌊(c₁ + δ₁ / 2) * L n⌋₊ + 1 : ℕ) : ℝ) ≤ (k_minus n : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          linarith [Nat.floor_le (show 0 ≤ (c₁ + δ₁ / 2) * L n by positivity)]
        have hlogn_le : Real.log n ≤ (k_minus n : ℝ) * (Real.log (k_minus n) - 1) := by
          have h1' : 1 * Real.log n ≤ (1 * c₁ + (1 * (δ₁ / 2)) / 2) * Real.log n := by
            have : 1 ≤ 1 * c₁ + (1 * (δ₁ / 2)) / 2 := by dsimp only [c₁, δ₁]; linarith
            nlinarith
          have hpos1 : (0 : ℝ) < ((⌊(c₁ + δ₁ / 2) * L n⌋₊ + 1 : ℕ) : ℝ) := by positivity
          have hlog_le := Real.log_le_log hpos1 hfl_lt
          have hnn1 : 0 ≤ Real.log ((⌊(c₁ + δ₁ / 2) * L n⌋₊ + 1 : ℕ) : ℝ) - 1 := by nlinarith
          have h3 : ((⌊(c₁ + δ₁ / 2) * L n⌋₊ + 1 : ℕ) : ℝ) *
                (Real.log ((⌊(c₁ + δ₁ / 2) * L n⌋₊ + 1 : ℕ) : ℝ) - 1) ≤
              (k_minus n : ℝ) * (Real.log (k_minus n) - 1) :=
            mul_le_mul hfl_lt (by linarith) hnn1 (by positivity)
          linarith
        have hexp_le : (n : ℝ) ≤ ((k_minus n : ℝ) / Real.exp 1) ^ (k_minus n) := by
          rw [← Real.exp_log hn_pos, ← Real.rpow_natCast ((k_minus n : ℝ) / Real.exp 1),
            Real.rpow_def_of_pos (by positivity), Real.log_div hk_pos.ne' (Real.exp_ne_zero 1),
            Real.log_exp, mul_comm]
          exact Real.exp_le_exp.mpr hlogn_le
        exact hexp_le.trans (factorial_ge_pow_div_exp (k_minus n))
      have hsum_le : ∑ s ∈ Finset.range (r - 1), ((n : ℝ) / ((k_minus n).factorial : ℝ)) ^ s ≤
          (r : ℝ) := by
        have hratio_le : (n : ℝ) / ((k_minus n).factorial : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr hfac_ge_n
        calc
          ∑ s ∈ Finset.range (r - 1), ((n : ℝ) / ((k_minus n).factorial : ℝ)) ^ s
              ≤ ∑ _s ∈ Finset.range (r - 1), (1 : ℝ) :=
                Finset.sum_le_sum fun s _ ↦ pow_le_one₀ (by positivity) hratio_le
          _ = ((r - 1 : ℕ) : ℝ) := by simp
          _ ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hset_eq : {π : Equiv.Perm (Fin n) | k_minus n ≤ btPerm r π}ᶜ =
          {π : Equiv.Perm (Fin n) | ¬ HasBlockRTwins π r (k_minus n)} := by
        ext π
        change ¬ (k_minus n ≤ btPerm r π) ↔ ¬ HasBlockRTwins π r (k_minus n)
        exact not_congr (le_btPerm_iff (by omega) hk1 π)
      rw [hset_eq]
      have h2nd := prob_not_hasBlockRTwins_le hr hk1 hkn_nat ((le_max_left _ _).trans hn_big)
      have hkr_le : (k_minus n : ℝ) ^ r ≤ Real.exp (2 * (r : ℝ) * Real.log (Real.log n)) := by
        have h1' : (k_minus n : ℝ) ^ r ≤ (Real.log n) ^ r := pow_le_pow_left₀ hk_pos.le hkle r
        have h2' : (Real.log n) ^ r = Real.exp ((r : ℝ) * Real.log (Real.log n)) := by
          rw [← Real.rpow_natCast (Real.log n) r, Real.rpow_def_of_pos hlogn_pos, mul_comm]
        rw [h2'] at h1'
        have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
        have hll_nn : 0 ≤ Real.log (Real.log n) := by
          apply Real.log_nonneg
          rw [Real.le_log_iff_exp_le hn_pos]
          have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn_big
          linarith [Real.exp_one_lt_d9]
        exact h1'.trans (Real.exp_le_exp.mpr (by nlinarith))
      have hnr_eq : (n : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log n) := by
        rw [← Real.rpow_natCast (n : ℝ) r, Real.rpow_def_of_pos hn_pos, mul_comm]
      rw [hA_eq] at hfac_pow
      calc
        (Equiv.Perm.uniformMeasure (Fin n)).real
            {π : Equiv.Perm (Fin n) | ¬ HasBlockRTwins π r (k_minus n)}
            ≤ ((4 * r : ℝ) ^ r * (4 * r * (k_minus n : ℝ)) ^ r *
                  (((k_minus n).factorial : ℝ) ^ (r - 1)) / (n : ℝ) ^ r) *
                ∑ s ∈ Finset.range (r - 1), ((n : ℝ) / ((k_minus n).factorial : ℝ)) ^ s := h2nd
        _ ≤ ((4 * r : ℝ) ^ r * (4 * r * (k_minus n : ℝ)) ^ r *
                  (((k_minus n).factorial : ℝ) ^ (r - 1)) / (n : ℝ) ^ r) * (r : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = C_r * ((k_minus n : ℝ) ^ r *
              (((k_minus n).factorial : ℝ) ^ (r - 1)) / (n : ℝ) ^ r) := by
              dsimp only [C_r]; rw [mul_pow]; ring
        _ ≤ C_r * (Real.exp (2 * (r : ℝ) * Real.log (Real.log n)) *
              Real.exp ((r : ℝ) * Real.log n -
                (r : ℝ) / 2 * (Real.log n * Real.log (Real.log (Real.log n)) /
                  Real.log (Real.log n))) /
              Real.exp ((r : ℝ) * Real.log n)) := by rw [hnr_eq]; gcongr
        _ = C_r * Real.exp (-(r : ℝ) / 2 *
              (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) +
              2 * (r : ℝ) * Real.log (Real.log n)) := by
              rw [← Real.exp_add, ← Real.exp_sub]; congr 2; ring
    have hexp_zero := tendsto_exp_neg_lllog_plus_llog_zero (a := (r : ℝ) / 2) (b := 2 * (r : ℝ))
      (by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [neg_div] using hexp_zero.const_mul C_r)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
  exact aas_div_L_near_of_floor_bounds (fun _ ↦ btPerm r) c ε hc_pos hε hlow_aas hhigh_aas

end BlockTwinsRandom

end Papers.arxiv_2105_02591
