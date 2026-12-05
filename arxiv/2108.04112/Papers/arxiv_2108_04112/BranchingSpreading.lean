module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.UlamHarrisBranching

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Many-to-Two Second-Moment Spreading and Ball-Size Tails for Lazy Branching Walks

This module proves the Many-to-Two second-moment recursion, the uniform diffusive second-moment
bound, the Paley–Zygmund lower tail on `‖v‖₁ ≤ √n`, and the Markov upper tail for total
Galton–Watson ball size on the canonical Ulam–Harris lazy branching process defined in
`Papers.arxiv_2108_04112.UlamHarrisBranching`, under standard Lean axioms:

1. **Many-to-Two recursion and uniform second-moment bound**:
   - `integral_sq_lazyBranchingCount_succ`: exact one-step second-moment decomposition across
     independent child subtrees.
   - `exists_integral_sq_lazyBranchingCount_le`: uniform second-moment bound
     `E[N_n(v)²] ≤ C₂ * (E[N_n(v)])²` for supercritical bounded offspring and `‖v‖₁ ≤ √n`.
2. **Paley–Zygmund spatial spreading and ball-size Markov tails**:
   - `exists_lazyBranchingCount_paley_zygmund_lower`: uniform positive probability lower bound for
     reaching `c_cnt * μ^n * n^(-d/2)` particles at every lattice site with `‖v‖₁ ≤ √n`.
   - `gwTreeMeasure_real_ulamHarrisBallSize_ge_le` and
     `lazyBranchingMeasure_real_ulamHarrisBallSize_ge_le`: Markov upper tails for the total
     Galton–Watson ball size up to generation `n`.

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 3 ``, L559–646):
- Supercritical spatial spreading repair of Proposition 3.3 (``)
  via Many-to-Two second-moment bounds and Paley–Zygmund
  (`exists_lazyBranchingCount_paley_zygmund_lower`), complemented by
  `lazyBranchingMeasure_real_ulamHarrisBallSize_ge_le`.

## Formalization Notes

- Proposition 3.3 (``) fails as stated for every `δ > 0`
  (see `Papers.arxiv_2108_04112.BranchingConcentration`);
  `exists_lazyBranchingCount_paley_zygmund_lower` supplies the valid supercritical spatial
  spreading lower bound via Many-to-Two + Paley–Zygmund.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Topology

/-! ### Many-to-Two Second-Moment Recursion, Paley–Zygmund Spreading, and Ball-Size Tails -/

section ManyToTwoSpreading

private lemma sum_pow_range_le {μ : ℝ} (hμ : 1 < μ) (m : ℕ) :
    ∑ s ∈ Finset.range m, μ ^ s ≤ μ ^ m / (μ - 1) := by
  rw [le_div_iff₀ (sub_pos.mpr hμ), geom_sum_mul]; linarith

/-- **Many-to-Two second-moment recursion**: decomposes generation `n + 1` across the root's
children `[i]` into diagonal and independent off-diagonal terms. -/
theorem integral_sq_lazyBranchingCount_succ {d : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) (n : ℕ) (v : Fin d → ℤ) :
    ∫ s, (lazyBranchingCount d (n + 1) v s : ℝ) ^ 2 ∂lazyBranchingMeasure d ν =
      ProbabilityTheory.offspringMean ν *
        (∫ x : Fin d → ℤ, (∫ s, (lazyBranchingCount d n (v - x) s : ℝ) ^ 2
          ∂lazyBranchingMeasure d ν) ∂ProbabilityTheory.lazyLatticeStepMeasure d) +
      (∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂ν) *
        ((ProbabilityTheory.offspringMean ν) ^ n *
          (ProbabilityTheory.lazyLatticePositionMeasure d (n + 1)).real {v}) ^ 2 := by
  let P := lazyBranchingMeasure d ν; let P₀ := P.map (zeroRootSample (d := d))
  let step := ProbabilityTheory.lazyLatticeStepMeasure d
  let M := Measure.infinitePi fun _ : ℕ ↦ step.prod P₀
  have hP₀ : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_zeroRootSample d).aemeasurable).mpr
      inferInstance
  let g : (Fin d → ℤ) × LazyBranchingSample d → ℝ :=
    fun q ↦ (lazyBranchingCount d n (v - q.1) q.2 : ℝ)
  have hg_meas : Measurable g := measurable_sub_lazyBranchingCount d n v
  let Φ : ℕ × (ℕ → (Fin d → ℤ) × LazyBranchingSample d) → ℝ :=
    fun p ↦ (∑ i ∈ Finset.range p.1, g (p.2 i)) ^ 2
  have hΦ_meas : Measurable Φ := (measurable_countable_index (g := Prod.fst) measurable_fst
    (f := fun k (p : ℕ × (ℕ → (Fin d → ℤ) × LazyBranchingSample d)) ↦
      ∑ i ∈ Finset.range k, g (p.2 i))
    fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦
      hg_meas.comp ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  have hsplit_sq : (fun s : LazyBranchingSample d ↦ (lazyBranchingCount d (n + 1) v s : ℝ) ^ 2) =
      Φ ∘ lazyBranchingRootSplit := by
    ext s
    rw [Function.comp_apply, lazyBranchingRootSplit_def, lazyBranchingCount_succ, Nat.cast_sum]
  let A := ∫ x : Fin d → ℤ, (∫ s, (lazyBranchingCount d n (v - x) s : ℝ) ^ 2 ∂P) ∂step
  let C := ((ProbabilityTheory.offspringMean ν) ^ n *
    (ProbabilityTheory.lazyLatticePositionMeasure d (n + 1)).real {v}) ^ 2
  have hq_memLp : MemLp g 2 (step.prod P₀) := memLp_two_sub_lazyBranchingCount ν hB n v
  have hq_mean := integral_sub_lazyBranchingCount ν hB n v (integral_lazyBranchingCount ν hB n)
  have hq_sq : ∫ q, g q ^ 2 ∂(step.prod P₀) = A := by
    rw [MeasureTheory.integral_prod _ hq_memLp.integrable_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only [g]
    rw [MeasureTheory.integral_map (f := fun y : LazyBranchingSample d ↦
        (lazyBranchingCount d n (v - x) y : ℝ) ^ 2) (measurable_zeroRootSample d).aemeasurable
      ((measurable_from_nat.comp
        (measurable_lazyBranchingCount d n (v - x))).pow_const 2).aestronglyMeasurable]
    simp_rw [lazyBranchingCount_zeroRootSample]
  have hind_M : iIndepFun (fun (i : ℕ) f ↦ g (f i)) M :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ step.prod P₀) (X := fun _ q ↦ g q) (fun _ ↦ hg_meas)
  have hM_eval (i : ℕ) : M.map (fun f ↦ f i) = step.prod P₀ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ step.prod P₀) i
  have hM_memLp (i : ℕ) : MemLp (fun f ↦ g (f i)) 2 M :=
    (memLp_map_measure_iff (f := fun f : ℕ → (Fin d → ℤ) × LazyBranchingSample d ↦ f i)
      hg_meas.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp (by rwa [hM_eval i])
  have hM_int_prod (i j : ℕ) : Integrable (fun f ↦ g (f i) * g (f j)) M := by
    by_cases hij : i = j
    · subst hij; simpa [sq] using (hM_memLp i).integrable_sq
    · exact (hind_M.indepFun hij).integrable_mul
        ((hM_memLp i).integrable one_le_two) ((hM_memLp j).integrable one_le_two)
  have hM_term (i j : ℕ) : ∫ f, g (f i) * g (f j) ∂M = if i = j then A else C := by
    split_ifs with hij
    · subst hij
      rw [← hq_sq, ← hM_eval i, MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        (hg_meas.pow_const 2).aestronglyMeasurable]
      simp_rw [sq]
    · rw [(hind_M.indepFun hij).integral_fun_mul_eq_mul_integral
        (hg_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hg_meas.comp (measurable_pi_apply j)).aestronglyMeasurable]
      have hm_eq (r : ℕ) : ∫ f, g (f r) ∂M = (ProbabilityTheory.offspringMean ν) ^ n *
          (ProbabilityTheory.lazyLatticePositionMeasure d (n + 1)).real {v} := by
        rw [← hq_mean, ← hM_eval r, MeasureTheory.integral_map (measurable_pi_apply r).aemeasurable
          hg_meas.aestronglyMeasurable]
      rw [hm_eq i, hm_eq j, ← sq]
  have hinner_M (k : ℕ) : ∫ f, Φ (k, f) ∂M = (k : ℝ) * A + (k : ℝ) * ((k : ℝ) - 1) * C := by
    have hsq_exp : (fun f : ℕ → (Fin d → ℤ) × LazyBranchingSample d ↦ Φ (k, f)) =
        fun f ↦ ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, g (f i) * g (f j) := by
      ext f; dsimp only [Φ]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hsq_exp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hM_int_prod i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hM_int_prod _ j, hM_term]
    have hrow (i : ℕ) (hi : i ∈ Finset.range k) :
        (∑ j ∈ Finset.range k, if i = j then A else C) = A + ((k : ℝ) - 1) * C := by
      rw [← Finset.add_sum_erase (Finset.range k) _ hi, ite_eq_left_iff.mpr (by simp),
        Finset.sum_congr rfl fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hj).1 h.symm).elim,
        Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_range,
        nsmul_eq_mul, Nat.cast_pred (Nat.zero_lt_of_lt (Finset.mem_range.mp hi))]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [show ∫ s, (lazyBranchingCount d (n + 1) v s : ℝ) ^ 2 ∂P =
      ∫ s, Φ (lazyBranchingRootSplit s) ∂P from by rw [hsplit_sq]; rfl,
    integral_comp_lazyBranchingRootSplit ν hΦ_meas
      (hsplit_sq ▸ (memLp_two_lazyBranchingCount ν hB (n + 1) v).integrable_sq)]
  have hinner_eq (k : ℕ) :
      ∫ f : ℕ → (Fin d → ℤ) × LazyBranchingSample d, Φ (k, f)
          ∂(Measure.infinitePi fun _ : ℕ ↦ (ProbabilityTheory.lazyLatticeStepMeasure d).prod
            ((lazyBranchingMeasure d ν).map (zeroRootSample (d := d)))) =
        (k : ℝ) * A + (k : ℝ) * ((k : ℝ) - 1) * C :=
    hinner_M k
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner_eq),
    integral_add ((integrable_natCast_of_Ioi_eq_zero hB _).mul_const _)
      ((integrable_natCast_of_Ioi_eq_zero hB _).mul_const _),
    integral_mul_const, integral_mul_const, ← ProbabilityTheory.offspringMean_def]

private lemma integral_sq_lazyBranchingCount_eq_sum {d : ℕ} (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {B : ℕ} (hB : ν (Set.Ioi B) = 0) (n : ℕ) (v : Fin d → ℤ) :
    ∫ s, (lazyBranchingCount d n v s : ℝ) ^ 2 ∂lazyBranchingMeasure d ν =
      (ProbabilityTheory.offspringMean ν) ^ n *
          (ProbabilityTheory.lazyLatticePositionMeasure d n).real {v} +
        (∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂ν) *
          ∑ s ∈ Finset.range n, (ProbabilityTheory.offspringMean ν) ^ (n - 1 + s) *
            ∫ x, ((ProbabilityTheory.lazyLatticePositionMeasure d (s + 1)).real {v - x}) ^ 2
              ∂ProbabilityTheory.lazyLatticePositionMeasure d (n - 1 - s) := by
  let Q := ProbabilityTheory.lazyLatticePositionMeasure d
  let μ := ProbabilityTheory.offspringMean ν; let ν₂ := ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂ν
  let M : ℕ → (Fin d → ℤ) → ℝ := fun m w ↦ (Q m).real {w}
  induction n generalizing v with
  | zero =>
    simp_rw [lazyBranchingCount_zero]
    rw [integral_const, probReal_univ, one_smul, pow_zero, one_mul, Finset.range_zero,
      Finset.sum_empty, mul_zero, add_zero, ProbabilityTheory.lazyLatticePositionMeasure_zero_steps,
      Measure.real, Measure.dirac_apply' _ (measurableSet_singleton v)]
    split_ifs with h <;> simp [h]
  | succ n ih =>
    rw [integral_sq_lazyBranchingCount_succ ν hB n v]; simp_rw [ih]
    have hμ_nn : 0 ≤ μ := ProbabilityTheory.offspringMean_nonneg ν
    have hint1 : Integrable (fun x ↦ μ ^ n * M n (v - x))
        (ProbabilityTheory.lazyLatticeStepMeasure d) :=
      (integrable_const (μ ^ n)).mono' (measurable_of_countable _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hμ_nn n) measureReal_nonneg)]
          exact mul_le_of_le_one_right (pow_nonneg hμ_nn n) measureReal_le_one)
    have hint_s (s : ℕ) : Integrable (fun x ↦ μ ^ (n - 1 + s) *
        ∫ y, (M (s + 1) (v - x - y)) ^ 2 ∂Q (n - 1 - s))
        (ProbabilityTheory.lazyLatticeStepMeasure d) :=
      (integrable_const (μ ^ (n - 1 + s))).mono' (measurable_of_countable _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg
            (mul_nonneg (pow_nonneg hμ_nn _) (integral_nonneg fun _ ↦ sq_nonneg _))]
          exact mul_le_of_le_one_right (pow_nonneg hμ_nn _)
            (integral_sq_lazyLatticePositionMeasure_le_one (v - x)))
    rw [integral_add hint1 ((integrable_finsetSum _ fun s _ ↦ hint_s s).const_mul ν₂),
      integral_const_mul, ← lazyLatticePositionMeasure_real_succ_singleton n v, integral_const_mul,
      integral_finsetSum _ fun s _ ↦ hint_s s, mul_add, ← mul_assoc, ← pow_succ']
    have hsum_step :
        μ * (ν₂ * ∑ s ∈ Finset.range n, ∫ x, μ ^ (n - 1 + s) *
          ∫ y, (M (s + 1) (v - x - y)) ^ 2 ∂Q (n - 1 - s)
            ∂ProbabilityTheory.lazyLatticeStepMeasure d) =
          ν₂ * ∑ s ∈ Finset.range n, μ ^ ((n + 1) - 1 + s) *
            ∫ z, (M (s + 1) (v - z)) ^ 2 ∂Q ((n + 1) - 1 - s) := by
      rw [mul_left_comm, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s < n := Finset.mem_range.mp hs
      have hck : ∫ x, ∫ y, (M (s + 1) (v - x - y)) ^ 2 ∂Q (n - 1 - s)
            ∂ProbabilityTheory.lazyLatticeStepMeasure d =
          ∫ z, (M (s + 1) (v - z)) ^ 2 ∂Q ((n + 1) - 1 - s) := by
        dsimp only [Q]
        rw [show (n + 1) - 1 - s = 1 + (n - 1 - s) by omega,
          ← ProbabilityTheory.lazyLatticePositionMeasure_one_step d,
          integral_lazyLatticePositionMeasure_add 1 (n - 1 - s) (fun z ↦ (M (s + 1) (v - z)) ^ 2)
            (C := 1) (fun z ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              nlinarith [show M (s + 1) (v - z) ≤ 1 from measureReal_le_one,
                measureReal_nonneg (μ := ProbabilityTheory.lazyLatticePositionMeasure d (s + 1))
                  (s := {v - z})])]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [sub_sub]))
      rw [integral_const_mul, hck, ← mul_assoc, ← pow_succ']; congr 2; omega
    rw [hsum_step, add_assoc]; congr 1; rw [Finset.sum_range_succ, mul_add]; congr 1
    rw [show (n + 1) - 1 + n = 2 * n by omega, show (n + 1) - 1 - n = 0 by omega,
      ProbabilityTheory.lazyLatticePositionMeasure_zero_steps, integral_dirac, sub_zero,
      mul_pow, ← pow_mul, mul_comm n 2]

/-- **Many-to-Two uniform second-moment bound**: for bounded supercritical offspring (`1 < μ`,
`ν (Set.Ioi B) = 0`) and `1 ≤ d`, the second moment of `lazyBranchingCount d n v` is uniformly
bounded by `C₂ * (E[lazyBranchingCount d n v]) ^ 2` for large `n` and `‖v‖_1 ≤ √n`. -/
theorem exists_integral_sq_lazyBranchingCount_le {d : ℕ} (hd : 1 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {B : ℕ} (hB : ν (Set.Ioi B) = 0)
    (hsup : 1 < ProbabilityTheory.offspringMean ν) :
    ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ v : Fin d → ℤ,
      ((∑ j : Fin d, (v j).natAbs : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) →
        ∫ s, (lazyBranchingCount d n v s : ℝ) ^ 2 ∂lazyBranchingMeasure d ν ≤
          C₂ * ((ProbabilityTheory.offspringMean ν) ^ n *
            (ProbabilityTheory.lazyLatticePositionMeasure d n).real {v}) ^ 2 := by
  let Q := ProbabilityTheory.lazyLatticePositionMeasure d
  let μ := ProbabilityTheory.offspringMean ν; let ν₂ := ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂ν
  have hμ_pos : 0 < μ := by linarith
  have hμ_sub : 0 < μ - 1 := sub_pos.mpr hsup
  have hν₂_nn : 0 ≤ ν₂ := integral_nonneg fun k ↦ by
    cases k with
    | zero => simp
    | succ m => push_cast; simp only [add_sub_cancel_right]; positivity
  obtain ⟨c, _, hc_pos, _, hdiag⟩ := ProbabilityTheory.exists_lazyLatticeWalk_diag_bounds hd
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := ProbabilityTheory.exists_lazyLatticeWalk_ball_lower hd
  obtain ⟨C_sup, hCsup_pos, hsup_bd⟩ := exists_lazyLatticePositionMeasure_real_le hd
  let c_low : ℝ := δ₀ * c; have hclow_pos : 0 < c_low := mul_pos hδ₀_pos hc_pos
  let C₂ : ℝ := 1 + ν₂ * (1 + C_sup ^ 2 * (2 : ℝ) ^ d / (μ * (μ - 1) * c_low ^ 2))
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * (μ⁻¹) ^ (n / 2)) atTop (𝓝 0) := by
    have hinv_nn : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ_pos.le
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    have hconst := ((tendsto_pow_const_mul_const_pow_of_lt_one d hinv_nn
      (inv_lt_one_of_one_lt₀ hsup)).comp hdiv).const_mul ((3 : ℝ) ^ d)
    rw [mul_zero] at hconst
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hpow : (n : ℝ) ^ d ≤ (3 : ℝ) ^ d * ((n / 2 : ℕ) : ℝ) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg n)
        (by exact_mod_cast (by omega : n ≤ 3 * (n / 2))) d
    dsimp only [Function.comp_apply]; nlinarith [pow_nonneg hinv_nn (n / 2)]
  obtain ⟨N_exp, hN_exp⟩ := (Metric.tendsto_atTop.mp htend)
    (min c_low ((μ - 1) * c_low ^ 2)) (lt_min hclow_pos (by positivity))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hdiag
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hball
  refine ⟨C₂, by positivity, max (max N_exp 2) (max N₁ N₂), fun n hn v hv ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnd_pos : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hlow : c_low * (n : ℝ) ^ (-(d : ℝ) / 2) ≤ (Q n).real {v} :=
    (mul_le_mul_of_nonneg_left (hN₁ n (by omega)).1 hδ₀_pos.le).trans'
      (by dsimp [c_low]; ring_nf; rfl) |>.trans (hN₂ n (by omega) v hv)
  have hsmall_n : (n : ℝ) ^ d * (μ⁻¹) ^ (n / 2) ≤ min c_low ((μ - 1) * c_low ^ 2) := by
    have hd_lt := hN_exp n (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd_lt; exact hd_lt.le
  have hnd_neg_sq : ((n : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = ((n : ℝ) ^ d)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
      show (-(d : ℝ) / 2) * (2 : ℕ) = -(d : ℝ) by push_cast; ring,
      Real.rpow_neg hn_pos.le, Real.rpow_natCast]
  let E : ℝ := μ ^ n * (Q n).real {v}
  have hE_ge_sq : μ ^ (2 * n) * c_low ^ 2 / (n : ℝ) ^ d ≤ E ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlow (pow_nonneg hμ_pos.le n)
    have h2 : μ ^ (2 * n) * c_low ^ 2 / (n : ℝ) ^ d =
        (μ ^ n * (c_low * (n : ℝ) ^ (-(d : ℝ) / 2))) ^ 2 := by
      rw [mul_pow (μ ^ n), mul_pow c_low, ← pow_mul, mul_comm n 2, hnd_neg_sq, div_eq_mul_inv]
      ring
    exact h2.symm ▸ pow_le_pow_left₀ (by positivity) h1 2
  have hterm1 : E ≤ E ^ 2 := by
    have hn_d : (n : ℝ) ^ ((d : ℝ) / 2) ≤ (n : ℝ) ^ d := by
      rw [← Real.rpow_natCast (n : ℝ) d]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
        (by linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d])
    have h1 := hsmall_n.trans (min_le_left _ _)
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hμ_pos _)] at h1
    have h2 : (n : ℝ) ^ ((d : ℝ) / 2) ≤ c_low * μ ^ n := hn_d.trans (h1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsup.le (Nat.div_le_self n 2)) hclow_pos.le))
    have h3 : 1 ≤ μ ^ n * (c_low * (n : ℝ) ^ (-(d : ℝ) / 2)) := by
      rw [show (n : ℝ) ^ (-(d : ℝ) / 2) = ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ by
          rw [← Real.rpow_neg hn_pos.le]; congr 1; ring,
        ← mul_assoc, ← div_eq_mul_inv, one_le_div hnd_pos, mul_comm]; exact h2
    exact le_self_pow₀ (h3.trans (mul_le_mul_of_nonneg_left hlow (pow_nonneg hμ_pos.le n)))
      (by norm_num)
  let term : ℕ → ℝ :=
    fun s ↦ μ ^ (n - 1 + s) * ∫ x, ((Q (s + 1)).real {v - x}) ^ 2 ∂Q (n - 1 - s)
  have hsmall_s : ∑ s ∈ Finset.range (n / 2), term s ≤ E ^ 2 := by
    have hle_sum : ∑ s ∈ Finset.range (n / 2), term s ≤ μ ^ (n - 1) * (μ ^ (n / 2) / (μ - 1)) :=
      (Finset.sum_le_sum fun s _ ↦ by
        dsimp only [term]; rw [pow_add]
        exact mul_le_of_le_one_right (by positivity)
          (integral_sq_lazyLatticePositionMeasure_le_one v)).trans_eq
        (Finset.mul_sum _ _ _).symm |>.trans
        (mul_le_mul_of_nonneg_left (sum_pow_range_le hsup (n / 2)) (pow_nonneg hμ_pos.le _))
    have h1 := hsmall_n.trans (min_le_right _ _)
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hμ_pos _)] at h1
    have h2 : μ ^ (n - 1) * μ ^ (n / 2) / (μ - 1) ≤ μ ^ (2 * n) * c_low ^ 2 / (n : ℝ) ^ d := by
      rw [div_le_div_iff₀ hμ_sub (by positivity)]
      have hpow_cmp : μ ^ (n - 1) * μ ^ (n / 2) * μ ^ (n / 2) ≤ μ ^ (2 * n) := by
        rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hsup.le (by omega)
      calc μ ^ (n - 1) * μ ^ (n / 2) * (n : ℝ) ^ d
          ≤ μ ^ (n - 1) * μ ^ (n / 2) * ((μ - 1) * c_low ^ 2 * μ ^ (n / 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (μ ^ (n - 1) * μ ^ (n / 2) * μ ^ (n / 2)) * ((μ - 1) * c_low ^ 2) := by ring
        _ ≤ μ ^ (2 * n) * ((μ - 1) * c_low ^ 2) :=
            mul_le_mul_of_nonneg_right hpow_cmp (by positivity)
        _ = μ ^ (2 * n) * c_low ^ 2 * (μ - 1) := by ring
    exact hle_sum.trans ((by ring_nf : μ ^ (n - 1) * (μ ^ (n / 2) / (μ - 1)) =
      μ ^ (n - 1) * μ ^ (n / 2) / (μ - 1)).le.trans (h2.trans hE_ge_sq))
  have hlarge_s : ∑ s ∈ (Finset.range n).filter (n / 2 ≤ ·), term s ≤
      (C_sup ^ 2 * (2 : ℝ) ^ d / (μ * (μ - 1) * c_low ^ 2)) * E ^ 2 := by
    have hterm_s {s : ℕ} (hs : n / 2 ≤ s) :
        ∫ x, ((Q (s + 1)).real {v - x}) ^ 2 ∂Q (n - 1 - s) ≤
          C_sup ^ 2 * (2 : ℝ) ^ d / (n : ℝ) ^ d := by
      have h2s : (n : ℝ) ≤ 2 * ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (s + 1))
      have hrpow_s : ((s + 1 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) ≤ ((n : ℝ) / 2) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num))
      have hsq_bd (y : Fin d → ℤ) : ((Q (s + 1)).real {y}) ^ 2 ≤
          C_sup ^ 2 * (2 : ℝ) ^ d / (n : ℝ) ^ d := by
        have hsq := pow_le_pow_left₀ measureReal_nonneg ((hsup_bd (s + 1) (by omega) y).trans
          (mul_le_mul_of_nonneg_left hrpow_s hCsup_pos.le)) 2
        have hn2_sq : (((n : ℝ) / 2) ^ (-(d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ d / (n : ℝ) ^ d := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show (-(d : ℝ) / 2) * (2 : ℕ) = -(d : ℝ) by push_cast; ring,
            Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
        rwa [mul_pow, hn2_sq, mul_div_assoc'] at hsq
      exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun x ↦ hsq_bd (v - x))).trans_eq
        (by simp)
    have hsum_le : ∑ s ∈ (Finset.range n).filter (n / 2 ≤ ·), term s ≤
        (C_sup ^ 2 * (2 : ℝ) ^ d / (n : ℝ) ^ d) * (μ ^ (n - 1) * (μ ^ n / (μ - 1))) :=
      (Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
          (hterm_s (Finset.mem_filter.mp hs).2) (pow_nonneg hμ_pos.le _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
          positivity) |>.trans_eq (by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [pow_add]; ring) |>.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_pow_range_le hsup n)
          (pow_nonneg hμ_pos.le _)) (by positivity))
    have hpow2n : μ * μ ^ (n - 1) * μ ^ n = μ ^ (2 * n) := by
      rw [← pow_succ', show n - 1 + 1 = n by omega, ← pow_add, two_mul]
    have hfactor : (C_sup ^ 2 * (2 : ℝ) ^ d / (n : ℝ) ^ d) * (μ ^ (n - 1) * (μ ^ n / (μ - 1))) =
        (C_sup ^ 2 * (2 : ℝ) ^ d / (μ * (μ - 1) * c_low ^ 2)) *
          (μ ^ (2 * n) * c_low ^ 2 / (n : ℝ) ^ d) := by
      rw [← hpow2n]; field_simp [hμ_pos.ne', hμ_sub.ne', hclow_pos.ne', (pow_pos hn_pos d).ne']
    exact hsum_le.trans (hfactor ▸ mul_le_mul_of_nonneg_left hE_ge_sq (by positivity))
  have hsplit_range : ∑ s ∈ Finset.range n, term s = ∑ s ∈ Finset.range (n / 2), term s +
      ∑ s ∈ (Finset.range n).filter (n / 2 ≤ ·), term s := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (· < n / 2)]
    simp only [not_lt]; congr 1
    refine Finset.sum_congr (Finset.ext fun s ↦ by
      simp only [Finset.mem_filter, Finset.mem_range]; omega) fun _ _ ↦ rfl
  rw [integral_sq_lazyBranchingCount_eq_sum ν hB n v]
  change E + ν₂ * ∑ s ∈ Finset.range n, term s ≤ C₂ * E ^ 2
  rw [hsplit_range]
  have hcomb : ν₂ * (E ^ 2 + (C_sup ^ 2 * (2 : ℝ) ^ d / (μ * (μ - 1) * c_low ^ 2)) * E ^ 2) =
      (ν₂ * (1 + C_sup ^ 2 * (2 : ℝ) ^ d / (μ * (μ - 1) * c_low ^ 2))) * E ^ 2 := by ring
  calc E + ν₂ * _
      ≤ E ^ 2 + ν₂ * (E ^ 2 + (C_sup ^ 2 * (2 : ℝ) ^ d / (μ * (μ - 1) * c_low ^ 2)) * E ^ 2) :=
        add_le_add hterm1 (mul_le_mul_of_nonneg_left (add_le_add hsmall_s hlarge_s) hν₂_nn)
    _ = C₂ * E ^ 2 := by dsimp [C₂]; linarith [hcomb]

private lemma paley_zygmund_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X) (hX_mem : MemLp X 2 P)
    {m C : ℝ} (hm_pos : 0 < m) (hm_le : m ≤ ∫ ω, X ω ∂P) (hC_le : ∫ ω, X ω ^ 2 ∂P ≤ C * m ^ 2) :
    (1 / 4 : ℝ) / C ≤ P.real {ω | (1 / 2 : ℝ) * m ≤ X ω} := by
  let E : Set Ω := {ω | (1 / 2 : ℝ) * m ≤ X ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hX_meas
  have hX_int : Integrable X P := hX_mem.integrable one_le_two
  have hEC_le : ∫ ω, Eᶜ.indicator X ω ∂P ≤ (1 / 2 : ℝ) * m :=
    (integral_mono (hX_int.indicator hE.compl) (integrable_const ((1 / 2 : ℝ) * m)) fun ω ↦ by
      by_cases hω : ω ∈ Eᶜ
      · rw [Set.indicator_of_mem hω]; exact (not_le.mp hω).le
      · rw [Set.indicator_of_notMem hω]; positivity).trans_eq (by simp)
  have hXE_ge : (1 / 2 : ℝ) * m ≤ ∫ ω, E.indicator X ω ∂P := by
    have hsum : ∫ ω, E.indicator X ω ∂P + ∫ ω, Eᶜ.indicator X ω ∂P = ∫ ω, X ω ∂P := by
      rw [integral_indicator hE, integral_indicator hE.compl, integral_add_compl hE hX_int]
    linarith
  have hp_pos : 0 < P.real E := by
    by_contra hp0
    have hnull : P E = 0 := (measureReal_eq_zero_iff (measure_ne_top P E)).mp
      (le_antisymm (not_lt.mp hp0) measureReal_nonneg)
    have hae0 : E.indicator X =ᵐ[P] 0 :=
      ae_iff.mpr (measure_mono_null (fun ω hω ↦ by
        change E.indicator X ω ≠ 0 at hω
        by_contra hnot
        exact hω (Set.indicator_of_notMem hnot X)) hnull)
    linarith [show ∫ ω, E.indicator X ω ∂P = 0 by
      rw [integral_congr_ae hae0]; exact integral_zero _ _]
  have hquad (t : ℝ) :
      0 ≤ ∫ ω, X ω ^ 2 ∂P - 2 * t * ∫ ω, E.indicator X ω ∂P + t ^ 2 * P.real E := by
    have hpt : ∀ ω, 0 ≤ X ω ^ 2 - 2 * t * E.indicator X ω + t ^ 2 * E.indicator 1 ω := fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]; nlinarith [sq_nonneg (X ω - t)]
      · simp only [Set.indicator_of_notMem hω, mul_zero, sub_zero, add_zero]; exact sq_nonneg (X ω)
    have heq : ∫ ω, (X ω ^ 2 - 2 * t * E.indicator X ω + t ^ 2 * E.indicator 1 ω) ∂P =
        ∫ ω, X ω ^ 2 ∂P - 2 * t * ∫ ω, E.indicator X ω ∂P + t ^ 2 * P.real E := by
      rw [integral_add (f := fun ω ↦ X ω ^ 2 - 2 * t * E.indicator X ω)
          (g := fun ω ↦ t ^ 2 * E.indicator 1 ω)
          (hX_mem.integrable_sq.sub ((hX_int.indicator hE).const_mul (2 * t)))
          (((integrable_const (1 : ℝ)).indicator hE).const_mul (t ^ 2)),
        integral_sub (f := fun ω ↦ X ω ^ 2) (g := fun ω ↦ 2 * t * E.indicator X ω)
          hX_mem.integrable_sq ((hX_int.indicator hE).const_mul (2 * t)),
        integral_const_mul, integral_const_mul, integral_indicator_one hE]
    linarith [integral_nonneg (μ := P)
      (f := fun ω ↦ X ω ^ 2 - 2 * t * E.indicator X ω + t ^ 2 * E.indicator 1 ω) hpt, heq]
  have hdisc := hquad ((∫ ω, E.indicator X ω ∂P) / P.real E)
  have hsimp : 2 * ((∫ ω, E.indicator X ω ∂P) / P.real E) * ∫ ω, E.indicator X ω ∂P -
      ((∫ ω, E.indicator X ω ∂P) / P.real E) ^ 2 * P.real E =
      (∫ ω, E.indicator X ω ∂P) ^ 2 / P.real E := by field_simp [hp_pos.ne']; ring
  have hsq_le : ((1 / 2 : ℝ) * m) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂P) * P.real E :=
    (pow_le_pow_left₀ (by positivity) hXE_ge 2).trans ((div_le_iff₀ hp_pos).mp (by linarith))
  have hC_pos : 0 < C := pos_of_mul_pos_left
    ((pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hsq_le) measureReal_nonneg).trans_le
      hC_le) (sq_nonneg m)
  rw [div_le_iff₀ hC_pos]; nlinarith [hsq_le, hC_le, sq_pos_of_pos hm_pos]

/-- **Many-to-Two Paley–Zygmund spatial spreading lower bound**: for bounded supercritical
offspring (`ν (Set.Ioi B) = 0`, `1 < μ`) and `1 ≤ d`, uniformly over large `n` and `‖v‖_1 ≤ √n`,
the branching count at `v` reaches `c_cnt * μ^n * n^(-d/2)` with probability `≥ p₀ > 0`. -/
theorem exists_lazyBranchingCount_paley_zygmund_lower {d : ℕ} (hd : 1 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {B : ℕ} (hB : ν (Set.Ioi B) = 0)
    (hsup : 1 < ProbabilityTheory.offspringMean ν) :
    ∃ c_cnt > 0, ∃ p₀ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ v : Fin d → ℤ,
      ((∑ j : Fin d, (v j).natAbs : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) →
        p₀ ≤ (lazyBranchingMeasure d ν).real
          {s | c_cnt * (ProbabilityTheory.offspringMean ν) ^ n * (n : ℝ) ^ (-(d : ℝ) / 2) ≤
            (lazyBranchingCount d n v s : ℝ)} := by
  obtain ⟨c, _, hc_pos, _, hdiag⟩ := ProbabilityTheory.exists_lazyLatticeWalk_diag_bounds hd
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := ProbabilityTheory.exists_lazyLatticeWalk_ball_lower hd
  obtain ⟨C₂, hC₂_pos, N_sq, hsq_bd⟩ := exists_integral_sq_lazyBranchingCount_le hd ν hB hsup
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hdiag
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hball
  refine ⟨(1 / 2 : ℝ) * (δ₀ * c), by positivity, (1 / 4 : ℝ) / C₂, by positivity,
    max N_sq (max N₁ (max N₂ 1)), fun n hn v hv ↦ ?_⟩
  have hμ_pos : 0 < ProbabilityTheory.offspringMean ν := by linarith
  have hlow : (δ₀ * c) * (n : ℝ) ^ (-(d : ℝ) / 2) ≤
      (ProbabilityTheory.lazyLatticePositionMeasure d n).real {v} :=
    (mul_le_mul_of_nonneg_left (hN₁ n (by omega)).1 hδ₀_pos.le).trans' (by ring_nf; rfl)
      |>.trans (hN₂ n (by omega) v hv)
  let m : ℝ := (ProbabilityTheory.offspringMean ν) ^ n *
    (ProbabilityTheory.lazyLatticePositionMeasure d n).real {v}
  have hm_pos : 0 < m := mul_pos (pow_pos hμ_pos n)
    (lt_of_lt_of_le (by have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity) hlow)
  have hpz := paley_zygmund_nonneg (X := fun s ↦ (lazyBranchingCount d n v s : ℝ))
    (measurable_from_nat.comp (measurable_lazyBranchingCount d n v))
    (memLp_two_lazyBranchingCount ν hB n v)
    hm_pos (integral_lazyBranchingCount ν hB n v).ge (hsq_bd n (by omega) v hv)
  refine hpz.trans (measureReal_mono (fun s hs ↦ ?_) (measure_ne_top _ _))
  have hm_ge : (δ₀ * c) * (ProbabilityTheory.offspringMean ν) ^ n * (n : ℝ) ^ (-(d : ℝ) / 2) ≤
      m :=
    (by ring : (δ₀ * c) * (ProbabilityTheory.offspringMean ν) ^ n * (n : ℝ) ^ (-(d : ℝ) / 2) =
      (ProbabilityTheory.offspringMean ν) ^ n * ((δ₀ * c) * (n : ℝ) ^ (-(d : ℝ) / 2))) ▸
      mul_le_mul_of_nonneg_left hlow (pow_nonneg hμ_pos.le n)
  exact (by nlinarith [hm_ge] :
    (1 / 2 : ℝ) * (δ₀ * c) * (ProbabilityTheory.offspringMean ν) ^ n *
      (n : ℝ) ^ (-(d : ℝ) / 2) ≤ (1 / 2 : ℝ) * m).trans hs

/-- Markov upper tail for the total Galton–Watson ball size up to generation `n`. -/
theorem gwTreeMeasure_real_ulamHarrisBallSize_ge_le (ν : Measure ℕ)
    [ProbabilityTheory.HasFiniteOffspringMean ν]
    (hsup : 1 < ProbabilityTheory.offspringMean ν) (n : ℕ) {L : ℝ} (hL : 0 < L) :
    (ProbabilityTheory.gwTreeMeasure ν).real
        {ω | L ≤ (ProbabilityTheory.ulamHarrisBallSize ω n : ℝ)} ≤
      (ProbabilityTheory.offspringMean ν / (ProbabilityTheory.offspringMean ν - 1)) *
        (ProbabilityTheory.offspringMean ν) ^ n / L := by
  let μ := ProbabilityTheory.offspringMean ν; have hμ_sub : 0 < μ - 1 := sub_pos.mpr hsup
  have hint_gen (k : ℕ) : Integrable (fun ω : List ℕ → ℕ ↦
      (ProbabilityTheory.ulamHarrisGenSize ω k : ℝ)) (ProbabilityTheory.gwTreeMeasure ν) := by
    change Integrable ((fun z : ℕ ↦ (z : ℝ)) ∘ fun ω ↦ ProbabilityTheory.ulamHarrisGenSize ω k) _
    rw [← integrable_map_measure measurable_from_nat.aestronglyMeasurable
        (ProbabilityTheory.measurable_ulamHarrisGenSize k).aemeasurable,
      ProbabilityTheory.gwTreeMeasure_map_ulamHarrisGenSize ν k]
    exact ProbabilityTheory.HasFiniteOffspringMean.integrable_natCast
  have heq_gen (k : ℕ) : ∫ ω, (ProbabilityTheory.ulamHarrisGenSize ω k : ℝ)
      ∂ProbabilityTheory.gwTreeMeasure ν = μ ^ k := by
    rw [← MeasureTheory.integral_map (f := fun z : ℕ ↦ (z : ℝ))
        (ProbabilityTheory.measurable_ulamHarrisGenSize k).aemeasurable
        measurable_from_nat.aestronglyMeasurable,
      ProbabilityTheory.gwTreeMeasure_map_ulamHarrisGenSize ν k,
      ← ProbabilityTheory.offspringMean_def,
      ProbabilityTheory.offspringMean_gwDescendantMeasure ν k]
  have hball_eq : (fun ω : List ℕ → ℕ ↦ (ProbabilityTheory.ulamHarrisBallSize ω n : ℝ)) =
      fun ω ↦ ∑ k ∈ Finset.range (n + 1), (ProbabilityTheory.ulamHarrisGenSize ω k : ℝ) := by
    ext ω; rw [ProbabilityTheory.ulamHarrisBallSize_eq_sum, Nat.cast_sum]
  have hint_ball : Integrable (fun ω : List ℕ → ℕ ↦
      (ProbabilityTheory.ulamHarrisBallSize ω n : ℝ)) (ProbabilityTheory.gwTreeMeasure ν) := by
    rw [hball_eq]; exact integrable_finsetSum _ fun k _ ↦ hint_gen k
  have hmean_ball : ∫ ω, (ProbabilityTheory.ulamHarrisBallSize ω n : ℝ)
      ∂ProbabilityTheory.gwTreeMeasure ν ≤ (μ / (μ - 1)) * μ ^ n := by
    rw [hball_eq, integral_finsetSum _ fun k _ ↦ hint_gen k]; simp_rw [heq_gen]
    refine (sum_pow_range_le hsup (n + 1)).trans_eq ?_
    rw [pow_succ', div_mul_eq_mul_div, div_eq_div_iff hμ_sub.ne' hμ_sub.ne']
  exact (le_div_iff₀' hL).mpr ((MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _) hint_ball L).trans hmean_ball)

/-- Markov upper tail for the total Galton–Watson ball size up to generation `n` under
`lazyBranchingMeasure d ν`. -/
theorem lazyBranchingMeasure_real_ulamHarrisBallSize_ge_le (d : ℕ) (ν : Measure ℕ)
    [ProbabilityTheory.HasFiniteOffspringMean ν]
    (hsup : 1 < ProbabilityTheory.offspringMean ν) (n : ℕ) {L : ℝ} (hL : 0 < L) :
    (lazyBranchingMeasure d ν).real
        {s | L ≤ (ProbabilityTheory.ulamHarrisBallSize s.1 n : ℝ)} ≤
      (ProbabilityTheory.offspringMean ν / (ProbabilityTheory.offspringMean ν - 1)) *
        (ProbabilityTheory.offspringMean ν) ^ n / L := by
  have hpre : {s : LazyBranchingSample d | L ≤ (ProbabilityTheory.ulamHarrisBallSize s.1 n : ℝ)} =
      {ω : List ℕ → ℕ | L ≤ (ProbabilityTheory.ulamHarrisBallSize ω n : ℝ)} ×ˢ Set.univ := by
    ext s; simp
  rw [Measure.real, lazyBranchingMeasure_def, hpre, Measure.prod_prod, measure_univ, mul_one]
  exact gwTreeMeasure_real_ulamHarrisBallSize_ge_le ν hsup n hL

end ManyToTwoSpreading

end Papers.arxiv_2108_04112
