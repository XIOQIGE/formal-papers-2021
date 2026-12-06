module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Yehuda, Amir Yehudayoff, "A Lower Bound
   for Essential Covers of the Cube", arXiv:2105.13615 (v1), https://arxiv.org/abs/2105.13615,
   DOI: https://doi.org/10.1007/s00493-024-00093-4. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13615.AntiConcentration
public import Papers.arxiv_2105_13615.Defs
public import Papers.arxiv_2105_13615.MatrixDecomposition

/-!
# Phase I and Phase II Coordinate Selections

This module formalizes Phase I and Phase II of the iterative coordinate-fixing argument from Gal
Yehuda and Amir Yehudayoff, *A lower bound for essential covers of the cube*
(`arXiv:2105.13615v1`, Sections 2.2 and 2.3):

- **Phase I (`exists_phaseOne_assignment`)**: Given an essential cover `(V, μ)` of `{-1, 1}^n`
  (`n ≥ 1`) and a structured matrix decomposition `d : MatrixDecomp V`, there exists a sign
  assignment `u₁ ∈ {-1, 1}^{N₃}` such that every hyperplane in `K₁` is avoided regardless of the
  remaining coordinates on `N₁ ∪ N₂`.
- **Phase II (`exists_phaseTwo_assignment`)**: For sufficiently large `n` and `k ≤ n^{0.52} / 10`,
  given any `u₁ : ↥d.N₃ → ℝ`, a uniformly random sign assignment on `N₂` simultaneously avoids all
  hyperplanes in `K₂` (by Littlewood–Offord–Erdős anti-concentration on `N₂`) and forces a margin
  `> √n · δ_i > |⟨x', v'_i⟩|` for all hyperplanes in `K₄` and all `x' ∈ {-1, 1}^{N₁}` (by
  conditioning on the smallest-scale coordinates in `N₂` and applying many-scales
  anti-concentration on the remaining `S - 1` scales).

## Main declarations

- `Papers.arxiv_2105_13615.exists_phaseOne_assignment`
- `Papers.arxiv_2105_13615.exists_phaseTwo_assignment`

## Source correspondence

- `main.tex`:
  - Section 2.2 (`Phase I`, lines 283–293): `exists_phaseOne_assignment`.
  - Section 2.3 (`Phase II`, `Claim 4`, ``, lines 295–374):
    `exists_phaseTwo_assignment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13615

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Finset

/-! ### 1. Phase I: fixing the `N₃` coordinates -/

section PhaseOne

/-- For every essential cover `(V, μ)` of `{-1, 1}^n` with `1 ≤ n` and every structured matrix
decomposition `d : MatrixDecomp V`, there exists a sign assignment `u₁ : ↥d.N₃ → ℝ` satisfying
`SignCube.IsSignVec u₁` such that `∑ j : ↥d.N₃, u₁ j * V i j.1 ≠ μ i` for every row `i ∈ d.K₁`. -/
theorem exists_phaseOne_assignment {n k : ℕ} (hn : 1 ≤ n)
    {V : Fin k → Fin n → ℝ} {μ : Fin k → ℝ}
    (hcov : SignCube.IsEssentialCover V μ) (d : MatrixDecomp V) :
    ∃ u₁ : ↥d.N₃ → ℝ, SignCube.IsSignVec u₁ ∧
      ∀ i ∈ d.K₁, ∑ j : ↥d.N₃, u₁ j * V i j.1 ≠ μ i := by
  obtain ⟨_, hex_nz, hex_uniq⟩ := (SignCube.isEssentialCover_iff_forall_isSignVec V μ).mp hcov
  have hN₁_pos : 0 < d.N₁.card := by
    have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    exact Nat.cast_pos.mp (hn_pos.trans_le d.half_le_card_N₁)
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hN₁_pos
  obtain ⟨i₀, hi₀_nz⟩ := hex_nz j₀
  have hi₀_not_K₁ : i₀ ∉ d.K₁ := fun hi₀K₁ ↦
    hi₀_nz (d.K₁_zero i₀ hi₀K₁ j₀ (Finset.mem_union_left _ hj₀))
  obtain ⟨x, hx_sign, _, hx_uniq⟩ := hex_uniq i₀
  refine ⟨fun j : ↥d.N₃ ↦ x j.1,
    (SignCube.isSignVec_iff _).mpr fun j ↦ (SignCube.isSignVec_iff x).mp hx_sign j.1,
    fun i hi ↦ ?_⟩
  have hi_ne : i ≠ i₀ := fun heq ↦ hi₀_not_K₁ (heq ▸ hi)
  have hdisj : Disjoint (d.N₁ ∪ d.N₂) d.N₃ :=
    Finset.disjoint_union_left.mpr ⟨d.disj_N₁₃, d.disj_N₂₃⟩
  have hzero_sum : ∑ j ∈ d.N₁ ∪ d.N₂, V i j * x j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [d.K₁_zero i hi j hj]
  have hsum_eq : ∑ j : ↥d.N₃, x j.1 * V i j.1 = V i ⬝ᵥ x := by
    rw [dotProduct, ← d.union_N, Finset.sum_union hdisj, hzero_sum, zero_add,
      ← Finset.sum_coe_sort d.N₃ (fun j ↦ V i j * x j)]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum_eq]
  exact hx_uniq i hi_ne

end PhaseOne

/-! ### 2. Phase II: probabilistic selection on `N₂` -/

section PhaseTwo

private lemma measurable_dotProduct_N₂ {n k : ℕ} (V : Fin k → Fin n → ℝ) (d : MatrixDecomp V)
    (i : Fin k) :
    Measurable (fun x'' : ↥d.N₂ → ℝ ↦ ∑ j : ↥d.N₂, x'' j * V i j.1) :=
  Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const

private lemma K₂_badEvent_measureReal_le {n k : ℕ} {V : Fin k → Fin n → ℝ} (μ : Fin k → ℝ)
    (d : MatrixDecomp V) (u₁ : ↥d.N₃ → ℝ) {i : Fin k} (hi : i ∈ d.K₂) :
    (uniformSignCubeMeasure ↥d.N₂).real
      {x'' : ↥d.N₂ → ℝ |
        (∑ j : ↥d.N₂, x'' j * V i j.1) + (∑ j : ↥d.N₃, u₁ j * V i j.1) = μ i} ≤
      1 / (2 * (d.K₂.card : ℝ)) := by
  classical
  let v'' : ↥d.N₂ → ℝ := fun j ↦ V i j.1
  have hsp_eq : (Function.support v'').ncard = (d.N₂.filter (fun j ↦ V i j ≠ 0)).card := by
    rw [ncard_support_eq_card_filter]
    refine Finset.card_bij (fun (j : ↥d.N₂) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨j.2, by simpa [v''] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
  have hk₂_pos : (0 : ℝ) < (d.K₂.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  have hsp_ge : (2 * (d.K₂.card : ℝ)) ^ 2 ≤ ((Function.support v'').ncard : ℝ) := by
    have hnat : 4 * d.K₂.card ^ 2 ≤ (Function.support v'').ncard :=
      hsp_eq ▸ d.K₂_sparse_N₂ i hi
    have hcast : (4 : ℝ) * (d.K₂.card : ℝ) ^ 2 ≤ ((Function.support v'').ncard : ℝ) := by
      exact_mod_cast hnat
    linarith [show (2 * (d.K₂.card : ℝ)) ^ 2 = 4 * (d.K₂.card : ℝ) ^ 2 by ring]
  have hsp_pos : 0 < (Function.support v'').ncard := by
    have hpos : (0 : ℝ) < ((Function.support v'').ncard : ℝ) :=
      lt_of_lt_of_le (by positivity) hsp_ge
    exact Nat.cast_pos.mp hpos
  have hset_eq :
      {x'' : ↥d.N₂ → ℝ |
        (∑ j : ↥d.N₂, x'' j * V i j.1) + (∑ j : ↥d.N₃, u₁ j * V i j.1) = μ i} =
      {x'' : ↥d.N₂ → ℝ | x'' ⬝ᵥ v'' = μ i - ∑ j : ↥d.N₃, u₁ j * V i j.1} := by
    ext x''
    simp only [Set.mem_ofPred_eq, dotProduct, v'']
    constructor <;> intro h <;> linarith
  rw [hset_eq]
  refine (uniformSignCubeMeasure_dotProduct_eq_le hsp_pos _).trans ?_
  have hsqrt_ge : 2 * (d.K₂.card : ℝ) ≤ Real.sqrt (Function.support v'').ncard :=
    Real.le_sqrt_of_sq_le hsp_ge
  exact one_div_le_one_div_of_le (by positivity) hsqrt_ge

private lemma exists_phaseTwo_threshold {C₁ : ℝ} (hC₁_gt : 1 < C₁) :
    ∃ N₀ : ℕ, max 1000 (2 ^ 1000) ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        2 ≤ Real.sqrt n ∧
        2 ≤ scaleCount n ∧
        ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) *
          (C₁ * Real.exp
            (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n))) < 1 / 2 := by
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁_gt
  let B : ℝ := max (C₁ * (2000 + 1000 * C₁ + 1)) (2 * C₁ + 2 / C₁ + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨max 1000 (max (2 ^ 1000) (Nat.ceil (B ^ (2000 : ℝ)) + 1)), ?_, fun n hn ↦ ?_⟩
  · exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hn1000 : 1000 ≤ n := (le_max_left _ _).trans hn
  have hn2pow : 2 ^ 1000 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnB : Nat.ceil (B ^ (2000 : ℝ)) + 1 ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hS_ge2 : 2 ≤ scaleCount n := two_le_scaleCount hn2pow
  clear hn2pow hn
  refine ⟨?_, hS_ge2, ?_⟩
  · have h4 : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      linarith
    exact Real.le_sqrt_of_sq_le h4
  · set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2000)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hnpos _
    have ht_ge_B : B ≤ t := by
      have h1 : B ^ (2000 : ℝ) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (B ^ (2000 : ℝ)) ≤ n by omega))
      calc
        B = (B ^ (2000 : ℝ)) ^ ((1 : ℝ) / 2000) := by
          rw [← Real.rpow_mul hB_pos.le]
          norm_num
        _ ≤ t := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) h1 (by norm_num)
    have hlog_le : Real.log (n : ℝ) ≤ 2000 * t := by
      have h1 : ((1 : ℝ) / 2000) * Real.log (n : ℝ) = Real.log t :=
        (Real.log_rpow hnpos ((1 : ℝ) / 2000)).symm
      have h2 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
      linarith
    have hlog_sqrt : Real.log (Real.sqrt n) = Real.log (n : ℝ) / 2 :=
      Real.log_sqrt (Nat.cast_nonneg n)
    have hS1_ge : t ^ 2 - 2 ≤ ((scaleCount n - 1 : ℕ) : ℝ) := by
      have hfloor_lt : (n : ℝ) ^ ((1 : ℝ) / 1000) < (scaleCount n : ℝ) + 1 := by
        rw [scaleCount_def]
        exact Nat.lt_floor_add_one _
      have ht_sq : (n : ℝ) ^ ((1 : ℝ) / 1000) = t ^ 2 := by
        dsimp only [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
        norm_num
      have h1le : 1 ≤ scaleCount n := by omega
      have hcast_sub : ((scaleCount n - 1 : ℕ) : ℝ) = (scaleCount n : ℝ) - 1 := by
        simpa using Nat.cast_sub h1le
      linarith
    have hpref_le : (n : ℝ) ^ ((52 : ℝ) / 100) / 10 ≤ Real.exp (Real.log (n : ℝ)) := by
      rw [Real.exp_log hnpos]
      have hpow_le : (n : ℝ) ^ ((52 : ℝ) / 100) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge_one (by norm_num)
      rw [Real.rpow_one] at hpow_le
      linarith
    let E : ℝ :=
      Real.log (n : ℝ) + (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n))
    have hE_le : E ≤ -t + 2 / C₁ := by
      have hB1 : C₁ * (2000 + 1000 * C₁ + 1) ≤ t := (le_max_left _ _).trans ht_ge_B
      have hquad : 2000 * t + 1000 * C₁ * t + t ≤ t ^ 2 / C₁ := by
        have hq0 : (2000 + 1000 * C₁ + 1) * t ≤ t ^ 2 / C₁ := by
          rw [le_div_iff₀ hC₁_pos]
          nlinarith
        linarith [show (2000 + 1000 * C₁ + 1) * t = 2000 * t + 1000 * C₁ * t + t by ring]
      have hdiv_ge : (t ^ 2 - 2) / C₁ ≤ ((scaleCount n - 1 : ℕ) : ℝ) / C₁ :=
        div_le_div_of_nonneg_right hS1_ge hC₁_pos.le
      have hC_sqrt : C₁ * Real.log (Real.sqrt n) ≤ 1000 * C₁ * t := by
        rw [hlog_sqrt]
        nlinarith
      dsimp only [E]
      have hsub_div : (t ^ 2 - 2) / C₁ = t ^ 2 / C₁ - 2 / C₁ := sub_div _ _ _
      linarith
    have hexp_lt : Real.exp E < 1 / (2 * C₁) := by
      have ht_gt : 2 * C₁ < t - 2 / C₁ := by
        have hB2 : 2 * C₁ + 2 / C₁ + 1 ≤ t := (le_max_right _ _).trans ht_ge_B
        linarith
      calc
        Real.exp E ≤ Real.exp (-(t - 2 / C₁)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (t - 2 / C₁))⁻¹ := Real.exp_neg _
        _ ≤ ((t - 2 / C₁) + 1)⁻¹ := inv_anti₀ (by linarith) (Real.add_one_le_exp _)
        _ < 1 / (2 * C₁) := by
          rw [one_div]
          exact inv_strictAnti₀ (by positivity) (by linarith)
    calc
      ((n : ℝ) ^ ((52 : ℝ) / 100) / 10) *
          (C₁ * Real.exp
            (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n)))
        ≤ Real.exp (Real.log (n : ℝ)) *
            (C₁ * Real.exp
              (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n))) := by
          exact mul_le_mul_of_nonneg_right hpref_le (by positivity)
      _ = C₁ * (Real.exp (Real.log (n : ℝ)) *
            Real.exp (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n))) := by
          ring
      _ = C₁ * Real.exp E := by
          dsimp only [E]
          rw [← Real.exp_add]
      _ < C₁ * (1 / (2 * C₁)) := mul_lt_mul_of_pos_left hexp_lt hC₁_pos
      _ = 1 / 2 := by field_simp [hC₁_pos.ne']

private lemma K₄_row_margin_and_measure_bound
    {C₁ : ℝ}
    (hC₁ : ∀ {ι : Type} [Fintype ι] {S : ℕ} {v : ι → ℝ} {δ : ℝ},
      HasManyScalesWithSmallest v S δ → 0 < δ → ∀ (a : ℝ) {b : ℝ}, 2 ≤ b →
        (uniformSignCubeMeasure ι).real {x | |x ⬝ᵥ v - a| ≤ b * δ} <
          C₁ * Real.exp (-(S : ℝ) / C₁ + C₁ * Real.log b))
    {n k : ℕ} (hn : 1000 ≤ n) (hS2 : 2 ≤ scaleCount n) (hsqrt2 : 2 ≤ Real.sqrt n)
    {V : Fin k → Fin n → ℝ} (μ : Fin k → ℝ) (d : MatrixDecomp V)
    (u₁ : ↥d.N₃ → ℝ) {i : Fin k} (hi : i ∈ d.K₄) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ {x' : ↥d.N₁ → ℝ}, SignCube.IsSignVec x' →
        |∑ j : ↥d.N₁, x' j * V i j.1| < Real.sqrt n * δ) ∧
      (uniformSignCubeMeasure ↥d.N₂).real
        {x'' : ↥d.N₂ → ℝ |
          |(∑ j : ↥d.N₂, x'' j * V i j.1) + (∑ j : ↥d.N₃, u₁ j * V i j.1) - μ i| ≤
            Real.sqrt n * δ} <
        C₁ * Real.exp
          (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n)) := by
  classical
  obtain ⟨hS, P, hP, hN₁_sub⟩ := d.K₄_many_scales i hi
  let S : ℕ := scaleCount n
  have hS_pos : 0 < S := hS
  have hS_ge2 : 2 ≤ S := hS2
  let last : Fin S := ⟨S - 1, Nat.sub_lt hS_pos zero_lt_one⟩
  let prev : Fin S := ⟨S - 2, by omega⟩
  let δ : ℝ := Real.sqrt (∑ j ∈ P prev, V i j.1 ^ 2)
  have hlast_pos : 0 < Real.sqrt (∑ j ∈ P last, V i j.1 ^ 2) := by
    obtain ⟨j₀, hj₀N₁, hv₀⟩ := d.K₄_nonzero i hi
    let j₀' : ↥(d.N₁ ∪ d.N₂) := ⟨j₀, Finset.mem_union_left _ hj₀N₁⟩
    have hj₀P : j₀' ∈ P last := hN₁_sub j₀ hj₀N₁
    have hsq : 0 < ∑ j ∈ P last, V i j.1 ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hv₀)
        (Finset.single_le_sum (f := fun j : ↥(d.N₁ ∪ d.N₂) ↦ V i j.1 ^ 2)
          (fun _ _ ↦ sq_nonneg _) hj₀P)
    exact Real.sqrt_pos.mpr hsq
  have hN₁_le_last : Real.sqrt (∑ j : ↥d.N₁, V i j.1 ^ 2) ≤
      Real.sqrt (∑ j ∈ P last, V i j.1 ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    let emb : ↥d.N₁ ↪ ↥(d.N₁ ∪ d.N₂) :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_union_left _ j.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun x : ↥(d.N₁ ∪ d.N₂) ↦ x.1) h)⟩
    have hsub : (Finset.univ : Finset ↥d.N₁).map emb ⊆ P last := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      exact hN₁_sub j.1 j.2
    calc
      ∑ j : ↥d.N₁, V i j.1 ^ 2
          = ∑ x ∈ (Finset.univ : Finset ↥d.N₁).map emb, V i x.1 ^ 2 := by
            rw [Finset.sum_map]
            rfl
      _ ≤ ∑ x ∈ P last, V i x.1 ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hadj : yehudaC1 * Real.sqrt (∑ j ∈ P last, V i j.1 ^ 2) ≤ δ := by
    have hstep := hP.scale_le (s := S - 2) (by omega)
    have hidx : (⟨(S - 2) + 1, by omega⟩ : Fin S) = last := Fin.ext (by dsimp [last]; omega)
    simpa [hidx, prev, δ] using hstep
  have hyehuda_gt : 1 < yehudaC1 := lt_trans (by norm_num : (1 : ℝ) < 4) four_lt_yehudaC1
  have hδ_pos : 0 < δ := by
    have h1 : Real.sqrt (∑ j ∈ P last, V i j.1 ^ 2) <
        yehudaC1 * Real.sqrt (∑ j ∈ P last, V i j.1 ^ 2) :=
      lt_mul_of_one_lt_left hlast_pos hyehuda_gt
    linarith
  have hN₁_lt_δ : Real.sqrt (∑ j : ↥d.N₁, V i j.1 ^ 2) < δ := by
    have h1 : Real.sqrt (∑ j ∈ P last, V i j.1 ^ 2) <
        yehudaC1 * Real.sqrt (∑ j ∈ P last, V i j.1 ^ 2) :=
      lt_mul_of_one_lt_left hlast_pos hyehuda_gt
    linarith
  have hCS_bound : ∀ {x' : ↥d.N₁ → ℝ}, SignCube.IsSignVec x' →
      |∑ j : ↥d.N₁, x' j * V i j.1| < Real.sqrt n * δ := by
    intro x' hx'
    have hcs := abs_dotProduct_le_sqrt_card_mul_sqrt_sum_sq hx' (fun j : ↥d.N₁ ↦ V i j.1)
    rw [dotProduct] at hcs
    have hcard_le : (Fintype.card ↥d.N₁ : ℝ) ≤ (n : ℝ) := by
      rw [Fintype.card_coe]
      exact_mod_cast (Finset.card_le_univ d.N₁).trans_eq (Fintype.card_fin n)
    have hsqrt_le : Real.sqrt (Fintype.card ↥d.N₁) ≤ Real.sqrt n := Real.sqrt_le_sqrt hcard_le
    have hsqrt_pos : 0 < Real.sqrt n :=
      Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
    calc
      |∑ j : ↥d.N₁, x' j * V i j.1|
          ≤ Real.sqrt (Fintype.card ↥d.N₁) * Real.sqrt (∑ j : ↥d.N₁, V i j.1 ^ 2) := hcs
      _ ≤ Real.sqrt n * Real.sqrt (∑ j : ↥d.N₁, V i j.1 ^ 2) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ < Real.sqrt n * δ := mul_lt_mul_of_pos_left hN₁_lt_δ hsqrt_pos
  let ι₁₂ := ↥(d.N₁ ∪ d.N₂)
  let αIdx := {j : ι₁₂ // j ∉ P last}
  let βIdx := {j : ↥d.N₂ // (⟨j.1, Finset.mem_union_right _ j.2⟩ : ι₁₂) ∈ P last}
  have hα_in_N₂ : ∀ a : αIdx, a.1.1 ∈ d.N₂ := fun a ↦ by
    rcases Finset.mem_union.mp a.1.2 with hj₁ | hj₂
    · exact False.elim (a.2 (by convert hN₁_sub a.1.1 hj₁))
    · exact hj₂
  let e₂ : ↥d.N₂ ≃ αIdx ⊕ βIdx :=
    { toFun := fun j ↦
        if h : (⟨j.1, Finset.mem_union_right _ j.2⟩ : ι₁₂) ∈ P last
        then Sum.inr ⟨j, h⟩
        else Sum.inl ⟨⟨j.1, Finset.mem_union_right _ j.2⟩, h⟩
      invFun := fun s ↦ match s with
        | Sum.inl a => ⟨a.1.1, hα_in_N₂ a⟩
        | Sum.inr b => b.1
      left_inv := fun j ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · exact Subtype.ext rfl
      right_inv := fun s ↦ by
        rcases s with a | b
        · dsimp only
          have hnot : (⟨a.1.1, Finset.mem_union_right _ (hα_in_N₂ a)⟩ : ι₁₂) ∉ P last := by
            convert a.2
          split_ifs with h
          · exact False.elim (hnot h)
          · exact congrArg Sum.inl (Subtype.ext (Subtype.ext rfl))
        · dsimp only
          split_ifs with h
          · rfl
          · exact False.elim (h b.2) }
  have hα_scales : HasManyScalesWithSmallest (fun a : αIdx ↦ V i a.1.1) (S - 1) δ := by
    have hS'_pos : 0 < S - 1 := by omega
    let Q : Fin (S - 1) → Finset αIdx := fun r ↦
      (P ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le S 1)⟩).subtype (· ∉ P last)
    rw [hasManyScalesWithSmallest_iff]
    refine ⟨hS'_pos, Q, hP.dropLast hS_pos, ?_⟩
    let rlast : Fin (S - 1) := ⟨(S - 1) - 1, Nat.sub_lt hS'_pos zero_lt_one⟩
    have hr_eq : (⟨rlast.1, lt_of_lt_of_le rlast.2 (Nat.sub_le S 1)⟩ : Fin S) = prev :=
      Fin.ext (by dsimp [rlast, prev]; omega)
    have hne_last : prev ≠ last := fun heq ↦ by
      have hval := congrArg Fin.val heq
      dsimp [prev, last] at hval
      omega
    have hsum_eq : ∑ a ∈ Q rlast, V i a.1.1 ^ 2 = ∑ j ∈ P prev, V i j.1 ^ 2 := by
      dsimp [Q]
      rw [hr_eq]
      refine Finset.sum_bij (fun a _ ↦ a.1) (fun _ ha ↦ Finset.mem_subtype.mp ha)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, Finset.disjoint_left.mp (hP.pairwiseDisjoint hne_last) hj⟩,
          Finset.mem_subtype.mpr hj, rfl⟩)
        (fun _ _ ↦ rfl)
    dsimp [δ]
    rw [hsum_eq]
  let B₄Set : Set (↥d.N₂ → ℝ) :=
    {x'' : ↥d.N₂ → ℝ |
      |(∑ j : ↥d.N₂, x'' j * V i j.1) + (∑ j : ↥d.N₃, u₁ j * V i j.1) - μ i| ≤
        Real.sqrt n * δ}
  have hmeas_B₄ : MeasurableSet B₄Set :=
    ((measurable_dotProduct_N₂ V d i).add measurable_const |>.sub measurable_const).norm
      measurableSet_Iic
  let S_bad : Finset (↥d.N₂ → Bool) := Finset.univ.filter fun b₂ ↦ SignCube.vertex b₂ ∈ B₄Set
  let combineB : (αIdx → Bool) → (βIdx → Bool) → (↥d.N₂ → Bool) :=
    fun b_α b_β j ↦ match e₂ j with
      | Sum.inl a => b_α a
      | Sum.inr b => b_β b
  let splitB : (↥d.N₂ → Bool) ≃ ((αIdx → Bool) × (βIdx → Bool)) :=
    { toFun := fun b₂ ↦ (fun a ↦ b₂ (e₂.symm (Sum.inl a)), fun b ↦ b₂ (e₂.symm (Sum.inr b)))
      invFun := fun p ↦ combineB p.1 p.2
      left_inv := fun b₂ ↦ funext fun j ↦ by
        dsimp [combineB]
        cases h : e₂ j with
        | inl a =>
            have hj : e₂.symm (Sum.inl a) = j := e₂.symm_apply_eq.mpr h.symm
            simp [hj]
        | inr b =>
            have hj : e₂.symm (Sum.inr b) = j := e₂.symm_apply_eq.mpr h.symm
            simp [hj]
      right_inv := fun p ↦ Prod.ext
        (funext fun a ↦ by simp [combineB])
        (funext fun b ↦ by simp [combineB]) }
  let aShift : (βIdx → Bool) → ℝ := fun b_β ↦
    μ i - (∑ j : ↥d.N₃, u₁ j * V i j.1) - (∑ b : βIdx, SignCube.vertex b_β b * V i b.1.1)
  have hdot_split : ∀ (b_α : αIdx → Bool) (b_β : βIdx → Bool),
      (∑ j : ↥d.N₂, SignCube.vertex (combineB b_α b_β) j * V i j.1) +
        (∑ j : ↥d.N₃, u₁ j * V i j.1) - μ i =
      SignCube.vertex b_α ⬝ᵥ (fun a : αIdx ↦ V i a.1.1) - aShift b_β := by
    intro b_α b_β
    have hsum2 : ∑ j : ↥d.N₂, SignCube.vertex (combineB b_α b_β) j * V i j.1 =
        (∑ a : αIdx, SignCube.vertex b_α a * V i a.1.1) +
          (∑ b : βIdx, SignCube.vertex b_β b * V i b.1.1) := by
      rw [← Equiv.sum_comp e₂.symm, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h1 : SignCube.vertex (combineB b_α b_β) (e₂.symm (Sum.inl a)) =
            SignCube.vertex b_α a := by
          simp [SignCube.vertex_apply, combineB]
        have h2 : (e₂.symm (Sum.inl a)).1 = a.1.1 := rfl
        rw [h1, h2]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        have h1 : SignCube.vertex (combineB b_α b_β) (e₂.symm (Sum.inr b)) =
            SignCube.vertex b_β b := by
          simp [SignCube.vertex_apply, combineB]
        have h2 : (e₂.symm (Sum.inr b)).1 = b.1.1 := rfl
        rw [h1, h2]
    rw [hsum2, dotProduct]
    dsimp [aShift]
    ring
  let Slice : (βIdx → Bool) → Finset (αIdx → Bool) := fun b_β ↦
    Finset.univ.filter fun b_α ↦
      |SignCube.vertex b_α ⬝ᵥ (fun a : αIdx ↦ V i a.1.1) - aShift b_β| ≤ Real.sqrt n * δ
  have hslice_bound : ∀ b_β : βIdx → Bool,
      ((Slice b_β).card : ℝ) <
        (C₁ * Real.exp
          (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n))) *
          (2 : ℝ) ^ Fintype.card αIdx := by
    intro b_β
    let Eα : Set (αIdx → ℝ) :=
      {x_α : αIdx → ℝ |
        |x_α ⬝ᵥ (fun a : αIdx ↦ V i a.1.1) - aShift b_β| ≤ Real.sqrt n * δ}
    have hmeas_α : MeasurableSet Eα := by
      have hm : Measurable (fun x_α : αIdx → ℝ ↦ x_α ⬝ᵥ (fun a : αIdx ↦ V i a.1.1)) := by
        simp_rw [dotProduct]
        exact Finset.measurable_sum Finset.univ fun a _ ↦
          (measurable_pi_apply a).mul measurable_const
      exact (hm.sub measurable_const).norm measurableSet_Iic
    have hpre_α : SignCube.vertex ⁻¹' Eα = (Slice b_β : Set (αIdx → Bool)) := by
      ext b_α
      simp [Eα, Slice]
    have hprob_lt : ((Slice b_β).card : ℝ) / (2 : ℝ) ^ Fintype.card αIdx <
        C₁ * Real.exp
          (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n)) := by
      rw [← uniformBoolCubeMeasure_real_finset, ← hpre_α,
        ← uniformSignCubeMeasure_real_apply αIdx hmeas_α]
      change (uniformSignCubeMeasure αIdx).real
        {x | |x ⬝ᵥ (fun a : αIdx ↦ V i a.1.1) - aShift b_β| ≤ Real.sqrt n * δ} <
        C₁ * Real.exp (-(((S - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n))
      rw [← neg_div]
      exact hC₁ hα_scales hδ_pos (aShift b_β) hsqrt2
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card αIdx := by positivity
    exact (div_lt_iff₀ hpow_pos).mp hprob_lt
  have hcard_sum : (S_bad.card : ℝ) = ∑ b_β : βIdx → Bool, ((Slice b_β).card : ℝ) := by
    have hnat : S_bad.card = ∑ b_β : βIdx → Bool, (Slice b_β).card := by
      rw [Finset.card_filter, ← Equiv.sum_comp splitB.symm, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b_β _ ↦ ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun b_α _ ↦ ?_
      change (if SignCube.vertex (combineB b_α b_β) ∈ B₄Set then 1 else 0) =
        if |SignCube.vertex b_α ⬝ᵥ (fun a : αIdx ↦ V i a.1.1) - aShift b_β| ≤
            Real.sqrt n * δ then 1 else 0
      simp only [B₄Set, Set.mem_ofPred_eq, hdot_split]
    exact_mod_cast hnat
  have htot_lt : (S_bad.card : ℝ) <
      (C₁ * Real.exp
        (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n))) *
        (2 : ℝ) ^ Fintype.card ↥d.N₂ := by
    rw [hcard_sum]
    have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty :
      (Finset.univ : Finset (βIdx → Bool)).Nonempty) fun b_β _ ↦ hslice_bound b_β
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_lt
    have hcard_N₂ : Fintype.card ↥d.N₂ = Fintype.card αIdx + Fintype.card βIdx := by
      rw [Fintype.card_congr e₂, Fintype.card_sum]
    rw [hcard_N₂, pow_add]
    linarith [show (2 : ℝ) ^ Fintype.card βIdx *
        ((C₁ * Real.exp
          (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n))) *
          (2 : ℝ) ^ Fintype.card αIdx) =
        (C₁ * Real.exp
          (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n))) *
          ((2 : ℝ) ^ Fintype.card αIdx * (2 : ℝ) ^ Fintype.card βIdx) by ring]
  have hpre_bad : SignCube.vertex ⁻¹' B₄Set = (S_bad : Set (↥d.N₂ → Bool)) := by
    ext b₂
    simp [S_bad]
  refine ⟨δ, hδ_pos, hCS_bound, ?_⟩
  change (uniformSignCubeMeasure ↥d.N₂).real B₄Set < _
  rw [uniformSignCubeMeasure_real_apply ↥d.N₂ hmeas_B₄, hpre_bad,
    uniformBoolCubeMeasure_real_finset]
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ↥d.N₂)).mpr htot_lt

/-- There exists an explicit dimension threshold `N₀ ≥ 1000` such that for all `n ≥ N₀`,
`k ≤ n^{0.52} / 10`, every shift vector `μ : Fin k → ℝ`, every structured matrix decomposition
`d : MatrixDecomp V`, and every partial assignment `u₁ : ↥d.N₃ → ℝ`, there exists a sign
assignment `u₂ : ↥d.N₂ → ℝ` satisfying `SignCube.IsSignVec u₂` that simultaneously avoids every
hyperplane in `d.K₂` and strictly dominates `|∑ j : ↥d.N₁, x' j * V i j.1|` for every row
`i ∈ d.K₄` and every sign vector `x' : ↥d.N₁ → ℝ`. -/
theorem exists_phaseTwo_assignment :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧
      ∀ {n k : ℕ}, N₀ ≤ n →
        ∀ {V : Fin k → Fin n → ℝ} (μ : Fin k → ℝ) (d : MatrixDecomp V),
          (k : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100) / 10 →
          ∀ (u₁ : ↥d.N₃ → ℝ),
            ∃ u₂ : ↥d.N₂ → ℝ, SignCube.IsSignVec u₂ ∧
              (∀ i ∈ d.K₂,
                (∑ j : ↥d.N₂, u₂ j * V i j.1) +
                  (∑ j : ↥d.N₃, u₁ j * V i j.1) ≠ μ i) ∧
              (∀ i ∈ d.K₄, ∀ {x' : ↥d.N₁ → ℝ}, SignCube.IsSignVec x' →
                |∑ j : ↥d.N₁, x' j * V i j.1| <
                  |(∑ j : ↥d.N₂, u₂ j * V i j.1) +
                    (∑ j : ↥d.N₃, u₁ j * V i j.1) - μ i|) := by
  classical
  obtain ⟨C₁, hC₁_gt, hC₁⟩ := exists_antiConcentration_hasManyScales_signCube
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_phaseTwo_threshold hC₁_gt
  refine ⟨N₀, (le_max_left 1000 (2 ^ 1000)).trans hN₀_ge, fun {n k} hn {V} μ d hk u₁ ↦ ?_⟩
  have hn1000 : 1000 ≤ n := ((le_max_left 1000 (2 ^ 1000)).trans hN₀_ge).trans hn
  obtain ⟨hsqrt2, hS2, hasymp⟩ := hN₀ n hn
  let μ₂ : Measure (↥d.N₂ → ℝ) := uniformSignCubeMeasure ↥d.N₂
  let B₂ : Fin k → Set (↥d.N₂ → ℝ) := fun i ↦
    {x'' : ↥d.N₂ → ℝ |
      (∑ j : ↥d.N₂, x'' j * V i j.1) + (∑ j : ↥d.N₃, u₁ j * V i j.1) = μ i}
  let E₂ : Set (↥d.N₂ → ℝ) := ⋃ i ∈ d.K₂, B₂ i
  have hE₂_le : μ₂.real E₂ ≤ 1 / 2 := by
    refine (measureReal_biUnion_finset_le d.K₂ B₂).trans ?_
    calc
      ∑ i ∈ d.K₂, μ₂.real (B₂ i)
          ≤ ∑ _i ∈ d.K₂, (1 / (2 * (d.K₂.card : ℝ))) :=
            Finset.sum_le_sum fun i hi ↦ K₂_badEvent_measureReal_le μ d u₁ hi
      _ = (d.K₂.card : ℝ) * (1 / (2 * (d.K₂.card : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 2 := by
            by_cases hk₂0 : d.K₂.card = 0
            · simp [hk₂0]
            · have hk₂_ne : (d.K₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂0
              have heq : (d.K₂.card : ℝ) * (1 / (2 * (d.K₂.card : ℝ))) = 1 / 2 := by
                field_simp [hk₂_ne]
              linarith
  have hK₄_ex : ∀ i ∈ d.K₄,
      ∃ δ : ℝ, 0 < δ ∧
        (∀ {x' : ↥d.N₁ → ℝ}, SignCube.IsSignVec x' →
          |∑ j : ↥d.N₁, x' j * V i j.1| < Real.sqrt n * δ) ∧
        μ₂.real
          {x'' : ↥d.N₂ → ℝ |
            |(∑ j : ↥d.N₂, x'' j * V i j.1) + (∑ j : ↥d.N₃, u₁ j * V i j.1) - μ i| ≤
              Real.sqrt n * δ} <
          C₁ * Real.exp
            (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n)) :=
    fun i hi ↦ K₄_row_margin_and_measure_bound hC₁ hn1000 hS2 hsqrt2 μ d u₁ hi
  let δOf : ∀ i : Fin k, i ∈ d.K₄ → ℝ := fun i hi ↦ (hK₄_ex i hi).choose
  let B₄ : Fin k → Set (↥d.N₂ → ℝ) := fun i ↦
    if hi : i ∈ d.K₄ then
      {x'' : ↥d.N₂ → ℝ |
        |(∑ j : ↥d.N₂, x'' j * V i j.1) + (∑ j : ↥d.N₃, u₁ j * V i j.1) - μ i| ≤
          Real.sqrt n * δOf i hi}
    else ∅
  let E₄ : Set (↥d.N₂ → ℝ) := ⋃ i ∈ d.K₄, B₄ i
  have hE₄_lt : μ₂.real E₄ < 1 / 2 := by
    refine (measureReal_biUnion_finset_le d.K₄ B₄).trans_lt ?_
    by_cases hk₄0 : d.K₄ = ∅
    · simp [hk₄0]
    · have hk₄_ne : d.K₄.Nonempty := Finset.nonempty_iff_ne_empty.mpr hk₄0
      have hB₄_lt : ∀ i ∈ d.K₄, μ₂.real (B₄ i) <
          C₁ * Real.exp
            (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n)) := by
        intro i hi
        have hB₄_eq : B₄ i =
            {x'' : ↥d.N₂ → ℝ |
              |(∑ j : ↥d.N₂, x'' j * V i j.1) + (∑ j : ↥d.N₃, u₁ j * V i j.1) - μ i| ≤
                Real.sqrt n * δOf i hi} :=
          dite_eq_left hi
        rw [hB₄_eq]
        exact (hK₄_ex i hi).choose_spec.2.2
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hk₄_ne hB₄_lt
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
      have hk₄_le_k : (d.K₄.card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Finset.card_le_univ d.K₄).trans_eq (Fintype.card_fin k)
      have hexp_pos : 0 < C₁ * Real.exp
          (-(((scaleCount n - 1 : ℕ) : ℝ) / C₁) + C₁ * Real.log (Real.sqrt n)) := by
        have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁_gt
        positivity
      exact hsum_lt.trans_le
        ((mul_le_mul_of_nonneg_right (hk₄_le_k.trans hk) hexp_pos.le).trans hasymp.le)
  have hunion_lt : μ₂.real (E₂ ∪ E₄) < 1 := by
    have h1 := measureReal_union_le (μ := μ₂) E₂ E₄
    linarith
  have hmeas_E₂ : MeasurableSet E₂ :=
    Finset.measurableSet_biUnion d.K₂ fun i _ ↦
      ((measurable_dotProduct_N₂ V d i).add measurable_const) (measurableSet_singleton (μ i))
  have hmeas_E₄ : MeasurableSet E₄ :=
    Finset.measurableSet_biUnion d.K₄ fun i hi ↦ by
      dsimp only [B₄]
      split_ifs
      exact ((measurable_dotProduct_N₂ V d i).add measurable_const |>.sub measurable_const).norm
        measurableSet_Iic
  have hpre_lt : (uniformBoolCubeMeasure ↥d.N₂).real (SignCube.vertex ⁻¹' (E₂ ∪ E₄)) < 1 := by
    have hrew := uniformSignCubeMeasure_real_apply ↥d.N₂ (hmeas_E₂.union hmeas_E₄)
    change μ₂.real (E₂ ∪ E₄) = _ at hrew
    linarith
  have hex_good : ∃ b₂ : ↥d.N₂ → Bool, SignCube.vertex b₂ ∉ E₂ ∪ E₄ := by
    by_contra hall
    push Not at hall
    have huniv : SignCube.vertex ⁻¹' (E₂ ∪ E₄) = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv, probReal_univ] at hpre_lt
    exact lt_irrefl 1 hpre_lt
  obtain ⟨b₂, hb₂⟩ := hex_good
  refine ⟨SignCube.vertex b₂, SignCube.isSignVec_vertex b₂, fun i hi ↦ ?_,
    fun i hi {x'} hx' ↦ ?_⟩
  · intro heq
    exact hb₂ (Or.inl (Set.mem_biUnion hi heq))
  · have hnot_mem : SignCube.vertex b₂ ∉ B₄ i := fun hmem ↦
      hb₂ (Or.inr (Set.mem_biUnion hi hmem))
    dsimp only [B₄] at hnot_mem
    split_ifs at hnot_mem
    simp only [Set.mem_ofPred_eq, not_le] at hnot_mem
    exact ((hK₄_ex i hi).choose_spec.2.1 hx').trans hnot_mem

end PhaseTwo

end Papers.arxiv_2105_13615
