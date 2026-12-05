module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Espuny Díaz, "Hamiltonicity of graphs perturbed by a random geometric graph",
arXiv:2102.02321, https://arxiv.org/abs/2102.02321. Original paper copyright (c) 2021-2022
Alberto Espuny Díaz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_02321.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Concentration Bounds for Sparse and Unlinked Hypergrid Cells

Exact binomial distributions, finite-sample concentration bounds via McDiarmid / Azuma's
bounded-differences inequality, union bounds over vertex pairs, and asymptotic almost-sure
(`Filter.Tendsto`) concentration for sparse cells and `{u, v}`-unlinked cells in the
hypergrid tessellation of $[0, 1]^d$.

## Main declarations

- **Sparse cell probability and finite-sample concentration**:
  `hasLaw_card_cellVerts`, `measureReal_isSparseCell_eq`, `measureReal_isSparseCell_le`,
  `integral_sparseCellCount`, `integral_sparseCellCount_le`, `claim_fewsparse1_finite`.
- **Vacant cells, `{u, v}`-unlinked cells, and finite-sample concentration**:
  `unlinkedCellCount`, `unlinkedCellCount_def`, `unlinkedCellCount_eq_ncard`,
  `measurable_unlinkedCellCount`, `unlinkedCellCount_le_vacantCellCount_inter`,
  `unlinkedCellCount_le_vacantCellCount_sdiff`, `hasLaw_card_filter_mem_cellSet`,
  `measureReal_isVacantCell_eq`, `measureReal_isVacantCell_le`, `integral_vacantCellCount`,
  `integral_vacantCellCount_le`, `measureReal_vacantCellCount_ge_le`,
  `measureReal_unlinkedCellCount_ge_le`, `claim_fewsparse2_finite`.
- **Combined good embedding event and asymptotic concentration**:
  `IsGoodEmbedding`, `isGoodEmbedding_def`, `isGoodEmbedding_iff`, `measurableSet_isGoodEmbedding`,
  `ae_forall_mem_unitCube`, `measureReal_not_isGoodEmbedding_le`, `claim_fewsparse_finite`,
  `claim_fewsparse1`, `claim_fewsparse2`, `claim_fewsparse_uniform`, `claim_fewsparse`.

## Source correspondence

- `main.tex` (arXiv:2102.02321):
  - ``: `measureReal_isSparseCell_le`, `claim_fewsparse1_finite`,
    `claim_fewsparse1`.
  - ``: `measureReal_isVacantCell_le`,
    `measureReal_unlinkedCellCount_ge_le`, `claim_fewsparse2_finite`, `claim_fewsparse2`.
  - ``: `IsGoodEmbedding`, `measureReal_not_isGoodEmbedding_le`,
    `claim_fewsparse_finite`, `claim_fewsparse_uniform`, `claim_fewsparse`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02321

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory Topology

/-! ### 1. Sparse Cells and Finite-Sample Concentration -/

section SparseCells

private lemma unitInterval_cellProb_mem {d m : ℕ} (hm : 0 < m) : (1 / (m : ℝ)) ^ d ∈ I :=
  ⟨by positivity, pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hm)
    (by positivity))⟩

private lemma cellProb_eq_div {d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {K : ℝ} (hK : K = (n : ℝ) / ((m : ℝ) ^ d)) : (1 / (m : ℝ)) ^ d = K / (n : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hK, one_div, inv_pow]; field_simp [hn_pos.ne', (pow_pos hm_pos d).ne']

private lemma two_mul_add_one_le_factorial : ∀ R : ℕ, 6 ≤ R → 2 * (R + 1) ≤ R.factorial :=
  fun R hR ↦ Nat.le_induction (by norm_num) (fun k _ ih ↦ by rw [Nat.factorial_succ]; nlinarith)
    R hR

private lemma pow_div_factorial_mono_le {K : ℝ} (hK : 0 ≤ K) :
    ∀ {i k : ℕ}, ((i + k : ℕ) : ℝ) ≤ K →
      K ^ i / (i.factorial : ℝ) ≤ K ^ (i + k) / ((i + k).factorial : ℝ) := by
  intro i k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hle
    have hfac_pos : (0 : ℝ) < ((i + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hik1_pos : (0 : ℝ) < ((i + k + 1 : ℕ) : ℝ) := by positivity
    refine (ih (le_trans (by exact_mod_cast Nat.le_add_right (i + k) 1) hle)).trans ?_
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, pow_succ,
      div_le_div_iff₀ hfac_pos (mul_pos hik1_pos hfac_pos)]
    nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hle : ((i + k + 1 : ℕ) : ℝ) ≤ K)
      (pow_nonneg hK (i + k))]

private lemma measurable_card_filter_cellSet {d m n : ℕ} (S : Finset (Fin n))
    (c : Fin d → Fin m) [DecidablePred (· ∈ cellSet d m c)] :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      #{w ∈ S | X w ∈ cellSet d m c}) := by
  rw [show (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ #{w ∈ S | X w ∈ cellSet d m c}) =
      fun X ↦ ∑ w ∈ S, if X w ∈ cellSet d m c then (1 : ℕ) else 0 by
    funext X; rw [Finset.card_filter]]
  exact Finset.measurable_sum _ fun w _ ↦
    Measurable.ite ((measurableSet_cellSet d m c).preimage (measurable_pi_apply w))
      measurable_const measurable_const

private lemma measurableSet_isSparseCell (d m n : ℕ) (c : Fin d → Fin m) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | IsSparseCell d m n X c} := by
  classical
  rw [show {X : Fin n → EuclideanSpace ℝ (Fin d) | IsSparseCell d m n X c} =
      (fun X ↦ #{w ∈ Finset.univ | X w ∈ cellSet d m c}) ⁻¹' Set.Iic (2 * 3 ^ d) by
    ext X
    have hcard : (cellVerts d m n X c).card = #{w ∈ Finset.univ | X w ∈ cellSet d m c} :=
      congrArg Finset.card (Finset.ext fun w ↦ by simp [mem_cellVerts_iff])
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, isSparseCell_iff, hcard]]
  exact MeasurableSet.of_discrete.preimage (measurable_card_filter_cellSet Finset.univ c)

private lemma integral_finset_indicator_sum {d n : ℕ} {α : Type*} [Fintype α]
    {μ : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {P : α → (Fin n → EuclideanSpace ℝ (Fin d)) → Prop} [∀ a X, Decidable (P a X)]
    (hP : ∀ a, MeasurableSet {X | P a X}) {F : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : ∀ X, F X = ((Finset.univ.filter (fun a : α ↦ P a X)).card : ℝ)) :
    ∫ X, F X ∂μ = ∑ a : α, μ.real {X | P a X} := by
  rw [show F = fun X ↦ ∑ a : α, Set.indicator {Y | P a Y} (fun _ ↦ (1 : ℝ)) X by
    funext X; rw [hF X, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : P a X <;> simp [ha],
    integral_finsetSum _ fun a _ ↦ (integrable_const (1 : ℝ)).indicator (hP a)]
  exact Finset.sum_congr rfl fun a _ ↦ integral_indicator_one (hP a)

private lemma one_sub_pow_le_exp_neg {x : ℝ} (hx : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ Real.exp (-(k : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    rw [sub_eq_add_neg, add_comm]; exact Real.add_one_le_exp (-x)
  exact (pow_le_pow_left₀ (by linarith) h1 k).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)

private lemma measureReal_cellCount_azuma_le {d n : ℕ}
    {f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (hf : Measurable f)
    (hlip : IsCoordLipschitz 1 f) (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b)
    (hE : ∫ Y, f Y ∂rggSampleMeasure d n ≤ b * (n : ℝ)) :
    (rggSampleMeasure d n).real {X | 2 * b * (n : ℝ) ≤ f X} ≤
      Real.exp (-b ^ 2 * (n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : {X | 2 * b * (n : ℝ) ≤ f X} ⊆
      {X | (∫ Y, f Y ∂rggSampleMeasure d n) + b * (n : ℝ) ≤ f X} := fun X hX ↦ by
    simp only [Set.mem_ofPred_eq] at hX ⊢; linarith
  have hazuma := azuma_upper_tail_uniformSample (uniformCubeMeasure d) hf one_pos hlip
    (mul_nonneg hb hn_pos.le)
  rw [← rggSampleMeasure_def] at hazuma
  refine (measureReal_mono hsub).trans (hazuma.trans_eq ?_)
  congr 1; field_simp [hn_pos.ne']

/-- For any vertex subset `S : Finset (Fin n)` and fixed cell `c`, the number of vertices of `S`
landing in `c` under `rggSampleMeasure d n` has law `Bin(S.card, p)` with `p = (1 / m) ^ d`. -/
theorem hasLaw_card_filter_mem_cellSet {d m n : ℕ} (hm : 0 < m) (S : Finset (Fin n))
    (c : Fin d → Fin m) [DecidablePred (· ∈ cellSet d m c)]
    {p : I} (hp : (p : ℝ) = (1 / (m : ℝ)) ^ d) :
    HasLaw (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ #{w ∈ S | X w ∈ cellSet d m c})
      Bin(S.card, p) (rggSampleMeasure d n) := by
  let ι := {w : Fin n // w ∈ S}
  let e : ι ↪ Fin n := Function.Embedding.subtype (· ∈ S)
  have hmp : MeasurePreserving (fun (X : Fin n → EuclideanSpace ℝ (Fin d)) w ↦ X (e w))
      (rggSampleMeasure d n) (uniformSampleMeasure ι (uniformCubeMeasure d)) := by
    rw [rggSampleMeasure_def, uniformSampleMeasure_def, uniformSampleMeasure_def]
    exact TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ uniformCubeMeasure d) e
  have hlaw_sub := hasLaw_card_filter_mem_uniformSample (ι := ι) (uniformCubeMeasure d)
    (measurableSet_cellSet d m c)
  have hp_eq : (⟨(uniformCubeMeasure d).real (cellSet d m c),
      measureReal_nonneg, measureReal_le_one⟩ : I) = p := by
    apply Subtype.ext; change (uniformCubeMeasure d).real (cellSet d m c) = (p : ℝ)
    rw [uniformCubeMeasure_real_cellSet d m hm c, hp]
  rw [hp_eq, Fintype.card_coe S] at hlaw_sub
  have hfun : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ #{w ∈ S | X w ∈ cellSet d m c}) =
      (fun Y : ι → EuclideanSpace ℝ (Fin d) ↦ #{w : ι | Y w ∈ cellSet d m c}) ∘
        fun X w ↦ X (e w) := by
    funext X; refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ hab ↦ congrArg Subtype.val hab)
      (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
  rw [hfun]; exact hlaw_sub.comp hmp.hasLaw

/-- Under `rggSampleMeasure d n`, the number of vertices falling in a fixed cell `c` has the
binomial distribution `Bin(n, p)` with `p = (1 / m) ^ d`. -/
theorem hasLaw_card_cellVerts {d m n : ℕ} (hm : 0 < m) (c : Fin d → Fin m)
    {p : I} (hp : (p : ℝ) = (1 / (m : ℝ)) ^ d) :
    HasLaw (fun X ↦ (cellVerts d m n X c).card) Bin(n, p) (rggSampleMeasure d n) := by
  classical
  rw [show (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (cellVerts d m n X c).card) =
      fun X ↦ #{v ∈ Finset.univ | X v ∈ cellSet d m c} by
    funext X; exact congrArg Finset.card (Finset.ext fun v ↦ by simp [mem_cellVerts_iff])]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    hasLaw_card_filter_mem_cellSet (n := n) hm Finset.univ c hp

/-- Exact probability that a fixed cell `c` is sparse with respect to `n` uniform random points
in `[0, 1]^d`. -/
theorem measureReal_isSparseCell_eq {d m n : ℕ} (hm : 0 < m) (c : Fin d → Fin m) :
    (rggSampleMeasure d n).real {X | IsSparseCell d m n X c} =
      ∑ i ∈ Finset.range (2 * 3 ^ d + 1),
        (n.choose i : ℝ) * ((1 / (m : ℝ)) ^ d) ^ i * (1 - (1 / (m : ℝ)) ^ d) ^ (n - i) := by
  classical
  let p : I := ⟨(1 / (m : ℝ)) ^ d, unitInterval_cellProb_mem hm⟩
  have hlaw := hasLaw_card_filter_mem_cellSet (n := n) hm Finset.univ c (p := p) rfl
  rw [show {X : Fin n → EuclideanSpace ℝ (Fin d) | IsSparseCell d m n X c} =
      (fun X ↦ #{w ∈ Finset.univ | X w ∈ cellSet d m c}) ⁻¹' Set.Iic (2 * 3 ^ d) by
    ext X
    have hcard : (cellVerts d m n X c).card = #{w ∈ Finset.univ | X w ∈ cellSet d m c} :=
      congrArg Finset.card (Finset.ext fun w ↦ by simp [mem_cellVerts_iff])
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, isSparseCell_iff, hcard],
    ← map_measureReal_apply (measurable_card_filter_cellSet Finset.univ c)
      MeasurableSet.of_discrete, hlaw.map_eq,
    show Set.Iic (2 * 3 ^ d) = ⋃ i ∈ Finset.range (2 * 3 ^ d + 1), ({i} : Set ℕ) by
      ext k; simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_range]
      exact ⟨fun hk ↦ ⟨k, by omega, rfl⟩, fun ⟨i, hi, hik⟩ ↦ by omega⟩,
    measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  simp only [Finset.card_univ, Fintype.card_fin]
  exact Finset.sum_congr rfl fun i _ ↦ binomial_real_singleton n i p

/-- Single-cell sparse probability upper bound: when `d ≥ 1`, `K = n / m ^ d ≥ 2 * 3 ^ d`, and
`2 * (2 * 3 ^ d) * K ≤ n`, every cell is sparse with probability at most
`K ^ (2 * 3 ^ d) * Real.exp (-K)`. -/
theorem measureReal_isSparseCell_le {d m n : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {K : ℝ} (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hKR : (2 * 3 ^ d : ℝ) ≤ K) (hRn : 2 * (2 * 3 ^ d : ℝ) * K ≤ (n : ℝ))
    (c : Fin d → Fin m) :
    (rggSampleMeasure d n).real {X | IsSparseCell d m n X c} ≤
      K ^ (2 * 3 ^ d) * Real.exp (-K) := by
  let R : ℕ := 2 * 3 ^ d
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR6 : 6 ≤ R := by
    have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd; dsimp only [R]; omega
  have hKR' : (R : ℝ) ≤ K := by dsimp only [R]; push_cast; exact hKR
  have hRn' : 2 * (R : ℝ) * K ≤ (n : ℝ) := by dsimp only [R]; push_cast; exact hRn
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hKR'
  have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hRK_le : (R : ℝ) * (K / (n : ℝ)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hn_pos]; linarith
  have hKn_le : K / (n : ℝ) ≤ 1 / 2 := by nlinarith [div_nonneg hK_pos.le hn_pos.le]
  have h1p_nn : 0 ≤ 1 - K / (n : ℝ) := by linarith
  have h1p_le1 : 1 - K / (n : ℝ) ≤ 1 := by
    have : 0 ≤ K / (n : ℝ) := div_nonneg hK_pos.le hn_pos.le; linarith
  have hRn_nat : R ≤ n := by
    have : (6 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR6
    exact_mod_cast (by nlinarith : (R : ℝ) ≤ (n : ℝ))
  have hpow_n : (1 - K / (n : ℝ)) ^ n ≤ Real.exp (-K) :=
    (one_sub_pow_le_exp_neg (by linarith) n).trans_eq (by congr 1; field_simp [hn_pos.ne'])
  have hpow_R : (1 / 2 : ℝ) ≤ (1 - K / (n : ℝ)) ^ R := by
    have hbern := one_add_mul_le_pow (by linarith : -2 ≤ -(K / (n : ℝ))) R
    rw [show 1 + -(K / (n : ℝ)) = 1 - K / (n : ℝ) by ring] at hbern; linarith
  have hpow_nR : (1 - K / (n : ℝ)) ^ (n - R) ≤ 2 * Real.exp (-K) := by
    have := (mul_le_mul_of_nonneg_left hpow_R (pow_nonneg h1p_nn _)).trans
      ((by rw [← pow_add, Nat.sub_add_cancel hRn_nat] :
        (1 - K / (n : ℝ)) ^ (n - R) * (1 - K / (n : ℝ)) ^ R =
          (1 - K / (n : ℝ)) ^ n).symm ▸ hpow_n)
    linarith
  rw [measureReal_isSparseCell_eq hm c, cellProb_eq_div hm hn hK]
  have hterm : ∀ i ∈ Finset.range (R + 1),
      (n.choose i : ℝ) * (K / (n : ℝ)) ^ i * (1 - K / (n : ℝ)) ^ (n - i) ≤
        (K ^ R / (R.factorial : ℝ)) * (2 * Real.exp (-K)) := fun i hi ↦ by
    have hi_le : i ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi_le
    have hch : (n.choose i : ℝ) * (K / (n : ℝ)) ^ i ≤ K ^ R / (R.factorial : ℝ) := calc
      (n.choose i : ℝ) * (K / (n : ℝ)) ^ i
        ≤ ((n : ℝ) ^ i / (i.factorial : ℝ)) * (K / (n : ℝ)) ^ i :=
          mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div i n)
            (pow_nonneg (div_nonneg hK_pos.le hn_pos.le) i)
      _ = K ^ i / (i.factorial : ℝ) := by rw [div_pow]; field_simp [(pow_pos hn_pos i).ne']
      _ ≤ K ^ (i + k) / ((i + k).factorial : ℝ) := pow_div_factorial_mono_le hK_pos.le (hk ▸ hKR')
      _ = K ^ R / (R.factorial : ℝ) := by rw [hk]
    exact mul_le_mul hch
      ((pow_le_pow_of_le_one h1p_nn h1p_le1 (Nat.sub_le_sub_left hi_le n)).trans hpow_nR)
      (pow_nonneg h1p_nn _) (div_nonneg (pow_nonneg hK_pos.le _) (Nat.cast_nonneg _))
  calc ∑ i ∈ Finset.range (R + 1),
        (n.choose i : ℝ) * (K / (n : ℝ)) ^ i * (1 - K / (n : ℝ)) ^ (n - i)
      ≤ ∑ _i ∈ Finset.range (R + 1), (K ^ R / (R.factorial : ℝ)) * (2 * Real.exp (-K)) :=
        Finset.sum_le_sum hterm
    _ ≤ 1 * (K ^ R * Real.exp (-K)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show ((R + 1 : ℕ) : ℝ) * (K ^ R / (R.factorial : ℝ) * (2 * Real.exp (-K))) =
            (2 * ((R + 1 : ℕ) : ℝ) / (R.factorial : ℝ)) * (K ^ R * Real.exp (-K)) by ring]
        exact mul_le_mul_of_nonneg_right ((div_le_one (Nat.cast_pos.mpr
          (Nat.factorial_pos R))).mpr (by exact_mod_cast two_mul_add_one_le_factorial R hR6))
          (mul_nonneg (pow_nonneg hK_pos.le _) (Real.exp_nonneg _))
    _ = K ^ R * Real.exp (-K) := one_mul _

/-- Exact expectation of `sparseCellCount d m n` under `rggSampleMeasure d n`. -/
theorem integral_sparseCellCount (d m n : ℕ) :
    ∫ X, sparseCellCount d m n X ∂rggSampleMeasure d n =
      ∑ c : Fin d → Fin m, (rggSampleMeasure d n).real {X | IsSparseCell d m n X c} := by
  classical
  exact integral_finset_indicator_sum (measurableSet_isSparseCell d m n)
    (fun X ↦ sparseCellCount_def d m n X)

/-- Upper bound on the expectation of `sparseCellCount d m n` when `K = n / m ^ d ≥ 2 * 3 ^ d`
and `2 * (2 * 3 ^ d) * K ≤ n`. -/
theorem integral_sparseCellCount_le {d m n : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {K : ℝ} (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hKR : (2 * 3 ^ d : ℝ) ≤ K) (hRn : 2 * (2 * 3 ^ d : ℝ) * K ≤ (n : ℝ)) :
    ∫ X, sparseCellCount d m n X ∂rggSampleMeasure d n ≤
      K ^ (2 * 3 ^ d - 1) * Real.exp (-K) * (n : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hKR
  have h1R : 1 ≤ 2 * 3 ^ d := by have : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by decide); omega
  rw [integral_sparseCellCount]
  refine (Finset.sum_le_sum fun c _ ↦ measureReal_isSparseCell_le hd hm hn hK hKR hRn c).trans_eq
    ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    nsmul_eq_mul]
  rw [show (m : ℝ) ^ d = (n : ℝ) / K by rw [hK]; field_simp [(pow_pos hm_pos d).ne',
    hn_pos.ne']]
  conv_lhs => rw [← Nat.sub_add_cancel h1R, pow_succ']
  field_simp [hK_pos.ne']

/-- **Sparse-cell concentration (finite-sample form)**: exponential upper tail bound on
`sparseCellCount d m n` via McDiarmid / Azuma's inequality. -/
theorem claim_fewsparse1_finite {d m n : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {K : ℝ} (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hKR : (2 * 3 ^ d : ℝ) ≤ K) (hRn : 2 * (2 * 3 ^ d : ℝ) * K ≤ (n : ℝ))
    (hK_exp : 2 * K ^ (2 * 3 ^ d - 1) * Real.exp (-K) ≤ Real.exp (-K / 2)) :
    (rggSampleMeasure d n).real {X | Real.exp (-K / 2) * (n : ℝ) ≤ sparseCellCount d m n X} ≤
      Real.exp (-Real.exp (-K) * (n : ℝ) / 8) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htail := measureReal_cellCount_azuma_le (measurable_sparseCellCount d m n)
    (isCoordLipschitz_sparseCellCount d m n) hn (b := Real.exp (-K / 2) / 2) (by positivity)
    ((integral_sparseCellCount_le hd hm hn hK hKR hRn).trans
      (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le))
  rw [show {X | Real.exp (-K / 2) * (n : ℝ) ≤ sparseCellCount d m n X} =
      {X | 2 * (Real.exp (-K / 2) / 2) * (n : ℝ) ≤ sparseCellCount d m n X} by
    ext X; simp only [Set.mem_ofPred_eq]; ring_nf]
  refine htail.trans_eq ?_; congr 1
  rw [div_pow, show Real.exp (-K / 2) ^ 2 = Real.exp (-K) by
    rw [sq, ← Real.exp_add]; congr 1; ring]; ring

end SparseCells

/-! ### 2. Vacant Cells, `{u, v}`-Unlinked Cells, and Finite-Sample Concentration -/

section UnlinkedCells

/-- The real-valued number of cells in `Fin d → Fin m` that are not `{u, v}`-linked in `H`
with respect to vertex positions `X`. -/
def unlinkedCellCount {n : ℕ} (H : _root_.SimpleGraph (Fin n)) (d m : ℕ) (u v : Fin n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun c : Fin d → Fin m ↦ ¬ IsLinkedCell H X u v c)).card : ℝ)

/-- Definitional unfolding of `unlinkedCellCount` for any decidability instance on
`fun c ↦ ¬ IsLinkedCell H X u v c`. -/
theorem unlinkedCellCount_def {n : ℕ} (H : _root_.SimpleGraph (Fin n)) (d m : ℕ)
    (u v : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin d))
    [DecidablePred fun c : Fin d → Fin m ↦ ¬ IsLinkedCell H X u v c] :
    unlinkedCellCount H d m u v X =
      ((Finset.univ.filter (fun c : Fin d → Fin m ↦ ¬ IsLinkedCell H X u v c)).card : ℝ) := by
  rw [unlinkedCellCount]; exact Nat.cast_inj.mpr (congrArg Finset.card (by ext c; simp))

/-- Equivalence between `unlinkedCellCount H d m u v X` and the `Set.ncard` of `{u, v}`-unlinked
cells. -/
theorem unlinkedCellCount_eq_ncard {n : ℕ} (H : _root_.SimpleGraph (Fin n)) (d m : ℕ)
    (u v : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (Set.ncard {c : Fin d → Fin m | ¬ IsLinkedCell H X u v c} : ℝ) =
      unlinkedCellCount H d m u v X := by
  classical
  rw [unlinkedCellCount_def, ← Set.ncard_coe_finset]
  congr 2; ext c; simp

private lemma measurableSet_isLinkedCell {n : ℕ} (H : _root_.SimpleGraph (Fin n)) (d m : ℕ)
    (u v : Fin n) (c : Fin d → Fin m) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | IsLinkedCell H X u v c} := by
  classical
  have heq : {X : Fin n → EuclideanSpace ℝ (Fin d) | IsLinkedCell H X u v c} =
      ⋃ x : Fin n, ⋃ y : Fin n,
        if x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ H.Adj u x ∧ H.Adj v y then
          ((fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ X x) ⁻¹' cellSet d m c) ∩
            ((fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ X y) ⁻¹' cellSet d m c)
        else ∅ := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, isLinkedCell_iff]
    constructor
    · rintro ⟨x, y, hxy, hxu, hxv, hyu, hyv, hxc, hyc, hux, hvy⟩
      exact ⟨x, y, by simp [hxy, hxu, hxv, hyu, hyv, hux, hvy, hxc, hyc]⟩
    · rintro ⟨x, y, h⟩; split_ifs at h with hc
      · exact ⟨x, y, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, h.1, h.2,
          hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
      · exact h.elim
  rw [heq]; refine MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun y ↦ ?_; split_ifs
  · exact ((measurableSet_cellSet d m c).preimage (measurable_pi_apply x)).inter
      ((measurableSet_cellSet d m c).preimage (measurable_pi_apply y))
  · exact MeasurableSet.empty

/-- `unlinkedCellCount H d m u v` is Borel measurable on `Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_unlinkedCellCount {n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (d m : ℕ) (u v : Fin n) : Measurable (unlinkedCellCount H d m u v) := by
  classical
  have hsum : unlinkedCellCount H d m u v = fun X ↦ ∑ c : Fin d → Fin m,
      if ¬ IsLinkedCell H X u v c then (1 : ℝ) else 0 := by
    funext X; rw [unlinkedCellCount_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
  rw [hsum]; exact Finset.measurable_sum _ fun c _ ↦
    Measurable.ite (measurableSet_isLinkedCell H d m u v c).compl measurable_const measurable_const

/-- Every `{u, v}`-unlinked cell is `(N_H(u) ∩ N_H(v))`-vacant, so `unlinkedCellCount` is
bounded above by `vacantCellCount d m n (H.neighborFinset u ∩ H.neighborFinset v)`. -/
theorem unlinkedCellCount_le_vacantCellCount_inter {n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (d m : ℕ) (u v : Fin n) [Fintype (H.neighborSet u)] [Fintype (H.neighborSet v)]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    unlinkedCellCount H d m u v X ≤
      vacantCellCount d m n (H.neighborFinset u ∩ H.neighborFinset v) X := by
  classical
  rw [unlinkedCellCount_def, vacantCellCount_def]
  exact_mod_cast Finset.card_le_card fun c hc ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact isVacantCell_inter_of_not_isLinkedCell H X c hc

/-- Every `{u, v}`-unlinked cell is vacant for at least one of the exclusive neighbor sets
`N_H(u) \ (N_H(v) ∪ {v})` or `N_H(v) \ (N_H(u) ∪ {u})`. -/
theorem unlinkedCellCount_le_vacantCellCount_sdiff {n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (d m : ℕ) (u v : Fin n) [Fintype (H.neighborSet u)] [Fintype (H.neighborSet v)]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    unlinkedCellCount H d m u v X ≤
      vacantCellCount d m n ((H.neighborFinset u) \ (H.neighborFinset v ∪ {v})) X +
        vacantCellCount d m n ((H.neighborFinset v) \ (H.neighborFinset u ∪ {u})) X := by
  classical
  rw [unlinkedCellCount_def, vacantCellCount_def, vacantCellCount_def]; norm_cast
  refine (Finset.card_le_card (t := Finset.univ.filter (fun c : Fin d → Fin m ↦
      IsVacantCell (H.neighborFinset u \ (H.neighborFinset v ∪ {v})) X c) ∪
      Finset.univ.filter (fun c : Fin d → Fin m ↦
      IsVacantCell (H.neighborFinset v \ (H.neighborFinset u ∪ {u})) X c)) fun c hc ↦ ?_).trans
    (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hc ⊢
  exact isVacantCell_sdiff_of_not_isLinkedCell H X c hc

/-- Exact probability that a fixed cell `c` is `S`-vacant under `rggSampleMeasure d n`. -/
theorem measureReal_isVacantCell_eq {d m n : ℕ} (hm : 0 < m) (S : Finset (Fin n))
    (c : Fin d → Fin m) :
    (rggSampleMeasure d n).real {X | IsVacantCell S X c} =
      (1 - (1 / (m : ℝ)) ^ d) ^ S.card +
        (S.card : ℝ) * (1 / (m : ℝ)) ^ d * (1 - (1 / (m : ℝ)) ^ d) ^ (S.card - 1) := by
  classical
  let p : I := ⟨(1 / (m : ℝ)) ^ d, unitInterval_cellProb_mem hm⟩
  have hlaw := hasLaw_card_filter_mem_cellSet (n := n) hm S c (p := p) rfl
  have heq : {X : Fin n → EuclideanSpace ℝ (Fin d) | IsVacantCell S X c} =
      (fun X ↦ #{w ∈ S | X w ∈ cellSet d m c}) ⁻¹' Set.Iic 1 := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic,
      isVacantCell_iff_card_le_one]
  have hIic : Set.Iic (1 : ℕ) = ({0} : Set ℕ) ∪ {1} := by
    ext k; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]; omega
  rw [heq, ← map_measureReal_apply (measurable_card_filter_cellSet S c) MeasurableSet.of_discrete,
    hlaw.map_eq, hIic, measureReal_union (Set.disjoint_singleton.mpr (by decide))
      (measurableSet_singleton 1), binomial_real_zero, binomial_real_singleton]
  simp [p, Nat.choose_one_right]

private lemma three_mul_exp_three_halves_le_one : 3 * Real.exp (-(3 / 2 : ℝ)) ≤ 1 := by
  have hexp2 : (49 / 16 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
    have h1 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
    calc (49 / 16 : ℝ) = (7 / 4 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp (3 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = Real.exp (3 / 2 : ℝ) := by rw [sq, ← Real.exp_add]; norm_num
  have hinv : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  linarith

/-- Single-cell `S`-vacant probability upper bound: when `1 ≤ K`, `2 * K ≤ n`, `8 ≤ α * K`,
and `α * n / 2 - 1 ≤ S.card`, every cell is `S`-vacant with probability at most
`K * Real.exp (-α * K / 4)`. -/
theorem measureReal_isVacantCell_le {d m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α K : ℝ} (hα : 0 < α) (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hK1 : 1 ≤ K) (hKn : 2 * K ≤ (n : ℝ)) (hαK : 8 ≤ α * K)
    {S : Finset (Fin n)} (hS : α * (n : ℝ) / 2 - 1 ≤ (S.card : ℝ))
    (c : Fin d → Fin m) :
    (rggSampleMeasure d n).real {X | IsVacantCell S X c} ≤ K * Real.exp (-α * K / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK1
  have hp_le : K / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
  have hp_nn : 0 ≤ K / (n : ℝ) := div_nonneg hK_pos.le hn_pos.le
  have h1p_ge : 1 / 2 ≤ 1 - K / (n : ℝ) := by linarith
  have h1p_nn : 0 ≤ 1 - K / (n : ℝ) := by linarith
  have hS_pos : 1 ≤ S.card := by
    have : 16 ≤ α * (n : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (S.card : ℝ))
  have hpow_pred : (1 - K / (n : ℝ)) ^ (S.card - 1) ≤ 2 * (1 - K / (n : ℝ)) ^ S.card := by
    have := (mul_le_mul_of_nonneg_left h1p_ge (pow_nonneg h1p_nn _)).trans_eq
      (by rw [← pow_succ, Nat.sub_add_cancel hS_pos])
    linarith
  have hpow_exp := one_sub_pow_le_exp_neg (by linarith : K / (n : ℝ) ≤ 1) S.card
  have hSp_ge : α * K / 2 - 1 / 2 ≤ (S.card : ℝ) * (K / (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hS hp_nn
    rw [show (α * (n : ℝ) / 2 - 1) * (K / (n : ℝ)) = α * K / 2 - K / (n : ℝ) by
      field_simp [hn_pos.ne']] at hmul; linarith
  have hSp_le_K : (S.card : ℝ) * (K / (n : ℝ)) ≤ K := by
    have hSn : (S.card : ℝ) ≤ (n : ℝ) := by
      simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ S)
    exact (mul_le_mul_of_nonneg_right hSn hp_nn).trans_eq (by field_simp [hn_pos.ne'])
  have hexp_bound : Real.exp (-(S.card : ℝ) * (K / (n : ℝ))) ≤
      Real.exp (1 / 2 - α * K / 4) * Real.exp (-α * K / 4) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h3exp : 3 * Real.exp (1 / 2 - α * K / 4) ≤ 1 := by
    have := Real.exp_le_exp.mpr (by linarith : 1 / 2 - α * K / 4 ≤ -(3 / 2 : ℝ))
    linarith [three_mul_exp_three_halves_le_one]
  rw [measureReal_isVacantCell_eq hm S c, cellProb_eq_div hm hn hK]
  calc (1 - K / (n : ℝ)) ^ S.card +
        (S.card : ℝ) * (K / (n : ℝ)) * (1 - K / (n : ℝ)) ^ (S.card - 1)
      ≤ (1 + 2 * ((S.card : ℝ) * (K / (n : ℝ)))) * (1 - K / (n : ℝ)) ^ S.card := by
        have : (S.card : ℝ) * (K / (n : ℝ)) * (1 - K / (n : ℝ)) ^ (S.card - 1) ≤
            (S.card : ℝ) * (K / (n : ℝ)) * (2 * (1 - K / (n : ℝ)) ^ S.card) := by gcongr
        linarith
    _ ≤ (3 * Real.exp (1 / 2 - α * K / 4)) * (K * Real.exp (-α * K / 4)) := by
        have := mul_le_mul (by linarith : 1 + 2 * ((S.card : ℝ) * (K / (n : ℝ))) ≤ 3 * K)
          (hpow_exp.trans hexp_bound) (pow_nonneg h1p_nn _) (by positivity)
        linarith
    _ ≤ K * Real.exp (-α * K / 4) := (mul_le_mul_of_nonneg_right h3exp
        (mul_nonneg hK_pos.le (Real.exp_nonneg _))).trans_eq (one_mul _)

private lemma measurableSet_isVacantCell (d m n : ℕ) (S : Finset (Fin n)) (c : Fin d → Fin m) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | IsVacantCell S X c} := by
  classical
  rw [show {X : Fin n → EuclideanSpace ℝ (Fin d) | IsVacantCell S X c} =
      (fun X ↦ #{w ∈ S | X w ∈ cellSet d m c}) ⁻¹' Set.Iic 1 by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic,
      isVacantCell_iff_card_le_one]]
  exact MeasurableSet.of_discrete.preimage (measurable_card_filter_cellSet S c)

/-- Exact expectation of `vacantCellCount d m n S` under `rggSampleMeasure d n`. -/
theorem integral_vacantCellCount (d m n : ℕ) (S : Finset (Fin n)) :
    ∫ X, vacantCellCount d m n S X ∂rggSampleMeasure d n =
      ∑ c : Fin d → Fin m, (rggSampleMeasure d n).real {X | IsVacantCell S X c} := by
  classical
  exact integral_finset_indicator_sum (measurableSet_isVacantCell d m n S)
    (fun X ↦ vacantCellCount_def d m n S X)

/-- Upper bound on the expectation of `vacantCellCount d m n S`. -/
theorem integral_vacantCellCount_le {d m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α K : ℝ} (hα : 0 < α) (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hK1 : 1 ≤ K) (hKn : 2 * K ≤ (n : ℝ)) (hαK : 8 ≤ α * K)
    {S : Finset (Fin n)} (hS : α * (n : ℝ) / 2 - 1 ≤ (S.card : ℝ)) :
    ∫ X, vacantCellCount d m n S X ∂rggSampleMeasure d n ≤ Real.exp (-α * K / 4) * (n : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [integral_vacantCellCount]
  refine (Finset.sum_le_sum fun c _ ↦
    measureReal_isVacantCell_le hm hn hα hK hK1 hKn hαK hS c).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    nsmul_eq_mul]
  rw [hK]; field_simp [(pow_pos hm_pos d).ne']

/-- Exponential upper tail bound on `vacantCellCount d m n S` via McDiarmid / Azuma's
inequality. -/
theorem measureReal_vacantCellCount_ge_le {d m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α K : ℝ} (hα : 0 < α) (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hK1 : 1 ≤ K) (hKn : 2 * K ≤ (n : ℝ)) (hαK : 8 ≤ α * K)
    {S : Finset (Fin n)} (hS : α * (n : ℝ) / 2 - 1 ≤ (S.card : ℝ)) :
    (rggSampleMeasure d n).real
        {X | 2 * Real.exp (-α * K / 4) * (n : ℝ) ≤ vacantCellCount d m n S X} ≤
      Real.exp (-Real.exp (-α * K / 2) * (n : ℝ) / 2) := by
  have htail := measureReal_cellCount_azuma_le (measurable_vacantCellCount d m n S)
    (isCoordLipschitz_vacantCellCount d m n S) hn (Real.exp_nonneg _)
    (integral_vacantCellCount_le hm hn hα hK hK1 hKn hαK hS)
  refine htail.trans_eq ?_; congr 1
  rw [show Real.exp (-α * K / 4) ^ 2 = Real.exp (-α * K / 2) by
    rw [sq, ← Real.exp_add]; congr 1; ring]

private lemma card_sdiff_neighborFinset_ge {n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (a b : Fin n) [Fintype (H.neighborSet a)] [Fintype (H.neighborSet b)]
    {α : ℝ} (ha : α * (n : ℝ) ≤ (H.degree a : ℝ))
    (hN : ((H.neighborFinset a ∩ H.neighborFinset b).card : ℝ) < α * (n : ℝ) / 2) :
    α * (n : ℝ) / 2 - 1 ≤ ((H.neighborFinset a \ (H.neighborFinset b ∪ {b})).card : ℝ) := by
  let N := H.neighborFinset a ∩ H.neighborFinset b
  let S := H.neighborFinset a \ (H.neighborFinset b ∪ {b})
  have hsub : H.neighborFinset a ⊆ S ∪ (N ∪ {b}) := fun w hw ↦ by
    rw [Finset.mem_union]
    by_cases hwb : w ∈ H.neighborFinset b ∪ {b}
    · right; rw [Finset.mem_union] at hwb ⊢
      exact hwb.elim (fun h ↦ Or.inl (Finset.mem_inter.mpr ⟨hw, h⟩)) Or.inr
    · left; exact Finset.mem_sdiff.mpr ⟨hw, hwb⟩
  have hle_real : (H.degree a : ℝ) ≤ (S.card : ℝ) + ((N.card : ℝ) + 1) := by
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans_eq (by simp)) _))
  linarith

/-- Exponential upper tail bound on the number of `{u, v}`-unlinked cells for a fixed vertex
pair `(u, v)` whose `H`-degrees are at least `α * n`. -/
theorem measureReal_unlinkedCellCount_ge_le {d m n : ℕ}
    (H : _root_.SimpleGraph (Fin n)) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α K : ℝ} (hα : 0 < α) (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hK1 : 1 ≤ K) (hKn : 2 * K ≤ (n : ℝ)) (hαK : 8 ≤ α * K)
    {u v : Fin n} [Fintype (H.neighborSet u)] [Fintype (H.neighborSet v)]
    (hu : α * (n : ℝ) ≤ (H.degree u : ℝ)) (hv : α * (n : ℝ) ≤ (H.degree v : ℝ)) :
    (rggSampleMeasure d n).real
        {X | 4 * Real.exp (-α * K / 4) * (n : ℝ) ≤ unlinkedCellCount H d m u v X} ≤
      2 * Real.exp (-Real.exp (-α * K / 2) * (n : ℝ) / 2) := by
  let N := H.neighborFinset u ∩ H.neighborFinset v
  by_cases hN : α * (n : ℝ) / 2 ≤ (N.card : ℝ)
  · have hsub : {X | 4 * Real.exp (-α * K / 4) * (n : ℝ) ≤ unlinkedCellCount H d m u v X} ⊆
        {X | 2 * Real.exp (-α * K / 4) * (n : ℝ) ≤ vacantCellCount d m n N X} := fun X hX ↦ by
      simp only [Set.mem_ofPred_eq] at hX ⊢
      have := unlinkedCellCount_le_vacantCellCount_inter H d m u v X
      linarith [(by positivity : 0 ≤ Real.exp (-α * K / 4) * (n : ℝ))]
    exact (measureReal_mono hsub).trans ((measureReal_vacantCellCount_ge_le hm hn hα hK hK1 hKn hαK
      (by linarith : α * (n : ℝ) / 2 - 1 ≤ (N.card : ℝ))).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num)))
  · have hN_lt : ((H.neighborFinset u ∩ H.neighborFinset v).card : ℝ) < α * (n : ℝ) / 2 :=
      lt_of_not_ge hN
    let S := (H.neighborFinset u) \ (H.neighborFinset v ∪ {v})
    let T := (H.neighborFinset v) \ (H.neighborFinset u ∪ {u})
    have hsub : {X | 4 * Real.exp (-α * K / 4) * (n : ℝ) ≤ unlinkedCellCount H d m u v X} ⊆
        {X | 2 * Real.exp (-α * K / 4) * (n : ℝ) ≤ vacantCellCount d m n S X} ∪
          {X | 2 * Real.exp (-α * K / 4) * (n : ℝ) ≤ vacantCellCount d m n T X} := fun X hX ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hX ⊢; by_contra hnot
      rw [not_or, not_le, not_le] at hnot
      linarith [unlinkedCellCount_le_vacantCellCount_sdiff H d m u v X]
    have hvacS := measureReal_vacantCellCount_ge_le hm hn hα hK hK1 hKn hαK
      (card_sdiff_neighborFinset_ge H u v hu hN_lt)
    have hvacT := measureReal_vacantCellCount_ge_le hm hn hα hK hK1 hKn hαK
      (card_sdiff_neighborFinset_ge H v u hv (by rwa [Finset.inter_comm] at hN_lt))
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- **Unlinked-cell concentration (finite-sample form)**: union bound over all `n ^ 2` pairs
`(u, v)` bounding the probability that some pair has at least `4 * Real.exp (-α * K / 4) * n`
`{u, v}`-unlinked cells. -/
theorem claim_fewsparse2_finite {d m n : ℕ}
    (H : _root_.SimpleGraph (Fin n)) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α K : ℝ} (hα : 0 < α) (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hK1 : 1 ≤ K) (hKn : 2 * K ≤ (n : ℝ)) (hαK : 8 ≤ α * K)
    [∀ v, Fintype (H.neighborSet v)]
    (hdeg : ∀ v : Fin n, α * (n : ℝ) ≤ (H.degree v : ℝ)) :
    (rggSampleMeasure d n).real
        {X | ∃ u v : Fin n, 4 * Real.exp (-α * K / 4) * (n : ℝ) ≤ unlinkedCellCount H d m u v X} ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-Real.exp (-α * K / 2) * (n : ℝ) / 2) := by
  rw [show {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ u v : Fin n,
      4 * Real.exp (-α * K / 4) * (n : ℝ) ≤ unlinkedCellCount H d m u v X} =
      ⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
        {X | 4 * Real.exp (-α * K / 4) * (n : ℝ) ≤ unlinkedCellCount H d m p.1 p.2 X} by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      Prod.exists]]
  calc (rggSampleMeasure d n).real
        (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
          {X | 4 * Real.exp (-α * K / 4) * (n : ℝ) ≤ unlinkedCellCount H d m p.1 p.2 X})
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (rggSampleMeasure d n).real
            {X | 4 * Real.exp (-α * K / 4) * (n : ℝ) ≤ unlinkedCellCount H d m p.1 p.2 X} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)),
          2 * Real.exp (-Real.exp (-α * K / 2) * (n : ℝ) / 2) := Finset.sum_le_sum fun p _ ↦
        measureReal_unlinkedCellCount_ge_le H hm hn hα hK hK1 hKn hαK (hdeg p.1) (hdeg p.2)
    _ = 2 * (n : ℝ) ^ 2 * Real.exp (-Real.exp (-α * K / 2) * (n : ℝ) / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring

end UnlinkedCells

/-! ### 3. Combined Good Embedding Event and Asymptotic Concentration -/

section CombinedAndAsymptotic

/-- The "good embedding" event for `H` on `Fin n` in the `d`-dimensional `m × ⋯ × m` hypergrid:
every point lies in `[0, 1]^d`, the number of sparse cells is at most `exp (-K / 2) * n`, and
for every pair `u, v` the number of `{u, v}`-unlinked cells is at most `4 * exp (-α * K / 4) * n`,
where `K = n / m ^ d`. -/
def IsGoodEmbedding {n : ℕ} (H : _root_.SimpleGraph (Fin n)) (d m : ℕ) (α : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ v : Fin n, X v ∈ unitCube d) ∧
    sparseCellCount d m n X ≤ Real.exp (-((n : ℝ) / ((m : ℝ) ^ d)) / 2) * (n : ℝ) ∧
    ∀ u v : Fin n, unlinkedCellCount H d m u v X ≤
      4 * Real.exp (-α * ((n : ℝ) / ((m : ℝ) ^ d)) / 4) * (n : ℝ)

/-- Definitional unfolding of `IsGoodEmbedding`. -/
theorem isGoodEmbedding_def {n : ℕ} (H : _root_.SimpleGraph (Fin n)) (d m : ℕ) (α : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsGoodEmbedding H d m α X = ((∀ v : Fin n, X v ∈ unitCube d) ∧
      sparseCellCount d m n X ≤ Real.exp (-((n : ℝ) / ((m : ℝ) ^ d)) / 2) * (n : ℝ) ∧
      ∀ u v : Fin n, unlinkedCellCount H d m u v X ≤
        4 * Real.exp (-α * ((n : ℝ) / ((m : ℝ) ^ d)) / 4) * (n : ℝ)) := by rfl

/-- Unfolding equivalence for `IsGoodEmbedding`. -/
@[simp, grind =]
theorem isGoodEmbedding_iff {n : ℕ} (H : _root_.SimpleGraph (Fin n)) (d m : ℕ) (α : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsGoodEmbedding H d m α X ↔ (∀ v : Fin n, X v ∈ unitCube d) ∧
      sparseCellCount d m n X ≤ Real.exp (-((n : ℝ) / ((m : ℝ) ^ d)) / 2) * (n : ℝ) ∧
      ∀ u v : Fin n, unlinkedCellCount H d m u v X ≤
        4 * Real.exp (-α * ((n : ℝ) / ((m : ℝ) ^ d)) / 4) * (n : ℝ) := by rfl

/-- The good-embedding event `{X | IsGoodEmbedding H d m α X}` is Borel measurable. -/
theorem measurableSet_isGoodEmbedding {n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (d m : ℕ) (α : ℝ) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | IsGoodEmbedding H d m α X} := by
  rw [show {X : Fin n → EuclideanSpace ℝ (Fin d) | IsGoodEmbedding H d m α X} =
      (⋂ v : Fin n, (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ X v) ⁻¹' unitCube d) ∩
        ({X | sparseCellCount d m n X ≤ Real.exp (-((n : ℝ) / ((m : ℝ) ^ d)) / 2) * (n : ℝ)} ∩
          ⋂ u : Fin n, ⋂ v : Fin n, {X | unlinkedCellCount H d m u v X ≤
            4 * Real.exp (-α * ((n : ℝ) / ((m : ℝ) ^ d)) / 4) * (n : ℝ)}) by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      isGoodEmbedding_iff]]
  exact (MeasurableSet.iInter fun v ↦
    (measurableSet_unitCube d).preimage (measurable_pi_apply v)).inter
    ((measurableSet_le (measurable_sparseCellCount d m n) measurable_const).inter
      (MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
        measurableSet_le (measurable_unlinkedCellCount H d m u v) measurable_const))

/-- Almost every sample `X` under `rggSampleMeasure d n` maps every vertex into `unitCube d`. -/
theorem ae_forall_mem_unitCube (d n : ℕ) :
    ∀ᵐ X ∂rggSampleMeasure d n, ∀ v : Fin n, X v ∈ unitCube d := by
  rw [ae_all_iff]; intro v; rw [rggSampleMeasure_def]
  exact (measurePreserving_eval_uniformSampleMeasure (uniformCubeMeasure d) v
    ).quasiMeasurePreserving.ae (uniformCubeMeasure_ae_mem_unitCube d)

/-- Finite-sample failure probability bound for `IsGoodEmbedding H d m α`. -/
theorem measureReal_not_isGoodEmbedding_le {d m n : ℕ}
    (H : _root_.SimpleGraph (Fin n)) (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α K : ℝ} (hα : 0 < α) (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hKR : (2 * 3 ^ d : ℝ) ≤ K) (hαK : 8 ≤ α * K)
    (hRn : 2 * (2 * 3 ^ d : ℝ) * K ≤ (n : ℝ))
    (hK_exp : 2 * K ^ (2 * 3 ^ d - 1) * Real.exp (-K) ≤ Real.exp (-K / 2))
    [∀ v, Fintype (H.neighborSet v)]
    (hdeg : ∀ v : Fin n, α * (n : ℝ) ≤ (H.degree v : ℝ)) :
    (rggSampleMeasure d n).real {X | ¬ IsGoodEmbedding H d m α X} ≤
      Real.exp (-Real.exp (-K) * (n : ℝ) / 8) +
        2 * (n : ℝ) ^ 2 * Real.exp (-Real.exp (-α * K / 2) * (n : ℝ) / 2) := by
  have hR6 : (6 : ℝ) ≤ (2 * 3 ^ d : ℝ) := by
    have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd
    exact_mod_cast (by omega : 6 ≤ 2 * 3 ^ d)
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) | ¬ IsGoodEmbedding H d m α X} ⊆
      {X | ¬ ∀ v : Fin n, X v ∈ unitCube d} ∪
        ({X | Real.exp (-K / 2) * (n : ℝ) ≤ sparseCellCount d m n X} ∪
          {X | ∃ u v : Fin n,
            4 * Real.exp (-α * K / 4) * (n : ℝ) ≤ unlinkedCellCount H d m u v X}) := fun X hX ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, isGoodEmbedding_iff, ← hK] at hX ⊢; push Not at hX
    by_cases hcube : ∀ v : Fin n, X v ∈ unitCube d
    · right; by_cases hsp : sparseCellCount d m n X ≤ Real.exp (-K / 2) * (n : ℝ)
      · right; obtain ⟨u, v, huv⟩ := hX hcube hsp; exact ⟨u, v, huv.le⟩
      · left; exact (not_le.mp hsp).le
    · left; exact hcube
  have hcube0 : (rggSampleMeasure d n).real {X | ¬ ∀ v : Fin n, X v ∈ unitCube d} = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_forall_mem_unitCube d n), ENNReal.toReal_zero]
  have h1 := claim_fewsparse1_finite hd hm hn hK hKR hRn hK_exp
  have h2 := claim_fewsparse2_finite H hm hn hα hK (by linarith) (by nlinarith) hαK hdeg
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add le_rfl (measureReal_union_le _ _)).trans (by linarith)))

/-- **Combined sparse- and unlinked-cell concentration (finite-sample form)**: probability lower
bound for `IsGoodEmbedding H d m α`. -/
theorem claim_fewsparse_finite {d m n : ℕ}
    (H : _root_.SimpleGraph (Fin n)) (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α K : ℝ} (hα : 0 < α) (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hKR : (2 * 3 ^ d : ℝ) ≤ K) (hαK : 8 ≤ α * K)
    (hRn : 2 * (2 * 3 ^ d : ℝ) * K ≤ (n : ℝ))
    (hK_exp : 2 * K ^ (2 * 3 ^ d - 1) * Real.exp (-K) ≤ Real.exp (-K / 2))
    [∀ v, Fintype (H.neighborSet v)]
    (hdeg : ∀ v : Fin n, α * (n : ℝ) ≤ (H.degree v : ℝ)) :
    1 - (Real.exp (-Real.exp (-K) * (n : ℝ) / 8) +
      2 * (n : ℝ) ^ 2 * Real.exp (-Real.exp (-α * K / 2) * (n : ℝ) / 2)) ≤
      (rggSampleMeasure d n).real {X | IsGoodEmbedding H d m α X} := by
  have hcompl := probReal_compl_eq_one_sub (μ := rggSampleMeasure d n)
    (measurableSet_isGoodEmbedding H d m α)
  have hle := measureReal_not_isGoodEmbedding_le H hd hm hn hα hK hKR hαK hRn hK_exp hdeg
  change (rggSampleMeasure d n).real {X | ¬ IsGoodEmbedding H d m α X} =
    1 - (rggSampleMeasure d n).real {X | IsGoodEmbedding H d m α X} at hcompl
  linarith

private lemma exp_poly_threshold {R : ℕ} (hR : 1 ≤ R) {K : ℝ}
    (hK : 2 * (2 ^ R * (R.factorial : ℝ)) ≤ K) :
    2 * K ^ (R - 1) * Real.exp (-K) ≤ Real.exp (-K / 2) := by
  have h2R_pos : (0 : ℝ) < 2 ^ R * (R.factorial : ℝ) := by positivity
  have hK_nn : 0 ≤ K := le_trans (by positivity) hK
  have hKR : K ^ R = K * K ^ (R - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hR, pow_succ']
  have hstep : 2 * K ^ (R - 1) ≤ Real.exp (K / 2) := calc
    2 * K ^ (R - 1) ≤ (K / (2 ^ R * (R.factorial : ℝ))) * K ^ (R - 1) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ h2R_pos).mpr hK) (pow_nonneg hK_nn _)
    _ = (K / 2) ^ R / (R.factorial : ℝ) := by rw [div_pow, hKR]; ring
    _ ≤ Real.exp (K / 2) := Real.pow_div_factorial_le_exp (K / 2) (by positivity) R
  exact (mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

private lemma grid_params_of_large_n {d n : ℕ} (hd : 1 ≤ d) {C K₀ : ℝ}
    (hK₀ : 0 < K₀) (hC : C = (3 * Real.sqrt d) ^ d * K₀) (hn : C ≤ (n : ℝ)) :
    let r : ℝ := (C / (n : ℝ)) ^ (1 / (d : ℝ))
    let m : ℕ := Nat.ceil (2 * Real.sqrt d / r)
    1 ≤ n ∧ 1 ≤ m ∧ 2 * Real.sqrt d / (m : ℝ) ≤ r ∧
      K₀ ≤ (n : ℝ) / ((m : ℝ) ^ d) ∧ (n : ℝ) / ((m : ℝ) ^ d) ≤ (3 / 2 : ℝ) ^ d * K₀ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqd_ge1 : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hC_pos : 0 < C := by rw [hC]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hC_pos hn
  have hn_nat : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hn_pos; exact lt_irrefl 0 hn_pos
  have hr_pos : 0 < (C / (n : ℝ)) ^ (1 / (d : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos hC_pos hn_pos) _
  have hinv_r : 2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)) =
      2 * Real.sqrt d * ((n : ℝ) / C) ^ (1 / (d : ℝ)) := by
    have hprod : (C / (n : ℝ)) ^ (1 / (d : ℝ)) * ((n : ℝ) / C) ^ (1 / (d : ℝ)) = 1 := by
      rw [← Real.mul_rpow (div_nonneg hC_pos.le hn_pos.le) (div_nonneg hn_pos.le hC_pos.le),
        show (C / (n : ℝ)) * ((n : ℝ) / C) = 1 by field_simp [hC_pos.ne', hn_pos.ne'],
        Real.one_rpow]
    rw [div_eq_mul_inv]; congr 1; exact (eq_inv_of_mul_eq_one_right hprod).symm
  have hrpow_ge1 : 1 ≤ ((n : ℝ) / C) ^ (1 / (d : ℝ)) :=
    Real.one_le_rpow ((one_le_div hC_pos).mpr hn) (by positivity)
  have hx_ge2 : 2 ≤ 2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)) := by rw [hinv_r]; nlinarith
  let m : ℕ := Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))
  have hm_ge1 : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hm_ge_x : 2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le_r : 2 * Real.sqrt d / (m : ℝ) ≤ (C / (n : ℝ)) ^ (1 / (d : ℝ)) :=
    (div_le_iff₀ hm_pos).mpr ((by field_simp [hr_pos.ne'] : 2 * Real.sqrt d =
      (C / (n : ℝ)) ^ (1 / (d : ℝ)) * (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left hm_ge_x hr_pos.le))
  have hpow_d : (((n : ℝ) / C) ^ (1 / (d : ℝ))) ^ d = (n : ℝ) / C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; simp [hd_pos.ne']
  have hm_lt : (m : ℝ) ≤ 3 * Real.sqrt d * ((n : ℝ) / C) ^ (1 / (d : ℝ)) := by
    have hceil : (m : ℝ) < 2 * Real.sqrt d * ((n : ℝ) / C) ^ (1 / (d : ℝ)) + 1 := by
      dsimp only [m]; rw [← hinv_r]; exact Nat.ceil_lt_add_one (by linarith)
    have : 1 ≤ Real.sqrt d * ((n : ℝ) / C) ^ (1 / (d : ℝ)) := by nlinarith
    linarith
  have h3sq_pos : (0 : ℝ) < (3 * Real.sqrt d) ^ d := by positivity
  have hm_pow_le : (m : ℝ) ^ d ≤ (n : ℝ) / K₀ := (pow_le_pow_left₀ hm_pos.le hm_lt d).trans_eq
    (by rw [mul_pow (3 * Real.sqrt d), hpow_d, hC]; field_simp [hK₀.ne', h3sq_pos.ne'])
  have hK_lo : K₀ ≤ (n : ℝ) / ((m : ℝ) ^ d) := (le_div_iff₀ (pow_pos hm_pos d)).mpr
    ((mul_le_mul_of_nonneg_left hm_pow_le hK₀.le).trans_eq (by field_simp [hK₀.ne']))
  have hm_pow_ge : (2 * Real.sqrt d) ^ d * ((n : ℝ) / C) ≤ (m : ℝ) ^ d := by
    rw [hinv_r] at hm_ge_x
    exact (by rw [mul_pow (2 * Real.sqrt d), hpow_d] : (2 * Real.sqrt d) ^ d * ((n : ℝ) / C) =
      (2 * Real.sqrt d * ((n : ℝ) / C) ^ (1 / (d : ℝ))) ^ d).trans_le
      (pow_le_pow_left₀ (by positivity) hm_ge_x d)
  have hK_hi : (n : ℝ) / ((m : ℝ) ^ d) ≤ (3 / 2 : ℝ) ^ d * K₀ := by
    have hmul : (3 / 2 : ℝ) ^ d * (2 * Real.sqrt d) ^ d = (3 * Real.sqrt d) ^ d := by
      rw [← mul_pow]; congr 1; ring
    rw [div_le_iff₀ (pow_pos hm_pos d)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm_pow_ge (by positivity))
    rw [hC, show ((3 / 2 : ℝ) ^ d * K₀) * ((2 * Real.sqrt d) ^ d * ((n : ℝ) /
        ((3 * Real.sqrt d) ^ d * K₀))) = ((3 / 2 : ℝ) ^ d * (2 * Real.sqrt d) ^ d) * K₀ *
        ((n : ℝ) / ((3 * Real.sqrt d) ^ d * K₀)) by ring, hmul]
    field_simp [hK₀.ne', h3sq_pos.ne']
  exact ⟨hn_nat, hm_ge1, hm_le_r, hK_lo, hK_hi⟩

private lemma tendsto_exp_neg_const_mul_nat {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) Filter.atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((show (fun n : ℕ ↦ -c * (n : ℝ)) = Neg.neg ∘
    (fun n : ℕ ↦ c * (n : ℝ)) by funext n; simp) ▸ Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))

private lemma tendsto_nat_sq_mul_exp_neg_const_mul {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ))) Filter.atTop (𝓝 0) := by
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ (c ^ 2)⁻¹ * ((c * (n : ℝ)) ^ 2 * Real.exp (-(c * (n : ℝ)))))
      Filter.atTop (𝓝 ((c ^ 2)⁻¹ * 0)) := tendsto_const_nhds.mul
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))
  rw [mul_zero] at hmul; refine hmul.congr fun n ↦ ?_
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos hc 2).ne', one_mul]; ring_nf

private lemma tendsto_measureReal_one_of_bad_le {d : ℕ} {ε : ℕ → ℝ}
    (hε0 : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {E G : ∀ n : ℕ, Set (Fin n → EuclideanSpace ℝ (Fin d))}
    (hG : ∀ n, MeasurableSet (G n)) (hsub : ∀ᶠ n in Filter.atTop, G n ⊆ E n)
    (hbad : ∀ᶠ n in Filter.atTop, (rggSampleMeasure d n).real (G n)ᶜ ≤ ε n) :
    Filter.Tendsto (fun n : ℕ ↦ (rggSampleMeasure d n).real (E n)) Filter.atTop (𝓝 1) := by
  have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 - ε n) Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hε0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hsub, hbad] with n hsn hbn
  have := probReal_compl_eq_one_sub (μ := rggSampleMeasure d n) (hG n)
  exact (by linarith : 1 - ε n ≤ (rggSampleMeasure d n).real (G n)).trans (measureReal_mono hsn)

/-- **Combined sparse- and unlinked-cell concentration (uniform finite-threshold form)**: for
every `d ≥ 1` and `α > 0`, there exist a constant `C > 0` and an error sequence `ε n → 0`
(independent of `H`) bounding the probability that `IsGoodEmbedding H d m α` fails when
`m = ⌈2 √d / (C / n)^{1/d}⌉`. Moreover, for every `n ≥ 1`, `2 √d / m ≤ (C / n)^{1/d}`. -/
theorem claim_fewsparse_uniform {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧
      (∀ n : ℕ, 1 ≤ n → 2 * Real.sqrt d /
        ((Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ))) : ℕ) : ℝ) ≤
        (C / (n : ℝ)) ^ (1 / (d : ℝ))) ∧
      (∀ n : ℕ, ∀ (H : _root_.SimpleGraph (Fin n)) [∀ v, Fintype (H.neighborSet v)],
        (∀ v : Fin n, α * (n : ℝ) ≤ (H.degree v : ℝ)) →
        (rggSampleMeasure d n).real {X | ¬ IsGoodEmbedding H d
          (Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))) α X} ≤ ε n) := by
  let R : ℕ := 2 * 3 ^ d
  let K₀ : ℝ := max (max (R : ℝ) (8 / α)) (2 * (2 ^ R * (R.factorial : ℝ)))
  have hK₀_pos : 0 < K₀ :=
    lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))
  let C : ℝ := (3 * Real.sqrt d) ^ d * K₀
  have hsqd_ge1 : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hC_pos : 0 < C := by positivity
  let K₁ : ℝ := (3 / 2 : ℝ) ^ d * K₀; let N₀ : ℕ := Nat.ceil (max C (2 * (R : ℝ) * K₁))
  let c₁ : ℝ := Real.exp (-K₁) / 8; let c₂ : ℝ := Real.exp (-α * K₁ / 2) / 2
  let ε : ℕ → ℝ := fun n ↦
    if n < N₀ then 1 else Real.exp (-c₁ * (n : ℝ)) + 2 * (n : ℝ) ^ 2 * Real.exp (-c₂ * (n : ℝ))
  refine ⟨C, hC_pos, ε, ?_, ?_, ?_⟩
  · have ht : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-c₁ * (n : ℝ)) +
        (2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-c₂ * (n : ℝ)))) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_exp_neg_const_mul_nat (by positivity : 0 < c₁)).add
          (tendsto_const_nhds.mul (tendsto_nat_sq_mul_exp_neg_const_mul (by positivity : 0 < c₂)))
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hnot : ¬ n < N₀ := not_lt.mpr hn; simp only [ε, hnot, ↓reduceIte]; ring
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hr_pos : 0 < (C / (n : ℝ)) ^ (1 / (d : ℝ)) :=
      Real.rpow_pos_of_pos (div_pos hC_pos hn_pos) _
    have hm_pos : (0 : ℝ) < ((Nat.ceil (2 * Real.sqrt d /
        (C / (n : ℝ)) ^ (1 / (d : ℝ))) : ℕ) : ℝ) := by
      have : 0 < Real.sqrt d := lt_of_lt_of_le one_pos hsqd_ge1
      exact_mod_cast Nat.ceil_pos.mpr (by positivity)
    exact (div_le_iff₀ hm_pos).mpr ((by field_simp [hr_pos.ne'] : 2 * Real.sqrt d =
      (C / (n : ℝ)) ^ (1 / (d : ℝ)) * (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hr_pos.le))
  · intro n H _ hdeg
    by_cases hn_lt : n < N₀
    · simp only [ε, hn_lt, ↓reduceIte]; exact measureReal_le_one
    · have hn_ge : N₀ ≤ n := not_lt.mp hn_lt
      have hn_real : max C (2 * (R : ℝ) * K₁) ≤ (n : ℝ) := by
        dsimp only [N₀] at hn_ge; exact (Nat.le_ceil _).trans (by exact_mod_cast hn_ge)
      obtain ⟨hn1, hm1, _, hK_lo, hK_hi⟩ :=
        grid_params_of_large_n hd hK₀_pos rfl ((le_max_left _ _).trans hn_real)
      let m : ℕ := Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))
      let K : ℝ := (n : ℝ) / ((m : ℝ) ^ d)
      have hKR : (2 * 3 ^ d : ℝ) ≤ K :=
        (by dsimp only [R]; push_cast; rfl : (2 * 3 ^ d : ℝ) = (R : ℝ)).trans_le
          ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hK_lo)
      have hαK : 8 ≤ α * K := (div_le_iff₀' hα).mp
        ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hK_lo)
      have hRn : 2 * (2 * 3 ^ d : ℝ) * K ≤ (n : ℝ) :=
        ((by dsimp only [R]; push_cast; rfl : 2 * (2 * 3 ^ d : ℝ) * K = 2 * (R : ℝ) * K).trans_le
          (by gcongr)).trans ((le_max_right _ _).trans hn_real)
      have hR1 : 1 ≤ R := by
        have : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by decide); dsimp only [R]; omega
      have hmain := measureReal_not_isGoodEmbedding_le H hd hm1 hn1 hα rfl hKR hαK hRn
        (exp_poly_threshold hR1 ((le_max_right _ _).trans hK_lo)) hdeg
      have hexp1 : Real.exp (-Real.exp (-K) * (n : ℝ) / 8) ≤ Real.exp (-c₁ * (n : ℝ)) := by
        have := Real.exp_le_exp.mpr (by linarith : -K₁ ≤ -K)
        exact Real.exp_le_exp.mpr (by dsimp only [c₁]; nlinarith)
      have hexp2 : 2 * (n : ℝ) ^ 2 * Real.exp (-Real.exp (-α * K / 2) * (n : ℝ) / 2) ≤
          2 * (n : ℝ) ^ 2 * Real.exp (-c₂ * (n : ℝ)) := by
        have := Real.exp_le_exp.mpr (by nlinarith : -α * K₁ / 2 ≤ -α * K / 2)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [c₂]; nlinarith))
          (by positivity)
      simp only [ε, hn_lt, ↓reduceIte]; exact hmain.trans (add_le_add hexp1 hexp2)

/-- **Sparse-cell concentration (asymptotic a.a.s. form)**: for every `d ≥ 1`, there exists
`C > 0` such that, setting `m(n) = ⌈2 √d / (C / n)^{1/d}⌉` and `K(n) = n / m(n)^d`, the number
of sparse cells is at most `Real.exp (-K(n) / 2) * n` asymptotically almost surely as `n → ∞`. -/
theorem claim_fewsparse1 {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, Filter.Tendsto (fun n : ℕ ↦
      let m := Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))
      (rggSampleMeasure d n).real
        {X | sparseCellCount d m n X ≤ Real.exp (-((n : ℝ) / ((m : ℝ) ^ d)) / 2) * (n : ℝ)})
      Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC, ε, hε0, _, hbad⟩ := claim_fewsparse_uniform hd (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨C, hC, tendsto_measureReal_one_of_bad_le hε0
    (fun n ↦ measurableSet_isGoodEmbedding (⊤ : _root_.SimpleGraph (Fin n)) d _ (1 / 2))
    (Filter.Eventually.of_forall fun n X hX ↦
      ((isGoodEmbedding_iff (⊤ : _root_.SimpleGraph (Fin n)) d _ (1 / 2) X).mp hX).2.1) ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  refine hbad n (⊤ : _root_.SimpleGraph (Fin n)) fun v ↦ ?_
  rw [_root_.SimpleGraph.complete_graph_degree (V := Fin n) v, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- **Unlinked-cell concentration (asymptotic a.a.s. form)**: for every `d ≥ 1` and `α > 0`,
there exists `C > 0` such that for any graph sequence `H n` eventually having minimum degree at
least `α n`, setting `m(n) = ⌈2 √d / (C / n)^{1/d}⌉` and `K(n) = n / m(n)^d`, asymptotically
almost surely every pair `(u, v)` has at most `4 * Real.exp (-α * K(n) / 4) * n`
`{u, v}`-unlinked cells. -/
theorem claim_fewsparse2 {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (H : ∀ n : ℕ, _root_.SimpleGraph (Fin n)) [∀ n v, Fintype ((H n).neighborSet v)],
      (∀ᶠ n in Filter.atTop, ∀ v : Fin n, α * (n : ℝ) ≤ ((H n).degree v : ℝ)) →
      Filter.Tendsto (fun n : ℕ ↦
        let m := Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))
        (rggSampleMeasure d n).real {X | ∀ u v : Fin n, unlinkedCellCount (H n) d m u v X ≤
          4 * Real.exp (-α * ((n : ℝ) / ((m : ℝ) ^ d)) / 4) * (n : ℝ)}) Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC, ε, hε0, _, hbad⟩ := claim_fewsparse_uniform hd hα
  refine ⟨C, hC, fun H _ hdeg ↦ tendsto_measureReal_one_of_bad_le hε0
    (fun n ↦ measurableSet_isGoodEmbedding (H n) d _ α) (Filter.Eventually.of_forall
      fun n X hX ↦ ((isGoodEmbedding_iff (H n) d _ α X).mp hX).2.2) ?_⟩
  filter_upwards [hdeg] with n hn; exact hbad n (H n) hn

/-- **Combined sparse- and unlinked-cell concentration (asymptotic a.a.s. form)**: for every
`d ≥ 1` and `α > 0`, there exists `C > 0` such that for any graph sequence `H n` eventually
having minimum degree at least `α n`, setting `m(n) = ⌈2 √d / (C / n)^{1/d}⌉`,
`IsGoodEmbedding (H n) d m α` holds asymptotically almost surely as `n → ∞`. -/
theorem claim_fewsparse {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (H : ∀ n : ℕ, _root_.SimpleGraph (Fin n)) [∀ n v, Fintype ((H n).neighborSet v)],
      (∀ᶠ n in Filter.atTop, ∀ v : Fin n, α * (n : ℝ) ≤ ((H n).degree v : ℝ)) →
      Filter.Tendsto (fun n : ℕ ↦
        let m := Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))
        (rggSampleMeasure d n).real {X | IsGoodEmbedding (H n) d m α X})
        Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC, ε, hε0, _, hbad⟩ := claim_fewsparse_uniform hd hα
  refine ⟨C, hC, fun H _ hdeg ↦ tendsto_measureReal_one_of_bad_le hε0
    (fun n ↦ measurableSet_isGoodEmbedding (H n) d _ α)
    (Filter.Eventually.of_forall fun _ _ h ↦ h) ?_⟩
  filter_upwards [hdeg] with n hn; exact hbad n (H n) hn

end CombinedAndAsymptotic

end Papers.arxiv_2102_02321
