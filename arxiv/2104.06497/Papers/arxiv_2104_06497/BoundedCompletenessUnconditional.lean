module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2104_06497.BoundedCompleteness
public import Papers.arxiv_2104_06497.EmbeddingModuli

/-!
# Quantitative `c₀`-Embedding Bounds for Unconditional Bases (Theorem 4.7)

This module formalizes Theorem 4.7 (`\label{4.7}`) in Section 4 of Chen, Kania, and Ruan,
*Quantifying shrinking and boundedly complete bases* (`arXiv:2104.06497v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Lower bound (`α_{c₀}(X) / K_u ≤ bc₁(b)`)**:
  `div_unconditionalConstant_mul_isoEmbedMeasure_c0_le_bcModulus1`.
* **Upper bound (`bc₁(b) ≤ K_u^3 · α_{c₀}(X)`)**:
  `bcModulus1_le_unconditionalConstant_pow_three_mul_isoEmbedMeasure_c0`.
* **Combined bounds**:
  `isoEmbedMeasure_c0_bcModulus1_bounds`.

## Main declarations

* `Papers.«arxiv-2104.06497».div_unconditionalConstant_mul_isoEmbedMeasure_c0_le_bcModulus1`
* `Papers.«arxiv-2104.06497».bcModulus1_le_unconditionalConstant_pow_three_mul_isoEmbedMeasure_c0`
* `Papers.«arxiv-2104.06497».isoEmbedMeasure_c0_bcModulus1_bounds`

## Source correspondence

* `arXiv:2104.06497v1`, Section 4, Theorem 4.7 (`\label{4.7}`):
  `div_unconditionalConstant_mul_isoEmbedMeasure_c0_le_bcModulus1`,
  `bcModulus1_le_unconditionalConstant_pow_three_mul_isoEmbedMeasure_c0`,
  `isoEmbedMeasure_c0_bcModulus1_bounds`.
-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

/-! ### Theorem 4.7: Quantitative `c₀`-Embedding Bounds for Unconditional Bases -/

private lemma finset_sup_nnnorm_coe_le {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ((s.sup fun i ↦ ‖f i‖₊ : NNReal) : ℝ) ≤ C := by
  let M : NNReal := ⟨C, hC⟩
  change ((s.sup fun i ↦ ‖f i‖₊ : NNReal) : ℝ) ≤ (M : ℝ)
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i hi ↦ NNReal.coe_le_coe.mp (hf i hi))

private lemma sum_range_two_pow_add_two_inv_le_one (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := by
  have hsum : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  calc ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2)
      = (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ N) := by rw [hsum]
    _ ≤ (1 / 2 : ℝ) * 1 := by
        have hpow : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
        linarith
    _ ≤ 1 := by norm_num

private lemma exists_seq_block_approx_of_op_bounds {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (b : UnconditionalSchauderBasis ℕ ℝ X)
    (T : C₀(ℕ, ℝ) →L[ℝ] X) (hT1 : ‖T‖ ≤ 1)
    {c δ : ℝ} (hT_low : ∀ z : C₀(ℕ, ℝ), c * ‖z‖ ≤ ‖T z‖) (hδ0 : 0 < δ) :
    ∃ (r q : ℕ → ℕ), StrictMono r ∧ q 0 = 0 ∧ StrictMono q ∧
      (∀ k, c - δ ≤
        ‖b.toSchauderBasis.proj (q (k + 1)) (T (ZeroAtInftyContinuousMap.single (r k) 1)) -
          b.toSchauderBasis.proj (q k) (T (ZeroAtInftyContinuousMap.single (r k) 1))‖) ∧
      (∀ N, ‖∑ k ∈ Finset.range N,
        (b.toSchauderBasis.proj (q (k + 1)) (T (ZeroAtInftyContinuousMap.single (r k) 1)) -
          b.toSchauderBasis.proj (q k)
            (T (ZeroAtInftyContinuousMap.single (r k) 1)))‖ ≤ 1 + δ) := by
  classical
  let y : ℕ → X := fun m ↦ T (ZeroAtInftyContinuousMap.single m 1)
  have hcoord_null (i : ℕ) : Tendsto (fun m ↦ b.coord i (y m)) atTop (𝓝 0) := by
    have hsumm := ZeroAtInftyContinuousMap.summable_norm_apply_single_one ((b.coord i).comp T)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hsumm.tendsto_atTop_zero
  have hproj_null (q : ℕ) : Tendsto (fun m ↦ b.toSchauderBasis.proj q (y m)) atTop (𝓝 0) := by
    have hsum_tend : Tendsto
        (fun m ↦ ∑ i ∈ Finset.range q, b.coord i (y m) • b i) atTop (𝓝 0) := by
      induction q with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        simpa only [zero_smul, add_zero] using ih.add ((hcoord_null k).smul_const (b k))
    refine hsum_tend.congr fun m ↦ ?_
    rw [SchauderBasis.proj_apply]
    simp only [b.toSchauderBasis_coord, b.coe_toSchauderBasis]
  have hstep (k R_min Q_prev : ℕ) : ∃ r ≥ R_min, ∃ Q > Q_prev,
      ‖y r - (b.toSchauderBasis.proj Q (y r) - b.toSchauderBasis.proj Q_prev (y r))‖ ≤
        δ / 2 ^ (k + 2) := by
    have hε_pos : 0 < δ / 2 ^ (k + 2) := by positivity
    obtain ⟨R₁, hR₁⟩ :=
      Metric.tendsto_atTop.mp (hproj_null Q_prev) (δ / 2 ^ (k + 2) / 2) (half_pos hε_pos)
    set r : ℕ := max R_min R₁
    have hr_norm : ‖b.toSchauderBasis.proj Q_prev (y r)‖ ≤ δ / 2 ^ (k + 2) / 2 := by
      simpa only [dist_zero_right] using (hR₁ r (le_max_right _ _)).le
    obtain ⟨Q₁, hQ₁⟩ := Metric.tendsto_atTop.mp (b.toSchauderBasis.tendsto_proj (y r))
      (δ / 2 ^ (k + 2) / 2) (half_pos hε_pos)
    set Q : ℕ := max (Q_prev + 1) Q₁
    have hQ_norm : ‖y r - b.toSchauderBasis.proj Q (y r)‖ ≤ δ / 2 ^ (k + 2) / 2 := by
      simpa only [dist_comm, dist_eq_norm] using (hQ₁ Q (le_max_right _ _)).le
    refine ⟨r, le_max_left _ _, Q,
      Nat.lt_of_lt_of_le (Nat.lt_succ_self Q_prev) (le_max_left _ _), ?_⟩
    calc ‖y r - (b.toSchauderBasis.proj Q (y r) - b.toSchauderBasis.proj Q_prev (y r))‖
        = ‖(y r - b.toSchauderBasis.proj Q (y r)) + b.toSchauderBasis.proj Q_prev (y r)‖ := by
          abel_nf
      _ ≤ ‖y r - b.toSchauderBasis.proj Q (y r)‖ + ‖b.toSchauderBasis.proj Q_prev (y r)‖ :=
          norm_add_le _ _
      _ ≤ δ / 2 ^ (k + 2) / 2 + δ / 2 ^ (k + 2) / 2 := add_le_add hQ_norm hr_norm
      _ = δ / 2 ^ (k + 2) := add_halves _
  choose rStep hrStep_ge qStep hqStep_gt hstep_norm using hstep
  let rq : ℕ → ℕ × ℕ := fun k ↦ Nat.rec (rStep 0 0 0, qStep 0 0 0)
    (fun m prev ↦ (rStep (m + 1) (prev.1 + 1) prev.2, qStep (m + 1) (prev.1 + 1) prev.2)) k
  let r : ℕ → ℕ := fun k ↦ (rq k).1
  let q : ℕ → ℕ := fun | 0 => 0 | k + 1 => (rq k).2
  have hr_strict : StrictMono r := strictMono_nat_of_lt_succ fun k ↦
    (Nat.lt_succ_self (rq k).1).trans_le (hrStep_ge (k + 1) ((rq k).1 + 1) (rq k).2)
  have hq_lt (k : ℕ) : q k < q (k + 1) := by
    cases k with
    | zero => exact hqStep_gt 0 0 0
    | succ m => exact hqStep_gt (m + 1) ((rq m).1 + 1) (rq m).2
  let u : ℕ → X := fun k ↦
    b.toSchauderBasis.proj (q (k + 1)) (y (r k)) - b.toSchauderBasis.proj (q k) (y (r k))
  have hu_err (k : ℕ) : ‖y (r k) - u k‖ ≤ δ / 2 ^ (k + 2) := by
    cases k with
    | zero => exact hstep_norm 0 0 0
    | succ m => exact hstep_norm (m + 1) ((rq m).1 + 1) (rq m).2
  refine ⟨r, q, hr_strict, rfl, strictMono_nat_of_lt_succ hq_lt, fun k ↦ ?_, fun N ↦ ?_⟩
  · have hy_low : c ≤ ‖y (r k)‖ := by
      simpa only [ZeroAtInftyContinuousMap.norm_single, norm_one, mul_one] using
        hT_low (ZeroAtInftyContinuousMap.single (r k) (1 : ℝ))
    have htri : ‖y (r k)‖ ≤ ‖u k‖ + ‖y (r k) - u k‖ := by
      simpa only [add_sub_cancel] using norm_add_le (u k) (y (r k) - u k)
    have herr : ‖y (r k) - u k‖ ≤ δ := (hu_err k).trans (by
      calc δ / 2 ^ (k + 2) ≤ δ / 2 ^ 2 :=
            div_le_div_of_nonneg_left hδ0.le (by positivity)
              (pow_le_pow_right₀ (by norm_num) (by omega))
        _ ≤ δ := by linarith)
    linarith
  · have hy_sum_le : ‖∑ k ∈ Finset.range N, y (r k)‖ ≤ 1 := by
      let z : C₀(ℕ, ℝ) := ∑ k ∈ Finset.range N, ZeroAtInftyContinuousMap.single (r k) (1 : ℝ)
      have hz_eq : ∑ k ∈ Finset.range N, y (r k) = T z := by simp [z, y, map_sum]
      have hz_norm : ‖z‖ ≤ 1 := by
        refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun m ↦ ?_
        have hz_m : z m = ∑ k ∈ Finset.range N, if m = r k then (1 : ℝ) else 0 := by
          dsimp only [z]
          rw [← ZeroAtInftyContinuousMap.evalCLM_apply ℝ m, map_sum]
          simp [Pi.single_apply]
        rw [hz_m, Real.norm_eq_abs]
        by_cases hex : ∃ k ∈ Finset.range N, r k = m
        · obtain ⟨k₀, hk₀, rfl⟩ := hex
          rw [Finset.sum_eq_single k₀]
          · norm_num
          · intro k _ hk_ne
            have hne : r k₀ ≠ r k := fun heq ↦ hk_ne (hr_strict.injective heq).symm
            simp [hne]
          · intro hnot; exact absurd hk₀ hnot
        · push Not at hex
          have hzero : (∑ k ∈ Finset.range N, if m = r k then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by simp [Ne.symm (hex k hk)]
          rw [hzero, abs_zero]
          exact zero_le_one
      rw [hz_eq]
      exact (T.le_opNorm z).trans
        ((mul_le_mul hT1 hz_norm (norm_nonneg z) zero_le_one).trans_eq (mul_one 1))
    have herr_sum : ∑ k ∈ Finset.range N, ‖y (r k) - u k‖ ≤ δ := by
      calc ∑ k ∈ Finset.range N, ‖y (r k) - u k‖
          ≤ ∑ k ∈ Finset.range N, δ / 2 ^ (k + 2) := Finset.sum_le_sum fun k _ ↦ hu_err k
        _ = δ * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [one_div, inv_pow, div_eq_mul_inv]
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (sum_range_two_pow_add_two_inv_le_one N) hδ0.le
        _ = δ := mul_one δ
    calc ‖∑ k ∈ Finset.range N, u k‖
        = ‖(∑ k ∈ Finset.range N, y (r k)) - ∑ k ∈ Finset.range N, (y (r k) - u k)‖ := by
          rw [← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ by abel
      _ ≤ ‖∑ k ∈ Finset.range N, y (r k)‖ + ‖∑ k ∈ Finset.range N, (y (r k) - u k)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range N, ‖y (r k) - u k‖ := add_le_add hy_sum_le (norm_sum_le _ _)
      _ ≤ 1 + δ := add_le_add le_rfl herr_sum

section QuantitativeC0Embedding

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (b : UnconditionalSchauderBasis ℕ ℝ X)

private lemma exists_prefix_bdd_block_of_lt_isoEmbedMeasure_c0 {c δ : ℝ} (hc0 : 0 < c)
    (hcα : c < isoEmbedMeasure ℝ C₀(ℕ, ℝ) X) (hδ0 : 0 < δ) :
    ∃ (a : ℕ → ℝ) (q : ℕ → ℕ), q 0 = 0 ∧ StrictMono q ∧
      (∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ b.unconditionalConstant * (1 + δ)) ∧
      (∀ N, c - δ ≤ ‖∑ i ∈ Finset.Ico (q N) (q (N + 1)), a i • b i‖) := by
  classical
  have : Nontrivial C₀(ℕ, ℝ) := nontrivial_c0_real
  obtain ⟨T, hT1, hT_low⟩ := exists_op_bounds_of_lt_isoEmbedMeasure hc0 hcα
  obtain ⟨r, q, _, hq0, hq_strict, hu_low, hu_sum_le⟩ :=
    exists_seq_block_approx_of_op_bounds b T hT1 hT_low hδ0
  let y : ℕ → X := fun m ↦ T (ZeroAtInftyContinuousMap.single m 1)
  let u : ℕ → X := fun k ↦
    b.toSchauderBasis.proj (q (k + 1)) (y (r k)) - b.toSchauderBasis.proj (q k) (y (r k))
  have hq_le (k : ℕ) : q k ≤ q (k + 1) := (hq_strict.lt_iff_lt.mpr (Nat.lt_succ_self k)).le
  have hex_k (i : ℕ) : ∃ k, i < q (k + 1) :=
    ⟨i, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hq_strict.id_le (i + 1))⟩
  let kOf : ℕ → ℕ := fun i ↦ Nat.find (hex_k i)
  have hkOf_upper (i : ℕ) : i < q (kOf i + 1) := Nat.find_spec (hex_k i)
  have hkOf_lower (i : ℕ) : q (kOf i) ≤ i := by
    cases hk : kOf i with
    | zero => simp [hq0]
    | succ m =>
      have hm : m < Nat.find (hex_k i) := by change m < kOf i; omega
      exact not_lt.mp (Nat.find_min (hex_k i) hm)
  have hkOf_eq {i k : ℕ} (hlo : q k ≤ i) (hhi : i < q (k + 1)) : kOf i = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (hkOf_upper i) (not_lt.mpr ((hq_strict.monotone hlt).trans hlo))
    · exact absurd hhi (not_lt.mpr ((hq_strict.monotone hgt).trans (hkOf_lower i)))
  let a : ℕ → ℝ := fun i ↦ b.coord i (y (r (kOf i)))
  have hu_block (k : ℕ) : ∑ i ∈ Finset.Ico (q k) (q (k + 1)), a i • b i = u k := by
    have heq : ∑ i ∈ Finset.Ico (q k) (q (k + 1)), a i • b i =
        ∑ i ∈ Finset.Ico (q k) (q (k + 1)), b.coord i (y (r k)) • b i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi; dsimp only [a]; rw [hkOf_eq hi.1 hi.2]
    rw [heq]
    dsimp only [u]
    rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply]
    simp only [b.toSchauderBasis_coord, b.coe_toSchauderBasis]
    rw [← Finset.sum_range_add_sum_Ico (fun i ↦ b.coord i (y (r k)) • b i) (hq_le k),
      add_sub_cancel_left]
  have hsum_u_eq (N : ℕ) :
      ∑ k ∈ Finset.range N, u k = ∑ i ∈ Finset.range (q N), a i • b i := by
    induction N with
    | zero => simp [hq0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← hu_block m]
      exact Finset.sum_range_add_sum_Ico (fun i ↦ a i • b i) (hq_le m)
  have hproj_prefix (n : ℕ) :
      b.proj (Finset.range n) (∑ k ∈ Finset.range n, u k) = ∑ i ∈ Finset.range n, a i • b i := by
    rw [hsum_u_eq n, GeneralSchauderBasis.proj_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact congrArg (· • b j) (b.coord_sum a
      (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (hq_strict.id_le n))))
  refine ⟨a, q, hq0, hq_strict, fun n ↦ ?_, fun N ↦ ?_⟩
  · rw [← hproj_prefix n]
    exact ((b.proj (Finset.range n)).le_opNorm _).trans (mul_le_mul
      (norm_proj_le_unconditionalConstant b (Finset.range n))
      (hu_sum_le n) (norm_nonneg _) (unconditionalConstant_pos b).le)
  · rw [hu_block N]; exact hu_low N

private lemma div_unconditionalConstant_approx_le_bcModulus1 {c δ : ℝ} (hc0 : 0 < c)
    (hcα : c < isoEmbedMeasure ℝ C₀(ℕ, ℝ) X) (hδ0 : 0 < δ) :
    (c - δ) / (b.unconditionalConstant * (1 + δ)) ≤ bcModulus1 b.toSchauderBasis := by
  obtain ⟨a, q, -, hq_strict, ha_prefix, hu_low⟩ :=
    exists_prefix_bdd_block_of_lt_isoEmbedMeasure_c0 b hc0 hcα hδ0
  set M : ℝ := b.unconditionalConstant * (1 + δ)
  have hM_pos : 0 < M := mul_pos (unconditionalConstant_pos b) (by linarith)
  let a' : ℕ → ℝ := fun i ↦ M⁻¹ * a i
  have ha' : ∀ n, ‖∑ i ∈ Finset.range n, a' i • b.toSchauderBasis i‖ ≤ 1 := fun n ↦ by
    have heq : (∑ i ∈ Finset.range n, a' i • b.toSchauderBasis i) =
        M⁻¹ • ∑ i ∈ Finset.range n, a i • b i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, b.coe_toSchauderBasis]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
    exact (mul_le_mul_of_nonneg_left (ha_prefix n) (inv_nonneg.mpr hM_pos.le)).trans_eq
      (inv_mul_cancel₀ hM_pos.ne')
  have hbdd_a' : Bornology.IsBounded
      (Set.range fun n ↦ ∑ i ∈ Finset.range n, a' i • b.toSchauderBasis i) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, Set.forall_mem_range.mpr ha'⟩
  have hcauchy_low :
      (c - δ) / M ≤ cauchyModulus
        (fun n ↦ ∑ i ∈ Finset.range n, a' i • b.toSchauderBasis i) := by
    refine le_cauchyModulus_of_forall hbdd_a' fun N ↦ ?_
    have hq_le : q N ≤ q (N + 1) := (hq_strict.lt_iff_lt.mpr (Nat.lt_succ_self N)).le
    refine ⟨q (N + 1), (hq_strict.id_le N).trans hq_le, q N, hq_strict.id_le N, ?_⟩
    have hdiff : (∑ i ∈ Finset.range (q (N + 1)), a' i • b.toSchauderBasis i) -
        (∑ i ∈ Finset.range (q N), a' i • b.toSchauderBasis i) =
        M⁻¹ • ∑ i ∈ Finset.Ico (q N) (q (N + 1)), a i • b i := by
      simp only [b.coe_toSchauderBasis]
      rw [← Finset.sum_range_add_sum_Ico (fun i ↦ a' i • b i) hq_le, add_sub_cancel_left,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [a']; rw [smul_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hu_low N) (inv_nonneg.mpr hM_pos.le)
  rw [bcModulus1_def]
  exact hcauchy_low.trans (le_csSup (bddAbove_bcModulus1_set b.toSchauderBasis) ⟨a', ha', rfl⟩)

/-- Quantitative lower bound `α_{c₀}(X) / K_u ≤ bc₁(b)` for an unconditional Schauder basis `b` of
a real Banach space `X`. -/
theorem div_unconditionalConstant_mul_isoEmbedMeasure_c0_le_bcModulus1 :
    isoEmbedMeasure ℝ C₀(ℕ, ℝ) X / b.unconditionalConstant ≤
      bcModulus1 b.toSchauderBasis := by
  set α : ℝ := isoEmbedMeasure ℝ C₀(ℕ, ℝ) X
  set K_u : ℝ := b.unconditionalConstant
  set bc1 : ℝ := bcModulus1 b.toSchauderBasis
  have hKu_pos : 0 < K_u := unconditionalConstant_pos b
  rcases eq_or_lt_of_le (isoEmbedMeasure_nonneg (𝕜 := ℝ) (Y := C₀(ℕ, ℝ)) (X := X))
      with hα0 | hα_pos
  · have hα0' : α = 0 := hα0.symm
    rw [hα0', zero_div]
    exact bcModulus1_nonneg b.toSchauderBasis
  have hmid (c : ℝ) (hc0 : 0 < c) (hcα : c < α) : c / K_u ≤ bc1 := by
    by_contra! hlt
    have hc_gt : K_u * bc1 < c := (lt_div_iff₀' hKu_pos).mp hlt
    have hbc1_nn : 0 ≤ bc1 := bcModulus1_nonneg b.toSchauderBasis
    set δ : ℝ := min (c / 2) ((c - K_u * bc1) / (2 * (1 + K_u * bc1)))
    have hdenom_pos : 0 < 2 * (1 + K_u * bc1) := by positivity
    have hδ0 : 0 < δ := lt_min (half_pos hc0) (div_pos (sub_pos.mpr hc_gt) hdenom_pos)
    have h1 := div_unconditionalConstant_approx_le_bcModulus1 b hc0 hcα hδ0
    have h2 : c - δ ≤ bc1 * (K_u * (1 + δ)) := (div_le_iff₀ (by positivity)).mp h1
    have hδ_le : δ ≤ (c - K_u * bc1) / (2 * (1 + K_u * bc1)) := min_le_right _ _
    have h3 : (1 + K_u * bc1) * δ ≤ (c - K_u * bc1) / 2 := by
      have := (le_div_iff₀' hdenom_pos).mp hδ_le
      linarith
    nlinarith
  by_contra! hlt
  set c : ℝ := (α + K_u * bc1) / 2
  have hKu_bc1_lt : K_u * bc1 < α := (lt_div_iff₀' hKu_pos).mp hlt
  have hbc1_nn : 0 ≤ bc1 := bcModulus1_nonneg b.toSchauderBasis
  have hc0 : 0 < c := by positivity
  have hcα : c < α := by dsimp only [c]; linarith
  have h2 : c ≤ K_u * bc1 := (div_le_iff₀' hKu_pos).mp (hmid c hc0 hcα)
  dsimp only [c] at h2
  linarith

private lemma block_sum_bounds_of_unconditional {a : ℕ → ℝ}
    (ha : ∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1)
    {k : ℕ → ℕ} (hk_mono : StrictMono k) {c : ℝ}
    (hblock : ∀ n, c < ‖∑ i ∈ Finset.Ico (k (2 * n)) (k (2 * n + 1)), a i • b i‖) :
    (∀ (A : Finset ℕ) (t : ℕ → ℝ),
      ‖∑ n ∈ A, t n • ∑ i ∈ Finset.Ico (k (2 * n)) (k (2 * n + 1)), a i • b i‖ ≤
        b.unconditionalConstant * ((A.sup fun n ↦ ‖t n‖₊ : NNReal) : ℝ)) ∧
    (∀ (A : Finset ℕ) (t : ℕ → ℝ) {n : ℕ}, n ∈ A →
      c * |t n| ≤ b.unconditionalConstant *
        ‖∑ m ∈ A, t m • ∑ i ∈ Finset.Ico (k (2 * m)) (k (2 * m + 1)), a i • b i‖) := by
  classical
  let I : ℕ → Finset ℕ := fun n ↦ Finset.Ico (k (2 * n)) (k (2 * n + 1))
  let u : ℕ → X := fun n ↦ ∑ i ∈ I n, a i • b i
  have hI_disj {m n : ℕ} (hmn : m ≠ n) : Disjoint (I m) (I n) := by
    rw [Finset.disjoint_left]
    intro i him hin
    rw [Finset.mem_Ico] at him hin
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h1 : k (2 * m + 1) < k (2 * n) := hk_mono (by omega)
      omega
    · have h1 : k (2 * n + 1) < k (2 * m) := hk_mono (by omega)
      omega
  refine ⟨fun A t ↦ ?_, fun A t n hn ↦ ?_⟩
  · set M : ℝ := ((A.sup fun n ↦ ‖t n‖₊ : NNReal) : ℝ)
    have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
    let θ_raw : ℕ → ℝ := fun i ↦ ∑ n ∈ A, if i ∈ I n then t n else 0
    have hθ_bdd (i : ℕ) : |θ_raw i| ≤ M := by
      by_cases hex : ∃ n ∈ A, i ∈ I n
      · obtain ⟨n₀, hn₀, hin₀⟩ := hex
        have hval : θ_raw i = t n₀ := by
          dsimp only [θ_raw]
          rw [Finset.sum_eq_single n₀]
          · simp [hin₀]
          · intro n _ hne
            have hnot : i ∉ I n := fun hin ↦ (Finset.disjoint_left.mp (hI_disj hne)) hin hin₀
            simp [hnot]
          · intro hnot; exact absurd hn₀ hnot
        rw [hval, ← Real.norm_eq_abs, ← coe_nnNorm]
        exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun n ↦ ‖t n‖₊) hn₀)
      · push Not at hex
        have hval : θ_raw i = 0 := Finset.sum_eq_zero fun n hn ↦ by simp [hex n hn]
        rw [hval, abs_zero]
        exact hM_nn
    let θ : lp (fun _ : ℕ ↦ ℝ) ∞ :=
      ⟨θ_raw, memℓp_infty ⟨M, by rintro _ ⟨i, rfl⟩; exact hθ_bdd i⟩⟩
    have hθ_norm : ‖θ‖ ≤ M :=
      lp.norm_le_of_forall_le hM_nn fun i ↦ by simpa only [Real.norm_eq_abs] using hθ_bdd i
    let N : ℕ := A.sup fun n ↦ k (2 * n + 1)
    let x : X := ∑ i ∈ Finset.range N, a i • b i
    have hmult_eq : b.multiplier θ x = ∑ n ∈ A, t n • u n := by
      dsimp only [x]
      rw [map_sum]
      have hstep1 : ∑ i ∈ Finset.range N, b.multiplier θ (a i • b i) =
          ∑ i ∈ Finset.range N, ∑ n ∈ A, (if i ∈ I n then t n else 0) • (a i • b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, b.multiplier_apply_basis θ i]
        change a i • (θ_raw i • b i) = _
        rw [smul_smul, mul_comm, ← smul_smul]
        dsimp only [θ_raw]; rw [Finset.sum_smul]
      rw [hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hIN : I n ⊆ Finset.range N := fun i hi ↦ by
        rw [Finset.mem_range]
        exact (Finset.mem_Ico.mp hi).2.trans_le
          (Finset.le_sup (f := fun m ↦ k (2 * m + 1)) hn)
      have hinner : ∑ i ∈ Finset.range N, (if i ∈ I n then t n else 0) • (a i • b i) =
          ∑ i ∈ Finset.range N, if i ∈ I n then t n • (a i • b i) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [hinner, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hIN, ← Finset.smul_sum]
    rw [← hmult_eq]
    calc ‖b.multiplier θ x‖ ≤ b.unconditionalConstant * ‖θ‖ * ‖x‖ :=
          norm_multiplier_apply_le_unconditionalConstant b θ x
      _ ≤ b.unconditionalConstant * M * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left hθ_norm (unconditionalConstant_pos b).le)
          (ha N) (norm_nonneg x) (mul_nonneg (unconditionalConstant_pos b).le hM_nn)
      _ = b.unconditionalConstant * M := mul_one _
  · have hproj : b.proj (I n) (∑ m ∈ A, t m • u m) = t n • u n := by
      rw [map_sum, Finset.sum_eq_single n]
      · rw [map_smul]
        congr 1; dsimp only [u]; rw [map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_smul, b.proj_apply_basis_mem, ite_eq_left hi]
      · intro m _ hmn
        rw [map_smul]
        have hzero : b.proj (I n) (u m) = 0 := by
          dsimp only [u]; rw [map_sum]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hnot : i ∉ I n := (Finset.disjoint_left.mp (hI_disj hmn)) hi
          rw [map_smul, b.proj_apply_basis_mem, ite_eq_right hnot, smul_zero]
        rw [hzero, smul_zero]
      · intro hnot; exact absurd hn hnot
    calc c * |t n| ≤ ‖u n‖ * |t n| := mul_le_mul_of_nonneg_right (hblock n).le (abs_nonneg _)
      _ = |t n| * ‖u n‖ := mul_comm _ _
      _ = ‖t n • u n‖ := (by rw [norm_smul, Real.norm_eq_abs])
      _ = ‖b.proj (I n) (∑ m ∈ A, t m • u m)‖ := by rw [hproj]
      _ ≤ ‖b.proj (I n)‖ * ‖∑ m ∈ A, t m • u m‖ := (b.proj (I n)).le_opNorm _
      _ ≤ b.unconditionalConstant * ‖∑ m ∈ A, t m • u m‖ :=
          mul_le_mul_of_nonneg_right (norm_proj_le_unconditionalConstant b (I n)) (norm_nonneg _)

private lemma le_isoEmbedMeasure_c0_of_block_bounds (u : ℕ → X) {c : ℝ} (hc0 : 0 < c)
    (hupper : ∀ (A : Finset ℕ) (t : ℕ → ℝ),
      ‖∑ n ∈ A, t n • u n‖ ≤ b.unconditionalConstant * ((A.sup fun n ↦ ‖t n‖₊ : NNReal) : ℝ))
    (hlower : ∀ (A : Finset ℕ) (t : ℕ → ℝ) {n : ℕ}, n ∈ A →
      c * |t n| ≤ b.unconditionalConstant * ‖∑ m ∈ A, t m • u m‖) :
    c / b.unconditionalConstant ^ 3 ≤ isoEmbedMeasure ℝ C₀(ℕ, ℝ) X := by
  set K_u : ℝ := b.unconditionalConstant
  have hKu_one : 1 ≤ K_u := one_le_unconditionalConstant b
  have hKu_pos : 0 < K_u := unconditionalConstant_pos b
  have hsummable (z : C₀(ℕ, ℝ)) : Summable fun n ↦ z n • u n := by
    refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
    have hfin : { n : ℕ | ¬ ‖z n‖ < ε / (2 * K_u) }.Finite :=
      eventually_cofinite.mp
        (NormedAddGroup.tendsto_nhds_zero.mp z.tendsto_cofinite _ (by positivity))
    refine ⟨hfin.toFinset, fun B hB ↦ ?_⟩
    have hsup_le : ((B.sup fun n ↦ ‖z n‖₊ : NNReal) : ℝ) ≤ ε / (2 * K_u) := by
      refine finset_sup_nnnorm_coe_le B (fun n ↦ z n) (by positivity) fun n hn ↦ ?_
      have hn_not : n ∉ hfin.toFinset := Finset.disjoint_left.mp hB hn
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn_not
      exact hn_not.le
    calc ‖∑ n ∈ B, z n • u n‖
        ≤ K_u * ((B.sup fun n ↦ ‖z n‖₊ : NNReal) : ℝ) := hupper B z
      _ ≤ K_u * (ε / (2 * K_u)) := mul_le_mul_of_nonneg_left hsup_le hKu_pos.le
      _ = ε / 2 := by field_simp [hKu_pos.ne']
      _ < ε := half_lt_self hε
  let S_lin : C₀(ℕ, ℝ) →ₗ[ℝ] X :=
    { toFun := fun z ↦ ∑' n, z n • u n
      map_add' := fun z₁ z₂ ↦ by
        simp only [_root_.add_apply, add_smul]
        exact (hsummable z₁).tsum_add (hsummable z₂)
      map_smul' := fun r z ↦ by
        simp only [_root_.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hsummable z).tsum_const_smul r }
  let S : C₀(ℕ, ℝ) →L[ℝ] X := S_lin.mkContinuous K_u fun z ↦ by
    have hfin_le (A : Finset ℕ) : ‖∑ n ∈ A, z n • u n‖ ≤ K_u * ‖z‖ := by
      have hsup : ((A.sup fun n ↦ ‖z n‖₊ : NNReal) : ℝ) ≤ ‖z‖ :=
        finset_sup_nnnorm_coe_le A (fun n ↦ z n) (norm_nonneg z) fun n _ ↦
          ZeroAtInftyContinuousMap.norm_coe_le_norm z n
      exact (hupper A z).trans (mul_le_mul_of_nonneg_left hsup hKu_pos.le)
    exact le_of_tendsto' (hsummable z).hasSum.norm hfin_le
  have hS_norm : ‖S‖ ≤ K_u := S_lin.mkContinuous_norm_le hKu_pos.le _
  have hS_low (z : C₀(ℕ, ℝ)) : c * ‖z‖ ≤ K_u * ‖S z‖ := by
    have hcoord (m : ℕ) : c * |z m| ≤ K_u * ‖S z‖ := by
      have hev : ∀ᶠ A : Finset ℕ in atTop, c * |z m| ≤ K_u * ‖∑ n ∈ A, z n • u n‖ := by
        filter_upwards [eventually_ge_atTop ({m} : Finset ℕ)] with A hA
        exact hlower A z (hA (Finset.mem_singleton_self m))
      exact ge_of_tendsto ((hsummable z).hasSum.norm.const_mul K_u) hev
    obtain ⟨m, hm⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm z
    have h1 := hcoord m
    rwa [← Real.norm_eq_abs, hm] at h1
  let T : C₀(ℕ, ℝ) →L[ℝ] X := (K_u ^ 2)⁻¹ • S
  have hT_norm : ‖T‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hKu_pos 2))]
    have hKu_le_sq : K_u ≤ K_u ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (hS_norm.trans hKu_le_sq)
      (inv_nonneg.mpr (pow_nonneg hKu_pos.le 2))).trans_eq
      (inv_mul_cancel₀ (pow_ne_zero 2 hKu_pos.ne'))
  have hT_low (z : C₀(ℕ, ℝ)) : (c / K_u ^ 3) * ‖z‖ ≤ ‖T z‖ := by
    rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hKu_pos 2))]
    have h2 : (c / K_u ^ 3) * ‖z‖ = (K_u ^ 2)⁻¹ * (K_u⁻¹ * (c * ‖z‖)) := by
      field_simp [hKu_pos.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hKu_pos).mpr (hS_low z))
      (inv_nonneg.mpr (pow_nonneg hKu_pos.le 2))
  have : Nontrivial C₀(ℕ, ℝ) := nontrivial_c0_real
  exact le_isoEmbedMeasure_of_op_bounds T hT_norm (div_pos hc0 (pow_pos hKu_pos 3)) hT_low

/-- Quantitative upper bound `bc₁(b) ≤ K_u^3 · α_{c₀}(X)` for an unconditional Schauder basis `b`
of a real Banach space `X`. -/
theorem bcModulus1_le_unconditionalConstant_pow_three_mul_isoEmbedMeasure_c0 :
    bcModulus1 b.toSchauderBasis ≤
      b.unconditionalConstant ^ 3 * isoEmbedMeasure ℝ C₀(ℕ, ℝ) X := by
  set α : ℝ := isoEmbedMeasure ℝ C₀(ℕ, ℝ) X
  set K_u : ℝ := b.unconditionalConstant
  set bc1 : ℝ := bcModulus1 b.toSchauderBasis
  have hKu_pos : 0 < K_u := unconditionalConstant_pos b
  have hα_nn : 0 ≤ α := isoEmbedMeasure_nonneg
  rcases eq_or_lt_of_le (bcModulus1_nonneg b.toSchauderBasis) with hbc0 | hbc_pos
  · have hbc0' : bc1 = 0 := hbc0.symm
    rw [hbc0']
    exact mul_nonneg (pow_nonneg hKu_pos.le 3) hα_nn
  suffices hcut : ∀ c, 0 < c → c < bc1 → c / K_u ^ 3 ≤ α by
    by_contra! hlt
    have hbc_gt : K_u ^ 3 * α < bc1 := hlt
    set c : ℝ := (bc1 + K_u ^ 3 * α) / 2
    have hc0 : 0 < c := by positivity
    have hcbc : c < bc1 := by dsimp only [c]; linarith
    have h2 : c ≤ K_u ^ 3 * α := (div_le_iff₀' (pow_pos hKu_pos 3)).mp (hcut c hc0 hcbc)
    dsimp only [c] at h2
    linarith
  intro c hc0 hcbc
  dsimp only [bc1] at hcbc
  rw [bcModulus1_def] at hcbc
  obtain ⟨r, ⟨a, ha, rfl⟩, hcr⟩ :=
    (lt_csSup_iff (bddAbove_bcModulus1_set b.toSchauderBasis)
      ⟨0, zero_mem_bcModulus1_set b.toSchauderBasis⟩).mp hcbc
  have hbdd : Bornology.IsBounded
      (Set.range fun n ↦ ∑ i ∈ Finset.range n, a i • b.toSchauderBasis i) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, Set.forall_mem_range.mpr ha⟩
  obtain ⟨k, hk_mono, hk_block⟩ :=
    exists_strictMono_norm_sum_Ico_gt_of_lt_cauchyModulus hbdd hc0 hcr
  have ha' : ∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1 := fun n ↦ by
    simpa only [b.coe_toSchauderBasis] using ha n
  have hk_block' : ∀ n, c < ‖∑ i ∈ Finset.Ico (k (2 * n)) (k (2 * n + 1)), a i • b i‖ :=
    fun n ↦ by simpa only [b.coe_toSchauderBasis] using hk_block n
  obtain ⟨hupper, hlower⟩ := block_sum_bounds_of_unconditional b ha' hk_mono hk_block'
  exact le_isoEmbedMeasure_c0_of_block_bounds b
    (fun n ↦ ∑ i ∈ Finset.Ico (k (2 * n)) (k (2 * n + 1)), a i • b i) hc0 hupper hlower

/-- Combined quantitative bounds relating the `c₀`-embedding modulus `α_{c₀}(X)` and the
bounded-completeness modulus `bc₁(b)` of an unconditional Schauder basis `b` of a real Banach
space `X`. -/
theorem isoEmbedMeasure_c0_bcModulus1_bounds :
    isoEmbedMeasure ℝ C₀(ℕ, ℝ) X / b.unconditionalConstant ≤
        bcModulus1 b.toSchauderBasis ∧
      bcModulus1 b.toSchauderBasis ≤
        b.unconditionalConstant ^ 3 * isoEmbedMeasure ℝ C₀(ℕ, ℝ) X :=
  ⟨div_unconditionalConstant_mul_isoEmbedMeasure_c0_le_bcModulus1 b,
    bcModulus1_le_unconditionalConstant_pow_three_mul_isoEmbedMeasure_c0 b⟩

end QuantitativeC0Embedding

end

end Papers.arxiv_2104_06497
