module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Asymptotic behaviour of
   the first positions of uniform parking functions", arXiv:2108.08661,
   https://arxiv.org/abs/2108.08661, DOI: https://doi.org/10.1017/jpr.2022.131. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08661.Section3_Theorem1i
public import PaperLib.Probability.Exchangeability.BobkovEmpirical

/-!
# Kolmogorov Distance, Bobkov Empirical Reduction, and Product Telescoping

This module formalizes the Kolmogorov distance `d_K(k, n)` (`\ref{dkol}`), the Remark after
Theorem 1 (`k ↦ d_K(k, n)` monotonicity and comparison with `d_{TV}`), Lemma 12
(``), and Lemma 13 (``) of Etienne Bellin, *Asymptotic
behaviour of the first positions of uniform parking functions* (`arXiv:2108.08661v1`,
`main.tex`):

* `Papers.arxiv_2108_08661.dK`: Kolmogorov distance `d_K(k, n)` (`\ref{dkol}`) between the
  first `k` positions of a uniform parking function of length `n` and i.i.d. uniform variables
  on `{1, …, n}`.
* `Papers.arxiv_2108_08661.dK_mono_left`, `Papers.arxiv_2108_08661.dK_le_dTV`: monotonicity of
  `k ↦ d_K(k, n)` (Remark after Theorem 1) and domination `d_K(k, n) ≤ d_{TV}(k, n)`.
* `Papers.arxiv_2108_08661.dK_le_max_abs_integral_prod_centeredPoissonWalk_sub_div_add`:
  Lemma 12 (``), reducing `d_K(k, n)` via Bobkov's empirical CDF bound to
  `n⁻ᵏ max_{i_1,…,i_k} |E_n[(S_{i_1} + i_1) ⋯ (S_{i_k} + i_k)] - i_1 ⋯ i_k| + 2k / n`.
* `Papers.arxiv_2108_08661.norm_prod_sub_prod_le_sum_mul_pow`,
  `Papers.arxiv_2108_08661.abs_prod_sub_prod_le_sum_mul_pow`: Lemma 13
  (``), telescoping product difference bound extending Billingsley
  Eq. (27.5).

## Main declarations

* `Papers.arxiv_2108_08661.dK`
* `Papers.arxiv_2108_08661.dK_mono_left`
* `Papers.arxiv_2108_08661.dK_le_dTV`
* `Papers.arxiv_2108_08661.dK_le_max_abs_integral_prod_centeredPoissonWalk_sub_div_add`
* `Papers.arxiv_2108_08661.norm_prod_sub_prod_le_sum_mul_pow`
* `Papers.arxiv_2108_08661.abs_prod_sub_prod_le_sum_mul_pow`

## Source correspondence

* `main.tex` (`arXiv:2108.08661v1`):
  * Section 1: Eq. (`\ref{dkol}`), Remark after Theorem 1.
  * Section 4 (``): Lemma ``, Lemma
    ``.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_08661

open Asymptotics Combinatorics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- Nonemptiness of `Fin k → Fin n` whenever `k ≤ n`. -/
theorem nonempty_fin_fun {k n : ℕ} (hk : k ≤ n) : Nonempty (Fin k → Fin n) :=
  if hk0 : k = 0 then ⟨fun i ↦ Fin.elim0 (hk0 ▸ i)⟩ else ⟨fun _ ↦ ⟨0, by omega⟩⟩

/-! ### 1. Kolmogorov Distance `d_K(k, n)`, Monotonicity, and Comparison with `d_{TV}` -/

/-- Kolmogorov distance `d_K(k, n)` between the first `k` coordinates of a uniform parking
function of length `n` and i.i.d. uniform variables on `{1, …, n}`. -/
noncomputable def dK {k n : ℕ} (hk : k ≤ n) : ℝ :=
  Finset.univ.sup' (@Finset.univ_nonempty _ _ (nonempty_fin_fun hk)) fun u : Fin k → Fin n ↦
    |(parkingLaw n).real {π | ∀ r : Fin k, π (r.castLE hk) ≤ u r} -
      (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ k|

/-- Definitional unfolding of `Papers.arxiv_2108_08661.dK`. -/
theorem dK_def {k n : ℕ} (hk : k ≤ n) :
    dK hk =
      Finset.univ.sup' (@Finset.univ_nonempty _ _ (nonempty_fin_fun hk)) fun u : Fin k → Fin n ↦
        |(parkingLaw n).real {π | ∀ r : Fin k, π (r.castLE hk) ≤ u r} -
          (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ k| :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2108_08661.dK`. -/
theorem dK_nonneg {k n : ℕ} (hk : k ≤ n) : 0 ≤ dK hk := by
  rw [dK_def]
  obtain ⟨u₀, hu₀⟩ := @Finset.univ_nonempty _ _ (nonempty_fin_fun hk)
  exact le_trans (abs_nonneg _) (Finset.le_sup' (fun u : Fin k → Fin n ↦
    |(parkingLaw n).real {π | ∀ r : Fin k, π (r.castLE hk) ≤ u r} -
      (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ k|) hu₀)

/-- **Prefix-length monotonicity of `d_K`**: for fixed `n`, `k ↦ d_K(k, n)` is nondecreasing
on `{0, …, n}`. -/
theorem dK_mono_left {k₁ k₂ n : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) :
    dK (hk₁₂.trans hk₂) ≤ dK hk₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hk₁0 : k₁ = 0 := by omega
    have hk₂0 : k₂ = 0 := by omega
    subst hk₁0; subst hk₂0; exact le_rfl
  · let hk₁ : k₁ ≤ n := hk₁₂.trans hk₂
    rw [dK_def, Finset.sup'_le_iff]
    intro u _
    let u' : Fin k₂ → Fin n := fun r ↦
      if h : r.1 < k₁ then u ⟨r.1, h⟩ else ⟨n - 1, by omega⟩
    have hev_eq :
        {π : Fin n → Fin n | ∀ r : Fin k₁, π (r.castLE hk₁) ≤ u r} =
        {π : Fin n → Fin n | ∀ r : Fin k₂, π (r.castLE hk₂) ≤ u' r} := by
      ext π
      simp only [Set.mem_ofPred_eq, u']
      refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
      · split_ifs with hr
        · exact h ⟨r.1, hr⟩
        · have hle : (π (r.castLE hk₂)).1 ≤ n - 1 := by omega
          exact hle
      · have hr : (r.castLE hk₁₂).1 < k₁ := r.2
        have h' := h (r.castLE hk₁₂)
        simp only [hr, ↓reduceDIte, Fin.castLE_castLE] at h'
        exact h'
    have hprod_eq :
        (∏ r : Fin k₂, (((u' r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ k₂ =
        (∏ r : Fin k₁, (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ k₁ := by
      let emb : Fin k₁ ↪ Fin k₂ := ⟨Fin.castLE hk₁₂, Fin.castLE_injective hk₁₂⟩
      let s₁ : Finset (Fin k₂) := Finset.univ.map emb
      rw [← Finset.prod_sdiff (Finset.subset_univ s₁)]
      have hpart1 : ∏ r ∈ s₁, (((u' r).1 + 1 : ℕ) : ℝ) =
          ∏ r : Fin k₁, (((u r).1 + 1 : ℕ) : ℝ) := by
        rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hr : (emb r).1 < k₁ := r.2
        simp [u', emb]
      have hpart2 : ∏ r ∈ Finset.univ \ s₁, (((u' r).1 + 1 : ℕ) : ℝ) =
          (n : ℝ) ^ (k₂ - k₁) := by
        have hconst : ∀ r ∈ Finset.univ \ s₁, (((u' r).1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
          intro r hr
          have hnot : ¬r.1 < k₁ := by
            intro hlt
            have hmem : r ∈ s₁ :=
              Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            exact (Finset.mem_sdiff.mp hr).2 hmem
          simp only [u', hnot, ↓reduceDIte]
          exact_mod_cast (by omega : n - 1 + 1 = n)
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_sdiff_of_subset
          (Finset.subset_univ s₁), Finset.card_univ, Finset.card_map, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]
      rw [hpart1, hpart2]
      have hnk : (n : ℝ) ^ k₂ = (n : ℝ) ^ k₁ * (n : ℝ) ^ (k₂ - k₁) := by
        rw [← pow_add, Nat.add_sub_of_le hk₁₂]
      have hnk_ne : (n : ℝ) ^ (k₂ - k₁) ≠ 0 := by positivity
      rw [hnk, mul_comm ((n : ℝ) ^ (k₂ - k₁)), mul_div_mul_right _ _ hnk_ne]
    rw [hev_eq, ← hprod_eq]
    exact Finset.le_sup' (fun v : Fin k₂ → Fin n ↦
      |(parkingLaw n).real {π | ∀ r : Fin k₂, π (r.castLE hk₂) ≤ v r} -
        (∏ r : Fin k₂, (((v r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ k₂|) (Finset.mem_univ u')

/-- **Domination `d_K(k, n) ≤ d_{TV}(k, n)`**: the Kolmogorov distance over coordinatewise
lower quadrants is bounded above by the total variation distance. -/
theorem dK_le_dTV {k n : ℕ} (hk : k ≤ n) : dK hk ≤ dTV hk := by
  classical
  rw [dK_def, Finset.sup'_le_iff]
  intro u _
  let Su : Finset (Fin k → Fin n) := Finset.univ.filter fun v : Fin k → Fin n ↦ ∀ r, v r ≤ u r
  have hunion : {π : Fin n → Fin n | ∀ r : Fin k, π (r.castLE hk) ≤ u r} =
      ⋃ v ∈ Su, {π : Fin n → Fin n | ∀ r : Fin k, π (r.castLE hk) = v r} := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Su, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨fun r ↦ π (r.castLE hk), h, fun _ ↦ rfl⟩, fun ⟨v, hv, hπ⟩ r ↦ hπ r ▸ hv r⟩
  have hdisj : Set.PairwiseDisjoint (Su : Set (Fin k → Fin n))
      (fun v : Fin k → Fin n ↦ {π : Fin n → Fin n | ∀ r : Fin k, π (r.castLE hk) = v r}) := by
    intro v₁ _ v₂ _ hne
    refine Set.disjoint_left.mpr fun π hπ₁ hπ₂ ↦ hne ?_
    ext r; exact congrArg Fin.val ((hπ₁ r).symm.trans (hπ₂ r))
  have hprob_sum :
      (parkingLaw n).real {π : Fin n → Fin n | ∀ r : Fin k, π (r.castLE hk) ≤ u r} =
        ∑ v ∈ Su, (parkingLaw n).real {π : Fin n → Fin n | ∀ r : Fin k, π (r.castLE hk) = v r} := by
    rw [hunion]
    exact measureReal_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.of_discrete
  have hcard_Su : (Su.card : ℝ) = ∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ) := by
    have hSu_eq : Su = Fintype.piFinset fun r : Fin k ↦ Finset.Iic (u r) := by
      ext v; simp [Su, Fintype.mem_piFinset]
    rw [hSu_eq, Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fin.card_Iic, Nat.cast_add, Nat.cast_one]
  have hunif_sum : (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ k =
      ∑ _v ∈ Su, ((n : ℝ) ^ k)⁻¹ := by
    rw [← hcard_Su, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hprob_sum, hunif_sum, ← Finset.sum_sub_distrib, dTV_def]
  calc |∑ v ∈ Su,
          ((parkingLaw n).real {π | ∀ r : Fin k, π (r.castLE hk) = v r} - ((n : ℝ) ^ k)⁻¹)|
      ≤ ∑ v ∈ Su,
          |(parkingLaw n).real {π | ∀ r : Fin k, π (r.castLE hk) = v r} - ((n : ℝ) ^ k)⁻¹| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : Fin k → Fin n,
          |(parkingLaw n).real {π | ∀ r : Fin k, π (r.castLE hk) = v r} - ((n : ℝ) ^ k)⁻¹| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Su) fun _ _ _ ↦ abs_nonneg _

/-! ### 2. Bobkov Empirical Reduction and Product Telescoping -/

/-- **Bobkov empirical reduction for `d_K(k, n)`**: for all `1 ≤ n` and `k ≤ n`,
`d_K(k, n) ≤ n⁻ᵏ max_{u : Fin k → Fin n} |E_n[∏ r, (S_{(u r).1 + 1} + (u r).1 + 1)]`
`- ∏ r, ((u r).1 + 1)| + 2k / n`. -/
theorem dK_le_max_abs_integral_prod_centeredPoissonWalk_sub_div_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n k : ℕ} (hn1 : 1 ≤ n) (hk : k ≤ n)
    {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    dK hk ≤
      (Finset.univ.sup' (@Finset.univ_nonempty _ _ (nonempty_fin_fun hk)) fun u : Fin k → Fin n ↦
        |∫ ω, (∏ r : Fin k,
            ((centeredPoissonWalk X ((u r).1 + 1) ω : ℝ) + (((u r).1 + 1 : ℕ) : ℝ)))
            ∂(P[| excursionEvent X]) -
          ∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)|) / (n : ℝ) ^ k +
      2 * (k : ℝ) / (n : ℝ) := by
  rw [dK_def, Finset.sup'_le_iff]
  intro u _
  have hbobkov :
      |(parkingLaw n).real {π | ∀ r : Fin k, π (r.castLE hk) ≤ u r} -
        ∫ π, (∏ r : Fin k, empiricalCountProp π (Set.Iic (u r))) ∂(parkingLaw n)| ≤
      2 * (k : ℝ) / (n : ℝ) :=
    (parkingLaw_exchangeable n).abs_measureReal_forall_le_sub_integral_prod_le
      (fun _ : Fin n ↦ MeasurableSet.of_discrete) hn1 hk
      (Measurable.of_discrete (f := id)).aemeasurable u
  have hemp := integral_prod_empiricalCountProp_parkingLaw_eq_walkPrefixSum u hindep hlaw
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hterm_eq :
      |∫ π, (∏ r : Fin k, empiricalCountProp π (Set.Iic (u r))) ∂(parkingLaw n) -
        (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ k| =
      |∫ ω, (∏ r : Fin k,
          ((centeredPoissonWalk X ((u r).1 + 1) ω : ℝ) + (((u r).1 + 1 : ℕ) : ℝ)))
          ∂(P[| excursionEvent X]) -
        ∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)| / (n : ℝ) ^ k := by
    rw [hemp, div_eq_mul_inv, div_eq_mul_inv, inv_pow, mul_comm ((n : ℝ) ^ k)⁻¹,
      ← sub_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pow_pos)]
    simp only [← centeredPoissonWalk_def, Nat.cast_add, Nat.cast_one]
  calc |(parkingLaw n).real {π | ∀ r : Fin k, π (r.castLE hk) ≤ u r} -
          (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ k|
      ≤ |(parkingLaw n).real {π | ∀ r : Fin k, π (r.castLE hk) ≤ u r} -
            ∫ π, (∏ r : Fin k, empiricalCountProp π (Set.Iic (u r))) ∂(parkingLaw n)| +
          |∫ π, (∏ r : Fin k, empiricalCountProp π (Set.Iic (u r))) ∂(parkingLaw n) -
            (∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ k| :=
        abs_sub_le _ _ _
    _ ≤ 2 * (k : ℝ) / (n : ℝ) +
          |∫ ω, (∏ r : Fin k,
              ((centeredPoissonWalk X ((u r).1 + 1) ω : ℝ) + (((u r).1 + 1 : ℕ) : ℝ)))
              ∂(P[| excursionEvent X]) -
            ∏ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)| / (n : ℝ) ^ k := by
        linarith [hbobkov, hterm_eq]
    _ ≤ (Finset.univ.sup' (@Finset.univ_nonempty _ _ (nonempty_fin_fun hk)) fun u' : Fin k → Fin n ↦
            |∫ ω, (∏ r : Fin k,
                ((centeredPoissonWalk X ((u' r).1 + 1) ω : ℝ) + (((u' r).1 + 1 : ℕ) : ℝ)))
                ∂(P[| excursionEvent X]) -
              ∏ r : Fin k, (((u' r).1 + 1 : ℕ) : ℝ)|) / (n : ℝ) ^ k +
          2 * (k : ℝ) / (n : ℝ) := by
        have hle := Finset.le_sup'
          (fun u' : Fin k → Fin n ↦
            |∫ ω, (∏ r : Fin k,
                ((centeredPoissonWalk X ((u' r).1 + 1) ω : ℝ) + (((u' r).1 + 1 : ℕ) : ℝ)))
                ∂(P[| excursionEvent X]) -
              ∏ r : Fin k, (((u' r).1 + 1 : ℕ) : ℝ)|)
          (Finset.mem_univ u)
        linarith [div_le_div_of_nonneg_right hle hn_pow_pos.le]

/-- **Telescoping product difference inequality**: for any `r : ℕ`, `w z : Fin r → ℂ`, and
`a b : ℝ` with `0 ≤ a`, `0 ≤ b`, `∀ i, ‖w i‖ ≤ a`, and `∀ i, ‖z i‖ ≤ b`,
`‖∏ i : Fin r, w i - ∏ i : Fin r, z i‖ ≤ ∑ i : Fin r, ‖w i - z i‖ * a ^ (r - 1 - i.1) * b ^ i.1`. -/
theorem norm_prod_sub_prod_le_sum_mul_pow {r : ℕ} (w z : Fin r → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ i, ‖w i‖ ≤ a) (hz : ∀ i, ‖z i‖ ≤ b) :
    ‖∏ i : Fin r, w i - ∏ i : Fin r, z i‖ ≤
      ∑ i : Fin r, ‖w i - z i‖ * a ^ (r - 1 - i.1) * b ^ i.1 := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hdecomp :
        w 0 * (∏ i : Fin m, w i.succ) - z 0 * (∏ i : Fin m, z i.succ) =
          (w 0 - z 0) * (∏ i : Fin m, w i.succ) +
            z 0 * (∏ i : Fin m, w i.succ - ∏ i : Fin m, z i.succ) := by
      ring
    have hprod_w : ‖∏ i : Fin m, w i.succ‖ ≤ a ^ m := by
      have hind : ∀ (d : ℕ) (f : Fin d → ℂ), (∀ i, ‖f i‖ ≤ a) → ‖∏ i : Fin d, f i‖ ≤ a ^ d := by
        intro d
        induction d with
        | zero => intro _ _; simp
        | succ d ihd =>
          intro f hf
          rw [Fin.prod_univ_succ, pow_succ']
          exact (norm_mul_le _ _).trans
            (mul_le_mul (hf 0) (ihd (fun i ↦ f i.succ) (fun i ↦ hf i.succ)) (norm_nonneg _) ha)
      exact hind m (fun i ↦ w i.succ) (fun i ↦ hw i.succ)
    have hih := ih (fun i ↦ w i.succ) (fun i ↦ z i.succ) (fun i ↦ hw i.succ) (fun i ↦ hz i.succ)
    have htail :
        b * ∑ i : Fin m, ‖w i.succ - z i.succ‖ * a ^ (m - 1 - i.1) * b ^ i.1 =
          ∑ i : Fin m, ‖w i.succ - z i.succ‖ * a ^ (m - i.succ.1) * b ^ i.succ.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : m - 1 - i.1 = m - i.succ.1 := by simp; omega
      rw [hsub, Fin.val_succ, pow_succ]
      ring
    calc ‖w 0 * (∏ i : Fin m, w i.succ) - z 0 * (∏ i : Fin m, z i.succ)‖
        = ‖(w 0 - z 0) * (∏ i : Fin m, w i.succ) +
            z 0 * (∏ i : Fin m, w i.succ - ∏ i : Fin m, z i.succ)‖ := by rw [hdecomp]
      _ ≤ ‖(w 0 - z 0) * (∏ i : Fin m, w i.succ)‖ +
            ‖z 0 * (∏ i : Fin m, w i.succ - ∏ i : Fin m, z i.succ)‖ := norm_add_le _ _
      _ ≤ ‖w 0 - z 0‖ * ‖∏ i : Fin m, w i.succ‖ +
            ‖z 0‖ * ‖∏ i : Fin m, w i.succ - ∏ i : Fin m, z i.succ‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ ≤ ‖w 0 - z 0‖ * a ^ m +
            b * ∑ i : Fin m, ‖w i.succ - z i.succ‖ * a ^ (m - 1 - i.1) * b ^ i.1 := by
          gcongr
          exact hz 0
      _ = ‖w 0 - z 0‖ * a ^ (m + 1 - 1 - (0 : Fin (m + 1)).1) * b ^ (0 : Fin (m + 1)).1 +
            ∑ i : Fin m, ‖w i.succ - z i.succ‖ * a ^ (m + 1 - 1 - i.succ.1) * b ^ i.succ.1 := by
          simp [htail]

/-- Real-valued specialization of `Papers.arxiv_2108_08661.norm_prod_sub_prod_le_sum_mul_pow`. -/
theorem abs_prod_sub_prod_le_sum_mul_pow {r : ℕ} (w z : Fin r → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ i, |w i| ≤ a) (hz : ∀ i, |z i| ≤ b) :
    |∏ i : Fin r, w i - ∏ i : Fin r, z i| ≤
      ∑ i : Fin r, |w i - z i| * a ^ (r - 1 - i.1) * b ^ i.1 := by
  have hc := norm_prod_sub_prod_le_sum_mul_pow (fun i ↦ (w i : ℂ)) (fun i ↦ (z i : ℂ)) ha hb
    (fun i ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hw i)
    (fun i ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hz i)
  have hlhs : ‖∏ i : Fin r, (w i : ℂ) - ∏ i : Fin r, (z i : ℂ)‖ =
      |∏ i : Fin r, w i - ∏ i : Fin r, z i| := by
    rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hrhs : ∑ i : Fin r, ‖(w i : ℂ) - (z i : ℂ)‖ * a ^ (r - 1 - i.1) * b ^ i.1 =
      ∑ i : Fin r, |w i - z i| * a ^ (r - 1 - i.1) * b ^ i.1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

end Papers.arxiv_2108_08661
