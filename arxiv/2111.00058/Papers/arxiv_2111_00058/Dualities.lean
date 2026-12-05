module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brindle, "Proving dualities for
   qMZVs with connected sums", arXiv:2111.00058, https://arxiv.org/abs/2111.00058. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_00058.TaylorSeries

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dualities and the $q$-Ohno Relation via Connected Sums

This module formalizes the four main theorems and concrete Bradley--Zhao example of Benjamin
Brindle's paper *Proving dualities for $q$MZVs with connected sums* (`arXiv:2111.00058`):

1. **Theorem `SZ-dual`** (`sz_duality`): for every SZ-admissible $\mathbf{k}$ and $0 < q < 1$,
   $$\zeta_q^{\mathrm{SZ}}(\mathbf{k}) = \zeta_q^{\mathrm{SZ}}(\mathbf{k}^\dagger).$$
2. **Theorem `BZ-dual`** (`bz_duality`): for every admissible $\mathbf{k}$ and $0 < q < 1$,
   $$\zeta_q^{\mathrm{BZ}}(\mathbf{k}) = \zeta_q^{\mathrm{BZ}}(\mathbf{k}^\vee).$$
   Includes the concrete Example deduction $\zeta_q^{\mathrm{BZ}}(2, 1) = \zeta_q^{\mathrm{BZ}}(3)$
   (`example_bradleyZhao_two_one`).
3. **Theorem `MZV-dual`** (`mzv_duality`): for every admissible $\mathbf{k}$,
   $$\zeta(\mathbf{k}) = \zeta(\mathbf{k}^\vee).$$
4. **Theorem `q-Ohno`** (`q_ohno_relation`): comparing $(x - 1)^c$ Taylor coefficients of
   $Z_q(\mathbf{k} - \mathbf{1}; \varnothing; x) =
   Z_q(\varnothing; \mathbf{k}^\vee - \mathbf{1}; x)$ yields, for every admissible
   $\mathbf{k}$, $c \in \mathbb{N}$, and $0 < q < 1$,
   $$\sum_{|\mathbf{c}| = c} \zeta_q^{\mathrm{BZ}}(\mathbf{k} + \mathbf{c})
     = \sum_{|\mathbf{c}| = c} \zeta_q^{\mathrm{BZ}}(\mathbf{k}^\vee + \mathbf{c}).$$

## Main declarations

- `Papers.arxiv_2111_00058.sz_duality`
- `Papers.arxiv_2111_00058.bz_duality`,
  `Papers.arxiv_2111_00058.example_bradleyZhao_two_one`
- `Papers.arxiv_2111_00058.mzv_duality`
- `Papers.arxiv_2111_00058.q_ohno_relation`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.00058`):
- Theorem `` (`main.tex:340-343`, proof `520-526`): `mzv_duality`
- Theorem `` (`main.tex:345-348`, proof `488-496`): `bz_duality`
- Theorem `` (`main.tex:350-357`, proof `543-559`): `q_ohno_relation`
- Theorem `` (`main.tex:364-367`, proof `477-482`): `sz_duality`
- Concrete Example BZ deduction (`main.tex:504`): `example_bradleyZhao_two_one`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_00058

open Filter Finset MultipleZeta TauCeti
open scoped Topology

/-! ### Dualities for SZ-$q$MZVs, BZ-$q$MZVs, and MZVs -/

/-- **Theorem `SZ-dual`**: for every SZ-admissible index $\mathbf{k}$ and $0 < q < 1$,
$$\zeta_q^{\mathrm{SZ}}(\mathbf{k}) = \zeta_q^{\mathrm{SZ}}(\mathbf{k}^\dagger).$$ -/
theorem sz_duality {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : List ℕ} (hk : IsSZAdmissible k) :
    schlesingerZudilinQMZV q k = schlesingerZudilinQMZV q (szDual k) := by
  calc
    schlesingerZudilinQMZV q k = connectedSum q k [] 0 := (connectedSum_nil_right_zero q k).symm
    _ = connectedSum q [] (szDual k) 0 :=
      connectedSum_nil_right_eq_nil_left_szDual hq0 hq1 (by norm_num) hk
    _ = connectedSum q (szDual k) [] 0 := connectedSum_comm q [] (szDual k) 0
    _ = schlesingerZudilinQMZV q (szDual k) := connectedSum_nil_right_zero q (szDual k)

private lemma map_pred_map_succ {k : List ℕ} (hpos : ∀ c ∈ k, 1 ≤ c) :
    (k.map (· - 1)).map (· + 1) = k := by
  rw [List.map_map]
  refine (List.map_congr_left fun c hc ↦ ?_).trans (List.map_id k)
  have hc1 := hpos c hc
  dsimp only [Function.comp_def, id_eq]
  omega

/-- **Theorem `BZ-dual`**: for every admissible index $\mathbf{k}$ and $0 < q < 1$,
$$\zeta_q^{\mathrm{BZ}}(\mathbf{k}) = \zeta_q^{\mathrm{BZ}}(\mathbf{k}^\vee).$$ -/
theorem bz_duality {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : List ℕ} (hk : IsAdmissible k) :
    bradleyZhaoQMZV q k = bradleyZhaoQMZV q (mzvDual k) := by
  have hk_sz : IsSZAdmissible (k.map (· - 1)) := (isSZAdmissible_map_pred_iff hk.pos).mpr hk
  have h1 : Tendsto (fun x : ℝ ↦ connectedSum q (k.map (· - 1)) [] x) (𝓝[<] 1)
      (𝓝 (bradleyZhaoQMZV q k)) := by
    simpa [map_pred_map_succ hk.pos] using tendsto_connectedSum_nil_right_one hq0 hq1 hk_sz
  have h2 : Tendsto (fun x : ℝ ↦ connectedSum q (szDual (k.map (· - 1))) [] x) (𝓝[<] 1)
      (𝓝 (bradleyZhaoQMZV q (mzvDual k))) := by
    simpa [← mzvDual_def] using
      tendsto_connectedSum_nil_right_one hq0 hq1 (isSZAdmissible_szDual hk_sz)
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hgt : ∀ᶠ x in 𝓝[<] (1 : ℝ), (-1 : ℝ) < x :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (-1 : ℝ) < 1))
    have hlt : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < 1 := eventually_nhdsWithin_of_forall fun _ hx ↦ hx
    exact hgt.and hlt
  have hcongr : (fun x : ℝ ↦ connectedSum q (k.map (· - 1)) [] x) =ᶠ[𝓝[<] (1 : ℝ)]
      fun x : ℝ ↦ connectedSum q (szDual (k.map (· - 1))) [] x := by
    refine hev.mono fun x hx ↦ ?_
    have hx_abs : |x| < 1 := abs_lt.mpr hx
    exact (connectedSum_nil_right_eq_nil_left_szDual hq0 hq1 hx_abs hk_sz).trans
      (connectedSum_comm q [] _ x)
  exact tendsto_nhds_unique h1 (h2.congr' hcongr.symm)

/-- Concrete Example deduction (`main.tex:504`):
$\zeta_q^{\mathrm{BZ}}(2, 1) = \zeta_q^{\mathrm{BZ}}(3)$ via the connected-sum transport chain
$Z_q((1, 0); \varnothing; x) = Z_q(\varnothing; (2); x)$ as $x \to 1^-$. -/
theorem example_bradleyZhao_two_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    bradleyZhaoQMZV q [2, 1] = bradleyZhaoQMZV q [3] := by
  have hk10 : IsSZAdmissible [1, 0] := (isSZAdmissible_cons 1 [0]).mpr le_rfl
  have hk2 : IsSZAdmissible [2] := (isSZAdmissible_cons 2 []).mpr (by omega)
  have h1 : Tendsto (fun x : ℝ ↦ connectedSum q [1, 0] [] x) (𝓝[<] 1)
      (𝓝 (bradleyZhaoQMZV q [2, 1])) := by
    simpa using tendsto_connectedSum_nil_right_one hq0 hq1 hk10
  have h2 : Tendsto (fun x : ℝ ↦ connectedSum q [2] [] x) (𝓝[<] 1)
      (𝓝 (bradleyZhaoQMZV q [3])) := by
    simpa using tendsto_connectedSum_nil_right_one hq0 hq1 hk2
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 :=
    Filter.Eventually.and (nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
      (eventually_nhdsWithin_of_forall fun _ hx ↦ hx)
  have hcongr : (fun x : ℝ ↦ connectedSum q [1, 0] [] x) =ᶠ[𝓝[<] (1 : ℝ)]
      fun x : ℝ ↦ connectedSum q [2] [] x := by
    refine hev.mono fun x hx ↦ ?_
    have hc := example_connectedSum_one_zero hq0 hq1 (abs_lt.mpr hx)
    exact (hc.1.trans (hc.2.1.trans hc.2.2.1)).trans (connectedSum_comm q [] [2] x)
  exact tendsto_nhds_unique h1 (h2.congr' hcongr.symm)

/-- **Theorem `MZV-dual`**: for every admissible index $\mathbf{k}$,
$$\zeta(\mathbf{k}) = \zeta(\mathbf{k}^\vee).$$ -/
theorem mzv_duality {k : List ℕ} (hk : IsAdmissible k) :
    multipleZeta k = multipleZeta (mzvDual k) := by
  have h1 := tendsto_bradleyZhaoQMZV_multipleZeta hk
  have h2 := tendsto_bradleyZhaoQMZV_multipleZeta (isAdmissible_mzvDual hk)
  have hev : ∀ᶠ q in 𝓝[<] (1 : ℝ), q ∈ Set.Ioo (0 : ℝ) 1 :=
    Filter.Eventually.and (nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one))
      (eventually_nhdsWithin_of_forall fun _ hq ↦ hq)
  have hcongr : (fun q : ℝ ↦ (1 - q) ^ k.sum * bradleyZhaoQMZV q k) =ᶠ[𝓝[<] (1 : ℝ)]
      fun q : ℝ ↦ (1 - q) ^ (mzvDual k).sum * bradleyZhaoQMZV q (mzvDual k) := by
    refine hev.mono fun q ⟨hq0, hq1⟩ ↦ ?_
    dsimp only
    rw [sum_mzvDual hk, bz_duality hq0 hq1 hk]
  exact tendsto_nhds_unique h1 (h2.congr' hcongr.symm)

/-! ### Coefficient Uniqueness and Theorem `q-Ohno` -/

private lemma taylor_coeff_eq_of_eq_on_Ioo {A B : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hA : Summable fun n ↦ |A n| * δ ^ n) (hB : Summable fun n ↦ |B n| * δ ^ n)
    (heq : ∀ t ∈ Set.Ioo (-δ) 0, (∑' n : ℕ, A n * t ^ n) = ∑' n : ℕ, B n * t ^ n) :
    ∀ n : ℕ, A n = B n := by
  let D : ℕ → ℝ := fun n ↦ A n - B n
  have hD_sum : Summable fun n ↦ |D n| * δ ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hδ.le _))
      (fun n ↦ ?_) (hA.add hB)
    have htri : |A n - B n| ≤ |A n| + |B n| := abs_sub _ _
    calc
      |D n| * δ ^ n ≤ (|A n| + |B n|) * δ ^ n :=
        mul_le_mul_of_nonneg_right htri (pow_nonneg hδ.le n)
      _ = |A n| * δ ^ n + |B n| * δ ^ n := add_mul _ _ _
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    have hD_ne : D n ≠ 0 := sub_ne_zero.mpr hne
    have hD_pos : 0 < |D n| := abs_pos.mpr hD_ne
    have hS_sum : Summable fun k : ℕ ↦ |D (n + 1 + k)| * δ ^ (k + 1) := by
      have hshift := (summable_nat_add_iff (n + 1)).mpr hD_sum
      have hmul := hshift.mul_right (δ ^ n)⁻¹
      refine hmul.congr fun k ↦ ?_
      have hpow_eq : δ ^ (k + (n + 1)) = δ ^ (k + 1) * δ ^ n := by
        rw [← pow_add]
        congr 1
        omega
      rw [show k + (n + 1) = n + 1 + k from by omega] at hpow_eq ⊢
      rw [hpow_eq]
      field_simp [(pow_pos hδ n).ne']
    let S : ℝ := ∑' k : ℕ, |D (n + 1 + k)| * δ ^ (k + 1)
    have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hδ.le _)
    let u : ℝ := min (δ / 2) (δ * |D n| / (2 * (S + 1)))
    have hu_pos : 0 < u := lt_min (half_pos hδ) (by positivity)
    have hu_lt_δ : u < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hu_le_bound : u ≤ δ * |D n| / (2 * (S + 1)) := min_le_right _ _
    let t : ℝ := -u
    have ht_mem : t ∈ Set.Ioo (-δ) 0 := ⟨by linarith, by linarith⟩
    have ht_abs : |t| = u := by simp [t, abs_of_pos hu_pos]
    have ht_ne : t ≠ 0 := neg_ne_zero.mpr hu_pos.ne'
    have hAt_sum : Summable fun m : ℕ ↦ A m * t ^ m := by
      refine Summable.of_norm_bounded hA fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, ht_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu_lt_δ.le m) (abs_nonneg _)
    have hBt_sum : Summable fun m : ℕ ↦ B m * t ^ m := by
      refine Summable.of_norm_bounded hB fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, ht_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu_lt_δ.le m) (abs_nonneg _)
    have hDt_zero : (∑' m : ℕ, D m * t ^ m) = 0 := by
      have hsub := hAt_sum.tsum_sub hBt_sum
      simp_rw [← sub_mul] at hsub
      dsimp only [D]
      rw [hsub, heq t ht_mem, sub_self]
    have hDt_sum : Summable fun m : ℕ ↦ D m * t ^ m := by
      simpa [D, sub_mul] using hAt_sum.sub hBt_sum
    have hsplit := hDt_sum.sum_add_tsum_nat_add n
    have hpref_zero : (∑ i ∈ Finset.range n, D i * t ^ i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [D, ih i (Finset.mem_range.mp hi), sub_self, zero_mul]
    rw [hpref_zero, zero_add, hDt_zero] at hsplit
    have htail_sum : Summable fun k : ℕ ↦ D (n + k) * t ^ k := by
      have hs := ((summable_nat_add_iff n).mpr hDt_sum).mul_right (t ^ n)⁻¹
      refine hs.congr fun k ↦ ?_
      rw [add_comm k n, pow_add]
      field_simp [pow_ne_zero n ht_ne]
    have hdiv : (∑' k : ℕ, D (n + k) * t ^ k) = 0 := by
      have hfactor : (∑' k : ℕ, D (k + n) * t ^ (k + n)) =
          t ^ n * ∑' k : ℕ, D (n + k) * t ^ k := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [add_comm k n, pow_add]
        ring
      rw [hfactor, mul_eq_zero] at hsplit
      exact hsplit.resolve_left (pow_ne_zero n ht_ne)
    have hzero_add := htail_sum.tsum_eq_zero_add
    rw [hdiv, add_zero, pow_zero, mul_one] at hzero_add
    have hDn_eq : D n = -∑' k : ℕ, D (n + 1 + k) * t ^ (k + 1) := by
      have hcongr : (∑' k : ℕ, D (n + (k + 1)) * t ^ (k + 1)) =
          ∑' k : ℕ, D (n + 1 + k) * t ^ (k + 1) :=
        tsum_congr fun k ↦ by rw [show n + (k + 1) = n + 1 + k by omega]
      rw [hcongr] at hzero_add
      linarith
    have htail_norm : Summable fun k : ℕ ↦ ‖D (n + 1 + k) * t ^ (k + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (hS_sum.mul_left (u / δ))
      rw [Real.norm_eq_abs, abs_mul, abs_pow, ht_abs, pow_succ, pow_succ δ k]
      have hk_le : u ^ k ≤ δ ^ k := pow_le_pow_left₀ hu_pos.le hu_lt_δ.le k
      calc
        |D (n + 1 + k)| * (u ^ k * u)
            ≤ |D (n + 1 + k)| * (δ ^ k * u) := by gcongr
        _ = (u / δ) * (|D (n + 1 + k)| * (δ ^ k * δ)) := by
            field_simp [hδ.ne']
    have hbound : |D n| ≤ (u / δ) * S := by
      calc
        |D n| = ‖∑' k : ℕ, D (n + 1 + k) * t ^ (k + 1)‖ := by
          rw [hDn_eq, abs_neg, ← Real.norm_eq_abs]
        _ ≤ ∑' k : ℕ, ‖D (n + 1 + k) * t ^ (k + 1)‖ := norm_tsum_le_tsum_norm htail_norm
        _ ≤ ∑' k : ℕ, (u / δ) * (|D (n + 1 + k)| * δ ^ (k + 1)) := by
          refine htail_norm.tsum_le_tsum (fun k ↦ ?_) (hS_sum.mul_left (u / δ))
          rw [Real.norm_eq_abs, abs_mul, abs_pow, ht_abs, pow_succ, pow_succ δ k]
          have hk_le : u ^ k ≤ δ ^ k := pow_le_pow_left₀ hu_pos.le hu_lt_δ.le k
          calc
            |D (n + 1 + k)| * (u ^ k * u)
                ≤ |D (n + 1 + k)| * (δ ^ k * u) := by gcongr
            _ = (u / δ) * (|D (n + 1 + k)| * (δ ^ k * δ)) := by
                field_simp [hδ.ne']
        _ = (u / δ) * S := tsum_mul_left
    have hcontr : (u / δ) * S ≤ |D n| / 2 := by
      have h1 : u / δ ≤ |D n| / (2 * (S + 1)) := by
        rw [div_le_iff₀ hδ]
        calc
          u ≤ δ * |D n| / (2 * (S + 1)) := hu_le_bound
          _ = |D n| / (2 * (S + 1)) * δ := by ring
      have h2 : |D n| / (2 * (S + 1)) * S ≤ |D n| / 2 := by
        have hS1 : S ≤ S + 1 := by linarith
        have hS1_ne : S + 1 ≠ 0 := by linarith
        calc
          |D n| / (2 * (S + 1)) * S = (|D n| / 2) * (S / (S + 1)) := by
            field_simp [hS1_ne]
          _ ≤ (|D n| / 2) * 1 := by
            gcongr
            exact (div_le_one (by linarith)).mpr hS1
          _ = |D n| / 2 := mul_one _
      exact (mul_le_mul_of_nonneg_right h1 hS_nn).trans h2
    linarith

/-- **Theorem `q-Ohno`** (`OT`, proved via connected sums in `main.tex:537-559`):
for every admissible index $\mathbf{k} = (k_1, \dots, k_r)$, every $c \in \mathbb{N}$, and
$0 < q < 1$,
$$\sum_{|\mathbf{d}| = c} \zeta_q^{\mathrm{BZ}}(\mathbf{k} + \mathbf{d})
  = \sum_{|\mathbf{d}| = c} \zeta_q^{\mathrm{BZ}}(\mathbf{k}^\vee + \mathbf{d}).$$ -/
theorem q_ohno_relation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : List ℕ}
    (hk : IsAdmissible k) (c : ℕ) :
    (∑ d ∈ compositionFinset k.length c, bradleyZhaoQMZV q (addIndex k d)) =
      ∑ d ∈ compositionFinset (mzvDual k).length c,
        bradleyZhaoQMZV q (addIndex (mzvDual k) d) := by
  have hk_dual : IsAdmissible (mzvDual k) := isAdmissible_mzvDual hk
  have hk_sz : IsSZAdmissible (k.map (· - 1)) := (isSZAdmissible_map_pred_iff hk.pos).mpr hk
  have hkd_sz : IsSZAdmissible ((mzvDual k).map (· - 1)) :=
    (isSZAdmissible_map_pred_iff hk_dual.pos).mpr hk_dual
  let δ₀ : ℝ := (1 - q) / (2 * q)
  let δ : ℝ := min 1 δ₀
  have hδ₀_pos : 0 < δ₀ := div_pos (sub_pos.mpr hq1) (by positivity)
  have hδ_pos : 0 < δ := lt_min zero_lt_one hδ₀_pos
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_right _ _
  have hA_sum : Summable fun n : ℕ ↦ |taylorCoeff q 1 (k.map (· - 1)) n| * δ ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hδ_pos.le _))
      (fun n ↦ ?_) (summable_taylorCoeff_mul_pow hq0 hq1 le_rfl hk_sz)
    rw [← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hδ_le_δ₀ n) (norm_nonneg _)
  have hB_sum : Summable fun n : ℕ ↦ |taylorCoeff q 1 ((mzvDual k).map (· - 1)) n| * δ ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hδ_pos.le _))
      (fun n ↦ ?_) (summable_taylorCoeff_mul_pow hq0 hq1 le_rfl hkd_sz)
    rw [← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hδ_le_δ₀ n) (norm_nonneg _)
  have heq : ∀ t ∈ Set.Ioo (-δ) 0,
      (∑' n : ℕ, taylorCoeff q 1 (k.map (· - 1)) n * t ^ n) =
        ∑' n : ℕ, taylorCoeff q 1 ((mzvDual k).map (· - 1)) n * t ^ n := by
    intro t ⟨ht_lo, ht_hi⟩
    have hx_abs : |1 + t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hxa : |(1 + t) - 1| ≤ δ₀ := by
      rw [add_sub_cancel_left, abs_of_neg ht_hi]
      linarith
    have hL := connectedSum_taylor_at hq0 hq1 le_rfl hx_abs hxa hk_sz
    have hR := connectedSum_taylor_at hq0 hq1 le_rfl hx_abs hxa hkd_sz
    simp only [add_sub_cancel_left] at hL hR
    rw [← hL, ← hR]
    calc
      connectedSum q (k.map (· - 1)) [] (1 + t)
          = connectedSum q [] (szDual (k.map (· - 1))) (1 + t) :=
        connectedSum_nil_right_eq_nil_left_szDual hq0 hq1 hx_abs hk_sz
      _ = connectedSum q (szDual (k.map (· - 1))) [] (1 + t) :=
        connectedSum_comm q [] _ (1 + t)
      _ = connectedSum q ((mzvDual k).map (· - 1)) [] (1 + t) := by rw [szDual_map_pred]
  have hcoeff := taylor_coeff_eq_of_eq_on_Ioo hδ_pos hA_sum hB_sum heq c
  simpa [taylorCoeff_one_pred q hk.pos c, taylorCoeff_one_pred q hk_dual.pos c] using hcoeff

end Papers.arxiv_2111_00058
