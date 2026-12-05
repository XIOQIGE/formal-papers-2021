module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "Bressoud's identities
   for even moduli. New companions and related positivity results", arXiv:2111.13994,
   https://arxiv.org/abs/2111.13994, DOI: https://doi.org/10.1016/j.disc.2022.113104. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.BressoudLimits
public import Papers.arxiv_2111_13994.Transformations

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Unrestricted Bilateral Analytic Limits for Positivity-Preserving Transformations

This module formalizes the $L \to \infty$ analytic dominated-convergence transformations from
Sections 1 and 2 of Alexander Berkovich, *Bressoud's identities for even moduli. New companions and
related positivity results*, `arXiv:2111.13994` (`main.tex`) under
standard Lean axioms.

## Main declarations

- **Section 1 analytic limits**:
  - `Papers.arxiv_2111_13994.tendsto_qBinom_limit`,
    `Papers.arxiv_2111_13994.tendsto_qBinom_double_limit`,
    `Papers.arxiv_2111_13994.jacobi_triple_product_sq_eq`,
    `Papers.arxiv_2111_13994.tendsto_qTrinom_limit`: Section 1 limiting identities
    `\eqref{1.10}`, `\eqref{1.11}`, `\eqref{1.14JTP}`, and `\eqref{1.15}` over any complete normed
    field with $\lVert q \rVert < 1$.
- **Section 2 unrestricted bilateral analytic limits**:
  - `Papers.arxiv_2111_13994.summable_cTransform_finsum`,
    `Papers.arxiv_2111_13994.tsum_cTransform_finsum_eq`,
    `Papers.arxiv_2111_13994.tsum_cTransform_finsum_iter_eq`: bilateral analytic
    $C$-transformation series (`\eqref{2.i6i}`).
  - `Papers.arxiv_2111_13994.summable_wTransform_finsum`,
    `Papers.arxiv_2111_13994.tsum_wTransform_finsum_eq`,
    `Papers.arxiv_2111_13994.tsum_wTransform_finsum_iter_eq`: bilateral analytic
    $W$-transformation series (`\eqref{2.i63i}`).
  - `Papers.arxiv_2111_13994.summable_oTransform_finsum`,
    `Papers.arxiv_2111_13994.tsum_oTransform_finsum_eq`,
    `Papers.arxiv_2111_13994.tsum_oTransform_finsum_iter_eq`: bilateral analytic
    $O$-transformation series (`\eqref{2.i65i}`).
  - `Papers.arxiv_2111_13994.summable_parityKernel_finsum`,
    `Papers.arxiv_2111_13994.tsum_parityKernel_finsum_eq`,
    `Papers.arxiv_2111_13994.tsum_parityKernel_finsum_iter_eq`: bilateral analytic
    parity-dispatch kernel series for $\Delta < v$.

## Source correspondence

Coverage of `main.tex` (`arXiv:2111.13994`) Sections 1–2:
- `\eqref{1.10}` (`line 255`): `Papers.arxiv_2111_13994.tendsto_qBinom_limit`.
- `\eqref{1.11}` (`line 259`): `Papers.arxiv_2111_13994.tendsto_qBinom_double_limit`.
- `\eqref{1.14JTP}` (`line 271`): `Papers.arxiv_2111_13994.jacobi_triple_product_sq_eq`.
- `\eqref{1.15}` (`line 276`): `Papers.arxiv_2111_13994.tendsto_qTrinom_limit`.
- `\eqref{2.i6i}` (`line 325`): `Papers.arxiv_2111_13994.summable_cTransform_finsum`,
  `Papers.arxiv_2111_13994.tsum_cTransform_finsum_eq`,
  `Papers.arxiv_2111_13994.tsum_cTransform_finsum_iter_eq`.
- `\eqref{2.i63i}` (`line 358`): `Papers.arxiv_2111_13994.summable_wTransform_finsum`,
  `Papers.arxiv_2111_13994.tsum_wTransform_finsum_eq`,
  `Papers.arxiv_2111_13994.tsum_wTransform_finsum_iter_eq`.
- `\eqref{2.i65i}` (`line 394`): `Papers.arxiv_2111_13994.summable_oTransform_finsum`,
  `Papers.arxiv_2111_13994.tsum_oTransform_finsum_eq`,
  `Papers.arxiv_2111_13994.tsum_oTransform_finsum_iter_eq`.
- Analytic parity-dispatch limit (`lines 206–213`, `241–249`, `398–400`, `728–730`):
  `Papers.arxiv_2111_13994.summable_parityKernel_finsum`,
  `Papers.arxiv_2111_13994.tsum_parityKernel_finsum_eq`,
  `Papers.arxiv_2111_13994.tsum_parityKernel_finsum_iter_eq`.

## Formalization Notes

None (in `\eqref{1.14JTP}`, the quotient $q / z$ implicitly requires $z \ne 0$, made explicit in
`Papers.arxiv_2111_13994.jacobi_triple_product_sq_eq`).
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue QSeries

/-! ### Section 1 preliminary analytic limits -/

section PreliminaryAnalyticLimits

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Fixed-column $q$-binomial limit $\lim_{L \to \infty} \binom{L}{m}_q = (q; q)_m^{-1}$ over any
complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem tendsto_qBinom_limit {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    Filter.Tendsto (fun L : ℕ ↦ qBinom q L m) Filter.atTop
      (nhds (TauCeti.qPochhammer q q m)⁻¹) :=
  tendsto_qBinom_atTop hq m

/-- Double $q$-binomial limit $\lim_{L, M \to \infty} \binom{L + M}{L}_q = (q; q)_\infty^{-1}$
over any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem tendsto_qBinom_double_limit {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ qBinom q (p.1 + p.2) p.1)
      (Filter.atTop ×ˢ Filter.atTop) (nhds (TauCeti.qPochhammerInf q q)⁻¹) :=
  tendsto_qBinom_add_atTop hq

/-- Square-base Jacobi triple product $\sum_{j \in \mathbb{Z}} (-1)^j z^j q^{j^2} =
(q^2; q^2)_\infty (q / z; q^2)_\infty (z q; q^2)_\infty$ over any complete normed field `𝕜` for
$\lVert q \rVert < 1$ and $z \ne 0$. -/
theorem jacobi_triple_product_sq_eq {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' j : ℤ, (-1 : 𝕜) ^ j * z ^ j * q ^ (j ^ 2)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q / z) (q ^ 2) *
        TauCeti.qPochhammerInf (z * q) (q ^ 2) :=
  tsum_jacobi_triple_product_sq hq hz

/-- Trinomial factor limit $\lim_{L \to \infty} \binom{L}{m}_q \binom{L - m}{n}_q =
((q; q)_m (q; q)_n)^{-1}$ over any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem tendsto_qTrinom_limit {q : 𝕜} (hq : ‖q‖ < 1) (m n : ℕ) :
    Filter.Tendsto (fun L : ℕ ↦ qTrinomPair q L m n) Filter.atTop
      (nhds (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q n)⁻¹) :=
  tendsto_qTrinomPair_atTop hq m n

end PreliminaryAnalyticLimits

/-! ### Unrestricted bilateral analytic limits for $C$, $W$, $O$, and parity transformations -/

section BilateralTanneryLimits

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private theorem bilateral_kernel_tannery_master {q : 𝕜} (hq : ‖q‖ < 1)
    (e : ℕ → ℕ → ℕ) (s : ℕ → ℕ) (u : ℕ → ℤ) (v : ℕ → ℤ → ℤ)
    (E : ℤ → ℕ) (k₀ : ℤ → ℕ) (cK : ℕ) (c₁ : ℤ) (c₂ : ℤ → ℤ) (R_bd : ℕ → ℕ)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ E j)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (u k) (v k j))
    (hv_zero : ∀ k j, k < k₀ j → qBinomZ q (u k) (v k j) = 0)
    (hk₀_mem : ∀ k j, k₀ j ≤ k → j ∈ Finset.Icc (-((k + cK : ℕ) : ℤ)) ((k + cK : ℕ) : ℤ))
    (hexp : ∀ m k j, k₀ j ≤ k → E j + m + (k - k₀ j) ≤ e m k)
    (hrhs_zero : ∀ L j, j ∉ Finset.Icc (-(R_bd L : ℤ)) (R_bd L : ℤ) →
      qBinomZ q (2 * (L : ℤ) + c₁) ((L : ℤ) + c₂ j) = 0)
    (hfin : ∀ L : ℕ,
      ∑ k ∈ Finset.range (L + 1),
        (∑ m ∈ Finset.range (L + 1), q ^ e m k * qTrinomPair q L m (s k)) * F k =
      ∑ᶠ j : ℤ,
        α j * q ^ E j * qBinomZ q (2 * (L : ℤ) + c₁) ((L : ℤ) + c₂ j)) :
    Summable (fun p : ℕ × ℕ ↦
      ‖q ^ e p.1 p.2 * (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (s p.2))⁻¹ *
        F p.2‖) ∧
    (∑' p : ℕ × ℕ,
      q ^ e p.1 p.2 * (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (s p.2))⁻¹ *
        F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ * ∑' j : ℤ, α j * q ^ E j := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_inv_qPochhammer_le hq
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := exists_norm_qBinomZ_le hq
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := exists_norm_qTrinomPair_le hq
  let r : ℝ := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  let a : ℤ → ℝ := fun j ↦ ‖α j‖ * r ^ E j
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
  let S : ℕ → Finset ℤ := fun k ↦
    (Finset.Icc (-((k + cK : ℕ) : ℤ)) ((k + cK : ℕ) : ℤ)).filter fun j ↦ k₀ j ≤ k
  let w : ℕ → ℝ := fun k ↦ ∑ j ∈ S k, a j * r ^ (k - k₀ j)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_nn j) (pow_nonneg hr0 _)
  have hF_sum : ∀ k : ℕ, F k = ∑ j ∈ S k, α j * qBinomZ q (u k) (v k j) := fun k ↦ by
    rw [hF k]
    refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
    rw [Function.mem_support] at hj
    by_contra hnot
    have hnot' : j ∉ S k := by simpa using hnot
    have hlt : k < k₀ j := by
      by_contra hge
      exact hnot' (Finset.mem_filter.mpr ⟨hk₀_mem k j (not_lt.mp hge), not_lt.mp hge⟩)
    exact hj (by rw [hv_zero k j hlt, mul_zero])
  have hF_bound : ∀ m k : ℕ, r ^ e m k * ‖F k‖ ≤ B₀ * r ^ m * w k := fun m k ↦ by
    rw [hF_sum k]
    calc
      r ^ e m k * ‖∑ j ∈ S k, α j * qBinomZ q (u k) (v k j)‖
          ≤ r ^ e m k * ∑ j ∈ S k, ‖α j‖ * B₀ := by
            gcongr
            refine (norm_sum_le _ _).trans ?_
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hB₀ (u k) (v k j)) (norm_nonneg _)
      _ = B₀ * ∑ j ∈ S k, r ^ e m k * ‖α j‖ := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ B₀ * ∑ j ∈ S k, (r ^ E j * r ^ m * r ^ (k - k₀ j)) * ‖α j‖ := by
            gcongr with j hj
            have hkj : k₀ j ≤ k := (Finset.mem_filter.mp hj).2
            have hp := pow_le_pow_of_le_one hr0 hq.le (hexp m k j hkj)
            simpa only [pow_add] using hp
      _ = B₀ * r ^ m * w k := by
            dsimp [w, a]
            rw [mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hw_summ : Summable w := by
    have hgeom := summable_geometric_of_lt_one hr0 hq
    let G : ℝ := ∑' d : ℕ, r ^ d
    have hG_nn : 0 ≤ G := tsum_nonneg fun d ↦ pow_nonneg hr0 d
    refine summable_of_sum_range_le hw_nn (c := (∑' j : ℤ, a j) * G) fun N ↦ ?_
    let J_N : Finset ℤ := Finset.Icc (-((N + cK : ℕ) : ℤ)) ((N + cK : ℕ) : ℤ)
    have hrewrite_w : ∀ k ∈ Finset.range N,
        w k = ∑ j ∈ J_N, if k₀ j ≤ k then a j * r ^ (k - k₀ j) else 0 := fun k hk ↦ by
      have hkN : k ≤ N := (Finset.mem_range.mp hk).le
      dsimp [w]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [S, J_N, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨by omega, by omega⟩, h3⟩
      · rintro ⟨_, h3⟩
        exact ⟨Finset.mem_Icc.mp (hk₀_mem k j h3), h3⟩
    rw [Finset.sum_congr rfl hrewrite_w, Finset.sum_comm]
    calc
      ∑ j ∈ J_N, ∑ k ∈ Finset.range N, (if k₀ j ≤ k then a j * r ^ (k - k₀ j) else 0)
          ≤ ∑ j ∈ J_N, a j * G := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (ha_nn j)
            let K_j := (Finset.range N).filter fun k ↦ k₀ j ≤ k
            let T_j := K_j.image fun k ↦ k - k₀ j
            have himg : ∑ d ∈ T_j, r ^ d = ∑ k ∈ K_j, r ^ (k - k₀ j) :=
              Finset.sum_image fun x hx y hy hxy ↦ by
                have hx' := (Finset.mem_filter.mp hx).2
                have hy' := (Finset.mem_filter.mp hy).2
                omega
            rw [← himg]
            exact hgeom.sum_le_tsum T_j fun d _ ↦ pow_nonneg hr0 d
      _ = (∑ j ∈ J_N, a j) * G := (Finset.sum_mul J_N a G).symm
      _ ≤ (∑' j : ℤ, a j) * G :=
            mul_le_mul_of_nonneg_right (hα.sum_le_tsum J_N fun j _ ↦ ha_nn j) hG_nn
  have hdom_summ : Summable fun p : ℕ × ℕ ↦ r ^ p.1 * w p.2 := by
    have h1 : Summable fun m : ℕ ↦ ‖r ^ m‖ :=
      (summable_geometric_of_lt_one hr0 hq).congr fun m ↦
        (Real.norm_of_nonneg (pow_nonneg hr0 m)).symm
    have h2 : Summable fun k : ℕ ↦ ‖w k‖ :=
      hw_summ.congr fun k ↦ (Real.norm_of_nonneg (hw_nn k)).symm
    exact summable_mul_of_summable_norm h1 h2
  have hsumm_inf : Summable fun p : ℕ × ℕ ↦
      ‖q ^ e p.1 p.2 * (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (s p.2))⁻¹ *
        F p.2‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hdom_summ.mul_left (C * C * B₀))
    rw [norm_mul, norm_mul, norm_pow, mul_inv, norm_mul]
    calc
      r ^ e p.1 p.2 *
            (‖(TauCeti.qPochhammer q q p.1)⁻¹‖ * ‖(TauCeti.qPochhammer q q (s p.2))⁻¹‖) * ‖F p.2‖
          ≤ r ^ e p.1 p.2 * (C * C) * ‖F p.2‖ := by
            gcongr
            · exact hC p.1
            · exact hC (s p.2)
      _ = (C * C) * (r ^ e p.1 p.2 * ‖F p.2‖) := by ring
      _ ≤ (C * C) * (B₀ * r ^ p.1 * w p.2) :=
            mul_le_mul_of_nonneg_left (hF_bound p.1 p.2) (by positivity)
      _ = (C * C * B₀) * (r ^ p.1 * w p.2) := by ring
  let g : ℕ → ℕ × ℕ → 𝕜 := fun L p ↦
    if p.1 ≤ L ∧ p.2 ≤ L then q ^ e p.1 p.2 * qTrinomPair q L p.1 (s p.2) * F p.2
    else 0
  have hlhs_tendsto :
      Filter.Tendsto
        (fun L : ℕ ↦ ∑ k ∈ Finset.range (L + 1),
          (∑ m ∈ Finset.range (L + 1), q ^ e m k * qTrinomPair q L m (s k)) * F k)
        Filter.atTop
        (nhds (∑' p : ℕ × ℕ,
          q ^ e p.1 p.2 * (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (s p.2))⁻¹ *
            F p.2)) := by
    have hrew : ∀ L : ℕ,
        (∑ k ∈ Finset.range (L + 1),
          (∑ m ∈ Finset.range (L + 1), q ^ e m k * qTrinomPair q L m (s k)) * F k) =
        ∑' p : ℕ × ℕ, g L p := fun L ↦ by
      rw [tsum_eq_sum (s := Finset.range (L + 1) ×ˢ Finset.range (L + 1))]
      · rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmL : m ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [g, hmL, hkL]
      · intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        simp [g, show ¬ (p.1 ≤ L ∧ p.2 ≤ L) by omega]
    simp_rw [hrew]
    refine tendsto_tsum_of_dominated_convergence (hdom_summ.mul_left (B₁ * B₀)) (fun p ↦ ?_) ?_
    · have htr := ((tendsto_const_nhds (x := q ^ e p.1 p.2)).mul
        (tendsto_qTrinomPair_atTop hq p.1 (s p.2))).mul_const (F p.2)
      refine htr.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (max p.1 p.2)] with L hL
      simp [g, le_trans (le_max_left _ _) hL, le_trans (le_max_right _ _) hL]
    · refine Filter.Eventually.of_forall fun L p ↦ ?_
      dsimp only [g]
      split_ifs
      · rw [norm_mul, norm_mul, norm_pow]
        calc
          r ^ e p.1 p.2 * ‖qTrinomPair q (L : ℤ) (p.1 : ℤ) (s p.2 : ℤ)‖ * ‖F p.2‖
              ≤ r ^ e p.1 p.2 * B₁ * ‖F p.2‖ := by
                gcongr
                exact hB₁ (L : ℤ) (p.1 : ℤ) (s p.2 : ℤ)
          _ = B₁ * (r ^ e p.1 p.2 * ‖F p.2‖) := by ring
          _ ≤ B₁ * (B₀ * r ^ p.1 * w p.2) :=
                mul_le_mul_of_nonneg_left (hF_bound p.1 p.2) hB₁_pos.le
          _ = (B₁ * B₀) * (r ^ p.1 * w p.2) := by ring
      · rw [norm_zero]; positivity
  let h_rhs : ℕ → ℤ → 𝕜 := fun L j ↦
    α j * q ^ E j * qBinomZ q (2 * (L : ℤ) + c₁) ((L : ℤ) + c₂ j)
  have hrhs_tendsto :
      Filter.Tendsto
        (fun L : ℕ ↦ ∑ᶠ j : ℤ, h_rhs L j)
        Filter.atTop
        (nhds ((TauCeti.qPochhammerInf q q)⁻¹ * ∑' j : ℤ, α j * q ^ E j)) := by
    have hrew_rhs : ∀ L : ℕ, (∑ᶠ j : ℤ, h_rhs L j) = ∑' j : ℤ, h_rhs L j := fun L ↦ by
      let I_L := Finset.Icc (-(R_bd L : ℤ)) (R_bd L : ℤ)
      have hsub : Function.support (h_rhs L) ⊆ (I_L : Set ℤ) := fun j hj ↦ by
        rw [Function.mem_support] at hj
        by_contra hnot
        have hnot' : j ∉ I_L := by simpa using hnot
        exact hj (by dsimp [h_rhs]; rw [hrhs_zero L j hnot', mul_zero])
      rw [finsum_eq_sum_of_support_subset _ hsub, tsum_eq_sum (s := I_L)]
      intro j hj
      dsimp [h_rhs]; rw [hrhs_zero L j hj, mul_zero]
    simp_rw [hrew_rhs]
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop) (f := h_rhs)
      (g := fun j ↦ (TauCeti.qPochhammerInf q q)⁻¹ * (α j * q ^ E j))
      (hα.mul_left B₀) (fun j ↦ ?_) ?_
    · rwa [tsum_mul_left] at ht
    · exact ((tendsto_const_nhds (x := α j * q ^ E j)).mul
        (tendsto_qBinomZ_two_mul_add_atTop hq c₁ (c₂ j))).congr'
          (Filter.Eventually.of_forall fun _ ↦ rfl) |>.trans_eq
            (by rw [mul_comm])
    · refine Filter.Eventually.of_forall fun L j ↦ ?_
      dsimp [h_rhs, a, r]
      rw [norm_mul, norm_mul, norm_pow]
      calc
        ‖α j‖ * ‖q‖ ^ E j * ‖qBinomZ q (2 * (L : ℤ) + c₁) ((L : ℤ) + c₂ j)‖
            ≤ ‖α j‖ * ‖q‖ ^ E j * B₀ :=
              mul_le_mul_of_nonneg_left (hB₀ _ _) (by positivity)
        _ = B₀ * (‖α j‖ * ‖q‖ ^ E j) := by ring
  exact ⟨hsumm_inf, tendsto_nhds_unique hlhs_tendsto (hrhs_tendsto.congr fun L ↦ (hfin L).symm)⟩

private def k₀Half (j : ℤ) : ℕ :=
  if 0 ≤ j then j.natAbs else (-j - 1).natAbs

private lemma tri_choose_gap (k : ℕ) (j : ℤ) (hkj : k₀Half j ≤ k) :
    (triInt j).natAbs + (k - k₀Half j) ≤ (k + 1).choose 2 := by
  have htr_nn : 0 ≤ triInt j := triInt_nonneg j
  have h2tr := two_mul_triInt j
  have h2ch : 2 * (k + 1).choose 2 = k * (k + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1) k]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have h2chZ : (k : ℤ) * ((k : ℤ) + 1) = 2 * (((k + 1).choose 2 : ℕ) : ℤ) := by
    exact_mod_cast h2ch.symm
  have hZ :
      2 * (triInt j + ((k : ℤ) - (k₀Half j : ℤ))) ≤
        2 * (((k + 1).choose 2 : ℕ) : ℤ) := by
    rw [← h2chZ, mul_add, h2tr]
    dsimp [k₀Half] at hkj ⊢
    split_ifs at hkj ⊢ with hj0
    · have hj_eq : ((j.natAbs : ℕ) : ℤ) = j := by omega
      rw [hj_eq]
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · rw [hj_eq]; linarith
      · have hd1 : 1 ≤ (k : ℤ) - j := by omega
        nlinarith
    · have hj_eq : (((-j - 1).natAbs : ℕ) : ℤ) = -j - 1 := by omega
      rw [hj_eq]
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · rw [hj_eq]; nlinarith
      · have hd1 : 1 ≤ (k : ℤ) + j + 1 := by omega
        nlinarith
  omega

private lemma cTransform_finsum_core {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (triInt j).natAbs)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (k : ℤ) (((k : ℤ) - j) / 2)) :
    Summable (fun p : ℕ × ℕ ↦
      ‖q ^ ((p.1 + 1).choose 2 + (p.1 + p.2 + 1).choose 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2)⁻¹ * F p.2‖) ∧
    (∑' p : ℕ × ℕ,
      q ^ ((p.1 + 1).choose 2 + (p.1 + p.2 + 1).choose 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2)⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ (triInt j).natAbs := by
  refine bilateral_kernel_tannery_master hq
    (fun m k ↦ (m + 1).choose 2 + (m + k + 1).choose 2) id
    (fun k ↦ (k : ℤ)) (fun k j ↦ ((k : ℤ) - j) / 2)
    (fun j ↦ (triInt j).natAbs) k₀Half 1 1 (fun j ↦ -j) (fun L ↦ L + 1)
    α F hα hF (fun k j hlt ↦ ?_) (fun k j hle ↦ ?_) (fun m k j hle ↦ ?_)
    (fun L j hj ↦ ?_) (fun L ↦ ?_)
  · dsimp [k₀Half] at hlt
    split_ifs at hlt with hj0
    · exact qBinomZ_of_neg_right q _ (by omega)
    · exact qBinomZ_of_lt q (by omega)
  · dsimp [k₀Half] at hle
    rw [Finset.mem_Icc]
    split_ifs at hle <;> omega
  · have hgap := tri_choose_gap k j hle
    have hm : m ≤ (m + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      cases m with
      | zero => simp
      | succ m =>
        have hm_le : 2 * (m + 1) ≤ (m + 1 + 1) * (m + 1) := by nlinarith
        omega
    have hmk : (k + 1).choose 2 ≤ (m + k + 1).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    omega
  · rw [Finset.mem_Icc] at hj
    rcases lt_or_ge j (-((L + 1 : ℕ) : ℤ)) with hjl | hjr
    · exact qBinomZ_of_lt q (by omega)
    · exact qBinomZ_of_neg_right q _ (by omega)
  · simpa only [cTransform_def, id_eq, sub_eq_add_neg] using
      sum_cTransform_mul_finsum q L α F hF

/-- Summability of the bilateral Berkovich $C$-transformation series on $\mathbb{N} \times
\mathbb{N}$ over any complete normed field `𝕜` for $\lVert q \rVert < 1$ under
$\sum_{j \in \mathbb{Z}} \lVert \alpha(j) \rVert \lVert q \rVert^{T(j)} < \infty$. -/
theorem summable_cTransform_finsum {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (triInt j).natAbs)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (k : ℤ) (((k : ℤ) - j) / 2)) :
    Summable fun p : ℕ × ℕ ↦
      q ^ ((p.1 + 1).choose 2 + (p.1 + p.2 + 1).choose 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2)⁻¹ * F p.2 :=
  (cTransform_finsum_core hq α F hα hF).1.of_norm

/-- Unrestricted bilateral analytic Berkovich $C$-transformation identity over any complete normed
field `𝕜` for $\lVert q \rVert < 1$: if $\sum_{j \in \mathbb{Z}} \lVert \alpha(j) \rVert
\lVert q \rVert^{T(j)} < \infty$ and
$F_k = \sum_{j \in \mathbb{Z}} \alpha(j) \binom{k}{\lfloor (k - j) / 2 \rfloor}_q$ for all
$k \in \mathbb{N}$, then
$\sum_{(m, k) \in \mathbb{N}^2} q^{\binom{m + 1}{2} + \binom{m + k + 1}{2}}
  ((q; q)_m (q; q)_k)^{-1} F_k = (q; q)_\infty^{-1} \sum_{j \in \mathbb{Z}} \alpha(j) q^{T(j)}$. -/
theorem tsum_cTransform_finsum_eq {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (triInt j).natAbs)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (k : ℤ) (((k : ℤ) - j) / 2)) :
    (∑' p : ℕ × ℕ,
        q ^ ((p.1 + 1).choose 2 + (p.1 + p.2 + 1).choose 2) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2)⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ (triInt j).natAbs :=
  (cTransform_finsum_core hq α F hα hF).2

/-- Iterated-sum form of the unrestricted bilateral analytic Berkovich $C$-transformation identity
over any complete normed field `𝕜` for $\lVert q \rVert < 1$. -/
theorem tsum_cTransform_finsum_iter_eq {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (triInt j).natAbs)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (k : ℤ) (((k : ℤ) - j) / 2)) :
    (∑' m : ℕ, ∑' k : ℕ,
        q ^ ((m + 1).choose 2 + (m + k + 1).choose 2) *
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q k)⁻¹ * F k) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ (triInt j).natAbs := by
  have hc := cTransform_finsum_core hq α F hα hF
  exact hc.1.of_norm.tsum_prod.symm.trans hc.2

private lemma wTransform_finsum_core {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (2 * j * j).natAbs)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - j)) :
    Summable (fun p : ℕ × ℕ ↦
      ‖q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2))⁻¹ * F p.2‖) ∧
    (∑' p : ℕ × ℕ,
      q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2))⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ * ∑' j : ℤ, α j * q ^ (2 * j * j).natAbs := by
  refine bilateral_kernel_tannery_master hq
    (fun m k ↦ (m + k) ^ 2 + k ^ 2) (fun k ↦ 2 * k)
    (fun k ↦ 2 * (k : ℤ)) (fun k j ↦ (k : ℤ) - j)
    (fun j ↦ (2 * j * j).natAbs) Int.natAbs 0 0 (fun j ↦ -(2 * j)) id
    α F hα hF (fun k j hlt ↦ ?_) (fun k j hle ↦ ?_) (fun m k j hle ↦ ?_)
    (fun L j hj ↦ ?_) (fun L ↦ ?_)
  · rcases le_or_gt 0 j with hj0 | hj0
    · exact qBinomZ_of_neg_right q _ (by omega)
    · exact qBinomZ_of_lt q (by omega)
  · rw [Finset.mem_Icc]; omega
  · have h2jj : (2 * j * j).natAbs = 2 * j.natAbs * j.natAbs := by
      simp [Int.natAbs_mul]
    have hm : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
    let d := k - j.natAbs
    have hd2 : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
    have hk_eq : k = j.natAbs + d := (Nat.add_sub_of_le hle).symm
    have hd_def : k - j.natAbs = d := rfl
    have hexp_alg :
        (m + (j.natAbs + d)) ^ 2 + (j.natAbs + d) ^ 2 =
          2 * j.natAbs * j.natAbs + m ^ 2 + 2 * d ^ 2 +
            (2 * m * (j.natAbs + d) + 4 * j.natAbs * d) := by ring
    rw [h2jj, hd_def, hk_eq, hexp_alg]
    omega
  · rw [Finset.mem_Icc, id_eq] at hj
    rcases lt_or_ge j (-(L : ℤ)) with hjl | hjr
    · exact qBinomZ_of_lt q (by omega)
    · exact qBinomZ_of_neg_right q _ (by omega)
  · simpa only [wTransform_def, Nat.cast_mul, Nat.cast_ofNat, add_zero,
      sub_eq_add_neg] using sum_wTransform_mul_finsum q L α F hF

/-- Summability of the bilateral Warnaar $W$-transformation series on $\mathbb{N} \times \mathbb{N}$
over any complete normed field `𝕜` for $\lVert q \rVert < 1$ under
$\sum_{j \in \mathbb{Z}} \lVert \alpha(j) \rVert \lVert q \rVert^{2 j^2} < \infty$. -/
theorem summable_wTransform_finsum {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (2 * j * j).natAbs)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - j)) :
    Summable fun p : ℕ × ℕ ↦
      q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2))⁻¹ * F p.2 :=
  (wTransform_finsum_core hq α F hα hF).1.of_norm

/-- Unrestricted bilateral analytic Warnaar $W$-transformation identity over any complete normed
field `𝕜` for $\lVert q \rVert < 1$: if $\sum_{j \in \mathbb{Z}} \lVert \alpha(j) \rVert
\lVert q \rVert^{2 j^2} < \infty$ and
$F_k = \sum_{j \in \mathbb{Z}} \alpha(j) \binom{2 k}{k - j}_q$ for all $k \in \mathbb{N}$, then
$\sum_{(m, k) \in \mathbb{N}^2} q^{(m + k)^2 + k^2} ((q; q)_m (q; q)_{2 k})^{-1} F_k =
(q; q)_\infty^{-1} \sum_{j \in \mathbb{Z}} \alpha(j) q^{2 j^2}$. -/
theorem tsum_wTransform_finsum_eq {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (2 * j * j).natAbs)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - j)) :
    (∑' p : ℕ × ℕ,
        q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2))⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ * ∑' j : ℤ, α j * q ^ (2 * j * j).natAbs :=
  (wTransform_finsum_core hq α F hα hF).2

/-- Iterated-sum form of the unrestricted bilateral analytic Warnaar $W$-transformation identity
over any complete normed field `𝕜` for $\lVert q \rVert < 1$. -/
theorem tsum_wTransform_finsum_iter_eq {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (2 * j * j).natAbs)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - j)) :
    (∑' m : ℕ, ∑' k : ℕ,
        q ^ ((m + k) ^ 2 + k ^ 2) *
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (2 * k))⁻¹ * F k) =
      (TauCeti.qPochhammerInf q q)⁻¹ * ∑' j : ℤ, α j * q ^ (2 * j * j).natAbs := by
  have hw := wTransform_finsum_core hq α F hα hF
  exact hw.1.of_norm.tsum_prod.symm.trans hw.2

private lemma oTransform_finsum_core {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (4 * (triInt j).natAbs))
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - j)) :
    Summable (fun p : ℕ × ℕ ↦
      ‖q ^ ((p.1 + p.2) * (p.1 + p.2 + 1) + p.2 * (p.2 + 1)) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1))⁻¹ * F p.2‖) ∧
    (∑' p : ℕ × ℕ,
      q ^ ((p.1 + p.2) * (p.1 + p.2 + 1) + p.2 * (p.2 + 1)) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1))⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ (4 * (triInt j).natAbs) := by
  refine bilateral_kernel_tannery_master hq
    (fun m k ↦ (m + k) * (m + k + 1) + k * (k + 1)) (fun k ↦ 2 * k + 1)
    (fun k ↦ 2 * (k : ℤ) + 1) (fun k j ↦ (k : ℤ) - j)
    (fun j ↦ 4 * (triInt j).natAbs) k₀Half 1 0 (fun j ↦ -(2 * j + 1)) (fun L ↦ L + 1)
    α F hα hF (fun k j hlt ↦ ?_) (fun k j hle ↦ ?_) (fun m k j hle ↦ ?_)
    (fun L j hj ↦ ?_) (fun L ↦ ?_)
  · dsimp [k₀Half] at hlt
    split_ifs at hlt with hj0
    · exact qBinomZ_of_neg_right q _ (by omega)
    · exact qBinomZ_of_lt q (by omega)
  · dsimp [k₀Half] at hle
    rw [Finset.mem_Icc]
    split_ifs at hle <;> omega
  · have hgap := tri_choose_gap k j hle
    have h4ch : 4 * (k + 1).choose 2 = 2 * (k * (k + 1)) := by
      have h2ch : 2 * (k + 1).choose 2 = k * (k + 1) := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1) k]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
      linarith
    have hm : m ≤ m * (m + 2 * k + 1) := Nat.le_mul_of_pos_right m (by omega)
    nlinarith
  · rw [Finset.mem_Icc] at hj
    rcases lt_or_ge j (-((L + 1 : ℕ) : ℤ)) with hjl | hjr
    · exact qBinomZ_of_lt q (by omega)
    · exact qBinomZ_of_neg_right q _ (by omega)
  · have heq := sum_oTransform_mul_finsum q L α F hF
    simpa only [oTransform_def, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat, add_zero, show ∀ j : ℤ, (L : ℤ) + -(2 * j + 1) = (L : ℤ) - 2 * j - 1 from
        fun j ↦ by ring] using heq

/-- Summability of the bilateral odd $O$-transformation series on $\mathbb{N} \times \mathbb{N}$
over any complete normed field `𝕜` for $\lVert q \rVert < 1$ under
$\sum_{j \in \mathbb{Z}} \lVert \alpha(j) \rVert \lVert q \rVert^{4 T(j)} < \infty$. -/
theorem summable_oTransform_finsum {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (4 * (triInt j).natAbs))
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - j)) :
    Summable fun p : ℕ × ℕ ↦
      q ^ ((p.1 + p.2) * (p.1 + p.2 + 1) + p.2 * (p.2 + 1)) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1))⁻¹ * F p.2 :=
  (oTransform_finsum_core hq α F hα hF).1.of_norm

/-- Unrestricted bilateral analytic Berkovich–Warnaar odd $O$-transformation identity over any
complete normed field `𝕜` for $\lVert q \rVert < 1$: if
$\sum_{j \in \mathbb{Z}} \lVert \alpha(j) \rVert \lVert q \rVert^{4 T(j)} < \infty$ and
$F_k = \sum_{j \in \mathbb{Z}} \alpha(j) \binom{2 k + 1}{k - j}_q$ for all $k \in \mathbb{N}$,
then $\sum_{(m, k) \in \mathbb{N}^2} q^{2 T(m + k) + 2 T(k)} ((q; q)_m (q; q)_{2 k + 1})^{-1} F_k =
(q; q)_\infty^{-1} \sum_{j \in \mathbb{Z}} \alpha(j) q^{4 T(j)}$. -/
theorem tsum_oTransform_finsum_eq {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (4 * (triInt j).natAbs))
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - j)) :
    (∑' p : ℕ × ℕ,
        q ^ ((p.1 + p.2) * (p.1 + p.2 + 1) + p.2 * (p.2 + 1)) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1))⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ (4 * (triInt j).natAbs) :=
  (oTransform_finsum_core hq α F hα hF).2

/-- Iterated-sum form of the unrestricted bilateral analytic odd $O$-transformation identity over
any complete normed field `𝕜` for $\lVert q \rVert < 1$. -/
theorem tsum_oTransform_finsum_iter_eq {q : 𝕜} (hq : ‖q‖ < 1) (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦ ‖α j‖ * ‖q‖ ^ (4 * (triInt j).natAbs))
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - j)) :
    (∑' m : ℕ, ∑' k : ℕ,
        q ^ ((m + k) * (m + k + 1) + k * (k + 1)) *
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (2 * k + 1))⁻¹ * F k) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ (4 * (triInt j).natAbs) := by
  have ho := oTransform_finsum_core hq α F hα hF
  exact ho.1.of_norm.tsum_prod.symm.trans ho.2

private def k₀Parity (v Δ : ℕ) (j : ℤ) : ℕ :=
  if 0 ≤ j then v * j.natAbs else v * j.natAbs - Δ

private lemma parityKernel_finsum_core {q : 𝕜} (hq : ‖q‖ < 1) {v Δ : ℕ} (hΔ : Δ < v)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦
      ‖α j‖ * ‖q‖ ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs)
    (hF : ∀ k : ℕ,
      F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j)) :
    Summable (fun p : ℕ × ℕ ↦
      ‖q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2 + Δ * (p.1 + 2 * p.2)) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + Δ))⁻¹ * F p.2‖) ∧
    (∑' p : ℕ × ℕ,
      q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2 + Δ * (p.1 + 2 * p.2)) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + Δ))⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs := by
  have hv_pos : 0 < v := by omega
  refine bilateral_kernel_tannery_master hq
    (fun m k ↦ (m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) (fun k ↦ 2 * k + Δ)
    (fun k ↦ 2 * (k : ℤ) + Δ) (fun k j ↦ (k : ℤ) - (v : ℤ) * j)
    (fun j ↦ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs)
    (k₀Parity v Δ) Δ 0 (fun j ↦ -((Δ : ℤ) + 2 * (v : ℤ) * j)) (fun L ↦ L + Δ + 1)
    α F hα hF (fun k j hlt ↦ ?_) (fun k j hle ↦ ?_) (fun m k j hle ↦ ?_)
    (fun L j hj ↦ ?_) (fun L ↦ ?_)
  · dsimp [k₀Parity] at hlt
    split_ifs at hlt with hj0
    · have hj_eq : ((j.natAbs : ℕ) : ℤ) = j := Int.natAbs_of_nonneg hj0
      have hltZ : (k : ℤ) < (v : ℤ) * (j.natAbs : ℤ) := by exact_mod_cast hlt
      exact qBinomZ_of_neg_right q _ (by rw [hj_eq] at hltZ; linarith)
    · have hj_eq : ((j.natAbs : ℕ) : ℤ) = -j := by omega
      have hj1 : 1 ≤ j.natAbs := by omega
      have hge : Δ ≤ v * j.natAbs := by nlinarith
      have hltN : k + Δ < v * j.natAbs := by omega
      have hltZ : (k : ℤ) + (Δ : ℤ) < (v : ℤ) * (-j) := by
        rw [← hj_eq]; exact_mod_cast hltN
      exact qBinomZ_of_lt q (by linarith)
  · dsimp [k₀Parity] at hle
    rw [Finset.mem_Icc]
    have hvj : j.natAbs ≤ v * j.natAbs := Nat.le_mul_of_pos_left j.natAbs hv_pos
    have hjb : j.natAbs ≤ k + Δ := by split_ifs at hle <;> omega
    omega
  · have hm : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
    dsimp [k₀Parity] at hle ⊢
    split_ifs at hle ⊢ with hj0
    · have hE : (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs =
          2 * v * v * j.natAbs * j.natAbs + 2 * v * Δ * j.natAbs := by
        have hZ : 2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j =
            ((2 * v * v * j.natAbs * j.natAbs + 2 * v * Δ * j.natAbs : ℕ) : ℤ) := by
          push_cast; rw [abs_of_nonneg hj0]
        omega
      let d := k - v * j.natAbs
      have hd2 : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
      have hk_eq : k = v * j.natAbs + d := (Nat.add_sub_of_le hle).symm
      have hd_def : k - v * j.natAbs = d := rfl
      have hexp_alg :
          (m + (v * j.natAbs + d)) ^ 2 + (v * j.natAbs + d) ^ 2 +
              Δ * (m + 2 * (v * j.natAbs + d)) =
            (2 * v * v * j.natAbs * j.natAbs + 2 * v * Δ * j.natAbs) + m ^ 2 + 2 * d ^ 2 +
              (2 * m * (v * j.natAbs + d) + Δ * m + 4 * v * j.natAbs * d + 2 * Δ * d) := by
        ring
      rw [hE, hd_def, hk_eq, hexp_alg]
      omega
    · have hj1 : 1 ≤ j.natAbs := by omega
      have hge : Δ ≤ v * j.natAbs := by nlinarith
      let t := v * j.natAbs - Δ
      have ht_eq : v * j.natAbs = t + Δ := (Nat.sub_add_cancel hge).symm
      have hE : (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs =
          2 * (t + Δ) * t := by
        have hZ : 2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j =
            ((2 * (t + Δ) * t : ℕ) : ℤ) := by
          have htZ : (t : ℤ) = (v : ℤ) * |j| - (Δ : ℤ) := by
            have h1 : (v : ℤ) * (j.natAbs : ℤ) = (t : ℤ) + (Δ : ℤ) := by exact_mod_cast ht_eq
            rw [Int.natCast_natAbs] at h1
            linarith
          push_cast
          rw [htZ, abs_of_neg (not_le.mp hj0)]
          ring
        omega
      let d := k - t
      have hd2 : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
      have ht_def : v * j.natAbs - Δ = t := rfl
      have hk_eq : k = t + d := (Nat.add_sub_of_le hle).symm
      have hd_def : k - t = d := rfl
      have hexp_alg :
          (m + (t + d)) ^ 2 + (t + d) ^ 2 + Δ * (m + 2 * (t + d)) =
            2 * (t + Δ) * t + m ^ 2 + 2 * d ^ 2 +
              (2 * m * (t + d) + Δ * m + 4 * t * d + 2 * Δ * d) := by ring
      rw [hE, ht_def, hd_def, hk_eq, hexp_alg]
      omega
  · rw [Finset.mem_Icc] at hj
    have hv1 : (1 : ℤ) ≤ (v : ℤ) := by omega
    rcases lt_or_ge j (-((L + Δ + 1 : ℕ) : ℤ)) with hjl | hjr
    · have hvj : (v : ℤ) * j ≤ j := by nlinarith
      have hjl' : j < -((L : ℤ) + (Δ : ℤ) + 1) := by omega
      exact qBinomZ_of_lt q (by linarith)
    · have hjg : (L : ℤ) + (Δ : ℤ) + 1 < j := by omega
      have hvj : j ≤ (v : ℤ) * j := by nlinarith
      exact qBinomZ_of_neg_right q _ (by linarith)
  · have heq := sum_parityKernel_finsum q hΔ L α F hF
    rw [Finset.sum_comm] at heq
    simpa only [Finset.sum_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_zero,
      show ∀ j : ℤ, (L : ℤ) + -((Δ : ℤ) + 2 * (v : ℤ) * j) = (L : ℤ) - Δ - 2 * (v : ℤ) * j from
        fun j ↦ by ring] using heq

/-- Summability of the bilateral parity-dispatch kernel series on $\mathbb{N} \times \mathbb{N}$
over any complete normed field `𝕜` for $\lVert q \rVert < 1$ and $\Delta < v$ under
$\sum_{j \in \mathbb{Z}} \lVert \alpha(j) \rVert \lVert q \rVert^{|2 v^2 j^2 + 2 v \Delta j|}
< \infty$. -/
theorem summable_parityKernel_finsum {q : 𝕜} (hq : ‖q‖ < 1) {v Δ : ℕ} (hΔ : Δ < v)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦
      ‖α j‖ * ‖q‖ ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs)
    (hF : ∀ k : ℕ,
      F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j)) :
    Summable fun p : ℕ × ℕ ↦
      q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2 + Δ * (p.1 + 2 * p.2)) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + Δ))⁻¹ * F p.2 :=
  (parityKernel_finsum_core hq hΔ α F hα hF).1.of_norm

/-- Unrestricted bilateral analytic parity-dispatch kernel transformation over any complete normed
field `𝕜` for $\lVert q \rVert < 1$ and $\Delta < v$: if
$\sum_{j \in \mathbb{Z}} \lVert \alpha(j) \rVert \lVert q \rVert^{|2 v^2 j^2 + 2 v \Delta j|}
< \infty$ and $F_k = \sum_{j \in \mathbb{Z}} \alpha(j) \binom{2 k + \Delta}{k - v j}_q$ for all
$k \in \mathbb{N}$, then
$\sum_{(m, k) \in \mathbb{N}^2} q^{(m + k)^2 + k^2 + \Delta (m + 2 k)}
  ((q; q)_m (q; q)_{2 k + \Delta})^{-1} F_k =
(q; q)_\infty^{-1} \sum_{j \in \mathbb{Z}} \alpha(j) q^{|2 v^2 j^2 + 2 v \Delta j|}$. -/
theorem tsum_parityKernel_finsum_eq {q : 𝕜} (hq : ‖q‖ < 1) {v Δ : ℕ} (hΔ : Δ < v)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦
      ‖α j‖ * ‖q‖ ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs)
    (hF : ∀ k : ℕ,
      F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j)) :
    (∑' p : ℕ × ℕ,
        q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2 + Δ * (p.1 + 2 * p.2)) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + Δ))⁻¹ * F p.2) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs :=
  (parityKernel_finsum_core hq hΔ α F hα hF).2

/-- Iterated-sum form of the unrestricted bilateral analytic parity-dispatch kernel transformation
over any complete normed field `𝕜` for $\lVert q \rVert < 1$ and $\Delta < v$. -/
theorem tsum_parityKernel_finsum_iter_eq {q : 𝕜} (hq : ‖q‖ < 1) {v Δ : ℕ} (hΔ : Δ < v)
    (α : ℤ → 𝕜) (F : ℕ → 𝕜)
    (hα : Summable fun j : ℤ ↦
      ‖α j‖ * ‖q‖ ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs)
    (hF : ∀ k : ℕ,
      F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j)) :
    (∑' m : ℕ, ∑' k : ℕ,
        q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) *
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (2 * k + Δ))⁻¹ * F k) =
      (TauCeti.qPochhammerInf q q)⁻¹ *
        ∑' j : ℤ, α j * q ^ (2 * (v : ℤ) * v * j * j + 2 * (v : ℤ) * Δ * j).natAbs := by
  have hp := parityKernel_finsum_core hq hΔ α F hα hF
  exact hp.1.of_norm.tsum_prod.symm.trans hp.2

end BilateralTanneryLimits

end Papers.arxiv_2111_13994
