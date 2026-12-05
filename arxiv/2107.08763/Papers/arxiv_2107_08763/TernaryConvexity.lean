module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonious M. Girgis, Deepesh Data, Suhas
   Diggavi, "Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
   Learning", arXiv:2107.08763 (v1), https://arxiv.org/abs/2107.08763. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_08763.ShuffleMech

/-!
# Joint Convexity of Ternary $|\chi|^\alpha$-Divergence and Reduction to Special Datasets

This module formalizes the joint convexity of the ternary $|\chi|^\alpha$-divergence, the local
DP mixture decomposition of shuffled client histograms, the coordinate-erasure monotonicity of
ternary $|\chi|^\alpha$-divergence, the reduction of arbitrary neighboring datasets to the special
constant-prefix triple $\mathcal{D}_{\mathrm{same}}^m$, and the monotonicity of $E_m$ for Girgis,
Data, and Diggavi, *Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
Learning* (`arXiv:2107.08763v1`).

## Main declarations

- `Papers.arxiv_2107_08763.ternaryChiDiv_convex`,
  `Papers.arxiv_2107_08763.ternaryChiDiv_sum_le`: joint convexity of `ternaryChiDiv α P Q R`
  for `1 ≤ α`.
- `Papers.arxiv_2107_08763.ldpMixtureResidual`,
  `Papers.arxiv_2107_08763.prodShuffleDist_subset_mixture`: mixture decomposition of LDP local
  distributions and shuffled product distributions.
- `Papers.arxiv_2107_08763.ternaryChiDiv_erase_le`: coordinate-erasure monotonicity of
  ternary $|\chi|^\alpha$-divergence.
- `Papers.arxiv_2107_08763.specialDataset`,
  `Papers.arxiv_2107_08763.ternaryChiDiv_shuffleMech_le_binomial`: reduction of arbitrary
  mutually adjacent triples to binomial mixtures over $\mathcal{D}_{\mathrm{same}}^{m+1}$.
- `Papers.arxiv_2107_08763.ternaryChiDiv_special_antitone`: non-increasing monotonicity of
  $E_m$.

## Source correspondence

From `arXiv:2107.08763v1`:
- `ternary_DP_shuffle.tex:59-79` (``, Lemma 3):
  `ternaryChiDiv_convex`, `ternaryChiDiv_sum_le`.
- `ternary_DP_shuffle.tex:102-133` (``, ``,
  Lemma 4): `ldpMixtureResidual`, `prodShuffleDist_subset_mixture`.
- `ternary_DP_shuffle.tex:147-157` (``, Lemma 5): `ternaryChiDiv_erase_le`.
- `ternary_DP_shuffle.tex:7-18, 160-165` (``,
  ``, Theorem 5): `specialDataset`,
  `ternaryChiDiv_shuffleMech_le_binomial`.
- `app_ternary_special_case_DD.tex:11-21` (``, Lemma 10 / Appendix B):
  `ternaryChiDiv_special_antitone`.

## Formalization Notes

- `app_ternary_special_case_DD.tex:14-16` (``): the left-hand numerator
  prints $\mathcal{M}_{\mathrm{sh}}(\mathcal{D}_{m+1}''^{(k)})$ in place of
  $\mathcal{M}_{\mathrm{sh}}(\mathcal{D}_{m+1}'^{(k)})$ (see
  `counterexample_lem_Em_decreasing_typo_and_E0_eq` in `Errata.lean`);
  `ternaryChiDiv_special_antitone` proves the repaired monotonicity inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2107_08763

section JointConvexity

variable {Ω ι : Type*}

/-- Pointwise inequality underlying `ternaryChiDiv_convex` on `ℝ≥0∞`. -/
private lemma ternaryChiDiv_pointwise_convex {α a p₀ p₁ q₀ q₁ r₀ r₁ : ℝ}
    (hα : 1 ≤ α) (ha0 : 0 < a) (ha1 : a < 1) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) :
    @ite ℝ≥0∞ (a * r₀ + (1 - a) * r₁ = 0) (Classical.propDecidable _)
      (@ite ℝ≥0∞ (a * p₀ + (1 - a) * p₁ = a * q₀ + (1 - a) * q₁) (Classical.propDecidable _) 0 ⊤)
      (ENNReal.ofReal
        (|(a * p₀ + (1 - a) * p₁) - (a * q₀ + (1 - a) * q₁)| ^ α /
          (a * r₀ + (1 - a) * r₁) ^ (α - 1))) ≤
    ENNReal.ofReal a *
        @ite ℝ≥0∞ (r₀ = 0) (Classical.propDecidable _)
          (@ite ℝ≥0∞ (p₀ = q₀) (Classical.propDecidable _) 0 ⊤)
          (ENNReal.ofReal (|p₀ - q₀| ^ α / r₀ ^ (α - 1))) +
      ENNReal.ofReal (1 - a) *
        @ite ℝ≥0∞ (r₁ = 0) (Classical.propDecidable _)
          (@ite ℝ≥0∞ (p₁ = q₁) (Classical.propDecidable _) 0 ⊤)
          (ENNReal.ofReal (|p₁ - q₁| ^ α / r₁ ^ (α - 1))) := by
  have h1a0 : 0 < 1 - a := sub_pos.mpr ha1
  have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha0).ne'
  have h1a_ne : ENNReal.ofReal (1 - a) ≠ 0 := (ENNReal.ofReal_pos.mpr h1a0).ne'
  by_cases h0 : r₀ = 0
  · subst h0
    by_cases hpq₀ : p₀ = q₀
    · subst hpq₀
      by_cases h1 : r₁ = 0
      · subst h1
        by_cases hpq₁ : p₁ = q₁
        · subst hpq₁; simp
        · simp [hpq₁, ENNReal.mul_top h1a_ne]
      · have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm h1)
        simp only [mul_ne_zero h1a0.ne' hr₁_pos.ne', ↓reduceIte, h1, mul_zero, zero_add]
        rw [← ENNReal.ofReal_mul h1a0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiff : |(a * p₀ + (1 - a) * p₁) - (a * p₀ + (1 - a) * q₁)| =
            (1 - a) * |p₁ - q₁| := by
          have : (a * p₀ + (1 - a) * p₁) - (a * p₀ + (1 - a) * q₁) = (1 - a) * (p₁ - q₁) := by
            ring
          rw [this, abs_mul, abs_of_pos h1a0]
        rw [hdiff, Real.mul_rpow h1a0.le (abs_nonneg _), Real.mul_rpow h1a0.le hr₁_pos.le]
        have hpow_split : (1 - a) ^ α = (1 - a) * (1 - a) ^ (α - 1) := by
          conv_lhs => rw [← add_sub_cancel 1 α, Real.rpow_add h1a0, Real.rpow_one]
        rw [hpow_split]
        have hpow_ne : (1 - a) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos h1a0 _).ne'
        have hval : (1 - a) * (1 - a) ^ (α - 1) * |p₁ - q₁| ^ α /
            ((1 - a) ^ (α - 1) * r₁ ^ (α - 1)) =
            (1 - a) * (|p₁ - q₁| ^ α / r₁ ^ (α - 1)) := by
          field_simp [hpow_ne]
        exact hval.le
    · simp [hpq₀, ENNReal.mul_top ha_ne]
  · by_cases h1 : r₁ = 0
    · subst h1
      by_cases hpq₁ : p₁ = q₁
      · subst hpq₁
        have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀ (Ne.symm h0)
        simp only [mul_ne_zero ha0.ne' hr₀_pos.ne', ↓reduceIte, h0, mul_zero, add_zero]
        rw [← ENNReal.ofReal_mul ha0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiff : |(a * p₀ + (1 - a) * p₁) - (a * q₀ + (1 - a) * p₁)| =
            a * |p₀ - q₀| := by
          have : (a * p₀ + (1 - a) * p₁) - (a * q₀ + (1 - a) * p₁) = a * (p₀ - q₀) := by ring
          rw [this, abs_mul, abs_of_pos ha0]
        rw [hdiff, Real.mul_rpow ha0.le (abs_nonneg _), Real.mul_rpow ha0.le hr₀_pos.le]
        have hpow_split : a ^ α = a * a ^ (α - 1) := by
          conv_lhs => rw [← add_sub_cancel 1 α, Real.rpow_add ha0, Real.rpow_one]
        rw [hpow_split]
        have hpow_ne : a ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
        have hval : a * a ^ (α - 1) * |p₀ - q₀| ^ α / (a ^ (α - 1) * r₀ ^ (α - 1)) =
            a * (|p₀ - q₀| ^ α / r₀ ^ (α - 1)) := by
          field_simp [hpow_ne]
        exact hval.le
      · simp [hpq₁, ENNReal.mul_top h1a_ne]
    · have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀ (Ne.symm h0)
      have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm h1)
      have hra_pos : 0 < a * r₀ + (1 - a) * r₁ := by nlinarith
      simp only [hra_pos.ne', ↓reduceIte, h0, h1]
      rw [← ENNReal.ofReal_mul ha0.le, ← ENNReal.ofReal_mul h1a0.le,
        ← ENNReal.ofReal_add
          (mul_nonneg ha0.le (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg hr₀_pos.le _)))
          (mul_nonneg h1a0.le (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg hr₁_pos.le _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |(a * p₀ + (1 - a) * p₁) - (a * q₀ + (1 - a) * q₁)| ≤
          a * |p₀ - q₀| + (1 - a) * |p₁ - q₁| := by
        calc
          |(a * p₀ + (1 - a) * p₁) - (a * q₀ + (1 - a) * q₁)| =
              |a * (p₀ - q₀) + (1 - a) * (p₁ - q₁)| := by ring_nf
          _ ≤ |a * (p₀ - q₀)| + |(1 - a) * (p₁ - q₁)| := abs_add_le _ _
          _ = a * |p₀ - q₀| + (1 - a) * |p₁ - q₁| := by
              rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos h1a0]
      have hconv := (convexOn_perspectiveRpow hα).2
        (show (|p₀ - q₀|, r₀) ∈ {p : ℝ × ℝ | 0 < p.2} from hr₀_pos)
        (show (|p₁ - q₁|, r₁) ∈ {p : ℝ × ℝ | 0 < p.2} from hr₁_pos)
        ha0.le h1a0.le (add_sub_cancel a 1)
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
        perspectiveRpow_eq_div hra_pos, perspectiveRpow_eq_div hr₀_pos,
        perspectiveRpow_eq_div hr₁_pos] at hconv
      rw [abs_of_nonneg (add_nonneg (mul_nonneg ha0.le (abs_nonneg _))
        (mul_nonneg h1a0.le (abs_nonneg _))),
        abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)] at hconv
      calc
        |(a * p₀ + (1 - a) * p₁) - (a * q₀ + (1 - a) * q₁)| ^ α /
              (a * r₀ + (1 - a) * r₁) ^ (α - 1) ≤
            (a * |p₀ - q₀| + (1 - a) * |p₁ - q₁|) ^ α /
              (a * r₀ + (1 - a) * r₁) ^ (α - 1) :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) htri (zero_le_one.trans hα))
            (Real.rpow_nonneg hra_pos.le _)
        _ ≤ a * (|p₀ - q₀| ^ α / r₀ ^ (α - 1)) +
              (1 - a) * (|p₁ - q₁| ^ α / r₁ ^ (α - 1)) := hconv

/-- Joint convexity of ternary $|\chi|^\alpha$-divergence: for all $\alpha \ge 1$ and
$a \in [0, 1]$,
$D_{|\chi|^\alpha}(a P_0 + (1-a) P_1, a Q_0 + (1-a) Q_1 \Vert a R_0 + (1-a) R_1) \le
a D_{|\chi|^\alpha}(P_0, Q_0 \Vert R_0) + (1-a) D_{|\chi|^\alpha}(P_1, Q_1 \Vert R_1)$. -/
theorem ternaryChiDiv_convex [Fintype Ω] {α a : ℝ} (hα : 1 ≤ α)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {P₀ P₁ Q₀ Q₁ R₀ R₁ : Ω → ℝ}
    (hR₀ : ∀ ω : Ω, 0 ≤ R₀ ω) (hR₁ : ∀ ω : Ω, 0 ≤ R₁ ω) :
    ternaryChiDiv α
      (fun ω ↦ a * P₀ ω + (1 - a) * P₁ ω)
      (fun ω ↦ a * Q₀ ω + (1 - a) * Q₁ ω)
      (fun ω ↦ a * R₀ ω + (1 - a) * R₁ ω) ≤
    ENNReal.ofReal a * ternaryChiDiv α P₀ Q₀ R₀ +
      ENNReal.ofReal (1 - a) * ternaryChiDiv α P₁ Q₁ R₁ := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp
  · rcases eq_or_lt_of_le ha1 with rfl | ha_lt1
    · simp
    · simp only [ternaryChiDiv_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ω _ ↦
        ternaryChiDiv_pointwise_convex hα ha_pos ha_lt1 (hR₀ ω) (hR₁ ω)

/-- Finite Jensen / convex-combination inequality for `ternaryChiDiv`: for any finite index set
`s : Finset ι` and weights `w : ι → ℝ` with `0 ≤ w i` and `∑ i ∈ s, w i = 1`,
$D_{|\chi|^\alpha}\!\left(\sum_i w_i P_i, \sum_i w_i Q_i \,\middle\Vert\, \sum_i w_i R_i\right)
\le \sum_i w_i D_{|\chi|^\alpha}(P_i, Q_i \Vert R_i)$. -/
theorem ternaryChiDiv_sum_le [Fintype Ω] {α : ℝ} (hα : 1 ≤ α)
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {P Q R : ι → Ω → ℝ} (hR : ∀ i ∈ s, ∀ ω : Ω, 0 ≤ R i ω) :
    ternaryChiDiv α
      (fun ω ↦ ∑ i ∈ s, w i * P i ω)
      (fun ω ↦ ∑ i ∈ s, w i * Q i ω)
      (fun ω ↦ ∑ i ∈ s, w i * R i ω) ≤
    ∑ i ∈ s, ENNReal.ofReal (w i) * ternaryChiDiv α (P i) (Q i) (R i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw_sum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw_sum
    have hwa0 : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws_nn : 0 ≤ ∑ i ∈ s, w i :=
      Finset.sum_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    rcases eq_or_lt_of_le hws_nn with hws0 | hws_pos
    · have hw_zero : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)).mp hws0.symm
      have hwa1 : w a = 1 := by linarith
      have hP_eq : (fun ω ↦ ∑ i ∈ insert a s, w i * P i ω) = P a := by
        ext ω
        rw [Finset.sum_insert ha, hwa1, one_mul, Finset.sum_eq_zero]
        · ring
        · intro i hi; rw [hw_zero i hi, zero_mul]
      have hQ_eq : (fun ω ↦ ∑ i ∈ insert a s, w i * Q i ω) = Q a := by
        ext ω
        rw [Finset.sum_insert ha, hwa1, one_mul, Finset.sum_eq_zero]
        · ring
        · intro i hi; rw [hw_zero i hi, zero_mul]
      have hR_eq : (fun ω ↦ ∑ i ∈ insert a s, w i * R i ω) = R a := by
        ext ω
        rw [Finset.sum_insert ha, hwa1, one_mul, Finset.sum_eq_zero]
        · ring
        · intro i hi; rw [hw_zero i hi, zero_mul]
      rw [hP_eq, hQ_eq, hR_eq, Finset.sum_insert ha, hwa1, ENNReal.ofReal_one, one_mul]
      exact le_self_add
    · set b : ℝ := ∑ i ∈ s, w i
      have hb_le1 : b ≤ 1 := by linarith
      have hwa_eq : w a = 1 - b := by linarith
      let w' : ι → ℝ := fun i ↦ w i / b
      have hw' : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦
        div_nonneg (hw i (Finset.mem_insert_of_mem hi)) hws_pos.le
      have hw'_sum : ∑ i ∈ s, w' i = 1 := by
        simp only [w', ← Finset.sum_div]
        exact div_self hws_pos.ne'
      have hP_split :
          (fun ω ↦ ∑ i ∈ insert a s, w i * P i ω) =
            fun ω ↦ b * (∑ i ∈ s, w' i * P i ω) + (1 - b) * P a ω := by
        ext ω
        rw [Finset.sum_insert ha, hwa_eq, Finset.mul_sum]
        have : ∑ i ∈ s, b * (w' i * P i ω) = ∑ i ∈ s, w i * P i ω :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [w']; field_simp [hws_pos.ne']
        rw [this]
        ring
      have hQ_split :
          (fun ω ↦ ∑ i ∈ insert a s, w i * Q i ω) =
            fun ω ↦ b * (∑ i ∈ s, w' i * Q i ω) + (1 - b) * Q a ω := by
        ext ω
        rw [Finset.sum_insert ha, hwa_eq, Finset.mul_sum]
        have : ∑ i ∈ s, b * (w' i * Q i ω) = ∑ i ∈ s, w i * Q i ω :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [w']; field_simp [hws_pos.ne']
        rw [this]
        ring
      have hR_split :
          (fun ω ↦ ∑ i ∈ insert a s, w i * R i ω) =
            fun ω ↦ b * (∑ i ∈ s, w' i * R i ω) + (1 - b) * R a ω := by
        ext ω
        rw [Finset.sum_insert ha, hwa_eq, Finset.mul_sum]
        have : ∑ i ∈ s, b * (w' i * R i ω) = ∑ i ∈ s, w i * R i ω :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [w']; field_simp [hws_pos.ne']
        rw [this]
        ring
      have hR_s : ∀ ω : Ω, 0 ≤ ∑ i ∈ s, w' i * R i ω := fun ω ↦
        Finset.sum_nonneg fun i hi ↦
          mul_nonneg (hw' i hi) (hR i (Finset.mem_insert_of_mem hi) ω)
      rw [hP_split, hQ_split, hR_split, Finset.sum_insert ha, hwa_eq]
      calc
        ternaryChiDiv α
            (fun ω ↦ b * (∑ i ∈ s, w' i * P i ω) + (1 - b) * P a ω)
            (fun ω ↦ b * (∑ i ∈ s, w' i * Q i ω) + (1 - b) * Q a ω)
            (fun ω ↦ b * (∑ i ∈ s, w' i * R i ω) + (1 - b) * R a ω) ≤
          ENNReal.ofReal b *
              ternaryChiDiv α
                (fun ω ↦ ∑ i ∈ s, w' i * P i ω)
                (fun ω ↦ ∑ i ∈ s, w' i * Q i ω)
                (fun ω ↦ ∑ i ∈ s, w' i * R i ω) +
            ENNReal.ofReal (1 - b) * ternaryChiDiv α (P a) (Q a) (R a) :=
          ternaryChiDiv_convex hα hws_pos.le hb_le1 hR_s (hR a (Finset.mem_insert_self a s))
        _ ≤ ENNReal.ofReal b *
              (∑ i ∈ s, ENNReal.ofReal (w' i) * ternaryChiDiv α (P i) (Q i) (R i)) +
            ENNReal.ofReal (1 - b) * ternaryChiDiv α (P a) (Q a) (R a) := by
          gcongr
          exact ih hw' hw'_sum (fun i hi ↦ hR i (Finset.mem_insert_of_mem hi))
        _ = ENNReal.ofReal (1 - b) * ternaryChiDiv α (P a) (Q a) (R a) +
              ∑ i ∈ s, ENNReal.ofReal (w i) * ternaryChiDiv α (P i) (Q i) (R i) := by
          rw [add_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hws_pos.le]
          congr 2
          simp only [w']
          field_simp [hws_pos.ne']

end JointConvexity

/-! ### 2. Mixture Decomposition of LDP Local Randomizers -/

section MixtureDecomposition

variable {X : Type*}

/-- Residual distribution $\tilde{\mathbf{p}}_i = \frac{\mathbf{p}_i - q \mathbf{p}''}{1 - q}$
($q = e^{-\varepsilon_0}$) in the LDP mixture decomposition, defaulting to `R d''` at `ε₀ = 0`
where `q = 1` and `R d = R d''`. -/
noncomputable def ldpMixtureResidual {B : ℕ} (ε₀ : ℝ) (R : X → Fin B → ℝ)
    (d d'' : X) (b : Fin B) : ℝ :=
  if ε₀ = 0 then R d'' b
  else (R d b - Real.exp (-ε₀) * R d'' b) / (1 - Real.exp (-ε₀))

/-- Unfolding formula for `ldpMixtureResidual`. -/
lemma ldpMixtureResidual_def {B : ℕ} (ε₀ : ℝ) (R : X → Fin B → ℝ) (d d'' : X) (b : Fin B) :
    ldpMixtureResidual ε₀ R d d'' b =
      if ε₀ = 0 then R d'' b
      else (R d b - Real.exp (-ε₀) * R d'' b) / (1 - Real.exp (-ε₀)) :=
  rfl

/-- For an `ε₀`-LDP discrete Markov kernel `R` with `0 ≤ ε₀`, `ldpMixtureResidual ε₀ R d d''` is a
probability distribution on `Fin B` and `R d` decomposes as
$e^{-\varepsilon_0} R(d'') + (1 - e^{-\varepsilon_0})\,\mathrm{ldpMixtureResidual}$. -/
lemma isProbDist_and_eq_mixture_ldpMixtureResidual {B : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {R : X → Fin B → ℝ} (hR : IsDiscreteMarkovKernel R) (hLDP : isLocalDP R ε₀)
    (d d'' : X) :
    IsProbDist (ldpMixtureResidual ε₀ R d d'') ∧
      ∀ b : Fin B,
        R d b = Real.exp (-ε₀) * R d'' b +
          (1 - Real.exp (-ε₀)) * ldpMixtureResidual ε₀ R d d'' b := by
  by_cases h0 : ε₀ = 0
  · subst h0
    refine ⟨?_, ?_⟩
    · have heq : ldpMixtureResidual 0 R d d'' = R d'' := by ext b; simp [ldpMixtureResidual_def]
      rw [heq]
      exact hR d''
    · intro b
      simp only [neg_zero, Real.exp_zero, one_mul, sub_self, zero_mul, add_zero]
      have h1 := (isLocalDP_iff_pointwise.mp hLDP) d d'' b
      have h2 := (isLocalDP_iff_pointwise.mp hLDP) d'' d b
      simp only [Real.exp_zero, one_mul] at h1 h2
      exact le_antisymm h1 h2
  · have hε_pos : 0 < ε₀ := lt_of_le_of_ne hε₀ (Ne.symm h0)
    have hq_lt1 : Real.exp (-ε₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε_pos)
    have h1q_pos : 0 < 1 - Real.exp (-ε₀) := sub_pos.mpr hq_lt1
    have hmix : ∀ b : Fin B,
        R d b = Real.exp (-ε₀) * R d'' b +
          (1 - Real.exp (-ε₀)) * ldpMixtureResidual ε₀ R d d'' b := by
      intro b
      simp only [ldpMixtureResidual_def, h0, ↓reduceIte]
      field_simp [h1q_pos.ne']
      ring
    refine ⟨isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩, hmix⟩
    · simp only [ldpMixtureResidual_def, h0, ↓reduceIte]
      refine div_nonneg ?_ h1q_pos.le
      have hldp_b := (isLocalDP_iff_pointwise.mp hLDP) d'' d b
      have hmul := mul_le_mul_of_nonneg_left hldp_b (Real.exp_pos (-ε₀)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      linarith
    · simp only [ldpMixtureResidual_def, h0, ↓reduceIte, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.mul_sum, (hR d).sum_eq_one, (hR d'').sum_eq_one, mul_one]
      exact div_self h1q_pos.ne'

/-- Single-coordinate multilinear expansion of `prodShuffleDist`: replacing coordinate `a` with
`q * pA + (1 - q) * pB` splits `prodShuffleDist` into `q * prodShuffleDist ... + (1 - q) * ...`. -/
lemma prodShuffleDist_update_add {B m : ℕ} (P : Fin m → Fin B → ℝ) (a : Fin m)
    (q : ℝ) (pA pB : Fin B → ℝ) (h : histogramSet B m) :
    prodShuffleDist (Function.update P a (fun b ↦ q * pA b + (1 - q) * pB b)) h =
      q * prodShuffleDist (Function.update P a pA) h +
        (1 - q) * prodShuffleDist (Function.update P a pB) h := by
  simp only [prodShuffleDist_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have hrest :
      ∏ i ∈ Finset.univ.erase a,
          Function.update P a (fun b ↦ q * pA b + (1 - q) * pB b) i (y i) =
        ∏ i ∈ Finset.univ.erase a, P i (y i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp [(Finset.mem_erase.mp hi).1]
  have hrestA :
      ∏ i ∈ Finset.univ.erase a, Function.update P a pA i (y i) =
        ∏ i ∈ Finset.univ.erase a, P i (y i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp [(Finset.mem_erase.mp hi).1]
  have hrestB :
      ∏ i ∈ Finset.univ.erase a, Function.update P a pB i (y i) =
        ∏ i ∈ Finset.univ.erase a, P i (y i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp [(Finset.mem_erase.mp hi).1]
  rw [hrest, hrestA, hrestB]
  simp only [Function.update_self]
  ring

/-- Subset-indexed mixture expansion of `prodShuffleDist`: on any subset `s : Finset (Fin m)` of
coordinates where `P i = q * pRef + (1 - q) * Ptilde i`, `prodShuffleDist P` expands over
`C ∈ s.powerset` with weights `q ^ #C * (1 - q) ^ (#s - #C)`. -/
lemma prodShuffleDist_subset_mixture {B m : ℕ} (s : Finset (Fin m))
    (P Ptilde : Fin m → Fin B → ℝ) (pRef : Fin B → ℝ) (q : ℝ)
    (hmix : ∀ i ∈ s, ∀ b : Fin B, P i b = q * pRef b + (1 - q) * Ptilde i b)
    (h : histogramSet B m) :
    prodShuffleDist P h =
      ∑ C ∈ s.powerset,
        q ^ #C * (1 - q) ^ (#s - #C) *
          prodShuffleDist (fun i ↦ if i ∈ C then pRef else if i ∈ s then Ptilde i else P i) h := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    have hP_upd : P = Function.update
        (fun i ↦ if i = a then pRef else P i) a (fun b ↦ q * pRef b + (1 - q) * Ptilde a b) := by
      ext i b
      rcases eq_or_ne i a with rfl | hia
      · simp [hmix i (Finset.mem_insert_self i s) b]
      · simp [hia]
    rw [hP_upd, prodShuffleDist_update_add]
    have hA_ih := ih (fun i ↦ if i = a then pRef else P i)
      (fun i hi b ↦ by
        have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
        simp [hia, hmix i (Finset.mem_insert_of_mem hi) b])
    have hA_eq :
        prodShuffleDist (Function.update (fun i ↦ if i = a then pRef else P i) a pRef) h =
          ∑ C ∈ s.powerset,
            q ^ #C * (1 - q) ^ (#s - #C) *
              prodShuffleDist
                (fun i ↦ if i ∈ insert a C then pRef else if i ∈ insert a s then Ptilde i else P i)
                h := by
      have hupdA : Function.update (fun i ↦ if i = a then pRef else P i) a pRef =
          fun i ↦ if i = a then pRef else P i := by
        ext i b
        rcases eq_or_ne i a with rfl | hia
        · simp
        · simp [hia]
      rw [hupdA, hA_ih]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      congr 2
      ext i b
      rcases eq_or_ne i a with rfl | hia
      · have hiC : i ∉ C := fun h ↦ ha (Finset.mem_powerset.mp hC h)
        simp [hiC, ha]
      · simp [hia]
    have hB_ih := ih (Function.update (fun i ↦ if i = a then pRef else P i) a (Ptilde a))
      (fun i hi b ↦ by
        have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
        simp [hia, hmix i (Finset.mem_insert_of_mem hi) b])
    have hB_eq :
        prodShuffleDist (Function.update (fun i ↦ if i = a then pRef else P i) a (Ptilde a)) h =
          ∑ C ∈ s.powerset,
            q ^ #C * (1 - q) ^ (#s - #C) *
              prodShuffleDist
                (fun i ↦ if i ∈ C then pRef else if i ∈ insert a s then Ptilde i else P i)
                h := by
      rw [hB_ih]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      congr 2
      ext i b
      rcases eq_or_ne i a with rfl | hia
      · have hiC : i ∉ C := fun h ↦ ha (Finset.mem_powerset.mp hC h)
        simp [hiC]
      · simp [hia]
    rw [← hP_upd, hA_eq, hB_eq, Finset.mul_sum, Finset.mul_sum, Finset.card_insert_of_notMem ha,
      Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun C hC ↦ ?_
          have hcard_le : #C ≤ #s := Finset.card_le_card (Finset.mem_powerset.mp hC)
          have hsub : #s + 1 - #C = (#s - #C) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        · refine Finset.sum_congr rfl fun C hC ↦ ?_
          have haC : a ∉ C := fun h ↦ ha (Finset.mem_powerset.mp hC h)
          rw [Finset.card_insert_of_notMem haC, Nat.add_sub_add_right, pow_succ]
          ring
      · intro C₁ hC₁ C₂ hC₂ heq
        have ha1 : a ∉ C₁ := fun h ↦ ha (Finset.mem_powerset.mp hC₁ h)
        have ha2 : a ∉ C₂ := fun h ↦ ha (Finset.mem_powerset.mp hC₂ h)
        rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, heq]
    · refine Finset.disjoint_left.mpr fun C hC1 hC2 ↦ ?_
      obtain ⟨C₀, _, rfl⟩ := Finset.mem_image.mp hC2
      exact ha (Finset.mem_powerset.mp hC1 (Finset.mem_insert_self a C₀))

end MixtureDecomposition

/-! ### 3. Coordinate-Erasure Monotonicity and Reduction to Special Case -/

section CoordinateErasure

variable {X : Type*}

private lemma sum_sub_single_one {B m : ℕ} {h : Fin B → ℕ} (hsum : ∑ j : Fin B, h j = m + 2)
    {b : Fin B} (hb : 1 ≤ h b) :
    ∑ j : Fin B, (h j - if j = b then 1 else 0) = m + 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)] at hsum ⊢
  have hrest :
      ∑ j ∈ Finset.univ.erase b, (h j - if j = b then 1 else 0) =
        ∑ j ∈ Finset.univ.erase b, h j :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [(Finset.mem_erase.mp hj).1]
  rw [hrest]
  simp only [↓reduceIte]
  omega

/-- Inserting one extra item into bin `b : Fin B` turns a histogram in `histogramSet B (m + 1)`
into a histogram in `histogramSet B (m + 2)`. -/
private def shiftHist {B m : ℕ} (b : Fin B) (h : histogramSet B (m + 1)) :
    histogramSet B (m + 2) :=
  ⟨fun j : Fin B ↦ h.1 j + if j = b then 1 else 0, by
    rw [mem_histogramSet_iff, Finset.sum_add_distrib, mem_histogramSet_iff.mp h.2]
    simp⟩

private lemma shiftHist_injective {B m : ℕ} (b : Fin B) :
    Function.Injective (shiftHist (m := m) b) := by
  intro h₁ h₂ heq
  ext j
  have hj := congrFun (congrArg Subtype.val heq) j
  dsimp only [shiftHist] at hj
  omega

/-- Extending a distribution `U` on `histogramSet B (m + 1)` to `histogramSet B (m + 2)` by
shifting bin `b : Fin B` up by `1` (and assigning `0` when `h.1 b = 0`). -/
private def liftHistDist {B m : ℕ} (b : Fin B) (U : histogramSet B (m + 1) → ℝ)
    (h : histogramSet B (m + 2)) : ℝ :=
  if hb : 1 ≤ h.1 b then
    U ⟨fun j : Fin B ↦ h.1 j - if j = b then 1 else 0,
      mem_histogramSet_iff.mpr (sum_sub_single_one (mem_histogramSet_iff.mp h.2) hb)⟩
  else 0

private lemma liftHistDist_shiftHist {B m : ℕ} (b : Fin B) (U : histogramSet B (m + 1) → ℝ)
    (h' : histogramSet B (m + 1)) :
    liftHistDist b U (shiftHist b h') = U h' := by
  have hb : 1 ≤ (shiftHist b h').1 b := by simp [shiftHist]
  simp only [liftHistDist, hb, ↓reduceDIte]
  congr 1
  ext j
  by_cases hjb : j = b
  · subst hjb; simp [shiftHist]
  · simp [shiftHist, hjb]

private lemma ternaryChiDiv_liftHistDist {B m : ℕ} (α : ℝ) (b : Fin B)
    (U V W : histogramSet B (m + 1) → ℝ) :
    ternaryChiDiv α (liftHistDist b U) (liftHistDist b V) (liftHistDist b W) =
      ternaryChiDiv α U V W := by
  classical
  let term : histogramSet B (m + 2) → ℝ≥0∞ := fun h ↦
    if liftHistDist b W h = 0 then
      if liftHistDist b U h = liftHistDist b V h then 0 else ⊤
    else ENNReal.ofReal
      (|liftHistDist b U h - liftHistDist b V h| ^ α / liftHistDist b W h ^ (α - 1))
  change ∑ h : histogramSet B (m + 2), term h = ternaryChiDiv α U V W
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun h : histogramSet B (m + 2) ↦ 1 ≤ h.1 b)]
  have hzero :
      ∑ h ∈ Finset.univ.filter (fun h : histogramSet B (m + 2) ↦ ¬ (1 ≤ h.1 b)), term h = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hnb : ¬ (1 ≤ h.1 b) := (Finset.mem_filter.mp hh).2
    simp [term, liftHistDist, hnb]
  have himg :
      (Finset.univ : Finset (histogramSet B (m + 1))).image (shiftHist b) =
        Finset.univ.filter (fun h : histogramSet B (m + 2) ↦ 1 ≤ h.1 b) := by
    ext h
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨h', rfl⟩
      simp [shiftHist]
    · intro hb
      refine ⟨⟨fun j : Fin B ↦ h.1 j - if j = b then 1 else 0,
        mem_histogramSet_iff.mpr (sum_sub_single_one (mem_histogramSet_iff.mp h.2) hb)⟩, ?_⟩
      ext j
      by_cases hjb : j = b
      · subst hjb
        have hval : h.1 j - 1 + 1 = h.1 j := Nat.sub_add_cancel hb
        simpa [shiftHist] using hval
      · simp [shiftHist, hjb]
  rw [hzero, add_zero, ← himg, Finset.sum_image (fun _ _ _ _ heq ↦ shiftHist_injective b heq),
    ternaryChiDiv_def]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  simp only [term, liftHistDist_shiftHist]

/-- Conditioning on the message `y (r.castSucc) = b` expresses `prodShuffleDist (Fin.lastCases q P)`
as the `P r`-weighted mixture of
`liftHistDist b (prodShuffleDist (Fin.lastCases q (P ∘ r.succAbove)))`. -/
private lemma prodShuffleDist_lastCases_eq_sum_lift {B m : ℕ}
    (P : Fin (m + 1) → Fin B → ℝ) (q : Fin B → ℝ) (r : Fin (m + 1))
    (h : histogramSet B (m + 2)) :
    prodShuffleDist (Fin.lastCases q P) h =
      ∑ b : Fin B,
        P r b * liftHistDist b
          (prodShuffleDist (Fin.lastCases q (fun j : Fin m ↦ P (r.succAbove j)))) h := by
  rw [prodShuffleDist_def,
    ← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin (m + 2) → Fin B ↦ y r.castSucc)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : 1 ≤ h.1 b
  · simp only [liftHistDist, hb, ↓reduceDIte, prodShuffleDist_def, Finset.mul_sum]
    set h' : histogramSet B (m + 1) :=
      ⟨fun j : Fin B ↦ h.1 j - if j = b then 1 else 0,
        mem_histogramSet_iff.mpr (sum_sub_single_one (mem_histogramSet_iff.mp h.2) hb)⟩
    refine Finset.sum_bij
      (fun (y : Fin (m + 2) → Fin B) _ ↦ fun j : Fin (m + 1) ↦ y (r.castSucc.succAbove j))
      (fun y hy ↦ by
        obtain ⟨hy1, hyb⟩ := Finset.mem_filter.mp hy
        have hyh : msgHistogram y = h.1 := (Finset.mem_filter.mp hy1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext j
        have hcard_all :
            #(Finset.univ.filter (fun i : Fin (m + 2) ↦ y i = j)) =
              #(Finset.univ.filter (fun u : Fin (m + 1) ↦ y (r.castSucc.succAbove u) = j)) +
                if y r.castSucc = j then 1 else 0 := by
          simp only [Finset.card_filter]
          rw [Fin.sum_univ_succAbove
            (fun i : Fin (m + 2) ↦ if y i = j then (1 : ℕ) else 0) r.castSucc, add_comm]
        rw [msgHistogram_apply, ← congrFun hyh j, msgHistogram_apply, hcard_all, hyb]
        by_cases hjb : b = j
        · subst hjb; simp
        · have hjb' : j ≠ b := Ne.symm hjb
          simp [hjb, hjb'])
      (fun y₁ hy₁ y₂ hy₂ heq ↦ by
        have hy1b : y₁ r.castSucc = b := (Finset.mem_filter.mp hy₁).2
        have hy2b : y₂ r.castSucc = b := (Finset.mem_filter.mp hy₂).2
        funext i
        by_cases hi : i = r.castSucc
        · subst hi; rw [hy1b, hy2b]
        · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hi
          exact congrFun heq u)
      (fun y' hy' ↦ by
        have hy'h : msgHistogram y' = h'.1 := (Finset.mem_filter.mp hy').2
        refine ⟨(Fin.insertNth r.castSucc b y' : Fin (m + 2) → Fin B), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.insertNth_apply_same _ _ _⟩
          ext j
          have hcard_all :
              #(Finset.univ.filter
                  (fun i : Fin (m + 2) ↦
                    (Fin.insertNth r.castSucc b y' : Fin (m + 2) → Fin B) i = j)) =
                #(Finset.univ.filter (fun u : Fin (m + 1) ↦ y' u = j)) +
                  if b = j then 1 else 0 := by
            simp only [Finset.card_filter]
            rw [Fin.sum_univ_succAbove
              (fun i : Fin (m + 2) ↦
                if (Fin.insertNth r.castSucc b y' : Fin (m + 2) → Fin B) i = j then (1 : ℕ) else 0)
              r.castSucc, add_comm]
            simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          rw [msgHistogram_apply, hcard_all, ← msgHistogram_apply, hy'h]
          by_cases hjb : j = b
          · subst hjb; simp only [h', ↓reduceIte]; omega
          · have hjb' : b ≠ j := Ne.symm hjb
            simp [h', hjb, hjb']
        · funext u
          simp [Fin.insertNth_apply_succAbove])
      (fun y hy ↦ by
        have hyb : y r.castSucc = b := (Finset.mem_filter.mp hy).2
        rw [Fin.prod_univ_succAbove _ r.castSucc]
        have hcast_val : Fin.lastCases q P r.castSucc (y r.castSucc) = P r b := by
          simp [hyb]
        rw [hcast_val]
        congr 1
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        refine Fin.lastCases ?_ ?_ u
        · simp
        · intro j
          have hsucc : (r.castSucc).succAbove j.castSucc = (r.succAbove j).castSucc := by
            ext
            simp only [Fin.succAbove, Fin.castSucc_lt_castSucc_iff]
            split_ifs <;> rfl
          simp [hsucc])
  · simp only [liftHistDist, hb, ↓reduceDIte, mul_zero]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨hy1, hyb⟩ := Finset.mem_filter.mp hy
    have hyh : msgHistogram y = h.1 := (Finset.mem_filter.mp hy1).2
    have hge1 : 1 ≤ h.1 b := by
      rw [← congrFun hyh b, msgHistogram_apply]
      exact Finset.card_pos.mpr ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb⟩⟩
    exact absurd hge1 hb

/-- Coordinate-erasure monotonicity of ternary $|\chi|^\alpha$-divergence: removing any shared
client distribution `P r` (`r : Fin (m + 1)`) cannot decrease the ternary $|\chi|^\alpha$-divergence
of `prodShuffleDist`. -/
theorem ternaryChiDiv_erase_le {B m : ℕ} {α : ℝ} (hα : 1 ≤ α)
    {P : Fin (m + 1) → Fin B → ℝ} (hP : ∀ i : Fin (m + 1), IsProbDist (P i))
    {pLast pLast' pLast'' : Fin B → ℝ} (hpLast'' : ∀ b : Fin B, 0 ≤ pLast'' b)
    (r : Fin (m + 1)) :
    ternaryChiDiv α
      (prodShuffleDist (Fin.lastCases pLast P))
      (prodShuffleDist (Fin.lastCases pLast' P))
      (prodShuffleDist (Fin.lastCases pLast'' P)) ≤
    ternaryChiDiv α
      (prodShuffleDist (Fin.lastCases pLast (fun j : Fin m ↦ P (r.succAbove j))))
      (prodShuffleDist (Fin.lastCases pLast' (fun j : Fin m ↦ P (r.succAbove j))))
      (prodShuffleDist (Fin.lastCases pLast'' (fun j : Fin m ↦ P (r.succAbove j)))) := by
  by_cases hB : B = 0
  · subst hB
    have hempty : IsEmpty (histogramSet 0 (m + 2)) := ⟨fun h ↦ by
      have hsum := mem_histogramSet_iff.mp h.2
      simp at hsum⟩
    simp [ternaryChiDiv_def]
  · have hB_pos : 0 < B := Nat.pos_of_ne_zero hB
    have : Nonempty (Fin B) := ⟨⟨0, hB_pos⟩⟩
    have hP_eq :
        prodShuffleDist (Fin.lastCases pLast P) =
          fun h ↦ ∑ b : Fin B, P r b *
            liftHistDist b
              (prodShuffleDist (Fin.lastCases pLast (fun j : Fin m ↦ P (r.succAbove j)))) h :=
      funext (prodShuffleDist_lastCases_eq_sum_lift P pLast r)
    have hP'_eq :
        prodShuffleDist (Fin.lastCases pLast' P) =
          fun h ↦ ∑ b : Fin B, P r b *
            liftHistDist b
              (prodShuffleDist (Fin.lastCases pLast' (fun j : Fin m ↦ P (r.succAbove j)))) h :=
      funext (prodShuffleDist_lastCases_eq_sum_lift P pLast' r)
    have hP''_eq :
        prodShuffleDist (Fin.lastCases pLast'' P) =
          fun h ↦ ∑ b : Fin B, P r b *
            liftHistDist b
              (prodShuffleDist (Fin.lastCases pLast'' (fun j : Fin m ↦ P (r.succAbove j)))) h :=
      funext (prodShuffleDist_lastCases_eq_sum_lift P pLast'' r)
    rw [hP_eq, hP'_eq, hP''_eq]
    have hnonneg_lift : ∀ b ∈ (Finset.univ : Finset (Fin B)), ∀ h : histogramSet B (m + 2),
        0 ≤ liftHistDist b
          (prodShuffleDist (Fin.lastCases pLast'' (fun j : Fin m ↦ P (r.succAbove j)))) h := by
      intro b _ h
      simp only [liftHistDist]
      split_ifs with hb
      · refine prodShuffleDist_nonneg (fun j c ↦ ?_) _
        refine Fin.lastCases ?_ ?_ j
        · simp [hpLast'' c]
        · intro u; simp [(hP (r.succAbove u)).nonneg c]
      · exact le_rfl
    calc
      ternaryChiDiv α
          (fun h ↦ ∑ b : Fin B, P r b *
            liftHistDist b
              (prodShuffleDist (Fin.lastCases pLast (fun j : Fin m ↦ P (r.succAbove j)))) h)
          (fun h ↦ ∑ b : Fin B, P r b *
            liftHistDist b
              (prodShuffleDist (Fin.lastCases pLast' (fun j : Fin m ↦ P (r.succAbove j)))) h)
          (fun h ↦ ∑ b : Fin B, P r b *
            liftHistDist b
              (prodShuffleDist (Fin.lastCases pLast'' (fun j : Fin m ↦ P (r.succAbove j)))) h) ≤
        ∑ b : Fin B, ENNReal.ofReal (P r b) *
          ternaryChiDiv α
            (liftHistDist b
              (prodShuffleDist (Fin.lastCases pLast (fun j : Fin m ↦ P (r.succAbove j)))))
            (liftHistDist b
              (prodShuffleDist (Fin.lastCases pLast' (fun j : Fin m ↦ P (r.succAbove j)))))
            (liftHistDist b
              (prodShuffleDist (Fin.lastCases pLast'' (fun j : Fin m ↦ P (r.succAbove j))))) :=
        ternaryChiDiv_sum_le hα Finset.univ (fun b _ ↦ (hP r).nonneg b) (hP r).sum_eq_one
          hnonneg_lift
      _ = ∑ b : Fin B, ENNReal.ofReal (P r b) *
            ternaryChiDiv α
              (prodShuffleDist (Fin.lastCases pLast (fun j : Fin m ↦ P (r.succAbove j))))
              (prodShuffleDist (Fin.lastCases pLast' (fun j : Fin m ↦ P (r.succAbove j))))
              (prodShuffleDist (Fin.lastCases pLast'' (fun j : Fin m ↦ P (r.succAbove j)))) := by
          simp_rw [ternaryChiDiv_liftHistDist]
      _ = ternaryChiDiv α
            (prodShuffleDist (Fin.lastCases pLast (fun j : Fin m ↦ P (r.succAbove j))))
            (prodShuffleDist (Fin.lastCases pLast' (fun j : Fin m ↦ P (r.succAbove j))))
            (prodShuffleDist (Fin.lastCases pLast'' (fun j : Fin m ↦ P (r.succAbove j)))) := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ (hP r).nonneg b),
            (hP r).sum_eq_one, ENNReal.ofReal_one, one_mul]

/-- Special $(m + 1)$-element dataset $(d_0, \dots, d_0, d_{\mathrm{last}})$ in
$\mathcal{D}_{\mathrm{same}}^{m+1}$. -/
def specialDataset (m : ℕ) (d₀ dLast : X) : Fin (m + 1) → X :=
  Fin.lastCases dLast (fun _ : Fin m ↦ d₀)

/-- Unfolding formula for `specialDataset`. -/
lemma specialDataset_def (m : ℕ) (d₀ dLast : X) :
    specialDataset m d₀ dLast = Fin.lastCases dLast (fun _ : Fin m ↦ d₀) :=
  rfl

/-- Iterated erasure of all coordinates outside `C : Finset (Fin m')` reduces the mixture term for
`C` to the special $(#C + 1)$-element dataset triple `(d'', ..., d'', d_k), (d'', ..., d'', d'_k),
(d'', ..., d'', d''_k)`. -/
private lemma ternaryChiDiv_erase_compl_le {B : ℕ} {α : ℝ} (hα : 1 ≤ α)
    {R : X → Fin B → ℝ} (hR : IsDiscreteMarkovKernel R) :
    ∀ (m' : ℕ) (Ptilde : Fin m' → Fin B → ℝ)
      (_hPtilde : ∀ i : Fin m', IsProbDist (Ptilde i))
      (d d' d'' : X) (C : Finset (Fin m')),
      ternaryChiDiv α
        (prodShuffleDist (Fin.lastCases (R d) (fun i ↦ if i ∈ C then R d'' else Ptilde i)))
        (prodShuffleDist (Fin.lastCases (R d') (fun i ↦ if i ∈ C then R d'' else Ptilde i)))
        (prodShuffleDist (Fin.lastCases (R d'') (fun i ↦ if i ∈ C then R d'' else Ptilde i))) ≤
      ternaryChiDiv α
        (shuffleMech R (specialDataset #C d'' d))
        (shuffleMech R (specialDataset #C d'' d'))
        (shuffleMech R (specialDataset #C d'' d''))
  | 0, Ptilde, _, d, d', d'', C => by
    have hC0 : C = ∅ := Finset.eq_empty_of_isEmpty C
    subst hC0
    have hfun : ∀ x : X,
        (fun i : Fin 1 ↦
          Fin.lastCases (R x)
            (fun j : Fin 0 ↦ if j ∈ (∅ : Finset (Fin 0)) then R d'' else Ptilde j) i) =
        (fun i : Fin 1 ↦ R (specialDataset 0 d'' x i)) := by
      intro x
      funext i
      refine Fin.lastCases ?_ (fun j ↦ Fin.elim0 j) i
      simp only [specialDataset_def, Fin.lastCases_last]
    simp only [Finset.card_empty, shuffleMech_eq_prodShuffleDist, hfun]
    exact le_rfl
  | m + 1, Ptilde, hPtilde, d, d', d'', C => by
    by_cases hC_all : C = Finset.univ
    · have hCcard : #C = m + 1 := by rw [hC_all, Finset.card_univ, Fintype.card_fin]
      simp only [shuffleMech_eq_prodShuffleDist]
      generalize hkC : #C = kC at hCcard ⊢
      subst hCcard
      refine le_of_eq ?_
      congr 1 <;> funext h <;> congr 1 <;> funext i <;>
        refine Fin.lastCases ?_ ?_ i <;> simp [specialDataset_def, hC_all]
    · have hex : ∃ r : Fin (m + 1), r ∉ C := by
        by_contra hall
        push Not at hall
        exact hC_all (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨r, hr⟩ := hex
      have hprob_mix : ∀ i : Fin (m + 1),
          IsProbDist (if i ∈ C then R d'' else Ptilde i) := fun i ↦ by
        split_ifs
        · exact hR d''
        · exact hPtilde i
      let C' : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ r.succAbove j ∈ C)
      have hcard_C' : #C' = #C := by
        refine Finset.card_bij
          (fun j _ ↦ r.succAbove j)
          (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (fun j₁ _ j₂ _ h ↦ Fin.succAbove_right_injective h)
          (fun i hi ↦ by
            have hir : i ≠ r := fun h ↦ hr (h ▸ hi)
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
      have hstep := ternaryChiDiv_erase_le hα hprob_mix
        (pLast := R d) (pLast' := R d') (pLast'' := R d'') (hR.nonneg d'') r
      have hrew :
          (fun j : Fin m ↦ (if r.succAbove j ∈ C then R d'' else Ptilde (r.succAbove j))) =
            (fun j : Fin m ↦ if j ∈ C' then R d'' else Ptilde (r.succAbove j)) := by
        funext j
        by_cases hj : r.succAbove j ∈ C
        · have hj' : j ∈ C' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          simp [hj, hj']
        · have hj' : j ∉ C' := fun h ↦ hj (Finset.mem_filter.mp h).2
          simp [hj, hj']
      rw [hrew] at hstep
      have hrec := ternaryChiDiv_erase_compl_le hα hR m
        (fun j : Fin m ↦ Ptilde (r.succAbove j))
        (fun j ↦ hPtilde (r.succAbove j)) d d' d'' C'
      rw [hcard_C'] at hrec
      exact hstep.trans hrec

/-- Binomial-mixture reduction to constant-prefix datasets: for any `1 ≤ k`, `0 ≤ ε₀`, `1 ≤ α`,
`ε₀`-LDP discrete Markov kernel `R`, and mutually adjacent triple `D, D', D'' : Fin k → X`
differing only at `i₀`,
$D_{|\chi|^\alpha}(\mathcal{M}_{\mathrm{sh}}(\mathcal{D}), \mathcal{M}_{\mathrm{sh}}(\mathcal{D}')
\Vert \mathcal{M}_{\mathrm{sh}}(\mathcal{D}'')) \le
\mathbb{E}_{m \sim \mathrm{Bin}(k-1, e^{-\varepsilon_0})}
[D_{|\chi|^\alpha}(\mathcal{M}_{\mathrm{sh}}(\mathcal{D}_{m+1}^{(k)}),
\mathcal{M}_{\mathrm{sh}}(\mathcal{D}_{m+1}'^{(k)}) \Vert
\mathcal{M}_{\mathrm{sh}}(\mathcal{D}_{m+1}''^{(k)}))]$. -/
theorem ternaryChiDiv_shuffleMech_le_binomial {B k : ℕ} (hk : 1 ≤ k) {ε₀ α : ℝ}
    (hε₀ : 0 ≤ ε₀) (hα : 1 ≤ α) {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) (hLDP : isLocalDP R ε₀)
    {D D' D'' : Fin k → X} {i₀ : Fin k}
    (hi₀ : ∀ i : Fin k, i ≠ i₀ → D i = D' i ∧ D i = D'' i) :
    ternaryChiDiv α (shuffleMech R D) (shuffleMech R D') (shuffleMech R D'') ≤
      ∑ m ∈ Finset.range k,
        ENNReal.ofReal (((k - 1).choose m : ℝ) *
          (Real.exp (-ε₀)) ^ m * (1 - Real.exp (-ε₀)) ^ (k - 1 - m)) *
        ternaryChiDiv α
          (shuffleMech R (specialDataset m (D'' i₀) (D i₀)))
          (shuffleMech R (specialDataset m (D'' i₀) (D' i₀)))
          (shuffleMech R (specialDataset m (D'' i₀) (D'' i₀))) := by
  obtain ⟨m', rfl⟩ : ∃ m', k = m' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let σ : Equiv.Perm (Fin (m' + 1)) := Equiv.swap i₀ (Fin.last m')
  have hperm_eq : ∀ E : Fin (m' + 1) → X,
      shuffleMech R E = prodShuffleDist (Fin.lastCases (R (E i₀))
        (fun j : Fin m' ↦ R (E (σ j.castSucc)))) := by
    intro E
    rw [shuffleMech_eq_prodShuffleDist]
    ext h
    simp only [prodShuffleDist_def]
    refine Finset.sum_bij
      (fun (y : Fin (m' + 1) → Fin B) _ ↦ y ∘ σ)
      (fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, msgHistogram_comp_perm] at hy ⊢
        exact hy)
      (fun y₁ _ y₂ _ heq ↦ by
        funext i
        simpa using congrFun heq (σ.symm i))
      (fun z hz ↦ ⟨z ∘ σ.symm, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, msgHistogram_comp_perm] at hz ⊢
        exact hz, by ext i; simp⟩)
      (fun y _ ↦ by
        rw [← Equiv.prod_comp σ (fun i ↦ R (E i) (y i))]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        refine Fin.lastCases ?_ ?_ i
        · simp [σ]
        · intro j; simp)
  rw [hperm_eq D, hperm_eq D', hperm_eq D'']
  have hagree : ∀ j : Fin m',
      D (σ j.castSucc) = D'' (σ j.castSucc) ∧ D' (σ j.castSucc) = D'' (σ j.castSucc) := by
    intro j
    have hne : σ j.castSucc ≠ i₀ := by
      intro heq
      have h1 : j.castSucc = Fin.last m' := by
        simpa [σ] using congrArg σ heq
      exact Fin.castSucc_ne_last j h1
    obtain ⟨h1, h2⟩ := hi₀ (σ j.castSucc) hne
    exact ⟨h2, h1.symm.trans h2⟩
  let Pbase : Fin m' → Fin B → ℝ := fun j ↦ R (D'' (σ j.castSucc))
  let Ptilde : Fin m' → Fin B → ℝ := fun j ↦ ldpMixtureResidual ε₀ R (D'' (σ j.castSucc)) (D'' i₀)
  have hPtilde_prob : ∀ j : Fin m', IsProbDist (Ptilde j) := fun j ↦
    (isProbDist_and_eq_mixture_ldpMixtureResidual hε₀ hR hLDP (D'' (σ j.castSucc)) (D'' i₀)).1
  have hPtilde_mix : ∀ j ∈ (Finset.univ : Finset (Fin m')), ∀ b : Fin B,
      Pbase j b = Real.exp (-ε₀) * R (D'' i₀) b + (1 - Real.exp (-ε₀)) * Ptilde j b :=
    fun j _ b ↦
      (isProbDist_and_eq_mixture_ldpMixtureResidual hε₀ hR hLDP (D'' (σ j.castSucc)) (D'' i₀)).2 b
  let wC : Finset (Fin m') → ℝ := fun C ↦
    (Real.exp (-ε₀)) ^ #C * (1 - Real.exp (-ε₀)) ^ (m' - #C)
  have hwC_nn : ∀ C ∈ (Finset.univ : Finset (Fin m')).powerset, 0 ≤ wC C := by
    intro C _
    have hq_le1 : Real.exp (-ε₀) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε₀)
    exact mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (pow_nonneg (sub_nonneg.mpr hq_le1) _)
  have hwC_sum : ∑ C ∈ (Finset.univ : Finset (Fin m')).powerset, wC C = 1 := by
    have h0 := prodShuffleDist_subset_mixture (Finset.univ : Finset (Fin m'))
      (fun _ (_ : Fin 1) ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (Real.exp (-ε₀))
      (fun _ _ _ ↦ by ring)
      ⟨fun _ ↦ m', by simp [mem_histogramSet_iff]⟩
    have hones : ∀ (Q : Fin m' → Fin 1 → ℝ),
        (∀ i b, Q i b = 1) →
        prodShuffleDist Q ⟨fun _ ↦ m', by simp [mem_histogramSet_iff]⟩ = 1 := by
      intro Q hQ
      rw [prodShuffleDist_def]
      have huniv :
          Finset.univ.filter
              (fun y : Fin m' → Fin 1 ↦ msgHistogram y = fun _ : Fin 1 ↦ m') =
            Finset.univ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        ext j
        rw [Fin.eq_zero j]
        simpa [Fin.sum_univ_one] using sum_msgHistogram y
      rw [huniv]
      simp [hQ]
    rw [hones _ (fun _ _ ↦ rfl)] at h0
    simp only [Finset.card_univ, Fintype.card_fin] at h0
    have hrhs :
        ∑ C ∈ (Finset.univ : Finset (Fin m')).powerset,
          wC C *
            prodShuffleDist
              (fun i ↦ if i ∈ C then (fun _ : Fin 1 ↦ (1 : ℝ))
                else if i ∈ (Finset.univ : Finset (Fin m')) then (fun _ : Fin 1 ↦ (1 : ℝ))
                else (fun _ : Fin 1 ↦ (1 : ℝ)))
              ⟨fun _ ↦ m', by simp [mem_histogramSet_iff]⟩ =
        ∑ C ∈ (Finset.univ : Finset (Fin m')).powerset, wC C := by
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [hones _ (fun i b ↦ by split_ifs <;> rfl), mul_one]
    linarith
  let fam : Finset (Fin m') → Fin m' → Fin B → ℝ := fun C i ↦
    if i ∈ C then R (D'' i₀) else Ptilde i
  have hmix_last : ∀ (pLast : Fin B → ℝ),
      prodShuffleDist (Fin.lastCases pLast Pbase) =
        fun h ↦ ∑ C ∈ (Finset.univ : Finset (Fin m')).powerset,
          wC C * prodShuffleDist (Fin.lastCases pLast (fam C)) h := by
    intro pLast
    ext h
    let s : Finset (Fin (m' + 1)) := Finset.univ.image Fin.castSucc
    have hs_card : #s = m' := by
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m'), Finset.card_univ,
        Fintype.card_fin]
    have hsub := prodShuffleDist_subset_mixture s
      (Fin.lastCases pLast Pbase)
      (Fin.lastCases pLast Ptilde)
      (R (D'' i₀))
      (Real.exp (-ε₀))
      (fun i hi b ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        simpa [Pbase] using hPtilde_mix j (Finset.mem_univ j) b)
      h
    rw [hsub]
    refine Finset.sum_bij
      (s := s.powerset) (t := (Finset.univ : Finset (Fin m')).powerset)
      (fun S _ ↦ Finset.univ.filter (fun j : Fin m' ↦ j.castSucc ∈ S))
      (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun S₁ hS₁ S₂ hS₂ heq ↦ by
        ext x
        have hxs₁ : x ∈ s ↔ ∃ j : Fin m', j.castSucc = x := by
          simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · obtain ⟨j, rfl⟩ := hxs₁.mp (Finset.mem_powerset.mp hS₁ hx)
          have hj : j ∈ Finset.univ.filter (fun j : Fin m' ↦ j.castSucc ∈ S₁) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          rw [heq] at hj
          exact (Finset.mem_filter.mp hj).2
        · obtain ⟨j, rfl⟩ := hxs₁.mp (Finset.mem_powerset.mp hS₂ hx)
          have hj : j ∈ Finset.univ.filter (fun j : Fin m' ↦ j.castSucc ∈ S₂) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          rw [← heq] at hj
          exact (Finset.mem_filter.mp hj).2)
      (fun C _ ↦ ⟨C.image Fin.castSucc,
        Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ C)), by
          ext j
          simp⟩)
      (fun S hS ↦ by
        set C : Finset (Fin m') := Finset.univ.filter (fun j : Fin m' ↦ j.castSucc ∈ S)
        have hS_eq : C.image Fin.castSucc = S := by
          ext x
          simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hS hx)
            exact ⟨j, hx, rfl⟩
        have hcardC : #S = #C := by
          rw [← hS_eq, Finset.card_image_of_injective _ (Fin.castSucc_injective m')]
        simp only [wC, hs_card, hcardC]
        congr 2
        funext i b
        refine Fin.lastCases ?_ ?_ i
        · have hnot : Fin.last m' ∉ S := by
            intro hmem
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hS hmem)
            exact Fin.castSucc_ne_last j hj
          have hnots : Fin.last m' ∉ s := by
            simp [s]
          simp [hnot, hnots]
        · intro j
          by_cases hj : j.castSucc ∈ S
          · have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            simp [fam, hj, hjC]
          · have hjC : j ∉ C := fun h ↦ hj (Finset.mem_filter.mp h).2
            have hjs : j.castSucc ∈ s := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            simp [fam, hj, hjC, hjs])
  have hP_base : (fun j : Fin m' ↦ R (D (σ j.castSucc))) = Pbase := by
    funext j; simp [Pbase, (hagree j).1]
  have hP'_base : (fun j : Fin m' ↦ R (D' (σ j.castSucc))) = Pbase := by
    funext j; simp [Pbase, (hagree j).2]
  have hP''_base : (fun j : Fin m' ↦ R (D'' (σ j.castSucc))) = Pbase := rfl
  rw [hP_base, hP'_base, hP''_base,
    hmix_last (R (D i₀)), hmix_last (R (D' i₀)), hmix_last (R (D'' i₀))]
  have hnonneg_fam : ∀ C ∈ (Finset.univ : Finset (Fin m')).powerset,
      ∀ h : histogramSet B (m' + 1),
        0 ≤ prodShuffleDist (Fin.lastCases (R (D'' i₀)) (fam C)) h := by
    intro C _ h
    refine prodShuffleDist_nonneg (fun i b ↦ ?_) h
    refine Fin.lastCases ?_ ?_ i
    · simp [hR.nonneg (D'' i₀) b]
    · intro j
      simp only [Fin.lastCases_castSucc, fam]
      split_ifs
      · exact hR.nonneg (D'' i₀) b
      · exact (hPtilde_prob j).nonneg b
  calc
    ternaryChiDiv α
        (fun h ↦ ∑ C ∈ (Finset.univ : Finset (Fin m')).powerset,
          wC C * prodShuffleDist (Fin.lastCases (R (D i₀)) (fam C)) h)
        (fun h ↦ ∑ C ∈ (Finset.univ : Finset (Fin m')).powerset,
          wC C * prodShuffleDist (Fin.lastCases (R (D' i₀)) (fam C)) h)
        (fun h ↦ ∑ C ∈ (Finset.univ : Finset (Fin m')).powerset,
          wC C * prodShuffleDist (Fin.lastCases (R (D'' i₀)) (fam C)) h) ≤
      ∑ C ∈ (Finset.univ : Finset (Fin m')).powerset,
        ENNReal.ofReal (wC C) *
          ternaryChiDiv α
            (prodShuffleDist (Fin.lastCases (R (D i₀)) (fam C)))
            (prodShuffleDist (Fin.lastCases (R (D' i₀)) (fam C)))
            (prodShuffleDist (Fin.lastCases (R (D'' i₀)) (fam C))) :=
      ternaryChiDiv_sum_le hα _ hwC_nn hwC_sum hnonneg_fam
    _ ≤ ∑ C ∈ (Finset.univ : Finset (Fin m')).powerset,
          ENNReal.ofReal (wC C) *
            ternaryChiDiv α
              (shuffleMech R (specialDataset #C (D'' i₀) (D i₀)))
              (shuffleMech R (specialDataset #C (D'' i₀) (D' i₀)))
              (shuffleMech R (specialDataset #C (D'' i₀) (D'' i₀))) :=
        Finset.sum_le_sum fun C _ ↦
          mul_le_mul_of_nonneg_left
            (ternaryChiDiv_erase_compl_le hα hR m' Ptilde hPtilde_prob (D i₀) (D' i₀) (D'' i₀) C)
            zero_le
    _ = ∑ m ∈ Finset.range (m' + 1),
          ENNReal.ofReal ((m'.choose m : ℝ) *
            (Real.exp (-ε₀)) ^ m * (1 - Real.exp (-ε₀)) ^ (m' - m)) *
          ternaryChiDiv α
            (shuffleMech R (specialDataset m (D'' i₀) (D i₀)))
            (shuffleMech R (specialDataset m (D'' i₀) (D' i₀)))
            (shuffleMech R (specialDataset m (D'' i₀) (D'' i₀))) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun C : Finset (Fin m') ↦ #C)
          (t := Finset.range (m' + 1))
          (fun C _ ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (le_trans (Finset.card_le_univ C) (by simp))))]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hfib_eq :
            (Finset.univ : Finset (Fin m')).powerset.filter (fun C ↦ #C = m) =
              (Finset.univ : Finset (Fin m')).powersetCard m := by
          ext C
          simp [Finset.mem_powersetCard]
        rw [hfib_eq]
        have hconst :
            ∑ C ∈ (Finset.univ : Finset (Fin m')).powersetCard m,
              ENNReal.ofReal (wC C) *
                ternaryChiDiv α
                  (shuffleMech R (specialDataset #C (D'' i₀) (D i₀)))
                  (shuffleMech R (specialDataset #C (D'' i₀) (D' i₀)))
                  (shuffleMech R (specialDataset #C (D'' i₀) (D'' i₀))) =
            ∑ _C ∈ (Finset.univ : Finset (Fin m')).powersetCard m,
              ENNReal.ofReal ((Real.exp (-ε₀)) ^ m * (1 - Real.exp (-ε₀)) ^ (m' - m)) *
                ternaryChiDiv α
                  (shuffleMech R (specialDataset m (D'' i₀) (D i₀)))
                  (shuffleMech R (specialDataset m (D'' i₀) (D' i₀)))
                  (shuffleMech R (specialDataset m (D'' i₀) (D'' i₀))) := by
          refine Finset.sum_congr rfl fun C hC ↦ ?_
          have hCm : #C = m := (Finset.mem_powersetCard.mp hC).2
          generalize hkC : #C = kC at hCm ⊢
          subst hCm
          simp [wC, hkC]
        rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        ring_nf

/-- Antitonicity of $E_m$ on constant-prefix datasets: for all `m : ℕ` and `1 ≤ α`, adding an
extra shared copy of `d₀` cannot increase the ternary $|\chi|^\alpha$-divergence of
`shuffleMech R`. -/
theorem ternaryChiDiv_special_antitone {B : ℕ} (m : ℕ) {α : ℝ} (hα : 1 ≤ α)
    {R : X → Fin B → ℝ} (hR : IsDiscreteMarkovKernel R) (d₀ d d' d'' : X) :
    ternaryChiDiv α
      (shuffleMech R (specialDataset (m + 1) d₀ d))
      (shuffleMech R (specialDataset (m + 1) d₀ d'))
      (shuffleMech R (specialDataset (m + 1) d₀ d'')) ≤
    ternaryChiDiv α
      (shuffleMech R (specialDataset m d₀ d))
      (shuffleMech R (specialDataset m d₀ d'))
      (shuffleMech R (specialDataset m d₀ d'')) := by
  simp only [shuffleMech_eq_prodShuffleDist]
  have hspec : ∀ (n : ℕ) (dLast : X),
      (fun i : Fin (n + 1) ↦ R (specialDataset n d₀ dLast i)) =
        Fin.lastCases (R dLast) (fun _ : Fin n ↦ R d₀) := by
    intro n dLast
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [specialDataset_def]
  rw [hspec (m + 1) d, hspec (m + 1) d', hspec (m + 1) d'',
    hspec m d, hspec m d', hspec m d'']
  exact ternaryChiDiv_erase_le hα (fun _ ↦ hR d₀) (hR.nonneg d'') (0 : Fin (m + 1))

end CoordinateErasure

end Papers.arxiv_2107_08763
