module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Random Feature Antisymmetric Initialization and Telgarsky Margin Concentration

Formalization of `claim::concen::1` and repaired `claim::concen-2` from Appendix I
(`text.tex:2183-2196, 2257-2333`) of `arXiv:2104.11895v1`.

## Formalization Notes
`claim::concen-2` (`text.tex:2191-2196`) fails for general `β ∈ [0, 1]^n` when `ε > 0`
(putting mass solely on an outlier sample `i₀`), requires `γ ≤ 1` when replacing good indicators
by `γ / 2`, and uses two-sided Hoeffding bound `2 exp(-M γ² / 4)` (`M ≥ 4 ln(4n/δ)/γ²`). We
formalize the uniform `β = 1_n` bound `r * (γ / 2 - 3 * ε₀) * n` together with the weighted bound
for all `β` supported on good samples. (`claim::concen::1` holds as stated with `2n exp(-4 M t²)`.)

## Main declarations
- `Papers.arxiv_2104_11895.altSign`, `Papers.arxiv_2104_11895.randFeatInitTerm`,
  `Papers.arxiv_2104_11895.claim_concen_1`: antisymmetric random-feature initialization and
  Hoeffding concentration (`claim::concen::1`).
- `Papers.arxiv_2104_11895.telgarskySphereScore`,
  `Papers.arxiv_2104_11895.telgarskyEmpScore`,
  `Papers.arxiv_2104_11895.claim_concen_2_repaired`: repaired `claim::concen-2`.
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators NNReal
open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability

namespace Papers.arxiv_2104_11895

/-- Alternating sign coefficients `a_j = +1` for `j < M` and `a_j = -1` for `M ≤ j` (L2154). -/
@[nolint defsWithUnderscore]
def altSign (M : ℕ) (j : Fin (2 * M)) : ℝ :=
  if j.1 < M then 1 else -1

@[simp] lemma altSign_lt {M : ℕ} {j : Fin (2 * M)} (hj : j.1 < M) : altSign M j = 1 := by
  simp [altSign, hj]

@[simp] lemma altSign_ge {M : ℕ} {j : Fin (2 * M)} (hj : M ≤ j.1) : altSign M j = -1 := by
  simp [altSign, not_lt.mpr hj]

lemma abs_altSign {M : ℕ} (j : Fin (2 * M)) : |altSign M j| = 1 := by
  by_cases hj : j.1 < M <;> simp [altSign, hj]

lemma altSign_sq {M : ℕ} (j : Fin (2 * M)) : altSign M j * altSign M j = 1 := by
  by_cases hj : j.1 < M <;> simp [altSign, hj]

/-- Antisymmetric random feature average `(1/(2M)) ∑_{j=0}^{2M-1} a_j (⟪ω_j, x⟫)_+` (L2186). -/
@[nolint defsWithUnderscore]
def randFeatInitTerm {d M : ℕ}
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (2 * (M : ℝ))) *
    ∑ j : Fin (2 * M), altSign M j * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ

lemma randFeatInitTerm_def {d M : ℕ}
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    randFeatInitTerm ω x = (1 / (2 * (M : ℝ))) *
      ∑ j : Fin (2 * M), altSign M j * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ := by
  rw [randFeatInitTerm]

private def spherePairEquiv (M : ℕ) : Fin M × Fin 2 ≃ Fin (2 * M) where
  toFun p := ⟨p.1.1 + p.2.1 * M, by
    rcases p with ⟨⟨k, hk⟩, ⟨s, hs⟩⟩
    interval_cases s <;> simp <;> omega⟩
  invFun j := if hj : j.1 < M then (⟨j.1, hj⟩, 0) else (⟨j.1 - M, by omega⟩, 1)
  left_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨s, hs⟩⟩
    interval_cases s
    · simp [hk]
    · simp only [Fin.isValue, one_mul]
      split_ifs with h
      · omega
      · simp
  right_inv j := by
    by_cases hj : j.1 < M
    · simp [hj]
    · simp only [hj, ↓reduceDIte, Fin.isValue, Fin.val_one, one_mul]
      ext
      dsimp
      omega

/-- Symmetrized average `(1/M) ∑_{k=0}^{M-1} ((⟪ω_k, x⟫)_+ - (⟪ω_{M+k}, x⟫)_+) / 2` equals
`randFeatInitTerm`. -/
lemma randFeatInitTerm_eq_pair_avg {d M : ℕ}
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    randFeatInitTerm ω x = (1 / (M : ℝ)) * ∑ k : Fin M,
      (relu ⟪(ω ⟨k.1, by omega⟩ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ -
        relu ⟪(ω ⟨k.1 + M, by omega⟩ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) / 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [randFeatInitTerm]
  have hre : (∑ j : Fin (2 * M), altSign M j * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) =
      ∑ k : Fin M, (relu ⟪(ω ⟨k.1, by omega⟩ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ -
        relu ⟪(ω ⟨k.1 + M, by omega⟩ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) := by
    have he := Fintype.sum_equiv (spherePairEquiv M)
      (fun p ↦ altSign M (spherePairEquiv M p) *
        relu ⟪(ω (spherePairEquiv M p) : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)
      (fun j ↦ altSign M j * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) (fun _ ↦ rfl)
    rw [← he, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : spherePairEquiv M (k, 0) = ⟨k.1, by omega⟩ := by ext; simp [spherePairEquiv]
    have h1 : spherePairEquiv M (k, 1) = ⟨k.1 + M, by omega⟩ := by ext; simp [spherePairEquiv]
    rw [h0, h1, altSign_lt k.2, altSign_ge (by simp)]
    ring
  rw [randFeatInitTerm, hre, ← Finset.sum_div, div_eq_mul_inv]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ring

private lemma sum_altSign_eq_zero (M : ℕ) : ∑ j : Fin (2 * M), altSign M j = 0 := by
  have he := Fintype.sum_equiv (spherePairEquiv M)
    (fun p ↦ altSign M (spherePairEquiv M p)) (fun j ↦ altSign M j) (fun _ ↦ rfl)
  rw [← he, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h0 : spherePairEquiv M (k, 0) = ⟨k.1, by omega⟩ := by ext; simp [spherePairEquiv]
  have h1 : spherePairEquiv M (k, 1) = ⟨k.1 + M, by omega⟩ := by ext; simp [spherePairEquiv]
  rw [h0, h1, altSign_lt k.2, altSign_ge (by simp)]
  ring

/-- Pointwise `claim::concen::1` for `1` sample `x`:
`P(|(1/(2M)) ∑ a_j (⟪ω_j, x⟫)_+| ≥ t) ≤ 2 * exp(-4 M t²)`. -/
lemma claim_concen_1_single_point {d M : ℕ} (hM : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ω : Fin (2 * M) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hindep : iIndepFun ω P)
    (hlaw : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ξ | t ≤ |randFeatInitTerm (fun j ↦ ω j ξ) x|} ≤
      2 * Real.exp (-4 * (M : ℝ) * t ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : sphere (0 : E) 1 → ℝ := fun u ↦ relu ⟪(u : E), x⟫_ℝ
  have hg_cont : Continuous g :=
    (continuous_subtype_val.inner continuous_const).max continuous_const
  have hg_meas : Measurable g := hg_cont.measurable
  let μs := uniformSphereMeasure E
  let m : ℝ := ∫ u, g u ∂μs
  let Z : Fin (2 * M) → Ω → ℝ := fun j ξ ↦ altSign M j * (g (ω j ξ) - m)
  have hindZ : iIndepFun Z P :=
    hindep.comp₀ (fun j u ↦ altSign M j * (g u - m)) (fun j ↦ (hlaw j).aemeasurable)
      fun j ↦ by
        rw [(hlaw j).map_eq]
        exact (measurable_const.mul (hg_meas.sub_const m)).aemeasurable
  have haeZ : ∀ j, AEMeasurable (Z j) P := fun j ↦
    (measurable_const.mul (hg_meas.sub_const m)).aemeasurable.comp_aemeasurable
      (hlaw j).aemeasurable
  have hg_bdd : ∀ u : sphere (0 : E) 1, 0 ≤ g u ∧ g u ≤ 1 := fun u ↦ by
    refine ⟨relu_nonneg _, (relu_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)⟩
    rw [mem_sphere_zero_iff_norm.mp u.2, one_mul]; exact hx
  let a_j : Fin (2 * M) → ℝ := fun j ↦ if j.1 < M then -m else m - 1
  have hbddZ : ∀ j, ∀ᵐ ξ ∂P, Z j ξ ∈ Set.Icc (a_j j) (a_j j + 1) := fun j ↦
    Filter.Eventually.of_forall fun ξ ↦ by
      have hgu := hg_bdd (ω j ξ)
      dsimp only [Z, a_j]
      by_cases hj : j.1 < M
      · simp only [hj, ↓reduceIte, altSign_lt hj, one_mul]
        exact ⟨by linarith [hgu.1], by linarith [hgu.2]⟩
      · have hjge : M ≤ j.1 := not_lt.mp hj
        simp only [hj, ↓reduceIte, altSign_ge hjge]
        exact ⟨by linarith [hgu.2], by linarith [hgu.1]⟩
  have hint_g : ∀ j, Integrable (fun ξ ↦ g (ω j ξ)) P := fun j ↦ by
    refine Integrable.of_bound
      (hg_meas.comp_aemeasurable (hlaw j).aemeasurable).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (relu_nonneg _)]
    exact (hg_bdd (ω j ξ)).2
  have hmeanZ : ∀ j, P[Z j] = 0 := fun j ↦ by
    have hlawj := (hlaw j).integral_comp hg_meas.aestronglyMeasurable
    dsimp [Z]
    rw [integral_const_mul, integral_sub (hint_g j) (integrable_const m), integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    change altSign M j * (∫ ξ, (g ∘ ω j) ξ ∂P - m) = 0
    rw [hlawj, sub_self, mul_zero]
  let c : ℝ≥0 := (‖(1 : ℝ)‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = 1 / 4 := by dsimp [c]; norm_num
  have hsubG : ∀ j ∈ (Finset.univ : Finset (Fin (2 * M))), HasSubgaussianMGF (Z j) c P := by
    intro j _
    have hc_eq : (‖(a_j j + 1) - a_j j‖₊ / 2) ^ 2 = c := by
      have h1 : (a_j j + 1) - a_j j = 1 := by ring
      dsimp [c]; rw [h1]
    rw [← hc_eq]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (haeZ j) (hbddZ j) (hmeanZ j)
  have hpos_sum := HasSubgaussianMGF.sum_of_iIndepFun hindZ hsubG
  have hneg_sum :
      HasSubgaussianMGF (fun ξ ↦ ∑ j : Fin (2 * M), -Z j ξ) (∑ _ : Fin (2 * M), c) P :=
    HasSubgaussianMGF.sum_of_iIndepFun (hindZ.comp (fun _ z ↦ -z) (fun _ ↦ measurable_neg))
      fun j _ ↦ (hsubG j (Finset.mem_univ j)).neg
  have hMpos : (0 : ℝ) < 2 * M := by positivity
  have htail_pos := hpos_sum.measure_ge_le (mul_nonneg hMpos.le ht)
  have htail_neg := hneg_sum.measure_ge_le (mul_nonneg hMpos.le ht)
  have hsum_c : (∑ _ : Fin (2 * M), (c : ℝ)) = (M : ℝ) / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_val]
    push_cast; ring
  have hexp_eq : -((2 * (M : ℝ) * t) ^ 2) / (2 * ∑ _ : Fin (2 * M), (c : ℝ)) =
      -4 * (M : ℝ) * t ^ 2 := by
    rw [hsum_c]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp; ring
  have hZ_eq : ∀ ξ, randFeatInitTerm (fun j ↦ ω j ξ) x =
      (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), Z j ξ := fun ξ ↦ by
    rw [randFeatInitTerm_def]
    congr 1
    dsimp [Z]
    have hsum_alt := sum_altSign_eq_zero M
    calc ∑ j : Fin (2 * M), altSign M j * g (ω j ξ)
        = (∑ j : Fin (2 * M), altSign M j * g (ω j ξ)) -
            (∑ j : Fin (2 * M), altSign M j) * m := by
          rw [hsum_alt, zero_mul, sub_zero]
      _ = ∑ j : Fin (2 * M), altSign M j * (g (ω j ξ) - m) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  simp_rw [hZ_eq]
  have hset : {ξ | t ≤ |(1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), Z j ξ|} ⊆
      {ξ | (2 * (M : ℝ)) * t ≤ ∑ j : Fin (2 * M), Z j ξ} ∪
      {ξ | (2 * (M : ℝ)) * t ≤ -∑ j : Fin (2 * M), Z j ξ} := by
    intro ξ hξ
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hξ ⊢
    rw [abs_mul, abs_of_nonneg (by positivity), one_div, ← div_eq_inv_mul, le_div_iff₀ hMpos,
      mul_comm _ (2 * (M : ℝ))] at hξ
    rcases le_abs'.mp hξ with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have hunion : P.real {ξ | t ≤ |(1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), Z j ξ|} ≤
      P.real {ξ | (2 * (M : ℝ)) * t ≤ ∑ j : Fin (2 * M), Z j ξ} +
        P.real {ξ | (2 * (M : ℝ)) * t ≤ -∑ j : Fin (2 * M), Z j ξ} :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hset)).trans (measureReal_union_le _ _)
  have hle : P.real {ξ | t ≤ |(1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), Z j ξ|} ≤
      Real.exp (-4 * (M : ℝ) * t ^ 2) + Real.exp (-4 * (M : ℝ) * t ^ 2) := by
    refine hunion.trans (add_le_add ?_ ?_)
    · have h1 := htail_pos
      rw [NNReal.coe_sum, hexp_eq] at h1
      exact h1
    · have h2 := htail_neg
      rw [NNReal.coe_sum, hexp_eq] at h2
      simpa [Finset.sum_neg_distrib] using h2
  linarith

/-- **Claim 1 (`claim::concen::1`, L2183–2189)**: uniform over all `β ∈ [0, 1]^n`,
`P(∀ β ∈ [0, 1]^n, |∑_i y_i β_i randFeatInitTerm ω x_i| ≤ t ∑_i β_i) ≥ 1 - 2n exp(-4 M t²)`. -/
lemma claim_concen_1 {d n M : ℕ} (hM : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ω : Fin (2 * M) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hindep : iIndepFun ω P)
    (hlaw : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) ≤
      P.real {ξ | ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
        |∑ i : Fin n, y i * β i * randFeatInitTerm (fun j ↦ ω j ξ) (x i)| ≤
          t * ∑ i : Fin n, β i} := by
  let good' : Set Ω := {ξ | ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
    |∑ i : Fin n, y i * β i * randFeatInitTerm (fun j ↦ ω j ξ) (x i)| ≤
      t * ∑ i : Fin n, β i}
  let bad : Fin n → Set Ω := fun i ↦ {ξ | t ≤ |randFeatInitTerm (fun j ↦ ω j ξ) (x i)|}
  let badStrict : Fin n → Set Ω := fun i ↦ {ξ | t < |randFeatInitTerm (fun j ↦ ω j ξ) (x i)|}
  let good : Set Ω := ⋂ i : Fin n, (badStrict i)ᶜ
  have hgood_sub : good ⊆ good' := by
    intro ξ hξ β hβ
    have hpt : ∀ i, |randFeatInitTerm (fun j ↦ ω j ξ) (x i)| ≤ t := fun i ↦ by
      have hi := Set.mem_iInter.mp hξ i
      exact le_of_not_gt hi
    calc |∑ i : Fin n, y i * β i * randFeatInitTerm (fun j ↦ ω j ξ) (x i)|
        ≤ ∑ i : Fin n, |y i * β i * randFeatInitTerm (fun j ↦ ω j ξ) (x i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, β i * t := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hyabs : |y i| = 1 := by rcases hy i with h | h <;> simp [h]
          rw [abs_mul, abs_mul, hyabs, one_mul, abs_of_nonneg (hβ i).1]
          exact mul_le_mul_of_nonneg_left (hpt i) (hβ i).1
      _ = t * ∑ i : Fin n, β i := by
          rw [← Finset.sum_mul, mul_comm]
  let ω' : Fin (2 * M) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun j ↦ (hlaw j).aemeasurable.mk (ω j)
  let badStrict' : Fin n → Set Ω := fun i ↦ {ξ | t < |randFeatInitTerm (fun j ↦ ω' j ξ) (x i)|}
  let goodMk : Set Ω := ⋂ i : Fin n, (badStrict' i)ᶜ
  have hae_ω : ∀ᵐ ξ ∂P, ∀ j, ω' j ξ = ω j ξ :=
    ae_all_iff.mpr fun j ↦ (hlaw j).aemeasurable.ae_eq_mk.symm
  have h_ae_sub : ∀ᵐ ξ ∂P, ξ ∈ goodMk → ξ ∈ good' := by
    filter_upwards [hae_ω] with ξ hξ hmem
    refine hgood_sub ?_
    refine Set.mem_iInter.mpr fun i ↦ ?_
    have hi := Set.mem_iInter.mp hmem i
    have hfun : (fun j ↦ ω' j ξ) = fun j ↦ ω j ξ := funext hξ
    simpa [badStrict, badStrict', hfun] using hi
  have hterm_meas :
      ∀ i, Measurable (fun ξ ↦ |randFeatInitTerm (fun j ↦ ω' j ξ) (x i)|) := fun i ↦ by
    have hm : Measurable (fun ξ ↦ randFeatInitTerm (fun j ↦ ω' j ξ) (x i)) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      refine measurable_const.mul ?_
      have hω'j : Measurable (ω' j) := (hlaw j).aemeasurable.measurable_mk
      exact (((continuous_subtype_val.inner continuous_const).max continuous_const).measurable.comp
        hω'j)
    exact continuous_abs.measurable.comp hm
  have hgoodMk_meas : MeasurableSet goodMk :=
    MeasurableSet.iInter fun i ↦ (MeasurableSet.compl (hterm_meas i measurableSet_Ioi))
  have h_mk_le_good' : P.real goodMk ≤ P.real good' :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h_ae_sub)
  have hcompl_eq : goodMkᶜ = ⋃ i : Fin n, badStrict' i := by
    simp [goodMk, Set.compl_iInter]
  have hbad_le :
      ∀ i : Fin n, P.real (badStrict' i) ≤ 2 * Real.exp (-4 * (M : ℝ) * t ^ 2) := fun i ↦ by
    have hsub_ae : badStrict' i ≤ᵐ[P] bad i := by
      filter_upwards [hae_ω] with ξ hξ hmem
      have hfun : (fun j ↦ ω' j ξ) = fun j ↦ ω j ξ := funext hξ
      dsimp [badStrict'] at hmem
      rw [hfun] at hmem
      exact le_of_lt hmem
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
      (claim_concen_1_single_point hM ω hindep hlaw (hx i) ht)
  have hunion : P.real goodMkᶜ ≤ 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) := by
    rw [hcompl_eq]
    calc P.real (⋃ i : Fin n, badStrict' i)
        ≤ ∑ i : Fin n, P.real (badStrict' i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin n, 2 * Real.exp (-4 * (M : ℝ) * t ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hbad_le i
      _ = 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hgoodMk_ge : 1 - 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) ≤ P.real goodMk := by
    have hcomp := measureReal_compl (μ := P) hgoodMk_meas
    rw [probReal_univ] at hcomp
    linarith
  exact hgoodMk_ge.trans h_mk_le_good'

/-- Auxiliary good-sample score along `vbar`: `y * ∫_{S^{d-1}} 1_{⟪x,ω⟫ ≥ 0} ⟪vbar ω, x⟫ μ(dω)`. -/
@[nolint defsWithUnderscore]
def telgarskySphereScore {d : ℕ}
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  y * ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    (if 0 ≤ ⟪x, (ω : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar ω, x⟫_ℝ else 0)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

lemma telgarskySphereScore_def {d : ℕ}
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    telgarskySphereScore vbar x y = y * ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (if 0 ≤ ⟪x, (ω : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar ω, x⟫_ℝ else 0)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  rw [telgarskySphereScore]

/-- Empirical `2M`-feature score `(y / (2M)) ∑_j 1_{⟪x, ω_j⟫ ≥ 0} ⟪vbar ω_j, x⟫`. -/
@[nolint defsWithUnderscore]
def telgarskyEmpScore {d M : ℕ}
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  y / (2 * (M : ℝ)) * ∑ j : Fin (2 * M),
    if 0 ≤ ⟪x, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω j), x⟫_ℝ else 0

lemma telgarskyEmpScore_def {d M : ℕ}
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    telgarskyEmpScore vbar ω x y = y / (2 * (M : ℝ)) * ∑ j : Fin (2 * M),
      if 0 ≤ ⟪x, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω j), x⟫_ℝ else 0 := by
  rw [telgarskyEmpScore]

lemma measurable_telgarskySphereScore {d : ℕ}
    {vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)}
    (hvbar : Measurable vbar) :
    Measurable (fun xy : EuclideanSpace ℝ (Fin d) × ℝ ↦
      telgarskySphereScore vbar xy.1 xy.2) := by
  refine measurable_snd.mul ?_
  let F : (EuclideanSpace ℝ (Fin d) × ℝ) × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun q ↦ if 0 ≤ ⟪q.1.1, (q.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar q.2, q.1.1⟫_ℝ else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le measurable_const
        ((continuous_fst.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd)).measurable
    · exact (hvbar.comp measurable_snd).inner (measurable_fst.comp measurable_fst)
  exact (hF_meas.stronglyMeasurable.integral_prod_right').measurable

/-- Note: the paper (`text.tex:2316`) writes `1 - 2 exp(-M γ²)`, whereas Hoeffding on
`2M` independent terms in `[-1, 1]` (`c = 1`, width `2`) with deviation `γ / 2` gives
`2 exp(-(2M * (γ/2))² / (2 * 2M * 1)) = 2 exp(-M γ² / 4)`. -/
lemma telgarskyEmpScore_concentration {d M : ℕ} (hM : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω] {Pω : Measure Ω} [IsProbabilityMeasure Pω]
    (ω : Fin (2 * M) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hindep : iIndepFun ω Pω)
    (hlaw : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (hvbar_meas : Measurable vbar) (hvbar_norm : ∀ u, ‖vbar u‖ ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1)
    {y : ℝ} (hy : y = 1 ∨ y = -1)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    Pω.real {ξ | gamma / 2 ≤ |telgarskyEmpScore vbar (fun j ↦ ω j ξ) x y -
        telgarskySphereScore vbar x y|} ≤
      2 * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun u ↦
    y * (if 0 ≤ ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar u, x⟫_ℝ else 0)
  have hg_meas : Measurable g := by
    refine measurable_const.mul (Measurable.ite ?_ ?_ measurable_const)
    · exact measurableSet_le measurable_const
        (continuous_const.inner continuous_subtype_val).measurable
    · exact (hvbar_meas.inner measurable_const)
  have hg_bdd : ∀ u, g u ∈ Set.Icc (-1 : ℝ) 1 := fun u ↦ by
    have hinner : |⟪vbar u, x⟫_ℝ| ≤ 1 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖vbar u‖ * ‖x‖ ≤ 1 * 1 := mul_le_mul (hvbar_norm u) hx (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hyabs : |y| = 1 := by rcases hy with rfl | rfl <;> simp
    dsimp [g]
    split_ifs
    · have hgu : |y * ⟪vbar u, x⟫_ℝ| ≤ 1 := by rw [abs_mul, hyabs, one_mul]; exact hinner
      exact abs_le.mp hgu
    · simp
  let μs := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let m : ℝ := ∫ u, g u ∂μs
  let Y : Fin (2 * M) → Ω → ℝ := fun j ξ ↦ g (ω j ξ) - m
  have hindY : iIndepFun Y Pω :=
    hindep.comp₀ (fun _ u ↦ g u - m) (fun j ↦ (hlaw j).aemeasurable)
      fun j ↦ by
        rw [(hlaw j).map_eq]
        exact (hg_meas.sub_const m).aemeasurable
  have haeY : ∀ j, AEMeasurable (Y j) Pω := fun j ↦
    ((hg_meas.aemeasurable.comp_aemeasurable (hlaw j).aemeasurable)).sub_const m
  have hbddY : ∀ j, ∀ᵐ ξ ∂Pω, Y j ξ ∈ Set.Icc (-1 - m) (1 - m) := fun j ↦
    Filter.Eventually.of_forall fun ξ ↦ by
      have h := hg_bdd (ω j ξ)
      dsimp only [Y]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmeanY : ∀ j, Pω[Y j] = 0 := fun j ↦ by
    have hintj : Integrable (fun ξ ↦ g (ω j ξ)) Pω := by
      refine Integrable.of_bound
        (hg_meas.aemeasurable.comp_aemeasurable (hlaw j).aemeasurable).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]; exact hg_bdd (ω j ξ)
    have hlawj := (hlaw j).integral_comp hg_meas.aestronglyMeasurable
    dsimp [Y]
    rw [integral_sub hintj (integrable_const m), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
    change ∫ ξ, (g ∘ ω j) ξ ∂Pω - m = 0
    rw [hlawj, sub_self]
  let c : ℝ≥0 := (‖(1 - m) - (-1 - m)‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = 1 := by
    have hr : (1 - m) - (-1 - m) = (2 : ℝ) := by ring
    dsimp [c]
    rw [hr]
    norm_num
  have hsubG : ∀ j ∈ (Finset.univ : Finset (Fin (2 * M))), HasSubgaussianMGF (Y j) c Pω :=
    fun j _ ↦ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (haeY j) (hbddY j) (hmeanY j)
  have hpos_sum := HasSubgaussianMGF.sum_of_iIndepFun hindY hsubG
  have hneg_sum :
      HasSubgaussianMGF (fun ξ ↦ ∑ j : Fin (2 * M), -Y j ξ) (∑ _ : Fin (2 * M), c) Pω :=
    HasSubgaussianMGF.sum_of_iIndepFun (hindY.comp (fun _ z ↦ -z) (fun _ ↦ measurable_neg))
      fun j _ ↦ (hsubG j (Finset.mem_univ j)).neg
  have hMpos : (0 : ℝ) < 2 * M := by positivity
  have htail_pos := hpos_sum.measure_ge_le (mul_nonneg hMpos.le (by positivity : 0 ≤ gamma / 2))
  have htail_neg := hneg_sum.measure_ge_le (mul_nonneg hMpos.le (by positivity : 0 ≤ gamma / 2))
  have hsum_c : (∑ _ : Fin (2 * M), (c : ℝ)) = 2 * (M : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_val, mul_one]
    push_cast; ring
  have hexp : -(((2 * (M : ℝ)) * (gamma / 2)) ^ 2) / (2 * ∑ _ : Fin (2 * M), (c : ℝ)) =
      -((M : ℝ) * gamma ^ 2) / 4 := by
    rw [hsum_c]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp; ring
  have hdiff : ∀ ξ, telgarskyEmpScore vbar (fun j ↦ ω j ξ) x y - telgarskySphereScore vbar x y =
      (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), Y j ξ := fun ξ ↦ by
    have hm_eq : telgarskySphereScore vbar x y = m := by
      dsimp [telgarskySphereScore, m, g]
      rw [← integral_const_mul]
    rw [hm_eq]
    dsimp [telgarskyEmpScore, Y, g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hcard : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    rw [hcard, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have hsum_eq :
        (∑ i : Fin (2 * M), y / (2 * (M : ℝ)) *
          if 0 ≤ ⟪x, (ω i ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω i ξ), x⟫_ℝ else 0) =
        ∑ i : Fin (2 * M), 1 / (2 * (M : ℝ)) *
          (y * if 0 ≤ ⟪x, (ω i ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then
            ⟪vbar (ω i ξ), x⟫_ℝ else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_eq]
    have hcancel : (1 / (2 * (M : ℝ))) * (2 * (M : ℝ) * m) = m := by field_simp
    rw [hcancel]
  have hset : {ξ | gamma / 2 ≤ |telgarskyEmpScore vbar (fun j ↦ ω j ξ) x y -
        telgarskySphereScore vbar x y|} ⊆
      {ξ | (2 * (M : ℝ)) * (gamma / 2) ≤ ∑ j : Fin (2 * M), Y j ξ} ∪
      {ξ | (2 * (M : ℝ)) * (gamma / 2) ≤ -∑ j : Fin (2 * M), Y j ξ} := by
    intro ξ hξ
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hξ ⊢
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity), one_div, ← div_eq_inv_mul,
      le_div_iff₀ hMpos, mul_comm _ (2 * (M : ℝ))] at hξ
    rcases le_abs'.mp hξ with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have hunion : Pω.real {ξ | gamma / 2 ≤ |telgarskyEmpScore vbar (fun j ↦ ω j ξ) x y -
        telgarskySphereScore vbar x y|} ≤
      Pω.real {ξ | (2 * (M : ℝ)) * (gamma / 2) ≤ ∑ j : Fin (2 * M), Y j ξ} +
        Pω.real {ξ | (2 * (M : ℝ)) * (gamma / 2) ≤ -∑ j : Fin (2 * M), Y j ξ} :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hset)).trans (measureReal_union_le _ _)
  have hle : Pω.real {ξ | gamma / 2 ≤ |telgarskyEmpScore vbar (fun j ↦ ω j ξ) x y -
        telgarskySphereScore vbar x y|} ≤
      Real.exp (-((M : ℝ) * gamma ^ 2) / 4) + Real.exp (-((M : ℝ) * gamma ^ 2) / 4) := by
    refine hunion.trans (add_le_add ?_ ?_)
    · have h1 := htail_pos
      rw [NNReal.coe_sum, hexp] at h1
      exact h1
    · have h2 := htail_neg
      rw [NNReal.coe_sum, hexp] at h2
      simpa [Finset.sum_neg_distrib] using h2
  linarith

/-- **Repaired `claim::concen-2` (uniform `β = 1_n` and good-sample `β`)**:
`claim::concen-2` (L2191–2196) fails for general `β ∈ [0, 1]^n` when `ε > 0`, and replacing good
indicators by `γ / 2` yields `r * (γ / 2 - 3 * ε₀) * n` on `β = 1_n` plus `(r * γ / 2) * ∑ β_i`
whenever `β` is supported on good samples. Also note that `M ≥ 4 ln(4n / δ) / γ²` matches the
exact two-sided Hoeffding exponent `-M γ² / 4` (versus `ln(4n/δ)/γ²` in L2192). -/
lemma claim_concen_2_repaired {d n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {Ωx Ωω : Type*} [MeasurableSpace Ωx] [MeasurableSpace Ωω]
    {Px : Measure Ωx} [IsProbabilityMeasure Px]
    {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) Pdata Px)
    {eps gamma delta : ℝ} (hdelta : 0 < delta)
    (htel : TelgarskyAssumptions Pdata eps gamma)
    (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hω_indep : iIndepFun ω Pω)
    (hω_law : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    (r eps0 : ℝ) (hr : 0 ≤ r) (heps0 : eps ≤ eps0)
    (hn_cond : Real.log (2 / delta) / (2 * eps0 ^ 2) ≤ (n : ℝ))
    (hM_cond : 4 * Real.log (4 * (n : ℝ) / delta) / gamma ^ 2 ≤ (M : ℝ))
    (heps0_pos : 0 < eps0) :
    ∃ vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d),
      Measurable vbar ∧ (∀ u, ‖vbar u‖ ≤ 1) ∧
      1 - delta ≤ (Px.prod Pω).real {p : Ωx × Ωω |
        (∀ i, ‖X i p.1‖ ≤ 1 ∧ (Y i p.1 = 1 ∨ Y i p.1 = -1)) ∧
        (r * (gamma / 2 - 3 * eps0) * (n : ℝ) ≤
          ∑ i : Fin n, Y i p.1 * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
            if 0 ≤ ⟪X i p.1, (ω j p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ then
              ⟪vbar (ω j p.2), X i p.1⟫_ℝ
            else 0)) ∧
        (∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
          (∀ i, Y i p.1 * ((1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
            if 0 ≤ ⟪X i p.1, (ω j p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ then
              ⟪vbar (ω j p.2), X i p.1⟫_ℝ
            else 0) < gamma / 2 → β i = 0) →
          (r * gamma / 2) * ∑ i : Fin n, β i ≤
            ∑ i : Fin n, Y i p.1 * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
              if 0 ≤ ⟪X i p.1, (ω j p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ then
                ⟪vbar (ω j p.2), X i p.1⟫_ℝ
              else 0))} := by
  obtain ⟨vbar, hvbar_meas, hvbar_norm, hvbar_prob⟩ := htel.exists_vbar
  refine ⟨vbar, hvbar_meas, hvbar_norm, ?_⟩
  let Sdata : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {xy | ‖xy.1‖ ≤ 1 ∧ (xy.2 = 1 ∨ xy.2 = -1)}
  have hSdata_ae : ∀ᵐ xy ∂Pdata, xy ∈ Sdata := htel.ae_x_norm_le.and htel.ae_y_pm_one
  have hSdata_meas : MeasurableSet Sdata :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet.inter
      ((measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const))
  let goodPair : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {xy | gamma ≤ telgarskySphereScore vbar xy.1 xy.2}
  have hscore_meas : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × ℝ ↦
      telgarskySphereScore vbar xy.1 xy.2) := measurable_telgarskySphereScore hvbar_meas
  have hgoodPair_meas : MeasurableSet goodPair :=
    measurableSet_le measurable_const hscore_meas
  let indGood : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun xy ↦ if gamma ≤ telgarskySphereScore vbar xy.1 xy.2 then 1 else 0
  have hindGood_meas : Measurable indGood :=
    Measurable.ite hgoodPair_meas measurable_const measurable_const
  have hindGood_int : ∫ xy, indGood xy ∂Pdata = Pdata.real goodPair := by
    have h1 : indGood = Set.indicator goodPair (1 : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) := by
      ext xy; dsimp [indGood, goodPair, Set.indicator]
    rw [h1, integral_indicator_one hgoodPair_meas]
  let Z : Ωx → Fin n → EuclideanSpace ℝ (Fin d) × ℝ := fun ξ i ↦ (X i ξ, Y i ξ)
  have hZ_meas : ∀ i, AEMeasurable (fun ξ ↦ Z ξ i) Px := fun i ↦ (hXY_law i).aemeasurable
  have hZ_map : Px.map Z = Measure.pi fun _ : Fin n ↦ Pdata := by
    rw [hXY_indep.map_fun_eq_pi_map hZ_meas]
    congr 1; funext i; exact (hXY_law i).map_eq
  let A_pi : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z | (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, indGood (z i) ∧ ∀ i, z i ∈ Sdata}
  have hA_pi_meas : MeasurableSet A_pi := by
    have hA_eq : A_pi = {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, indGood (z i)} ∩
        Set.univ.pi fun _ : Fin n ↦ Sdata := by
      ext z; simp [A_pi]
    rw [hA_eq]
    refine MeasurableSet.inter ?_ (MeasurableSet.univ_pi fun _ ↦ hSdata_meas)
    exact measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun i _ ↦ hindGood_meas.comp (measurable_pi_apply i))
  let Pn := Measure.pi (fun _ : Fin n ↦ Pdata)
  have : IsProbabilityMeasure Pdata := htel.isProb
  have : IsProbabilityMeasure Pn := inferInstance
  have hSdata_pi : Pn {z | ∀ i, z i ∈ Sdata} = 1 := by
    have h1 : {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ∀ i, z i ∈ Sdata} =
        Set.univ.pi fun _ ↦ Sdata := by ext z; simp
    rw [h1, Measure.pi_pi]
    have hprob1 : Pdata Sdata = 1 :=
      (MeasureTheory.mem_ae_iff_prob_eq_one hSdata_meas).mp hSdata_ae
    simp [hprob1]
  have hhoef_A :
      Pn.real {z | (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, indGood (z i)} ≥ 1 - delta / 2 := by
    have hneg_indep : iIndepFun (fun i (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        Pdata.real goodPair - indGood (z i)) Pn :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ Pdata) (fun _ ↦ measurable_id.aemeasurable)).comp
        (fun _ xy ↦ Pdata.real goodPair - indGood xy) fun _ ↦ measurable_const.sub hindGood_meas
    have hae_Z : ∀ i, AEMeasurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        Pdata.real goodPair - indGood (z i)) Pn := fun i ↦
      (measurable_const.sub (hindGood_meas.comp (measurable_pi_apply i))).aemeasurable
    have hbdd_Z : ∀ i, ∀ᵐ z ∂Pn,
        Pdata.real goodPair - indGood (z i) ∈
          Set.Icc (Pdata.real goodPair - 1) (Pdata.real goodPair) :=
      fun i ↦ Filter.Eventually.of_forall fun z ↦ by
        dsimp [indGood]; split_ifs <;> constructor <;> linarith
    have hmean_Z : ∀ i,
        ∫ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          (Pdata.real goodPair - indGood (z i)) ∂Pn = 0 := fun i ↦ by
      have hmap_i : Pn.map (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ z i) = Pdata :=
        (measurePreserving_eval (fun _ : Fin n ↦ Pdata) i).map_eq
      have hint1 : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          indGood (z i)) Pn := by
        refine Integrable.of_bound
          (hindGood_meas.comp (measurable_pi_apply i)).aemeasurable.aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs]; dsimp [indGood]; split_ifs <;> norm_num
      have hcomp_int : ∫ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, indGood (z i) ∂Pn =
          ∫ xy, indGood xy ∂Pdata := by
        rw [← integral_map (measurable_pi_apply i).aemeasurable hindGood_meas.aestronglyMeasurable,
          hmap_i]
      rw [integral_sub (integrable_const _) hint1, integral_const, smul_eq_mul,
        probReal_univ, one_mul, hcomp_int, hindGood_int, sub_self]
    let cZ : ℝ≥0 := (‖Pdata.real goodPair - (Pdata.real goodPair - 1)‖₊ / 2) ^ 2
    have hcZ_val : (cZ : ℝ) = 1 / 4 := by
      have hr1 : Pdata.real goodPair - (Pdata.real goodPair - 1) = (1 : ℝ) := by ring
      dsimp [cZ]
      rw [hr1]
      norm_num
    have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasSubgaussianMGF (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          Pdata.real goodPair - indGood (z i)) cZ Pn := fun i _ ↦
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hae_Z i) (hbdd_Z i) (hmean_Z i)
    have hsum_subG := HasSubgaussianMGF.sum_of_iIndepFun hneg_indep hsubG
    have htail := hsum_subG.measure_ge_le (mul_nonneg (Nat.cast_nonneg n) heps0_pos.le)
    have hsum_cZ : (∑ _ : Fin n, (cZ : ℝ)) = (n : ℝ) / 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcZ_val]; ring
    have hexp_tail : Real.exp (-(((n : ℝ) * eps0) ^ 2) / (2 * ∑ _ : Fin n, (cZ : ℝ))) ≤
        delta / 2 := by
      rw [hsum_cZ]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hpow : -(((n : ℝ) * eps0) ^ 2) / (2 * ((n : ℝ) / 4)) = -2 * (n : ℝ) * eps0 ^ 2 := by
        field_simp; ring
      rw [hpow]
      have harg : Real.log (2 / delta) ≤ 2 * (n : ℝ) * eps0 ^ 2 := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * eps0 ^ 2)).mp hn_cond
        linarith
      calc Real.exp (-2 * (n : ℝ) * eps0 ^ 2)
          ≤ Real.exp (-Real.log (2 / delta)) := Real.exp_le_exp.mpr (by linarith)
        _ = delta / 2 := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hdelta), inv_div]
    have h_bad_sub : ({z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, indGood (z i)})ᶜ ⊆
        {z | (n : ℝ) * eps0 ≤ ∑ i : Fin n, (Pdata.real goodPair - indGood (z i))} := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hp_good : 1 - eps ≤ Pdata.real goodPair := hvbar_prob
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hA_meas : MeasurableSet {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, indGood (z i)} :=
      measurableSet_le measurable_const
        (Finset.measurable_sum Finset.univ fun i _ ↦ hindGood_meas.comp (measurable_pi_apply i))
    have htail' : Pn.real {z | (n : ℝ) * eps0 ≤
          ∑ i : Fin n, (Pdata.real goodPair - indGood (z i))} ≤ delta / 2 := by
      refine htail.trans ?_
      simpa [NNReal.coe_sum] using hexp_tail
    have hc_le := (measureReal_mono h_bad_sub (by finiteness)).trans htail'
    have hcompl := measureReal_compl (μ := Pn) hA_meas
    rw [probReal_univ] at hcompl
    linarith
  have hB_pi : ∀ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (∀ i, z i ∈ Sdata) →
      1 - delta / 2 ≤ Pω.real {ξ | ∀ i : Fin n,
        |telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 -
          telgarskySphereScore vbar (z i).1 (z i).2| ≤ gamma / 2} := by
    intro z hz
    let ω' : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      fun j ↦ (hω_law j).aemeasurable.mk (ω j)
    let bad : Fin n → Set Ωω := fun i ↦
      {ξ | gamma / 2 < |telgarskyEmpScore vbar (fun j ↦ ω' j ξ) (z i).1 (z i).2 -
        telgarskySphereScore vbar (z i).1 (z i).2|}
    let badGe : Fin n → Set Ωω := fun i ↦
      {ξ | gamma / 2 ≤ |telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 -
        telgarskySphereScore vbar (z i).1 (z i).2|}
    let goodMk : Set Ωω := ⋂ i : Fin n, (bad i)ᶜ
    have hae_ω : ∀ᵐ ξ ∂Pω, ∀ j, ω' j ξ = ω j ξ :=
      ae_all_iff.mpr fun j ↦ (hω_law j).aemeasurable.ae_eq_mk.symm
    have hmeas_term : ∀ i, Measurable (fun ξ ↦
        |telgarskyEmpScore vbar (fun j ↦ ω' j ξ) (z i).1 (z i).2 -
          telgarskySphereScore vbar (z i).1 (z i).2|) := fun i ↦ by
      refine continuous_abs.measurable.comp (Measurable.sub ?_ measurable_const)
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      have hω'j : Measurable (ω' j) := (hω_law j).aemeasurable.measurable_mk
      refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_le measurable_const
          ((continuous_const.inner continuous_subtype_val).measurable.comp hω'j)
      · exact (hvbar_meas.comp hω'j).inner measurable_const
    have hgoodMk_meas : MeasurableSet goodMk :=
      MeasurableSet.iInter fun i ↦ MeasurableSet.compl (hmeas_term i measurableSet_Ioi)
    have hsub_ae : ∀ᵐ ξ ∂Pω, ξ ∈ goodMk → ∀ i : Fin n,
        |telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 -
          telgarskySphereScore vbar (z i).1 (z i).2| ≤ gamma / 2 := by
      filter_upwards [hae_ω] with ξ hξ hmem i
      have hi := Set.mem_iInter.mp hmem i
      have hfun : (fun j ↦ ω' j ξ) = fun j ↦ ω j ξ := funext hξ
      have hi' : ¬(gamma / 2 < |telgarskyEmpScore vbar (fun j ↦ ω' j ξ) (z i).1 (z i).2 -
          telgarskySphereScore vbar (z i).1 (z i).2|) := hi
      rw [hfun] at hi'
      exact le_of_not_gt hi'
    have hbad_le : ∀ i : Fin n, Pω.real (bad i) ≤ 2 * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) :=
      fun i ↦ by
      have hsub_i : bad i ≤ᵐ[Pω] badGe i := by
        filter_upwards [hae_ω] with ξ hξ hmem
        have hfun : (fun j ↦ ω' j ξ) = fun j ↦ ω j ξ := funext hξ
        dsimp [bad] at hmem
        rw [hfun] at hmem
        exact le_of_lt hmem
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_i)).trans
        (telgarskyEmpScore_concentration hM ω hω_indep hω_law vbar hvbar_meas hvbar_norm
          (hz i).1 (hz i).2 htel.gamma_pos.le)
    have hexp_M : 2 * (n : ℝ) * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) ≤ delta / 2 := by
      have harg : Real.log (4 * (n : ℝ) / delta) ≤ (M : ℝ) * gamma ^ 2 / 4 := by
        have hgsq : 0 < gamma ^ 2 := sq_pos_of_pos htel.gamma_pos
        have h1 := (div_le_iff₀ hgsq).mp hM_cond
        linarith
      have h4n : 0 < 4 * (n : ℝ) / delta := by positivity
      calc 2 * (n : ℝ) * Real.exp (-((M : ℝ) * gamma ^ 2) / 4)
          ≤ 2 * (n : ℝ) * Real.exp (-Real.log (4 * (n : ℝ) / delta)) := by
            gcongr; linarith
        _ = 2 * (n : ℝ) * (delta / (4 * (n : ℝ))) := by
            rw [Real.exp_neg, Real.exp_log h4n, inv_div]
        _ = delta / 2 := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            field_simp; ring
    have hunion : Pω.real goodMkᶜ ≤ delta / 2 := by
      rw [show goodMkᶜ = ⋃ i : Fin n, bad i by simp [goodMk, Set.compl_iInter]]
      calc Pω.real (⋃ i : Fin n, bad i)
          ≤ ∑ i : Fin n, Pω.real (bad i) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ : Fin n, 2 * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) :=
            Finset.sum_le_sum fun i _ ↦ hbad_le i
        _ = 2 * (n : ℝ) * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ delta / 2 := hexp_M
    have hcomp := measureReal_compl (μ := Pω) hgoodMk_meas
    rw [probReal_univ] at hcomp
    have hgoodMk_ge : 1 - delta / 2 ≤ Pω.real goodMk := by linarith
    exact hgoodMk_ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae))
  by_cases hdelta1 : 1 < delta
  · exact (by linarith : 1 - delta ≤ 0).trans measureReal_nonneg
  have hdelta_le1 : delta ≤ 1 := le_of_not_gt hdelta1
  let target : Set (Ωx × Ωω) := {p : Ωx × Ωω |
    (∀ i, ‖X i p.1‖ ≤ 1 ∧ (Y i p.1 = 1 ∨ Y i p.1 = -1)) ∧
    (r * (gamma / 2 - 3 * eps0) * (n : ℝ) ≤
      ∑ i : Fin n, Y i p.1 * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        if 0 ≤ ⟪X i p.1, (ω j p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ then
          ⟪vbar (ω j p.2), X i p.1⟫_ℝ
        else 0)) ∧
    (∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
      (∀ i, Y i p.1 * ((1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        if 0 ≤ ⟪X i p.1, (ω j p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ then
          ⟪vbar (ω j p.2), X i p.1⟫_ℝ
        else 0) < gamma / 2 → β i = 0) →
      (r * gamma / 2) * ∑ i : Fin n, β i ≤
        ∑ i : Fin n, Y i p.1 * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
          if 0 ≤ ⟪X i p.1, (ω j p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ then
            ⟪vbar (ω j p.2), X i p.1⟫_ℝ
          else 0))}
  have hdet : ∀ (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (ξ : Ωω),
      z ∈ A_pi →
      (∀ i : Fin n, |telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 -
          telgarskySphereScore vbar (z i).1 (z i).2| ≤ gamma / 2) →
      (∀ i, ‖(z i).1‖ ≤ 1 ∧ ((z i).2 = 1 ∨ (z i).2 = -1)) ∧
      (r * (gamma / 2 - 3 * eps0) * (n : ℝ) ≤
        ∑ i : Fin n, (z i).2 * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
          if 0 ≤ ⟪(z i).1, (ω j ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then
            ⟪vbar (ω j ξ), (z i).1⟫_ℝ
          else 0)) ∧
      (∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
        (∀ i, (z i).2 * ((1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
          if 0 ≤ ⟪(z i).1, (ω j ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then
            ⟪vbar (ω j ξ), (z i).1⟫_ℝ
          else 0) < gamma / 2 → β i = 0) →
        (r * gamma / 2) * ∑ i : Fin n, β i ≤
          ∑ i : Fin n, (z i).2 * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
            if 0 ≤ ⟪(z i).1, (ω j ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then
              ⟪vbar (ω j ξ), (z i).1⟫_ℝ
            else 0)) := by
    intro z ξ hzA hξB
    have hzS : ∀ i, z i ∈ Sdata := hzA.2
    have hscore_eq : ∀ i,
        (z i).2 * ((1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
          if 0 ≤ ⟪(z i).1, (ω j ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then
            ⟪vbar (ω j ξ), (z i).1⟫_ℝ
          else 0) = telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 := fun i ↦ by
      dsimp [telgarskyEmpScore]; ring
    have hr_score_eq : ∀ i,
        (z i).2 * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
          if 0 ≤ ⟪(z i).1, (ω j ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then
            ⟪vbar (ω j ξ), (z i).1⟫_ℝ
          else 0) = r * telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 := fun i ↦ by
      dsimp [telgarskyEmpScore]; ring
    have h_bdd_score :
        ∀ i, -1 ≤ telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 := fun i ↦ by
      have hterm : ∀ j : Fin (2 * M),
          |(if 0 ≤ ⟪(z i).1, (ω j ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then
              ⟪vbar (ω j ξ), (z i).1⟫_ℝ else 0)| ≤ 1 := fun j ↦ by
        split_ifs
        · refine (abs_real_inner_le_norm _ _).trans ?_
          calc ‖vbar (ω j ξ)‖ * ‖(z i).1‖ ≤ 1 * 1 :=
                mul_le_mul (hvbar_norm _) (hzS i).1 (norm_nonneg _) zero_le_one
            _ = 1 := mul_one 1
        · norm_num
      have hsum : |∑ j : Fin (2 * M),
          if 0 ≤ ⟪(z i).1, (ω j ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then
            ⟪vbar (ω j ξ), (z i).1⟫_ℝ else 0| ≤ 2 * (M : ℝ) := by
        calc |∑ j : Fin (2 * M), _| ≤ ∑ j : Fin (2 * M), |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin (2 * M), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = 2 * (M : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
              push_cast; ring
      have hy1 : |(z i).2| = 1 := by rcases (hzS i).2 with h | h <;> simp [h]
      have habs : |telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2| ≤ 1 := by
        dsimp [telgarskyEmpScore]
        rw [abs_mul, abs_div, hy1, abs_of_pos (by positivity : (0 : ℝ) < 2 * M)]
        calc 1 / (2 * (M : ℝ)) * |∑ j : Fin (2 * M), _|
            ≤ 1 / (2 * (M : ℝ)) * (2 * (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := one_div_mul_cancel (by positivity)
      exact (abs_le.mp habs).1
    refine ⟨hzS, ?_, ?_⟩
    · simp_rw [hr_score_eq, ← Finset.mul_sum]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hr
      have hsum_good : (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, indGood (z i) := hzA.1
      have hpt : ∀ i,
          (gamma / 2) * indGood (z i) - (1 - indGood (z i)) ≤
            telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 := fun i ↦ by
        dsimp [indGood]
        split_ifs with hg
        · have hb := (abs_le.mp (hξB i)).1
          linarith
        · have hbd := h_bdd_score i
          linarith
      calc (gamma / 2 - 3 * eps0) * (n : ℝ)
          ≤ (gamma / 2 + 1) * ((1 - 2 * eps0) * (n : ℝ)) - (n : ℝ) := by
            have h1 : (gamma / 2 + 1) * (1 - 2 * eps0) - 1 =
                gamma / 2 - (gamma + 2) * eps0 := by ring
            have h2 : (gamma + 2) * eps0 ≤ 3 * eps0 :=
              mul_le_mul_of_nonneg_right (by linarith [htel.gamma_le_one]) heps0_pos.le
            nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        _ ≤ (gamma / 2 + 1) * (∑ i : Fin n, indGood (z i)) - (n : ℝ) := by
            gcongr
            linarith [htel.gamma_pos]
        _ = ∑ i : Fin n, ((gamma / 2) * indGood (z i) - (1 - indGood (z i))) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, ← Finset.mul_sum]
            ring
        _ ≤ ∑ i : Fin n, telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 :=
            Finset.sum_le_sum fun i _ ↦ hpt i
    · intro β hβ hβ0
      calc (r * gamma / 2) * ∑ i : Fin n, β i
          = ∑ i : Fin n, β i * (r * (gamma / 2)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ ≤ ∑ i : Fin n, (z i).2 * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
              if 0 ≤ ⟪(z i).1, (ω j ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then
                ⟪vbar (ω j ξ), (z i).1⟫_ℝ else 0) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hr_eq : (z i).2 * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
                if 0 ≤ ⟪(z i).1, (ω j ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ then
                  ⟪vbar (ω j ξ), (z i).1⟫_ℝ else 0) =
                β i * (r * telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2) := by
              dsimp [telgarskyEmpScore]; ring
            rw [hr_eq]
            by_cases hzero : telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 < gamma / 2
            · have hbi : β i = 0 := hβ0 i (by rwa [hscore_eq i])
              simp [hbi]
            · have hge : gamma / 2 ≤ telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 :=
                le_of_not_gt hzero
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge hr) (hβ i).1
  let Z' : Ωx → Fin n → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun ξ i ↦ (hZ_meas i).mk (fun ξ' ↦ Z ξ' i) ξ
  let ω' : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun j ↦ (hω_law j).aemeasurable.mk (ω j)
  have hZ'_ae : ∀ᵐ ξ ∂Px, Z' ξ = Z ξ := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hZ_meas i).ae_eq_mk.symm] with ξ hξ
    exact funext hξ
  have hω'_ae : ∀ᵐ ξ ∂Pω, ∀ j, ω' j ξ = ω j ξ :=
    ae_all_iff.mpr fun j ↦ (hω_law j).aemeasurable.ae_eq_mk.symm
  let E_pi : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × Ωω) :=
    {q | q.1 ∈ A_pi ∧ ∀ i : Fin n,
      |telgarskyEmpScore vbar (fun j ↦ ω' j q.2) (q.1 i).1 (q.1 i).2 -
        telgarskySphereScore vbar (q.1 i).1 (q.1 i).2| ≤ gamma / 2}
  have hE_meas : MeasurableSet E_pi := by
    have hE_eq : E_pi = (Prod.fst ⁻¹' A_pi) ∩ ⋂ i : Fin n,
        {q : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × Ωω |
          |telgarskyEmpScore vbar (fun j ↦ ω' j q.2) (q.1 i).1 (q.1 i).2 -
            telgarskySphereScore vbar (q.1 i).1 (q.1 i).2| ≤ gamma / 2} := by
      ext q; simp [E_pi]
    rw [hE_eq]
    refine MeasurableSet.inter (hA_pi_meas.preimage measurable_fst) ?_
    refine MeasurableSet.iInter fun i ↦ ?_
    refine measurableSet_le (continuous_abs.measurable.comp (Measurable.sub ?_ ?_)) measurable_const
    · have hm_y : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × Ωω ↦
          (q.1 i).2) := measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
      have hm_x : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × Ωω ↦
          (q.1 i).1) := measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
      have hm_w : ∀ j, Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × Ωω ↦
          ω' j q.2) := fun j ↦ ((hω_law j).aemeasurable.measurable_mk).comp measurable_snd
      have hdiv_eq :
          (fun q : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × Ωω ↦
            telgarskyEmpScore vbar (fun j ↦ ω' j q.2) (q.1 i).1 (q.1 i).2) =
          fun q ↦ ((q.1 i).2 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
            if 0 ≤ ⟪(q.1 i).1, (ω' j q.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ then
              ⟪vbar (ω' j q.2), (q.1 i).1⟫_ℝ else 0 := by
        funext q; rw [telgarskyEmpScore]
      rw [hdiv_eq]
      exact (hm_y.div_const _).mul (Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.ite (measurableSet_le measurable_const
            (hm_x.inner (measurable_subtype_coe.comp (hm_w j))))
          ((hvbar_meas.comp (hm_w j)).inner hm_x) measurable_const)
    · exact hscore_meas.comp ((measurable_pi_apply i).comp measurable_fst)
  have h_ae_pullback : ∀ᵐ p ∂(Px.prod Pω),
      ((Z' p.1, p.2) ∈ E_pi) → p ∈ target := by
    have hZ_prod : ∀ᵐ p : Ωx × Ωω ∂(Px.prod Pω), Z' p.1 = Z p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hZ'_ae
    have hω_prod : ∀ᵐ p : Ωx × Ωω ∂(Px.prod Pω), ∀ j, ω' j p.2 = ω j p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hω'_ae
    filter_upwards [hZ_prod, hω_prod] with p hZp hωp hmem
    have hfun : (fun j ↦ ω' j p.2) = fun j ↦ ω j p.2 := funext hωp
    have h1 : Z p.1 ∈ A_pi := hZp ▸ hmem.1
    have h2 : ∀ i, |telgarskyEmpScore vbar (fun j ↦ ω j p.2) (Z p.1 i).1 (Z p.1 i).2 -
        telgarskySphereScore vbar (Z p.1 i).1 (Z p.1 i).2| ≤ gamma / 2 := fun i ↦ by
      have hi := hmem.2 i
      rwa [hZp, hfun] at hi
    exact hdet (Z p.1) p.2 h1 h2
  have h_E_pi_prob : 1 - delta ≤ (Pn.prod Pω).real E_pi := by
    have h_meas_E : (Pn.prod Pω) E_pi = ∫⁻ z, Pω (Prod.mk z ⁻¹' E_pi) ∂Pn :=
      Measure.prod_apply hE_meas
    have hA_ge : 1 - delta / 2 ≤ Pn.real A_pi := by
      have hcompl0 : Pn ({z | ∀ i, z i ∈ Sdata}ᶜ) = 0 := by
        have h1 : ({z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ∀ i, z i ∈ Sdata}) =
            Set.univ.pi fun _ ↦ Sdata := by ext z; simp
        rw [h1, measure_compl (MeasurableSet.univ_pi fun _ ↦ hSdata_meas) (measure_ne_top _ _),
          ← h1, hSdata_pi, measure_univ, tsub_self]
      have hae_S :
          {z | (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, indGood (z i)} ≤ᵐ[Pn] A_pi := by
        have hae1 : ∀ᵐ z ∂Pn, z ∈ {z | ∀ i, z i ∈ Sdata} := by
          rw [ae_iff]
          convert hcompl0 using 2
        exact hae1.mono fun z hz1 hz2 ↦ ⟨hz2, hz1⟩
      exact hhoef_A.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_S))
    have h_enn : ENNReal.ofReal (1 - delta) ≤ (Pn.prod Pω) E_pi := by
      have hc0 : 0 ≤ 1 - delta / 2 := by linarith
      calc ENNReal.ofReal (1 - delta)
          ≤ ENNReal.ofReal ((1 - delta / 2) * (1 - delta / 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [sq_nonneg (delta / 2)]
        _ = ENNReal.ofReal (1 - delta / 2) * ENNReal.ofReal (1 - delta / 2) :=
            ENNReal.ofReal_mul hc0
        _ ≤ ENNReal.ofReal (1 - delta / 2) * Pn A_pi := by
            gcongr
            rw [← ofReal_measureReal (μ := Pn) (s := A_pi)]
            exact ENNReal.ofReal_le_ofReal hA_ge
        _ = ∫⁻ z in A_pi, ENNReal.ofReal (1 - delta / 2) ∂Pn := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in A_pi, Pω (Prod.mk z ⁻¹' E_pi) ∂Pn := by
            refine setLIntegral_mono' hA_pi_meas fun z hz ↦ ?_
            have hb_z := hB_pi z hz.2
            have hslice_sub : {ξ | ∀ i : Fin n,
                |telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 -
                  telgarskySphereScore vbar (z i).1 (z i).2| ≤ gamma / 2} ≤ᵐ[Pω]
                (Prod.mk z ⁻¹' E_pi) := by
              filter_upwards [hω'_ae] with ξ hξ hmem
              have hfun : (fun j ↦ ω' j ξ) = fun j ↦ ω j ξ := funext hξ
              refine ⟨hz, fun i ↦ ?_⟩
              have hi := hmem i
              rwa [hfun]
            have hle_real :=
              hb_z.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hslice_sub))
            rw [← ofReal_measureReal (μ := Pω)]
            exact ENNReal.ofReal_le_ofReal hle_real
        _ ≤ ∫⁻ z, Pω (Prod.mk z ⁻¹' E_pi) ∂Pn := setLIntegral_le_lintegral _ _
        _ = (Pn.prod Pω) E_pi := h_meas_E.symm
    rw [measureReal_def]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr h_enn |>.trans'
      (by rw [ENNReal.toReal_ofReal (by linarith)])
  have hmap_prod : (Px.prod Pω).map (fun p : Ωx × Ωω ↦ (Z' p.1, p.2)) = Pn.prod Pω := by
    have hZ'_meas : Measurable Z' := measurable_pi_iff.mpr fun i ↦ (hZ_meas i).measurable_mk
    have hZ'_map : Px.map Z' = Pn := by
      have : Z' =ᵐ[Px] Z := hZ'_ae
      rw [Measure.map_congr this]
      exact hZ_map
    have heq : (fun p : Ωx × Ωω ↦ (Z' p.1, p.2)) = Prod.map Z' id := rfl
    rw [heq, ← Measure.map_prod_map Px Pω hZ'_meas measurable_id, hZ'_map, Measure.map_id]
  have hpull_prob : (Px.prod Pω).real ((fun p : Ωx × Ωω ↦ (Z' p.1, p.2)) ⁻¹' E_pi) =
      (Pn.prod Pω).real E_pi := by
    have hZ'_meas : Measurable Z' := measurable_pi_iff.mpr fun i ↦ (hZ_meas i).measurable_mk
    have heq : (fun p : Ωx × Ωω ↦ (Z' p.1, p.2)) = Prod.map Z' id := rfl
    calc (Px.prod Pω).real ((fun p : Ωx × Ωω ↦ (Z' p.1, p.2)) ⁻¹' E_pi)
        = (Px.prod Pω).real (Prod.map Z' id ⁻¹' E_pi) := by rw [heq]
      _ = ((Px.prod Pω).map (Prod.map Z' id)).real E_pi :=
          (map_measureReal_apply (hZ'_meas.prodMap measurable_id) hE_meas).symm
      _ = (Pn.prod Pω).real E_pi := by rw [← heq, hmap_prod]
  exact h_E_pi_prob.trans
    (hpull_prob.symm.le.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae h_ae_pullback)))

end Papers.arxiv_2104_11895
