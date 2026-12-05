module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, "$$\varepsilon
   $$-Isometric Dimension Reduction for Incompressible Subsets of $$\ell _p$$",
   arXiv:2109.06602, https://arxiv.org/abs/2109.06602, DOI:
   https://doi.org/10.1007/s00454-023-00587-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2109_06602.EmbeddingDefs

/-!
# Errata Disproofs for Maurey Factorization and Linear Dimension Reduction

Counterexample disproofs showing three literal claims in
`quasi-dimension.tex` fail as written:

1. `Papers.arxiv_2109_06602.exists_counterexample_maurey_factorization_literal`: refutes literal
   `\label{thm:maurey}` when `x₁ = ... = xₙ = 0` on nontrivial `(Fin 2, muUnif)` with `n = 2`.
2. `Papers.arxiv_2109_06602.exists_counterexample_remark_mapislinear_mu_denom`: refutes
   `\label{eq:operS}` with `(μ.real (S s))⁻¹` across all admissible Maurey densities `f`,
   `d : ℕ`, and `S`.
3. `Papers.arxiv_2109_06602.exists_counterexample_remark_mapislinear_disjoint`: refutes pairwise
   disjointness of `S₁, ..., S_d` in `\label{rem:mapislinear}` even with `(ν.real (S s))⁻¹`.

## Main declarations

- `Papers.arxiv_2109_06602.exists_counterexample_maurey_factorization_literal`
- `Papers.arxiv_2109_06602.exists_counterexample_remark_mapislinear_mu_denom`
- `Papers.arxiv_2109_06602.exists_counterexample_remark_mapislinear_disjoint`

## Source correspondence

Corresponds to `quasi-dimension.tex`:
- `\label{thm:maurey}` (lines 393–398):
  `Papers.arxiv_2109_06602.exists_counterexample_maurey_factorization_literal`.
- `\label{rem:mapislinear}` and `\label{eq:operS}` (lines 418–424):
  `Papers.arxiv_2109_06602.exists_counterexample_remark_mapislinear_mu_denom`,
  `Papers.arxiv_2109_06602.exists_counterexample_remark_mapislinear_disjoint`.

## Formalization Notes

1. `\label{thm:maurey}` requires `max_i |x_i|` not `μ`-a.e. zero.
2. `\label{eq:operS}` divides by `μ(S_s)` instead of `ν(S_s)`.
3. `\label{rem:mapislinear}` requires pairwise disjoint `S₁, ..., S_d`, whereas Maurey sampling
   draws cells with replacement.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Function

namespace Papers.arxiv_2109_06602

section Helpers

private lemma ae_apply_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : α → Prop} (hp : ∀ᵐ ω ∂μ, p ω) {ω : α} (hω : μ {ω} ≠ 0) : p ω := by
  by_contra hnot
  exact hω (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp hp))

private noncomputable def fin2ToLp (μ : Measure (Fin 2)) [IsFiniteMeasure μ]
    (g : Fin 2 → ℝ) : Lp ℝ 2 μ :=
  (MemLp.of_discrete (p := 2) (μ := μ) (f := g)).toLp g

private lemma fin2ToLp_ae_eq (μ : Measure (Fin 2)) [IsFiniteMeasure μ] (g : Fin 2 → ℝ) :
    (fin2ToLp μ g : Fin 2 → ℝ) =ᵐ[μ] g :=
  MemLp.coeFn_toLp (MemLp.of_discrete (p := 2) (μ := μ) (f := g))

private lemma fin2ToLp_apply {μ : Measure (Fin 2)} [IsFiniteMeasure μ]
    (hμ : ∀ ω, μ {ω} ≠ 0) (g : Fin 2 → ℝ) (ω : Fin 2) : (fin2ToLp μ g : Fin 2 → ℝ) ω = g ω :=
  ae_apply_of_singleton_ne_zero (fin2ToLp_ae_eq μ g) (hμ ω)

private lemma fin2ToLp_norm_sq {μ : Measure (Fin 2)} [IsFiniteMeasure μ] (g : Fin 2 → ℝ) :
    ‖fin2ToLp μ g‖ ^ 2 = ∑ ω : Fin 2, μ.real {ω} * (g ω) ^ 2 := by
  have hnorm : ‖fin2ToLp μ g‖ ^ 2 = ∫ ω, (fin2ToLp μ g ω) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hnorm, integral_congr_ae ((fin2ToLp_ae_eq μ g).mono fun ω hω ↦ by rw [hω]),
    integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

private lemma fin2ToLp_sub_norm_sq {μ : Measure (Fin 2)} [IsFiniteMeasure μ] (g h : Fin 2 → ℝ) :
    ‖fin2ToLp μ g - fin2ToLp μ h‖ ^ 2 = ∑ ω : Fin 2, μ.real {ω} * (g ω - h ω) ^ 2 := by
  have hsub : fin2ToLp μ g - fin2ToLp μ h = fin2ToLp μ (g - h) := by
    rw [fin2ToLp, fin2ToLp, ← MemLp.toLp_sub]; rfl
  rw [hsub, fin2ToLp_norm_sq]; simp [Pi.sub_apply]

private lemma fin2_sup_abs_eLpNorm_le {μ : Measure (Fin 2)} [IsFiniteMeasure μ]
    (hμ : ∀ ω, μ {ω} ≠ 0) (v : Fin 3 → Fin 2 → ℝ) (K M0 M1 : ℝ) (hK : 0 ≤ K)
    (h0 : ∀ i : Fin 3, |v i 0| ≤ M0) (h0_eq : ∃ i : Fin 3, |v i 0| = M0)
    (h1 : ∀ i : Fin 3, |v i 1| ≤ M1) (h1_eq : ∃ i : Fin 3, |v i 1| = M1)
    (hsq : μ.real {0} * M0 ^ 2 + μ.real {1} * M1 ^ 2 ≤ K ^ 2) :
    IsIncompressible K (fun i : Fin 3 ↦ fin2ToLp μ (v i)) ∧
      eLpNorm (fun ω ↦ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun i : Fin 3 ↦ |(fin2ToLp μ (v i) : Fin 2 → ℝ) ω|) 2 μ ≤ ENNReal.ofReal K := by
  let x : Fin 3 → Lp ℝ 2 μ := fun i ↦ fin2ToLp μ (v i)
  let M : Fin 2 → ℝ := fun ω ↦ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    fun i : Fin 3 ↦ |(x i : Fin 2 → ℝ) ω|
  have evalM : ∀ ω {m : ℝ}, (∀ i, |v i ω| ≤ m) → (∃ i, |v i ω| = m) → M ω = m := by
    intro ω m hle ⟨i₀, hi₀⟩
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [fin2ToLp_apply hμ]; exact hle i
    · simpa [M, x, fin2ToLp_apply hμ, hi₀] using
        Finset.le_sup' (fun i : Fin 3 ↦ |(x i : Fin 2 → ℝ) ω|) (Finset.mem_univ i₀)
  have hmax_eq : maxAbsFn x = M := by
    ext ω
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ abs_apply_le_maxAbsFn x i ω)
    have hM0 : 0 ≤ M ω := (abs_nonneg _).trans
      (Finset.le_sup' (fun i : Fin 3 ↦ |(x i : Fin 2 → ℝ) ω|) (Finset.mem_univ (0 : Fin 3)))
    have hsup : Finset.univ.sup (fun i : Fin 3 ↦ ‖(x i : Fin 2 → ℝ) ω‖₊) ≤ Real.toNNReal (M ω) :=
      Finset.sup_le fun i _ ↦ (Real.le_toNNReal_iff_coe_le hM0).mpr <| by
        rw [coe_nnNorm, Real.norm_eq_abs]
        exact Finset.le_sup' (fun j : Fin 3 ↦ |(x j : Fin 2 → ℝ) ω|) (Finset.mem_univ i)
    rw [maxAbsFn_apply]
    exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ hM0)
  have hnorm_sq : ‖fin2ToLp μ M‖ ^ 2 ≤ K ^ 2 := by
    rw [fin2ToLp_norm_sq, Fin.sum_univ_two, evalM 0 h0 h0_eq, evalM 1 h1 h1_eq]; exact hsq
  have hnorm : ‖fin2ToLp μ M‖ ≤ K := by nlinarith [norm_nonneg (fin2ToLp μ M)]
  have hne : eLpNorm (fin2ToLp μ M : Fin 2 → ℝ) 2 μ ≠ ⊤ := Lp.eLpNorm_ne_top _
  have heLp : eLpNorm M 2 μ ≤ ENNReal.ofReal K := by
    rw [eLpNorm_congr_ae (fin2ToLp_ae_eq μ M).symm, ← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal (by rwa [Lp.norm_def] at hnorm)
  refine ⟨?_, heLp⟩
  rw [isIncompressible_iff, incompressibility_def, hmax_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq (ENNReal.toReal_ofReal hK)

private noncomputable def muUnif : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_muUnif : IsProbabilityMeasure muUnif := by
  refine ⟨?_⟩
  rw [muUnif, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ]
  have hcard : (Set.univ : Set (Fin 2)).encard = 2 := by simp
  rw [hcard]; simp only [ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma muUnif_singleton_ne_zero (ω : Fin 2) : muUnif {ω} ≠ 0 := by
  rw [muUnif, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top

private lemma muUnif_real_singleton (ω : Fin 2) : muUnif.real {ω} = 1 / 2 := by
  rw [Measure.real, muUnif, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    ENNReal.toReal_inv]; norm_num

private lemma fin2_withDensity_eq_nnreal {μ : Measure (Fin 2)} {f : Fin 2 → ℝ} :
    μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω)) =
      μ.withDensity (fun ω ↦ ((Real.toNNReal (f ω) : ℝ≥0) : ℝ≥0∞)) :=
  withDensity_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma fin2_withDensity_prob_sum {μ : Measure (Fin 2)} [IsFiniteMeasure μ]
    {f : Fin 2 → ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hν : IsProbabilityMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω)))) :
    ∑ ω : Fin 2, μ.real {ω} * f ω = 1 := by
  let ν := μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))
  have h1 : (1 : ℝ) = ∫ _ : Fin 2, (1 : ℝ) ∂ν := by
    rw [integral_const, Measure.real, hν.measure_univ, ENNReal.toReal_one, one_smul]
  have h2 : ∫ _ : Fin 2, (1 : ℝ) ∂ν = ∫ ω : Fin 2, f ω ∂μ := by
    change ∫ _ : Fin 2, (1 : ℝ) ∂(μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) = _
    rw [fin2_withDensity_eq_nnreal, integral_withDensity_eq_integral_smul Measurable.of_discrete]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [NNReal.smul_def, smul_eq_mul, mul_one, Real.coe_toNNReal _ (hf_nonneg ω)]
  rw [h1, h2, integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

private lemma fin2_setIntegral_transform {μ : Measure (Fin 2)} [IsFiniteMeasure μ]
    (hμ : ∀ ω, μ {ω} ≠ 0) {f : Fin 2 → ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω)
    {ν : Measure (Fin 2)} (hν : ν = μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω)))
    (g : Fin 2 → ℝ) (z : Lp ℝ 2 ν) (hz : (z : Fin 2 → ℝ) =ᵐ[ν]
      fun ω ↦ if f ω = 0 then 0 else (fin2ToLp μ g : Fin 2 → ℝ) ω / √(f ω))
    (S : Set (Fin 2)) [DecidablePred (· ∈ S)] :
    ∫ ω in S, (z : Fin 2 → ℝ) ω ∂ν =
      ∑ ω : Fin 2, if ω ∈ S then μ.real {ω} * (√(f ω) * g ω) else 0 := by
  rw [integral_congr_ae (ae_restrict_of_ae hz), hν, fin2_withDensity_eq_nnreal,
    setIntegral_withDensity_eq_setIntegral_smul Measurable.of_discrete _ MeasurableSet.of_discrete]
  have hcongr : (∫ ω in S, (Real.toNNReal (f ω)) •
        (if f ω = 0 then 0 else (fin2ToLp μ g : Fin 2 → ℝ) ω / √(f ω)) ∂μ) =
      ∫ ω in S, √(f ω) * g ω ∂μ := by
    refine setIntegral_congr_fun MeasurableSet.of_discrete fun ω _ ↦ ?_
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf_nonneg ω), fin2ToLp_apply hμ]
    by_cases h0 : f ω = 0
    · simp [h0]
    · have hpos : 0 < √(f ω) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hf_nonneg ω) (Ne.symm h0))
      split_ifs
      calc f ω * (g ω / √(f ω)) = (√(f ω) * √(f ω)) * (g ω / √(f ω)) := by
            rw [Real.mul_self_sqrt (hf_nonneg ω)]
        _ = √(f ω) * g ω := by field_simp [hpos.ne']
  rw [hcongr, ← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ S <;> simp [hω, smul_eq_mul]

private lemma fin2_linf_sq_le {μ : Measure (Fin 2)} [IsFiniteMeasure μ]
    (hμ : ∀ ω, μ {ω} ≠ 0) {f : Fin 2 → ℝ} (g : Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K)
    {ω : Fin 2} (hf_pos : 0 < f ω)
    (hbound : eLpNorm (fun a ↦ if f a = 0 then 0 else (fin2ToLp μ g : Fin 2 → ℝ) a / √(f a))
      ⊤ (μ.withDensity (fun a ↦ ENNReal.ofReal (f a))) ≤ ENNReal.ofReal K) :
    (g ω) ^ 2 ≤ K ^ 2 * f ω := by
  let ν := μ.withDensity (fun a ↦ ENNReal.ofReal (f a))
  have hν : ν {ω} ≠ 0 := by
    rw [withDensity_apply _ (MeasurableSet.singleton ω), lintegral_singleton]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr hf_pos).ne' (hμ ω)
  have hmeas := aestronglyMeasurable_of_eLpNorm_ne_top (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have hess : eLpNormEssSup (fun a ↦
      if f a = 0 then 0 else (fin2ToLp μ g : Fin 2 → ℝ) a / √(f a)) ν ≤ ENNReal.ofReal K := by
    rwa [← eLpNorm_exponent_top hmeas]
  have hpt : ‖if f ω = 0 then 0 else (fin2ToLp μ g : Fin 2 → ℝ) ω / √(f ω)‖ₑ ≤
      ENNReal.ofReal K := (ae_apply_of_singleton_ne_zero ae_le_eLpNormEssSup hν).trans hess
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hK] at hpt; simp only [Real.norm_eq_abs] at hpt
  split_ifs at hpt with h0
  · exact absurd h0 hf_pos.ne'
  · rw [fin2ToLp_apply hμ] at hpt
    have hsqrt : 0 < √(f ω) := Real.sqrt_pos.mpr hf_pos
    rw [abs_div, abs_of_pos hsqrt, div_le_iff₀ hsqrt] at hpt
    have hsq : |g ω| ^ 2 ≤ (K * √(f ω)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpt 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hf_pos.le] at hsq

end Helpers

section Erratum1

/-- **Erratum 1 disproof**: on the nontrivial uniform 2-point probability space `(Fin 2, muUnif)`
with `n = 2` and `p = 2`, when all vectors in an `Lp` family vanish (`x₁ = x₂ = 0`), the family is
`1`-incompressible (`IsIncompressible 1 x`), yet any density `f` supported on
`{ω | ∃ i, (x i : Ω → ℝ) ω ≠ 0}` vanishes everywhere on `Fin 2`, so `μ.withDensity f = 0` cannot be
a probability measure. -/
theorem exists_counterexample_maurey_factorization_literal :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧ ∃ (n : ℕ) (p : ℝ),
        2 ≤ n ∧ 0 < p ∧ ∃ x : Fin n → Lp ℝ (ENNReal.ofReal p) μ,
          IsIncompressible 1 x ∧
          ¬ ∃ f : Ω → ℝ≥0∞, Measurable f ∧ (∀ ω, f ω ≠ 0 → ∃ i, (x i : Ω → ℝ) ω ≠ 0) ∧
            IsProbabilityMeasure (μ.withDensity f) := by
  let x : Fin 2 → Lp ℝ (ENNReal.ofReal 2) muUnif := fun _ ↦ 0
  have hx0 : ∀ (i : Fin 2) (ω : Fin 2), (x i : Fin 2 → ℝ) ω = 0 := fun _ ω ↦
    ae_apply_of_singleton_ne_zero (Lp.coeFn_zero ℝ (ENNReal.ofReal 2) muUnif)
      (muUnif_singleton_ne_zero ω)
  refine ⟨Fin 2, inferInstance, muUnif, inferInstance, isProbabilityMeasure_muUnif,
    2, 2, le_rfl, two_pos, x, ?_, ?_⟩
  · have hmax0 : maxAbsFn x = 0 := by
      ext ω
      simp [maxAbsFn_apply, hx0 _ ω]
    rw [isIncompressible_iff, incompressibility_def, hmax0, eLpNorm_zero, ENNReal.toReal_zero]
    exact zero_le_one
  · rintro ⟨f, _, hsupp, hprob⟩
    have hf0 : f = 0 := by
      ext ω
      by_contra hfne
      obtain ⟨i, hi⟩ := hsupp ω hfne
      exact hi (hx0 i ω)
    have huniv := hprob.measure_univ
    simp [hf0] at huniv

end Erratum1

section Erratum2a

private noncomputable def vec2a : Fin 3 → Fin 2 → ℝ := ![ ![0, 0], ![1, 10], ![1, 0] ]

private lemma err2a_piLp_norm_sq_le {d : ℕ} {S : Fin d → Set (Fin 2)}
    [∀ s, DecidablePred (· ∈ S s)]
    (hS : ∀ s, 0 < muUnif.real (S s)) {f g : Fin 2 → ℝ} (hf0 : 0 ≤ f 0) (hg1 : √(f 1) * g 1 = 0) :
    ‖WithLp.toLp 2 (fun s : Fin d ↦ (d : ℝ) ^ (-(1 / 2 : ℝ)) * (muUnif.real (S s))⁻¹ *
      ∑ ω : Fin 2, if ω ∈ S s then muUnif.real {ω} * (√(f ω) * g ω) else 0)‖ ^ 2 ≤
      f 0 * (g 0) ^ 2 := by
  let u : Fin d → ℝ := fun s ↦ (d : ℝ) ^ (-(1 / 2 : ℝ)) * (muUnif.real (S s))⁻¹ *
    ∑ ω : Fin 2, if ω ∈ S s then muUnif.real {ω} * (√(f ω) * g ω) else 0
  change ‖WithLp.toLp 2 u‖ ^ 2 ≤ f 0 * (g 0) ^ 2
  rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hterm : ∀ s : Fin d, u s ^ 2 ≤ (d : ℝ)⁻¹ * (f 0 * (g 0) ^ 2) := by
      intro s
      have hsum : (∑ ω : Fin 2, if ω ∈ S s then muUnif.real {ω} * (√(f ω) * g ω) else 0) =
          if (0 : Fin 2) ∈ S s then (1 / 2 : ℝ) * √(f 0) * g 0 else 0 := by
        rw [Fin.sum_univ_two]; simp only [muUnif_real_singleton, hg1, mul_zero, ite_self, add_zero]
        split_ifs <;> ring
      by_cases h0 : (0 : Fin 2) ∈ S s
      · have := isProbabilityMeasure_muUnif
        have hmu : 1 / 2 ≤ muUnif.real (S s) := by
          rw [← muUnif_real_singleton 0]; exact measureReal_mono (Set.singleton_subset_iff.mpr h0)
        have hinv : (muUnif.real (S s))⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (hS s)]; linarith
        have habs : |u s| ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * (√(f 0) * |g 0|) := by
          dsimp [u]; rw [hsum]; split_ifs
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _),
            abs_of_nonneg (inv_nonneg.mpr (hS s).le), abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (Real.sqrt_nonneg _)]
          calc (d : ℝ) ^ (-(1 / 2 : ℝ)) * (muUnif.real (S s))⁻¹ * ((1 / 2 : ℝ) * √(f 0) * |g 0|)
              ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * 2 * ((1 / 2 : ℝ) * √(f 0) * |g 0|) := by gcongr
            _ = (d : ℝ) ^ (-(1 / 2 : ℝ)) * (√(f 0) * |g 0|) := by ring
        have hdr : ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (d : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num [Real.rpow_neg_one]
        calc u s ^ 2 = |u s| ^ 2 := (sq_abs _).symm
          _ ≤ ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (√(f 0) * |g 0|)) ^ 2 := by gcongr
          _ = (d : ℝ)⁻¹ * (f 0 * (g 0) ^ 2) := by
            rw [mul_pow, mul_pow, hdr, Real.sq_sqrt hf0, sq_abs]
      · have hu0 : u s = 0 := by dsimp [u]; rw [hsum]; split_ifs; ring
        rw [hu0, zero_pow two_ne_zero]; positivity
    calc ∑ s : Fin d, u s ^ 2 ≤ ∑ _s : Fin d, (d : ℝ)⁻¹ * (f 0 * (g 0) ^ 2) :=
          Finset.sum_le_sum fun s _ ↦ hterm s
      _ = f 0 * (g 0) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hd_pos.ne']

/-- **Erratum 2a disproof**: dividing cell averages by the background measure `μ.real (S s)`
instead of the reweighted measure `ν.real (S s)` violates the bilateral `L₂` distortion bound
across all admissible Maurey densities `f`, dimensions `d : ℕ`, and positive-measure cell
families `S : Fin d → Set Ω` (even without pairwise disjointness). -/
theorem exists_counterexample_remark_mapislinear_mu_denom :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧ ∃ (n : ℕ) (K ε : ℝ) (hn : 2 ≤ n),
        0 < K ∧ 0 < ε ∧ ε < 1 ∧ ∃ x : Fin n → Lp ℝ 2 μ,
          IsIncompressible K x ∧
          eLpNorm (fun ω ↦ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            fun i ↦ |(x i : Ω → ℝ) ω|) 2 μ ≤ ENNReal.ofReal K ∧
          ∀ (f : Ω → ℝ), Measurable f → (∀ ω, 0 ≤ f ω) →
            let ν := μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))
            IsProbabilityMeasure ν →
              (∀ i : Fin n,
                eLpNorm (fun ω ↦ if f ω = 0 then 0 else (x i : Ω → ℝ) ω / √(f ω))
                  ⊤ ν ≤ ENNReal.ofReal K) →
              ∃ z : Fin n → Lp ℝ 2 ν,
                (∀ i, (z i : Ω → ℝ) =ᵐ[ν]
                  fun ω ↦ if f ω = 0 then 0 else (x i : Ω → ℝ) ω / √(f ω)) ∧
                ∀ (d : ℕ) (S : Fin d → Set Ω),
                  (∀ s, MeasurableSet (S s) ∧ 0 < μ.real (S s)) →
                  let y : Fin n → PiLp 2 (fun _ : Fin d ↦ ℝ) := fun i ↦ WithLp.toLp 2 fun s ↦
                    (d : ℝ) ^ (-(1 / 2 : ℝ)) * (μ.real (S s))⁻¹ * ∫ ω in S s, (z i) ω ∂ν
                  ¬ ∀ i j : Fin n, ‖x i - x j‖ ^ 2 - ε ≤ ‖y i - y j‖ ^ 2 ∧
                    ‖y i - y j‖ ^ 2 ≤ ‖x i - x j‖ ^ 2 + ε := by
  classical
  have := isProbabilityMeasure_muUnif
  let x : Fin 3 → Lp ℝ 2 muUnif := fun i ↦ fin2ToLp muUnif (vec2a i)
  have hinc : IsIncompressible (√(101 / 2)) x ∧
      eLpNorm (fun ω ↦ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun i ↦ |(x i : Fin 2 → ℝ) ω|) 2 muUnif ≤ ENNReal.ofReal (√(101 / 2)) := by
    refine fin2_sup_abs_eLpNorm_le muUnif_singleton_ne_zero vec2a (√(101 / 2)) 1 10
      (Real.sqrt_nonneg _) (fun i ↦ by fin_cases i <;> simp [vec2a]) ⟨1, by simp [vec2a]⟩
      (fun i ↦ by fin_cases i <;> simp [vec2a]) ⟨1, by simp [vec2a]⟩ ?_
    rw [muUnif_real_singleton, muUnif_real_singleton, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨Fin 2, inferInstance, muUnif, inferInstance, isProbabilityMeasure_muUnif,
    3, √(101 / 2), 1 / 4, by omega, Real.sqrt_pos.mpr (by norm_num), by norm_num, by norm_num,
    x, hinc.1, hinc.2, ?_⟩
  intro f _ hf_nonneg ν hν hf_linf
  let z : Fin 3 → Lp ℝ 2 ν :=
    fun i ↦ fin2ToLp ν fun ω ↦ if f ω = 0 then 0 else (x i : Fin 2 → ℝ) ω / √(f ω)
  refine ⟨z, fun i ↦ fin2ToLp_ae_eq _ _, fun d S hS hmain ↦ ?_⟩
  let y : Fin 3 → PiLp 2 (fun _ : Fin d ↦ ℝ) := fun i ↦ WithLp.toLp 2 fun s ↦
    (d : ℝ) ^ (-(1 / 2 : ℝ)) * (muUnif.real (S s))⁻¹ * ∫ ω in S s, (z i) ω ∂ν
  have hf_sum : f 0 + f 1 = 2 := by
    have hprob := fin2_withDensity_prob_sum hf_nonneg hν
    rw [Fin.sum_univ_two, muUnif_real_singleton, muUnif_real_singleton] at hprob; linarith
  have hy_eq : ∀ i : Fin 3, y i = WithLp.toLp 2 fun s : Fin d ↦
      (d : ℝ) ^ (-(1 / 2 : ℝ)) * (muUnif.real (S s))⁻¹ *
        ∑ ω : Fin 2, if ω ∈ S s then muUnif.real {ω} * (√(f ω) * vec2a i ω) else 0 := by
    intro i; ext s
    change (d : ℝ) ^ (-(1 / 2 : ℝ)) * (muUnif.real (S s))⁻¹ * ∫ ω in S s, (z i) ω ∂ν = _
    congr 1; exact fin2_setIntegral_transform muUnif_singleton_ne_zero hf_nonneg rfl (vec2a i)
      (z i) (fin2ToLp_ae_eq ν _) (S s)
  have hy0 : y 0 = 0 := by ext s; simp only [hy_eq 0, Fin.sum_univ_two]; simp [vec2a]
  by_cases hf1 : f 1 = 0
  · have hx_norm : ‖x 1 - x 0‖ ^ 2 = 101 / 2 := by
      rw [fin2ToLp_sub_norm_sq, Fin.sum_univ_two, muUnif_real_singleton, muUnif_real_singleton]
      simp [vec2a]; norm_num
    have hy_bound : ‖y 1 - y 0‖ ^ 2 ≤ f 0 * (vec2a 1 0) ^ 2 := by
      rw [hy0, sub_zero, hy_eq 1]
      exact err2a_piLp_norm_sq_le (fun s ↦ (hS s).2) (hf_nonneg 0) (by simp [hf1])
    have hvec10 : vec2a 1 0 = 1 := by simp [vec2a]
    rw [hvec10, one_pow, mul_one] at hy_bound; linarith [(hmain 1 0).1, hx_norm, hf_nonneg 1]
  · have hf1_pos : 0 < f 1 := lt_of_le_of_ne (hf_nonneg 1) (Ne.symm hf1)
    have hsq1 := fin2_linf_sq_le muUnif_singleton_ne_zero (vec2a 1) (Real.sqrt_nonneg _) hf1_pos
      (hf_linf 1)
    have hvec11 : vec2a 1 1 = 10 := by simp [vec2a]
    rw [hvec11, Real.sq_sqrt (by norm_num)] at hsq1
    have hx_norm : ‖x 2 - x 0‖ ^ 2 = 1 / 2 := by
      rw [fin2ToLp_sub_norm_sq, Fin.sum_univ_two, muUnif_real_singleton, muUnif_real_singleton]
      simp [vec2a]
    have hy_bound : ‖y 2 - y 0‖ ^ 2 ≤ f 0 * (vec2a 2 0) ^ 2 := by
      rw [hy0, sub_zero, hy_eq 2]
      exact err2a_piLp_norm_sq_le (fun s ↦ (hS s).2) (hf_nonneg 0) (by simp [vec2a])
    have hvec20 : vec2a 2 0 = 1 := by simp [vec2a]
    rw [hvec20, one_pow, mul_one] at hy_bound; linarith [(hmain 2 0).1, hx_norm]

end Erratum2a

section Erratum2b

private noncomputable def muSkew : Measure (Fin 2) :=
  ((7 / 10 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((3 / 10 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1

private lemma isProbabilityMeasure_muSkew : IsProbabilityMeasure muSkew := by
  refine ⟨?_⟩
  rw [muSkew, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ 0), Measure.dirac_apply_of_mem (Set.mem_univ 1),
    mul_one, mul_one, ← ENNReal.coe_add, ← ENNReal.coe_one]
  congr 1; norm_num

private lemma muSkew_singleton_ne_zero (ω : Fin 2) : muSkew {ω} ≠ 0 := by
  fin_cases ω <;> simp [muSkew, add_apply, smul_apply]

private lemma muSkew_real_singleton_zero : muSkew.real {0} = 7 / 10 := by
  simp [Measure.real, muSkew, add_apply, smul_apply]

private lemma muSkew_real_singleton_one : muSkew.real {1} = 3 / 10 := by
  simp [Measure.real, muSkew, add_apply, smul_apply]

private noncomputable def vec2b : Fin 3 → Fin 2 → ℝ := ![ ![0, 0], ![1, 0], ![0, 1] ]

private lemma err2b_disjoint_contradiction {d : ℕ} {S : Fin d → Set (Fin 2)}
    [∀ s, DecidablePred (· ∈ S s)]
    (hdisj : Pairwise (Disjoint on S)) (hS : ∀ s, 0 < muSkew.real (S s))
    {y : Fin 3 → PiLp 2 (fun _ : Fin d ↦ ℝ)} (hy0 : y 0 = 0)
    (hy12 : ∀ i : Fin 3, ∀ s : Fin d, (y i).ofLp s =
      (d : ℝ) ^ (-(1 / 2 : ℝ)) * (muSkew.real (S s))⁻¹ *
        ∑ ω : Fin 2, if ω ∈ S s then muSkew.real {ω} * vec2b i ω else 0)
    (h10 : 7 / 10 - 1 / 20 ≤ ‖y 1 - y 0‖ ^ 2)
    (h20 : 3 / 10 - 1 / 20 ≤ ‖y 2 - y 0‖ ^ 2) : False := by
  choose pick hpick using fun s : Fin d ↦ nonempty_of_measureReal_ne_zero (hS s).ne'
  have hpick_inj : Function.Injective pick := fun s₁ s₂ heq ↦ by
    by_contra hne; exact (hdisj hne).le_bot ⟨hpick s₁, heq ▸ hpick s₂⟩
  have hd_le : d ≤ 2 := by simpa using Fintype.card_le_of_injective pick hpick_inj
  have hnorm_sq : ∀ i : Fin 3, ‖y i - y 0‖ ^ 2 = ∑ s : Fin d, ((y i).ofLp s) ^ 2 := by
    intro i; rw [hy0, sub_zero, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  interval_cases d
  · rw [hnorm_sq 1, Finset.univ_eq_empty, Finset.sum_empty] at h10; norm_num at h10
  · by_cases h0 : (0 : Fin 2) ∈ S 0
    · by_cases h1 : (1 : Fin 2) ∈ S 0
      · have hS0 : S 0 = Set.univ := by ext ω; fin_cases ω <;> simp [h0, h1]
        have hmu1 : muSkew.real Set.univ = 1 := by
          rw [Measure.real, isProbabilityMeasure_muSkew.measure_univ, ENNReal.toReal_one]
        rw [hnorm_sq 1, Fin.sum_univ_one, hy12 1 0, Fin.sum_univ_two] at h10
        simp only [hS0, hmu1, Set.mem_univ, ↓reduceIte, vec2b, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, mul_zero, muSkew_real_singleton_zero] at h10
        norm_num at h10
      · rw [hnorm_sq 2, Fin.sum_univ_one, hy12 2 0, Fin.sum_univ_two] at h20
        simp only [h1, ↓reduceIte, vec2b, Matrix.cons_val_two] at h20; norm_num at h20
    · rw [hnorm_sq 1, Fin.sum_univ_one, hy12 1 0, Fin.sum_univ_two] at h10
      simp only [h0, ↓reduceIte, vec2b, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero] at h10
      norm_num at h10
  · obtain ⟨s₀, hs₀⟩ := Finite.surjective_of_injective hpick_inj 0
    obtain ⟨s₁, hs₁⟩ := Finite.surjective_of_injective hpick_inj 1
    have hs_ne : s₀ ≠ s₁ := fun h ↦ by
      have : (0 : Fin 2) = 1 := hs₀.symm.trans (h ▸ hs₁); cases this
    have hn1 : (1 : Fin 2) ∉ S s₀ := fun h ↦ (hdisj hs_ne).le_bot ⟨h, hs₁ ▸ hpick s₁⟩
    have hn0 : (0 : Fin 2) ∉ S s₁ := fun h ↦ (hdisj hs_ne).le_bot ⟨hs₀ ▸ hpick s₀, h⟩
    have hsum_split : ∀ g : Fin 2 → ℝ, ∑ s : Fin 2, g s = g s₀ + g s₁ := fun g ↦ by
      fin_cases s₀ <;> fin_cases s₁
      · exact absurd rfl hs_ne
      · exact Fin.sum_univ_two g
      · rw [Fin.sum_univ_two, add_comm]; rfl
      · exact absurd rfl hs_ne
    have hS0_0 : (0 : Fin 2) ∈ S s₀ := hs₀ ▸ hpick s₀
    have hS1_1 : (1 : Fin 2) ∈ S s₁ := hs₁ ▸ hpick s₁
    have hmu_s0 : muSkew.real (S s₀) = 7 / 10 := by
      have hS0_eq : S s₀ = {0} := by ext ω; fin_cases ω <;> simp [hS0_0, hn1]
      rw [hS0_eq, muSkew_real_singleton_zero]
    rw [hnorm_sq 1, hsum_split, hy12 1 s₀, hy12 1 s₁, Fin.sum_univ_two, Fin.sum_univ_two] at h10
    simp only [hS0_0, hn1, hn0, hS1_1, hmu_s0, ↓reduceIte, vec2b, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_one, mul_zero, muSkew_real_singleton_zero, add_zero,
      zero_pow two_ne_zero] at h10
    have hpow2 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
    rw [Nat.cast_ofNat, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one, hpow2] at h10
    norm_num at h10

/-- **Erratum 2b disproof**: even after dividing cell averages by `ν.real (S s)` instead of
`μ.real (S s)`, requiring the positive-measure cells `S₁, ..., S_d` to be pairwise disjoint fails
across all admissible Maurey densities `f`, all dimensions `d : ℕ`, and all pairwise disjoint
positive-measure cell families `S`. -/
theorem exists_counterexample_remark_mapislinear_disjoint :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧ ∃ (n : ℕ) (K ε : ℝ) (hn : 2 ≤ n),
        0 < K ∧ 0 < ε ∧ ε < 1 ∧ ∃ x : Fin n → Lp ℝ 2 μ,
          IsIncompressible K x ∧
          eLpNorm (fun ω ↦ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            fun i ↦ |(x i : Ω → ℝ) ω|) 2 μ ≤ ENNReal.ofReal K ∧
          ∀ (f : Ω → ℝ), Measurable f → (∀ ω, 0 ≤ f ω) →
            let ν := μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))
            IsProbabilityMeasure ν →
              (∀ i : Fin n,
                eLpNorm (fun ω ↦ if f ω = 0 then 0 else (x i : Ω → ℝ) ω / √(f ω))
                  ⊤ ν ≤ ENNReal.ofReal K) →
              ∃ z : Fin n → Lp ℝ 2 ν,
                (∀ i, (z i : Ω → ℝ) =ᵐ[ν]
                  fun ω ↦ if f ω = 0 then 0 else (x i : Ω → ℝ) ω / √(f ω)) ∧
                ∀ (d : ℕ) (S : Fin d → Set Ω),
                  Pairwise (Disjoint on S) →
                  (∀ s, MeasurableSet (S s) ∧ 0 < ν.real (S s)) →
                  let y : Fin n → PiLp 2 (fun _ : Fin d ↦ ℝ) := fun i ↦ WithLp.toLp 2 fun s ↦
                    (d : ℝ) ^ (-(1 / 2 : ℝ)) * (ν.real (S s))⁻¹ * ∫ ω in S s, (z i) ω ∂ν
                  ¬ ∀ i j : Fin n, ‖x i - x j‖ ^ 2 - ε ≤ ‖y i - y j‖ ^ 2 ∧
                    ‖y i - y j‖ ^ 2 ≤ ‖x i - x j‖ ^ 2 + ε := by
  classical
  have := isProbabilityMeasure_muSkew
  let x : Fin 3 → Lp ℝ 2 muSkew := fun i ↦ fin2ToLp muSkew (vec2b i)
  have hinc : IsIncompressible 1 x ∧
      eLpNorm (fun ω ↦ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun i ↦ |(x i : Fin 2 → ℝ) ω|) 2 muSkew ≤ ENNReal.ofReal 1 := by
    refine fin2_sup_abs_eLpNorm_le muSkew_singleton_ne_zero vec2b 1 1 1 zero_le_one
      (fun i ↦ by fin_cases i <;> simp [vec2b]) ⟨1, by simp [vec2b]⟩
      (fun i ↦ by fin_cases i <;> simp [vec2b]) ⟨2, by simp [vec2b]⟩ ?_
    rw [muSkew_real_singleton_zero, muSkew_real_singleton_one]; norm_num
  refine ⟨Fin 2, inferInstance, muSkew, inferInstance, isProbabilityMeasure_muSkew,
    3, 1, 1 / 20, by omega, one_pos, by norm_num, by norm_num, x, hinc.1, hinc.2, ?_⟩
  intro f _ hf_nonneg ν hν hf_linf
  let z : Fin 3 → Lp ℝ 2 ν :=
    fun i ↦ fin2ToLp ν fun ω ↦ if f ω = 0 then 0 else (x i : Fin 2 → ℝ) ω / √(f ω)
  refine ⟨z, fun i ↦ fin2ToLp_ae_eq _ _, fun d S hdisj hS hmain ↦ ?_⟩
  let y : Fin 3 → PiLp 2 (fun _ : Fin d ↦ ℝ) := fun i ↦ WithLp.toLp 2 fun s ↦
    (d : ℝ) ^ (-(1 / 2 : ℝ)) * (ν.real (S s))⁻¹ * ∫ ω in S s, (z i) ω ∂ν
  have hy_eq : ∀ i : Fin 3, y i = WithLp.toLp 2 fun s : Fin d ↦
      (d : ℝ) ^ (-(1 / 2 : ℝ)) * (ν.real (S s))⁻¹ *
        ∑ ω : Fin 2, if ω ∈ S s then muSkew.real {ω} * (√(f ω) * vec2b i ω) else 0 := by
    intro i; ext s
    change (d : ℝ) ^ (-(1 / 2 : ℝ)) * (ν.real (S s))⁻¹ * ∫ ω in S s, (z i) ω ∂ν = _
    congr 1; exact fin2_setIntegral_transform muSkew_singleton_ne_zero hf_nonneg rfl (vec2b i)
      (z i) (fin2ToLp_ae_eq ν _) (S s)
  have hy0 : y 0 = 0 := by ext s; simp only [hy_eq 0, Fin.sum_univ_two]; simp [vec2b]
  have hx10 : ‖x 1 - x 0‖ ^ 2 = 7 / 10 := by
    rw [fin2ToLp_sub_norm_sq, Fin.sum_univ_two, muSkew_real_singleton_zero,
      muSkew_real_singleton_one]; simp [vec2b]
  have hx20 : ‖x 2 - x 0‖ ^ 2 = 3 / 10 := by
    rw [fin2ToLp_sub_norm_sq, Fin.sum_univ_two, muSkew_real_singleton_zero,
      muSkew_real_singleton_one]; simp [vec2b]
  by_cases hf0 : f 0 = 0
  · have hy1 : y 1 = 0 := by ext s; simp only [hy_eq 1, Fin.sum_univ_two]; simp [vec2b, hf0]
    have hlow : ‖x 1 - x 0‖ ^ 2 - 1 / 20 ≤ ‖y 1 - y 0‖ ^ 2 := (hmain 1 0).1
    rw [hx10, hy1, hy0, sub_zero, norm_zero, zero_pow two_ne_zero] at hlow; norm_num at hlow
  · by_cases hf1 : f 1 = 0
    · have hy2 : y 2 = 0 := by ext s; simp only [hy_eq 2, Fin.sum_univ_two]; simp [vec2b, hf1]
      have hlow : ‖x 2 - x 0‖ ^ 2 - 1 / 20 ≤ ‖y 2 - y 0‖ ^ 2 := (hmain 2 0).1
      rw [hx20, hy2, hy0, sub_zero, norm_zero, zero_pow two_ne_zero] at hlow; norm_num at hlow
    · have hf0_pos : 0 < f 0 := lt_of_le_of_ne (hf_nonneg 0) (Ne.symm hf0)
      have hf1_pos : 0 < f 1 := lt_of_le_of_ne (hf_nonneg 1) (Ne.symm hf1)
      have hsq0 := fin2_linf_sq_le muSkew_singleton_ne_zero (vec2b 1) zero_le_one hf0_pos
        (hf_linf 1)
      have hsq1 := fin2_linf_sq_le muSkew_singleton_ne_zero (vec2b 2) zero_le_one hf1_pos
        (hf_linf 2)
      have hvec10 : vec2b 1 0 = 1 := by simp [vec2b]
      have hvec21 : vec2b 2 1 = 1 := by simp [vec2b]
      rw [hvec10, one_pow, one_mul] at hsq0; rw [hvec21, one_pow, one_mul] at hsq1
      have hf_sum : (7 / 10 : ℝ) * f 0 + (3 / 10 : ℝ) * f 1 = 1 := by
        have hprob := fin2_withDensity_prob_sum hf_nonneg hν
        rwa [Fin.sum_univ_two, muSkew_real_singleton_zero, muSkew_real_singleton_one] at hprob
      have hf0_eq : f 0 = 1 := by linarith
      have hf1_eq : f 1 = 1 := by linarith
      have hν_eq : ν = muSkew := by
        have hfun1 : (fun ω : Fin 2 ↦ ENNReal.ofReal (f ω)) = 1 := by
          ext ω; fin_cases ω <;> simp [hf0_eq, hf1_eq]
        change muSkew.withDensity (fun ω ↦ ENNReal.ofReal (f ω)) = muSkew
        rw [hfun1, withDensity_one]
      refine err2b_disjoint_contradiction hdisj (fun s ↦ hν_eq ▸ (hS s).2) hy0 ?_
        (hx10 ▸ (hmain 1 0).1) (hx20 ▸ (hmain 2 0).1)
      intro i s; rw [hy_eq i]
      change (d : ℝ) ^ (-(1 / 2 : ℝ)) * (ν.real (S s))⁻¹ * _ = _
      rw [hν_eq]; congr 1
      exact Finset.sum_congr rfl fun ω _ ↦ by fin_cases ω <;> simp [hf0_eq, hf1_eq]

end Erratum2b

end Papers.arxiv_2109_06602
