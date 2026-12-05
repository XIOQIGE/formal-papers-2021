module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Singh, Justin Khim, "Optimal
   Binary Classification Beyond Accuracy", arXiv:2107.01777, https://arxiv.org/abs/2107.01777.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01777.KNNBiasVariance
public import Papers.arxiv_2107_01777.KNNTieErratum

/-!
# Uniform Error Upper Bounds for the $k$NN Regressor (`thm:unif_convergence`)

Formalizes the finite-sample and asymptotic uniform ($L_\infty$) convergence bounds for the
$k$-nearest neighbor ($k$NN) regressor under Uniform Class Imbalance (UCI) from Theorem 15
(`thm:unif_convergence`, `main.tex:494-513`, `appendix.tex:689-767`) of Singh and Khim,
*Optimal Binary Classification Beyond Accuracy* (`arXiv:2107.01777`).

## Main declarations

- `knn_uniform_error_bound_ballRealizable`: finite-sample uniform error bound with the exact
  `2 * S(n) / δ` factor from `eq:uniform_error_bound` when $k$-NN index sets are almost surely
  open-ball realizable.
- `knn_uniform_error_bound`: unconditional finite-sample uniform error bound with `2 * S(n)^2 / δ`
  valid on every pseudometric space under deterministic distance-then-index tie-breaking.
- `knn_uniform_rate_small_r`: asymptotic $O_P((\log S(n))/n)$ rate for $r \in O((\log S(n))/n)$
  and $k \asymp n$ (`main.tex:505`).
- `knn_uniform_rate_large_r`: asymptotic
  $O_P(((\log S(n))/n)^{\frac{\alpha}{2\alpha+d}} r^{\frac{\alpha+d}{2\alpha+d}})$ rate for
  $r \gtrsim (\log S(n))/n$ and
  $k \asymp n^{2\alpha/(2\alpha+d)} (\log S(n))^{d/(2\alpha+d)} r^{-d/(2\alpha+d)}$
  (`main.tex:509-511`).

## Source correspondence

- `main.tex:494-513` (`thm:unif_convergence`, `eq:uniform_error_bound`) and `appendix.tex:689-767`.

## Formalization Notes

- `appendix.tex:722` (`|Σ| ≤ S(n)`): disproved in `KNNTieErratum.lean`
  (`erratum_knn_shattering_arbitrary_tie_breaking`,
  `erratum_knn_shattering_deterministic_tie_breaking`); repaired sharply here by
  `knn_uniform_error_bound_ballRealizable` and `knn_uniform_error_bound`.
-/

public section

namespace Papers.arxiv_2107_01777

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

section MainTheorems

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma knn_uniform_error_core {PX : Measure X} [IsProbabilityMeasure PX]
    {pStar epsStar d r δ : ℝ} {L α : ℝ≥0} {η ζ : X → ℝ} {n k M : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ n) (hM : 1 ≤ M) (hδ : 0 < δ)
    (hdense : IsDenseCovariates PX pStar epsStar d)
    (huci : IsUniformClassImbalance η ζ r)
    (hholder : IsHolderReg ζ L α)
    (hkn : (k : ℝ) / (n : ℝ) ≤ pStar * epsStar ^ d / 2)
    (hη_meas : Measurable η)
    (hvar_meas : ∀ ε : ℝ, 0 < ε →
      ∃ V : Set ((Fin n → X) × (Fin n → Bool)), MeasurableSet V ∧
        (knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc).real V ≤
          2 * (M : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) ∧
        (∀ᵐ p ∂(knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc),
          p ∉ V → ∀ x : X, |knnSmoothMean k hk p.1 η x - knnRegressor k hk p.1 p.2 x| ≤ ε)) :
    (knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc).real
        { p | ∃ x : X,
          (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r *
            (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) +
          2 / (3 * (k : ℝ)) * Real.log (2 * (M : ℝ) / δ) +
          Real.sqrt (2 * r / (k : ℝ) * Real.log (2 * (M : ℝ) / δ)) <
          |η x - knnRegressor k hk p.1 p.2 x| } ≤
      ((coveringNumber X ((2 * (k : ℝ) / (pStar * (n : ℝ))) ^ (1 / d))).toNat : ℝ) *
        Real.exp (-(k : ℝ) / 4) + δ ∧
    1 - ((coveringNumber X ((2 * (k : ℝ) / (pStar * (n : ℝ))) ^ (1 / d))).toNat : ℝ) *
        Real.exp (-(k : ℝ) / 4) - δ ≤
      (knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc).real
        { p | ∀ x : X, |η x - knnRegressor k hk p.1 p.2 x| ≤
          (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r *
            (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) +
          2 / (3 * (k : ℝ)) * Real.log (2 * (M : ℝ) / δ) +
          Real.sqrt (2 * r / (k : ℝ) * Real.log (2 * (M : ℝ) / δ)) } := by
  let ρ₀ : ℝ := (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ (1 / d)
  let bound : ℝ :=
    (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r * (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) +
    2 / (3 * (k : ℝ)) * Real.log (2 * (M : ℝ) / δ) +
    Real.sqrt (2 * r / (k : ℝ) * Real.log (2 * (M : ℝ) / δ))
  let μ := knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc
  change μ.real { p | ∃ x : X, bound < |η x - knnRegressor k hk p.1 p.2 x| } ≤
      ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) + δ ∧
    1 - ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) - δ ≤
      μ.real { p | ∀ x : X, |η x - knnRegressor k hk p.1 p.2 x| ≤ bound }
  rcases lt_or_ge δ 1 with hδ1 | hδ1
  · obtain ⟨E, hE_meas, hE_prob, hE_good⟩ :=
      knn_bias_measurable_bad_event hk_pos hk hdense huci hholder hkn
    obtain ⟨hε₀_pos, hε₀_le, hε₀_eq⟩ := bernstein_quadratic_inversion hk_pos huci.r_pos hδ hM hδ1
    set ε₀ := Real.log (2 * (M : ℝ) / δ) / (3 * (k : ℝ)) +
      Real.sqrt ((Real.log (2 * (M : ℝ) / δ) / (3 * (k : ℝ))) ^ 2 +
        2 * r * Real.log (2 * (M : ℝ) / δ) / (k : ℝ))
    obtain ⟨V, hV_meas, hV_prob, hV_ae⟩ := hvar_meas ε₀ hε₀_pos
    have hV_le_δ : μ.real V ≤ δ := hV_prob.trans_eq hε₀_eq
    let E' : Set ((Fin n → X) × (Fin n → Bool)) := E ×ˢ Set.univ
    have hE'_meas : MeasurableSet E' := hE_meas.prod MeasurableSet.univ
    have hE'_prob : μ.real E' ≤ ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) := by
      have heq : μ E' = (Measure.pi fun _ : Fin n => PX) E := by
        dsimp only [μ]
        rw [knnSampleMeasure_def, Measure.compProd_apply_prod hE_meas MeasurableSet.univ]
        simp
      rw [measureReal_def, heq, ← measureReal_def]
      exact hE_prob
    let N : Set ((Fin n → X) × (Fin n → Bool)) :=
      { p | p ∉ V ∧ ∃ x : X, ε₀ < |knnSmoothMean k hk p.1 η x - knnRegressor k hk p.1 p.2 x| }
    have hN_zero : μ N = 0 := by
      refine measure_mono_null (fun p ⟨hpV, x, hx⟩ => ?_) (ae_iff.mp hV_ae)
      simp only [not_forall, not_le]
      exact ⟨hpV, x, hx⟩
    have hN_real : μ.real N = 0 := by rw [measureReal_def, hN_zero, ENNReal.toReal_zero]
    have hBad_sub : { p | ∃ x : X, bound < |η x - knnRegressor k hk p.1 p.2 x| } ⊆
        (E' ∪ V) ∪ N := by
      rintro ⟨xs, ys⟩ ⟨x, hx⟩
      by_cases hE : (xs, ys) ∈ E'
      · exact Or.inl (Or.inl hE)
      · by_cases hV : (xs, ys) ∈ V
        · exact Or.inl (Or.inr hV)
        · right
          refine ⟨hV, x, ?_⟩
          have hb := hE_good xs (fun h => hE ⟨h, trivial⟩) x
          have htri : |η x - knnRegressor k hk xs ys x| ≤
              |η x - knnSmoothMean k hk xs η x| +
                |knnSmoothMean k hk xs η x - knnRegressor k hk xs ys x| := by
            simpa [sub_add_sub_cancel] using
              abs_add_le (η x - knnSmoothMean k hk xs η x)
                (knnSmoothMean k hk xs η x - knnRegressor k hk xs ys x)
          dsimp only [bound] at hx
          linarith
    have hBad_le : μ.real { p | ∃ x : X, bound < |η x - knnRegressor k hk p.1 p.2 x| } ≤
        ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) + δ := by
      calc μ.real { p | ∃ x : X, bound < |η x - knnRegressor k hk p.1 p.2 x| }
          ≤ μ.real ((E' ∪ V) ∪ N) := measureReal_mono hBad_sub
        _ ≤ μ.real (E' ∪ V) + μ.real N := measureReal_union_le _ _
        _ = μ.real (E' ∪ V) := by rw [hN_real, add_zero]
        _ ≤ μ.real E' + μ.real V := measureReal_union_le _ _
        _ ≤ ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) + δ :=
            add_le_add hE'_prob hV_le_δ
    have hGood_le : 1 - ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) - δ ≤
        μ.real { p | ∀ x : X, |η x - knnRegressor k hk p.1 p.2 x| ≤ bound } := by
      let G : Set ((Fin n → X) × (Fin n → Bool)) := (E' ∪ V)ᶜ \ toMeasurable μ N
      have hG_sub : G ⊆ { p | ∀ x : X, |η x - knnRegressor k hk p.1 p.2 x| ≤ bound } := by
        intro p hp x
        by_contra hgt
        push Not at hgt
        rcases hBad_sub ⟨x, hgt⟩ with hEV | hN
        · exact hp.1 hEV
        · exact hp.2 (subset_toMeasurable μ N hN)
      have hN_m0 : μ (toMeasurable μ N) = 0 := by rw [measure_toMeasurable, hN_zero]
      have hG_eq : μ.real G = μ.real (E' ∪ V)ᶜ := by
        rw [measureReal_def, measureReal_def, measure_sdiff_null hN_m0]
      have hcompl : μ.real (E' ∪ V)ᶜ = 1 - μ.real (E' ∪ V) :=
        probReal_compl_eq_one_sub (hE'_meas.union hV_meas)
      have hEV_le : μ.real (E' ∪ V) ≤
          ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) + δ :=
        (measureReal_union_le _ _).trans (add_le_add hE'_prob hV_le_δ)
      have hmono := measureReal_mono (μ := μ) hG_sub
      linarith
    exact ⟨hBad_le, hGood_le⟩
  · have hcov_nn : 0 ≤ ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) := by
      positivity
    have hgnn : 0 ≤ μ.real { p | ∀ x : X, |η x - knnRegressor k hk p.1 p.2 x| ≤ bound } :=
      measureReal_nonneg
    exact ⟨measureReal_le_one.trans (by linarith), by linarith⟩

/-- Under Uniform Class Imbalance and Hölder regularity of `ζ`, `η = r * ζ` is measurable. -/
theorem measurable_eta_of_uci_holder {r : ℝ} {L α : ℝ≥0} {η ζ : X → ℝ}
    (huci : IsUniformClassImbalance η ζ r) (hholder : IsHolderReg ζ L α) : Measurable η := by
  have heq : η = fun x => r * ζ x := funext huci.eta_eq
  rw [heq]
  exact measurable_const.mul hholder.measurable

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
private lemma measurable_avg_diff {n k : ℕ} {η : X → ℝ} (hη_meas : Measurable η)
    (I : Finset (Fin n)) :
    Measurable (fun p : (Fin n → X) × (Fin n → Bool) =>
      |(1 / (k : ℝ)) * (∑ i ∈ I, η (p.1 i)) -
        (1 / (k : ℝ)) * (∑ i ∈ I, if p.2 i then (1 : ℝ) else 0)|) := by
  have h1 : Measurable (fun p : (Fin n → X) × (Fin n → Bool) =>
      (1 / (k : ℝ)) * ∑ i ∈ I, η (p.1 i)) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hη_meas.comp ((measurable_pi_apply i).comp measurable_fst))
  have hbool : Measurable (fun b : Bool => if b then (1 : ℝ) else 0) := Measurable.of_discrete
  have h2 : Measurable (fun p : (Fin n → X) × (Fin n → Bool) =>
      (1 / (k : ℝ)) * ∑ i ∈ I, if p.2 i then (1 : ℝ) else 0) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hbool.comp ((measurable_pi_apply i).comp measurable_snd))
  exact continuous_abs.measurable.comp (h1.sub h2)

/-- **Theorem 15 (`eq:uniform_error_bound`, sharp ball-realizable repair)**: when $k$-NN index sets
are a.s. open-ball realizable, the exact $2 S(n) / \delta$ bound holds. -/
theorem knn_uniform_error_bound_ballRealizable {PX : Measure X} [IsProbabilityMeasure PX]
    {pStar epsStar d r δ : ℝ} {L α : ℝ≥0} {η ζ : X → ℝ} {n k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ n) (hδ : 0 < δ)
    (hdense : IsDenseCovariates PX pStar epsStar d)
    (huci : IsUniformClassImbalance η ζ r)
    (hholder : IsHolderReg ζ L α)
    (hkn : (k : ℝ) / (n : ℝ) ≤ pStar * epsStar ^ d / 2)
    (hreal : ∀ᵐ xs ∂(Measure.pi fun _ : Fin n => PX),
      ∀ x : X, knnSet k hk xs x ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs) :
    have hη_meas : Measurable η := measurable_eta_of_uci_holder huci hholder
    let ρ₀ : ℝ := (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ (1 / d)
    let bound : ℝ :=
      (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r * (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) +
      2 / (3 * (k : ℝ)) * Real.log (2 * (ballShatteringCoeff X n : ℝ) / δ) +
      Real.sqrt (2 * r / (k : ℝ) * Real.log (2 * (ballShatteringCoeff X n : ℝ) / δ))
    let μ := knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc
    μ.real { p | ∃ x : X, bound < |η x - knnRegressor k hk p.1 p.2 x| } ≤
      ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) + δ ∧
    1 - ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) - δ ≤
      μ.real { p | ∀ x : X, |η x - knnRegressor k hk p.1 p.2 x| ≤ bound } := by
  have hη_meas : Measurable η := measurable_eta_of_uci_holder huci hholder
  have : Nonempty X := nonempty_of_isProbabilityMeasure PX
  have : TopologicalSpace.SeparableSpace X := hdense.separableSpace
  refine knn_uniform_error_core hk_pos hk (one_le_ballShatteringCoeff X n) hδ hdense huci hholder
    hkn hη_meas fun ε hε => ?_
  let ℐ : Finset (Finset (Fin n)) := Finset.univ.filter fun I : Finset (Fin n) => I.card = k
  let V : Set ((Fin n → X) × (Fin n → Bool)) :=
    ⋃ I ∈ ℐ,
      ({ xs : Fin n → X | I ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs } ×ˢ Set.univ) ∩
      { p : (Fin n → X) × (Fin n → Bool) |
        ε < |(1 / (k : ℝ)) * (∑ i ∈ I, η (p.1 i)) -
              (1 / (k : ℝ)) * (∑ i ∈ I, if p.2 i then (1 : ℝ) else 0)| }
  have hV_meas : MeasurableSet V := by
    refine Finset.measurableSet_biUnion ℐ fun I _ => ?_
    refine ((measurableSet_mem_tupleTrace_openBallClass I).prod MeasurableSet.univ).inter ?_
    exact measurableSet_lt measurable_const (measurable_avg_diff hη_meas I)
  have hV_prob : (knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc).real V ≤
      2 * (ballShatteringCoeff X n : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) := by
    let Bval : ℝ :=
      2 * (ballShatteringCoeff X n : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3)))
    rw [measureReal_def, knnSampleMeasure_def, Measure.compProd_apply hV_meas]
    have hslice : ∀ xs : Fin n → X,
        piCondBernoulliKernel n η hη_meas huci.eta_mem_Icc xs (Prod.mk xs ⁻¹' V) ≤
          ENNReal.ofReal Bval := by
      intro xs
      let ℱ : Finset (Finset (Fin n)) :=
        ℐ.filter fun I => I ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs
      have hpre_sub : Prod.mk xs ⁻¹' V ⊆
          { ys : Fin n → Bool | ∃ I ∈ ℱ,
            ε < |(1 / (k : ℝ)) * (∑ i ∈ I, η (xs i)) -
                  (1 / (k : ℝ)) * (∑ i ∈ I, if ys i then (1 : ℝ) else 0)| } := by
        intro ys hys
        rcases mem_iUnion₂.mp hys with ⟨I, hI, ⟨hIt, _⟩, hlt⟩
        exact ⟨I, Finset.mem_filter.mpr ⟨hI, hIt⟩, hlt⟩
      have hcard_ℱ : (ℱ.card : ℝ) ≤ (ballShatteringCoeff X n : ℝ) := by
        have hsub' : ℱ ⊆ ProbabilityTheory.tupleTrace (openBallClass X) xs :=
          fun I hI => (Finset.mem_filter.mp hI).2
        exact_mod_cast (Finset.card_le_card hsub').trans (card_tupleTrace_openBallClass_le xs)
      have hreal_le := knn_variance_finset_union_bound hk_pos xs ℱ
        (fun I hI => (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2)
        huci.r_pos huci.r_le_one huci.eta_mem_Icc_r hε
      have hbound_real : (piCondBernoulliLaw η huci.eta_mem_Icc xs).real (Prod.mk xs ⁻¹' V) ≤
          Bval :=
        (measureReal_mono hpre_sub).trans (hreal_le.trans (by dsimp only [Bval]; gcongr))
      rw [piCondBernoulliKernel_apply,
        ← ENNReal.ofReal_toReal (measure_ne_top (piCondBernoulliLaw η huci.eta_mem_Icc xs) _),
        ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hbound_real
    have hint_le : ∫⁻ xs, piCondBernoulliKernel n η hη_meas huci.eta_mem_Icc xs (Prod.mk xs ⁻¹' V)
        ∂(Measure.pi fun _ : Fin n => PX) ≤ ENNReal.ofReal Bval := by
      calc ∫⁻ xs, _ ∂(Measure.pi fun _ : Fin n => PX)
          ≤ ∫⁻ _xs, ENNReal.ofReal Bval ∂(Measure.pi fun _ : Fin n => PX) := lintegral_mono hslice
        _ = ENNReal.ofReal Bval := by simp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hV_ae : ∀ᵐ p ∂(knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc),
      p ∉ V → ∀ x : X, |knnSmoothMean k hk p.1 η x - knnRegressor k hk p.1 p.2 x| ≤ ε := by
    have hae_fst : ∀ᵐ p ∂(knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc),
        ∀ x : X, knnSet k hk p.1 x ∈ ProbabilityTheory.tupleTrace (openBallClass X) p.1 := by
      let N₀ := toMeasurable (Measure.pi fun _ : Fin n => PX)
        { xs : Fin n → X | ¬ ∀ x : X,
          knnSet k hk xs x ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs }
      have hN₀_zero : (Measure.pi fun _ : Fin n => PX) N₀ = 0 := by
        rw [measure_toMeasurable]; exact ae_iff.mp hreal
      have hN₀_ae : ∀ᵐ xs ∂(Measure.pi fun _ : Fin n => PX), xs ∈ N₀ᶜ := by
        rw [ae_iff]; simpa using hN₀_zero
      have hprod_ae : ∀ᵐ p ∂(knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc), p.1 ∈ N₀ᶜ := by
        rw [knnSampleMeasure_def]
        exact Measure.ae_compProd_of_ae_fst
          (piCondBernoulliKernel n η hη_meas huci.eta_mem_Icc)
          (measurableSet_toMeasurable _ _).compl hN₀_ae
      filter_upwards [hprod_ae] with p hp
      by_contra hnot
      exact hp (subset_toMeasurable _ _ hnot)
    filter_upwards [hae_fst] with ⟨xs, ys⟩ hxs hnotV x
    by_contra hgt
    push Not at hgt
    rw [knnSmoothMean_def, knnRegressor_def] at hgt
    refine hnotV (mem_iUnion₂.mpr ⟨knnSet k hk xs x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, knnSet_card k hk xs x⟩, ⟨hxs x, trivial⟩, hgt⟩)
  exact ⟨V, hV_meas, hV_prob, hV_ae⟩

/-- **Theorem 15 (`eq:uniform_error_bound`, unconditional deterministic tie-breaking repair)**:
holds for every pseudometric space (with arbitrary distance ties) using `2 * S(n)^2 / δ`. -/
theorem knn_uniform_error_bound {PX : Measure X} [IsProbabilityMeasure PX]
    {pStar epsStar d r δ : ℝ} {L α : ℝ≥0} {η ζ : X → ℝ} {n k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ n) (hδ : 0 < δ)
    (hdense : IsDenseCovariates PX pStar epsStar d)
    (huci : IsUniformClassImbalance η ζ r)
    (hholder : IsHolderReg ζ L α)
    (hkn : (k : ℝ) / (n : ℝ) ≤ pStar * epsStar ^ d / 2) :
    have hη_meas : Measurable η := measurable_eta_of_uci_holder huci hholder
    let ρ₀ : ℝ := (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ (1 / d)
    let bound : ℝ :=
      (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r * (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) +
      2 / (3 * (k : ℝ)) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ) +
      Real.sqrt (2 * r / (k : ℝ) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ))
    let μ := knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc
    μ.real { p | ∃ x : X, bound < |η x - knnRegressor k hk p.1 p.2 x| } ≤
      ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) + δ ∧
    1 - ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) - δ ≤
      μ.real { p | ∀ x : X, |η x - knnRegressor k hk p.1 p.2 x| ≤ bound } := by
  have hη_meas : Measurable η := measurable_eta_of_uci_holder huci hholder
  have : Nonempty X := nonempty_of_isProbabilityMeasure PX
  have : TopologicalSpace.SeparableSpace X := hdense.separableSpace
  have hM : 1 ≤ ballShatteringCoeff X n ^ 2 := by
    have := one_le_ballShatteringCoeff X n; nlinarith
  have hcore := knn_uniform_error_core (M := ballShatteringCoeff X n ^ 2) hk_pos hk hM hδ hdense
    huci hholder hkn hη_meas fun ε hε => by
      let pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
        Finset.univ.filter fun p => p.1 ⊆ p.2 ∧ p.1.card ≤ k ∧ k ≤ p.2.card
      let V : Set ((Fin n → X) × (Fin n → Bool)) :=
        ⋃ q ∈ pairs,
          (({ xs : Fin n → X | q.1 ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs } ∩
            { xs : Fin n → X | q.2 ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs }) ×ˢ
            Set.univ) ∩
          { p : (Fin n → X) × (Fin n → Bool) |
            ε < |(1 / (k : ℝ)) * (∑ i ∈ knnPairSet k q.1 q.2, η (p.1 i)) -
                  (1 / (k : ℝ)) *
                    (∑ i ∈ knnPairSet k q.1 q.2, if p.2 i then (1 : ℝ) else 0)| }
      have hV_meas : MeasurableSet V := by
        refine Finset.measurableSet_biUnion pairs fun q _ => ?_
        refine (((measurableSet_mem_tupleTrace_openBallClass q.1).inter
          (measurableSet_mem_tupleTrace_openBallClass q.2)).prod MeasurableSet.univ).inter ?_
        exact measurableSet_lt measurable_const (measurable_avg_diff hη_meas (knnPairSet k q.1 q.2))
      have hV_prob : (knnSampleMeasure PX n η hη_meas huci.eta_mem_Icc).real V ≤
          2 * ((ballShatteringCoeff X n ^ 2 : ℕ) : ℝ) *
            Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) := by
        let Bval : ℝ := 2 * ((ballShatteringCoeff X n ^ 2 : ℕ) : ℝ) *
          Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3)))
        rw [measureReal_def, knnSampleMeasure_def, Measure.compProd_apply hV_meas]
        have hslice : ∀ xs : Fin n → X,
            piCondBernoulliKernel n η hη_meas huci.eta_mem_Icc xs (Prod.mk xs ⁻¹' V) ≤
              ENNReal.ofReal Bval := by
          intro xs
          let T := ProbabilityTheory.tupleTrace (openBallClass X) xs
          let Q := pairs.filter fun q => q.1 ∈ T ∧ q.2 ∈ T
          let ℱ : Finset (Finset (Fin n)) := Q.image fun q => knnPairSet k q.1 q.2
          have hpre_sub : Prod.mk xs ⁻¹' V ⊆
              { ys : Fin n → Bool | ∃ I ∈ ℱ,
                ε < |(1 / (k : ℝ)) * (∑ i ∈ I, η (xs i)) -
                      (1 / (k : ℝ)) * (∑ i ∈ I, if ys i then (1 : ℝ) else 0)| } := by
            intro ys hys
            rcases mem_iUnion₂.mp hys with ⟨q, hq, ⟨⟨hq1, hq2⟩, _⟩, hlt⟩
            exact ⟨knnPairSet k q.1 q.2,
              Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq1, hq2⟩, rfl⟩, hlt⟩
          have hℱ_card_eq : ∀ I ∈ ℱ, I.card = k := by
            intro I hI
            rcases Finset.mem_image.mp hI with ⟨q, hq, rfl⟩
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 with ⟨h1, h2, h3⟩
            exact knnPairSet_card h1 h2 h3
          have hℱ_le : (ℱ.card : ℝ) ≤ ((ballShatteringCoeff X n ^ 2 : ℕ) : ℝ) := by
            have hqsub : Q ⊆ T ×ˢ T := fun q hq =>
              Finset.mem_product.mpr (Finset.mem_filter.mp hq).2
            have hnat : ℱ.card ≤ ballShatteringCoeff X n ^ 2 := by
              calc ℱ.card ≤ Q.card := Finset.card_image_le
                _ ≤ (T ×ˢ T).card := Finset.card_le_card hqsub
                _ = T.card ^ 2 := by rw [Finset.card_product, sq]
                _ ≤ ballShatteringCoeff X n ^ 2 :=
                    Nat.pow_le_pow_left (card_tupleTrace_openBallClass_le xs) 2
            exact_mod_cast hnat
          have hreal_le := knn_variance_finset_union_bound hk_pos xs ℱ hℱ_card_eq
            huci.r_pos huci.r_le_one huci.eta_mem_Icc_r hε
          have hbound_real : (piCondBernoulliLaw η huci.eta_mem_Icc xs).real (Prod.mk xs ⁻¹' V) ≤
              Bval :=
            (measureReal_mono hpre_sub).trans (hreal_le.trans (by dsimp only [Bval]; gcongr))
          rw [piCondBernoulliKernel_apply,
            ← ENNReal.ofReal_toReal (measure_ne_top (piCondBernoulliLaw η huci.eta_mem_Icc xs) _),
            ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal hbound_real
        have hint_le :
            ∫⁻ xs, piCondBernoulliKernel n η hη_meas huci.eta_mem_Icc xs (Prod.mk xs ⁻¹' V)
              ∂(Measure.pi fun _ : Fin n => PX) ≤ ENNReal.ofReal Bval := by
          calc ∫⁻ xs, _ ∂(Measure.pi fun _ : Fin n => PX)
              ≤ ∫⁻ _xs, ENNReal.ofReal Bval ∂(Measure.pi fun _ : Fin n => PX) :=
                lintegral_mono hslice
            _ = ENNReal.ofReal Bval := by simp
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_le).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      refine ⟨V, hV_meas, hV_prob, ae_of_all _ fun ⟨xs, ys⟩ hnotV x => ?_⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨A, B, hA, hB, hAB, hAk, hkB, hEq⟩ := exists_pair_tupleTrace_knnSet hk xs x
      have hqP : (A, B) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB, hAk, hkB⟩
      rw [knnSmoothMean_def, knnRegressor_def, hEq] at hgt
      exact hnotV (mem_iUnion₂.mpr ⟨(A, B), hqP, ⟨⟨hA, hB⟩, trivial⟩, hgt⟩)
  simpa only [Nat.cast_pow] using hcore

/-- **Asymptotic rate of Theorem 15 (`main.tex:505`), small-$r$ regime**: when
$r_n = O((\log S(n))/n)$ and $k_n \asymp n$,
$\|\eta_n - \hat\eta_{k_n}\|_\infty = O_P((\log S(n))/n)$. -/
theorem knn_uniform_rate_small_r {PX : Measure X} [IsProbabilityMeasure PX]
    {pStar epsStar d c₁ c₂ Cr : ℝ} {L α : ℝ≥0}
    {η ζ : ℕ → X → ℝ} {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ ≤ pStar * epsStar ^ d / 2) (hCr : 0 ≤ Cr)
    (hdense : IsDenseCovariates PX pStar epsStar d)
    (huci : ∀ n, IsUniformClassImbalance (η n) (ζ n) (r n))
    (hholder : ∀ n, IsHolderReg (ζ n) L α)
    (hk_le : ∀ n, k n ≤ n)
    (hk_asymp : ∀ᶠ (n : ℕ) in atTop, c₁ * (n : ℝ) ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ c₂ * (n : ℝ))
    (hr_small : ∀ᶠ (n : ℕ) in atTop,
      r n ≤ Cr * (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ))) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
      have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
      (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
          { p | ∃ x : X, C * (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) <
            |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤ δ := by
  intro δ hδ
  have : Nonempty X := nonempty_of_isProbabilityMeasure PX
  obtain ⟨hp, heps, hd, hlow⟩ := (isDenseCovariates_def PX pStar epsStar d).mp hdense
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
  have hδ'_lt1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ρmin : ℝ := (2 * c₁ / pStar) ^ (1 / d)
  have hρmin_pos : 0 < ρmin := Real.rpow_pos_of_pos (by positivity) _
  have hNmin_lt : coveringNumber X ρmin < ⊤ := hdense.coveringNumber_lt_top hρmin_pos
  let Klog : ℝ := 2 + Real.log (2 / δ') / Real.log 2
  have hKlog_pos : 0 < Klog := by
    have h1 : 0 < Real.log (2 / δ') := Real.log_pos (by rw [one_lt_div hδ'_pos]; linarith)
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  let C : ℝ :=
    (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * Cr * (2 * max c₂ 0 / pStar) ^ ((α : ℝ) / d) +
    2 * Klog / (3 * c₁) + Real.sqrt (2 * Cr * Klog / c₁) + 1
  have hC_pos : 0 < C := by
    have ht1_nn : 0 ≤ (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * Cr *
        (2 * max c₂ 0 / pStar) ^ ((α : ℝ) / d) := by
      have : 0 ≤ max c₂ 0 := le_max_right c₂ 0
      positivity
    have ht2_nn : 0 ≤ 2 * Klog / (3 * c₁) := by positivity
    have ht3_nn : 0 ≤ Real.sqrt (2 * Cr * Klog / c₁) := Real.sqrt_nonneg _
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, ?_⟩
  have hexp_tendsto : Tendsto (fun n : ℕ =>
      ((coveringNumber X ρmin).toNat : ℝ) * Real.exp (-(c₁ * (n : ℝ)) / 4)) atTop (nhds 0) := by
    have hlin : Tendsto (fun n : ℕ => -(c₁ / 4) * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun n : ℕ => Real.exp (-(c₁ * (n : ℝ)) / 4)) atTop (nhds 0) := by
      have hfn : (fun n : ℕ => Real.exp (-(c₁ * (n : ℝ)) / 4)) =
          Real.exp ∘ (fun n : ℕ => -(c₁ / 4) * (n : ℝ)) := by funext n; congr 1; ring
      rw [hfn]
      exact Real.tendsto_exp_atBot.comp hlin
    simpa using hexp.const_mul ((coveringNumber X ρmin).toNat : ℝ)
  have hev_exp : ∀ᶠ (n : ℕ) in atTop,
      ((coveringNumber X ρmin).toNat : ℝ) * Real.exp (-(c₁ * (n : ℝ)) / 4) ≤ δ / 2 :=
    hexp_tendsto.eventually (ge_mem_nhds (half_pos hδ))
  have hev_n : ∀ᶠ (n : ℕ) in atTop, 1 ≤ n ∧ 1 ≤ c₁ * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (max 1 (⌈c₁⁻¹⌉₊ + 1))] with n hn
    refine ⟨(le_max_left _ _).trans hn, ?_⟩
    have h2 : c₁⁻¹ ≤ (n : ℝ) := by
      have hnat : ⌈c₁⁻¹⌉₊ ≤ n := le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
    exact (inv_le_iff_one_le_mul₀' hc₁).mp h2
  filter_upwards [hk_asymp, hr_small, hev_exp, hev_n] with n ⟨hk1, hk2⟩ hrn hexpn ⟨hn1, hcn1⟩
  have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
  have hk_pos : 0 < k n := by
    have : (1 : ℝ) ≤ (k n : ℝ) := hcn1.trans hk1
    exact_mod_cast lt_of_lt_of_le zero_lt_one this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hc₂_pos : 0 < c₂ := by nlinarith
  have hc₂_max : max c₂ 0 = c₂ := max_eq_left hc₂_pos.le
  have hkn : (k n : ℝ) / (n : ℝ) ≤ pStar * epsStar ^ d / 2 :=
    (div_le_iff₀ hn_pos).mpr (hk2.trans (mul_le_mul_of_nonneg_right hc₂ hn_pos.le))
  have hS2 : (2 : ℝ) ≤ (ballShatteringCoeff X n : ℝ) := by
    exact_mod_cast two_le_ballShatteringCoeff X hn1
  have hlogS_ge : Real.log 2 ≤ Real.log (ballShatteringCoeff X n : ℝ) :=
    Real.log_le_log zero_lt_two hS2
  have hlogS_pos : 0 < Real.log (ballShatteringCoeff X n : ℝ) :=
    (Real.log_pos one_lt_two).trans_le hlogS_ge
  have hlog_le : Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') ≤
      Klog * Real.log (ballShatteringCoeff X n : ℝ) := by
    have hS_pos : (0 : ℝ) < (ballShatteringCoeff X n : ℝ) := by linarith
    have hsplit : 2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ' =
        (ballShatteringCoeff X n : ℝ) ^ 2 * (2 / δ') := by ring
    rw [hsplit, Real.log_mul (pow_ne_zero 2 hS_pos.ne') (by positivity), Real.log_pow]
    have h2 : Real.log (2 / δ') ≤
        (Real.log (2 / δ') / Real.log 2) * Real.log (ballShatteringCoeff X n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
      have hpos : 0 ≤ Real.log (2 / δ') :=
        Real.log_nonneg (by rw [one_le_div hδ'_pos]; linarith)
      exact mul_le_mul_of_nonneg_left hlogS_ge hpos
    dsimp only [Klog]; norm_num; linarith
  have hmain := (knn_uniform_error_bound hk_pos (hk_le n) hδ'_pos hdense
    (huci n) (hholder n) hkn).1
  have hρ_ge : ρmin ≤ (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ (1 / d) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [div_le_div_iff₀ hp (mul_pos hp hn_pos)]
    nlinarith
  have hcov_le : ((coveringNumber X ((2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ (1 / d))).toNat : ℝ) ≤
      ((coveringNumber X ρmin).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_le_toNat (coveringNumber_anti hρ_ge) hNmin_lt.ne
  have htail : ((coveringNumber X ((2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ (1 / d))).toNat : ℝ) *
      Real.exp (-(k n : ℝ) / 4) ≤ δ / 2 := by
    calc _ ≤ ((coveringNumber X ρmin).toNat : ℝ) * Real.exp (-(c₁ * (n : ℝ)) / 4) := by
            gcongr
      _ ≤ δ / 2 := hexpn
  have hbound_le :
      (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n * (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) +
      2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') +
      Real.sqrt (2 * r n / (k n : ℝ) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ')) ≤
        C * (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) := by
    have hk_rpos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk_pos
    have hkn_le : 2 * (k n : ℝ) / (pStar * (n : ℝ)) ≤ 2 * c₂ / pStar := by
      rw [div_le_div_iff₀ (mul_pos hp hn_pos) hp]; nlinarith
    have ht1 : (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n *
        (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) ≤
        ((2 : ℝ) ^ (α : ℝ) * (L : ℝ) * Cr * (2 * c₂ / pStar) ^ ((α : ℝ) / d)) *
          (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) := by
      have hpow : (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) ≤
          (2 * c₂ / pStar) ^ ((α : ℝ) / d) :=
        Real.rpow_le_rpow (by positivity) hkn_le (by positivity)
      have hmul := mul_le_mul hrn hpow (by positivity) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (2 : ℝ) ^ (α : ℝ) * (L : ℝ))
      linarith [show (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * (r n * (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^
          ((α : ℝ) / d)) =
        (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n * (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d)
        by ring,
        show (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * (Cr * (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ))
          * (2 * c₂ / pStar) ^ ((α : ℝ) / d)) =
        ((2 : ℝ) ^ (α : ℝ) * (L : ℝ) * Cr * (2 * c₂ / pStar) ^ ((α : ℝ) / d)) *
          (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) by ring]
    have hlog_nn : 0 ≤ Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') := by
      have hge1 : (1 : ℝ) ≤ 2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ' := by
        rw [one_le_div hδ'_pos]
        have hSsq : (4 : ℝ) ≤ (ballShatteringCoeff X n : ℝ) ^ 2 := by nlinarith
        linarith
      exact Real.log_nonneg hge1
    have ht2 : 2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') ≤
        (2 * Klog / (3 * c₁)) * (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) := by
      have hdiv : 2 / (3 * (k n : ℝ)) ≤ 2 / (3 * (c₁ * (n : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have hmul := mul_le_mul hdiv hlog_le hlog_nn (by positivity)
      refine hmul.trans_eq ?_; field_simp [hc₁.ne', hn_pos.ne']
    have ht3 : Real.sqrt (2 * r n / (k n : ℝ) *
          Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ')) ≤
        Real.sqrt (2 * Cr * Klog / c₁) * (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) := by
      have hinner : 2 * r n / (k n : ℝ) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') ≤
          (2 * Cr * Klog / c₁) * (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) ^ 2 := by
        have h1 : 2 * r n / (k n : ℝ) ≤
            2 * (Cr * (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ))) / (c₁ * (n : ℝ)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hk1
        have hmul := mul_le_mul h1 hlog_le hlog_nn (by positivity)
        refine hmul.trans_eq ?_
        have hc1n : c₁ * (n : ℝ) ≠ 0 := mul_ne_zero hc₁.ne' hn_pos.ne'
        field_simp [hc₁.ne', hn_pos.ne', hc1n]
      calc _ ≤ Real.sqrt ((2 * Cr * Klog / c₁) *
              (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hinner
        _ = Real.sqrt (2 * Cr * Klog / c₁) *
              (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    dsimp only [C]
    rw [hc₂_max]
    have hpos_rate : 0 ≤ Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ) := by positivity
    linarith
  have hmono :
      (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
        { p | ∃ x : X, C * (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) <
          |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤
      (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
        { p | ∃ x : X,
          (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n *
            (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) +
          2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') +
          Real.sqrt (2 * r n / (k n : ℝ) *
            Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ')) <
          |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } :=
    measureReal_mono fun p ⟨x, hx⟩ => ⟨x, hbound_le.trans_lt hx⟩
  exact hmono.trans (hmain.trans (by linarith))

private lemma tendsto_nat_mul_exp_neg_rpow {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(κ * (n : ℝ) ^ γ))) atTop (nhds 0) := by
  let m : ℕ := Nat.ceil (2 / γ)
  have hm_ge : 2 / γ ≤ (m : ℝ) := Nat.le_ceil _
  have hmγ : 2 ≤ (m : ℝ) * γ := by
    have := (div_le_iff₀ hγ).mp hm_ge
    linarith
  have hC : Tendsto (fun n : ℕ => ((m.factorial : ℝ) / κ ^ m) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (by positivity)]
  let x : ℝ := κ * (n : ℝ) ^ γ
  have hx_pos : 0 < x := by positivity
  have hexp_ge : x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le m
  have hexp_neg : Real.exp (-x) ≤ (m.factorial : ℝ) / x ^ m := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx_pos m),
      one_mul, mul_comm]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))).mp hexp_ge
  have hxpow : x ^ m = κ ^ m * (n : ℝ) ^ ((m : ℝ) * γ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ γ) m, ← Real.rpow_mul hn_pos.le,
      mul_comm γ (m : ℝ)]
  have hnpow : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ ((m : ℝ) * γ) := by
    have h1 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ ((m : ℝ) * γ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hmγ
    have h2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    exact h2 ▸ h1
  calc (n : ℝ) * Real.exp (-x)
      ≤ (n : ℝ) * ((m.factorial : ℝ) / x ^ m) := mul_le_mul_of_nonneg_left hexp_neg hn_pos.le
    _ = ((m.factorial : ℝ) / κ ^ m) * ((n : ℝ) / (n : ℝ) ^ ((m : ℝ) * γ)) := by
          rw [hxpow]; ring
    _ ≤ ((m.factorial : ℝ) / κ ^ m) * ((n : ℝ) / ((n : ℝ) * (n : ℝ))) := by
          gcongr
    _ = ((m.factorial : ℝ) / κ ^ m) / (n : ℝ) := by
          field_simp [hn_pos.ne']

/-- **Asymptotic rate of Theorem 15 (`main.tex:509-511`), large-$r$ regime**: when
$r_n \gtrsim (\log S(n))/n$ and
$k_n \asymp n^{2\alpha/(2\alpha+d)} (\log S(n))^{d/(2\alpha+d)} r_n^{-d/(2\alpha+d)}$,
$\|\eta_n - \hat\eta_{k_n}\|_\infty =
  O_P(((\log S(n))/n)^{\frac{\alpha}{2\alpha+d}} r_n^{\frac{\alpha+d}{2\alpha+d}})$. -/
theorem knn_uniform_rate_large_r {PX : Measure X} [IsProbabilityMeasure PX]
    {pStar epsStar d c₁ c₂ cr : ℝ} {L α : ℝ≥0}
    {η ζ : ℕ → X → ℝ} {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hc₁ : 0 < c₁) (hcr : 0 < cr)
    (hdense : IsDenseCovariates PX pStar epsStar d)
    (huci : ∀ n, IsUniformClassImbalance (η n) (ζ n) (r n))
    (hholder : ∀ n, IsHolderReg (ζ n) L α)
    (hk_le : ∀ n, k n ≤ n)
    (hk_small : ∀ᶠ (n : ℕ) in atTop, (k n : ℝ) / (n : ℝ) ≤ pStar * epsStar ^ d / 2)
    (hr_large : ∀ᶠ (n : ℕ) in atTop,
      cr * (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) ≤ r n)
    (hk_asymp : ∀ᶠ (n : ℕ) in atTop,
      let kStar := (n : ℝ) ^ (2 * (α : ℝ) / (2 * (α : ℝ) + d)) *
        (Real.log (ballShatteringCoeff X n : ℝ)) ^ (d / (2 * (α : ℝ) + d)) *
        (r n) ^ (-d / (2 * (α : ℝ) + d))
      c₁ * kStar ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ c₂ * kStar) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
      have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
      let rate := (Real.log (ballShatteringCoeff X n : ℝ) / (n : ℝ)) ^
          ((α : ℝ) / (2 * (α : ℝ) + d)) *
        (r n) ^ (((α : ℝ) + d) / (2 * (α : ℝ) + d))
      (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
          { p | ∃ x : X, C * rate <
            |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤ δ := by
  intro δ hδ
  have : Nonempty X := nonempty_of_isProbabilityMeasure PX
  obtain ⟨hp, heps, hd, hlow⟩ := (isDenseCovariates_def PX pStar epsStar d).mp hdense
  have hα_pos : (0 : ℝ) < (α : ℝ) := (hholder 0).alpha_pos
  let A : ℝ := 2 * (α : ℝ) + d
  have hA_pos : 0 < A := by positivity
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
  have hδ'_lt1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let Klog : ℝ := 2 + Real.log (2 / δ') / Real.log 2
  have hKlog_pos : 0 < Klog := by
    have h1 : 0 < Real.log (2 / δ') := Real.log_pos (by rw [one_lt_div hδ'_pos]; linarith)
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  let C : ℝ :=
    (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * (2 * max c₂ c₁ / pStar) ^ ((α : ℝ) / d) +
    2 * Klog / (3 * c₁) * (cr⁻¹) ^ ((α : ℝ) / A) +
    Real.sqrt (2 * Klog / c₁) + 1
  have hC_pos : 0 < C := by
    have hc2max : 0 < max c₂ c₁ := hc₁.trans_le (le_max_right c₂ c₁)
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  have hev_tail : ∀ᶠ (n : ℕ) in atTop,
      ((coveringNumber X ((2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ (1 / d))).toNat : ℝ) *
        Real.exp (-(k n : ℝ) / 4) ≤ δ / 2 := by
    let κ : ℝ := c₁ * (Real.log 2) ^ (d / A) / 4
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hκ_pos : 0 < κ := by positivity
    have hγ_pos : 0 < 2 * (α : ℝ) / A := by positivity
    have hlim : Tendsto (fun n : ℕ =>
        (2 ^ d / 2) * ((n : ℝ) * Real.exp (-(κ * (n : ℝ) ^ (2 * (α : ℝ) / A)))))
        atTop (nhds 0) := by
      simpa using (tendsto_nat_mul_exp_neg_rpow hκ_pos hγ_pos).const_mul (2 ^ d / 2)
    filter_upwards [hk_small, hk_asymp, eventually_ge_atTop 1,
      hlim.eventually (ge_mem_nhds (half_pos hδ))] with n hkn ⟨hk1, _⟩ hn1 hsmall_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hr_pos : 0 < r n := (huci n).r_pos
    have hr_le1 : r n ≤ 1 := (huci n).r_le_one
    have hS2 : (2 : ℝ) ≤ (ballShatteringCoeff X n : ℝ) := by
      exact_mod_cast two_le_ballShatteringCoeff X hn1
    have hlogS_ge : Real.log 2 ≤ Real.log (ballShatteringCoeff X n : ℝ) :=
      Real.log_le_log zero_lt_two hS2
    have hlogS_pos : 0 < Real.log (ballShatteringCoeff X n : ℝ) := hlog2_pos.trans_le hlogS_ge
    set s : ℝ := Real.log (ballShatteringCoeff X n : ℝ)
    set kStar : ℝ := (n : ℝ) ^ (2 * (α : ℝ) / A) * s ^ (d / A) * (r n) ^ (-d / A)
    have hkStar_pos : 0 < kStar := by positivity
    have hk_rpos : (0 : ℝ) < (k n : ℝ) := (mul_pos hc₁ hkStar_pos).trans_le hk1
    have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by
      have hk_pos_nat : 0 < k n := by exact_mod_cast hk_rpos
      exact_mod_cast hk_pos_nat
    set ρ : ℝ := (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ (1 / d)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
    have hρ_pow : ρ ^ d = 2 * (k n : ℝ) / (pStar * (n : ℝ)) := by
      dsimp only [ρ]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one]
    have hρ_le_eps : ρ ≤ epsStar := by
      have h1 : 2 * (k n : ℝ) / (pStar * (n : ℝ)) ≤ epsStar ^ d := by
        rw [div_le_iff₀ (mul_pos hp hn_pos)]
        have h2 := (div_le_iff₀ hn_pos).mp hkn
        linarith
      have h2 : ρ ^ d ≤ epsStar ^ d := hρ_pow.le.trans h1
      by_contra hlt
      push Not at hlt
      exact not_lt.mpr h2 (Real.rpow_lt_rpow heps.le hlt hd)
    have hmin_eq : min (ρ / 2) epsStar = ρ / 2 := min_eq_left (by linarith)
    have hcov_nat : (coveringNumber X ρ).toNat ≤ ⌊(pStar * (ρ / 2) ^ d)⁻¹⌋₊ := by
      have hle := hdense.coveringNumber_le hρ_pos
      rw [hmin_eq] at hle
      exact ENat.toNat_le_of_le_natCast hle
    have hcov_real : ((coveringNumber X ρ).toNat : ℝ) ≤ (2 ^ d / 2) * (n : ℝ) := by
      have h1 : ((coveringNumber X ρ).toNat : ℝ) ≤ (pStar * (ρ / 2) ^ d)⁻¹ :=
        (Nat.cast_le.mpr hcov_nat).trans (Nat.floor_le (by positivity))
      have h2 : (pStar * (ρ / 2) ^ d)⁻¹ = (2 ^ d / 2) * ((n : ℝ) / (k n : ℝ)) := by
        rw [Real.div_rpow hρ_pos.le zero_le_two, hρ_pow]
        field_simp [hp.ne', hn_pos.ne', hk_rpos.ne', (Real.rpow_pos_of_pos zero_lt_two d).ne']
      have h3 : (n : ℝ) / (k n : ℝ) ≤ (n : ℝ) := div_le_self hn_pos.le hk_ge1
      calc ((coveringNumber X ρ).toNat : ℝ)
          ≤ (2 ^ d / 2) * ((n : ℝ) / (k n : ℝ)) := h2 ▸ h1
        _ ≤ (2 ^ d / 2) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have hr_rpow_ge1 : (1 : ℝ) ≤ (r n) ^ (-d / A) := by
      have hneg : -d / A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hA_pos.le
      calc (1 : ℝ) = (1 : ℝ) ^ (-d / A) := (Real.one_rpow _).symm
        _ ≤ (r n) ^ (-d / A) := Real.rpow_le_rpow_of_nonpos hr_pos hr_le1 hneg
    have hs_rpow : (Real.log 2) ^ (d / A) ≤ s ^ (d / A) :=
      Real.rpow_le_rpow hlog2_pos.le hlogS_ge (by positivity)
    have hk_lower : 4 * κ * (n : ℝ) ^ (2 * (α : ℝ) / A) ≤ (k n : ℝ) := by
      have h1 : (n : ℝ) ^ (2 * (α : ℝ) / A) * (Real.log 2) ^ (d / A) * 1 ≤ kStar := by
        dsimp only [kStar]
        gcongr
      calc 4 * κ * (n : ℝ) ^ (2 * (α : ℝ) / A)
          = c₁ * ((n : ℝ) ^ (2 * (α : ℝ) / A) * (Real.log 2) ^ (d / A) * 1) := by
              dsimp only [κ]; ring
        _ ≤ c₁ * kStar := mul_le_mul_of_nonneg_left h1 hc₁.le
        _ ≤ (k n : ℝ) := hk1
    have hexp_le : Real.exp (-(k n : ℝ) / 4) ≤ Real.exp (-(κ * (n : ℝ) ^ (2 * (α : ℝ) / A))) :=
      Real.exp_le_exp.mpr (by linarith)
    calc ((coveringNumber X ρ).toNat : ℝ) * Real.exp (-(k n : ℝ) / 4)
        ≤ (2 ^ d / 2) * (n : ℝ) * Real.exp (-(κ * (n : ℝ) ^ (2 * (α : ℝ) / A))) :=
          mul_le_mul hcov_real hexp_le (Real.exp_pos _).le (by positivity)
      _ = (2 ^ d / 2) * ((n : ℝ) * Real.exp (-(κ * (n : ℝ) ^ (2 * (α : ℝ) / A)))) := by ring
      _ ≤ δ / 2 := hsmall_n
  filter_upwards [hk_small, hr_large, hk_asymp, hev_tail, eventually_ge_atTop 1] with
    n hkn hrn ⟨hk1, hk2⟩ htail hn1
  have hη_meas : Measurable (η n) := measurable_eta_of_uci_holder (huci n) (hholder n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hr_pos : 0 < r n := (huci n).r_pos
  have hS2 : (2 : ℝ) ≤ (ballShatteringCoeff X n : ℝ) := by
    exact_mod_cast two_le_ballShatteringCoeff X hn1
  have hlogS_ge : Real.log 2 ≤ Real.log (ballShatteringCoeff X n : ℝ) :=
    Real.log_le_log zero_lt_two hS2
  have hlogS_pos : 0 < Real.log (ballShatteringCoeff X n : ℝ) :=
    (Real.log_pos one_lt_two).trans_le hlogS_ge
  set s : ℝ := Real.log (ballShatteringCoeff X n : ℝ)
  set kStar : ℝ := (n : ℝ) ^ (2 * (α : ℝ) / A) * s ^ (d / A) * (r n) ^ (-d / A)
  have hkStar_pos : 0 < kStar := by positivity
  have hk_rpos : (0 : ℝ) < (k n : ℝ) := (mul_pos hc₁ hkStar_pos).trans_le hk1
  have hk_pos : 0 < k n := by exact_mod_cast hk_rpos
  have hc₂_le : c₂ ≤ max c₂ c₁ := le_max_left c₂ c₁
  have hc₂_max_pos : 0 < max c₂ c₁ := hc₁.trans_le (le_max_right c₂ c₁)
  have hlog_le : Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') ≤ Klog * s := by
    have hS_pos : (0 : ℝ) < (ballShatteringCoeff X n : ℝ) := by linarith
    have hsplit : 2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ' =
        (ballShatteringCoeff X n : ℝ) ^ 2 * (2 / δ') := by ring
    rw [hsplit, Real.log_mul (pow_ne_zero 2 hS_pos.ne') (by positivity), Real.log_pow]
    have h2 : Real.log (2 / δ') ≤ (Real.log (2 / δ') / Real.log 2) * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
      exact mul_le_mul_of_nonneg_left hlogS_ge
        (Real.log_nonneg (by rw [one_le_div hδ'_pos]; linarith))
    dsimp only [Klog]; norm_num; linarith
  have hmain := (knn_uniform_error_bound hk_pos (hk_le n) hδ'_pos hdense
    (huci n) (hholder n) hkn).1
  set rate : ℝ := (s / (n : ℝ)) ^ ((α : ℝ) / A) * (r n) ^ (((α : ℝ) + d) / A)
  have hrate_pos : 0 < rate := by positivity
  have hbias_id : r n * (kStar / (n : ℝ)) ^ ((α : ℝ) / d) = rate := by
    have hdiv : kStar / (n : ℝ) = (n : ℝ) ^ (-d / A) * s ^ (d / A) * (r n) ^ (-d / A) := by
      dsimp only [kStar]
      rw [mul_div_right_comm, mul_div_right_comm, ← Real.rpow_sub_one hn_pos.ne']
      congr 2; dsimp only [A]; field_simp [hA_pos.ne']; ring
    rw [hdiv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_mul hlogS_pos.le, ← Real.rpow_mul hr_pos.le]
    have he1 : -d / A * ((α : ℝ) / d) = -((α : ℝ) / A) := by field_simp [hd.ne', hA_pos.ne']
    have he2 : d / A * ((α : ℝ) / d) = (α : ℝ) / A := by field_simp [hd.ne', hA_pos.ne']
    rw [he1, he2]
    dsimp only [rate]
    rw [Real.div_rpow hlogS_pos.le hn_pos.le, Real.rpow_neg hn_pos.le]
    have hcomb : r n * (r n) ^ (-((α : ℝ) / A)) = (r n) ^ (((α : ℝ) + d) / A) := by
      have h1r : r n = (r n) ^ (1 : ℝ) := (Real.rpow_one (r n)).symm
      calc r n * (r n) ^ (-((α : ℝ) / A))
          = (r n) ^ (1 : ℝ) * (r n) ^ (-((α : ℝ) / A)) := by rw [← h1r]
        _ = (r n) ^ ((1 : ℝ) + -((α : ℝ) / A)) := (Real.rpow_add hr_pos _ _).symm
        _ = (r n) ^ (((α : ℝ) + d) / A) := by
              congr 1; dsimp only [A]; field_simp [hA_pos.ne']; ring
    calc r n * (((n : ℝ) ^ ((α : ℝ) / A))⁻¹ * s ^ ((α : ℝ) / A) * (r n) ^ (-((α : ℝ) / A)))
        = (s ^ ((α : ℝ) / A) / (n : ℝ) ^ ((α : ℝ) / A)) *
            (r n * (r n) ^ (-((α : ℝ) / A))) := by rw [div_eq_mul_inv]; ring
      _ = s ^ ((α : ℝ) / A) / (n : ℝ) ^ ((α : ℝ) / A) * (r n) ^ (((α : ℝ) + d) / A) := by
          rw [hcomb]
  have hsqrt_id : Real.sqrt (r n * s / kStar) = rate := by
    have hsq : r n * s / kStar = rate ^ 2 := by
      dsimp only [kStar, rate]
      rw [mul_pow, ← Real.rpow_natCast ((s / (n : ℝ)) ^ _),
        ← Real.rpow_natCast ((r n) ^ _), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul hr_pos.le, Real.div_rpow hlogS_pos.le hn_pos.le]
      rw [div_eq_iff (by positivity)]
      have h1 : s ^ ((α : ℝ) / A * 2) * s ^ (d / A) = s := by
        rw [← Real.rpow_add hlogS_pos]
        have : (α : ℝ) / A * 2 + d / A = 1 := by dsimp only [A]; field_simp [hA_pos.ne']
        rw [this, Real.rpow_one]
      have h2 : (n : ℝ) ^ (2 * (α : ℝ) / A) / (n : ℝ) ^ ((α : ℝ) / A * 2) = 1 := by
        rw [show 2 * (α : ℝ) / A = (α : ℝ) / A * 2 by ring, div_self (by positivity)]
      have h3 : (r n) ^ (((α : ℝ) + d) / A * 2) * (r n) ^ (-d / A) = r n := by
        rw [← Real.rpow_add hr_pos]
        have : ((α : ℝ) + d) / A * 2 + -d / A = 1 := by
          dsimp only [A]; field_simp [hA_pos.ne']; ring
        rw [this, Real.rpow_one]
      calc r n * s = r n * (s ^ ((α : ℝ) / A * 2) * s ^ (d / A)) := by rw [h1]
        _ = (r n) ^ (((α : ℝ) + d) / A * 2) * (r n) ^ (-d / A) *
              (s ^ ((α : ℝ) / A * 2) * s ^ (d / A)) *
              ((n : ℝ) ^ (2 * (α : ℝ) / A) / (n : ℝ) ^ ((α : ℝ) / A * 2)) := by
              rw [h3, h2, mul_one]
        _ = s ^ ((α : ℝ) / A * 2) / (n : ℝ) ^ ((α : ℝ) / A * 2) *
              (r n) ^ (((α : ℝ) + d) / A * 2) *
              ((n : ℝ) ^ (2 * (α : ℝ) / A) * s ^ (d / A) * (r n) ^ (-d / A)) := by ring
    rw [hsq, Real.sqrt_sq hrate_pos.le]
  have hlin_le : s / kStar ≤ (cr⁻¹) ^ ((α : ℝ) / A) * rate := by
    have hratio : s / (r n * kStar) = (s / ((n : ℝ) * r n)) ^ (2 * (α : ℝ) / A) := by
      dsimp only [kStar]
      rw [Real.div_rpow hlogS_pos.le (by positivity), Real.mul_rpow hn_pos.le hr_pos.le]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have hs1 : s ^ (2 * (α : ℝ) / A) * s ^ (d / A) = s := by
        rw [← Real.rpow_add hlogS_pos]
        have : 2 * (α : ℝ) / A + d / A = 1 := by dsimp only [A]; field_simp [hA_pos.ne']
        rw [this, Real.rpow_one]
      have hr1 : r n * (r n) ^ (-d / A) = (r n) ^ (2 * (α : ℝ) / A) := by
        have h1r : r n = (r n) ^ (1 : ℝ) := (Real.rpow_one (r n)).symm
        calc r n * (r n) ^ (-d / A)
            = (r n) ^ (1 : ℝ) * (r n) ^ (-d / A) := by rw [← h1r]
          _ = (r n) ^ ((1 : ℝ) + -d / A) := (Real.rpow_add hr_pos _ _).symm
          _ = (r n) ^ (2 * (α : ℝ) / A) := by
                congr 1; dsimp only [A]; field_simp [hA_pos.ne']; ring
      calc s * ((n : ℝ) ^ (2 * (α : ℝ) / A) * (r n) ^ (2 * (α : ℝ) / A))
          = (s ^ (2 * (α : ℝ) / A) * s ^ (d / A)) * (n : ℝ) ^ (2 * (α : ℝ) / A) *
              (r n * (r n) ^ (-d / A)) := by rw [hs1, hr1]; ring
        _ = s ^ (2 * (α : ℝ) / A) * (r n * ((n : ℝ) ^ (2 * (α : ℝ) / A) * s ^ (d / A) *
              (r n) ^ (-d / A))) := by ring
    have hsr : s / ((n : ℝ) * r n) ≤ cr⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hcr]
      have hmul := mul_le_mul_of_nonneg_right hrn hn_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hn_pos.ne'] at hmul
      linarith
    have hsqrt_le : Real.sqrt (s / (r n * kStar)) ≤ (cr⁻¹) ^ ((α : ℝ) / A) := by
      rw [hratio, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      rw [show 2 * (α : ℝ) / A * (1 / 2) = (α : ℝ) / A by ring]
      exact Real.rpow_le_rpow (by positivity) hsr (by positivity)
    calc s / kStar = Real.sqrt (s / (r n * kStar)) * Real.sqrt (r n * s / kStar) := by
          rw [← Real.sqrt_mul (by positivity)]
          have : s / (r n * kStar) * (r n * s / kStar) = (s / kStar) ^ 2 := by
            field_simp [hr_pos.ne', hkStar_pos.ne']
          rw [this, Real.sqrt_sq (by positivity)]
      _ ≤ (cr⁻¹) ^ ((α : ℝ) / A) * rate := by
          rw [hsqrt_id]; exact mul_le_mul_of_nonneg_right hsqrt_le hrate_pos.le
  have hbound_le :
      (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n * (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) +
      2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') +
      Real.sqrt (2 * r n / (k n : ℝ) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ')) ≤
        C * rate := by
    have ht1 : (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n *
        (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) ≤
        ((2 : ℝ) ^ (α : ℝ) * (L : ℝ) * (2 * max c₂ c₁ / pStar) ^ ((α : ℝ) / d)) * rate := by
      have hk2' : (k n : ℝ) ≤ max c₂ c₁ * kStar :=
        hk2.trans (mul_le_mul_of_nonneg_right hc₂_le hkStar_pos.le)
      have hle : 2 * (k n : ℝ) / (pStar * (n : ℝ)) ≤
          (2 * max c₂ c₁ / pStar) * (kStar / (n : ℝ)) := by
        have : 2 * (k n : ℝ) / (pStar * (n : ℝ)) ≤
            2 * (max c₂ c₁ * kStar) / (pStar * (n : ℝ)) := by gcongr
        refine this.trans_eq ?_; ring
      have hpow : (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) ≤
          (2 * max c₂ c₁ / pStar) ^ ((α : ℝ) / d) * (kStar / (n : ℝ)) ^ ((α : ℝ) / d) :=
        (Real.rpow_le_rpow (by positivity) hle (by positivity)).trans_eq
          (Real.mul_rpow (by positivity) (by positivity))
      have h1 := mul_le_mul_of_nonneg_left hpow
        (by positivity : 0 ≤ (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n)
      calc _ ≤ (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n *
              ((2 * max c₂ c₁ / pStar) ^ ((α : ℝ) / d) * (kStar / (n : ℝ)) ^ ((α : ℝ) / d)) := h1
        _ = (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * (2 * max c₂ c₁ / pStar) ^ ((α : ℝ) / d) *
              (r n * (kStar / (n : ℝ)) ^ ((α : ℝ) / d)) := by ring
        _ = _ := by rw [hbias_id]
    have ht2 : 2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') ≤
        (2 * Klog / (3 * c₁) * (cr⁻¹) ^ ((α : ℝ) / A)) * rate := by
      have hdiv : 2 / (3 * (k n : ℝ)) ≤ 2 / (3 * (c₁ * kStar)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have hmul := mul_le_mul hdiv hlog_le (Real.log_nonneg (by
        rw [one_le_div hδ'_pos]; nlinarith)) (by positivity)
      calc _ ≤ 2 / (3 * (c₁ * kStar)) * (Klog * s) := hmul
        _ = (2 * Klog / (3 * c₁)) * (s / kStar) := by field_simp [hc₁.ne', hkStar_pos.ne']
        _ ≤ (2 * Klog / (3 * c₁)) * ((cr⁻¹) ^ ((α : ℝ) / A) * rate) :=
            mul_le_mul_of_nonneg_left hlin_le (by positivity)
        _ = _ := by ring
    have ht3 : Real.sqrt (2 * r n / (k n : ℝ) *
          Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ')) ≤
        Real.sqrt (2 * Klog / c₁) * rate := by
      have hinner : 2 * r n / (k n : ℝ) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') ≤
          (2 * Klog / c₁) * (r n * s / kStar) := by
        have h1 : 2 * r n / (k n : ℝ) ≤ 2 * r n / (c₁ * kStar) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hk1
        have hmul := mul_le_mul h1 hlog_le (Real.log_nonneg (by
          rw [one_le_div hδ'_pos]; nlinarith)) (by positivity)
        refine hmul.trans_eq ?_; field_simp [hc₁.ne', hkStar_pos.ne']
      calc _ ≤ Real.sqrt ((2 * Klog / c₁) * (r n * s / kStar)) := Real.sqrt_le_sqrt hinner
        _ = Real.sqrt (2 * Klog / c₁) * Real.sqrt (r n * s / kStar) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * Klog / c₁) * rate := by rw [hsqrt_id]
    dsimp only [C]; linarith
  have hmono :
      (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
        { p | ∃ x : X, C * rate < |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } ≤
      (knnSampleMeasure PX n (η n) hη_meas (huci n).eta_mem_Icc).real
        { p | ∃ x : X,
          (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r n *
            (2 * (k n : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) +
          2 / (3 * (k n : ℝ)) * Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ') +
          Real.sqrt (2 * r n / (k n : ℝ) *
            Real.log (2 * ((ballShatteringCoeff X n : ℝ) ^ 2) / δ')) <
          |η n x - knnRegressor (k n) (hk_le n) p.1 p.2 x| } :=
    measureReal_mono fun p ⟨x, hx⟩ => ⟨x, hbound_le.trans_lt hx⟩
  exact hmono.trans (hmain.trans (by linarith))

end MainTheorems

end Papers.arxiv_2107_01777
