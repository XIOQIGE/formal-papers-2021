module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Jessie Jeng, "Estimating The Proportion
   of Signal Variables Under Arbitrary Covariance Dependence", arXiv:2102.09053 (v1),
   https://arxiv.org/abs/2102.09053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09053.Defs
public import Papers.arxiv_2102_09053.ErrataCoupling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Negative-Tail Atom Counterexample (`Theorem 1` Part 2, `arXiv:2102.09053v1`)

Formalizes the counterexample (using only standard Lean axioms) showing that the negative-tail
branch `G_p(-τ_p) → 1` of `Theorem 1` Part 2 (`thm:general_MR`) fails when `G_p` places a point
mass at `-τ_p` (`G_p = Measure.dirac (-τ_p)`), because `F̄_p(t)` counts strict exceedances
`|Z_j| > t`.

## Main declarations

* `Papers.arxiv_2102_09053.erratum_generalMR_upper_of_atom_at_neg_tau`

## Source correspondence

* `Proportion.tex` (`arXiv:2102.09053v1`, Section 2.1,
  `thm:general_MR`, lines 193–203, and Appendix lines 656–664).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_09053

private lemma ratio_exp_sq_le (n : ℕ) :
    stdGaussianSurv (n + 15 : ℝ) / stdGaussianSurv (n + 14 : ℝ) ≤
      2 * Real.exp (-(n + 14 : ℝ)) := by
  have ha : (0 : ℝ) < n + 14 := by positivity
  have hab : (n + 14 : ℝ) ≤ n + 15 := by linarith
  have h1 := stdGaussianSurv_div_le_of_le ha hab
  have hpref : ((n + 14 : ℝ) ^ 2 + 1) / ((n + 14 : ℝ) * (n + 15 : ℝ)) ≤ 2 :=
    (div_le_iff₀ (mul_pos ha (by linarith))).mpr (by nlinarith)
  have hexp : Real.exp (-((n + 15 : ℝ) ^ 2 - (n + 14 : ℝ) ^ 2) / 2) ≤
      Real.exp (-(n + 14 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
  exact h1.trans (mul_le_mul hpref hexp (Real.exp_pos _).le zero_le_two)

/-- Counterexample showing the negative-tail branch `G_n(-τ_n) → 1` of Theorem 1 Part 2
(`thm:general_MR`) fails when `G_n` places a point mass at `-τ_n` (`G_n = Measure.dirac (-τ_n)`),
even when `δ` is antitone, `α_n → 0`, `τ_n → ∞`, `c_n δ(τ_n) / π_n → 0`, and both `(a)` and `(b)`
hold. -/
theorem erratum_generalMR_upper_of_atom_at_neg_tau :
    let δ : ℝ → ℝ := fun t ↦ Real.sqrt (stdGaussianSurv (Nat.floor t))
    let τ : ℕ → ℝ := fun n ↦ (n + 15 : ℕ)
    let η : ℕ → ℝ := fun n ↦ 1 / (n + 2 : ℝ)
    let α : ℕ → ℝ := fun n ↦ 3 / (n + 2 : ℝ)
    let p : ℕ → ℕ := fun n ↦ max 4 (Nat.ceil (1 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ))))
    let I₁ : ∀ n, Finset (Fin (p n)) := fun n ↦ Finset.univ.filter fun j : Fin (p n) ↦ j.1 = 0
    let G : ℕ → Measure ℝ := fun n ↦ Measure.dirac (-(τ n))
    let c₀ : ℕ → ℝ := fun n ↦ 2 / Real.sqrt (η n * ((p n - 1 : ℕ) : ℝ))
    let c : ℕ → ℝ := fun n ↦ 4 / Real.sqrt (η n * (p n : ℝ))
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z W : ∀ n, Ω n → Fin (p n) → ℝ),
      (∀ n, IsProbabilityMeasure (P n)) ∧
      (∀ n, 0 < (I₁ n).card) ∧
      (∀ n, 0 < ((I₁ n)ᶜ : Finset (Fin (p n))).card) ∧
      (∀ n, IsSignalMixtureModel (P n) (Z n) (W n) (I₁ n) (G n)) ∧
      (∀ t > 0, 0 < δ t) ∧ AntitoneOn δ (Set.Ioi 0) ∧
      (∀ n, 0 < signalProp (p n) (I₁ n)) ∧
      Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0) ∧
      Tendsto α atTop (𝓝 0) ∧
      (∀ n, 0 ≤ c₀ n) ∧
      (∀ n, (((I₁ n)ᶜ : Finset (Fin (p n))).card : ℝ) * c₀ n < (p n : ℝ) * c n) ∧
      (∀ n, (P n).real {ω | ENNReal.ofReal (c₀ n) <
        nullStat (fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)) δ} < α n) ∧
      (∀ n, (P n).real {ω | ENNReal.ofReal (c n) < nullStat (W n ω) δ} < α n) ∧
      Tendsto τ atTop atTop ∧
      Tendsto (fun n ↦ c n * δ (τ n) / signalProp (p n) (I₁ n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (G n).real (Set.Iic (-(τ n)))) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ (P n).real {ω |
        (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) < hatPiDelta (Z n ω) δ (c n)}) atTop (𝓝 1) := by
  intro δ τ η α p I₁ G c₀ c
  have hp4 : ∀ n, 4 ≤ p n := fun n ↦ le_max_left _ _
  let zeroFin : ∀ n, Fin (p n) := fun n ↦ ⟨0, Nat.lt_of_lt_of_le (by decide) (hp4 n)⟩
  have hI1_eq : ∀ n, I₁ n = {zeroFin n} := fun n ↦ by
    ext j
    simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, zeroFin]
  have hI1_card : ∀ n, (I₁ n).card = 1 := fun n ↦ by rw [hI1_eq n, Finset.card_singleton]
  let m : ℕ → ℕ := fun n ↦ ((I₁ n)ᶜ : Finset (Fin (p n))).card
  have hm_eq : ∀ n, m n = p n - 1 := fun n ↦ by
    have hsum := (Finset.card_compl_add_card (I₁ n)).trans (Fintype.card_fin (p n))
    rw [hI1_card n] at hsum
    dsimp [m]; omega
  have hm_pos : ∀ n, 0 < m n := fun n ↦ by have := hm_eq n; have := hp4 n; omega
  let Ω : ℕ → Type := fun n ↦ Fin (m n) × ℝ
  let P : ∀ n, Measure (Ω n) := fun n ↦ (unifFin (m n)).prod μU
  let W : ∀ n, Ω n → Fin (p n) → ℝ := fun n ω j ↦
    if hj : j ∈ I₁ n then stdNormQuantile ω.2
    else stdNormQuantile (stratCoord (m n)
      ((subsetEquiv ((I₁ n)ᶜ)).symm ⟨j, Finset.mem_compl.mpr hj⟩) ω.1 ω.2)
  let Z : ∀ n, Ω n → Fin (p n) → ℝ := fun n ω j ↦ if j ∈ I₁ n then -(τ n) else W n ω j
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ by
    have := isProbabilityMeasure_unifFin (hm_pos n); have := isProbabilityMeasure_μU
    exact inferInstance
  have hη_pos : ∀ n, 0 < η n := fun n ↦ by dsimp [η]; positivity
  have hη_le : ∀ n, η n ≤ 1 / 2 := fun n ↦ by
    dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ_pos : ∀ t, 0 < δ t := fun t ↦ Real.sqrt_pos.mpr (stdGaussianSurv_pos _)
  have hδ_anti : Antitone δ := fun _ _ hxy ↦
    Real.sqrt_le_sqrt (antitone_stdGaussianSurv (Nat.cast_le.mpr (Nat.floor_mono hxy)))
  have hsqrt_le_δ : ∀ {t : ℝ}, 0 < t → Real.sqrt (stdGaussianSurv t) ≤ δ t := fun {t} ht ↦
    Real.sqrt_le_sqrt (antitone_stdGaussianSurv (Nat.floor_le ht.le))
  have hδ_le_one : ∀ t, δ t ≤ 1 := fun t ↦
    (Real.sqrt_le_sqrt (stdGaussianSurv_lt_one _).le).trans_eq Real.sqrt_one
  have hδ_two_le : δ (2 : ℝ) ≤ Real.sqrt (1 / 10) := by
    dsimp [δ]; rw [show Nat.floor (2 : ℝ) = 2 by norm_num, Nat.cast_two]
    exact Real.sqrt_le_sqrt stdGaussianSurv_two_le
  have hceil_ge4 : ∀ n, (4 : ℝ) ≤ 1 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ)) := fun n ↦ by
    have h15 : δ (n + 15 : ℝ) ≤ Real.sqrt (1 / 10) :=
      (hδ_anti (by linarith : (2 : ℝ) ≤ n + 15)).trans hδ_two_le
    have h14 : δ (n + 14 : ℝ) ≤ Real.sqrt (1 / 10) :=
      (hδ_anti (by linarith : (2 : ℝ) ≤ n + 14)).trans hδ_two_le
    have hmul : η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ) ≤ (1 / 2) * (1 / 10) := by
      have hprod := mul_le_mul h15 h14 (hδ_pos _).le (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (by norm_num)] at hprod
      calc η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ)
          = η n * (δ (n + 15 : ℝ) * δ (n + 14 : ℝ)) := mul_assoc _ _ _
        _ ≤ (1 / 2) * (1 / 10) := mul_le_mul (hη_le n) hprod
            (mul_nonneg (hδ_pos _).le (hδ_pos _).le) (by norm_num)
    have hpos : 0 < η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ) :=
      mul_pos (mul_pos (hη_pos n) (hδ_pos _)) (hδ_pos _)
    rw [one_div]; exact (by norm_num : (4 : ℝ) ≤ ((1 / 2 : ℝ) * (1 / 10))⁻¹).trans
      (inv_anti₀ hpos hmul)
  have hp_ge : ∀ n, 1 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ)) ≤ (p n : ℝ) := fun n ↦
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 4 _))
  have hp_le : ∀ n, (p n : ℝ) ≤ 2 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ)) := fun n ↦ by
    have hp_eq : p n = Nat.ceil (1 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ))) :=
      max_eq_right (Nat.ceil_mono (hceil_ge4 n) |>.trans_eq' (by norm_num))
    rw [hp_eq]
    have hlt := Nat.ceil_lt_add_one (by linarith [hceil_ge4 n] :
      0 ≤ 1 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ)))
    linarith [hceil_ge4 n, show 2 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ)) =
      1 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ)) +
        1 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ)) by ring]
  have hπ_eq : ∀ n, signalProp (p n) (I₁ n) = (p n : ℝ)⁻¹ := fun n ↦ by
    rw [signalProp_def, hI1_card n, Nat.cast_one, one_div]
  have hp_tend : Tendsto (fun n ↦ (p n : ℝ)) atTop atTop :=
    tendsto_atTop_mono hp_ge (tendsto_atTop.mpr fun M ↦ by
      refine eventually_atTop.mpr ⟨Nat.ceil (max M 0), fun n hn ↦ ?_⟩
      have hM : M ≤ (n + 2 : ℝ) := (le_max_left M 0).trans ((Nat.le_ceil _).trans
        (by exact_mod_cast (by omega : Nat.ceil (max M 0) ≤ n + 2)))
      have hle : η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ) ≤ η n := by
        have h1 := mul_le_mul_of_nonneg_left (hδ_le_one (n + 15 : ℝ)) (hη_pos n).le
        rw [mul_one] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (hδ_pos (n + 14 : ℝ)).le
        exact h2.trans ((mul_le_mul_of_nonneg_left (hδ_le_one (n + 14 : ℝ))
          (hη_pos n).le).trans_eq (mul_one _))
      have hpos : 0 < η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ) :=
        mul_pos (mul_pos (hη_pos n) (hδ_pos _)) (hδ_pos _)
      exact hM.trans (by rw [show (n + 2 : ℝ) = 1 / η n by dsimp [η]; field_simp]
                         exact one_div_le_one_div_of_le hpos hle))
  have hW_meas : ∀ n j, Measurable (fun ω : Ω n ↦ W n ω j) := fun n j ↦ by
    by_cases hj : j ∈ I₁ n
    · rw [show (fun ω : Ω n ↦ W n ω j) = stdNormQuantile ∘ Prod.snd from
        funext fun ω ↦ by simp only [W, hj, ↓reduceDIte, Function.comp_apply]]
      exact measurable_stdNormQuantile.comp measurable_snd
    · rw [show (fun ω : Ω n ↦ W n ω j) = fun ω ↦ stdNormQuantile (stratCoord (m n)
        ((subsetEquiv ((I₁ n)ᶜ)).symm ⟨j, Finset.mem_compl.mpr hj⟩) ω.1 ω.2) from
        funext fun ω ↦ by simp only [W, hj, ↓reduceDIte]]
      exact measurable_stdNormQuantile.comp
        (measurable_stratCoord_comp _ measurable_fst measurable_snd)
  have hW_law : ∀ n j, HasLaw (fun ω : Ω n ↦ W n ω j) (gaussianReal 0 1) (P n) := fun n j ↦ by
    have := isProbabilityMeasure_unifFin (hm_pos n); have := isProbabilityMeasure_μU
    by_cases hj : j ∈ I₁ n
    · refine ⟨(hW_meas n j).aemeasurable, ?_⟩
      simp only [W, hj, ↓reduceDIte, P]
      rw [← Function.comp_def stdNormQuantile Prod.snd,
        ← Measure.map_map measurable_stdNormQuantile measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, map_stdNormQuantile_μU]
    · refine ⟨(hW_meas n j).aemeasurable, ?_⟩
      simp only [W, hj, ↓reduceDIte, P]
      exact (hasLaw_stratCoord_unifFin (hm_pos n) _).map_eq
  have hE_good_compl : ∀ n, (P n).real {ω : Ω n | ω.2 ∈ Set.Ioo (η n) (1 - η n)}ᶜ = 2 * η n := by
    intro n; have := hP_prob n; have := isProbabilityMeasure_unifFin (hm_pos n)
    have := isProbabilityMeasure_μU
    have hpre : {ω : Ω n | ω.2 ∈ Set.Ioo (η n) (1 - η n)} = Prod.snd ⁻¹' Set.Ioo (η n) (1 - η n) :=
      rfl
    have hset : {ω : Ω n | ω.2 ∈ Set.Ioo (η n) (1 - η n)} =
        Set.univ ×ˢ Set.Ioo (η n) (1 - η n) := by
      ext ω; simp [Ω]
    rw [probReal_compl_eq_one_sub (hpre ▸ measurableSet_Ioo.preimage measurable_snd),
      hset, measureReal_def]; dsimp [P]
    rw [Measure.prod_prod, measure_univ, one_mul, ← measureReal_def,
      μU_real_Ioo (hη_pos n).le (by linarith [hη_le n]) (by linarith [hη_pos n])]; ring
  have hw0_eq : ∀ n (ω : Ω n) i, W n ω (subsetEnum ((I₁ n)ᶜ) i) =
      stdNormQuantile (stratCoord (m n) i ω.1 ω.2) := by
    intro n ω i
    have hne : subsetEnum ((I₁ n)ᶜ) i ∉ I₁ n := Finset.mem_compl.mp (subsetEnum_mem ((I₁ n)ᶜ) i)
    simp only [W, hne, ↓reduceDIte, subsetEquiv_symm_subsetEnum]
  have hw1_eq : ∀ n (ω : Ω n) (i : Fin (I₁ n).card), W n ω (subsetEnum (I₁ n) i) =
      stdNormQuantile (stratCoord (I₁ n).card i ⟨0, (hI1_card n) ▸ zero_lt_one⟩ ω.2) := by
    intro n ω i
    have hm_in : subsetEnum (I₁ n) i ∈ I₁ n := subsetEnum_mem (I₁ n) i
    have h0 : W n ω (subsetEnum (I₁ n) i) = stdNormQuantile ω.2 := by simp [W, hm_in]
    have hi0 : i.1 = 0 := by have hi2 := i.isLt.trans_eq (hI1_card n); omega
    rw [h0, stratCoord_def, hi0, add_zero, Nat.zero_mod, Nat.cast_zero,
      zero_add, hI1_card n, Nat.cast_one, div_one]
  refine ⟨Ω, inferInstance, P, Z, W, hP_prob, fun n ↦ by rw [hI1_card n]; exact zero_lt_one,
    fun n ↦ hm_pos n, ?_, fun t _ ↦ hδ_pos t,
    fun _ _ _ _ h ↦ hδ_anti h, fun n ↦ by rw [hπ_eq n]; positivity, ?_, ?_,
    fun _ ↦ by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; refine (isSignalMixtureModel_def (P n) (Z n) (W n) (I₁ n) (G n)).mpr
      ⟨fun j ↦ ?_, hW_meas n, hW_law n, congrArg (P n).map (funext fun ω ↦ funext fun ⟨j, hj⟩ ↦ by
        simp [Z, Finset.mem_compl.mp hj]),
      fun j hj ↦ ?_⟩
    · by_cases hjm : j ∈ I₁ n
      · simp [Z, hjm]
      · simpa [Z, hjm] using hW_meas n j
    · rw [show (fun ω : Ω n ↦ Z n ω j) = fun _ ↦ -(τ n) from funext fun ω ↦ by simp [Z, hj]]
      exact ⟨measurable_const.aemeasurable, by simp [G, (hP_prob n).measure_univ]⟩
  · simp_rw [hπ_eq]; exact tendsto_inv_atTop_zero.comp hp_tend
  · dsimp [α]
    simpa [div_eq_mul_inv, mul_comm] using (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (2 : ℝ))))).const_mul 3
  · intro n; dsimp [c₀, c]; rw [← hm_eq n]
    have hpR : (0 : ℝ) < p n := Nat.cast_pos.mpr (by have := hp4 n; omega)
    have hm_le : (m n : ℝ) ≤ (p n : ℝ) := by rw [hm_eq n]; exact_mod_cast Nat.sub_le (p n) 1
    have hmul : ∀ {k : ℕ}, 0 < k → (k : ℝ) * (2 / Real.sqrt (η n * k)) =
        2 * Real.sqrt (k / η n) := by
      intro k hk
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hsq : 0 < Real.sqrt (η n * k) := Real.sqrt_pos.mpr (mul_pos (hη_pos n) hkR)
      rw [Real.sqrt_mul (hη_pos n).le, Real.sqrt_div hkR.le]
      nth_rw 1 [← Real.sq_sqrt hkR.le]
      field_simp [hsq.ne', (Real.sqrt_pos.mpr (hη_pos n)).ne', (Real.sqrt_pos.mpr hkR).ne']
    rw [hmul (hm_pos n), show (p n : ℝ) * (4 / Real.sqrt (η n * p n)) =
        2 * ((p n : ℝ) * (2 / Real.sqrt (η n * p n))) by ring, hmul (by have := hp4 n; omega)]
    have hlt : Real.sqrt ((m n : ℝ) / η n) ≤ Real.sqrt ((p n : ℝ) / η n) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hm_le (hη_pos n).le)
    have hpos : 0 < Real.sqrt ((p n : ℝ) / η n) := Real.sqrt_pos.mpr (div_pos hpR (hη_pos n))
    linarith
  · intro n
    have hsub : {ω : Ω n | ENNReal.ofReal (c₀ n) <
        nullStat (fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)) δ} ⊆
        {ω : Ω n | ω.2 ∈ Set.Ioo (η n) (1 - η n)}ᶜ := fun ω hω hr ↦ by
      have hle : nullStat (fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)) δ ≤ ENNReal.ofReal (c₀ n) := by
        rw [nullStat_le_ofReal_iff (by dsimp [c₀]; positivity)]
        intro t ht
        refine (div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr (stdGaussianSurv_pos t))
          (hsqrt_le_δ ht)).trans ?_
        have hblk := strat_block_ratio_le (hm_pos n) ω.1 (hη_pos n) (hη_le n) hr ht
        rw [show (fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)) =
          fun i ↦ stdNormQuantile (stratCoord (m n) i ω.1 ω.2) from funext (hw0_eq n ω)]
        exact hblk.trans_eq (by dsimp [c₀]; rw [hm_eq n])
      exact absurd hle (not_le.mpr hω)
    have h23 : 2 * η n < α n := by
      dsimp [η, α]
      rw [mul_div_assoc', mul_one, div_lt_div_iff_of_pos_right (by positivity)]
      norm_num
    exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans_lt
      (by rw [hE_good_compl n]; exact h23)
  · intro n
    have hsub : {ω : Ω n | ENNReal.ofReal (c n) < nullStat (W n ω) δ} ⊆
        {ω : Ω n | ω.2 ∈ Set.Ioo (η n) (1 - η n)}ᶜ := fun ω hω hr ↦ by
      have hle : nullStat (W n ω) δ ≤ ENNReal.ofReal (c n) := by
        have htheta := stratCoord_split_nullStat_le (by have := hp4 n; omega)
          (by rw [hI1_card n]; exact zero_lt_one) (hm_pos n) ω.1
          ⟨0, by rw [hI1_card n]; exact zero_lt_one⟩ (hη_pos n) (hη_le n) hr
          (hw0_eq n ω) (hw1_eq n ω)
        rw [nullStat_le_ofReal_iff (by dsimp [c]; positivity)]
        intro t ht
        refine (div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr (stdGaussianSurv_pos t))
          (hsqrt_le_δ ht)).trans ?_
        have := (nullStat_le_ofReal_iff (by positivity)).mp htheta t ht
        rwa [thetaBoundingFun_def, ← Real.sqrt_eq_rpow] at this
      exact absurd hle (not_le.mpr hω)
    have h23 : 2 * η n < α n := by
      dsimp [η, α]
      rw [mul_div_assoc', mul_one, div_lt_div_iff_of_pos_right (by positivity)]
      norm_num
    exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans_lt
      (by rw [hE_good_compl n]; exact h23)
  · dsimp [τ]
    simpa [Nat.cast_add] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (15 : ℝ)))
  · have hmaj : Tendsto (fun n : ℕ ↦ 4 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 4 : ℝ) *
        ((n + 14 : ℝ) * Real.exp (-(1 / 4 : ℝ) * (n + 14 : ℝ)))) atTop (𝓝 0) := by
      have hexp := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 4) (by norm_num)
      simpa using (hexp.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (14 : ℝ))))).const_mul (4 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 4 : ℝ))
    refine squeeze_zero (fun n ↦ div_nonneg (mul_nonneg (by dsimp [c]; positivity)
      (hδ_pos _).le) (by rw [hπ_eq n]; positivity)) (fun n ↦ ?_) hmaj
    rw [hπ_eq n, div_inv_eq_mul]; dsimp [c]
    have hp_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr (by have := hp4 n; omega)
    have hτ_eq : τ n = (n + 15 : ℝ) := by dsimp [τ]; push_cast; rfl
    rw [hτ_eq]
    have h1 : (4 / Real.sqrt (η n * p n)) * δ (n + 15 : ℝ) * (p n : ℝ) =
        4 * Real.sqrt ((p n : ℝ) / η n) * δ (n + 15 : ℝ) := by
      rw [Real.sqrt_mul (hη_pos n).le, Real.sqrt_div hp_pos.le]
      nth_rw 2 [← Real.sq_sqrt hp_pos.le]
      field_simp [(Real.sqrt_pos.mpr (hη_pos n)).ne', (Real.sqrt_pos.mpr hp_pos).ne']
    have h2 : Real.sqrt ((p n : ℝ) / η n) * δ (n + 15 : ℝ) ≤
        Real.sqrt 2 / η n * Real.sqrt (δ (n + 15 : ℝ) / δ (n + 14 : ℝ)) := by
      have hdiv_le : (p n : ℝ) / η n ≤
          (2 / (η n ^ 2)) * (1 / (δ (n + 15 : ℝ) * δ (n + 14 : ℝ))) := by
        calc (p n : ℝ) / η n ≤ (2 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ))) / η n :=
              div_le_div_of_nonneg_right (hp_le n) (hη_pos n).le
          _ = (2 / η n ^ 2) * (1 / (δ (n + 15 : ℝ) * δ (n + 14 : ℝ))) := by ring
      have hsq : Real.sqrt ((p n : ℝ) / η n) ≤
          (Real.sqrt 2 / η n) / Real.sqrt (δ (n + 15 : ℝ) * δ (n + 14 : ℝ)) := by
        refine (Real.sqrt_le_sqrt hdiv_le).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
          Real.sqrt_sq (hη_pos n).le, Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
      have hid : (Real.sqrt 2 / η n) / Real.sqrt (δ (n + 15 : ℝ) * δ (n + 14 : ℝ)) *
          δ (n + 15 : ℝ) =
          (Real.sqrt 2 / η n) * Real.sqrt (δ (n + 15 : ℝ) / δ (n + 14 : ℝ)) := by
        have hpos15 : 0 < Real.sqrt (δ (n + 15 : ℝ)) := Real.sqrt_pos.mpr (hδ_pos _)
        have hpos14 : 0 < Real.sqrt (δ (n + 14 : ℝ)) := Real.sqrt_pos.mpr (hδ_pos _)
        rw [Real.sqrt_mul (hδ_pos _).le, Real.sqrt_div (hδ_pos _).le, div_mul_eq_mul_div,
          div_mul_eq_mul_div, div_div, div_mul_div_comm, div_eq_div_iff
            (mul_pos (hη_pos n) (mul_pos hpos15 hpos14)).ne' (mul_pos (hη_pos n) hpos14).ne']
        calc Real.sqrt 2 * δ (n + 15 : ℝ) * (η n * Real.sqrt (δ (n + 14 : ℝ)))
            = Real.sqrt 2 * (Real.sqrt (δ (n + 15 : ℝ)) * Real.sqrt (δ (n + 15 : ℝ))) *
                (η n * Real.sqrt (δ (n + 14 : ℝ))) := by rw [Real.mul_self_sqrt (hδ_pos _).le]
          _ = Real.sqrt 2 * Real.sqrt (δ (n + 15 : ℝ)) *
                (η n * (Real.sqrt (δ (n + 15 : ℝ)) * Real.sqrt (δ (n + 14 : ℝ)))) := by ring
      exact (mul_le_mul_of_nonneg_right hsq (hδ_pos _).le).trans_eq hid
    have h3 : Real.sqrt (δ (n + 15 : ℝ) / δ (n + 14 : ℝ)) ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * (n + 14 : ℝ)) := by
      have hfl15 : Nat.floor (n + 15 : ℝ) = n + 15 := by
        rw [show (n + 15 : ℝ) = ((n + 15 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      have hfl14 : Nat.floor (n + 14 : ℝ) = n + 14 := by
        rw [show (n + 14 : ℝ) = ((n + 14 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      have hδ_r : δ (n + 15 : ℝ) / δ (n + 14 : ℝ) =
          Real.sqrt (stdGaussianSurv (n + 15 : ℝ) / stdGaussianSurv (n + 14 : ℝ)) := by
        dsimp [δ]; rw [hfl15, hfl14, Real.sqrt_div (stdGaussianSurv_nonneg _)]; push_cast; rfl
      have hdiv_nn : 0 ≤ stdGaussianSurv (n + 15 : ℝ) / stdGaussianSurv (n + 14 : ℝ) :=
        div_nonneg (stdGaussianSurv_nonneg _) (stdGaussianSurv_nonneg _)
      rw [hδ_r, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hdiv_nn,
        show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
      refine (Real.rpow_le_rpow hdiv_nn (ratio_exp_sq_le n) (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
    rw [h1]
    have hη_n14 : (η n)⁻¹ ≤ (n + 14 : ℝ) := by dsimp [η]; rw [one_div, inv_inv]; linarith
    have h23 : Real.sqrt ((p n : ℝ) / η n) * δ (n + 15 : ℝ) ≤
        Real.sqrt 2 / η n * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * (n + 14 : ℝ))) :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    calc 4 * Real.sqrt ((p n : ℝ) / η n) * δ (n + 15 : ℝ)
        = 4 * (Real.sqrt ((p n : ℝ) / η n) * δ (n + 15 : ℝ)) := mul_assoc _ _ _
      _ ≤ 4 * (Real.sqrt 2 / η n * ((2 : ℝ) ^ (1 / 4 : ℝ) *
            Real.exp (-(1 / 4 : ℝ) * (n + 14 : ℝ)))) := mul_le_mul_of_nonneg_left h23 zero_le_four
      _ = 4 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 4 : ℝ) *
            ((η n)⁻¹ * Real.exp (-(1 / 4 : ℝ) * (n + 14 : ℝ))) := by ring
      _ ≤ 4 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 4 : ℝ) *
            ((n + 14 : ℝ) * Real.exp (-(1 / 4 : ℝ) * (n + 14 : ℝ))) := by
            have := Real.exp_pos (-(1 / 4 : ℝ) * (n + 14 : ℝ)); gcongr
  · simp_rw [show ∀ n, (G n).real (Set.Iic (-(τ n))) = 1 from fun n ↦ by
      simp [G, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]]
    exact tendsto_const_nhds
  · intro htend
    have hsmall : Tendsto (fun n : ℕ ↦ (2 / η n ^ 2) * (stdGaussianSurv (n + 15 : ℝ) /
        stdGaussianSurv (n + 14 : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hexp2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1 / 2) (by norm_num)
      have hmaj : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt 2 * ((n + 14 : ℝ) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * (n + 14 : ℝ)))) atTop (𝓝 0) := by
        simpa using (hexp2.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
          (tendsto_const_nhds (x := (14 : ℝ))))).const_mul (2 * Real.sqrt 2)
      refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (Real.rpow_nonneg
        (div_nonneg (stdGaussianSurv_nonneg _) (stdGaussianSurv_nonneg _)) _)) (fun n ↦ ?_) hmaj
      have hr : (stdGaussianSurv (n + 15 : ℝ) / stdGaussianSurv (n + 14 : ℝ)) ^ (1 / 2 : ℝ) ≤
          Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ) * (n + 14 : ℝ)) := by
        refine (Real.rpow_le_rpow (div_nonneg (stdGaussianSurv_nonneg _)
          (stdGaussianSurv_nonneg _)) (ratio_exp_sq_le n) (by norm_num)).trans_eq ?_
        rw [Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.sqrt_eq_rpow,
          ← Real.exp_mul]; ring_nf
      have hη2 : (η n ^ 2)⁻¹ ≤ (n + 14 : ℝ) ^ 2 := by
        dsimp [η]; rw [div_pow, one_pow, one_div, inv_inv]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hexp_pos : 0 ≤ Real.exp (-(1 / 2 : ℝ) * (n + 14 : ℝ)) := (Real.exp_pos _).le
      calc (2 / η n ^ 2) * (stdGaussianSurv (n + 15 : ℝ) /
              stdGaussianSurv (n + 14 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ 2 * (η n ^ 2)⁻¹ * (Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ) * (n + 14 : ℝ))) := by
              rw [div_eq_mul_inv]; gcongr
        _ = 2 * Real.sqrt 2 * ((η n ^ 2)⁻¹ * Real.exp (-(1 / 2 : ℝ) * (n + 14 : ℝ))) := by ring
        _ ≤ 2 * Real.sqrt 2 * ((n + 14 : ℝ) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (n + 14 : ℝ))) := by
              gcongr
    have hev_p_surv : ∀ᶠ n in atTop,
        (p n : ℝ) * stdGaussianSurv (n + 15 : ℝ) < η n := by
      filter_upwards [hsmall.eventually (gt_mem_nhds one_pos)] with n hn
      have hfl15 : Nat.floor (n + 15 : ℝ) = n + 15 := by
        rw [show (n + 15 : ℝ) = ((n + 15 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      have hfl14 : Nat.floor (n + 14 : ℝ) = n + 14 := by
        rw [show (n + 14 : ℝ) = ((n + 14 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      have h1 : (p n : ℝ) * stdGaussianSurv (n + 15 : ℝ) ≤
          (2 / η n) * (stdGaussianSurv (n + 15 : ℝ) / stdGaussianSurv (n + 14 : ℝ)) ^ (1 / 2 : ℝ) :=
        by
        have hle1 := mul_le_mul_of_nonneg_right (hp_le n) (stdGaussianSurv_nonneg (n + 15 : ℝ))
        refine hle1.trans_eq ?_
        have hδ15 : δ (n + 15 : ℝ) = Real.sqrt (stdGaussianSurv (n + 15 : ℝ)) := by
          dsimp [δ]; rw [hfl15]; push_cast; rfl
        have hδ14 : δ (n + 14 : ℝ) = Real.sqrt (stdGaussianSurv (n + 14 : ℝ)) := by
          dsimp [δ]; rw [hfl14]; push_cast; rfl
        rw [hδ15, hδ14, ← Real.sqrt_eq_rpow, Real.sqrt_div (stdGaussianSurv_nonneg _)]
        nth_rw 2 [← Real.sq_sqrt (stdGaussianSurv_nonneg (n + 15 : ℝ))]
        field_simp [(hη_pos n).ne', (Real.sqrt_pos.mpr (stdGaussianSurv_pos (n + 15 : ℝ))).ne',
          (Real.sqrt_pos.mpr (stdGaussianSurv_pos (n + 14 : ℝ))).ne']
      have hlt2 : (2 / η n) *
          (stdGaussianSurv (n + 15 : ℝ) / stdGaussianSurv (n + 14 : ℝ)) ^ (1 / 2 : ℝ) < η n := by
        have hmul := mul_lt_mul_of_pos_right hn (hη_pos n)
        have heq : (2 / η n ^ 2) *
            (stdGaussianSurv (n + 15 : ℝ) / stdGaussianSurv (n + 14 : ℝ)) ^ (1 / 2 : ℝ) * η n =
            (2 / η n) *
            (stdGaussianSurv (n + 15 : ℝ) / stdGaussianSurv (n + 14 : ℝ)) ^ (1 / 2 : ℝ) := by
          field_simp [(hη_pos n).ne']
        linarith
      exact h1.trans_lt hlt2
    have hev_le : ∀ᶠ n in atTop, (P n).real {ω : Ω n |
        (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) < hatPiDelta (Z n ω) δ (c n)} ≤ 2 * η n := by
      filter_upwards [hev_p_surv] with n hn_ps
      have hhat_le : ∀ ω : Ω n, ω.2 ∈ Set.Ioo (η n) (1 - η n) → hatPiDelta (Z n ω) δ (c n) ≤ 0 := by
        intro ω hr
        rw [hatPiDelta_def]; refine ciSup_le fun ⟨t, ht⟩ ↦ ?_
        refine div_nonpos_of_nonpos_of_nonneg ?_ (one_sub_two_mul_stdGaussianSurv_pos ht).le
        have hτ_eq : τ n = (n + 15 : ℝ) := by dsimp [τ]; push_cast; rfl
        have hp_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr (by have := hp4 n; omega)
        rcases lt_or_ge t (n + 15 : ℝ) with ht_lt | ht_ge
        · have hfl_le : Nat.floor t ≤ n + 14 := by
            have := (Nat.floor_lt ht.le).mpr (by exact_mod_cast ht_lt : t < ((n + 15 : ℕ) : ℝ))
            omega
          have hδ_ge : δ (n + 14 : ℝ) ≤ δ t := by
            dsimp [δ]
            rw [show (n + 14 : ℝ) = ((n + 14 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
            exact Real.sqrt_le_sqrt (antitone_stdGaussianSurv (by exact_mod_cast hfl_le))
          have hw0_le : empTailProp (fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)) t ≤
              2 * stdGaussianSurv t + 2 / ((p n - 1 : ℕ) : ℝ) := by
            rw [show (fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)) =
              fun i ↦ stdNormQuantile (stratCoord (m n) i ω.1 ω.2) from funext (hw0_eq n ω),
              ← hm_eq n]
            obtain ⟨hz, hd⟩ := stratCoord_block_bounds (hm_pos n) ω.1 (hη_pos n) (hη_le n) hr ht
            rcases lt_or_ge (stdGaussianSurv t) (η n / (m n : ℝ)) with hlt | hge
            · rw [hz hlt]
              exact add_nonneg (mul_nonneg zero_le_two (stdGaussianSurv_nonneg t)) (by positivity)
            · linarith [(abs_le.mp (hd hge)).2]
          have hsp := empTailProp_le_null_add_signalProp (by have := hp4 n; omega) (Z n ω) (I₁ n) t
          have hz_eq : (fun i ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i)) =
              fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i) := funext fun i ↦ by
            simp [Z, Finset.mem_compl.mp (subsetEnum_mem ((I₁ n)ᶜ) i)]
          rw [hz_eq] at hsp
          have hp0_eq : ((p n - 1 : ℕ) : ℝ) = (p n : ℝ) - 1 := by
            rw [Nat.cast_sub (by have := hp4 n; omega), Nat.cast_one]
          have h2p0 : (1 - signalProp (p n) (I₁ n)) * (2 / ((p n - 1 : ℕ) : ℝ)) +
              signalProp (p n) (I₁ n) = 3 / (p n : ℝ) := by
            rw [hπ_eq n, hp0_eq]
            have hp_ge4 : (4 : ℝ) ≤ p n := by exact_mod_cast hp4 n
            have hpm1 : (p n : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp_pos.ne', hpm1]; ring
          have hc_ge : 3 / (p n : ℝ) ≤ c n * δ (n + 14 : ℝ) := by
            have hcδ_ge : 8 ≤ c n * δ (n + 14 : ℝ) * (p n : ℝ) := by
              dsimp [c]
              have h1 : (p n : ℝ) * δ (n + 14 : ℝ) / Real.sqrt (η n * p n) =
                  Real.sqrt ((p n : ℝ) / η n) * δ (n + 14 : ℝ) := by
                rw [Real.sqrt_mul (hη_pos n).le, Real.sqrt_div hp_pos.le]
                nth_rw 1 [← Real.sq_sqrt hp_pos.le]
                field_simp [(Real.sqrt_pos.mpr (hη_pos n)).ne', (Real.sqrt_pos.mpr hp_pos).ne']
              have h2 : 2 ≤ Real.sqrt ((p n : ℝ) / η n) * δ (n + 14 : ℝ) := by
                have hlow : (4 : ℝ) ≤ (p n : ℝ) / η n * (δ (n + 14 : ℝ)) ^ 2 := by
                  have hge1 := mul_le_mul_of_nonneg_right (hp_ge n)
                    (div_nonneg (sq_nonneg (δ (n + 14 : ℝ))) (hη_pos n).le)
                  have hrat : (1 / (η n * δ (n + 15 : ℝ) * δ (n + 14 : ℝ))) *
                      ((δ (n + 14 : ℝ)) ^ 2 / η n) =
                      (δ (n + 14 : ℝ) / δ (n + 15 : ℝ)) / η n ^ 2 := by
                    field_simp [(hη_pos n).ne', (hδ_pos (n + 15 : ℝ)).ne',
                      (hδ_pos (n + 14 : ℝ)).ne']
                  have hanti : 1 ≤ δ (n + 14 : ℝ) / δ (n + 15 : ℝ) :=
                    (one_le_div (hδ_pos (n + 15 : ℝ))).mpr (hδ_anti (by linarith))
                  have hη_sq : η n ^ 2 ≤ 1 / 4 := by
                    have := hη_pos n; have := hη_le n; nlinarith
                  calc (4 : ℝ) = 1 / (1 / 4) := by norm_num
                    _ ≤ (δ (n + 14 : ℝ) / δ (n + 15 : ℝ)) / η n ^ 2 :=
                        div_le_div₀ (by positivity) hanti (sq_pos_of_pos (hη_pos n)) hη_sq
                    _ ≤ (p n : ℝ) / η n * (δ (n + 14 : ℝ)) ^ 2 := by
                        rw [← hrat]; exact hge1.trans_eq (by ring)
                have hsq := Real.sqrt_le_sqrt hlow
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
                  Real.sqrt_mul (by positivity), Real.sqrt_sq (hδ_pos _).le] at hsq
                exact hsq
              calc (8 : ℝ) = 4 * 2 := by norm_num
                _ ≤ 4 * (Real.sqrt ((p n : ℝ) / η n) * δ (n + 14 : ℝ)) := by gcongr
                _ = 4 / Real.sqrt (η n * p n) * δ (n + 14 : ℝ) * (p n : ℝ) := by
                    rw [← h1]; ring
            exact (div_le_iff₀ hp_pos).mpr (by linarith)
          have h1π : 0 ≤ 1 - signalProp (p n) (I₁ n) := sub_nonneg.mpr (signalProp_le_one _ _)
          have hcw : c n * δ (n + 14 : ℝ) ≤ c n * δ t :=
            mul_le_mul_of_nonneg_left hδ_ge (by dsimp [c]; positivity)
          have hπs : 0 ≤ signalProp (p n) (I₁ n) * (2 * stdGaussianSurv t) :=
            mul_nonneg (signalProp_nonneg _ _) (mul_nonneg zero_le_two (stdGaussianSurv_nonneg t))
          linarith [mul_le_mul_of_nonneg_left hw0_le h1π]
        · have hemp_zero : empTailProp (Z n ω) t = 0 := by
            rw [empTailProp_def]; simp only [mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero]
            right; refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hjm : j ∈ I₁ n
            · have hnot : ¬ t < |Z n ω j| := by
                simp only [Z, hjm, ↓reduceIte, hτ_eq, abs_neg,
                  abs_of_pos (by positivity : (0 : ℝ) < n + 15)]; linarith
              simp only [hnot, ↓reduceIte]
            · have hjc : j ∈ (I₁ n)ᶜ := Finset.mem_compl.mpr hjm
              let i : Fin (m n) := (subsetEquiv ((I₁ n)ᶜ)).symm ⟨j, hjc⟩
              have hZ_eq : Z n ω j = stdNormQuantile (stratCoord (m n) i ω.1 ω.2) := by
                simp only [Z, W, hjm, ↓reduceIte, ↓reduceDIte, i]
              have hsurv_lt : stdGaussianSurv t < η n / (m n : ℝ) := by
                have hm_cast : (m n : ℝ) = (p n : ℝ) - 1 := by
                  rw [hm_eq n, Nat.cast_sub (by have := hp4 n; omega), Nat.cast_one]
                have hps0 : (m n : ℝ) * stdGaussianSurv t ≤
                    (p n : ℝ) * stdGaussianSurv (n + 15 : ℝ) :=
                  mul_le_mul (by linarith [hm_cast]) (antitone_stdGaussianSurv ht_ge)
                    (stdGaussianSurv_nonneg _) hp_pos.le
                rw [mul_comm (m n : ℝ)] at hps0
                exact (lt_div_iff₀ (Nat.cast_pos.mpr (hm_pos n))).mpr (hps0.trans_lt hn_ps)
              have hv := stratCoord_mem_Ioo (hm_pos n) i ω.1 hr
              have hηm : 0 < η n / (m n : ℝ) := div_pos (hη_pos n) (Nat.cast_pos.mpr (hm_pos n))
              have hv01 : stratCoord (m n) i ω.1 ω.2 ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨lt_trans hηm hv.1, hv.2.trans (by linarith [hηm])⟩
              have hnot : ¬ t < |Z n ω j| := by
                rw [hZ_eq, abs_gt_stdNormQuantile_iff hv01]
                rintro (h1 | h2) <;> linarith [hv.1, hv.2]
              simp only [hnot, ↓reduceIte]
          rw [hemp_zero]; linarith [stdGaussianSurv_pos t, mul_nonneg (by dsimp [c]; positivity :
            0 ≤ c n) (hδ_pos t).le]
      have hsub : {ω : Ω n | (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) <
          hatPiDelta (Z n ω) δ (c n)} ⊆ {ω : Ω n | ω.2 ∈ Set.Ioo (η n) (1 - η n)}ᶜ :=
        fun ω hω hr ↦ by
          change ω.2 ∈ Set.Ioo (η n) (1 - η n) at hr
          change (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) < hatPiDelta (Z n ω) δ (c n) at hω
          have hπ_pos : 0 < signalProp (p n) (I₁ n) := by rw [hπ_eq n]; positivity
          linarith [hhat_le ω hr]
      exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans_eq (hE_good_compl n)
    have hzero : Tendsto (fun n ↦ (P n).real {ω : Ω n |
        (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) < hatPiDelta (Z n ω) δ (c n)}) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_le
        (by simpa [η] using (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
          (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).const_mul 2)
    exact one_ne_zero (tendsto_nhds_unique htend hzero)

end Papers.arxiv_2102_09053
