module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Aimar, Ivana Gómez, "Approximating the
   identity of convolution with random mean and random variance", arXiv:2101.07867v1 (2021),
   https://arxiv.org/abs/2101.07867 (published 2022, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125701). Original preprint copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07867.Defs

import Papers.arxiv_2101_07867.MaximalKernelOperator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Baire.Lemmas

/-!
# Random Mean Counterexample (`n = 1`)

Baire category construction for Zó's 1976 Theorem 4 (`arXiv:2101.07867v1`, Section 3, Theorem 3.4):
in dimension `n = 1`, when the random means `y_j` have self-similar distributions
`μ_j(B) = μ_1(j B)` (`j ≥ 1`) with `dμ_1(y) = γ(y) dy` where `γ ∈ L¹(ℝ)` is unbounded and
nondecreasing on `(0, 1)`, there exists a nonnegative integrable function `f ∈ L¹(ℝ)` such that
`limsup_{j → ∞} m_j(f)(x) = +∞` for almost every `x ∈ ℝ`. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `exists_integrable_limsup_eq_top`: Theorem 3.4 — existence of an integrable `f ≥ 0` on
  `EuclideanSpace ℝ (Fin 1)` with `limsup_{j → ∞} ∫ f(x - u) dμ_j(u) = ∞` a.e.
- `exists_integrable_meanLaw_limsup_eq_top`: probabilistic formulation via Proposition 3.1(c)
  (`meanOperator_eq_integral_meanLaw_of_scale_zero`) for random means `y_j` with `ε_j ≡ 0`.

## Source correspondence

- `main.tex`, Section 3 (lines 364–373).
-/

public section

namespace Papers.arxiv_2101_07867

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section CoordinateBridge

private noncomputable def toEuc1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private noncomputable def ofEuc1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x.ofLp 0

private lemma toEuc1_ofEuc1 (x : EuclideanSpace ℝ (Fin 1)) : toEuc1 (ofEuc1 x) = x := by
  ext i
  fin_cases i
  rfl

private lemma ofEuc1_toEuc1 (t : ℝ) : ofEuc1 (toEuc1 t) = t := rfl

private lemma ofEuc1_sub (x y : EuclideanSpace ℝ (Fin 1)) :
    ofEuc1 (x - y) = ofEuc1 x - ofEuc1 y := rfl

private lemma ofEuc1_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ofEuc1 (c • x) = c * ofEuc1 x := rfl

private lemma measurable_toEuc1 : Measurable toEuc1 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun _ ↦ measurable_id)

private lemma measurable_ofEuc1 : Measurable ofEuc1 :=
  (continuous_apply (0 : Fin 1)).measurable.comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable

private lemma measurePreserving_toEuc1 :
    MeasurePreserving toEuc1 (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma measurePreserving_ofEuc1 :
    MeasurePreserving ofEuc1 (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (volume : Measure ℝ) :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

end CoordinateBridge

section OneDimConvolution

private noncomputable def convENNReal (γ : ℝ → ℝ) (j : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, ‖h (x - u / (j : ℝ))‖ₑ * ENNReal.ofReal (γ u)

private lemma measurable_convENNReal {γ : ℝ → ℝ} (hγ : Measurable γ) (j : ℕ)
    {h : ℝ → ℝ} (hh : Measurable h) : Measurable (convENNReal γ j h) :=
  Measurable.lintegral_prod_right
    ((hh.comp (measurable_fst.sub (measurable_snd.div_const (j : ℝ)))).eNorm.mul
      (ENNReal.measurable_ofReal.comp (hγ.comp measurable_snd)))

private lemma lintegral_convENNReal {γ : ℝ → ℝ} (hγ : Measurable γ) (j : ℕ)
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫⁻ x : ℝ, convENNReal γ j h x =
      (∫⁻ z : ℝ, ‖h z‖ₑ) * ∫⁻ u : ℝ, ENNReal.ofReal (γ u) := by
  have hm : Measurable (Function.uncurry fun x u : ℝ ↦
      ‖h (x - u / (j : ℝ))‖ₑ * ENNReal.ofReal (γ u)) :=
    (hh.comp (measurable_fst.sub (measurable_snd.div_const (j : ℝ)))).eNorm.mul
      (ENNReal.measurable_ofReal.comp (hγ.comp measurable_snd))
  simp only [convENNReal]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    ∫⁻ u : ℝ, ∫⁻ x : ℝ, ‖h (x - u / (j : ℝ))‖ₑ * ENNReal.ofReal (γ u)
      = ∫⁻ u : ℝ, (∫⁻ x : ℝ, ‖h (x - u / (j : ℝ))‖ₑ) * ENNReal.ofReal (γ u) :=
        lintegral_congr fun u ↦
          lintegral_mul_const _ (hh.comp (measurable_id.sub_const (u / (j : ℝ)))).eNorm
    _ = ∫⁻ u : ℝ, (∫⁻ z : ℝ, ‖h z‖ₑ) * ENNReal.ofReal (γ u) :=
        lintegral_congr fun u ↦ by
          rw [lintegral_sub_right_eq_self (μ := volume) (fun z : ℝ ↦ ‖h z‖ₑ) (u / (j : ℝ))]
    _ = (∫⁻ z : ℝ, ‖h z‖ₑ) * ∫⁻ u : ℝ, ENNReal.ofReal (γ u) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hγ)

private lemma convENNReal_mono (γ : ℝ → ℝ) (j : ℕ) {h₁ h₂ : ℝ → ℝ}
    (hle : ∀ z, ‖h₁ z‖ₑ ≤ ‖h₂ z‖ₑ) (x : ℝ) :
    convENNReal γ j h₁ x ≤ convENNReal γ j h₂ x :=
  lintegral_mono fun u ↦ mul_le_mul_left (hle (x - u / (j : ℝ))) _

private lemma convENNReal_add_le {γ : ℝ → ℝ} (hγ : Measurable γ) (j : ℕ)
    {h h₁ h₂ : ℝ → ℝ} (hh₁ : Measurable h₁)
    (hle : ∀ z, ‖h z‖ₑ ≤ ‖h₁ z‖ₑ + ‖h₂ z‖ₑ) (x : ℝ) :
    convENNReal γ j h x ≤ convENNReal γ j h₁ x + convENNReal γ j h₂ x := by
  have hm₁ : Measurable (fun u : ℝ ↦ ‖h₁ (x - u / (j : ℝ))‖ₑ * ENNReal.ofReal (γ u)) :=
    (hh₁.comp (measurable_const.sub (measurable_id.div_const (j : ℝ)))).eNorm.mul
      (ENNReal.measurable_ofReal.comp hγ)
  calc
    convENNReal γ j h x
      ≤ ∫⁻ u : ℝ, (‖h₁ (x - u / (j : ℝ))‖ₑ + ‖h₂ (x - u / (j : ℝ))‖ₑ) *
          ENNReal.ofReal (γ u) :=
        lintegral_mono fun u ↦ mul_le_mul_left (hle (x - u / (j : ℝ))) _
    _ = ∫⁻ u : ℝ, (‖h₁ (x - u / (j : ℝ))‖ₑ * ENNReal.ofReal (γ u) +
          ‖h₂ (x - u / (j : ℝ))‖ₑ * ENNReal.ofReal (γ u)) :=
        lintegral_congr fun u ↦ add_mul _ _ _
    _ = convENNReal γ j h₁ x + convENNReal γ j h₂ x := lintegral_add_left hm₁ _

private lemma convENNReal_const_mul {γ : ℝ → ℝ} (hγ : Measurable γ) (j : ℕ)
    {c : ℝ} (hc : 0 ≤ c) {h : ℝ → ℝ} (hh : Measurable h) (x : ℝ) :
    convENNReal γ j (fun z ↦ c * h z) x = ENNReal.ofReal c * convENNReal γ j h x := by
  have hm : Measurable (fun u : ℝ ↦ ‖h (x - u / (j : ℝ))‖ₑ * ENNReal.ofReal (γ u)) :=
    (hh.comp (measurable_const.sub (measurable_id.div_const (j : ℝ)))).eNorm.mul
      (ENNReal.measurable_ofReal.comp hγ)
  simp only [convENNReal]
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun u ↦ ?_
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc, mul_assoc]

private lemma convENNReal_translate (γ : ℝ → ℝ) (j : ℕ) (h : ℝ → ℝ) (t x : ℝ) :
    convENNReal γ j (fun z ↦ h (z - t)) x = convENNReal γ j h (x - t) := by
  simp only [convENNReal, sub_right_comm]

private lemma convENNReal_congr_ae (γ : ℝ → ℝ) {j : ℕ} (hj : 1 ≤ j) {h₁ h₂ : ℝ → ℝ}
    (hae : h₁ =ᵐ[volume] h₂) (x : ℝ) :
    convENNReal γ j h₁ x = convENNReal γ j h₂ x := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨s, hs_sub, hs_meas, hs0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  let t : Set ℝ := (fun w : ℝ ↦ x - w) ⁻¹' s
  have ht_meas : MeasurableSet t := hs_meas.preimage (measurable_const.sub measurable_id)
  have ht0 : volume t = 0 := by
    calc
      volume t = ∫⁻ w : ℝ, s.indicator (fun _ ↦ 1) (x - w) :=
          (lintegral_indicator_one ht_meas).symm
      _ = ∫⁻ w : ℝ, s.indicator (fun _ ↦ 1) w :=
          lintegral_sub_left_eq_self (μ := volume) (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) x
      _ = 0 := (lintegral_indicator_one hs_meas).trans hs0
  have hpre0 : volume ((fun u : ℝ ↦ x - u / (j : ℝ)) ⁻¹' s) = 0 := by
    have hpre : ((fun u : ℝ ↦ x - u / (j : ℝ)) ⁻¹' s) = (fun u : ℝ ↦ (j : ℝ)⁻¹ * u) ⁻¹' t := by
      ext u
      simp only [Set.mem_preimage, t, div_eq_inv_mul]
    rw [hpre, Real.volume_preimage_mul_left (inv_ne_zero hj_pos.ne') t, ht0, mul_zero]
  have hae_u : ∀ᵐ u ∂(volume : Measure ℝ), h₁ (x - u / (j : ℝ)) = h₂ (x - u / (j : ℝ)) :=
    ae_iff.mpr (measure_mono_null
      (fun u (hu : h₁ (x - u / (j : ℝ)) ≠ h₂ (x - u / (j : ℝ))) ↦
        (hs_sub hu : x - u / (j : ℝ) ∈ s)) hpre0)
  refine lintegral_congr_ae ?_
  filter_upwards [hae_u] with u hu
  rw [hu]

end OneDimConvolution

section SingleBump

private lemma dyadic_harmonic_block_sum_ge (J₁ : ℕ) (hJ₁ : 1 ≤ J₁) {δ : ℝ} (hδ0 : 0 < δ) :
    ∀ r : ℕ, (r : ℝ) * (δ / 4) ≤ ∑ j ∈ Finset.Ico J₁ (2 ^ r * J₁), (δ / 2) / (j : ℝ)
  | 0 => by simp
  | r + 1 => by
    have ih := dyadic_harmonic_block_sum_ge J₁ hJ₁ hδ0 r
    let N : ℕ := 2 ^ r * J₁
    have hpow_ge : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h1 : J₁ ≤ N := Nat.le_mul_of_pos_left J₁ hpow_ge
    have hpow_eq : 2 ^ (r + 1) * J₁ = 2 * N := by
      dsimp only [N]
      rw [pow_succ', Nat.mul_assoc]
    have h2 : N ≤ 2 ^ (r + 1) * J₁ := by omega
    rw [← (Finset.Ico_union_Ico_eq_Ico h1 h2),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have hblock : δ / 4 ≤
        ∑ j ∈ Finset.Ico N (2 ^ (r + 1) * J₁), (δ / 2) / (j : ℝ) := by
      have hterm : ∀ j ∈ Finset.Ico N (2 ^ (r + 1) * J₁),
          (δ / 2) / ((2 ^ (r + 1) * J₁ : ℕ) : ℝ) ≤ (δ / 2) / (j : ℝ) := fun j hj ↦ by
        obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Ico.mp hj
        have hj_pos : (0 : ℝ) < (j : ℝ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos hpow_ge hJ₁) hj_lo)
        exact div_le_div_of_nonneg_left (by positivity) hj_pos (Nat.cast_le.mpr hj_hi.le)
      have hsum_ge := (Finset.sum_le_sum hterm).trans_eq' (by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 ^ (r + 1) * J₁ - N = N by omega])
      have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
      have hval : (N : ℝ) * ((δ / 2) / ((2 ^ (r + 1) * J₁ : ℕ) : ℝ)) = δ / 4 := by
        rw [hpow_eq]
        push_cast
        field_simp [hN_pos.ne']
        ring
      exact hval.symm.le.trans hsum_ge
    push_cast
    linarith

private lemma exists_single_bump_weak_blowup
    {γ : ℝ → ℝ}
    (hγ_mono : MonotoneOn γ (Set.Ioo 0 1)) (hγ_unbdd : ¬ BddAbove (γ '' Set.Ioo 0 1))
    {N : ℕ} (hN : 1 ≤ N) (A lam_min : ℝ) (hA : 0 < A) (hlam_min : 0 < lam_min) :
    ∃ (h : ℝ → ℝ) (E : Set ℝ) (lam : ℝ) (J₁ J₂ : ℕ),
      Measurable h ∧ (∀ z, 0 ≤ h z) ∧ (∫⁻ z, ‖h z‖ₑ = 1) ∧
      MeasurableSet E ∧ E ⊆ Set.Ioo 0 1 ∧ 0 < volume.real E ∧ volume.real E ≤ 1 ∧
      lam_min ≤ lam ∧ A ≤ lam * volume.real E ∧ N ≤ J₁ ∧ J₁ ≤ J₂ ∧
      ∀ x ∈ E, ∃ j ∈ Finset.Icc J₁ J₂, ENNReal.ofReal lam < convENNReal γ j h x := by
  let k : ℕ := Nat.ceil (8 * A) + 1
  have hk_ge : 1 ≤ k := Nat.le_add_left 1 _
  have hk_real : 8 * A ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  let M₀ : ℝ := (2 : ℝ) ^ (k + 2)
  have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨_, ⟨y₀, hy₀_mem, rfl⟩, hy₀_gt⟩ := (not_bddAbove_iff.mp hγ_unbdd) M₀
  have hy₀_pos : 0 < y₀ := hy₀_mem.1
  have hy₀_lt1 : y₀ < 1 := hy₀_mem.2
  let B₁ : ℝ := max (N : ℝ) 4
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let δ : ℝ := min ((1 - y₀) / 2) (min (1 / 4) (min (1 / (M₀ * B₁))
    (min (1 / (8 * (2 : ℝ) ^ k)) (1 / (2 * lam_min)))))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by norm_num)
      (lt_min (div_pos zero_lt_one (mul_pos hM₀_pos hB₁_pos))
        (lt_min (by positivity) (by positivity))))
  have hδ_y₀ : δ ≤ 1 - y₀ := (min_le_left _ _).trans (by linarith)
  have hδ_half : δ < 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hδ_B₁ : B₁ ≤ 1 / (M₀ * δ) := by
    have h1 : δ ≤ 1 / (M₀ * B₁) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (mul_pos hM₀_pos hB₁_pos)] at h1
    rw [le_div_iff₀ (mul_pos hM₀_pos hδ_pos)]
    linarith
  have hδ_pow : (2 : ℝ) ^ k < 1 / (4 * δ) := by
    have h1 : δ ≤ 1 / (8 * (2 : ℝ) ^ k) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity : 0 < 8 * (2 : ℝ) ^ k)] at h1
    rw [lt_div_iff₀ (by positivity : 0 < 4 * δ)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
  have hδ_lam : lam_min ≤ 1 / (2 * δ) := by
    have h1 : δ ≤ 1 / (2 * lam_min) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity : 0 < 2 * lam_min)] at h1
    rw [le_div_iff₀ (by positivity : 0 < 2 * δ)]
    linarith
  let J₁ : ℕ := Nat.ceil (1 / (M₀ * δ))
  have hJ₁_real_ge : 1 / (M₀ * δ) ≤ (J₁ : ℝ) := Nat.le_ceil _
  have hN_le_J₁ : N ≤ J₁ := Nat.cast_le.mp ((le_max_left (N : ℝ) 4).trans (hδ_B₁.trans hJ₁_real_ge))
  have h4_le_J₁ : 4 ≤ J₁ :=
    Nat.cast_le.mp ((le_max_right (N : ℝ) 4).trans (hδ_B₁.trans hJ₁_real_ge))
  have hJ₁_ge_one : 1 ≤ J₁ := by omega
  let J₂ : ℕ := 2 ^ k * J₁ - 1
  have h2pow_ge : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge
  have hJ₁_le_J₂ : J₁ ≤ J₂ := by
    have h1 : 2 * J₁ ≤ 2 ^ k * J₁ := Nat.mul_le_mul_right J₁ h2pow_ge
    dsimp only [J₂]
    omega
  let lam : ℝ := 1 / (2 * δ)
  have hlam_pos : 0 < lam := by positivity
  have hpow_J₁_lt_lam : (2 : ℝ) ^ k * (J₁ : ℝ) < lam := by
    have hceil : (J₁ : ℝ) < 1 / (M₀ * δ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM₀_eq : M₀ = 4 * (2 : ℝ) ^ k := by dsimp only [M₀]; rw [pow_add]; ring
    calc
      (2 : ℝ) ^ k * (J₁ : ℝ) < (2 : ℝ) ^ k * (1 / (M₀ * δ) + 1) :=
          mul_lt_mul_of_pos_left hceil (by positivity)
      _ = 1 / (4 * δ) + (2 : ℝ) ^ k := by
          rw [hM₀_eq]
          field_simp [hδ_pos.ne', show (2 : ℝ) ^ k ≠ 0 by positivity]
      _ < 1 / (4 * δ) + 1 / (4 * δ) := by linarith
      _ = lam := by dsimp only [lam]; ring
  let η : ℝ := δ / (4 * (2 : ℝ) ^ k * (J₁ : ℝ))
  have hη_pos : 0 < η := by positivity
  let h : ℝ → ℝ := Set.indicator (Set.Ioo (-η) 0) (fun _ ↦ η⁻¹)
  have hh_meas : Measurable h := measurable_const.indicator measurableSet_Ioo
  have hh_nonneg : ∀ z, 0 ≤ h z := Set.indicator_nonneg fun _ _ ↦ inv_nonneg.mpr hη_pos.le
  have hh_lint : ∫⁻ z : ℝ, ‖h z‖ₑ = 1 := by
    have heq : (fun z : ℝ ↦ ‖h z‖ₑ) =
        Set.indicator (Set.Ioo (-η) 0) (fun _ ↦ ENNReal.ofReal η⁻¹) := by
      ext z
      by_cases hz : z ∈ Set.Ioo (-η) 0 <;>
        simp [h, hz, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hη_pos.le)]
    rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
      show 0 - (-η) = η by ring, ← ENNReal.ofReal_mul (inv_nonneg.mpr hη_pos.le),
      inv_mul_cancel₀ hη_pos.ne', ENNReal.ofReal_one]
  let I : ℕ → Set ℝ := fun j ↦ Set.Ioo ((1 - δ) / (j : ℝ)) ((1 - δ / 2) / (j : ℝ))
  let E : Set ℝ := ⋃ j ∈ Finset.Icc J₁ J₂, I j
  have hE_meas : MeasurableSet E := Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo
  have hE_sub : E ⊆ Set.Ioo 0 1 := fun x hx ↦ by
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (hJ₁_ge_one.trans (Finset.mem_Icc.mp hj).1)
    exact ⟨lt_trans (div_pos (by linarith) (by linarith)) hxj.1,
      hxj.2.trans ((div_lt_one (by linarith)).mpr (by linarith))⟩
  have hI_disj : (Finset.Icc J₁ J₂ : Set ℕ).PairwiseDisjoint I := by
    intro j₁ hj₁ j₂ hj₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hj₂ hj₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hj₁_pos : (0 : ℝ) < (j₁ : ℝ) :=
      Nat.cast_pos.mpr (hJ₁_ge_one.trans (Finset.mem_Icc.mp hj₁).1)
    have hj₂_pos : (0 : ℝ) < (j₂ : ℝ) :=
      Nat.cast_pos.mpr (hJ₁_ge_one.trans (Finset.mem_Icc.mp hj₂).1)
    have hmul : (1 - δ) * (j₂ : ℝ) < (1 - δ / 2) * (j₁ : ℝ) := by
      have h1 := (div_lt_div_iff₀ hj₁_pos hj₂_pos).mp (hx₁.1.trans hx₂.2)
      linarith
    have hj_succ : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hj₁_lt_lam : (j₁ : ℝ) < lam := by
      have hj₁_le : (j₁ : ℝ) ≤ (J₂ : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj₁).2
      have hJ₂_lt : (J₂ : ℝ) < (2 : ℝ) ^ k * (J₁ : ℝ) := by
        dsimp only [J₂]
        have hpos_prod : 1 ≤ 2 ^ k * J₁ := by omega
        exact_mod_cast Nat.sub_lt hpos_prod zero_lt_one
      exact (hj₁_le.trans_lt hJ₂_lt).trans hpow_J₁_lt_lam
    have hprod_lt : (δ / 2) * (j₁ : ℝ) < 1 / 4 := by
      calc
        (δ / 2) * (j₁ : ℝ) < (δ / 2) * lam := mul_lt_mul_of_pos_left hj₁_lt_lam (by positivity)
        _ = 1 / 4 := by dsimp only [lam]; field_simp [hδ_pos.ne']; norm_num
    nlinarith
  have hE_vol : volume E = ENNReal.ofReal (∑ j ∈ Finset.Icc J₁ J₂, (δ / 2) / (j : ℝ)) := by
    rw [measure_biUnion_finset hI_disj fun _ _ ↦ measurableSet_Ioo,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [I]
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hE_real_eq : volume.real E = ∑ j ∈ Finset.Icc J₁ J₂, (δ / 2) / (j : ℝ) := by
    rw [Measure.real, hE_vol, ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ by positivity)]
  have hE_vol_le1 : volume.real E ≤ 1 := by
    have h1 : volume E ≤ 1 := (measure_mono hE_sub).trans_eq
      (by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one])
    rw [Measure.real]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hIcc_eq_Ico : Finset.Icc J₁ J₂ = Finset.Ico J₁ (2 ^ k * J₁) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    dsimp only [J₂]
    have hpos_prod : 1 ≤ 2 ^ k * J₁ := by omega
    omega
  have hE_real_ge : (k : ℝ) * (δ / 4) ≤ volume.real E := by
    rw [hE_real_eq, hIcc_eq_Ico]
    exact dyadic_harmonic_block_sum_ge J₁ hJ₁_ge_one hδ_pos k
  have hE_real_pos : 0 < volume.real E := lt_of_lt_of_le (by positivity) hE_real_ge
  have hA_le : A ≤ lam * volume.real E := by
    calc
      A ≤ (k : ℝ) / 8 := by linarith
      _ = (1 / (2 * δ)) * ((k : ℝ) * (δ / 4)) := by field_simp [hδ_pos.ne']; ring
      _ ≤ lam * volume.real E := mul_le_mul_of_nonneg_left hE_real_ge hlam_pos.le
  refine ⟨h, E, lam, J₁, J₂, hh_meas, hh_nonneg, hh_lint, hE_meas, hE_sub,
    hE_real_pos, hE_vol_le1, hδ_lam, hA_le, hN_le_J₁, hJ₁_le_J₂, fun x hxE ↦ ?_⟩
  obtain ⟨j, hj_mem, hxj⟩ := Set.mem_iUnion₂.mp hxE
  refine ⟨j, hj_mem, ?_⟩
  have hj_ge : J₁ ≤ j := (Finset.mem_Icc.mp hj_mem).1
  have hj_le : j ≤ J₂ := (Finset.mem_Icc.mp hj_mem).2
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (hJ₁_ge_one.trans hj_ge)
  have hj_lt_prod : (j : ℝ) < (2 : ℝ) ^ k * (J₁ : ℝ) := by
    have hpos_prod : 1 ≤ 2 ^ k * J₁ := by omega
    dsimp only [J₂] at hj_le
    exact_mod_cast (by omega : j < 2 ^ k * J₁)
  let S : Set ℝ := Set.Ioo ((j : ℝ) * x) ((j : ℝ) * (x + η))
  have hS_lower : ∀ u ∈ S, 1 - δ < u := fun u hu ↦ ((div_lt_iff₀' hj_pos).mp hxj.1).trans hu.1
  have hS_upper : ∀ u ∈ S, u < 1 := fun u hu ↦ by
    have h1 : (j : ℝ) * x < 1 - δ / 2 := (lt_div_iff₀' hj_pos).mp hxj.2
    have h2 : (j : ℝ) * η < δ / 4 := by
      calc
        (j : ℝ) * η < ((2 : ℝ) ^ k * (J₁ : ℝ)) * η := mul_lt_mul_of_pos_right hj_lt_prod hη_pos
        _ = δ / 4 := by
            dsimp only [η]
            have hden : (0 : ℝ) < (2 : ℝ) ^ k * (J₁ : ℝ) := by positivity
            field_simp [hden.ne']
    linarith [hu.2]
  have hS_conv_ge : ∀ u ∈ S,
      ENNReal.ofReal η⁻¹ * ENNReal.ofReal M₀ ≤
        ‖h (x - u / (j : ℝ))‖ₑ * ENNReal.ofReal (γ u) := fun u hu ↦ by
    have hx_sub_mem : x - u / (j : ℝ) ∈ Set.Ioo (-η) 0 :=
      ⟨by linarith [(div_lt_iff₀' hj_pos).mpr hu.2], by linarith [(lt_div_iff₀' hj_pos).mpr hu.1]⟩
    have hh_eq : ‖h (x - u / (j : ℝ))‖ₑ = ENNReal.ofReal η⁻¹ := by
      simp [h, hx_sub_mem, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hη_pos.le)]
    have hu_mem : u ∈ Set.Ioo 0 1 := ⟨lt_trans (by linarith) (hS_lower u hu), hS_upper u hu⟩
    have hγ_ge : M₀ ≤ γ u :=
      hy₀_gt.le.trans (hγ_mono hy₀_mem hu_mem (by linarith [hδ_y₀, hS_lower u hu]))
    rw [hh_eq]
    gcongr
  have hconv_ge : ENNReal.ofReal ((j : ℝ) * M₀) ≤ convENNReal γ j h x := by
    calc
      ENNReal.ofReal ((j : ℝ) * M₀)
        = ENNReal.ofReal ((j : ℝ) * η) * (ENNReal.ofReal η⁻¹ * ENNReal.ofReal M₀) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hη_pos.le),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [hη_pos.ne']
      _ = ∫⁻ _u in S, ENNReal.ofReal η⁻¹ * ENNReal.ofReal M₀ := by
          rw [setLIntegral_const, Real.volume_Ioo,
            show (j : ℝ) * (x + η) - (j : ℝ) * x = (j : ℝ) * η by ring, mul_comm]
      _ ≤ ∫⁻ u in S, ‖h (x - u / (j : ℝ))‖ₑ * ENNReal.ofReal (γ u) :=
          setLIntegral_mono' measurableSet_Ioo hS_conv_ge
      _ ≤ convENNReal γ j h x := setLIntegral_le_lintegral _ _
  have hlam_lt_jM₀ : lam < (j : ℝ) * M₀ := by
    have h1 : 1 / δ ≤ (j : ℝ) * M₀ := by
      calc
        1 / δ = (1 / (M₀ * δ)) * M₀ := by field_simp [hM₀_pos.ne', hδ_pos.ne']
        _ ≤ (j : ℝ) * M₀ :=
            mul_le_mul_of_nonneg_right (hJ₁_real_ge.trans (Nat.cast_le.mpr hj_ge)) hM₀_pos.le
    have hlam_lt : lam < 1 / δ := by
      dsimp only [lam]
      rw [div_lt_div_iff₀ (by positivity) hδ_pos]
      linarith
    exact hlam_lt.trans_le h1
  exact ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hj_pos hM₀_pos)).mpr hlam_lt_jM₀).trans_le hconv_ge

end SingleBump

section FubiniTranslates

private lemma exists_translate_measure_drop
    {K : ℕ} (hK : 1 ≤ K) {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Set.Ioo 0 1) {B : Set ℝ} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Set.Icc (-(K : ℝ)) (K : ℝ)) :
    ∃ t : ℝ, volume (B ∩ {x : ℝ | x - t ∉ E}) ≤
      ENNReal.ofReal (1 - volume.real E / (2 * (K : ℝ) + 1)) * volume B := by
  let p : ℝ := volume.real E / (2 * (K : ℝ) + 1)
  let I_t : Set ℝ := Set.Icc (-(K : ℝ) - 1) (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hI_t_len_pos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by linarith
  have hI_t_vol : volume I_t = ENNReal.ofReal (2 * (K : ℝ) + 1) := by
    dsimp only [I_t]
    rw [Real.volume_Icc]
    congr 1
    ring
  have hI_t_pos : volume I_t ≠ 0 := hI_t_vol ▸ (ENNReal.ofReal_pos.mpr hI_t_len_pos).ne'
  have hE_vol_le : volume E ≤ 1 :=
    (measure_mono hE_sub).trans_eq (by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one])
  have hE_ne_top : volume E ≠ ∞ := (hE_vol_le.trans_lt ENNReal.one_lt_top).ne
  have hE_real_le : volume.real E ≤ 1 := by
    rw [Measure.real]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hE_vol_le
  have hp_lt1 : p < 1 := by
    dsimp only [p]
    rw [div_lt_one hI_t_len_pos]
    linarith
  have hB_le : volume B ≤ ENNReal.ofReal (2 * (K : ℝ)) :=
    (measure_mono hB_sub).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
  have hB_ne_top : volume B ≠ ∞ := (hB_le.trans_lt ENNReal.ofReal_lt_top).ne
  let F : ℝ → ℝ → ℝ≥0∞ := fun t x ↦ Eᶜ.indicator (fun _ ↦ 1) (x - t)
  have hF_meas : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hE_meas.compl).comp (measurable_snd.sub measurable_fst)
  have hslice_x : ∀ x ∈ B, ∫⁻ t in I_t, F t x = ENNReal.ofReal (1 - p) * volume I_t := by
    intro x hxB
    have hxI := hB_sub hxB
    have hmeas_t : MeasurableSet {t : ℝ | x - t ∈ E} :=
      hE_meas.preimage (measurable_const.sub measurable_id)
    have hsub_t : {t : ℝ | x - t ∈ E} ⊆ I_t := fun t ht ↦
      ⟨by linarith [hxI.1, (hE_sub ht).2], by linarith [hxI.2, (hE_sub ht).1]⟩
    have hvol_hit : volume {t : ℝ | x - t ∈ E} = volume E := by
      calc
        volume {t : ℝ | x - t ∈ E} = ∫⁻ t : ℝ, E.indicator (fun _ ↦ 1) (x - t) :=
            (lintegral_indicator_one hmeas_t).symm
        _ = ∫⁻ u : ℝ, E.indicator (fun _ ↦ 1) u :=
            lintegral_sub_left_eq_self (μ := volume) (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) x
        _ = volume E := lintegral_indicator_one hE_meas
    have hLHS : ∫⁻ t in I_t, F t x = volume (I_t \ {t : ℝ | x - t ∈ E}) := by
      have h1 : ∀ t : ℝ, F t x = ({t : ℝ | x - t ∉ E}).indicator (fun _ ↦ 1) t := fun t ↦ by
        by_cases ht : x - t ∈ E <;> simp [F, ht]
      have hmeas_tc : MeasurableSet {t : ℝ | x - t ∉ E} := hmeas_t.compl
      simp_rw [h1]
      rw [setLIntegral_indicator hmeas_tc (fun _ ↦ 1), setLIntegral_one, Set.inter_comm]
      rfl
    have hE_eq : volume E = ENNReal.ofReal (volume.real E) := by
      rw [Measure.real, ENNReal.ofReal_toReal hE_ne_top]
    rw [hLHS, measure_sdiff hsub_t hmeas_t.nullMeasurableSet (hvol_hit.symm ▸ hE_ne_top),
      hvol_hit, hI_t_vol, hE_eq,
      ← ENNReal.ofReal_sub _ (show 0 ≤ volume.real E from ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    dsimp only [p]
    field_simp [hI_t_len_pos.ne']
  let g : ℝ → ℝ≥0∞ := fun t ↦ volume (B ∩ {x : ℝ | x - t ∉ E})
  have hg_eq : ∀ t : ℝ, g t = ∫⁻ x in B, F t x := fun t ↦ by
    have hmeas_x : MeasurableSet {x : ℝ | x - t ∉ E} :=
      (hE_meas.preimage (measurable_id.sub_const t)).compl
    have h1 : ∀ x : ℝ, F t x = ({x : ℝ | x - t ∉ E}).indicator (fun _ ↦ 1) x := fun x ↦ by
      by_cases hx : x - t ∈ E <;> simp [F, hx]
    simp_rw [h1]
    rw [setLIntegral_indicator hmeas_x (fun _ ↦ 1), setLIntegral_one, Set.inter_comm]
  have hg_meas : Measurable g := by
    rw [show g = fun t ↦ ∫⁻ x, F t x ∂(volume.restrict B) from funext hg_eq]
    exact Measurable.lintegral_prod_right hF_meas
  let c : ℝ≥0∞ := ENNReal.ofReal (1 - p) * volume B
  have hc_ne_top : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_ne_top
  have hI_t_ne_top : volume I_t ≠ ∞ := hI_t_vol ▸ ENNReal.ofReal_ne_top
  have hint_g : ∫⁻ t in I_t, g t = c * volume I_t := by
    calc
      ∫⁻ t in I_t, g t = ∫⁻ t in I_t, ∫⁻ x in B, F t x := lintegral_congr hg_eq
      _ = ∫⁻ x in B, ∫⁻ t in I_t, F t x := lintegral_lintegral_swap hF_meas.aemeasurable
      _ = ∫⁻ x in B, ENNReal.ofReal (1 - p) * volume I_t :=
          setLIntegral_congr_fun hB_meas hslice_x
      _ = ENNReal.ofReal (1 - p) * volume I_t * volume B := setLIntegral_const B _
      _ = c * volume I_t := by dsimp only [c]; ring
  by_contra hno
  push Not at hno
  have hle_ae : (fun _ ↦ c) ≤ᵐ[volume.restrict I_t] g :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ (hno t).le
  have hsub_zero : ∫⁻ t in I_t, (g t - c) = 0 := by
    have hconst_fin : ∫⁻ _t in I_t, c ≠ ∞ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top hc_ne_top hI_t_ne_top
    rw [MeasureTheory.lintegral_sub measurable_const hconst_fin hle_ae, hint_g,
      setLIntegral_const, tsub_self]
  have hae_zero : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ I_t → g t - c = 0 :=
    (MeasureTheory.setLIntegral_eq_zero_iff measurableSet_Icc
      (hg_meas.sub measurable_const)).mp hsub_zero
  have hae_not_mem : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ I_t := by
    filter_upwards [hae_zero] with t ht htI
    exact (tsub_pos_of_lt (hno t)).ne' (ht htI)
  exact hI_t_pos (measure_mono_null (fun t ht ↦ by exact not_not.mpr ht) hae_not_mem)

private lemma exists_translates_bad_set_le
    {K : ℕ} (hK : 1 ≤ K) {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Set.Ioo 0 1) :
    ∀ m : ℕ, ∃ t : Fin m → ℝ,
      volume (Set.Icc (-(K : ℝ)) (K : ℝ) ∩ ⋂ i : Fin m, {x : ℝ | x - t i ∉ E}) ≤
        ENNReal.ofReal ((1 - volume.real E / (2 * (K : ℝ) + 1)) ^ m * (2 * (K : ℝ)))
  | 0 => by
    refine ⟨Fin.elim0, ?_⟩
    simp only [Set.iInter_of_empty, Set.inter_univ, pow_zero, one_mul, Real.volume_Icc]
    exact le_of_eq (by congr 1; ring)
  | m + 1 => by
    obtain ⟨t, ht⟩ := exists_translates_bad_set_le hK hE_meas hE_sub m
    let p : ℝ := volume.real E / (2 * (K : ℝ) + 1)
    let B : Set ℝ := Set.Icc (-(K : ℝ)) (K : ℝ) ∩ ⋂ i : Fin m, {x : ℝ | x - t i ∉ E}
    have hB_meas : MeasurableSet B := measurableSet_Icc.inter
      (MeasurableSet.iInter fun i ↦ (hE_meas.preimage (measurable_id.sub_const (t i))).compl)
    obtain ⟨t₀, ht₀⟩ :=
      exists_translate_measure_drop hK hE_meas hE_sub hB_meas Set.inter_subset_left
    let t' : Fin (m + 1) → ℝ := Fin.cons t₀ t
    refine ⟨t', ?_⟩
    have hset_eq : Set.Icc (-(K : ℝ)) (K : ℝ) ∩
        ⋂ i : Fin (m + 1), {x : ℝ | x - t' i ∉ E} = B ∩ {x : ℝ | x - t₀ ∉ E} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ, t', Fin.cons_zero,
        Fin.cons_succ, B, Set.mem_ofPred_eq]
      tauto
    rw [hset_eq]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hE_vol_le : volume E ≤ 1 :=
      (measure_mono hE_sub).trans_eq (by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one])
    have hE_real_le : volume.real E ≤ 1 := by
      rw [Measure.real]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hE_vol_le
    have hp_le1 : p ≤ 1 := by
      dsimp only [p]
      rw [div_le_one (by linarith)]
      linarith
    calc
      volume (B ∩ {x : ℝ | x - t₀ ∉ E}) ≤ ENNReal.ofReal (1 - p) * volume B := ht₀
      _ ≤ ENNReal.ofReal (1 - p) * ENNReal.ofReal ((1 - p) ^ m * (2 * (K : ℝ))) := by gcongr
      _ = ENNReal.ofReal ((1 - p) ^ (m + 1) * (2 * (K : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by linarith), pow_succ', mul_assoc]

private lemma exists_small_l1_bad_set_lt
    {γ : ℝ → ℝ} (hγ_meas : Measurable γ)
    (hγ_mono : MonotoneOn γ (Set.Ioo 0 1)) (hγ_unbdd : ¬ BddAbove (γ '' Set.Ioo 0 1))
    {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z) ∧ (∫⁻ z : ℝ, ‖g z‖ₑ < ENNReal.ofReal ε) ∧
      volume (Set.Icc (-(K : ℝ)) (K : ℝ) \
        ⋃ (j : ℕ) (_ : N ≤ j), {x : ℝ | ENNReal.ofReal M < convENNReal γ j g x}) <
        ENNReal.ofReal (1 / ((K : ℝ) + 1)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := by linarith
  let B₀ : ℝ := 2 * (K : ℝ) * (2 * (K : ℝ) + 1) * ((K : ℝ) + 1)
  have hB₀_pos : 0 < B₀ := by positivity
  let A : ℝ := 4 * B₀ * M / ε + 1
  let lam_min : ℝ := 4 * M / ε
  obtain ⟨h, E, lam, J₁, J₂, hh_meas, hh_nonneg, hh_lint, hE_meas, hE_sub,
    hE_pos, hE_le1, hlam_min_le, hA_le, hN_le_J₁, _, hE_hit⟩ :=
    exists_single_bump_weak_blowup hγ_mono hγ_unbdd hN A lam_min
      (by positivity) (by positivity)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_min_le
  let p : ℝ := volume.real E / (2 * (K : ℝ) + 1)
  have hden_pos : 0 < 2 * (K : ℝ) + 1 := by linarith
  have hp_pos : 0 < p := div_pos hE_pos hden_pos
  have hp_lt1 : p < 1 := by dsimp only [p]; rw [div_lt_one hden_pos]; linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  let m : ℕ := Nat.ceil (B₀ / volume.real E) + 1
  obtain ⟨t, ht⟩ := exists_translates_bad_set_le hK hE_meas hE_sub m
  let g : ℝ → ℝ := fun z ↦ ∑ i : Fin m, (M / lam) * h (z - t i)
  have hg_meas : Measurable g := Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (hh_meas.comp (measurable_id.sub_const (t i)))
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg hM_pos.le hlam_pos.le) (hh_nonneg _)
  have hg_lint : ∫⁻ z : ℝ, ‖g z‖ₑ < ENNReal.ofReal ε := by
    have hnorm_sum : ∀ z : ℝ, ‖g z‖ₑ = ∑ i : Fin m, ‖(M / lam) * h (z - t i)‖ₑ := fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg z),
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          mul_nonneg (div_nonneg hM_pos.le hlam_pos.le) (hh_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
        (mul_nonneg (div_nonneg hM_pos.le hlam_pos.le) (hh_nonneg _))]
    have hterm_lint : ∀ i : Fin m,
        ∫⁻ z : ℝ, ‖(M / lam) * h (z - t i)‖ₑ = ENNReal.ofReal (M / lam) := fun i ↦ by
      have hm_i : Measurable (fun z : ℝ ↦ ‖h (z - t i)‖ₑ) :=
        (hh_meas.comp (measurable_id.sub_const (t i))).eNorm
      have heq_i : (fun z : ℝ ↦ ‖(M / lam) * h (z - t i)‖ₑ) =
          fun z : ℝ ↦ ENNReal.ofReal (M / lam) * ‖h (z - t i)‖ₑ := by
        ext z
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg hM_pos.le hlam_pos.le)]
      rw [heq_i, lintegral_const_mul _ hm_i,
        lintegral_sub_right_eq_self (μ := volume) (fun z : ℝ ↦ ‖h z‖ₑ) (t i), hh_lint, mul_one]
    have hlint_eq : ∫⁻ z : ℝ, ‖g z‖ₑ = ENNReal.ofReal ((m : ℝ) * (M / lam)) := by
      simp_rw [hnorm_sum]
      rw [lintegral_finsetSum Finset.univ
        (f := fun (i : Fin m) (z : ℝ) ↦ ‖(M / lam) * h (z - t i)‖ₑ) fun i _ ↦
          (measurable_const.mul (hh_meas.comp (measurable_id.sub_const (t i)))).eNorm]
      simp_rw [hterm_lint]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    rw [hlint_eq]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
    have hm_lt : (m : ℝ) < B₀ / volume.real E + 2 := by
      have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ B₀ / volume.real E)
      dsimp only [m]
      push_cast
      linarith
    have hterm1 : (B₀ / volume.real E) * (M / lam) < ε / 4 := by
      have hdiv : B₀ * M / A < ε / 4 := by
        have hA_gt : 4 * B₀ * M / ε < A := by dsimp only [A]; linarith
        rw [div_lt_iff₀ (by positivity : 0 < A)]
        have hmul := mul_lt_mul_of_pos_right hA_gt hε
        rw [div_mul_cancel₀ _ hε.ne'] at hmul
        linarith
      calc
        (B₀ / volume.real E) * (M / lam) = B₀ * M / (lam * volume.real E) := by ring
        _ ≤ B₀ * M / A := div_le_div_of_nonneg_left (by positivity) (by positivity) hA_le
        _ < ε / 4 := hdiv
    have hterm2 : 2 * (M / lam) ≤ ε / 2 := by
      calc
        2 * (M / lam) ≤ 2 * (M / lam_min) := by gcongr
        _ = ε / 2 := by dsimp only [lam_min]; field_simp [hM_pos.ne', hε.ne']; ring
    calc
      (m : ℝ) * (M / lam) < (B₀ / volume.real E + 2) * (M / lam) :=
          mul_lt_mul_of_pos_right hm_lt (div_pos hM_pos hlam_pos)
      _ = (B₀ / volume.real E) * (M / lam) + 2 * (M / lam) := add_mul _ _ _
      _ < ε := by linarith
  have hbad_sub :
      Set.Icc (-(K : ℝ)) (K : ℝ) \
        ⋃ (j : ℕ) (_ : N ≤ j), {x : ℝ | ENNReal.ofReal M < convENNReal γ j g x} ⊆
      Set.Icc (-(K : ℝ)) (K : ℝ) ∩ ⋂ i : Fin m, {x : ℝ | x - t i ∉ E} := by
    intro x hx
    refine ⟨hx.1, Set.mem_iInter.mpr fun i hhit ↦ hx.2 ?_⟩
    obtain ⟨j, hj_mem, hj_gt⟩ := hE_hit (x - t i) hhit
    have hj_ge : N ≤ j := hN_le_J₁.trans (Finset.mem_Icc.mp hj_mem).1
    refine Set.mem_iUnion₂.mpr ⟨j, hj_ge, ?_⟩
    have hM_lt : ENNReal.ofReal M < convENNReal γ j (fun z ↦ (M / lam) * h (z - t i)) x := by
      rw [convENNReal_translate γ j (fun u ↦ (M / lam) * h u) (t i) x,
        convENNReal_const_mul hγ_meas j (div_nonneg hM_pos.le hlam_pos.le) hh_meas]
      calc
        ENNReal.ofReal M = ENNReal.ofReal (M / lam) * ENNReal.ofReal lam := by
            rw [← ENNReal.ofReal_mul (div_nonneg hM_pos.le hlam_pos.le),
              div_mul_cancel₀ _ hlam_pos.ne']
        _ < ENNReal.ofReal (M / lam) * convENNReal γ j h (x - t i) :=
            ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (div_pos hM_pos hlam_pos)).ne'
              ENNReal.ofReal_ne_top hj_gt
    have hle_g : ∀ z : ℝ, ‖(M / lam) * h (z - t i)‖ₑ ≤ ‖g z‖ₑ := fun z ↦ by
      have hle_real : (M / lam) * h (z - t i) ≤ g z := by
        simpa [g] using Finset.single_le_sum (f := fun i' : Fin m ↦ (M / lam) * h (z - t i'))
          (fun i' _ ↦ mul_nonneg (div_nonneg hM_pos.le hlam_pos.le) (hh_nonneg _))
          (Finset.mem_univ i)
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (div_nonneg hM_pos.le hlam_pos.le) (hh_nonneg _)),
        abs_of_nonneg (hg_nonneg z)]
      exact ENNReal.ofReal_le_ofReal hle_real
    exact hM_lt.trans_le (convENNReal_mono γ j hle_g x)
  have hpow_lt : (1 - p) ^ m * (2 * (K : ℝ)) < 1 / ((K : ℝ) + 1) := by
    let q : ℝ := p / (1 - p)
    have hq_nonneg : 0 ≤ q := div_nonneg hp_pos.le h1mp_pos.le
    have hbern : 1 + (m : ℝ) * q ≤ (1 + q) ^ m := one_add_mul_le_pow (by linarith) m
    have h1q_eq : 1 + q = 1 / (1 - p) := by dsimp only [q]; field_simp [h1mp_pos.ne']; ring
    have hp_le_q : p ≤ q := le_div_self hp_pos.le h1mp_pos (by linarith)
    have hpow_inv : 1 + (m : ℝ) * p ≤ 1 / (1 - p) ^ m := by
      calc
        1 + (m : ℝ) * p ≤ 1 + (m : ℝ) * q := by gcongr
        _ ≤ (1 + q) ^ m := hbern
        _ = 1 / (1 - p) ^ m := by rw [h1q_eq, one_div_pow]
    have hmp_gt : 2 * (K : ℝ) * ((K : ℝ) + 1) < (m : ℝ) * p := by
      have hm_gt : B₀ / volume.real E < (m : ℝ) := by
        have h1 : B₀ / volume.real E ≤ (Nat.ceil (B₀ / volume.real E) : ℝ) := Nat.le_ceil _
        dsimp only [m]
        push_cast
        linarith
      calc
        2 * (K : ℝ) * ((K : ℝ) + 1) = (B₀ / volume.real E) * p := by
            dsimp only [B₀, p]; field_simp [hE_pos.ne', hden_pos.ne']
        _ < (m : ℝ) * p := mul_lt_mul_of_pos_right hm_gt hp_pos
    have h1mp_pow_le : (1 - p) ^ m ≤ 1 / (1 + (m : ℝ) * p) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := (le_div_iff₀ (pow_pos h1mp_pos m)).mp hpow_inv
      linarith
    calc
      (1 - p) ^ m * (2 * (K : ℝ))
        ≤ (1 / (1 + (m : ℝ) * p)) * (2 * (K : ℝ)) := by gcongr
      _ = (2 * (K : ℝ)) / (1 + (m : ℝ) * p) := by ring
      _ < (2 * (K : ℝ)) / (2 * (K : ℝ) * ((K : ℝ) + 1)) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
      _ = 1 / ((K : ℝ) + 1) := by field_simp [hK_pos.ne', show (K : ℝ) + 1 ≠ 0 by linarith]
  refine ⟨g, hg_meas, hg_nonneg, hg_lint, ?_⟩
  calc
    volume (Set.Icc (-(K : ℝ)) (K : ℝ) \
        ⋃ (j : ℕ) (_ : N ≤ j), {x : ℝ | ENNReal.ofReal M < convENNReal γ j g x})
      ≤ volume (Set.Icc (-(K : ℝ)) (K : ℝ) ∩ ⋂ i : Fin m, {x : ℝ | x - t i ∉ E}) :=
        measure_mono hbad_sub
    _ ≤ ENNReal.ofReal ((1 - p) ^ m * (2 * (K : ℝ))) := ht
    _ < ENNReal.ofReal (1 / ((K : ℝ) + 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hpow_lt

end FubiniTranslates

section BaireCategoryTheorem34

private def blowupOpenSet (γ : ℝ → ℝ) (K N M : ℕ) :
    Set (Lp ℝ 1 (volume : Measure ℝ)) :=
  {F | ENNReal.ofReal (2 * (K : ℝ) - 1 / ((K : ℝ) + 1)) <
    volume (Set.Icc (-(K : ℝ)) (K : ℝ) ∩
      ⋃ (j : ℕ) (_ : N ≤ j),
        {x : ℝ | ENNReal.ofReal (M : ℝ) < convENNReal γ j (F : ℝ → ℝ) x})}

private lemma isOpen_blowupOpenSet
    {γ : ℝ → ℝ} (hγ_meas : Measurable γ) (hγ_nonneg : ∀ y, 0 ≤ γ y) (hγ_int : Integrable γ)
    {K : ℕ} (hK : 1 ≤ K) (N M : ℕ) :
    IsOpen (blowupOpenSet γ K N M) := by
  rw [Metric.isOpen_iff]
  intro F hF
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  let L₀ : ℝ := 2 * (K : ℝ) - 1 / ((K : ℝ) + 1)
  have hL₀_nonneg : 0 ≤ L₀ := by
    have hinv : 1 / ((K : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    dsimp only [L₀]
    linarith
  let C : ℕ → Set ℝ := fun n ↦
    Set.Icc (-(K : ℝ)) (K : ℝ) ∩
      ⋃ j ∈ Finset.Icc N (N + n),
        {x : ℝ | ENNReal.ofReal ((M : ℝ) + 1 / ((n : ℝ) + 1)) < convENNReal γ j (F : ℝ → ℝ) x}
  have hC_mono : Monotone C := fun n₁ n₂ hle x hx ↦ by
    refine ⟨hx.1, ?_⟩
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx.2
    obtain ⟨hjN, hj_hi⟩ := Finset.mem_Icc.mp hj
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hjN, hj_hi.trans (by omega)⟩, ?_⟩
    have hcast : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
    exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans_lt hxj
  have hC_union : ⋃ n : ℕ, C n =
      Set.Icc (-(K : ℝ)) (K : ℝ) ∩
        ⋃ (j : ℕ) (_ : N ≤ j),
          {x : ℝ | ENNReal.ofReal (M : ℝ) < convENNReal γ j (F : ℝ → ℝ) x} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, C, Finset.mem_Icc]
    constructor
    · rintro ⟨n, hxK, j, ⟨hjN, _⟩, hgt⟩
      exact ⟨hxK, j, hjN,
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))).trans_lt hgt⟩
    · rintro ⟨hxK, j, hjN, hgt⟩
      have hex_k : ∃ k : ℕ,
          ENNReal.ofReal ((M : ℝ) + 1 / ((k : ℝ) + 1)) < convENNReal γ j (F : ℝ → ℝ) x := by
        by_cases htop : convENNReal γ j (F : ℝ → ℝ) x = ∞
        · exact ⟨0, htop ▸ ENNReal.ofReal_lt_top⟩
        · have hM_lt := (ENNReal.ofReal_lt_iff_lt_toReal (Nat.cast_nonneg M) htop).mp hgt
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hM_lt)
          exact ⟨k, (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).mpr (by linarith)⟩
      obtain ⟨k, hk⟩ := hex_k
      refine ⟨max k (j - N), hxK, j, ⟨hjN, by omega⟩, ?_⟩
      have hkn : (k : ℝ) + 1 ≤ ((max k (j - N) : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_max_left k (j - N)) 1
      exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans_lt hk
  have hsup : ENNReal.ofReal L₀ < ⨆ n : ℕ, volume (C n) := by
    rw [← hC_mono.measure_iUnion, hC_union]
    exact hF
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hsup
  have hCn_le : volume (C n) ≤ ENNReal.ofReal (2 * (K : ℝ)) :=
    (measure_mono Set.inter_subset_left).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
  have hCn_ne_top : volume (C n) ≠ ∞ := (hCn_le.trans_lt ENNReal.ofReal_lt_top).ne
  let η₀ : ℝ := (volume (C n)).toReal - L₀
  have hη₀_pos : 0 < η₀ := by
    have hL₀_lt := (ENNReal.ofReal_lt_iff_lt_toReal hL₀_nonneg hCn_ne_top).mp hn
    dsimp only [η₀]
    linarith
  have hCn_eq : volume (C n) = ENNReal.ofReal (L₀ + η₀) := by
    rw [show L₀ + η₀ = (volume (C n)).toReal by dsimp only [η₀]; ring,
      ENNReal.ofReal_toReal hCn_ne_top]
  let I_γ : ℝ≥0∞ := ∫⁻ u : ℝ, ENNReal.ofReal (γ u)
  have hI_γ_ne_top : I_γ ≠ ∞ := by
    have heq : I_γ = ∫⁻ u : ℝ, ‖γ u‖ₑ := lintegral_congr fun u ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hγ_nonneg u)]
    exact heq ▸ hγ_int.2.ne
  let δ₀ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let r : ℝ := η₀ * δ₀ / (2 * ((n + 1 : ℕ) : ℝ) * (I_γ.toReal + 1))
  refine ⟨r, by positivity, fun F₀ hF₀ ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hF₀
  have hF_meas : Measurable (F : ℝ → ℝ) := (Lp.stronglyMeasurable F).measurable
  have hF₀_meas : Measurable (F₀ : ℝ → ℝ) := (Lp.stronglyMeasurable F₀).measurable
  have hdiff_meas : Measurable (fun z : ℝ ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) :=
    hF_meas.sub hF₀_meas
  have hdiff_lint : ∫⁻ z : ℝ, ‖(F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z‖ₑ ≤ ENNReal.ofReal r := by
    have hae_sub := Lp.coeFn_sub F F₀
    have hnorm_eq : ENNReal.ofReal ‖F - F₀‖ =
        ∫⁻ z : ℝ, ‖(F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z‖ₑ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
        eLpNorm_one_eq_lintegral_eNorm (Lp.stronglyMeasurable _).aestronglyMeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_sub] with z hz
      rw [hz, Pi.sub_apply]
    exact hnorm_eq ▸ ENNReal.ofReal_le_ofReal hF₀.le
  let Bad : Set ℝ := ⋃ j ∈ Finset.Icc N (N + n),
    {x : ℝ | ENNReal.ofReal δ₀ < convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x}
  have hBad_lt : volume Bad < ENNReal.ofReal η₀ := by
    have hmarkov : ∀ j ∈ Finset.Icc N (N + n),
        volume {x : ℝ | ENNReal.ofReal δ₀ <
          convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x} ≤
          ENNReal.ofReal (r / δ₀) * I_γ := fun j _ ↦ by
      have hm_conv := measurable_convENNReal hγ_meas j hdiff_meas
      have h1 : ENNReal.ofReal δ₀ *
          volume {x : ℝ | ENNReal.ofReal δ₀ <
            convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x} ≤
          ∫⁻ x : ℝ, convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x := by
        calc
          ENNReal.ofReal δ₀ *
              volume {x : ℝ | ENNReal.ofReal δ₀ <
                convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x}
            ≤ ENNReal.ofReal δ₀ *
                volume {x : ℝ | ENNReal.ofReal δ₀ ≤
                  convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x} := by
                gcongr
                exact le_of_lt
          _ ≤ ∫⁻ x : ℝ, convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x :=
              mul_meas_ge_le_lintegral₀ hm_conv.aemeasurable _
      have h2 : ∫⁻ x : ℝ, convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x ≤
          ENNReal.ofReal r * I_γ := by
        rw [lintegral_convENNReal hγ_meas j hdiff_meas]
        gcongr
      have hle_div :
          volume {x : ℝ | ENNReal.ofReal δ₀ <
            convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x} ≤
            (ENNReal.ofReal r * I_γ) / ENNReal.ofReal δ₀ := by
        refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hδ₀_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
        rw [mul_comm]
        exact h1.trans h2
      refine hle_div.trans_eq ?_
      rw [ENNReal.div_eq_inv_mul, ← mul_assoc]
      congr 1
      rw [ENNReal.ofReal_div_of_pos hδ₀_pos, ENNReal.div_eq_inv_mul, mul_comm]
    have hI_γ_eq : I_γ = ENNReal.ofReal I_γ.toReal := (ENNReal.ofReal_toReal hI_γ_ne_top).symm
    have hprod_le : ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (r / δ₀) * I_γ) ≤
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (r / δ₀ * (I_γ.toReal + 1))) := by
      nth_rw 1 [hI_γ_eq]
      rw [← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (div_nonneg (by positivity) hδ₀_pos.le),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr
      linarith
    calc
      volume Bad ≤ ∑ j ∈ Finset.Icc N (N + n),
          volume {x : ℝ | ENNReal.ofReal δ₀ <
            convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc N (N + n), ENNReal.ofReal (r / δ₀) * I_γ := Finset.sum_le_sum hmarkov
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (r / δ₀) * I_γ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show N + n + 1 - N = n + 1 by omega]
      _ ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (r / δ₀ * (I_γ.toReal + 1))) := hprod_le
      _ < ENNReal.ofReal η₀ := by
          refine (ENNReal.ofReal_lt_ofReal_iff hη₀_pos).mpr ?_
          have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (I_γ.toReal + 1) := by positivity
          have hhalf : ((n + 1 : ℕ) : ℝ) * (r / δ₀ * (I_γ.toReal + 1)) = η₀ / 2 := by
            dsimp only [r]
            field_simp [hδ₀_pos.ne', hden.ne']
          rw [hhalf]
          linarith
  let T₀ : Set ℝ := Set.Icc (-(K : ℝ)) (K : ℝ) ∩
    ⋃ (j : ℕ) (_ : N ≤ j), {x : ℝ | ENNReal.ofReal (M : ℝ) < convENNReal γ j (F₀ : ℝ → ℝ) x}
  have hCn_sub : C n ⊆ T₀ ∪ Bad := fun x hxC ↦ by
    by_cases hxBad : x ∈ Bad
    · exact Or.inr hxBad
    · left
      obtain ⟨hxK, hxU⟩ := hxC
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxU
      refine ⟨hxK, Set.mem_iUnion₂.mpr ⟨j, (Finset.mem_Icc.mp hj).1, ?_⟩⟩
      have hbad_le : convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x ≤
          ENNReal.ofReal δ₀ := by
        by_contra hlt
        simp only [not_le] at hlt
        exact hxBad (Set.mem_iUnion₂.mpr ⟨j, hj, hlt⟩)
      have htri : convENNReal γ j (F : ℝ → ℝ) x ≤
          convENNReal γ j (F₀ : ℝ → ℝ) x +
            convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x := by
        refine convENNReal_add_le hγ_meas j hF₀_meas (fun z ↦ ?_) x
        calc
          ‖(F : ℝ → ℝ) z‖ₑ = ‖(F₀ : ℝ → ℝ) z + ((F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z)‖ₑ := by
              congr 1; ring
          _ ≤ ‖(F₀ : ℝ → ℝ) z‖ₑ + ‖(F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z‖ₑ := eNorm_add_le _ _
      by_contra hF₀_le
      simp only [Set.mem_ofPred_eq, not_lt] at hF₀_le
      have hsum_le : convENNReal γ j (F : ℝ → ℝ) x ≤ ENNReal.ofReal ((M : ℝ) + δ₀) := by
        calc
          convENNReal γ j (F : ℝ → ℝ) x
            ≤ convENNReal γ j (F₀ : ℝ → ℝ) x +
                convENNReal γ j (fun z ↦ (F : ℝ → ℝ) z - (F₀ : ℝ → ℝ) z) x := htri
          _ ≤ ENNReal.ofReal (M : ℝ) + ENNReal.ofReal δ₀ := add_le_add hF₀_le hbad_le
          _ = ENNReal.ofReal ((M : ℝ) + δ₀) :=
              (ENNReal.ofReal_add (Nat.cast_nonneg M) hδ₀_pos.le).symm
      exact not_lt.mpr hsum_le hxj
  change F₀ ∈ blowupOpenSet γ K N M
  by_contra hT₀_le
  simp only [blowupOpenSet, Set.mem_ofPred_eq, not_lt] at hT₀_le
  have hlt : volume (C n) < ENNReal.ofReal (L₀ + η₀) := by
    calc
      volume (C n) ≤ volume (T₀ ∪ Bad) := measure_mono hCn_sub
      _ ≤ volume T₀ + volume Bad := measure_union_le _ _
      _ < ENNReal.ofReal L₀ + ENNReal.ofReal η₀ :=
          ENNReal.add_lt_add_of_le_of_lt (hT₀_le.trans_lt ENNReal.ofReal_lt_top).ne hT₀_le hBad_lt
      _ = ENNReal.ofReal (L₀ + η₀) := (ENNReal.ofReal_add hL₀_nonneg hη₀_pos.le).symm
  exact (ne_of_lt hlt) hCn_eq

private lemma dense_blowupOpenSet
    {γ : ℝ → ℝ} (hγ_meas : Measurable γ)
    (hγ_mono : MonotoneOn γ (Set.Ioo 0 1)) (hγ_unbdd : ¬ BddAbove (γ '' Set.Ioo 0 1))
    {K N M : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    Dense (blowupOpenSet γ K N M) := by
  rw [Metric.dense_iff]
  intro F₀ ε hε
  obtain ⟨g, hg_meas, hg_nonneg, hg_lint, hbad_lt⟩ :=
    exists_small_l1_bad_set_lt hγ_meas hγ_mono hγ_unbdd hK hN (Nat.one_le_cast.mpr hM) hε
  have hF₀_meas : Measurable (F₀ : ℝ → ℝ) := (Lp.stronglyMeasurable F₀).measurable
  let h₀ : ℝ → ℝ := fun z ↦ if 0 ≤ (F₀ : ℝ → ℝ) z then g z else -(g z)
  have hh₀_meas : Measurable h₀ :=
    Measurable.ite (measurableSet_le measurable_const hF₀_meas) hg_meas hg_meas.neg
  have hh₀_enorm : ∀ z : ℝ, ‖h₀ z‖ₑ = ‖g z‖ₑ := fun z ↦ by
    dsimp only [h₀]
    split_ifs <;> simp
  have hh₀_memLp : MemLp h₀ 1 (volume : Measure ℝ) := by
    rw [memLp_one_iff_integrable]
    refine ⟨hh₀_meas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    simp_rw [hh₀_enorm]
    exact hg_lint.trans ENNReal.ofReal_lt_top
  let H₀ : Lp ℝ 1 (volume : Measure ℝ) := hh₀_memLp.toLp h₀
  let F : Lp ℝ 1 (volume : Measure ℝ) := F₀ + H₀
  have hdist : F ∈ Metric.ball F₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm, show F - F₀ = H₀ from add_sub_cancel_left F₀ H₀,
      Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.stronglyMeasurable H₀).aestronglyMeasurable]
    have hlint_H₀ : ∫⁻ z : ℝ, ‖(H₀ : ℝ → ℝ) z‖ₑ = ∫⁻ z : ℝ, ‖g z‖ₑ := by
      calc
        ∫⁻ z : ℝ, ‖(H₀ : ℝ → ℝ) z‖ₑ = ∫⁻ z : ℝ, ‖h₀ z‖ₑ := by
            refine lintegral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp hh₀_memLp] with z hz
            rw [hz]
        _ = ∫⁻ z : ℝ, ‖g z‖ₑ := lintegral_congr hh₀_enorm
    rw [hlint_H₀]
    exact ENNReal.toReal_lt_of_lt_ofReal hg_lint
  have hae_F : (F : ℝ → ℝ) =ᵐ[volume] (fun z : ℝ ↦ (F₀ : ℝ → ℝ) z + h₀ z) := by
    filter_upwards [Lp.coeFn_add F₀ H₀, MemLp.coeFn_toLp hh₀_memLp] with z hz1 hz2
    rw [hz1, Pi.add_apply, hz2]
  have hg_le_sum : ∀ z : ℝ, ‖g z‖ₑ ≤ ‖(F₀ : ℝ → ℝ) z + h₀ z‖ₑ := fun z ↦ by
    dsimp only [h₀]
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg z)]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with h0
    · rw [abs_of_nonneg (add_nonneg h0 (hg_nonneg z))]
      linarith
    · push Not at h0
      rw [abs_of_nonpos (by linarith [hg_nonneg z])]
      linarith
  let U_F : Set ℝ :=
    ⋃ (j : ℕ) (_ : N ≤ j), {x : ℝ | ENNReal.ofReal (M : ℝ) < convENNReal γ j (F : ℝ → ℝ) x}
  have hU_F_meas : MeasurableSet U_F := MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_lt measurable_const
      (measurable_convENNReal hγ_meas j (Lp.stronglyMeasurable F).measurable)
  have hdiff_sub : Set.Icc (-(K : ℝ)) (K : ℝ) \ U_F ⊆
      Set.Icc (-(K : ℝ)) (K : ℝ) \
        ⋃ (j : ℕ) (_ : N ≤ j), {x : ℝ | ENNReal.ofReal (M : ℝ) < convENNReal γ j g x} := by
    intro x hx
    refine ⟨hx.1, fun hxg ↦ hx.2 ?_⟩
    obtain ⟨j, hjN, hxj⟩ := Set.mem_iUnion₂.mp hxg
    refine Set.mem_iUnion₂.mpr ⟨j, hjN, ?_⟩
    change ENNReal.ofReal (M : ℝ) < convENNReal γ j (F : ℝ → ℝ) x
    exact hxj.trans_le ((convENNReal_mono γ j hg_le_sum x).trans_eq
      (convENNReal_congr_ae γ (hN.trans hjN) hae_F.symm x))
  have hbad_F_lt : volume (Set.Icc (-(K : ℝ)) (K : ℝ) \ U_F) <
      ENNReal.ofReal (1 / ((K : ℝ) + 1)) := (measure_mono hdiff_sub).trans_lt hbad_lt
  have hF_mem : F ∈ blowupOpenSet γ K N M := by
    have hsplit : ENNReal.ofReal (2 * (K : ℝ)) =
        volume (Set.Icc (-(K : ℝ)) (K : ℝ) ∩ U_F) +
          volume (Set.Icc (-(K : ℝ)) (K : ℝ) \ U_F) := by
      have hvol_icc : volume (Set.Icc (-(K : ℝ)) (K : ℝ)) = ENNReal.ofReal (2 * (K : ℝ)) := by
        rw [Real.volume_Icc]; congr 1; ring
      exact hvol_icc ▸ (measure_inter_add_sdiff _ hU_F_meas).symm
    have hdiff_eq : ENNReal.ofReal (2 * (K : ℝ) - 1 / ((K : ℝ) + 1)) +
        ENNReal.ofReal (1 / ((K : ℝ) + 1)) = ENNReal.ofReal (2 * (K : ℝ)) := by
      rw [← ENNReal.ofReal_add (by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
        have : 1 / ((K : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith) (by positivity)]
      congr 1
      ring
    by_contra hle
    simp only [blowupOpenSet, Set.mem_ofPred_eq, not_lt] at hle
    have hsum_lt : volume (Set.Icc (-(K : ℝ)) (K : ℝ) ∩ U_F) +
        volume (Set.Icc (-(K : ℝ)) (K : ℝ) \ U_F) < ENNReal.ofReal (2 * (K : ℝ)) := by
      calc
        volume (Set.Icc (-(K : ℝ)) (K : ℝ) ∩ U_F) + volume (Set.Icc (-(K : ℝ)) (K : ℝ) \ U_F)
          < ENNReal.ofReal (2 * (K : ℝ) - 1 / ((K : ℝ) + 1)) +
              ENNReal.ofReal (1 / ((K : ℝ) + 1)) :=
            ENNReal.add_lt_add_of_le_of_lt (hle.trans_lt ENNReal.ofReal_lt_top).ne hle hbad_F_lt
        _ = ENNReal.ofReal (2 * (K : ℝ)) := hdiff_eq
    exact (ne_of_lt hsum_lt) hsplit.symm
  exact ⟨F, hdist, hF_mem⟩

private lemma exists_oneDim_integrable_limsup_eq_top
    {γ : ℝ → ℝ} (hγ_meas : Measurable γ) (hγ_nonneg : ∀ y, 0 ≤ γ y) (hγ_int : Integrable γ)
    (hγ_mono : MonotoneOn γ (Set.Ioo 0 1)) (hγ_unbdd : ¬ BddAbove (γ '' Set.Ioo 0 1)) :
    ∃ f₁ : ℝ → ℝ, Measurable f₁ ∧ (∀ x, 0 ≤ f₁ x) ∧ Integrable f₁ ∧
      ∀ᵐ x : ℝ, ∀ (M : ℝ) (N : ℕ), ∃ j ≥ max N 1, ENNReal.ofReal M < convENNReal γ j f₁ x := by
  let V : ℕ × ℕ × ℕ → Set (Lp ℝ 1 (volume : Measure ℝ)) :=
    fun p ↦ blowupOpenSet γ (p.1 + 1) (p.2.1 + 1) (p.2.2 + 1)
  have hdense : Dense (⋂ p : ℕ × ℕ × ℕ, V p) :=
    dense_iInter_of_isOpen
      (fun p ↦ isOpen_blowupOpenSet hγ_meas hγ_nonneg hγ_int (Nat.le_add_left 1 p.1)
        (p.2.1 + 1) (p.2.2 + 1))
      (fun p ↦ dense_blowupOpenSet hγ_meas hγ_mono hγ_unbdd (Nat.le_add_left 1 p.1)
        (Nat.le_add_left 1 p.2.1) (Nat.le_add_left 1 p.2.2))
  obtain ⟨F, hF_mem⟩ := hdense.nonempty
  let f₁ : ℝ → ℝ := fun x ↦ ‖(F : ℝ → ℝ) x‖
  have hf₁_meas : Measurable f₁ := (Lp.stronglyMeasurable F).measurable.norm
  have hf₁_nonneg : ∀ x : ℝ, 0 ≤ f₁ x := fun _ ↦ norm_nonneg _
  have hf₁_int : Integrable f₁ := (memLp_one_iff_integrable.mp (Lp.memLp F)).norm
  have hconv_eq : ∀ (j : ℕ) (x : ℝ), convENNReal γ j f₁ x = convENNReal γ j (F : ℝ → ℝ) x :=
    fun j x ↦ lintegral_congr fun u ↦ by dsimp only [f₁]; rw [eNorm_norm]
  have hae_NM : ∀ (N₀ M₀ : ℕ), 1 ≤ N₀ → 1 ≤ M₀ →
      ∀ᵐ x : ℝ, ∃ j ≥ N₀, ENNReal.ofReal (M₀ : ℝ) < convENNReal γ j f₁ x := by
    intro N₀ M₀ hN₀ hM₀
    let Good : Set ℝ :=
      ⋃ (j : ℕ) (_ : N₀ ≤ j), {x : ℝ | ENNReal.ofReal (M₀ : ℝ) < convENNReal γ j f₁ x}
    have hGood_meas : MeasurableSet Good := MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦
        measurableSet_lt measurable_const (measurable_convENNReal hγ_meas j hf₁_meas)
    have hbad_zero_ball : ∀ R : ℕ, 1 ≤ R → volume (Set.Icc (-(R : ℝ)) (R : ℝ) \ Good) = 0 := by
      intro R hR
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
      rw [zero_add]
      by_cases hε_top : ε = ∞
      · rw [hε_top]
        exact le_top
      have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε_real
      let K : ℕ := max R (K₀ + 1)
      have hKR : R ≤ K := le_max_left R (K₀ + 1)
      have hK_ge : 1 ≤ K := hR.trans hKR
      have hp_mem : F ∈ V (K - 1, N₀ - 1, M₀ - 1) := Set.mem_iInter.mp hF_mem _
      have hV_eq : V (K - 1, N₀ - 1, M₀ - 1) = blowupOpenSet γ K N₀ M₀ := by
        dsimp only [V]
        rw [Nat.sub_add_cancel hK_ge, Nat.sub_add_cancel hN₀, Nat.sub_add_cancel hM₀]
      rw [hV_eq] at hp_mem
      have hGood_eq : Good = ⋃ (j : ℕ) (_ : N₀ ≤ j),
          {x : ℝ | ENNReal.ofReal (M₀ : ℝ) < convENNReal γ j (F : ℝ → ℝ) x} := by
        ext x
        simp [Good, hconv_eq]
      change ENNReal.ofReal (2 * (K : ℝ) - 1 / ((K : ℝ) + 1)) <
        volume (Set.Icc (-(K : ℝ)) (K : ℝ) ∩
          ⋃ (j : ℕ) (_ : N₀ ≤ j),
            {x : ℝ | ENNReal.ofReal (M₀ : ℝ) < convENNReal γ j (F : ℝ → ℝ) x}) at hp_mem
      rw [← hGood_eq] at hp_mem
      have hvol_icc : volume (Set.Icc (-(K : ℝ)) (K : ℝ)) = ENNReal.ofReal (2 * (K : ℝ)) := by
        rw [Real.volume_Icc]; congr 1; ring
      have hsplit : ENNReal.ofReal (2 * (K : ℝ)) =
          volume (Set.Icc (-(K : ℝ)) (K : ℝ) ∩ Good) +
            volume (Set.Icc (-(K : ℝ)) (K : ℝ) \ Good) :=
        hvol_icc ▸ (measure_inter_add_sdiff _ hGood_meas).symm
      have hGood_inter_lt : volume (Set.Icc (-(K : ℝ)) (K : ℝ) ∩ Good) < ∞ :=
        (measure_mono Set.inter_subset_left).trans_lt (hvol_icc ▸ ENNReal.ofReal_lt_top)
      have hrem_K_lt : volume (Set.Icc (-(K : ℝ)) (K : ℝ) \ Good) <
          ENNReal.ofReal (1 / ((K : ℝ) + 1)) := by
        have hdiff_eq : ENNReal.ofReal (2 * (K : ℝ) - 1 / ((K : ℝ) + 1)) +
            ENNReal.ofReal (1 / ((K : ℝ) + 1)) = ENNReal.ofReal (2 * (K : ℝ)) := by
          rw [← ENNReal.ofReal_add (by
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_ge
            have : 1 / ((K : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            linarith) (by positivity)]
          congr 1
          ring
        by_contra hle
        push Not at hle
        have hlt_bad : ENNReal.ofReal (2 * (K : ℝ)) <
            volume (Set.Icc (-(K : ℝ)) (K : ℝ) ∩ Good) +
              volume (Set.Icc (-(K : ℝ)) (K : ℝ) \ Good) :=
          hdiff_eq ▸ ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hp_mem hle
        exact (ne_of_lt hlt_bad) hsplit
      have hsub_R : Set.Icc (-(R : ℝ)) (R : ℝ) \ Good ⊆ Set.Icc (-(K : ℝ)) (K : ℝ) \ Good :=
        fun x hx ↦ by
          have hKR_real : (R : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hKR
          exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
      have hε_bound : ENNReal.ofReal (1 / ((K : ℝ) + 1)) ≤ ε := by
        have hK₀_le : (K₀ : ℝ) + 1 ≤ (K : ℝ) + 1 := by
          have h1 : (K₀ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast le_max_right R (K₀ + 1)
          linarith
        calc
          ENNReal.ofReal (1 / ((K : ℝ) + 1)) ≤ ENNReal.ofReal ε.toReal :=
              ENNReal.ofReal_le_ofReal
                ((one_div_le_one_div_of_le (by positivity) hK₀_le).trans hK₀.le)
          _ = ε := ENNReal.ofReal_toReal hε_top
      exact ((measure_mono hsub_R).trans hrem_K_lt.le).trans hε_bound
    have hbad_univ : volume (Set.univ \ Good) = 0 := by
      have hcov : Set.univ \ Good ⊆
          ⋃ R : ℕ, (Set.Icc (-((R + 1 : ℕ) : ℝ)) ((R + 1 : ℕ) : ℝ) \ Good) := fun x hx ↦ by
        obtain ⟨R, hR⟩ := exists_nat_gt |x|
        refine Set.mem_iUnion.mpr ⟨R, ⟨⟨?_, ?_⟩, hx.2⟩⟩ <;>
          [have := neg_le_of_abs_le hR.le; have := le_of_abs_le hR.le] <;>
          push_cast <;> linarith
      exact measure_mono_null hcov
        (measure_iUnion_null fun R ↦ hbad_zero_ball (R + 1) (Nat.le_add_left 1 R))
    have hcompl : {x : ℝ | ¬ ∃ j ≥ N₀, ENNReal.ofReal (M₀ : ℝ) < convENNReal γ j f₁ x} =
        Set.univ \ Good := by
      ext x
      simp [Good]
    rw [← hcompl] at hbad_univ
    exact ae_iff.mpr hbad_univ
  have hae_all : ∀ᵐ x : ℝ, ∀ (N₀ M₀ : ℕ),
      ∃ j ≥ N₀ + 1, ENNReal.ofReal ((M₀ + 1 : ℕ) : ℝ) < convENNReal γ j f₁ x :=
    ae_all_iff.mpr fun N₀ ↦ ae_all_iff.mpr fun M₀ ↦
      hae_NM (N₀ + 1) (M₀ + 1) (Nat.le_add_left 1 N₀) (Nat.le_add_left 1 M₀)
  refine ⟨f₁, hf₁_meas, hf₁_nonneg, hf₁_int, ?_⟩
  filter_upwards [hae_all] with x hx M N
  let M₀ : ℕ := Nat.ceil (max M 1)
  obtain ⟨j, hj_ge, hj_lt⟩ := hx (max N 1 - 1) M₀
  refine ⟨j, by omega, ?_⟩
  have hM_le : M ≤ ((M₀ + 1 : ℕ) : ℝ) := by
    have h1 := (le_max_left M 1).trans (Nat.le_ceil _)
    have h2 : (M₀ : ℝ) ≤ ((M₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact h1.trans h2
  exact (ENNReal.ofReal_le_ofReal hM_le).trans_lt hj_lt

private lemma exists_measurable_integrable_limsup_eq_top
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    (hself : ∀ j : ℕ, 1 ≤ j →
      (μ j : Measure (EuclideanSpace ℝ (Fin 1))) =
        (μ 1 : Measure (EuclideanSpace ℝ (Fin 1))).map (fun y ↦ ((j : ℝ))⁻¹ • y))
    {γ : ℝ → ℝ} (hγ_meas : Measurable γ) (hγ_nonneg : ∀ y, 0 ≤ γ y) (hγ_int : Integrable γ)
    (hμ1 : (μ 1 : Measure (EuclideanSpace ℝ (Fin 1))) =
      volume.withDensity
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (γ (y.ofLp 0))))
    (hγ_mono : MonotoneOn γ (Set.Ioo 0 1))
    (hγ_unbdd : ¬ BddAbove (γ '' Set.Ioo 0 1)) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      Measurable f ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧
      ∀ᵐ x : EuclideanSpace ℝ (Fin 1),
        (∀ j : ℕ, 1 ≤ j → Integrable (fun u ↦ f (x - u)) (μ j : Measure _)) ∧
        ∀ (M : ℝ) (N : ℕ), ∃ j ≥ N, M < ∫ u, f (x - u) ∂(μ j : Measure _) := by
  obtain ⟨f₁, hf₁_meas, hf₁_nonneg, hf₁_int, hf₁_ae⟩ :=
    exists_oneDim_integrable_limsup_eq_top hγ_meas hγ_nonneg hγ_int hγ_mono hγ_unbdd
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ f₁ (ofEuc1 x)
  have hf_meas : Measurable f := hf₁_meas.comp measurable_ofEuc1
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ hf₁_nonneg (ofEuc1 x)
  have hf_int : Integrable f volume :=
    measurePreserving_ofEuc1.integrable_comp_of_integrable hf₁_int
  have hlint_eq : ∀ {j : ℕ} (hj : 1 ≤ j) (x : EuclideanSpace ℝ (Fin 1)),
      ∫⁻ u : EuclideanSpace ℝ (Fin 1), ‖f (x - u)‖ₑ ∂(μ j : Measure _) =
        convENNReal γ j f₁ (ofEuc1 x) := fun {j} hj x ↦ by
    have hmeas_u : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ ‖f (x - u)‖ₑ) :=
      (hf_meas.comp (measurable_const.sub measurable_id)).eNorm
    have hmeas_s : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((j : ℝ))⁻¹ • y) :=
      measurable_id.const_smul (((j : ℝ))⁻¹)
    have hmeas_w : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (γ (y.ofLp 0))) :=
      ENNReal.measurable_ofReal.comp (hγ_meas.comp measurable_ofEuc1)
    have hwith := lintegral_withDensity_eq_lintegral_mul volume hmeas_w (hmeas_u.comp hmeas_s)
    dsimp only [Function.comp_def, Pi.mul_def] at hwith
    rw [hself j hj, lintegral_map hmeas_u hmeas_s, hμ1, hwith]
    have hintegrand : ∀ y : EuclideanSpace ℝ (Fin 1),
        ENNReal.ofReal (γ (y.ofLp 0)) * ‖f (x - ((j : ℝ))⁻¹ • y)‖ₑ =
        ‖f₁ (ofEuc1 x - ofEuc1 y / (j : ℝ))‖ₑ * ENNReal.ofReal (γ (ofEuc1 y)) := fun y ↦ by
      dsimp only [f]
      rw [ofEuc1_sub, ofEuc1_smul, inv_mul_eq_div, mul_comm]
      rfl
    simp_rw [hintegrand]
    exact measurePreserving_ofEuc1.lintegral_comp
      ((hf₁_meas.comp (measurable_const.sub (measurable_id.div_const (j : ℝ)))).eNorm.mul
        (ENNReal.measurable_ofReal.comp hγ_meas))
  have hae_int : ∀ᵐ x : EuclideanSpace ℝ (Fin 1),
      ∀ j : ℕ, 1 ≤ j → Integrable (fun u ↦ f (x - u)) (μ j : Measure _) := by
    rw [ae_all_iff]
    intro j
    by_cases hj : 1 ≤ j
    · have hm : Measurable (Function.uncurry
          fun x u : EuclideanSpace ℝ (Fin 1) ↦ ‖f (x - u)‖ₑ) :=
        (hf_meas.comp (measurable_fst.sub measurable_snd)).eNorm
      have hdouble_lt :
          ∫⁻ x : EuclideanSpace ℝ (Fin 1),
            ∫⁻ u : EuclideanSpace ℝ (Fin 1), ‖f (x - u)‖ₑ ∂(μ j : Measure _) < ∞ := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
        have hinner : ∀ u : EuclideanSpace ℝ (Fin 1),
            ∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖f (x - u)‖ₑ =
              ∫⁻ w : EuclideanSpace ℝ (Fin 1), ‖f w‖ₑ := fun u ↦
          lintegral_sub_right_eq_self (μ := volume) (fun w ↦ ‖f w‖ₑ) u
        rw [lintegral_congr hinner, lintegral_const, measure_univ, mul_one]
        exact hf_int.2
      have hae_fin := ae_lt_top' hm.aemeasurable.lintegral_prod_right' hdouble_lt.ne
      filter_upwards [hae_fin] with x hx _
      exact ⟨(hf_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr hx⟩
    · exact Filter.Eventually.of_forall fun _ hle ↦ (hj hle).elim
  have hae_sup : ∀ᵐ x : EuclideanSpace ℝ (Fin 1),
      ∀ (M : ℝ) (N : ℕ), ∃ j ≥ max N 1, ENNReal.ofReal M < convENNReal γ j f₁ (ofEuc1 x) :=
    measurePreserving_ofEuc1.quasiMeasurePreserving.ae hf₁_ae
  refine ⟨f, hf_meas, hf_int, hf_nonneg, ?_⟩
  filter_upwards [hae_int, hae_sup] with x hx_int hx_sup
  refine ⟨hx_int, fun M N ↦ ?_⟩
  let M₁ : ℝ := max M 1
  obtain ⟨j, hj_ge, hj_lt⟩ := hx_sup M₁ N
  have hj1 : 1 ≤ j := (le_max_right N 1).trans hj_ge
  refine ⟨j, (le_max_left N 1).trans hj_ge, ?_⟩
  have hofReal_int : ENNReal.ofReal (∫ u, f (x - u) ∂(μ j : Measure _)) =
      convENNReal γ j f₁ (ofEuc1 x) := by
    rw [← hlint_eq hj1 x,
      ofReal_integral_eq_lintegral_ofReal (hx_int j hj1)
        (Filter.Eventually.of_forall fun u ↦ hf_nonneg (x - u))]
    exact lintegral_congr fun u ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg _)]
  rw [← hofReal_int] at hj_lt
  exact (le_max_left M 1).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0 ≤ M₁)).mp hj_lt)

/-- In dimension `n = 1`, if the self-similar probability measures `μ_j(B) = μ_1(j B)` (`j ≥ 1`)
satisfy `dμ_1(y) = γ(y) dy` with `γ ∈ L¹(ℝ)` measurable, nonnegative, nondecreasing on `(0, 1)`,
and unbounded on `(0, 1)`, then there exists a nonnegative integrable function `f` on
`EuclideanSpace ℝ (Fin 1)` such that `f(x - ·)` is `μ_j`-integrable for all `1 ≤ j` and
`limsup_{j → ∞} ∫ f(x - u) dμ_j(u) = +∞` for almost every `x`. -/
theorem exists_integrable_limsup_eq_top
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    (hself : ∀ j : ℕ, 1 ≤ j →
      (μ j : Measure (EuclideanSpace ℝ (Fin 1))) =
        (μ 1 : Measure (EuclideanSpace ℝ (Fin 1))).map (fun y ↦ ((j : ℝ))⁻¹ • y))
    {γ : ℝ → ℝ} (hγ_meas : Measurable γ) (hγ_nonneg : ∀ y, 0 ≤ γ y) (hγ_int : Integrable γ)
    (hμ1 : (μ 1 : Measure (EuclideanSpace ℝ (Fin 1))) =
      volume.withDensity
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (γ (y.ofLp 0))))
    (hγ_mono : MonotoneOn γ (Set.Ioo 0 1))
    (hγ_unbdd : ¬ BddAbove (γ '' Set.Ioo 0 1)) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      Integrable f ∧ (∀ x, 0 ≤ f x) ∧
      ∀ᵐ x : EuclideanSpace ℝ (Fin 1),
        (∀ j : ℕ, 1 ≤ j → Integrable (fun u ↦ f (x - u)) (μ j : Measure _)) ∧
        ∀ (M : ℝ) (N : ℕ), ∃ j ≥ N, M < ∫ u, f (x - u) ∂(μ j : Measure _) := by
  obtain ⟨f, _, hf_int, hf_nonneg, hfae⟩ :=
    exists_measurable_integrable_limsup_eq_top hself hγ_meas hγ_nonneg hγ_int hμ1 hγ_mono hγ_unbdd
  exact ⟨f, hf_int, hf_nonneg, hfae⟩

/-- Random-variable formulation of almost-everywhere `limsup` divergence: for random means
`y_j : Ω → EuclideanSpace ℝ (Fin 1)` whose marginal laws `meanLaw ℙ (y j) (hy j)` satisfy the
self-similarity and unbounded density hypotheses of `exists_integrable_limsup_eq_top`, there
exists a nonnegative integrable `f` with `limsup_{j → ∞} ∫ ω, f(x - y_j(ω)) dℙ = +∞` a.e. -/
theorem exists_integrable_meanLaw_limsup_eq_top
    {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} (hy : ∀ j, Measurable (y j))
    (hself : ∀ j : ℕ, 1 ≤ j →
      (meanLaw ℙ (y j) (hy j) : Measure (EuclideanSpace ℝ (Fin 1))) =
        (meanLaw ℙ (y 1) (hy 1) : Measure (EuclideanSpace ℝ (Fin 1))).map
          (fun u ↦ ((j : ℝ))⁻¹ • u))
    {γ : ℝ → ℝ} (hγ_meas : Measurable γ) (hγ_nonneg : ∀ u, 0 ≤ γ u) (hγ_int : Integrable γ)
    (hμ1 : (meanLaw ℙ (y 1) (hy 1) : Measure (EuclideanSpace ℝ (Fin 1))) =
      volume.withDensity
        (fun u : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (γ (u.ofLp 0))))
    (hγ_mono : MonotoneOn γ (Set.Ioo 0 1))
    (hγ_unbdd : ¬ BddAbove (γ '' Set.Ioo 0 1)) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      Integrable f ∧ (∀ x, 0 ≤ f x) ∧
      ∀ᵐ x : EuclideanSpace ℝ (Fin 1),
        (∀ j : ℕ, 1 ≤ j → Integrable (fun ω ↦ f (x - y j ω)) ℙ) ∧
        ∀ (M : ℝ) (N : ℕ), ∃ j ≥ N, M < ∫ ω, f (x - y j ω) ∂ℙ := by
  obtain ⟨f, hf_meas, hf_int, hf_nonneg, hfae⟩ :=
    exists_measurable_integrable_limsup_eq_top hself hγ_meas hγ_nonneg hγ_int hμ1 hγ_mono hγ_unbdd
  refine ⟨f, hf_int, hf_nonneg, ?_⟩
  filter_upwards [hfae] with x ⟨hx_int, hx_sup⟩
  refine ⟨fun j hj ↦ ?_, fun M N ↦ ?_⟩
  · have hmap := hx_int j hj
    rw [meanLaw_coe] at hmap
    exact (integrable_map_measure
      (hf_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (hy j).aemeasurable).mp hmap
  · obtain ⟨j, hjN, hj_lt⟩ := hx_sup M N
    refine ⟨j, hjN, ?_⟩
    rw [meanOperator_eq_integral_meanLaw_of_scale_zero (hy j) ℙ hf_meas x]
    exact hj_lt

end BaireCategoryTheorem34

end Papers.arxiv_2101_07867
