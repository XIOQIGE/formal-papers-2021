module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.PrincipalIdeals
public import Mathlib.RingTheory.FractionalIdeal.Inverse

import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Non-Bézout Example and Invertible Ideals in $\mathfrak{A}$

This module formalizes the non-Bézout counterexample and the principality of invertible ideals in
$\mathfrak{A}$ (`Papers.arxiv_2110_12872.IntValuedEntire`), corresponding to the end of
Section 2 (`main.tex:138-149`) of Béchir Amri, *On the structure of the ring of integer-valued
entire functions* (`arXiv:2110.12872`):

1. **Non-Bézout property**: the $2$-generated ideal $(z, \sin(\pi z))$ of $\mathfrak{A}$ is not
   principal because $(\sin(\pi z)/z)(0) = \pi \notin \mathbb{Q}$ and $(z/\sin(\pi z))(0) =
   \pi^{-1} \notin \mathbb{Q}$ (`not_isPrincipal_span_coord_sinePi`), so $\mathfrak{A}$ is not
   a Bézout domain (`not_isBezout`).
2. **Invertible ideals are principal**: every invertible integral ideal
   (`isPrincipal_of_isUnit_fractionalIdeal`) and every invertible fractional ideal
   (`isPrincipal_fractionalIdeal_of_isUnit`) of $\mathfrak{A}$ is principal.

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.not_isPrincipal_span_coord_sinePi`
* `IntValuedEntire.not_isBezout`
* `IntValuedEntire.isPrincipal_of_isUnit_fractionalIdeal`
* `IntValuedEntire.isPrincipal_fractionalIdeal_of_isUnit`

## Source correspondence

Corresponds to Section 2 (`main.tex:138-149`) of `arXiv:2110.12872`:
* Non-Bézout counterexample (`main.tex:138`):
  `IntValuedEntire.not_isPrincipal_span_coord_sinePi`, `IntValuedEntire.not_isBezout`.
* Corollary 2.10 (`main.tex:139-141`, proof `main.tex:142-149`):
  `IntValuedEntire.isPrincipal_of_isUnit_fractionalIdeal`,
  `IntValuedEntire.isPrincipal_fractionalIdeal_of_isUnit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology
open scoped nonZeroDivisors

namespace IntValuedEntire

section ExampleAndInvertibleIdeals

private lemma sum_intVal_finset {ι : Type*} (s : Finset ι) (u : ι → IntValuedEntire) (n : ℤ) :
    (∑ i ∈ s, u i).intVal n = ∑ i ∈ s, (u i).intVal n := by
  simpa only [intValRingHom_apply] using map_sum (intValRingHom n) u s

/-- **Counterexample to Bézout property** (`arXiv:2110.12872`, `main.tex:138`): the 2-generated
ideal $(z, \sin(\pi z))$ of $\mathfrak{A}$ is not principal because $(\sin(\pi z) / z)(0) = \pi
\notin \mathbb{Q}$ and $(z / \sin(\pi z))(0) = \pi^{-1} \notin \mathbb{Q}$. -/
theorem not_isPrincipal_span_coord_sinePi :
    ¬ (Ideal.span ({coord, sinePi} : Set IntValuedEntire)).IsPrincipal := by
  let f : Fin 2 → IntValuedEntire := ![coord, sinePi]
  have hrange : Set.range f = ({coord, sinePi} : Set IntValuedEntire) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange]
  intro hprin
  have hne : ∃ j : Fin 2, f j ≠ 0 := ⟨1, sinePi_ne_zero⟩
  have hcond := (isPrincipal_span_range_iff hne).mp hprin 0
  obtain ⟨jn, _, hj_rat⟩ := hcond
  have hderiv_sin : HasDerivAt (fun z : ℂ ↦ Complex.sin (Real.pi * z)) Real.pi 0 := by
    have hmul : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z) Real.pi 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)
    simpa [Function.comp_def] using (Complex.hasDerivAt_sin (Real.pi * 0)).comp (0 : ℂ) hmul
  have ht_sin :
      Tendsto (fun z : ℂ ↦ sinePi z / coord z) (𝓝[≠] (0 : ℂ)) (𝓝 (Real.pi : ℂ)) := by
    have hslope := (hasDerivAt_iff_tendsto_slope).mp hderiv_sin
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    simp [slope_def_field, sub_zero, sinePi_apply, coord_apply]
  fin_cases jn
  · obtain ⟨q, hq⟩ := hj_rat 1
    have hq' : Tendsto (fun z : ℂ ↦ sinePi z / coord z) (𝓝[≠] (0 : ℂ)) (𝓝 (q : ℂ)) := by
      simpa [f] using hq
    have hpi_eq : (Real.pi : ℂ) = (q : ℂ) := tendsto_nhds_unique ht_sin hq'
    have hpi_real : Real.pi = (q : ℝ) := by
      have := congrArg Complex.re hpi_eq
      simpa using this
    exact irrational_pi.ne_rat q hpi_real
  · obtain ⟨q, hq⟩ := hj_rat 0
    have hq' : Tendsto (fun z : ℂ ↦ coord z / sinePi z) (𝓝[≠] (0 : ℂ)) (𝓝 (q : ℂ)) := by
      simpa [f] using hq
    have hpi_nz : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht_inv : Tendsto (fun z : ℂ ↦ coord z / sinePi z) (𝓝[≠] (0 : ℂ))
        (𝓝 ((Real.pi : ℂ)⁻¹)) := by
      have hinv := ht_sin.inv₀ hpi_nz
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z _
      simp
    have hinv_eq : (Real.pi : ℂ)⁻¹ = (q : ℂ) := tendsto_nhds_unique ht_inv hq'
    have hpi_real : Real.pi = ((q⁻¹ : ℚ) : ℝ) := by
      have hre := congrArg Complex.re hinv_eq
      simp only [← Complex.ofReal_inv, Complex.ofReal_re, Complex.ratCast_re] at hre
      rw [← inv_inv Real.pi, hre, Rat.cast_inv]
    exact irrational_pi.ne_rat q⁻¹ hpi_real

/-- The ring $\mathfrak{A}$ is not a Bézout domain. -/
theorem not_isBezout : ¬ IsBezout IntValuedEntire := fun h ↦
  not_isPrincipal_span_coord_sinePi ((IsBezout.iff_span_pair_isPrincipal.mp h) coord sinePi)

/-- **Corollary 2.10** (`arXiv:2110.12872`): every invertible ideal $I$ of $\mathfrak{A}$ is
principal. -/
theorem isPrincipal_of_isUnit_fractionalIdeal {I : Ideal IntValuedEntire}
    (hI : IsUnit (I : FractionalIdeal IntValuedEntire⁰ (FractionRing IntValuedEntire))) :
    I.IsPrincipal := by
  let IF : FractionalIdeal IntValuedEntire⁰ (FractionRing IntValuedEntire) := I
  have hmul1 : IF * IF⁻¹ = 1 :=
    (FractionalIdeal.mul_inv_cancel_iff_isUnit (FractionRing IntValuedEntire)).mpr hI
  have h1_mem : (1 : FractionRing IntValuedEntire) ∈
      IF.coeToSubmodule * IF⁻¹.coeToSubmodule := by
    rw [← FractionalIdeal.coeToSubmodule_mul, hmul1]
    exact (FractionalIdeal.mem_one_iff IntValuedEntire⁰).mpr ⟨1, map_one _⟩
  have hI_ne0 : IF ≠ 0 := hI.ne_zero
  have hsum_ex : ∃ (r : ℕ) (f : Fin r → IntValuedEntire)
      (h : Fin r → FractionRing IntValuedEntire),
      (∀ j, f j ∈ I) ∧ (∀ j, h j ∈ IF⁻¹) ∧
      ∑ j : Fin r, algebraMap IntValuedEntire (FractionRing IntValuedEntire) (f j) * h j = 1 := by
    let P : FractionRing IntValuedEntire → Prop := fun x ↦
      ∃ (r : ℕ) (f : Fin r → IntValuedEntire) (h : Fin r → FractionRing IntValuedEntire),
        (∀ j, f j ∈ I) ∧ (∀ j, h j ∈ IF⁻¹) ∧
        ∑ j : Fin r, algebraMap IntValuedEntire (FractionRing IntValuedEntire) (f j) * h j = x
    have hP : P 1 := by
      refine Submodule.mul_induction_on (r := 1) h1_mem ?_ ?_
      · rintro a ha b hb
        obtain ⟨f₀, hf₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
        exact ⟨1, fun _ ↦ f₀, fun _ ↦ b, fun _ ↦ hf₀, fun _ ↦ hb, by simp⟩
      · intro x y ⟨r₁, f₁, h₁, hf₁, hh₁, hs₁⟩ ⟨r₂, f₂, h₂, hf₂, hh₂, hs₂⟩
        refine ⟨r₁ + r₂, Fin.append f₁ f₂, Fin.append h₁ h₂, ?_, ?_, ?_⟩
        · intro j
          refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
          · simpa [Fin.append_left] using hf₁ i
          · simpa [Fin.append_right] using hf₂ i
        · intro j
          refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
          · simpa [Fin.append_left] using hh₁ i
          · simpa [Fin.append_right] using hh₂ i
        · rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, hs₁, hs₂]
    exact hP
  obtain ⟨r, f, h, hf_mem, hh_mem, hsum1⟩ := hsum_ex
  have hspan_eq : I = Ideal.span (Set.range f) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hf_mem j))
    intro x hx
    have hc_ex : ∀ j : Fin r, ∃ c : IntValuedEntire,
        algebraMap IntValuedEntire (FractionRing IntValuedEntire) c =
          algebraMap IntValuedEntire (FractionRing IntValuedEntire) x * h j := by
      intro j
      have hmem1 : algebraMap IntValuedEntire (FractionRing IntValuedEntire) x * h j ∈
          (1 : FractionalIdeal IntValuedEntire⁰ (FractionRing IntValuedEntire)) := by
        rw [mul_comm]
        exact (FractionalIdeal.mem_inv_iff hI_ne0).mp (hh_mem j) _
          ((FractionalIdeal.mem_coeIdeal _).mpr ⟨x, hx, rfl⟩)
      obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff IntValuedEntire⁰).mp hmem1
      exact ⟨c, hc⟩
    choose c hc using hc_ex
    have hx_eq : x = ∑ j : Fin r, c j * f j := by
      apply IsFractionRing.injective IntValuedEntire (FractionRing IntValuedEntire)
      rw [map_sum]
      calc algebraMap IntValuedEntire (FractionRing IntValuedEntire) x
          = algebraMap IntValuedEntire (FractionRing IntValuedEntire) x * 1 := (mul_one _).symm
        _ = algebraMap IntValuedEntire (FractionRing IntValuedEntire) x *
              ∑ j : Fin r,
                algebraMap IntValuedEntire (FractionRing IntValuedEntire) (f j) * h j := by
            rw [hsum1]
        _ = ∑ j : Fin r, (algebraMap IntValuedEntire (FractionRing IntValuedEntire) x * h j) *
              algebraMap IntValuedEntire (FractionRing IntValuedEntire) (f j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin r,
              algebraMap IntValuedEntire (FractionRing IntValuedEntire) (c j * f j) := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [← hc j, map_mul]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hne : ∃ j : Fin r, f j ≠ 0 := by
    by_contra h0
    push Not at h0
    have hs0 : ∑ j : Fin r,
        algebraMap IntValuedEntire (FractionRing IntValuedEntire) (f j) * h j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, map_zero, zero_mul]
    rw [hs0] at hsum1
    exact zero_ne_one hsum1
  rw [hspan_eq, isPrincipal_span_range_iff hne]
  have hd_ex : ∀ j : Fin r, ∃ d : IntValuedEntire,
      algebraMap IntValuedEntire (FractionRing IntValuedEntire) d =
        algebraMap IntValuedEntire (FractionRing IntValuedEntire) (f j) * h j := by
    intro j
    have hmem1 : algebraMap IntValuedEntire (FractionRing IntValuedEntire) (f j) * h j ∈
        (1 : FractionalIdeal IntValuedEntire⁰ (FractionRing IntValuedEntire)) := by
      rw [mul_comm]
      exact (FractionalIdeal.mem_inv_iff hI_ne0).mp (hh_mem j) _
        ((FractionalIdeal.mem_coeIdeal _).mpr ⟨f j, hf_mem j, rfl⟩)
    obtain ⟨d, hd⟩ := (FractionalIdeal.mem_one_iff IntValuedEntire⁰).mp hmem1
    exact ⟨d, hd⟩
  choose d hd using hd_ex
  have hd_sum1 : ∑ j : Fin r, d j = 1 := by
    apply IsFractionRing.injective IntValuedEntire (FractionRing IntValuedEntire)
    rw [map_sum, map_one]
    calc ∑ j : Fin r, algebraMap IntValuedEntire (FractionRing IntValuedEntire) (d j)
        = ∑ j : Fin r, algebraMap IntValuedEntire (FractionRing IntValuedEntire) (f j) * h j :=
          Finset.sum_congr rfl fun j _ ↦ hd j
      _ = 1 := hsum1
  intro n
  have hd_sum_int : ∑ j : Fin r, (d j).intVal n = 1 := by
    rw [← sum_intVal_finset, hd_sum1, intVal_one]
  have hex_jn : ∃ jn : Fin r, (d jn).intVal n ≠ 0 := by
    by_contra h0
    push Not at h0
    have : ∑ j : Fin r, (d j).intVal n = 0 := Finset.sum_eq_zero fun j _ ↦ h0 j
    omega
  obtain ⟨jn, hjn_nz⟩ := hex_jn
  have hdjn0 : d jn ≠ 0 := fun h0 ↦ hjn_nz (by simp [h0])
  have hfjn0 : f jn ≠ 0 := by
    intro h0
    have : algebraMap IntValuedEntire (FractionRing IntValuedEntire) (d jn) = 0 := by
      rw [hd jn, h0, map_zero, zero_mul]
    exact hdjn0 (IsFractionRing.injective IntValuedEntire (FractionRing IntValuedEntire)
      (by simpa using this))
  refine ⟨jn, hfjn0, fun j ↦ ?_⟩
  have ha_mem1 : algebraMap IntValuedEntire (FractionRing IntValuedEntire) (f j) * h jn ∈
      (1 : FractionalIdeal IntValuedEntire⁰ (FractionRing IntValuedEntire)) := by
    rw [mul_comm]
    exact (FractionalIdeal.mem_inv_iff hI_ne0).mp (hh_mem jn) _
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨f j, hf_mem j, rfl⟩)
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff IntValuedEntire⁰).mp ha_mem1
  have hrel : a * f jn = f j * d jn := by
    apply IsFractionRing.injective IntValuedEntire (FractionRing IntValuedEntire)
    rw [map_mul, map_mul, hd jn, ha]
    ring
  refine ⟨(a.intVal n : ℚ) / ((d jn).intVal n : ℚ), ?_⟩
  have hd_val_nz : d jn (n : ℂ) ≠ 0 := by
    rw [← coe_intVal, Int.cast_ne_zero]
    exact hjn_nz
  have hd_nhds : ∀ᶠ z in 𝓝[≠] (n : ℂ), d jn z ≠ 0 :=
    mem_nhdsWithin_of_mem_nhds ((d jn).continuous.continuousAt.eventually_ne hd_val_nz)
  have hf_nhds : ∀ᶠ z in 𝓝[≠] (n : ℂ), f jn z ≠ 0 := by
    rcases ((f jn).analyticAt (n : ℂ)).eventually_eq_zero_or_eventually_ne_zero with hz | hnz
    · obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hz
      exact False.elim (hfjn0 (toEntire_injective (toEntire_zero ▸
        Complex.EntireFunction.eq_zero_of_eqOn_ball hρ fun z hz ↦
          (coe_toEntire (f jn) z).trans (hball z hz))))
    · exact hnz
  have ht : Tendsto (fun z : ℂ ↦ a z / d jn z) (𝓝[≠] (n : ℂ))
      (𝓝 (a (n : ℂ) / d jn (n : ℂ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((a.continuous.continuousAt.div (d jn).continuous.continuousAt hd_val_nz).tendsto)
  have heq_q : a (n : ℂ) / d jn (n : ℂ) =
      (((a.intVal n : ℚ) / ((d jn).intVal n : ℚ) : ℚ) : ℂ) := by
    rw [← coe_intVal, ← coe_intVal]
    push_cast
    rfl
  rw [heq_q] at ht
  refine ht.congr' ?_
  filter_upwards [hd_nhds, hf_nhds] with z hdz hfz
  have hrel_z := congrArg (fun u : IntValuedEntire ↦ u z) hrel
  rw [mul_apply, mul_apply] at hrel_z
  field_simp [hdz, hfz]
  exact hrel_z.trans (mul_comm _ _)

/-- **Corollary 2.10** (fractional ideal form, `arXiv:2110.12872`): every invertible fractional
ideal of $\mathfrak{A}$ is principal as an $\mathfrak{A}$-submodule of
$\mathrm{Frac}(\mathfrak{A})$. -/
theorem isPrincipal_fractionalIdeal_of_isUnit
    {I : FractionalIdeal IntValuedEntire⁰ (FractionRing IntValuedEntire)} (hI : IsUnit I) :
    (I : Submodule IntValuedEntire (FractionRing IntValuedEntire)).IsPrincipal := by
  have hden_unit : IsUnit (FractionalIdeal.spanSingleton IntValuedEntire⁰
      (algebraMap IntValuedEntire (FractionRing IntValuedEntire) (I.den : IntValuedEntire))) :=
    IsUnit.map (FractionalIdeal.spanSingleton IntValuedEntire⁰)
      (IsLocalization.map_units (FractionRing IntValuedEntire) I.den)
  have hnum_unit :
      IsUnit (I.num : FractionalIdeal IntValuedEntire⁰ (FractionRing IntValuedEntire)) := by
    rw [← FractionalIdeal.den_mul_self_eq_num' IntValuedEntire⁰ (FractionRing IntValuedEntire) I]
    exact hden_unit.mul hI
  exact FractionalIdeal.isPrincipal_of_isPrincipal_num I
    (isPrincipal_of_isUnit_fractionalIdeal hnum_unit)

end ExampleAndInvertibleIdeals

end IntValuedEntire

end Papers.arxiv_2110_12872
