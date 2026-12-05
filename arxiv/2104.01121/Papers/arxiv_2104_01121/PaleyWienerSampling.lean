module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Irregular Gabor frames of Cauchy kernels", arXiv:2104.01121,
   https://arxiv.org/abs/2104.01121, DOI: https://doi.org/10.1016/j.acha.2021.11.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01121.PaleyWienerIcc

/-!
# Sampling Sets for `PW_{[0, β]}`: Invariance and Exhaustion

For `β > 0` and a subset `Λ ⊆ ℝ`, this module formalizes sampling sets for `PW_{[0, β]}`
(Definition 2, ``), bandwidth monotonicity, negation invariance, two-sided vertical-shift
invariance (`Λ ↔ Λ + i w`), and exhaustion from inner bandwidth approximations `β' ↑ β`.

## Main declarations

- Sampling sets (`Papers.arxiv_2104_01121`): `IsPaleyWienerSamplingSetWith`,
  `IsPaleyWienerSamplingSet`, `isPaleyWienerSamplingSetWith_def`,
  `isPaleyWienerSamplingSet_def`, `IsPaleyWienerSamplingSetWith.mono_bandwidth`,
  `isPaleyWienerSamplingSetWith_neg_iff`, `isPaleyWienerSamplingSet_neg_iff`,
  `IsPaleyWienerSamplingSetWith.verticalShift`, `IsPaleyWienerSamplingSetWith.of_verticalShift`,
  `isPaleyWienerSamplingSetWith_of_forall_Ioo`.
- Canonical `RKHS` bridge (`Papers.arxiv_2104_01121`):
  `norm_scalarKer_paleyWienerIcc_real_sq`, `scalarKer_paleyWienerIcc_real_ne_zero`,
  `isPaleyWienerSamplingSetWith_iff_rkhsIsSamplingSet`,
  `isPaleyWienerSamplingSet_iff_rkhsIsSamplingSet`.

## Source correspondence

From `main.tex` (`arXiv:2104.01121v2`):
- Definition 2 (``): `IsPaleyWienerSamplingSetWith`, `IsPaleyWienerSamplingSet`,
  `norm_scalarKer_paleyWienerIcc_real_sq`, `scalarKer_paleyWienerIcc_real_ne_zero`,
  `isPaleyWienerSamplingSetWith_iff_rkhsIsSamplingSet`,
  `isPaleyWienerSamplingSet_iff_rkhsIsSamplingSet`.
- Vertical shift & bandwidth exhaustion (``, ``, lines 327–330):
  `IsPaleyWienerSamplingSetWith.verticalShift`, `IsPaleyWienerSamplingSetWith.of_verticalShift`,
  `isPaleyWienerSamplingSetWith_of_forall_Ioo`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace Papers.arxiv_2104_01121

/-! ### 1. Sampling Sets for `PW_{[0, β]}` (``) -/

/-- Definition 2 (``): `Λ ⊆ ℝ` is `(A, B)`-sampling for `PW_{[0, β]}` if `0 < β`,
`0 < A ≤ B`, and `A ‖f‖² ≤ ∑_{λ ∈ Λ} |f(λ)|² ≤ B ‖f‖²` for every `f : PaleyWienerIcc 0 β`. -/
@[expose] def IsPaleyWienerSamplingSetWith (β : ℝ) (Λ : Set ℝ) (A B : ℝ) : Prop :=
  0 < β ∧ 0 < A ∧ A ≤ B ∧ ∀ f : PaleyWienerIcc 0 β,
    Summable (fun x : Λ ↦ ‖f (x : ℂ)‖ ^ 2) ∧
    A * ‖f‖ ^ 2 ≤ (∑' x : Λ, ‖f (x : ℂ)‖ ^ 2) ∧
    (∑' x : Λ, ‖f (x : ℂ)‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- `Λ ⊆ ℝ` is a sampling set for `PW_{[0, β]}` if there exist sampling constants `0 < A ≤ B`. -/
@[expose] def IsPaleyWienerSamplingSet (β : ℝ) (Λ : Set ℝ) : Prop :=
  ∃ A B : ℝ, IsPaleyWienerSamplingSetWith β Λ A B

theorem isPaleyWienerSamplingSetWith_def (β : ℝ) (Λ : Set ℝ) (A B : ℝ) :
    IsPaleyWienerSamplingSetWith β Λ A B =
      (0 < β ∧ 0 < A ∧ A ≤ B ∧ ∀ f : PaleyWienerIcc 0 β,
        Summable (fun x : Λ ↦ ‖f (x : ℂ)‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ (∑' x : Λ, ‖f (x : ℂ)‖ ^ 2) ∧
        (∑' x : Λ, ‖f (x : ℂ)‖ ^ 2) ≤ B * ‖f‖ ^ 2) := rfl

theorem isPaleyWienerSamplingSet_def (β : ℝ) (Λ : Set ℝ) :
    IsPaleyWienerSamplingSet β Λ = ∃ A B : ℝ, IsPaleyWienerSamplingSetWith β Λ A B := rfl

/-- Bandwidth monotonicity: if `0 < β₁ ≤ β₂` and `Λ` is `(A, B)`-sampling for `PW_{[0, β₂]}`, then
`Λ` is `(A, B)`-sampling for `PW_{[0, β₁]}`. -/
theorem IsPaleyWienerSamplingSetWith.mono_bandwidth {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    {Λ : Set ℝ} {A B : ℝ} (h : IsPaleyWienerSamplingSetWith β₂ Λ A B) :
    IsPaleyWienerSamplingSetWith β₁ Λ A B := by
  refine ⟨hβ₁, h.2.1, h.2.2.1, fun f ↦ ?_⟩
  let g : PaleyWienerIcc 0 β₂ := PaleyWienerIcc.castLE (le_refl 0) hβ f
  have hgf : ∀ x : Λ, ‖f (x : ℂ)‖ ^ 2 = ‖g (x : ℂ)‖ ^ 2 := fun x ↦ by
    dsimp only [g]
    rw [PaleyWienerIcc.castLE_apply]
  have hnorm : ‖g‖ = ‖f‖ := (PaleyWienerIcc.castLE (le_refl 0) hβ).norm_map f
  obtain ⟨hs, hlo, hhi⟩ := h.2.2.2 g
  simp_rw [hgf, ← hnorm]
  exact ⟨hs, hlo, hhi⟩

/-- Negation invariance for `(A, B)`-sampling sets on `PW_{[0, β]}`. -/
theorem isPaleyWienerSamplingSetWith_neg_iff (β : ℝ) (Λ : Set ℝ) (A B : ℝ) :
    IsPaleyWienerSamplingSetWith β (-Λ) A B ↔ IsPaleyWienerSamplingSetWith β Λ A B := by
  suffices h : ∀ S : Set ℝ, IsPaleyWienerSamplingSetWith β S A B →
      IsPaleyWienerSamplingSetWith β (-S) A B from
    ⟨fun hn ↦ neg_neg Λ ▸ h (-Λ) hn, h Λ⟩
  intro S hS
  refine ⟨hS.1, hS.2.1, hS.2.2.1, fun f ↦ ?_⟩
  let g : PaleyWienerIcc 0 β := reflectModEquiv β f
  have hg_norm : ‖g‖ = ‖f‖ := (reflectModEquiv β).norm_map f
  let e : (-S : Set ℝ) ≃ S :=
    { toFun := fun x ↦ ⟨-x.1, Set.mem_neg.mp x.2⟩
      invFun := fun y ↦ ⟨-y.1, by simp [y.2]⟩
      left_inv := fun x ↦ Subtype.ext (neg_neg x.1)
      right_inv := fun y ↦ Subtype.ext (neg_neg y.1) }
  obtain ⟨hs, hlo, hhi⟩ := hS.2.2.2 g
  have hterm : ∀ x : (-S : Set ℝ), ‖f (x.1 : ℂ)‖ ^ 2 = ‖g ((e x).1 : ℂ)‖ ^ 2 := fun x ↦ by
    dsimp only [g, e]
    rw [norm_reflectModEquiv_real]
    simp
  have hs' : Summable (fun x : (-S : Set ℝ) ↦ ‖f (x.1 : ℂ)‖ ^ 2) := by
    simp_rw [hterm]
    exact e.summable_iff.mpr hs
  have htsum : (∑' x : (-S : Set ℝ), ‖f (x.1 : ℂ)‖ ^ 2) = ∑' y : S, ‖g (y.1 : ℂ)‖ ^ 2 := by
    simp_rw [hterm]
    exact e.tsum_eq (fun y : S ↦ ‖g (y.1 : ℂ)‖ ^ 2)
  rw [htsum, ← hg_norm]
  exact ⟨hs', hlo, hhi⟩

/-- Negation invariance for sampling sets on `PW_{[0, β]}`. -/
theorem isPaleyWienerSamplingSet_neg_iff (β : ℝ) (Λ : Set ℝ) :
    IsPaleyWienerSamplingSet β (-Λ) ↔ IsPaleyWienerSamplingSet β Λ :=
  exists₂_congr fun A B ↦ isPaleyWienerSamplingSetWith_neg_iff β Λ A B

/-- Vertical shift preservation for `(A, B)`-sampling sets on `PW_{[0, β]}`:
evaluating `h ∈ PW_{[0, β]}` along `Λ + i w` preserves two-sided `ℓ²` bounds. -/
theorem IsPaleyWienerSamplingSetWith.verticalShift {β : ℝ} {Λ : Set ℝ} {A B : ℝ}
    (hΛ : IsPaleyWienerSamplingSetWith β Λ A B) (w : ℂ) (h : PaleyWienerIcc 0 β) :
    Summable (fun x : Λ ↦ ‖h ((x : ℂ) + Complex.I * w)‖ ^ 2) ∧
    (A * Real.exp (-4 * Real.pi * |w.re| * β)) * ‖h‖ ^ 2 ≤
      (∑' x : Λ, ‖h ((x : ℂ) + Complex.I * w)‖ ^ 2) ∧
    (∑' x : Λ, ‖h ((x : ℂ) + Complex.I * w)‖ ^ 2) ≤
      (B * Real.exp (4 * Real.pi * |w.re| * β)) * ‖h‖ ^ 2 := by
  let g : PaleyWienerIcc 0 β := Papers.arxiv_2104_01121.verticalShift β w h
  have hgx : ∀ x : Λ, ‖h ((x : ℂ) + Complex.I * w)‖ ^ 2 = ‖g (x : ℂ)‖ ^ 2 := fun x ↦ by
    rw [← verticalShift_apply]
  obtain ⟨hs, hlo, hhi⟩ := hΛ.2.2.2 g
  simp_rw [hgx]
  refine ⟨hs, ?_, ?_⟩
  · have hn_lo := exp_neg_mul_norm_le_verticalShift β w h
    have hn_sq : Real.exp (-4 * Real.pi * |w.re| * β) * ‖h‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) hn_lo 2
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
        show -2 * Real.pi * |w.re| * β + -2 * Real.pi * |w.re| * β =
          -4 * Real.pi * |w.re| * β by ring] at h2
      exact h2
    calc (A * Real.exp (-4 * Real.pi * |w.re| * β)) * ‖h‖ ^ 2
        = A * (Real.exp (-4 * Real.pi * |w.re| * β) * ‖h‖ ^ 2) := mul_assoc _ _ _
      _ ≤ A * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_left hn_sq hΛ.2.1.le
      _ ≤ ∑' x : Λ, ‖g (x : ℂ)‖ ^ 2 := hlo
  · have hn_hi := norm_verticalShift_le β w h
    have hn_sq : ‖g‖ ^ 2 ≤ Real.exp (4 * Real.pi * |w.re| * β) * ‖h‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hn_hi 2
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
        show 2 * Real.pi * |w.re| * β + 2 * Real.pi * |w.re| * β =
          4 * Real.pi * |w.re| * β by ring] at h2
      exact h2
    calc (∑' x : Λ, ‖g (x : ℂ)‖ ^ 2)
        ≤ B * ‖g‖ ^ 2 := hhi
      _ ≤ B * (Real.exp (4 * Real.pi * |w.re| * β) * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hn_sq (lt_of_lt_of_le hΛ.2.1 hΛ.2.2.1).le
      _ = (B * Real.exp (4 * Real.pi * |w.re| * β)) * ‖h‖ ^ 2 := (mul_assoc _ _ _).symm

/-- Converse vertical shift criterion: if `0 < β` and `h ↦ {h(λ + i w)}_{λ ∈ Λ}` satisfies two-sided
`ℓ²` bounds on `PW_{[0, β]}`, then `Λ` is a sampling set for `PW_{[0, β]}`. -/
theorem IsPaleyWienerSamplingSetWith.of_verticalShift {β : ℝ} (hβ : 0 < β) {Λ : Set ℝ}
    {A₁ B₁ : ℝ} (hA₁ : 0 < A₁) (hAB₁ : A₁ ≤ B₁) (w : ℂ)
    (h : ∀ f : PaleyWienerIcc 0 β,
      Summable (fun x : Λ ↦ ‖f ((x : ℂ) + Complex.I * w)‖ ^ 2) ∧
      A₁ * ‖f‖ ^ 2 ≤ (∑' x : Λ, ‖f ((x : ℂ) + Complex.I * w)‖ ^ 2) ∧
      (∑' x : Λ, ‖f ((x : ℂ) + Complex.I * w)‖ ^ 2) ≤ B₁ * ‖f‖ ^ 2) :
    IsPaleyWienerSamplingSetWith β Λ
      (A₁ * Real.exp (-4 * Real.pi * |w.re| * β))
      (B₁ * Real.exp (4 * Real.pi * |w.re| * β)) := by
  have hexp_le : Real.exp (-4 * Real.pi * |w.re| * β) ≤ Real.exp (4 * Real.pi * |w.re| * β) := by
    rw [Real.exp_le_exp]
    have hnonneg : 0 ≤ 4 * Real.pi * |w.re| * β := by positivity
    linarith
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le hA₁ hAB₁
  have hAB_shift : A₁ * Real.exp (-4 * Real.pi * |w.re| * β) ≤
      B₁ * Real.exp (4 * Real.pi * |w.re| * β) :=
    (mul_le_mul_of_nonneg_right hAB₁ (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hexp_le hB₁_pos.le)
  refine ⟨hβ, by positivity, hAB_shift, fun f ↦ ?_⟩
  let g : PaleyWienerIcc 0 β := Papers.arxiv_2104_01121.verticalShift β (-w) f
  have hgx : ∀ x : Λ, ‖f (x : ℂ)‖ ^ 2 = ‖g ((x : ℂ) + Complex.I * w)‖ ^ 2 := fun x ↦ by
    have h1 := verticalShift_apply β (-w) f ((x : ℂ) + Complex.I * w)
    have h2 : (x : ℂ) + Complex.I * w + Complex.I * (-w) = (x : ℂ) := by ring
    rw [h2] at h1
    rw [h1]
  obtain ⟨hs, hlo, hhi⟩ := h g
  simp_rw [hgx]
  refine ⟨hs, ?_, ?_⟩
  · have hn_lo := exp_neg_mul_norm_le_verticalShift β (-w) f
    rw [Complex.neg_re, abs_neg] at hn_lo
    have hn_sq : Real.exp (-4 * Real.pi * |w.re| * β) * ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) hn_lo 2
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
        show -2 * Real.pi * |w.re| * β + -2 * Real.pi * |w.re| * β =
          -4 * Real.pi * |w.re| * β by ring] at h2
      exact h2
    calc (A₁ * Real.exp (-4 * Real.pi * |w.re| * β)) * ‖f‖ ^ 2
        = A₁ * (Real.exp (-4 * Real.pi * |w.re| * β) * ‖f‖ ^ 2) := mul_assoc _ _ _
      _ ≤ A₁ * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_left hn_sq hA₁.le
      _ ≤ ∑' x : Λ, ‖g ((x : ℂ) + Complex.I * w)‖ ^ 2 := hlo
  · have hn_hi := norm_verticalShift_le β (-w) f
    rw [Complex.neg_re, abs_neg] at hn_hi
    have hn_sq : ‖g‖ ^ 2 ≤ Real.exp (4 * Real.pi * |w.re| * β) * ‖f‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hn_hi 2
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
        show 2 * Real.pi * |w.re| * β + 2 * Real.pi * |w.re| * β =
          4 * Real.pi * |w.re| * β by ring] at h2
      exact h2
    calc (∑' x : Λ, ‖g ((x : ℂ) + Complex.I * w)‖ ^ 2)
        ≤ B₁ * ‖g‖ ^ 2 := hhi
      _ ≤ B₁ * (Real.exp (4 * Real.pi * |w.re| * β) * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hn_sq hB₁_pos.le
      _ = (B₁ * Real.exp (4 * Real.pi * |w.re| * β)) * ‖f‖ ^ 2 := (mul_assoc _ _ _).symm

private theorem lp_two_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, ‖g t‖ ^ 2 := by
  have h1 : ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [L2.inner_def] at h1
  have h2 : (∫ a : ℝ, ⟪g a, g a⟫_ℂ) = ((∫ t : ℝ, ‖g t‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : (fun a : ℝ ↦ ⟪g a, g a⟫_ℂ) = fun t : ℝ ↦ ((‖g t‖ ^ 2 : ℝ) : ℂ) := by
      ext t; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hpt]
    exact integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun t : ℝ ↦ ‖g t‖ ^ 2)
  exact Complex.ofReal_inj.mp (h1.trans h2)

private noncomputable def truncBandwidth {β : ℝ} (β' : ℝ) (h : PaleyWienerIcc 0 β) :
    PaleyWienerIcc 0 β' :=
  ⟨Lp.paleyWienerProj (Set.Icc 0 β') h.toLp, Lp.paleyWienerProj_mem _ _⟩

private theorem norm_sub_castLE_truncBandwidth_sq {β β' : ℝ} (hβ' : β' ≤ β)
    (h : PaleyWienerIcc 0 β) :
    ‖h - PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)‖ ^ 2 =
      ∫ ξ in Set.Ioc β' β, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ‖ ^ 2 := by
  let r : PaleyWienerIcc 0 β := h - PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)
  change ‖r‖ ^ 2 = _
  rw [← PaleyWienerIcc.norm_toLp, ← Lp.norm_fourier_eq r.toLp, lp_two_norm_sq]
  have hr_toLp : r.toLp = h.toLp - Lp.paleyWienerProj (Set.Icc 0 β') h.toLp := by
    unfold r
    rw [PaleyWienerIcc.toLp_sub, PaleyWienerIcc.toLp_castLE]
    rfl
  have hFr : (Lp.fourierTransformₗᵢ ℝ ℂ r.toLp : ℝ → ℂ) =ᵐ[volume]
      (Set.Ioc β' β).indicator (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) := by
    have hsub : (Lp.fourierTransformₗᵢ ℝ ℂ r.toLp : ℝ → ℂ) =ᵐ[volume]
        (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) -
        (Lp.fourierTransformₗᵢ ℝ ℂ (Lp.paleyWienerProj (Set.Icc 0 β') h.toLp) : ℝ → ℂ) := by
      rw [hr_toLp, (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub]
      exact Lp.coeFn_sub _ _
    have hproj :
        (Lp.fourierTransformₗᵢ ℝ ℂ (Lp.paleyWienerProj (Set.Icc 0 β') h.toLp) : ℝ → ℂ) =ᵐ[volume]
          (Set.Icc (0 : ℝ) β').indicator (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) :=
      Lp.coeFn_fourier_paleyWienerProj (measurableSet_Icc (a := (0 : ℝ)) (b := β')) h.toLp
    have hh_supp : ∀ᵐ ξ : ℝ, ξ ∉ Set.Icc (0 : ℝ) β →
        (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) ξ = 0 :=
      Lp.isPaleyWienerOn_iff.mp h.isPaleyWienerOn_toLp
    filter_upwards [hsub, hproj, hh_supp] with ξ hs hp hsupp
    rw [hs, Pi.sub_apply, hp]
    by_cases h1 : ξ ∈ Set.Icc (0 : ℝ) β'
    · have hnot : ξ ∉ Set.Ioc β' β := fun hm ↦ not_lt_of_ge h1.2 hm.1
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem hnot, sub_self]
    · rw [Set.indicator_of_notMem h1, sub_zero]
      by_cases h2 : ξ ∈ Set.Ioc β' β
      · rw [Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem h2]
        refine hsupp fun hm ↦ h2 ⟨?_, hm.2⟩
        by_contra hle
        push Not at hle
        exact h1 ⟨hm.1, hle⟩
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hFr] with ξ hξ
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ r.toLp : ℝ → ℂ) ξ‖ ^ 2 = _
  rw [hξ]
  by_cases hm : ξ ∈ Set.Ioc β' β
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero, sq, mul_zero]

private theorem norm_sub_castLE_truncBandwidth_le {β β' : ℝ} (hβ' : β' ≤ β)
    (h : PaleyWienerIcc 0 β) :
    ‖h - PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)‖ ≤ ‖h‖ := by
  have h1 := norm_sub_castLE_truncBandwidth_sq hβ' h
  have h2 : ∫ ξ in Set.Ioc β' β, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [← PaleyWienerIcc.norm_toLp, ← Lp.norm_fourier_eq h.toLp, lp_two_norm_sq]
    exact setIntegral_le_integral
      (((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp)).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top).congr
        (Filter.Eventually.of_forall fun ξ ↦ by simp))
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hsq : ‖h - PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg (h - PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)),
    norm_nonneg h]

private theorem norm_castLE_truncBandwidth_le {β β' : ℝ} (hβ' : β' ≤ β)
    (h : PaleyWienerIcc 0 β) :
    ‖PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)‖ ≤ ‖h‖ := by
  let g := PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)
  change ‖g‖ ≤ ‖h‖
  have hsq : ‖g‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [← PaleyWienerIcc.norm_toLp g, ← Lp.norm_fourier_eq g.toLp, lp_two_norm_sq,
      ← PaleyWienerIcc.norm_toLp h, ← Lp.norm_fourier_eq h.toLp, lp_two_norm_sq]
    have hg_toLp : g.toLp = Lp.paleyWienerProj (Set.Icc 0 β') h.toLp := by
      dsimp only [g]
      rw [PaleyWienerIcc.toLp_castLE]
      rfl
    have hFg : (Lp.fourierTransformₗᵢ ℝ ℂ g.toLp : ℝ → ℂ) =ᵐ[volume]
        (Set.Icc (0 : ℝ) β').indicator (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) := by
      rw [hg_toLp]
      exact Lp.coeFn_fourier_paleyWienerProj (measurableSet_Icc (a := (0 : ℝ)) (b := β')) h.toLp
    have h_eq : (∫ ξ : ℝ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ g.toLp : ℝ → ℂ) ξ‖ ^ 2) =
        ∫ ξ in Set.Icc (0 : ℝ) β', ‖(Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) ξ‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hFg] with ξ hξ
      rw [hξ]
      by_cases hm : ξ ∈ Set.Icc (0 : ℝ) β'
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero, sq, mul_zero]
    change (∫ ξ : ℝ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ g.toLp : ℝ → ℂ) ξ‖ ^ 2) ≤
      ∫ ξ : ℝ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) ξ‖ ^ 2
    rw [h_eq]
    exact setIntegral_le_integral
      (((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp)).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top).congr
        (Filter.Eventually.of_forall fun ξ ↦ by simp))
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg g, norm_nonneg h]

private lemma integrable_norm_fourier_sq {β : ℝ} (h : PaleyWienerIcc 0 β) :
    Integrable (fun ξ : ℝ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ‖ ^ 2) volume :=
  ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp)).integrable_norm_rpow
    two_ne_zero ENNReal.ofNat_ne_top).congr
    (Filter.Eventually.of_forall fun ξ ↦ by simp)

private lemma sq_add_le_amgm {a b η : ℝ} (hη : 0 < η) :
    (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 := by
  have h1 : 0 ≤ (Real.sqrt η * a - Real.sqrt η⁻¹ * b) ^ 2 := sq_nonneg _
  have h2 : (Real.sqrt η * a - Real.sqrt η⁻¹ * b) ^ 2 =
      η * a ^ 2 - 2 * (Real.sqrt η * Real.sqrt η⁻¹) * (a * b) + η⁻¹ * b ^ 2 := by
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hη.le, Real.sq_sqrt (inv_nonneg.mpr hη.le)]
    ring
  have h3 : Real.sqrt η * Real.sqrt η⁻¹ = 1 := by
    rw [← Real.sqrt_mul hη.le, mul_inv_cancel₀ hη.ne', Real.sqrt_one]
  rw [h2, h3] at h1
  nlinarith [sq_nonneg a, sq_nonneg b]

private lemma tsum_sq_le_amgm {ι : Type*} {u v w : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i)
    (htri : ∀ i, u i ≤ v i + w i)
    (hsv : Summable (fun i ↦ v i ^ 2)) (hsw : Summable (fun i ↦ w i ^ 2))
    {η : ℝ} (hη : 0 < η) :
    Summable (fun i ↦ u i ^ 2) ∧
    (∑' i, u i ^ 2) ≤ (1 + η) * (∑' i, v i ^ 2) + (1 + η⁻¹) * (∑' i, w i ^ 2) := by
  have hsum_rhs : Summable (fun i ↦ (1 + η) * v i ^ 2 + (1 + η⁻¹) * w i ^ 2) :=
    (hsv.mul_left (1 + η)).add (hsw.mul_left (1 + η⁻¹))
  have hpt : ∀ i, u i ^ 2 ≤ (1 + η) * v i ^ 2 + (1 + η⁻¹) * w i ^ 2 := fun i ↦
    (pow_le_pow_left₀ (hu i) (htri i) 2).trans (sq_add_le_amgm hη)
  have hsu : Summable (fun i ↦ u i ^ 2) :=
    Summable.of_nonneg_of_le (fun i ↦ sq_nonneg (u i)) hpt hsum_rhs
  have hle : (∑' i, u i ^ 2) ≤ (1 + η) * (∑' i, v i ^ 2) + (1 + η⁻¹) * (∑' i, w i ^ 2) := by
    calc (∑' i, u i ^ 2)
        ≤ ∑' i, ((1 + η) * v i ^ 2 + (1 + η⁻¹) * w i ^ 2) :=
          Summable.tsum_le_tsum hpt hsu hsum_rhs
      _ = (∑' i, (1 + η) * v i ^ 2) + ∑' i, (1 + η⁻¹) * w i ^ 2 :=
          Summable.tsum_add (hsv.mul_left (1 + η)) (hsw.mul_left (1 + η⁻¹))
      _ = (1 + η) * (∑' i, v i ^ 2) + (1 + η⁻¹) * (∑' i, w i ^ 2) := by
          rw [tsum_mul_left, tsum_mul_left]
  exact ⟨hsu, hle⟩

private lemma continuousAt_Ioc_tail {f : ℝ → ℝ} (hf : Integrable f volume)
    (hf_nonneg : ∀ ξ, 0 ≤ f ξ) (β : ℝ) :
    ContinuousAt (fun t : ℝ ↦ ∫ ξ in Set.Ioc t β, f ξ) β := by
  have heq_fn : (fun t : ℝ ↦ ∫ ξ in Set.Ioc t β, f ξ) =
      fun t : ℝ ↦ max 0 (-(∫ ξ in β..t, f ξ)) := by
    ext t
    by_cases htb : t ≤ β
    · have h1 : -(∫ ξ in β..t, f ξ) = ∫ ξ in Set.Ioc t β, f ξ := by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htb, neg_neg]
      rw [h1, max_eq_right (setIntegral_nonneg measurableSet_Ioc fun ξ _ ↦ hf_nonneg ξ)]
    · push Not at htb
      have h1 : -(∫ ξ in β..t, f ξ) ≤ 0 := by
        rw [intervalIntegral.integral_of_le htb.le, neg_nonpos]
        exact setIntegral_nonneg measurableSet_Ioc fun ξ _ ↦ hf_nonneg ξ
      rw [Set.Ioc_eq_empty (not_lt_of_ge htb.le), setIntegral_empty, max_eq_left h1]
  rw [heq_fn]
  exact (continuous_const.max
    (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable) β).neg).continuousAt

/-- Exhaustion limit for sampling sets: if `0 < β`, `0 < A ≤ B`, and for every `ε > 0` there is
`β' ∈ (max 0 (β - ε), β)` such that `Λ` is `(A, B)`-sampling for `PW_{[0, β']}`, then `Λ` is
`(A, B)`-sampling for `PW_{[0, β]}`. -/
theorem isPaleyWienerSamplingSetWith_of_forall_Ioo {β : ℝ} (hβ : 0 < β) {Λ : Set ℝ}
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (happrox : ∀ ε > 0, ∃ β' ∈ Set.Ioo (max 0 (β - ε)) β,
      IsPaleyWienerSamplingSetWith β' Λ A B) :
    IsPaleyWienerSamplingSetWith β Λ A B := by
  obtain ⟨β₀, hβ₀_mem, hβ₀_samp⟩ := happrox (β / 2) (half_pos hβ)
  have hβ₀_pos : 0 < β₀ := lt_of_le_of_lt (le_max_left 0 _) hβ₀_mem.1
  refine ⟨hβ, hA, hAB, fun h ↦ ?_⟩
  have hrem_bound : ∀ {β' : ℝ} (hβ' : β' ≤ β), β - β' ≤ β₀ →
      Summable (fun x : Λ ↦
        ‖h (x : ℂ) -
          (PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)) (x : ℂ)‖ ^ 2) ∧
      (∑' x : Λ,
        ‖h (x : ℂ) -
          (PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)) (x : ℂ)‖ ^ 2) ≤
        B * ‖h - PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)‖ ^ 2 := by
    intro β' hβ' hdiff
    let r : PaleyWienerIcc 0 β := h - PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)
    have hr_toLp : r.toLp = h.toLp - Lp.paleyWienerProj (Set.Icc 0 β') h.toLp := by
      unfold r
      rw [PaleyWienerIcc.toLp_sub, PaleyWienerIcc.toLp_castLE]
      rfl
    have hr_supp : Lp.IsPaleyWienerOn (Set.Icc β' (β' + β₀)) r.toLp := by
      rw [Lp.isPaleyWienerOn_iff]
      have hsub : (Lp.fourierTransformₗᵢ ℝ ℂ r.toLp : ℝ → ℂ) =ᵐ[volume]
          (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) -
          (Lp.fourierTransformₗᵢ ℝ ℂ (Lp.paleyWienerProj (Set.Icc 0 β') h.toLp) : ℝ → ℂ) := by
        rw [hr_toLp, (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub]
        exact Lp.coeFn_sub _ _
      have hproj :
          (Lp.fourierTransformₗᵢ ℝ ℂ (Lp.paleyWienerProj (Set.Icc 0 β') h.toLp) : ℝ → ℂ) =ᵐ[volume]
            (Set.Icc (0 : ℝ) β').indicator (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) :=
        Lp.coeFn_fourier_paleyWienerProj (measurableSet_Icc (a := (0 : ℝ)) (b := β')) h.toLp
      have hh_supp : ∀ᵐ ξ : ℝ, ξ ∉ Set.Icc (0 : ℝ) β →
          (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) ξ = 0 :=
        Lp.isPaleyWienerOn_iff.mp h.isPaleyWienerOn_toLp
      filter_upwards [hsub, hproj, hh_supp] with ξ hs hp hsupp hnot
      change (Lp.fourierTransformₗᵢ ℝ ℂ r.toLp : ℝ → ℂ) ξ = 0
      rw [hs, Pi.sub_apply, hp]
      by_cases h1 : ξ ∈ Set.Icc (0 : ℝ) β'
      · rw [Set.indicator_of_mem h1, sub_self]
      · rw [Set.indicator_of_notMem h1, sub_zero]
        refine hsupp fun hm ↦ hnot ⟨?_, by linarith [hm.2, hdiff]⟩
        by_contra hlt
        push Not at hlt
        exact h1 ⟨hm.1, hlt.le⟩
    let q₀ : PaleyWienerIcc β' (β' + β₀) := ⟨r.toLp, Lp.mem_paleyWienerSubmodule.mpr hr_supp⟩
    let q : PaleyWienerIcc 0 β₀ := modulateShiftEquiv β' β₀ q₀
    have hq_norm : ‖q‖ = ‖r‖ := (modulateShiftEquiv β' β₀).norm_map q₀
    have hqx : ∀ x : Λ, ‖r (x : ℂ)‖ ^ 2 = ‖q (x : ℂ)‖ ^ 2 := fun x ↦ by
      have happ := modulateShiftEquiv_apply β' β₀ q₀ (x : ℂ)
      change q (x : ℂ) = _ at happ
      rw [happ, norm_mul]
      have hexp1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (β' : ℂ) * (x : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-2 * (Real.pi : ℂ) * Complex.I * (β' : ℂ) * (x : ℂ)).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre, Real.exp_zero]
      rw [hexp1, one_mul, PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply]
      have hae : (fun t : ℝ ↦ evalEntire r (t : ℂ)) =ᵐ[volume]
          fun t : ℝ ↦ evalEntire q₀ (t : ℂ) := by
        filter_upwards [coeFn_toLp_ae_eq_evalEntire r, coeFn_toLp_ae_eq_evalEntire q₀] with
          t hr1 hq1
        rw [← hr1, ← hq1]
        rfl
      have hreal : (fun t : ℝ ↦ evalEntire r (t : ℂ)) = fun t : ℝ ↦ evalEntire q₀ (t : ℂ) :=
        (((continuous_evalEntire r).comp Complex.continuous_ofReal).ae_eq_iff_eq (μ := volume)
          ((continuous_evalEntire q₀).comp Complex.continuous_ofReal)).mp hae
      rw [congrFun hreal (x : ℝ)]
    obtain ⟨hsq, _, hhiq⟩ := hβ₀_samp.2.2.2 q
    have hterm : ∀ x : Λ,
        ‖h (x : ℂ) -
          (PaleyWienerIcc.castLE (le_refl 0) hβ' (truncBandwidth β' h)) (x : ℂ)‖ ^ 2 =
          ‖q (x : ℂ)‖ ^ 2 := fun x ↦ by
      rw [← PaleyWienerIcc.sub_apply]
      exact hqx x
    simp_rw [hterm]
    rw [hq_norm] at hhiq
    exact ⟨hsq, hhiq⟩
  obtain ⟨β₁, hβ₁_mem, hβ₁_samp⟩ := happrox β₀ hβ₀_pos
  have hβ₁_diff : β - β₁ ≤ β₀ := by
    linarith [le_of_lt (lt_of_le_of_lt (le_max_right 0 _) hβ₁_mem.1)]
  obtain ⟨g₁, hg₁⟩ :
      ∃ g₁, g₁ = PaleyWienerIcc.castLE (le_refl 0) hβ₁_mem.2.le (truncBandwidth β₁ h) := ⟨_, rfl⟩
  have hsum_g₁ : Summable (fun x : Λ ↦ ‖g₁ (x : ℂ)‖ ^ 2) := by
    have hs := (hβ₁_samp.2.2.2 (truncBandwidth β₁ h)).1
    refine hs.congr fun x ↦ ?_
    rw [hg₁, PaleyWienerIcc.castLE_apply]
  have hsum_r₁ : Summable (fun x : Λ ↦ ‖(h - g₁) (x : ℂ)‖ ^ 2) := by
    have hs := (hrem_bound hβ₁_mem.2.le hβ₁_diff).1
    refine hs.congr fun x ↦ ?_
    rw [hg₁, PaleyWienerIcc.sub_apply]
  obtain ⟨hsum_h, htsum_h_le_amgm⟩ := tsum_sq_le_amgm
    (fun x : Λ ↦ norm_nonneg (h (x : ℂ)))
    (fun x : Λ ↦ by
      have hdecomp : h (x : ℂ) = g₁ (x : ℂ) + (h - g₁) (x : ℂ) := by
        rw [PaleyWienerIcc.sub_apply]; ring
      rw [hdecomp]
      exact norm_add_le _ _)
    hsum_g₁ hsum_r₁ zero_lt_one
  have hB_pos : 0 < B := lt_of_lt_of_le hA hAB
  have htsum_h_le_4B : (∑' x : Λ, ‖h (x : ℂ)‖ ^ 2) ≤ 4 * B * ‖h‖ ^ 2 := by
    obtain ⟨_, _, hhi_g₁⟩ := hβ₁_samp.2.2.2 (truncBandwidth β₁ h)
    obtain ⟨_, hhi_r₁⟩ := hrem_bound hβ₁_mem.2.le hβ₁_diff
    have hhi_g₁' : (∑' x : Λ, ‖g₁ (x : ℂ)‖ ^ 2) ≤ B * ‖g₁‖ ^ 2 := by
      have heq : (∑' x : Λ, ‖g₁ (x : ℂ)‖ ^ 2) =
          ∑' x : Λ, ‖(truncBandwidth β₁ h) (x : ℂ)‖ ^ 2 := by
        congr 1; ext x; rw [hg₁, PaleyWienerIcc.castLE_apply]
      have hnorm : ‖g₁‖ = ‖truncBandwidth β₁ h‖ := by
        rw [hg₁]; exact (PaleyWienerIcc.castLE (le_refl 0) hβ₁_mem.2.le).norm_map _
      rw [heq, hnorm]; exact hhi_g₁
    have hhi_r₁' : (∑' x : Λ, ‖(h - g₁) (x : ℂ)‖ ^ 2) ≤ B * ‖h - g₁‖ ^ 2 := by
      have heq : (∑' x : Λ, ‖(h - g₁) (x : ℂ)‖ ^ 2) =
          ∑' x : Λ, ‖h (x : ℂ) -
            (PaleyWienerIcc.castLE (le_refl 0) hβ₁_mem.2.le
              (truncBandwidth β₁ h)) (x : ℂ)‖ ^ 2 := by
        congr 1; ext x; rw [hg₁, PaleyWienerIcc.sub_apply]
      rw [heq, hg₁]; exact hhi_r₁
    have hg₁_le : ‖g₁‖ ≤ ‖h‖ := by
      rw [hg₁]; exact norm_castLE_truncBandwidth_le hβ₁_mem.2.le h
    have hr₁_le : ‖h - g₁‖ ≤ ‖h‖ := by
      rw [hg₁]; exact norm_sub_castLE_truncBandwidth_le hβ₁_mem.2.le h
    have hg1_sq : B * ‖g₁‖ ^ 2 ≤ B * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg₁_le 2) hB_pos.le
    have hr1_sq : B * ‖h - g₁‖ ^ 2 ≤ B * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr₁_le 2) hB_pos.le
    have h1 : (∑' x : Λ, ‖h (x : ℂ)‖ ^ 2) ≤
        2 * (∑' x : Λ, ‖g₁ (x : ℂ)‖ ^ 2) + 2 * (∑' x : Λ, ‖(h - g₁) (x : ℂ)‖ ^ 2) := by
      simpa [one_add_one_eq_two, inv_one] using htsum_h_le_amgm
    linarith
  refine ⟨hsum_h, ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let C : ℝ := 4 * B * ‖h‖ ^ 2 + A * (2 * ‖h‖ + 1) + 2 * B + 1
    have hC_pos : 0 < C := by positivity
    have htend0 : Tendsto (fun t : ℝ ↦
        ∫ ξ in Set.Ioc t β, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ‖ ^ 2) (𝓝 β) (𝓝 0) := by
      simpa using (continuousAt_Ioc_tail (integrable_norm_fourier_sq h)
        (fun _ ↦ sq_nonneg _) β).tendsto
    let η : ℝ := min (ε / C) 1
    have hη_pos : 0 < η := lt_min (div_pos hε hC_pos) zero_lt_one
    have hη_le1 : η ≤ 1 := min_le_right _ _
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend0 (η ^ 2) (sq_pos_of_pos hη_pos)
    obtain ⟨β', hβ'_mem, hβ'_samp⟩ := happrox (min δ β₀) (lt_min hδ_pos hβ₀_pos)
    have hβ'_diff : β - β' ≤ β₀ := by
      have h1 : β - min δ β₀ < β' := lt_of_le_of_lt (le_max_right 0 _) hβ'_mem.1
      linarith [min_le_right δ β₀]
    have hβ'_dist : dist β' β < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ'_mem.2), neg_sub]
      have h1 : β - min δ β₀ < β' := lt_of_le_of_lt (le_max_right 0 _) hβ'_mem.1
      linarith [min_le_left δ β₀]
    obtain ⟨g, hg⟩ :
        ∃ g, g = PaleyWienerIcc.castLE (le_refl 0) hβ'_mem.2.le (truncBandwidth β' h) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = h - g := ⟨_, rfl⟩
    have hr_sq_lt : ‖r‖ ^ 2 < η ^ 2 := by
      have h1 : ‖r‖ ^ 2 = ∫ ξ in Set.Ioc β' β, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ‖ ^ 2 := by
        rw [hr, hg]; exact norm_sub_castLE_truncBandwidth_sq hβ'_mem.2.le h
      have h2 := hδ hβ'_dist
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)] at h2
      linarith
    have hr_lt : ‖r‖ < η := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (pow_le_pow_left₀ hη_pos.le hle 2) hr_sq_lt
    have hη2 : η ^ 2 ≤ η := by
      calc η ^ 2 = η * η := sq η
        _ ≤ 1 * η := mul_le_mul_of_nonneg_right hη_le1 hη_pos.le
        _ = η := one_mul η
    obtain ⟨hsum_g0, hlo_g0, _⟩ := hβ'_samp.2.2.2 (truncBandwidth β' h)
    obtain ⟨hsum_r0, hhi_r0⟩ := hrem_bound hβ'_mem.2.le hβ'_diff
    have hsum_g : Summable (fun x : Λ ↦ ‖g (x : ℂ)‖ ^ 2) := by
      refine hsum_g0.congr fun x ↦ ?_
      rw [hg, PaleyWienerIcc.castLE_apply]
    have hlo_g : A * ‖g‖ ^ 2 ≤ ∑' x : Λ, ‖g (x : ℂ)‖ ^ 2 := by
      have heq : (∑' x : Λ, ‖g (x : ℂ)‖ ^ 2) =
          ∑' x : Λ, ‖(truncBandwidth β' h) (x : ℂ)‖ ^ 2 := by
        congr 1; ext x; rw [hg, PaleyWienerIcc.castLE_apply]
      have hnorm : ‖g‖ = ‖truncBandwidth β' h‖ := by
        rw [hg]; exact (PaleyWienerIcc.castLE (le_refl 0) hβ'_mem.2.le).norm_map _
      rw [heq, hnorm]; exact hlo_g0
    have hsum_r : Summable (fun x : Λ ↦ ‖r (x : ℂ)‖ ^ 2) := by
      refine hsum_r0.congr fun x ↦ ?_
      rw [hr, hg, PaleyWienerIcc.sub_apply]
    have hhi_r : (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) ≤ B * ‖r‖ ^ 2 := by
      have heq : (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) =
          ∑' x : Λ, ‖h (x : ℂ) -
            (PaleyWienerIcc.castLE (le_refl 0) hβ'_mem.2.le
              (truncBandwidth β' h)) (x : ℂ)‖ ^ 2 := by
        congr 1; ext x; rw [hr, hg, PaleyWienerIcc.sub_apply]
      rw [heq, hr, hg]; exact hhi_r0
    obtain ⟨_, htsum_g_le⟩ := tsum_sq_le_amgm
      (v := fun x : Λ ↦ ‖h (x : ℂ)‖) (w := fun x : Λ ↦ ‖r (x : ℂ)‖)
      (fun x : Λ ↦ norm_nonneg (g (x : ℂ)))
      (fun x : Λ ↦ by
        have hdecomp : g (x : ℂ) = h (x : ℂ) - r (x : ℂ) := by
          rw [hr, PaleyWienerIcc.sub_apply]; ring
        rw [hdecomp]
        exact norm_sub_le _ _)
      hsum_h hsum_r hη_pos
    have hr_inv_bound : (1 + η⁻¹) * (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) ≤ 2 * B * η := by
      have h1 : (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) ≤ B * η ^ 2 :=
        hhi_r.trans (mul_le_mul_of_nonneg_left hr_sq_lt.le hB_pos.le)
      have h1a : (1 + η⁻¹) * (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) ≤ (1 + η⁻¹) * (B * η ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h2 : (1 + η⁻¹) * (B * η ^ 2) = B * η ^ 2 + B * η := by
        field_simp [hη_pos.ne']
      have h4 : B * η ^ 2 ≤ B * η := mul_le_mul_of_nonneg_left hη2 hB_pos.le
      linarith
    have hg2 : ‖h‖ ^ 2 ≤ ‖g‖ ^ 2 + (2 * ‖h‖ + 1) * η := by
      by_cases hh : ‖h‖ ≤ η
      · have hsq1 : ‖h‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
        have h1le : 1 ≤ 2 * ‖h‖ + 1 := by linarith [norm_nonneg h]
        have hη_le_prod : η ≤ (2 * ‖h‖ + 1) * η := le_mul_of_one_le_left hη_pos.le h1le
        have hg_nn : 0 ≤ ‖g‖ ^ 2 := sq_nonneg ‖g‖
        linarith
      · push Not at hh
        have hnorm_g_ge : ‖h‖ - η ≤ ‖g‖ := by
          have htri : ‖h‖ ≤ ‖g‖ + ‖r‖ := by
            have hdecomp : h = g + r := by rw [hr]; abel
            rw [hdecomp]; exact norm_add_le _ _
          linarith
        have h2 : (‖h‖ - η) ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (by linarith) hnorm_g_ge 2
        have hid : ‖h‖ ^ 2 = (‖h‖ - η) ^ 2 + 2 * ‖h‖ * η - η ^ 2 := by ring
        have hη_sq_nn : 0 ≤ η ^ 2 := sq_nonneg η
        have hη_nn : 0 ≤ η := hη_pos.le
        linarith
    have hA_diff : A * ‖h‖ ^ 2 ≤ A * ‖g‖ ^ 2 + A * (2 * ‖h‖ + 1) * η := by
      have h := mul_le_mul_of_nonneg_left hg2 hA.le
      linarith
    have hη_sum : η * (∑' x : Λ, ‖h (x : ℂ)‖ ^ 2) ≤ 4 * B * ‖h‖ ^ 2 * η := by
      have h := mul_le_mul_of_nonneg_left htsum_h_le_4B hη_pos.le
      linarith
    have hη_C : η * C ≤ ε := by
      calc η * C ≤ (ε / C) * C := mul_le_mul_of_nonneg_right (min_le_left _ _) hC_pos.le
        _ = ε := div_mul_cancel₀ ε hC_pos.ne'
    have hC_expand : η * C =
        4 * B * ‖h‖ ^ 2 * η + A * (2 * ‖h‖ + 1) * η + 2 * B * η + η := by
      dsimp only [C]; ring
    have h1_expand : (1 + η) * (∑' x : Λ, ‖h (x : ℂ)‖ ^ 2) =
        (∑' x : Λ, ‖h (x : ℂ)‖ ^ 2) + η * (∑' x : Λ, ‖h (x : ℂ)‖ ^ 2) := by ring
    calc A * ‖h‖ ^ 2
        ≤ A * ‖g‖ ^ 2 + A * (2 * ‖h‖ + 1) * η := hA_diff
      _ ≤ (∑' x : Λ, ‖g (x : ℂ)‖ ^ 2) + A * (2 * ‖h‖ + 1) * η :=
          add_le_add_left hlo_g _
      _ ≤ ((1 + η) * (∑' x : Λ, ‖h (x : ℂ)‖ ^ 2) + (1 + η⁻¹) * (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2)) +
            A * (2 * ‖h‖ + 1) * η :=
          add_le_add_left htsum_g_le _
      _ ≤ ((∑' x : Λ, ‖h (x : ℂ)‖ ^ 2) + 4 * B * ‖h‖ ^ 2 * η + 2 * B * η) +
            A * (2 * ‖h‖ + 1) * η := by
          have ha := h1_expand; have hb := hη_sum; have hc := hr_inv_bound; linarith
      _ ≤ (∑' x : Λ, ‖h (x : ℂ)‖ ^ 2) + η * C := by
          rw [hC_expand]; have h0 : 0 ≤ η := hη_pos.le; linarith
      _ ≤ (∑' x : Λ, ‖h (x : ℂ)‖ ^ 2) + ε := add_le_add_right hη_C _
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let C : ℝ := B * ‖h‖ ^ 2 + 2 * B + 1
    have hC_pos : 0 < C := by positivity
    have htend0 : Tendsto (fun t : ℝ ↦
        ∫ ξ in Set.Ioc t β, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ‖ ^ 2) (𝓝 β) (𝓝 0) := by
      simpa using (continuousAt_Ioc_tail (integrable_norm_fourier_sq h)
        (fun _ ↦ sq_nonneg _) β).tendsto
    let η : ℝ := min (ε / C) 1
    have hη_pos : 0 < η := lt_min (div_pos hε hC_pos) zero_lt_one
    have hη_le1 : η ≤ 1 := min_le_right _ _
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend0 (η ^ 2) (sq_pos_of_pos hη_pos)
    obtain ⟨β', hβ'_mem, hβ'_samp⟩ := happrox (min δ β₀) (lt_min hδ_pos hβ₀_pos)
    have hβ'_diff : β - β' ≤ β₀ := by
      have h1 : β - min δ β₀ < β' := lt_of_le_of_lt (le_max_right 0 _) hβ'_mem.1
      linarith [min_le_right δ β₀]
    have hβ'_dist : dist β' β < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ'_mem.2), neg_sub]
      have h1 : β - min δ β₀ < β' := lt_of_le_of_lt (le_max_right 0 _) hβ'_mem.1
      linarith [min_le_left δ β₀]
    obtain ⟨g, hg⟩ :
        ∃ g, g = PaleyWienerIcc.castLE (le_refl 0) hβ'_mem.2.le (truncBandwidth β' h) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = h - g := ⟨_, rfl⟩
    have hr_sq_lt : ‖r‖ ^ 2 < η ^ 2 := by
      have h1 : ‖r‖ ^ 2 = ∫ ξ in Set.Ioc β' β, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ‖ ^ 2 := by
        rw [hr, hg]; exact norm_sub_castLE_truncBandwidth_sq hβ'_mem.2.le h
      have h2 := hδ hβ'_dist
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)] at h2
      linarith
    have hη2 : η ^ 2 ≤ η := by
      calc η ^ 2 = η * η := sq η
        _ ≤ 1 * η := mul_le_mul_of_nonneg_right hη_le1 hη_pos.le
        _ = η := one_mul η
    obtain ⟨hsum_g0, _, hhi_g0⟩ := hβ'_samp.2.2.2 (truncBandwidth β' h)
    obtain ⟨hsum_r0, hhi_r0⟩ := hrem_bound hβ'_mem.2.le hβ'_diff
    have hsum_g : Summable (fun x : Λ ↦ ‖g (x : ℂ)‖ ^ 2) := by
      refine hsum_g0.congr fun x ↦ ?_
      rw [hg, PaleyWienerIcc.castLE_apply]
    have hhi_g : (∑' x : Λ, ‖g (x : ℂ)‖ ^ 2) ≤ B * ‖g‖ ^ 2 := by
      have heq : (∑' x : Λ, ‖g (x : ℂ)‖ ^ 2) =
          ∑' x : Λ, ‖(truncBandwidth β' h) (x : ℂ)‖ ^ 2 := by
        congr 1; ext x; rw [hg, PaleyWienerIcc.castLE_apply]
      have hnorm : ‖g‖ = ‖truncBandwidth β' h‖ := by
        rw [hg]; exact (PaleyWienerIcc.castLE (le_refl 0) hβ'_mem.2.le).norm_map _
      rw [heq, hnorm]; exact hhi_g0
    have hsum_r : Summable (fun x : Λ ↦ ‖r (x : ℂ)‖ ^ 2) := by
      refine hsum_r0.congr fun x ↦ ?_
      rw [hr, hg, PaleyWienerIcc.sub_apply]
    have hhi_r : (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) ≤ B * ‖r‖ ^ 2 := by
      have heq : (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) =
          ∑' x : Λ, ‖h (x : ℂ) -
            (PaleyWienerIcc.castLE (le_refl 0) hβ'_mem.2.le
              (truncBandwidth β' h)) (x : ℂ)‖ ^ 2 := by
        congr 1; ext x; rw [hr, hg, PaleyWienerIcc.sub_apply]
      rw [heq, hr, hg]; exact hhi_r0
    have hnorm_g_le : ‖g‖ ≤ ‖h‖ := by
      rw [hg]; exact norm_castLE_truncBandwidth_le hβ'_mem.2.le h
    obtain ⟨_, htsum_h_le⟩ := tsum_sq_le_amgm
      (v := fun x : Λ ↦ ‖g (x : ℂ)‖) (w := fun x : Λ ↦ ‖r (x : ℂ)‖)
      (fun x : Λ ↦ norm_nonneg (h (x : ℂ)))
      (fun x : Λ ↦ by
        have hdecomp : h (x : ℂ) = g (x : ℂ) + r (x : ℂ) := by
          rw [hr, PaleyWienerIcc.sub_apply]; ring
        rw [hdecomp]
        exact norm_add_le _ _)
      hsum_g hsum_r hη_pos
    have hr_inv_bound : (1 + η⁻¹) * (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) ≤ 2 * B * η := by
      have h1 : (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) ≤ B * η ^ 2 :=
        hhi_r.trans (mul_le_mul_of_nonneg_left hr_sq_lt.le hB_pos.le)
      have h1a : (1 + η⁻¹) * (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) ≤ (1 + η⁻¹) * (B * η ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h2 : (1 + η⁻¹) * (B * η ^ 2) = B * η ^ 2 + B * η := by
        field_simp [hη_pos.ne']
      have h4 : B * η ^ 2 ≤ B * η := mul_le_mul_of_nonneg_left hη2 hB_pos.le
      linarith
    have hg_sq : B * ‖g‖ ^ 2 ≤ B * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_g_le 2) hB_pos.le
    have hη_g : η * (∑' x : Λ, ‖g (x : ℂ)‖ ^ 2) ≤ B * ‖h‖ ^ 2 * η := by
      have h := mul_le_mul_of_nonneg_left (hhi_g.trans hg_sq) hη_pos.le
      linarith
    have hη_C : η * C ≤ ε := by
      calc η * C ≤ (ε / C) * C := mul_le_mul_of_nonneg_right (min_le_left _ _) hC_pos.le
        _ = ε := div_mul_cancel₀ ε hC_pos.ne'
    have hC_expand : η * C = B * ‖h‖ ^ 2 * η + 2 * B * η + η := by
      dsimp only [C]; ring
    have h1_expand : (1 + η) * (∑' x : Λ, ‖g (x : ℂ)‖ ^ 2) =
        (∑' x : Λ, ‖g (x : ℂ)‖ ^ 2) + η * (∑' x : Λ, ‖g (x : ℂ)‖ ^ 2) := by ring
    calc (∑' x : Λ, ‖h (x : ℂ)‖ ^ 2)
        ≤ (1 + η) * (∑' x : Λ, ‖g (x : ℂ)‖ ^ 2) + (1 + η⁻¹) * (∑' x : Λ, ‖r (x : ℂ)‖ ^ 2) :=
          htsum_h_le
      _ ≤ ((∑' x : Λ, ‖g (x : ℂ)‖ ^ 2) + B * ‖h‖ ^ 2 * η) + 2 * B * η := by
          have ha := h1_expand; have hb := hη_g; have hc := hr_inv_bound; linarith
      _ ≤ (B * ‖h‖ ^ 2 + B * ‖h‖ ^ 2 * η) + 2 * B * η :=
          add_le_add_left (add_le_add_left (hhi_g.trans hg_sq) _) _
      _ ≤ B * ‖h‖ ^ 2 + η * C := by
          rw [hC_expand]; have h0 : 0 ≤ η := hη_pos.le; linarith
      _ ≤ B * ‖h‖ ^ 2 + ε := add_le_add_right hη_C _

/-! ### 2. Canonical Bridge to `RKHS.IsSamplingSet` -/

/-- For `0 < β` and `x : ℝ`, the reproducing kernel vector of `PaleyWienerIcc 0 β` at `(x : ℂ)`
has squared norm `β`. -/
theorem norm_scalarKer_paleyWienerIcc_real_sq {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    ‖RKHS.scalarKer (PaleyWienerIcc 0 β) (x : ℂ)‖ ^ 2 = β := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 β)
  let ψ : ℝ → ℂ := fun ξ ↦ star (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
  have hψ_norm : ∀ ξ : ℝ, ‖ψ ξ‖ = 1 := fun ξ ↦ by
    dsimp only [ψ]
    rw [norm_star, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hψ_mem : MemLp ψ 2 μ :=
    MemLp.of_bound (by dsimp only [ψ]; fun_prop) 1
      (Filter.Eventually.of_forall fun ξ ↦ (hψ_norm ξ).le)
  let kx : Lp ℂ 2 μ := hψ_mem.toLp ψ
  let u : PaleyWienerIcc 0 β := (PaleyWienerIcc.fourierEquiv 0 β).symm kx
  have hu_eq : RKHS.scalarKer (PaleyWienerIcc 0 β) (x : ℂ) = u := by
    refine ext_inner_right ℂ fun f ↦ ?_
    rw [RKHS.inner_scalarKer_left, PaleyWienerIcc.coe_apply, congr_fun (evalEntire_def f) (x : ℂ),
      ← (PaleyWienerIcc.fourierEquiv 0 β).inner_map_map u f]
    have hmap : PaleyWienerIcc.fourierEquiv 0 β u = kx :=
      (PaleyWienerIcc.fourierEquiv 0 β).apply_symm_apply kx
    rw [hmap, L2.inner_def]
    refine (integral_congr_ae ?_).symm
    filter_upwards [hψ_mem.coeFn_toLp, PaleyWienerIcc.coeFn_fourierEquiv 0 β f] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, ← RCLike.star_def, star_star]
  have hu_norm : ‖u‖ = ‖kx‖ := ((PaleyWienerIcc.fourierEquiv 0 β).symm).norm_map kx
  rw [hu_eq, hu_norm]
  have h1 : ((‖kx‖ ^ 2 : ℝ) : ℂ) = ⟪kx, kx⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [L2.inner_def] at h1
  have h2 : (∫ ξ : ℝ, ⟪kx ξ, kx ξ⟫_ℂ ∂μ) = (β : ℂ) := by
    have hcongr : (∫ ξ : ℝ, ⟪kx ξ, kx ξ⟫_ℂ ∂μ) = ∫ _ : ℝ in Set.Icc 0 β, (1 : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hψ_mem.coeFn_toLp] with ξ hξ
      rw [hξ, inner_self_eq_norm_sq_to_K, hψ_norm ξ]
      norm_num
    rw [hcongr, setIntegral_const, Real.volume_real_Icc_of_le hβ.le, sub_zero,
      Complex.real_smul, mul_one]
  exact Complex.ofReal_inj.mp (h1.trans h2)

/-- For `0 < β` and `x : ℝ`, `RKHS.scalarKer (PaleyWienerIcc 0 β) (x : ℂ) ≠ 0`. -/
theorem scalarKer_paleyWienerIcc_real_ne_zero {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    RKHS.scalarKer (PaleyWienerIcc 0 β) (x : ℂ) ≠ 0 := by
  intro h0
  have hsq := norm_scalarKer_paleyWienerIcc_real_sq hβ x
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith

/-- Canonical bridge to `RKHS.IsSamplingSet`: `Λ ⊆ ℝ` is `(A, B)`-sampling for `PW_{[0, β]}` if
and only if `0 < β` and the embedded set `(Complex.ofReal) '' Λ ⊆ ℂ` is `(A / β, B / β)`-sampling
for the reproducing kernel Hilbert space `PaleyWienerIcc 0 β`. -/
theorem isPaleyWienerSamplingSetWith_iff_rkhsIsSamplingSet {β : ℝ} {Λ : Set ℝ} {A B : ℝ} :
    IsPaleyWienerSamplingSetWith β Λ A B ↔
      0 < β ∧ RKHS.IsSamplingSet (PaleyWienerIcc 0 β) (Complex.ofReal '' Λ) (A / β) (B / β) := by
  rw [isPaleyWienerSamplingSetWith_def, RKHS.isSamplingSet_iff]
  refine and_congr_right fun hβ ↦ ?_
  have hker_ne : ∀ z ∈ Complex.ofReal '' Λ, RKHS.scalarKer (PaleyWienerIcc 0 β) z ≠ 0 := by
    rintro _ ⟨x, _, rfl⟩
    exact scalarKer_paleyWienerIcc_real_ne_zero hβ x
  rw [div_pos_iff_of_pos_right hβ, div_le_div_iff_of_pos_right hβ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [and_iff_right hker_ne]
  refine forall_congr' fun f ↦ ?_
  let e : Λ ≃ ↥(Complex.ofReal '' Λ) := Equiv.Set.image Complex.ofReal Λ Complex.ofReal_injective
  let u : Λ → ℝ := fun x ↦ ‖f (x : ℂ)‖ ^ 2
  let v : ↥(Complex.ofReal '' Λ) → ℝ :=
    fun z ↦ ‖f z‖ ^ 2 / ‖RKHS.scalarKer (PaleyWienerIcc 0 β) z‖ ^ 2
  have hve : ∀ x : Λ, v (e x) = β⁻¹ * u x := fun x ↦ by
    change ‖f (x : ℂ)‖ ^ 2 / ‖RKHS.scalarKer (PaleyWienerIcc 0 β) (x : ℂ)‖ ^ 2 =
      β⁻¹ * ‖f (x : ℂ)‖ ^ 2
    rw [norm_scalarKer_paleyWienerIcc_real_sq hβ x, div_eq_inv_mul]
  have hsum_iff : Summable u ↔ Summable v := by
    rw [← e.summable_iff]
    have hcomp : v ∘ e = fun x ↦ β⁻¹ * u x := funext hve
    rw [hcomp]
    refine ⟨fun hu ↦ hu.mul_left β⁻¹, fun hbu ↦ ?_⟩
    refine (hbu.mul_left β).congr fun x ↦ ?_
    exact mul_inv_cancel_left₀ hβ.ne' (u x)
  have htsum : (∑' z : ↥(Complex.ofReal '' Λ), v z) = (∑' x : Λ, u x) / β := by
    rw [← e.tsum_eq v]
    simp_rw [hve]
    rw [tsum_mul_left, inv_mul_eq_div]
  change (Summable u ∧ A * ‖f‖ ^ 2 ≤ (∑' x : Λ, u x) ∧ (∑' x : Λ, u x) ≤ B * ‖f‖ ^ 2) ↔
    (Summable v ∧ (A / β) * ‖f‖ ^ 2 ≤ (∑' z : ↥(Complex.ofReal '' Λ), v z) ∧
      (∑' z : ↥(Complex.ofReal '' Λ), v z) ≤ (B / β) * ‖f‖ ^ 2)
  rw [hsum_iff, htsum, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hβ, div_le_div_iff_of_pos_right hβ]

/-- `Λ ⊆ ℝ` is a sampling set for `PW_{[0, β]}` if and only if `0 < β` and `Complex.ofReal '' Λ`
is an `RKHS.IsSamplingSet` for `PaleyWienerIcc 0 β` for some constants `A', B'`. -/
theorem isPaleyWienerSamplingSet_iff_rkhsIsSamplingSet {β : ℝ} {Λ : Set ℝ} :
    IsPaleyWienerSamplingSet β Λ ↔
      0 < β ∧ ∃ A' B' : ℝ,
        RKHS.IsSamplingSet (PaleyWienerIcc 0 β) (Complex.ofReal '' Λ) A' B' := by
  rw [isPaleyWienerSamplingSet_def]
  constructor
  · rintro ⟨A, B, h⟩
    obtain ⟨hβ, hrkhs⟩ := isPaleyWienerSamplingSetWith_iff_rkhsIsSamplingSet.mp h
    exact ⟨hβ, A / β, B / β, hrkhs⟩
  · rintro ⟨hβ, A', B', hrkhs⟩
    refine ⟨A' * β, B' * β, isPaleyWienerSamplingSetWith_iff_rkhsIsSamplingSet.mpr ⟨hβ, ?_⟩⟩
    rwa [mul_div_cancel_right₀ A' hβ.ne', mul_div_cancel_right₀ B' hβ.ne']

end Papers.arxiv_2104_01121
