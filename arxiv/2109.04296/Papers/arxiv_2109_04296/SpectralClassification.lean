module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Caso-Huerta, Antonio Degasperis,
   Sara Lombardo, Matteo Sommacal, "A new integrable model of long wave-short wave interaction
   and linear stability spectra", arXiv:2109.04296 (v1), https://arxiv.org/abs/2109.04296, DOI:
   https://doi.org/10.1098/rspa.2021.0408. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2109_04296.CubicSpectrum

/-!
# Spectral Classification, Dispersion Relation, and Linear Stability (Section 3.4)

Section 3.4 of `arXiv:2109.04296v1` (`\label{Qz}`–`\label{prop:4}`) under standard Lean axioms:
`Q = 4 Q₁² Q₂`, `Δ_ζ Q₂`, `complexSliceSet` sign classification, dispersion/frequency/gain
identities (`\label{wk}`–`\label{gain3}`), `ζ = 0` counterexample, and Proposition 3.4.
-/

public section

namespace Papers.arxiv_2109_04296

noncomputable section

open Polynomial

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by simp only [Fin.ext_iff]; omega

private lemma mul_cube_pos_iff' {x y : ℝ} : 0 < x * y ^ 3 ↔ 0 < x * y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [show x * y ^ 3 = x * y * y ^ 2 by ring, mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hy)]

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num]; simp

private lemma eval_cubic_map_complex (P : Cubic ℝ) (z : ℂ) :
    (P.toPoly.map (algebraMap ℝ ℂ)).eval z =
      (P.a : ℂ) * z ^ 3 + (P.b : ℂ) * z ^ 2 + (P.c : ℂ) * z + (P.d : ℂ) := by
  simp [Cubic.toPoly, Complex.coe_algebraMap]

private lemma scaled_cubic_roots_im_iff {P : Cubic ℝ} (ha : P.a ≠ 0) :
    (∃ z : ℂ, z.im ≠ 0 ∧ (P.toPoly.map (algebraMap ℝ ℂ)).eval z = 0) ↔ P.discr < 0 := by
  have haC : (P.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hPlc : (P.toPoly.map (algebraMap ℝ ℂ)).leadingCoeff = (P.a : ℂ) := by
    rw [← Cubic.map_toPoly, Cubic.leadingCoeff_of_a_ne_zero haC]; rfl
  obtain ⟨v, hv⟩ := exists_isRootTriple_of_monic_natDegree_three
    (P := C (P.a⁻¹ : ℂ) * P.toPoly.map (algebraMap ℝ ℂ))
    (by rw [Monic, leadingCoeff_mul, leadingCoeff_C, hPlc, inv_mul_cancel₀ haC])
    (by rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero haC)) (fun h0 ↦ haC
        (by simpa [h0] using hPlc.symm)), natDegree_C, zero_add, ← Cubic.map_toPoly,
      Cubic.natDegree_of_a_ne_zero haC])
  have hv' : P.toPoly.map (algebraMap ℝ ℂ) = C (P.a : ℂ) * ∏ i : Fin 3, (X - C (v i)) := by
    rw [← (isRootTriple_iff _ v).mp hv, ← mul_assoc, ← C_mul, mul_inv_cancel₀ haC, C_1, one_mul]
  have hev (z : ℂ) : (P.toPoly.map (algebraMap ℝ ℂ)).eval z = 0 ↔ ∃ i, z = v i := by
    rw [hv', eval_mul, eval_C, mul_eq_zero, or_iff_right haC, eval_prod]
    simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  refine ⟨fun ⟨z, him, hz⟩ ↦ by_contra fun hge ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (hev z).mp hz
    exact him ((cubic_discr_nonneg_iff_forall_im_zero ha hv').mp (not_lt.mp hge) i)
  · obtain ⟨σ, -, h1, -⟩ := (cubic_discr_neg_iff_one_real_two_conj ha hv').mp hneg
    exact ⟨v (σ 1), h1, (hev _).mpr ⟨σ 1, rfl⟩⟩

/-! ### `Λ`-Discriminant `Q(ζ) = 4 Q₁(ζ)² Q₂(ζ)` and Non-Real Spectral Slices -/

/-- `Λ`-cubic data for `polyPcal q r (ζ : ℂ) Λ`. -/
def polyPCubicLambda (q r ζ : ℝ) : Cubic ℝ :=
  ⟨-4, 9 * ζ + 8 * q ^ 2, -2 * (3 * ζ ^ 2 - 3 * q ^ 2 * ζ + 2 * q ^ 4 - 18 * q * r),
    ζ ^ 3 - 2 * q ^ 2 * ζ ^ 2 + q ^ 4 * ζ + 27 * r ^ 2 - 4 * q ^ 3 * r⟩
theorem polyPCubicLambda_def : polyPCubicLambda = fun q r ζ : ℝ ↦
    (⟨-4, 9 * ζ + 8 * q ^ 2, -2 * (3 * ζ ^ 2 - 3 * q ^ 2 * ζ + 2 * q ^ 4 - 18 * q * r),
      ζ ^ 3 - 2 * q ^ 2 * ζ ^ 2 + q ^ 4 * ζ + 27 * r ^ 2 - 4 * q ^ 3 * r⟩ : Cubic ℝ) := by rfl
@[simp] theorem polyPCubicLambda_apply (q r ζ : ℝ) : polyPCubicLambda q r ζ =
    ⟨-4, 9 * ζ + 8 * q ^ 2, -2 * (3 * ζ ^ 2 - 3 * q ^ 2 * ζ + 2 * q ^ 4 - 18 * q * r),
      ζ ^ 3 - 2 * q ^ 2 * ζ ^ 2 + q ^ 4 * ζ + 27 * r ^ 2 - 4 * q ^ 3 * r⟩ := by rfl

/-- Complex polynomial evaluation of `polyPCubicLambda q r ζ` equals `polyPcal q r ζ Λ`. -/
theorem polyPCubicLambda_eval_complex (q r ζ : ℝ) (Λ : ℂ) :
    ((polyPCubicLambda q r ζ).toPoly.map (algebraMap ℝ ℂ)).eval Λ = polyPcal q r (ζ : ℂ) Λ := by
  rw [eval_cubic_map_complex]; simp only [polyPCubicLambda_apply, polyPcal_apply]; push_cast; ring

/-- `Λ`-discriminant `Q(ζ) = Δ_Λ P(ζ, Λ)`. -/
def polyQ (q r ζ : ℝ) : ℝ := (polyPCubicLambda q r ζ).discr
theorem polyQ_def : polyQ = fun q r ζ : ℝ ↦ (polyPCubicLambda q r ζ).discr := by rfl
@[simp] theorem polyQ_apply (q r ζ : ℝ) : polyQ q r ζ = (polyPCubicLambda q r ζ).discr := by rfl

/-- Linear factor `Q₁(ζ) = 18 q ζ + 27 r - 8 q^3`. -/
def polyQ₁ (q r ζ : ℝ) : ℝ := 18 * q * ζ + 27 * r - 8 * q ^ 3
theorem polyQ₁_def : polyQ₁ = fun q r ζ : ℝ ↦ 18 * q * ζ + 27 * r - 8 * q ^ 3 := by rfl
@[simp] theorem polyQ₁_apply (q r ζ : ℝ) :
    polyQ₁ q r ζ = 18 * q * ζ + 27 * r - 8 * q ^ 3 := by rfl

/-- Cubic factor `Q₂(ζ) = ζ^3 - 8 q^2 ζ^2 + 8 q (2 q^3 - 9 r) ζ + 4 r (8 q^3 - 27 r)`. -/
def polyQ₂ (q r ζ : ℝ) : ℝ :=
  ζ ^ 3 - 8 * q ^ 2 * ζ ^ 2 + 8 * q * (2 * q ^ 3 - 9 * r) * ζ + 4 * r * (8 * q ^ 3 - 27 * r)
theorem polyQ₂_def : polyQ₂ = fun q r ζ : ℝ ↦ ζ ^ 3 - 8 * q ^ 2 * ζ ^ 2 +
    8 * q * (2 * q ^ 3 - 9 * r) * ζ + 4 * r * (8 * q ^ 3 - 27 * r) := by rfl
@[simp] theorem polyQ₂_apply (q r ζ : ℝ) : polyQ₂ q r ζ = ζ ^ 3 - 8 * q ^ 2 * ζ ^ 2 +
    8 * q * (2 * q ^ 3 - 9 * r) * ζ + 4 * r * (8 * q ^ 3 - 27 * r) := by rfl

/-- Cubic data `polyQ₂Cubic q r` representing `polyQ₂ q r ζ`. -/
def polyQ₂Cubic (q r : ℝ) : Cubic ℝ :=
  ⟨1, -8 * q ^ 2, 8 * q * (2 * q ^ 3 - 9 * r), 4 * r * (8 * q ^ 3 - 27 * r)⟩
theorem polyQ₂Cubic_def : polyQ₂Cubic = fun q r : ℝ ↦ (⟨1, -8 * q ^ 2,
    8 * q * (2 * q ^ 3 - 9 * r), 4 * r * (8 * q ^ 3 - 27 * r)⟩ : Cubic ℝ) := by rfl
@[simp] theorem polyQ₂Cubic_apply (q r : ℝ) : polyQ₂Cubic q r =
    ⟨1, -8 * q ^ 2, 8 * q * (2 * q ^ 3 - 9 * r), 4 * r * (8 * q ^ 3 - 27 * r)⟩ := by rfl

/-- Evaluation of `polyQ₂Cubic q r` recovers `polyQ₂ q r ζ`. -/
theorem polyQ₂Cubic_eval (q r ζ : ℝ) : (polyQ₂Cubic q r).toPoly.eval ζ = polyQ₂ q r ζ := by
  rw [Cubic.eval_toPoly, polyQ₂Cubic_apply, polyQ₂_apply]; ring

/-- Factorization `Q(ζ) = 4 Q₁(ζ)² Q₂(ζ)`. -/
theorem polyQ_eq_four_mul_sq_mul (q r ζ : ℝ) :
    polyQ q r ζ = 4 * polyQ₁ q r ζ ^ 2 * polyQ₂ q r ζ := by
  simp only [polyQ_apply, polyPCubicLambda_apply, Cubic.discr, polyQ₁_apply, polyQ₂_apply]; ring

/-- Discriminant of `Q₂`: `Δ_ζ Q₂ = 16 r (16 q^3 - 27 r)^3`. -/
theorem polyQ₂_discr (q r : ℝ) :
    (polyQ₂Cubic q r).discr = 16 * r * (16 * q ^ 3 - 27 * r) ^ 3 := by
  simp only [Cubic.discr, polyQ₂Cubic_apply]; ring

private lemma polyQ₂_syzygy (q r ζ : ℝ) : 324 * q ^ 2 * polyQ₂ q r ζ =
    polyQ₁ q r ζ * (18 * q * ζ ^ 2 - (136 * q ^ 3 + 27 * r) * ζ - 1296 * q ^ 2 * r) +
      ζ * (64 * q ^ 3 + 27 * r) ^ 2 := by simp only [polyQ₁_apply, polyQ₂_apply]; ring

/-- At any zero of `Q₁`, `5832 q⁶ Q₂(ζ) = (8 q⁴ - 27 q r)(64 q⁴ + 27 q r)²`. -/
theorem polyQ₂_at_polyQ₁_zero {q r ζ : ℝ} (h : polyQ₁ q r ζ = 0) :
    5832 * q ^ 6 * polyQ₂ q r ζ = (8 * q ^ 4 - 27 * q * r) * (64 * q ^ 4 + 27 * q * r) ^ 2 := by
  have h1 := polyQ₂_syzygy q r ζ; rw [h, zero_mul, zero_add] at h1; simp only [polyQ₁_apply] at h
  linear_combination 18 * q ^ 4 * h1 + q ^ 3 * (64 * q ^ 3 + 27 * r) ^ 2 * h

/-- Whenever `0 ≤ ζ` and `Q₁(ζ) = 0`, necessarily `0 ≤ Q₂(ζ)`. -/
theorem polyQ₂_nonneg_of_polyQ₁_eq_zero {q r ζ : ℝ} (hζ : 0 ≤ ζ) (h : polyQ₁ q r ζ = 0) :
    0 ≤ polyQ₂ q r ζ := by
  rcases eq_or_ne q 0 with rfl | _
  · simp only [polyQ₁_apply] at h
    simpa [polyQ₂_apply, show r = 0 by linarith] using pow_nonneg hζ 3
  · have h1 := polyQ₂_syzygy q r ζ; rw [h, zero_mul, zero_add] at h1
    exact nonneg_of_mul_nonneg_right (h1 ▸ mul_nonneg hζ (sq_nonneg _)) (by positivity)

/-- For all `q, r` and all `ζ ≥ 0`, `Q(ζ) < 0 ↔ Q₂(ζ) < 0`. -/
theorem polyQ_lt_zero_iff_polyQ₂_lt_zero {q r ζ : ℝ} (hζ : 0 ≤ ζ) :
    polyQ q r ζ < 0 ↔ polyQ₂ q r ζ < 0 := by
  rw [polyQ_eq_four_mul_sq_mul]
  exact ⟨fun h ↦ by_contra fun hg ↦ h.not_ge (mul_nonneg (by positivity) (not_lt.mp hg)),
    fun hn ↦ mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_ne_zero fun h0 ↦
      hn.not_ge (polyQ₂_nonneg_of_polyQ₁_eq_zero hζ h0))) hn⟩

/-- For `ζ ≥ 0`, there is a non-real `Λ` with `P(ζ, Λ) = 0` iff `Q₂(ζ) < 0`. -/
theorem exists_complex_Lambda_at_zeta_iff {q r ζ : ℝ} (hζ : 0 ≤ ζ) :
    (∃ Λ : ℂ, Λ.im ≠ 0 ∧ polyPcal q r (ζ : ℂ) Λ = 0) ↔ polyQ₂ q r ζ < 0 := by
  simp_rw [← polyPCubicLambda_eval_complex, scaled_cubic_roots_im_iff
    (P := polyPCubicLambda q r ζ) (by simp), ← polyQ_apply, polyQ_lt_zero_iff_polyQ₂_lt_zero hζ]

/-! ### Complete `Q₂` Sign Classification across `(q, r)` -/

/-- Set of nonnegative `ζ ≥ 0` supporting non-real spectral points `Λ`. -/
def complexSliceSet (q r : ℝ) : Set ℝ := {ζ : ℝ | 0 ≤ ζ ∧ polyQ₂ q r ζ < 0}
theorem complexSliceSet_def :
    complexSliceSet = fun q r : ℝ ↦ {ζ : ℝ | 0 ≤ ζ ∧ polyQ₂ q r ζ < 0} := by rfl
@[simp] theorem mem_complexSliceSet_iff (q r ζ : ℝ) :
    ζ ∈ complexSliceSet q r ↔ 0 ≤ ζ ∧ polyQ₂ q r ζ < 0 := Iff.rfl

/-- At `r = 0`, `complexSliceSet q 0 = ∅` (`0G 0B 0L`). -/
theorem complexSliceSet_r_eq_zero (q : ℝ) : complexSliceSet q 0 = ∅ := by
  ext ζ; simp only [mem_complexSliceSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hζ; rw [polyQ₂_apply]; ring_nf; nlinarith [mul_nonneg hζ (sq_nonneg (ζ - 4 * q ^ 2))]

/-- At `r = 0`, the stability spectrum is the nonnegative real half-line `[0, ∞)`. -/
theorem stabilitySpectrumLambda_r_eq_zero (q : ℝ) :
    stabilitySpectrumLambda q 0 = Complex.ofReal '' Set.Ici 0 := by
  have hd (x : ℝ) : discrimW q 0 x = 4 * x * (x - q ^ 2) ^ 2 := by rw [discrimW_apply]; ring
  ext Λ; simp only [Set.mem_image, Set.mem_Ici]
  refine ⟨fun hΛ ↦ ?_, fun ⟨x, _, hxΛ⟩ ↦
    hxΛ ▸ by rw [mem_stabilitySpectrumLambda_real_iff, hd]; positivity⟩
  obtain ⟨ζ, hζ, hP⟩ := (mem_stabilitySpectrumLambda_iff_exists_polyPcal q 0 Λ).mp hΛ
  have him : Λ.im = 0 := by_contra fun hne ↦ (complexSliceSet_r_eq_zero q ▸
    (⟨hζ, (exists_complex_Lambda_at_zeta_iff hζ).mp ⟨Λ, hne, hP⟩⟩ : ζ ∈ complexSliceSet q 0) :
    ζ ∈ (∅ : Set ℝ))
  have hΛeq : (Λ.re : ℂ) = Λ := Complex.ext rfl him.symm
  have hr := (mem_stabilitySpectrumLambda_real_iff q 0 Λ.re).mp (hΛeq ▸ hΛ); rw [hd] at hr
  refine ⟨Λ.re, by_contra fun hlt ↦ ?_, hΛeq⟩
  nlinarith [not_le.mp hlt, sq_pos_of_ne_zero (by nlinarith [sq_nonneg q] : Λ.re - q ^ 2 ≠ 0)]

private lemma isRootTriple_charPolyLambda_r0 {q : ℝ} {Λ s : ℂ} (hs : s ^ 2 = Λ) :
    IsRootTriple (charPolyLambda q 0 Λ) ![s, -s, (q : ℂ)] := by
  rw [isRootTriple_iff, Fin.prod_univ_three, charPolyLambda_apply, ← hs]
  simp [C_neg, C_pow]; ring

/-- Explicit root triple and wave numbers `k_0, k_1, k_2` when `r = 0` and `0 ≤ Λ`. -/
theorem kDiff_r_eq_zero {q Λ : ℝ} (hΛ : 0 ≤ Λ) :
    let s : ℂ := ((Real.sqrt Λ : ℝ) : ℂ); let w : Fin 3 → ℂ := ![s, -s, (q : ℂ)]
    IsRootTriple (charPolyLambda q 0 (Λ : ℂ)) w ∧
      kDiff w 0 = -(q : ℂ) - s ∧ kDiff w 1 = (q : ℂ) - s ∧ kDiff w 2 = 2 * s :=
  ⟨isRootTriple_charPolyLambda_r0 (by rw [← Complex.ofReal_pow, Real.sq_sqrt hΛ]),
    by simp [kDiff_apply]; ring, by simp [kDiff_apply], by simp [kDiff_apply]; ring⟩

private lemma sq_mul_polyQ₂_zero (q r : ℝ) :
    q ^ 2 * polyQ₂ q r 0 = 4 * (q * r) * (8 * q ^ 4 - 27 * (q * r)) := by rw [polyQ₂_apply]; ring

private lemma polyQ₂_zero_lt_zero_of_qr {q r : ℝ}
    (h : q * r < 0 ∨ (8 / 27 : ℝ) * q ^ 4 < q * r) : polyQ₂ q r 0 < 0 := by
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by rcases h with h | h <;> simp [h0] at h
  rcases h with h | h <;> nlinarith [sq_nonneg (q ^ 2), sq_mul_polyQ₂_zero q r]

private lemma complexSliceSet_eq_Ioo_of {q r a b : ℝ} (ha : 0 ≤ a)
    (hiff : ∀ ζ, 0 ≤ ζ → (polyQ₂ q r ζ < 0 ↔ ζ ∈ Set.Ioo a b)) :
    complexSliceSet q r = Set.Ioo a b :=
  Set.ext fun ζ ↦ ⟨fun ⟨hζ, hn⟩ ↦ (hiff ζ hζ).mp hn,
    fun hm ↦ ⟨ha.trans hm.1.le, (hiff ζ (ha.trans hm.1.le)).mpr hm⟩⟩

private lemma complexSliceSet_eq_Ico_of {q r b : ℝ}
    (hiff : ∀ ζ, 0 ≤ ζ → (polyQ₂ q r ζ < 0 ↔ ζ < b)) : complexSliceSet q r = Set.Ico 0 b := by
  ext ζ; simp only [mem_complexSliceSet_iff, Set.mem_Ico, and_congr_right_iff]; exact hiff ζ

private lemma polyQ₂_pos_discr_roots {q r : ℝ} (hlo : 0 < q * r)
    (hhi : q * r < (16 / 27 : ℝ) * q ^ 4) :
    0 < (polyQ₂Cubic q r).discr ∧ (polyQ₂Cubic q r).realRoot1 < 0 ∧
      0 < (polyQ₂Cubic q r).realRoot3 ∧ ∀ ζ : ℝ, 0 ≤ ζ → (polyQ₂ q r ζ < 0 ↔
        ζ ∈ Set.Ioo (polyQ₂Cubic q r).realRoot2 (polyQ₂Cubic q r).realRoot3) := by
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by simp [h0] at hlo
  have hdisc : 0 < (polyQ₂Cubic q r).discr := by
    rw [polyQ₂_discr, mul_assoc, mul_pos_iff_of_pos_left (by norm_num), mul_cube_pos_iff']
    nlinarith [show q ^ 2 * (r * (16 * q ^ 3 - 27 * r)) = (q * r) * (16 * q ^ 4 - 27 * (q * r))
      by ring, mul_pos hlo (by linarith : 0 < 16 * q ^ 4 - 27 * (q * r))]
  set P := polyQ₂Cubic q r; have ha : (0 : ℝ) < P.a := by simp [P]
  have hΔ₀ := Cubic.deltaZero_pos_of_discr_pos ha.ne' hdisc
  have h12 := Cubic.realRoot1_lt_realRoot2_of_discr_pos ha hdisc
  have h23 := Cubic.realRoot2_lt_realRoot3_of_discr_pos ha hdisc
  have hz3 : 0 < P.realRoot3 := by_contra fun hle ↦ by
    have hsum : P.realRoot1 + P.realRoot2 + P.realRoot3 = 8 * q ^ 2 := by
      simpa [P] using Cubic.sum_realRoots ha
    linarith [not_lt.mp hle, sq_nonneg q]
  have hz1 : P.realRoot1 < 0 := by_contra fun hge ↦ by
    have h1 := not_lt.mp hge
    have hm : P.realRoot1 * P.realRoot2 + P.realRoot1 * P.realRoot3 +
        P.realRoot2 * P.realRoot3 = 8 * q * (2 * q ^ 3 - 9 * r) := by
      simpa [P] using Cubic.mul_add_mul_realRoots ha hΔ₀
    have hm2 : 72 * (q * r) ≤ 16 * q ^ 4 := by
      nlinarith [show 8 * q * (2 * q ^ 3 - 9 * r) = 16 * q ^ 4 - 72 * (q * r) by ring]
    have hp : P.realRoot1 * P.realRoot2 * P.realRoot3 = 4 * r * (27 * r - 8 * q ^ 3) := by
      rw [Cubic.prod_realRoots ha hdisc.le hΔ₀]; simp [P]; ring
    nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < 4 * (q * r))
        (by linarith [pow_pos hq2 2] : 27 * (q * r) - 8 * q ^ 4 < 0),
      show q ^ 2 * (4 * r * (27 * r - 8 * q ^ 3)) = 4 * (q * r) * (27 * (q * r) - 8 * q ^ 4)
        by ring, mul_nonneg hq2.le (mul_nonneg (mul_nonneg h1 (h1.trans_lt h12).le) hz3.le)]
  refine ⟨hdisc, hz1, hz3, fun ζ hζ ↦ ?_⟩
  rw [← polyQ₂Cubic_eval, Cubic.eval_toPoly_neg_iff ha hdisc]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ absurd (hz1.trans_le hζ) hlt.asymm) id, Or.inr⟩

/-- Strict LG-type regime `0 < q r < (8 / 27) q^4` (`1G 0B 1L`). -/
theorem complexSliceSet_strict_LG {q r : ℝ} (hlo : 0 < q * r)
    (hhi : q * r < (8 / 27 : ℝ) * q ^ 4) :
    (polyQ₂Cubic q r).realRoot1 < 0 ∧ 0 < (polyQ₂Cubic q r).realRoot2 ∧
      (polyQ₂Cubic q r).realRoot2 < (polyQ₂Cubic q r).realRoot3 ∧
      complexSliceSet q r = Set.Ioo (polyQ₂Cubic q r).realRoot2 (polyQ₂Cubic q r).realRoot3 ∧
      HasNonDegenerateRealSpectralGap q r := by
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by simp [h0] at hlo
  obtain ⟨hdisc, hz1, hz3, hiff⟩ := polyQ₂_pos_discr_roots hlo (by linarith [pow_pos hq2 2])
  set P := polyQ₂Cubic q r; have ha : (0 : ℝ) < P.a := by simp [P]
  have hz2 : 0 < P.realRoot2 := ((Cubic.eval_toPoly_pos_iff ha hdisc).mp (by
    rw [polyQ₂Cubic_eval]; nlinarith [sq_mul_polyQ₂_zero q r])).elim And.right
    fun h ↦ absurd h hz3.asymm
  refine ⟨hz1, hz2, Cubic.realRoot2_lt_realRoot3_of_discr_pos ha hdisc,
    complexSliceSet_eq_Ioo_of hz2.le hiff, (hasNonDegenerateRealSpectralGap_iff' q r).mpr ?_⟩
  nlinarith [mul_pos hlo (by linarith [pow_pos hq2 2] : 0 < 8 * q ^ 4 - 27 * (q * r)),
    show q ^ 2 * (r * (8 * q ^ 3 - 27 * r)) = (q * r) * (8 * q ^ 4 - 27 * (q * r)) by ring]

/-- Threshold factorization `P(0, Λ) = -4 (Λ + q²/3)² (Λ - 8q²/3)` at `27 r = 8 q³`. -/
theorem polyPcal_zero_threshold_LG {q r : ℝ} (hr : 27 * r = 8 * q ^ 3) (Λ : ℂ) :
    polyPcal q r 0 Λ =
      -4 * (Λ + (1 / 3 : ℂ) * (q : ℂ) ^ 2) ^ 2 * (Λ - (8 / 3 : ℂ) * (q : ℂ) ^ 2) := by
  have h := congrArg (algebraMap ℝ ℂ) hr; push_cast at h
  rw [polyPcal_apply, show (r : ℂ) = (8 / 27 : ℂ) * (q : ℂ) ^ 3 by linear_combination h / 27]
  ring

/-- Threshold LG-type regime `q ≠ 0 ∧ 27 r = 8 q^3` (`1G 0B 1L`). -/
theorem complexSliceSet_threshold_LG {q r : ℝ} (hq : q ≠ 0) (hr : 27 * r = 8 * q ^ 3) :
    (polyQ₂Cubic q r).realRoot1 < 0 ∧ (polyQ₂Cubic q r).realRoot2 = 0 ∧
      0 < (polyQ₂Cubic q r).realRoot3 ∧
      complexSliceSet q r = Set.Ioo 0 (polyQ₂Cubic q r).realRoot3 ∧ HasRealSpectralGap q r := by
  have hqr : q * r = (8 / 27 : ℝ) * q ^ 4 := by linear_combination q * hr / 27
  obtain ⟨hdisc, hz1, hz3, hiff⟩ := polyQ₂_pos_discr_roots
    (by rw [hqr]; positivity) (by rw [hqr]; linarith [pow_pos (sq_pos_of_ne_zero hq) 2])
  set P := polyQ₂Cubic q r; have ha : (0 : ℝ) < P.a := by simp [P]
  have h0 : P.toPoly.eval 0 = 0 := by
    rw [polyQ₂Cubic_eval, polyQ₂_apply]; linear_combination -4 * r * hr
  rw [Cubic.eval_toPoly_eq_zero_iff ha hdisc.le
    (Cubic.deltaZero_pos_of_discr_pos ha.ne' hdisc)] at h0
  have hz2 : P.realRoot2 = 0 :=
    h0.elim (fun h ↦ absurd h.symm hz1.ne) (·.elim Eq.symm fun h ↦ absurd h.symm hz3.ne')
  exact ⟨hz1, hz2, hz3, complexSliceSet_eq_Ioo_of le_rfl (by simpa [hz2] using hiff),
    (hasRealSpectralGap_iff q r).mpr ⟨by rw [hqr]; positivity, hqr.le⟩⟩

/-- B-type regime with positive discriminant `(8 / 27) q^4 < q r < (16 / 27) q^4` (`0G 1B 0L`). -/
theorem complexSliceSet_B_pos_discr {q r : ℝ} (hlo : (8 / 27 : ℝ) * q ^ 4 < q * r)
    (hhi : q * r < (16 / 27 : ℝ) * q ^ 4) :
    (polyQ₂Cubic q r).realRoot1 < (polyQ₂Cubic q r).realRoot2 ∧
      (polyQ₂Cubic q r).realRoot2 < 0 ∧ 0 < (polyQ₂Cubic q r).realRoot3 ∧
      complexSliceSet q r = Set.Ico 0 (polyQ₂Cubic q r).realRoot3 ∧ ¬ HasRealSpectralGap q r := by
  obtain ⟨hdisc, hz1, hz3, hiff⟩ :=
    polyQ₂_pos_discr_roots (by linarith [show 0 ≤ q ^ 4 by positivity]) hhi
  set P := polyQ₂Cubic q r; have ha : (0 : ℝ) < P.a := by simp [P]
  have hz2 : P.realRoot2 < 0 := ((Cubic.eval_toPoly_neg_iff ha hdisc).mp (polyQ₂Cubic_eval q r 0 ▸
    polyQ₂_zero_lt_zero_of_qr (Or.inr hlo))).elim (fun h ↦ absurd h hz1.asymm) And.left
  exact ⟨Cubic.realRoot1_lt_realRoot2_of_discr_pos ha hdisc, hz2, hz3,
    complexSliceSet_eq_Ico_of fun ζ h0 ↦ ⟨fun hn ↦ ((hiff ζ h0).mp hn).2,
      fun h3 ↦ (hiff ζ h0).mpr ⟨hz2.trans_le h0, h3⟩⟩,
    fun hg ↦ by linarith [(hasRealSpectralGap_iff q r).mp hg]⟩

/-- Boundary factorization `Q₂(ζ) = (ζ - (32/3) q²)(ζ + (4/3) q²)²` when `27 r = 16 q³`. -/
theorem polyQ₂_boundary_sixteen_twenty_sevenths {q r : ℝ} (hr : 27 * r = 16 * q ^ 3) (ζ : ℝ) :
    polyQ₂ q r ζ = (ζ - (32 / 3 : ℝ) * q ^ 2) * (ζ + (4 / 3 : ℝ) * q ^ 2) ^ 2 := by
  rw [polyQ₂_apply, show r = (16 / 27 : ℝ) * q ^ 3 by linarith]; ring

/-- B-type boundary regime `q ≠ 0 ∧ 27 r = 16 q^3` (`Δ(Q₂) = 0`, `0G 1B 0L`). -/
theorem complexSliceSet_B_discr_eq_zero {q r : ℝ} (hq : q ≠ 0) (hr : 27 * r = 16 * q ^ 3) :
    0 < (32 / 3 : ℝ) * q ^ 2 ∧
      complexSliceSet q r = Set.Ico 0 ((32 / 3 : ℝ) * q ^ 2) ∧ ¬ HasRealSpectralGap q r := by
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  refine ⟨by positivity, complexSliceSet_eq_Ico_of fun ζ _ ↦ ?_, fun hg ↦ ?_⟩
  · rw [polyQ₂_boundary_sixteen_twenty_sevenths hr]
    exact ⟨fun h ↦ sub_neg.mp (by nlinarith [sq_nonneg (ζ + (4 / 3 : ℝ) * q ^ 2)]),
      fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity)⟩
  · nlinarith [(hasRealSpectralGap_iff q r).mp hg,
      show q * r = (16 / 27 : ℝ) * q ^ 4 by linear_combination q * hr / 27, pow_pos hq2 2]

/-- B-type regime with negative discriminant `q r < 0 ∨ (16 / 27) q^4 < q r` (`0G 1B 0L`).
Note `8 * q ^ 2 < ζ₃` means `2 * μ = 8 * q ^ 2 - ζ₃ < 0`, so `0 < μ` forces `q * r < 0`. -/
theorem complexSliceSet_B_neg_discr {q r : ℝ}
    (h : q * r < 0 ∨ (16 / 27 : ℝ) * q ^ 4 < q * r) :
    ∃ ζ₃ : ℝ, 0 < ζ₃ ∧ (∀ ζ : ℝ, polyQ₂ q r ζ = 0 ↔ ζ = ζ₃) ∧
      complexSliceSet q r = Set.Ico 0 ζ₃ ∧ ¬ HasRealSpectralGap q r ∧ polyQ q r 0 < 0 ∧
      ((16 / 27 : ℝ) * q ^ 4 < q * r → 8 * q ^ 2 < ζ₃) := by
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by rcases h with h | h <;> simp [h0] at h
  have hq4 : 0 < q ^ 4 := by nlinarith
  have hdisc : (polyQ₂Cubic q r).discr < 0 := by
    rw [polyQ₂_discr, mul_assoc]; refine mul_neg_of_pos_of_neg (by norm_num) (neg_pos.mp ?_)
    rw [show -(r * (16 * q ^ 3 - 27 * r) ^ 3) = (-r) * (16 * q ^ 3 - 27 * r) ^ 3 by ring,
      mul_cube_pos_iff']
    have hm : q ^ 2 * (r * (16 * q ^ 3 - 27 * r)) = (q * r) * (16 * q ^ 4 - 27 * (q * r)) := by
      ring
    rcases h with hn | hh <;> nlinarith
  obtain ⟨ζ₃, hζ₃⟩ := exists_unique_real_root_of_discr_neg (P := polyQ₂Cubic q r) (by simp) hdisc
  have hq2_0 := polyQ₂_zero_lt_zero_of_qr (h.imp id fun hh ↦ by nlinarith)
  refine ⟨ζ₃, ((hζ₃ 0).2.1).mp (polyQ₂Cubic_eval q r 0 ▸ hq2_0),
    fun ζ ↦ by simpa only [polyQ₂Cubic_eval] using (hζ₃ ζ).1,
    complexSliceSet_eq_Ico_of fun ζ _ ↦ by simpa only [polyQ₂Cubic_eval] using (hζ₃ ζ).2.1,
    fun hg ↦ by have := (hasRealSpectralGap_iff q r).mp hg; rcases h with hn | hh <;> nlinarith,
    (polyQ_lt_zero_iff_polyQ₂_lt_zero le_rfl).mpr hq2_0, fun hh ↦ ((hζ₃ (8 * q ^ 2)).2.1).mp ?_⟩
  have hmul8 : q ^ 2 * polyQ₂ q r (8 * q ^ 2) < 0 := by
    rw [polyQ₂_apply]; ring_nf; nlinarith [mul_pos hq4 (sub_pos.mpr hh), sq_nonneg (q * r)]
  rw [polyQ₂Cubic_eval]; nlinarith

/-- Non-real conjugate endpoints at `ζ = 0` exist (`Q(0) < 0`) across every B-type regime. -/
theorem polyQ_zero_lt_zero_of_B_regime {q r : ℝ}
    (h : (q * r < 0 ∨ (8 / 27 : ℝ) * q ^ 4 < q * r) ∨ (q = 0 ∧ r ≠ 0)) : polyQ q r 0 < 0 := by
  rw [polyQ_lt_zero_iff_polyQ₂_lt_zero le_rfl]
  exact h.elim polyQ₂_zero_lt_zero_of_qr fun ⟨hq, hr⟩ ↦ by
    rw [hq, polyQ₂_apply]; nlinarith [sq_pos_of_ne_zero hr]

/-- Factorization `P(ζ, Λ) = -(4 Λ - ζ)(Λ - ζ)² + 27 r²` when `q = 0`. -/
theorem polyPcal_q_eq_zero (r : ℝ) (ζ Λ : ℂ) :
    polyPcal 0 r ζ Λ = -(4 * Λ - ζ) * (Λ - ζ) ^ 2 + 27 * (r : ℂ) ^ 2 := by
  rw [polyPcal_apply]; push_cast; ring

/-- When `q = 0` and `r ≠ 0`, `complexSliceSet 0 r = [0, (108 r²)^(1/3))` (`0G 1B 0L`). -/
theorem complexSliceSet_q_eq_zero {r : ℝ} (hr : r ≠ 0) :
    0 < (108 * r ^ 2) ^ (1 / 3 : ℝ) ∧
      complexSliceSet 0 r = Set.Ico 0 ((108 * r ^ 2) ^ (1 / 3 : ℝ)) := by
  refine ⟨Real.rpow_pos_of_pos (by positivity) _, complexSliceSet_eq_Ico_of fun ζ _ ↦ ?_⟩
  rw [show polyQ₂ 0 r ζ = ζ ^ 3 - ((108 * r ^ 2) ^ (1 / 3 : ℝ)) ^ 3 by
      rw [polyQ₂_apply, rpow_one_third_cube (by positivity)]; ring, sub_neg]
  exact (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).lt_iff_lt

/-- When `q = 0` and `r ≠ 0`, the real part of the spectrum is `[(27/4 · r²)^(1/3), ∞)`. -/
theorem real_spectrum_q_eq_zero {r : ℝ} (hr : r ≠ 0) (Λ : ℝ) :
    (Λ : ℂ) ∈ stabilitySpectrumLambda 0 r ↔ ((27 / 4 : ℝ) * r ^ 2) ^ (1 / 3 : ℝ) ≤ Λ := by
  set Λ₀ : ℝ := ((27 / 4 : ℝ) * r ^ 2) ^ (1 / 3 : ℝ)
  rw [mem_stabilitySpectrumLambda_real_iff, show discrimW 0 r Λ = 4 * (Λ ^ 3 - Λ₀ ^ 3) by
      rw [discrimW_apply, rpow_one_third_cube (by positivity)]; ring,
    mul_nonneg_iff_of_pos_left (by norm_num), sub_nonneg]
  exact (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).le_iff_le

private lemma exp_two_pi_i_div_three_props :
    let ωp : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let ωm : ℂ := Complex.exp (-2 * Real.pi * Complex.I / 3)
    ωp ^ 3 = 1 ∧ ωm ^ 3 = 1 ∧ ωp.im ≠ 0 ∧ ωm.im ≠ 0 ∧ ωm ^ 2 = ωp := by
  intro ωp ωm
  have hconj : ωm = starRingEnd ℂ ωp := by
    dsimp [ωp, ωm]; rw [← Complex.exp_conj]; congr 1
    simp [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  have hp3 : ωp ^ 3 = 1 := by dsimp [ωp]; rw [← Complex.exp_nat_mul, show (3 : ℕ) *
    (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I by push_cast; ring]; simp
  have hm3 : ωm ^ 3 = 1 := by rw [hconj, ← map_pow, hp3, map_one]
  have hmp : ωm * ωp = 1 := by dsimp [ωp, ωm]; rw [← Complex.exp_add]; ring_nf; simp
  have hpim : ωp.im = Real.sqrt 3 / 2 := by
    dsimp [ωp]; rw [show (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
  exact ⟨hp3, hm3, by rw [hpim]; positivity,
    (by rw [hconj, Complex.conj_im, hpim]; exact neg_ne_zero.mpr (by positivity)),
    by linear_combination -ωm ^ 2 * hmp + ωp * hm3⟩

/-- Collision point `Λ_B = ζ₃/2 = 2^(1/3) Λ₀` and non-real endpoints `Λ₀ exp(± 2πi/3)` for
`q = 0, r ≠ 0`. -/
theorem q_eq_zero_collision_and_endpoints {r : ℝ} (hr : r ≠ 0) :
    let ζ₃ : ℝ := (108 * r ^ 2) ^ (1 / 3 : ℝ); let Λ₀ : ℝ := ((27 / 4 : ℝ) * r ^ 2) ^ (1 / 3 : ℝ)
    let ωp : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let ωm : ℂ := Complex.exp (-2 * Real.pi * Complex.I / 3)
    (∀ Λ : ℂ, polyPcal 0 r (ζ₃ : ℂ) Λ =
        -4 * (Λ - ((ζ₃ / 2 : ℝ) : ℂ)) ^ 2 * (Λ - ((5 / 4 * ζ₃ : ℝ) : ℂ))) ∧
      ζ₃ / 2 = (2 : ℝ) ^ (1 / 3 : ℝ) * Λ₀ ∧ ((ζ₃ / 2 : ℝ) : ℂ) ∈ stabilitySpectrumLambda 0 r ∧
      ((Λ₀ : ℂ) * ωp).im ≠ 0 ∧ polyPcal 0 r 0 ((Λ₀ : ℂ) * ωp) = 0 ∧
      (Λ₀ : ℂ) * ωp ∈ stabilitySpectrumLambda 0 r ∧ ((Λ₀ : ℂ) * ωm).im ≠ 0 ∧
      polyPcal 0 r 0 ((Λ₀ : ℂ) * ωm) = 0 ∧ (Λ₀ : ℂ) * ωm ∈ stabilitySpectrumLambda 0 r := by
  intro ζ₃ Λ₀ ωp ωm
  have hζ₃ : ζ₃ ^ 3 = 108 * r ^ 2 := rpow_one_third_cube (by positivity)
  have hΛ₀p : 0 < Λ₀ := Real.rpow_pos_of_pos (by positivity) _
  have hΛ₀ : Λ₀ ^ 3 = (27 / 4 : ℝ) * r ^ 2 := rpow_one_third_cube (by positivity)
  have hΛ₀C : (Λ₀ : ℂ) ^ 3 = (27 / 4 : ℂ) * (r : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hΛ₀]; push_cast; ring
  have hLB : ζ₃ / 2 = (2 : ℝ) ^ (1 / 3 : ℝ) * Λ₀ :=
    (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).injective (by
      rw [div_pow, hζ₃, mul_pow, rpow_one_third_cube (x := 2) (by norm_num), hΛ₀]; ring)
  obtain ⟨hωp3, hωm3, himp, himm, -⟩ := exp_two_pi_i_div_three_props
  have endpt (ω : ℂ) (hω3 : ω ^ 3 = 1) (hωim : ω.im ≠ 0) : ((Λ₀ : ℂ) * ω).im ≠ 0 ∧
      polyPcal 0 r 0 ((Λ₀ : ℂ) * ω) = 0 ∧ (Λ₀ : ℂ) * ω ∈ stabilitySpectrumLambda 0 r := by
    have hP : polyPcal 0 r 0 ((Λ₀ : ℂ) * ω) = 0 := by
      rw [polyPcal_q_eq_zero]; linear_combination -4 * (Λ₀ : ℂ) ^ 3 * hω3 - 4 * hΛ₀C
    exact ⟨by simpa [Complex.mul_im] using mul_ne_zero hΛ₀p.ne' hωim, hP,
      (mem_stabilitySpectrumLambda_iff_exists_polyPcal 0 r _).mpr ⟨0, le_rfl, hP⟩⟩
  have hp := endpt ωp hωp3 himp; have hm := endpt ωm hωm3 himm
  exact ⟨fun Λ ↦ by rw [polyPcal_q_eq_zero, show (r : ℂ) ^ 2 = (ζ₃ : ℂ) ^ 3 / 108 by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hζ₃]; push_cast; ring]; push_cast; ring,
    hLB, (real_spectrum_q_eq_zero hr (ζ₃ / 2)).mpr (hLB ▸
      le_mul_of_one_le_left hΛ₀p.le (Real.one_le_rpow (by norm_num) (by norm_num))),
    hp.1, hp.2.1, hp.2.2, hm.1, hm.2.1, hm.2.2⟩

/-! ### Dispersion Relation, Frequencies, and Gain Function -/

private lemma vieta_of_isRootTriple_charPolyLambda {q r : ℝ} {Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) : w 0 + w 1 + w 2 = (q : ℂ) ∧
      Λ = -(w 0 * w 1 + w 0 * w 2 + w 1 * w 2) ∧ (r : ℂ) =
        (w 0 + w 1 + w 2) * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) - w 0 * w 1 * w 2 := by
  rw [isRootTriple_iff, show charPolyLambda q r Λ = (⟨1, -(q : ℂ), -Λ,
    (q : ℂ) * Λ + (r : ℂ)⟩ : Cubic ℂ).toPoly by simp [Cubic.toPoly]; ring, Fin.prod_univ_three,
    Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hw
  have h1 : w 0 + w 1 + w 2 = (q : ℂ) := by linear_combination congrArg Cubic.b hw
  have h2 : Λ = -(w 0 * w 1 + w 0 * w 2 + w 1 * w 2) := by linear_combination -congrArg Cubic.c hw
  exact ⟨h1, h2, by linear_combination congrArg Cubic.d hw - (q : ℂ) * h2 -
    (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) * h1⟩

/-- Inversion formula `w_j = (1 / 3)(q + k_j + 2 k_{j+2})`. -/
theorem w_eq_of_kDiff {q : ℝ} {w : Fin 3 → ℂ} (hsum : ∑ i : Fin 3, w i = (q : ℂ)) (i : Fin 3) :
    w i = (1 / 3 : ℂ) * ((q : ℂ) + kDiff w i + 2 * kDiff w (i + 2)) := by
  rw [← hsum]; rcases fin3_cases i with rfl | rfl | rfl <;> simp [Fin.sum_univ_three] <;> ring

/-- Frequency relation `ω_j = (1 / 3) k_j (2 q + k_j + 2 k_{j+1})`. -/
theorem omegaDiff_eq_of_kDiff {q : ℝ} {w : Fin 3 → ℂ} (hsum : ∑ i : Fin 3, w i = (q : ℂ))
    (i : Fin 3) : omegaDiff w i =
      (1 / 3 : ℂ) * kDiff w i * (2 * (q : ℂ) + kDiff w i + 2 * kDiff w (i + 1)) := by
  rw [← hsum]; rcases fin3_cases i with rfl | rfl | rfl <;> simp [Fin.sum_univ_three] <;> ring

/-- Auxiliary polynomial `R(ξ, Λ) = (ξ - ω₀²)(ξ - ω₁²)(ξ - ω₂²)`. -/
def polyRcal (q r : ℝ) (ξ Λ : ℂ) : ℂ :=
  let s : ℂ := ↑q ^ 4 - 6 * ↑q * ↑r - 2 * ↑q ^ 2 * Λ + Λ ^ 2
  ξ ^ 3 - 2 * s * ξ ^ 2 + s ^ 2 * ξ + ↑r ^ 2 * (-4 * ↑q ^ 3 * ↑r + 27 * ↑r ^ 2 -
    4 * ↑q ^ 4 * Λ + 36 * ↑q * ↑r * Λ + 8 * ↑q ^ 2 * Λ ^ 2 - 4 * Λ ^ 3)
theorem polyRcal_def : polyRcal = fun (q r : ℝ) (ξ Λ : ℂ) ↦
    let s : ℂ := ↑q ^ 4 - 6 * ↑q * ↑r - 2 * ↑q ^ 2 * Λ + Λ ^ 2
    ξ ^ 3 - 2 * s * ξ ^ 2 + s ^ 2 * ξ + ↑r ^ 2 * (-4 * ↑q ^ 3 * ↑r + 27 * ↑r ^ 2 -
      4 * ↑q ^ 4 * Λ + 36 * ↑q * ↑r * Λ + 8 * ↑q ^ 2 * Λ ^ 2 - 4 * Λ ^ 3) := by rfl
@[simp] theorem polyRcal_apply (q r : ℝ) (ξ Λ : ℂ) : polyRcal q r ξ Λ =
    let s : ℂ := ↑q ^ 4 - 6 * ↑q * ↑r - 2 * ↑q ^ 2 * Λ + Λ ^ 2
    ξ ^ 3 - 2 * s * ξ ^ 2 + s ^ 2 * ξ + ↑r ^ 2 * (-4 * ↑q ^ 3 * ↑r + 27 * ↑r ^ 2 -
      4 * ↑q ^ 4 * Λ + 36 * ↑q * ↑r * Λ + 8 * ↑q ^ 2 * Λ ^ 2 - 4 * Λ ^ 3) := by rfl

/-- Factorization `R(ξ, Λ) = ∏ i, (ξ - ω_i²)` for any root triple `w` of `P(w, Λ)`. -/
theorem polyRcal_eq_prod_omegaDiff_sq {q r : ℝ} {ξ Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) :
    polyRcal q r ξ Λ = ∏ i : Fin 3, (ξ - omegaDiff w i ^ 2) := by
  obtain ⟨hs1, hΛ, hr⟩ := vieta_of_isRootTriple_charPolyLambda hw
  rw [polyRcal_apply, Fin.prod_univ_three, omegaDiff_apply, omegaDiff_apply, omegaDiff_apply,
    hr, hΛ, ← hs1]; simp only [Fin.reduceAdd]; ring

/-- Product identity `-P(w, Λ) P(-w, Λ) = (w² - q²)(w² - Λ)² + 2 q r (w² - Λ) - r²`. -/
theorem eval_charPolyLambda_mul_neg (q r : ℝ) (Λ w : ℂ) :
    -((charPolyLambda q r Λ).eval w * (charPolyLambda q r Λ).eval (-w)) =
      (w ^ 2 - (q : ℂ) ^ 2) * (w ^ 2 - Λ) ^ 2 + 2 * (q : ℂ) * (r : ℂ) * (w ^ 2 - Λ) -
        (r : ℂ) ^ 2 := by
  simp only [charPolyLambda_apply, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

/-- Dispersion polynomial `H(k, ω) = ω³ - 4 q k ω² + k² (4 q² - k²) ω - 4 r k³`. -/
def dispersionH (q r : ℝ) (k ω : ℂ) : ℂ :=
  ω ^ 3 - 4 * (q : ℂ) * k * ω ^ 2 + k ^ 2 * (4 * (q : ℂ) ^ 2 - k ^ 2) * ω - 4 * (r : ℂ) * k ^ 3
theorem dispersionH_def : dispersionH = fun (q r : ℝ) (k ω : ℂ) ↦
    ω ^ 3 - 4 * ↑q * k * ω ^ 2 + k ^ 2 * (4 * ↑q ^ 2 - k ^ 2) * ω - 4 * ↑r * k ^ 3 := by rfl
@[simp] theorem dispersionH_apply (q r : ℝ) (k ω : ℂ) : dispersionH q r k ω =
    ω ^ 3 - 4 * ↑q * k * ω ^ 2 + k ^ 2 * (4 * ↑q ^ 2 - k ^ 2) * ω - 4 * ↑r * k ^ 3 := by rfl

/-- `ω`-cubic data for `dispersionH q r k ω` with real `k`. -/
def dispersionHCubic (q r k : ℝ) : Cubic ℝ :=
  ⟨1, -4 * q * k, k ^ 2 * (4 * q ^ 2 - k ^ 2), -4 * r * k ^ 3⟩
theorem dispersionHCubic_def : dispersionHCubic = fun q r k : ℝ ↦
    (⟨1, -4 * q * k, k ^ 2 * (4 * q ^ 2 - k ^ 2), -4 * r * k ^ 3⟩ : Cubic ℝ) := by rfl
@[simp] theorem dispersionHCubic_apply (q r k : ℝ) : dispersionHCubic q r k =
    ⟨1, -4 * q * k, k ^ 2 * (4 * q ^ 2 - k ^ 2), -4 * r * k ^ 3⟩ := by rfl

/-- Complex polynomial evaluation of `dispersionHCubic q r k` equals `dispersionH q r k ω`. -/
theorem dispersionHCubic_eval_complex (q r k : ℝ) (ω : ℂ) :
    ((dispersionHCubic q r k).toPoly.map (algebraMap ℝ ℂ)).eval ω =
      dispersionH q r (k : ℂ) ω := by
  rw [eval_cubic_map_complex]; simp only [dispersionHCubic_apply, dispersionH_apply]
  push_cast; ring

/-- Dispersion relation `H(k_i, ω_i) = 0` for any root triple `w` of `charPolyLambda q r Λ`. -/
theorem dispersionH_kDiff_omegaDiff_eq_zero {q r : ℝ} {Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) (i : Fin 3) :
    dispersionH q r (kDiff w i) (omegaDiff w i) = 0 := by
  obtain ⟨hs1, -, hr⟩ := vieta_of_isRootTriple_charPolyLambda hw
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [dispersionH_apply, kDiff_apply, omegaDiff_apply, hr, ← hs1, Fin.reduceAdd] <;> ring

/-- Antisymmetric dispersion relation `H(-k_i, -ω_i) = 0`. -/
theorem dispersionH_neg_kDiff_neg_omegaDiff_eq_zero {q r : ℝ} {Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) (i : Fin 3) :
    dispersionH q r (-kDiff w i) (-omegaDiff w i) = 0 := by
  rw [show dispersionH q r (-kDiff w i) (-omegaDiff w i) = -dispersionH q r (kDiff w i)
    (omegaDiff w i) by simp; ring, dispersionH_kDiff_omegaDiff_eq_zero hw i, neg_zero]

/-- `ω`-discriminant identity `Δ_ω H(k, ω) = 4 k⁶ Q₂(k²)`. -/
theorem dispersionH_omega_discr_eq (q r k : ℝ) :
    (dispersionHCubic q r k).discr = 4 * k ^ 6 * polyQ₂ q r (k ^ 2) := by
  simp only [Cubic.discr, dispersionHCubic_apply, polyQ₂_apply]; ring

private lemma omegaDiff_re_im_of_im_kDiff_eq_zero {q r : ℝ} {Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) {i : Fin 3} (hi : (kDiff w i).im = 0) :
    (omegaDiff w i).re = (1 / 3 : ℝ) * (kDiff w i).re * (2 * q + (kDiff w i).re) +
      (2 / 3 : ℝ) * (kDiff w i).re * (kDiff w (i + 1)).re ∧
      (omegaDiff w i).im = (2 / 3 : ℝ) * ((kDiff w i).re * (kDiff w (i + 1)).im) := by
  let a := (kDiff w i).re; let b := (kDiff w (i + 1)).re; let c := (kDiff w (i + 1)).im
  rw [omegaDiff_eq_of_kDiff (by rw [Fin.sum_univ_three]; exact
      (vieta_of_isRootTriple_charPolyLambda hw).1) i,
    show kDiff w i = (a : ℂ) from Complex.ext rfl hi,
    show kDiff w (i + 1) = (b : ℂ) + (c : ℂ) * Complex.I from (Complex.re_add_im _).symm,
    show (1 / 3 : ℂ) * (a : ℂ) * (2 * (q : ℂ) + (a : ℂ) + 2 * ((b : ℂ) + (c : ℂ) * Complex.I)) =
      (((1 / 3 : ℝ) * a * (2 * q + a) + (2 / 3 : ℝ) * a * b : ℝ) : ℂ) +
      (((2 / 3 : ℝ) * (a * c) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact ⟨by simp, by simp⟩

/-- Real frequency formula when `kDiff w i` is real. -/
theorem re_omegaDiff_of_im_kDiff_eq_zero {q r : ℝ} {Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) {i : Fin 3} (hi : (kDiff w i).im = 0) :
    (omegaDiff w i).re = (1 / 3 : ℝ) * (kDiff w i).re * (2 * q + (kDiff w i).re) +
      (2 / 3 : ℝ) * (kDiff w i).re * (kDiff w (i + 1)).re :=
  (omegaDiff_re_im_of_im_kDiff_eq_zero hw hi).1

/-- Gain formula `Γ_i = (2 / 3) |Re(k_i) · Im(k_{i+1})|` when `Im(k_i) = 0`. -/
theorem gainMode_of_im_kDiff_eq_zero {q r : ℝ} {Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) {i : Fin 3} (hi : (kDiff w i).im = 0) :
    gainMode w i = (2 / 3 : ℝ) * |(kDiff w i).re * (kDiff w (i + 1)).im| := by
  rw [gainMode_apply, (omegaDiff_re_im_of_im_kDiff_eq_zero hw hi).2, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]

/-- Counterexample at `ζ = 0` (`q = 0, r = 1`): `Λ.im ≠ 0`, yet `gainMode w 2 = 0`. -/
theorem q0_endpoint_gain_zero_counterexample :
    let Λ : ℂ :=
      (((27 / 4 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)
    let v : ℂ :=
      (((1 / 2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3)
    let w : Fin 3 → ℂ := ![v, v, -2 * v]
    Λ.im ≠ 0 ∧ Λ ∈ stabilitySpectrumLambda 0 1 ∧ polyPcal 0 1 0 Λ = 0 ∧
      IsRootTriple (charPolyLambda 0 1 Λ) w ∧ kDiff w 2 = 0 ∧ gainMode w 2 = 0 := by
  intro Λ v w
  obtain ⟨-, hωm3, himp, -, hrot⟩ := exp_two_pi_i_div_three_props
  have hv3 : v ^ 3 = (1 / 2 : ℂ) := by dsimp [v]; rw [mul_pow, ← Complex.ofReal_pow,
    rpow_one_third_cube (by norm_num), hωm3]; push_cast; ring
  have hv2 : 3 * v ^ 2 = Λ := by
    dsimp [v, Λ]; rw [mul_pow, ← Complex.ofReal_pow, hrot, ← mul_assoc, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul]; congr 2; exact (Odd.strictMono_pow (R := ℝ) (n := 3)
      (by decide)).injective (by rw [mul_pow, pow_right_comm _ 2 3,
        rpow_one_third_cube (by norm_num), rpow_one_third_cube (by norm_num)]; norm_num)
  have hw : IsRootTriple (charPolyLambda 0 1 Λ) w := by
    rw [isRootTriple_iff, Fin.prod_univ_three, charPolyLambda_apply, ← hv2,
      show ((1 : ℝ) : ℂ) = 2 * v ^ 3 by rw [hv3]; norm_num]
    simp [w, C_neg, C_mul, C_pow, C_ofNat]; ring
  have hk2 : kDiff w 2 = 0 := by simp [w, kDiff_apply]
  have hP : polyPcal 0 1 0 Λ = 0 := by
    rw [polyPcal_eq_prod_kDiff_sq hw, Fin.prod_univ_three, hk2]; ring
  exact ⟨by simpa [Λ, Complex.mul_im] using mul_ne_zero (Real.rpow_pos_of_pos (by norm_num)
      _).ne' himp, (mem_stabilitySpectrumLambda_iff_exists_polyPcal 0 1 Λ).mpr ⟨0, le_rfl, hP⟩,
    hP, hw, hk2, by simp [w, gainMode_apply, omegaDiff_apply]⟩

/-! ### Proposition 3.4: Classification, Linear Stability, and Passband/Baseband Behavior -/

/-- Continuous wave solution is linearly stable when real wave numbers yield real frequencies. -/
def IsCWLinearlyStable (q r : ℝ) : Prop := ∀ Λ : ℂ, ∀ w : Fin 3 → ℂ,
  IsRootTriple (charPolyLambda q r Λ) w →
    ∀ i : Fin 3, (kDiff w i).im = 0 → (omegaDiff w i).im = 0
theorem isCWLinearlyStable_def : IsCWLinearlyStable = fun q r : ℝ ↦ ∀ Λ : ℂ, ∀ w : Fin 3 → ℂ,
    IsRootTriple (charPolyLambda q r Λ) w →
      ∀ i : Fin 3, (kDiff w i).im = 0 → (omegaDiff w i).im = 0 := by rfl
theorem isCWLinearlyStable_def_iff (q r : ℝ) : IsCWLinearlyStable q r ↔ ∀ Λ : ℂ,
    ∀ w : Fin 3 → ℂ, IsRootTriple (charPolyLambda q r Λ) w →
      ∀ i : Fin 3, (kDiff w i).im = 0 → (omegaDiff w i).im = 0 := Iff.rfl

/-- Totally real spectrum `0G 0B 0L`: no real spectral gap and no non-real spectral points. -/
def IsSpectrumTotallyReal (q r : ℝ) : Prop :=
  ¬ HasRealSpectralGap q r ∧ ∀ Λ ∈ stabilitySpectrumLambda q r, Λ.im = 0
theorem isSpectrumTotallyReal_def : IsSpectrumTotallyReal = fun q r : ℝ ↦
    ¬ HasRealSpectralGap q r ∧ ∀ Λ ∈ stabilitySpectrumLambda q r, Λ.im = 0 := by rfl
theorem isSpectrumTotallyReal_def_iff (q r : ℝ) : IsSpectrumTotallyReal q r ↔
    ¬ HasRealSpectralGap q r ∧ ∀ Λ ∈ stabilitySpectrumLambda q r, Λ.im = 0 := Iff.rfl

/-- B-type spectrum `0G 1B 0L`: no real gap and a single open complex branch `ζ ∈ [0, ζ₃)`. -/
def IsSpectrumBType (q r : ℝ) : Prop :=
  ¬ HasRealSpectralGap q r ∧ ∃ ζ₃ : ℝ, 0 < ζ₃ ∧ complexSliceSet q r = Set.Ico 0 ζ₃
theorem isSpectrumBType_def : IsSpectrumBType = fun q r : ℝ ↦
    ¬ HasRealSpectralGap q r ∧ ∃ ζ₃ : ℝ, 0 < ζ₃ ∧ complexSliceSet q r = Set.Ico 0 ζ₃ := by rfl
theorem isSpectrumBType_def_iff (q r : ℝ) : IsSpectrumBType q r ↔
    ¬ HasRealSpectralGap q r ∧ ∃ ζ₃ : ℝ, 0 < ζ₃ ∧ complexSliceSet q r = Set.Ico 0 ζ₃ := Iff.rfl

/-- LG-type spectrum `1G 0B 1L`: one real gap and one closed complex loop `ζ ∈ (ζ₂, ζ₃)`. -/
def IsSpectrumLGType (q r : ℝ) : Prop :=
  HasRealSpectralGap q r ∧ ∃ ζ₂ ζ₃ : ℝ, 0 ≤ ζ₂ ∧ ζ₂ < ζ₃ ∧ complexSliceSet q r = Set.Ioo ζ₂ ζ₃
theorem isSpectrumLGType_def : IsSpectrumLGType = fun q r : ℝ ↦ HasRealSpectralGap q r ∧
    ∃ ζ₂ ζ₃ : ℝ, 0 ≤ ζ₂ ∧ ζ₂ < ζ₃ ∧ complexSliceSet q r = Set.Ioo ζ₂ ζ₃ := by rfl
theorem isSpectrumLGType_def_iff (q r : ℝ) : IsSpectrumLGType q r ↔ HasRealSpectralGap q r ∧
    ∃ ζ₂ ζ₃ : ℝ, 0 ≤ ζ₂ ∧ ζ₂ < ζ₃ ∧ complexSliceSet q r = Set.Ioo ζ₂ ζ₃ := Iff.rfl

private lemma isSpectrumLGType_iff_raw (q r : ℝ) :
    IsSpectrumLGType q r ↔ 0 < q * r ∧ q * r ≤ (8 / 27 : ℝ) * q ^ 4 := by
  refine ⟨fun ⟨hg, _⟩ ↦ (hasRealSpectralGap_iff q r).mp hg, fun ⟨hlo, hle⟩ ↦ ?_⟩
  have hq : q ≠ 0 := fun h0 ↦ by simp [h0] at hlo
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨-, hz2, h23, hs, -⟩ := complexSliceSet_strict_LG hlo hlt
    exact ⟨(hasRealSpectralGap_iff q r).mpr ⟨hlo, hle⟩, _, _, hz2.le, h23, hs⟩
  · obtain ⟨-, -, hz3, hs, hg⟩ := complexSliceSet_threshold_LG (r := r) hq
      (mul_left_cancel₀ hq (by linear_combination 27 * heq))
    exact ⟨hg, 0, _, le_rfl, hz3, hs⟩

private lemma b_or_lg_of_r_ne_zero {q r : ℝ} (hr : r ≠ 0) :
    (0 < q * r ∧ q * r ≤ (8 / 27 : ℝ) * q ^ 4) ∨
      ((q * r < 0 ∨ (8 / 27 : ℝ) * q ^ 4 < q * r) ∨ q = 0 ∧ r ≠ 0) := by
  by_cases hlg : 0 < q * r ∧ q * r ≤ (8 / 27 : ℝ) * q ^ 4; · exact Or.inl hlg
  by_cases hq : q = 0; · exact Or.inr (Or.inr ⟨hq, hr⟩)
  exact Or.inr (Or.inl <| (lt_or_gt_of_ne (mul_ne_zero hq hr)).imp id
    fun hp ↦ by_contra fun hle ↦ hlg ⟨hp, not_lt.mp hle⟩)

private lemma isSpectrumBType_iff_raw (q r : ℝ) :
    IsSpectrumBType q r ↔ (q * r < 0 ∨ (8 / 27 : ℝ) * q ^ 4 < q * r) ∨ (q = 0 ∧ r ≠ 0) := by
  refine ⟨fun ⟨hng, ζ₃, hζ₃, hs⟩ ↦ (b_or_lg_of_r_ne_zero fun h0 ↦ ?_).elim
      (fun h ↦ absurd ((hasRealSpectralGap_iff q r).mpr h) hng) id, fun h ↦ ?_⟩
  · have h00 : (0 : ℝ) ∈ complexSliceSet q r := by rw [hs]; exact ⟨le_rfl, hζ₃⟩
    rwa [h0, complexSliceSet_r_eq_zero] at h00
  · rcases h with (hn | h8) | ⟨rfl, hr⟩
    · obtain ⟨_, h, -, hs, g, -⟩ := complexSliceSet_B_neg_discr (Or.inl hn); exact ⟨g, _, h, hs⟩
    · have hq : q ≠ 0 := fun h0 ↦ by simp [h0] at h8
      rcases lt_trichotomy (q * r) ((16 / 27 : ℝ) * q ^ 4) with h16 | e16 | h16
      · obtain ⟨-, -, h, hs, g⟩ := complexSliceSet_B_pos_discr h8 h16; exact ⟨g, _, h, hs⟩
      · obtain ⟨hp, hs, g⟩ := complexSliceSet_B_discr_eq_zero (r := r) hq
          (mul_left_cancel₀ hq (by linear_combination 27 * e16)); exact ⟨g, _, hp, hs⟩
      · obtain ⟨_, h, -, hs, g, -⟩ := complexSliceSet_B_neg_discr (.inr h16); exact ⟨g, _, h, hs⟩
    · obtain ⟨h, hs⟩ := complexSliceSet_q_eq_zero hr
      exact ⟨fun hg ↦ by simpa using (hasRealSpectralGap_iff 0 r).mp hg, _, h, hs⟩

private lemma exists_pos_mem_complexSliceSet_of_r_ne_zero {q r : ℝ} (hr : r ≠ 0) :
    ∃ ζ : ℝ, 0 < ζ ∧ polyQ₂ q r ζ < 0 := by
  rcases b_or_lg_of_r_ne_zero hr with hlg | hB
  · obtain ⟨_, ζ₂, ζ₃, _, _, hs⟩ := (isSpectrumLGType_iff_raw q r).mpr hlg
    have hm : (ζ₂ + ζ₃) / 2 ∈ complexSliceSet q r := by rw [hs]; exact ⟨by linarith, by linarith⟩
    exact ⟨(ζ₂ + ζ₃) / 2, by linarith, hm.2⟩
  · obtain ⟨_, ζ₃, hζ₃, hs⟩ := (isSpectrumBType_iff_raw q r).mpr hB
    have hm : ζ₃ / 2 ∈ complexSliceSet q r := by rw [hs]; exact ⟨by linarith, by linarith⟩
    exact ⟨ζ₃ / 2, half_pos hζ₃, hm.2⟩

/-- Classification of stability spectra: totally real (`r = 0`),
LG-type (`0 < q r ≤ (8/27) q^4`), and B-type. -/
theorem spectrum_classification (q r : ℝ) :
    (IsSpectrumTotallyReal q r ↔ r = 0) ∧
      (IsSpectrumLGType q r ↔ 0 < q * r ∧ q * r ≤ (8 / 27 : ℝ) * q ^ 4) ∧
      (IsSpectrumBType q r ↔ (q * r < 0 ∨ (8 / 27 : ℝ) * q ^ 4 < q * r) ∨ (q = 0 ∧ r ≠ 0)) := by
  refine ⟨⟨fun ⟨_, him⟩ ↦ by_contra fun hr ↦ ?_, ?_⟩,
    isSpectrumLGType_iff_raw q r, isSpectrumBType_iff_raw q r⟩
  · obtain ⟨ζ, hζ, hlt⟩ := exists_pos_mem_complexSliceSet_of_r_ne_zero hr
    obtain ⟨Λ, hΛim, hP⟩ := (exists_complex_Lambda_at_zeta_iff hζ.le).mpr hlt
    exact hΛim (him Λ ((mem_stabilitySpectrumLambda_iff_exists_polyPcal q r Λ).mpr
      ⟨ζ, hζ.le, hP⟩))
  · rintro rfl
    refine ⟨fun hg ↦ by simpa using (hasRealSpectralGap_iff q 0).mp hg, fun Λ hΛ ↦ ?_⟩
    rw [stabilitySpectrumLambda_r_eq_zero] at hΛ; obtain ⟨x, -, rfl⟩ := hΛ; simp

/-- Every `(q, r) : ℝ × ℝ` belongs to one and only one of the three spectral types. -/
theorem spectrum_trichotomy (q r : ℝ) :
    (IsSpectrumTotallyReal q r ∨ IsSpectrumLGType q r ∨ IsSpectrumBType q r) ∧
      ¬ (IsSpectrumTotallyReal q r ∧ IsSpectrumLGType q r) ∧
      ¬ (IsSpectrumTotallyReal q r ∧ IsSpectrumBType q r) ∧
      ¬ (IsSpectrumLGType q r ∧ IsSpectrumBType q r) := by
  obtain ⟨htr, hlg, hb⟩ := spectrum_classification q r; rw [htr, hlg, hb]
  refine ⟨by_cases (fun hr : r = 0 ↦ Or.inl hr) fun hr ↦ Or.inr (b_or_lg_of_r_ne_zero hr),
    fun ⟨r0, h, _⟩ ↦ by simp [r0] at h, fun ⟨r0, h⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rcases h with (h | h) | ⟨_, h⟩
    exacts [by simp [r0] at h, by simp [r0] at h; linarith [sq_nonneg (q ^ 2)], h r0]
  · rcases h2 with (h | h) | ⟨hq, _⟩ <;> [linarith; linarith; simp [hq] at h1]

private lemma im_lambda_eq_zero_of_kDiff_omegaDiff {q r : ℝ} {Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) {i : Fin 3} (hk : (kDiff w i).im = 0)
    (hk0 : kDiff w i ≠ 0) (ho : (omegaDiff w i).im = 0) : Λ.im = 0 := by
  rw [show omegaDiff w i = kDiff w i * (w (i + 1) + w (i + 2)) by simp; ring,
    Complex.mul_im, hk, zero_mul, add_zero] at ho
  have hp : (w (i + 1)).im + (w (i + 2)).im = 0 := by
    simpa using (mul_eq_zero.mp ho).resolve_left fun hzr ↦ hk0 (Complex.ext hzr hk)
  have hm : (w (i + 1)).im - (w (i + 2)).im = 0 := by simpa [kDiff_apply] using hk
  obtain ⟨hs1, hΛ, -⟩ := vieta_of_isRootTriple_charPolyLambda hw
  have hs := congrArg Complex.im hs1; simp only [Complex.add_im, Complex.ofReal_im] at hs
  have h012 (j : Fin 3) : (w j).im = 0 := by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      (simp only [Fin.reduceAdd] at hp hm; linarith)
  rw [hΛ, Complex.neg_im]; simp [Complex.add_im, Complex.mul_im, h012 0, h012 1, h012 2]

private lemma im_omega_of_r0_perm {q : ℝ} {s : ℂ} {a b : Fin 3} (hab : a ≠ b)
    (hk : (![s, -s, (q : ℂ)] a - ![s, -s, (q : ℂ)] b).im = 0) :
    (![s, -s, (q : ℂ)] a ^ 2 - ![s, -s, (q : ℂ)] b ^ 2).im = 0 := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
  all_goals first | exact absurd rfl hab | (simp [Complex.mul_im, sq]; done) |
    simp [Complex.mul_im, sq, show s.im = 0 by simp [Complex.sub_im] at hk; linarith]

/-- Continuous-wave linear stability characterization: holds iff `r = 0`. -/
theorem isCWLinearlyStable_iff (q r : ℝ) : IsCWLinearlyStable q r ↔ r = 0 := by
  refine ⟨fun hstab ↦ by_contra fun hr ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨ζ, hζ, hlt⟩ := exists_pos_mem_complexSliceSet_of_r_ne_zero hr
    obtain ⟨Λ, hΛim, hP⟩ := (exists_complex_Lambda_at_zeta_iff hζ.le).mpr hlt
    obtain ⟨w, hw⟩ := exists_isRootTriple_charPolyLambda q r Λ
    rw [polyPcal_eq_prod_kDiff_sq hw, Finset.prod_eq_zero_iff] at hP
    obtain ⟨i, -, hi⟩ := hP; replace hi : kDiff w i ^ 2 = (ζ : ℂ) := (sub_eq_zero.mp hi).symm
    have him : (kDiff w i).im = 0 := by
      have he := Complex.ext_iff.mp hi
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at he
      exact (mul_eq_zero.mp (by linarith [he.2] : (kDiff w i).re * (kDiff w i).im = 0)).elim
        (fun _ ↦ by by_contra hnz; nlinarith [he.1, sq_pos_of_ne_zero hnz]) id
    exact hΛim (im_lambda_eq_zero_of_kDiff_omegaDiff hw him
      (fun h0 ↦ hζ.ne' (Complex.ofReal_injective (by rw [← hi, h0]; norm_num)))
      (hstab Λ w hw i him))
  · subst hr; intro Λ w hw i him
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 2 - C Λ)
      (by rw [degree_X_pow_sub_C (by norm_num) Λ]; decide)
    obtain ⟨σ, rfl⟩ := isRootTriple_perm
      (isRootTriple_charPolyLambda_r0 (by simpa [sub_eq_zero] using hs)) hw
    rw [kDiff_apply] at him; rw [omegaDiff_apply]
    exact im_omega_of_r0_perm (σ.injective.ne (by
      rcases fin3_cases i with rfl | rfl | rfl <;> decide)) him

/-- Explicit eigenmode frequencies `ω_j` when `r = 0`. -/
theorem r_eq_zero_frequencies {q Λ : ℝ} (hΛ : 0 ≤ Λ) :
    let s : ℂ := ((Real.sqrt Λ : ℝ) : ℂ); let w : Fin 3 → ℂ := ![s, -s, (q : ℂ)]
    IsRootTriple (charPolyLambda q 0 (Λ : ℂ)) w ∧
      omegaDiff w 0 = kDiff w 0 ^ 2 + 2 * (q : ℂ) * kDiff w 0 ∧
      omegaDiff w 1 = -(kDiff w 1 ^ 2) + 2 * (q : ℂ) * kDiff w 1 ∧ omegaDiff w 2 = 0 :=
  ⟨(kDiff_r_eq_zero (q := q) hΛ).1, by simp [omegaDiff_apply, kDiff_apply]; ring,
    by simp [omegaDiff_apply, kDiff_apply]; ring, by simp [omegaDiff_apply]⟩

/-- Baseband instability for B-type spectra vs. passband stability for strict LG-type spectra. -/
theorem baseband_vs_passband (q r : ℝ) :
    (IsSpectrumBType q r → ∀ ε : ℝ, 0 < ε → ∃ k : ℝ,
      0 < |k| ∧ |k| < ε ∧ ∃ ω : ℂ, ω.im ≠ 0 ∧ dispersionH q r (k : ℂ) ω = 0) ∧
      (0 < q * r ∧ q * r < (8 / 27 : ℝ) * q ^ 4 → ∃ δ : ℝ, 0 < δ ∧
        ∀ k : ℝ, |k| < δ → ∀ ω : ℂ, dispersionH q r (k : ℂ) ω = 0 → ω.im = 0) := by
  refine ⟨fun ⟨_, ζ₃, hζ₃, hs⟩ ε hε ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · set k : ℝ := min ε (Real.sqrt ζ₃) / 2
    have hkp : 0 < k := by positivity
    have hm : k ^ 2 ∈ complexSliceSet q r := by
      rw [hs]; refine ⟨sq_nonneg k, ?_⟩; dsimp [k] at hkp ⊢
      nlinarith [min_le_right ε (Real.sqrt ζ₃), Real.sq_sqrt hζ₃.le, Real.sqrt_pos.mpr hζ₃]
    refine ⟨k, abs_pos.mpr hkp.ne',
      by rw [abs_of_pos hkp]; dsimp [k]; linarith [min_le_left ε (Real.sqrt ζ₃)], ?_⟩
    simpa only [← dispersionHCubic_eval_complex] using (scaled_cubic_roots_im_iff (P :=
      dispersionHCubic q r k) (by simp)).mpr (by
        rw [dispersionH_omega_discr_eq]; exact mul_neg_of_pos_of_neg (by positivity) hm.2)
  · obtain ⟨-, hz2, -, hs, -⟩ := complexSliceSet_strict_LG hlo hhi
    refine ⟨Real.sqrt (polyQ₂Cubic q r).realRoot2, Real.sqrt_pos.mpr hz2, fun k hk ω hH ↦ ?_⟩
    have hdisc : 0 ≤ (dispersionHCubic q r k).discr := by
      rw [dispersionH_omega_discr_eq]; refine mul_nonneg (by positivity) (not_lt.mp fun hlt ↦ ?_)
      have hm : k ^ 2 ∈ complexSliceSet q r := ⟨sq_nonneg k, hlt⟩; rw [hs] at hm
      nlinarith [Real.sq_sqrt hz2.le, abs_lt.mp hk, hm.1]
    exact by_contra fun hne ↦ hdisc.not_gt ((scaled_cubic_roots_im_iff (P :=
      dispersionHCubic q r k) (by simp)).mp ⟨ω, hne, by rwa [dispersionHCubic_eval_complex]⟩)

end

end Papers.arxiv_2109_04296
