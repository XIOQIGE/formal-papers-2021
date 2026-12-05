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

public import PaperLib.Analysis.Polynomial.CubicRoots.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Tactic.FinCases

/-!
# Cubic Stability Spectra, Real-Axis Gaps, and Auxiliary Polynomial

Section 3.3 (`arXiv:2109.04296v1`) under
standard Lean axioms. Main results: `IsRootTriple`, cubic discriminant trichotomy, `cwP`, `cwR`,
`kDiff`, `omegaDiff`, `gainMode`, `stabilitySpectrumLambda`, `stabilitySpectrum`, `discrimW`,
`HasRealSpectralGap`, `HasNonDegenerateRealSpectralGap`, `polyPcal`.
Errata: real gap criterion is `0 < q * r ≤ (8 / 27) * q ^ 4` (threshold at `(1, 8 / 27)`).
-/

public section

namespace Papers.arxiv_2109_04296

noncomputable section

open Polynomial

/-! ### Root Triples and Real-Cubic Discriminant Trichotomy -/

/-- `w : Fin 3 → ℂ` is a root triple for `P : ℂ[X]` if `P = ∏ i : Fin 3, (X - C (w i))`. -/
def IsRootTriple (P : ℂ[X]) (w : Fin 3 → ℂ) : Prop := P = ∏ i : Fin 3, (X - C (w i))
theorem isRootTriple_def :
    IsRootTriple = fun (P : ℂ[X]) (w : Fin 3 → ℂ) ↦ P = ∏ i : Fin 3, (X - C (w i)) := by rfl
@[simp] theorem isRootTriple_iff (P : ℂ[X]) (w : Fin 3 → ℂ) :
    IsRootTriple P w ↔ P = ∏ i : Fin 3, (X - C (w i)) := Iff.rfl

private lemma fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  simp only [Fin.ext_iff]; omega

private lemma prod_X_sub_C_finThree (w : Fin 3 → ℂ) :
    (∏ i : Fin 3, (X - C (w i))) = (X - C (w 0)) * (X - C (w 1)) * (X - C (w 2)) := by
  rw [Fin.prod_univ_three, mul_assoc]

/-- Every monic complex polynomial of natural degree `3` admits a root triple `w : Fin 3 → ℂ`. -/
theorem exists_isRootTriple_of_monic_natDegree_three {P : ℂ[X]} (hP : P.Monic)
    (hdeg : P.natDegree = 3) : ∃ w : Fin 3 → ℂ, IsRootTriple P w := by
  have hsp : P.Splits := IsAlgClosed.splits P
  obtain ⟨r₀, r₁, r₂, hroots⟩ :=
    Multiset.card_eq_three.mp (by rw [← hsp.natDegree_eq_card_roots, hdeg])
  refine ⟨![r₀, r₁, r₂], ?_⟩
  rw [isRootTriple_iff, prod_X_sub_C_finThree, hsp.eq_prod_roots_of_monic hP, hroots]
  change (Multiset.map (X - C ·) (r₀ ::ₘ r₁ ::ₘ {r₂})).prod = _; simp [mul_assoc]

private lemma roots_prod_X_sub_C_finThree (w : Fin 3 → ℂ) :
    (∏ i : Fin 3, (X - C (w i))).roots = ({w 0, w 1, w 2} : Multiset ℂ) := by
  rw [prod_X_sub_C_finThree, roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _)
    (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)), roots_mul (mul_ne_zero (X_sub_C_ne_zero _)
    (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]; rfl

private lemma multiset_three_perm_head {α : Type*} {w : Fin 3 → α} {x : α}
    (hx : x ∈ ({w 0, w 1, w 2} : Multiset α)) : ∃ τ : Equiv.Perm (Fin 3),
      w (τ 0) = x ∧ ({w 0, w 1, w 2} : Multiset α) = {w (τ 0), w (τ 1), w (τ 2)} := by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 1, by simp, Multiset.cons_swap _ _ _⟩
  · exact ⟨Equiv.swap 0 2, by simp, (Multiset.cons_swap (w 0) (w 1) {w 2}).trans
      ((congrArg (w 1 ::ₘ ·) (Multiset.cons_swap (w 0) (w 2) 0)).trans
        (Multiset.cons_swap (w 1) (w 2) {w 0}))⟩

private lemma perm_of_multiset_three {α : Type*} {w w' : Fin 3 → α}
    (h : ({w 0, w 1, w 2} : Multiset α) = {w' 0, w' 1, w' 2}) :
    ∃ σ : Equiv.Perm (Fin 3), w' = w ∘ σ := by
  obtain ⟨τ, h0, hτ⟩ := multiset_three_perm_head (by rw [h]; exact Multiset.mem_cons_self _ _)
  have h12 : ({w (τ 1), w (τ 2)} : Multiset α) = {w' 1, w' 2} := (Multiset.cons_inj_right _).mp
    (by simpa only [Multiset.insert_eq_cons, h0] using hτ.symm.trans h)
  have hmem : w (τ 1) ∈ ({w' 1, w' 2} : Multiset α) := h12 ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h1 | h1
  · have h2 : w (τ 2) = w' 2 := by simpa [Multiset.insert_eq_cons, h1] using h12
    exact ⟨τ, funext fun i ↦ by fin_cases i <;> simp [h0.symm, h1.symm, h2.symm]⟩
  · have h2 : w (τ 2) = w' 1 := by
      rw [Multiset.pair_comm (w' 1)] at h12; simpa [Multiset.insert_eq_cons, h1] using h12
    exact ⟨τ * Equiv.swap 1 2, funext fun i ↦ by
      fin_cases i <;> simp [h0.symm, h1.symm, h2.symm, Equiv.swap_apply_def]⟩

/-- Any two root triples of the same complex polynomial agree up to a permutation of `Fin 3`. -/
theorem isRootTriple_perm {P : ℂ[X]} {w w' : Fin 3 → ℂ}
    (hw : IsRootTriple P w) (hw' : IsRootTriple P w') :
    ∃ σ : Equiv.Perm (Fin 3), w' = w ∘ σ := perm_of_multiset_three
  (by rw [← roots_prod_X_sub_C_finThree w, ← hw, hw', roots_prod_X_sub_C_finThree w'])

private lemma cubic_vieta_of_eq {P : Cubic ℝ} {w : Fin 3 → ℂ}
    (hw : P.toPoly.map (algebraMap ℝ ℂ) = C (P.a : ℂ) * ∏ i : Fin 3, (X - C (w i))) :
    (P.b : ℂ) = (P.a : ℂ) * -(w 0 + w 1 + w 2) ∧ (P.c : ℂ) = (P.a : ℂ) *
      (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) ∧ (P.d : ℂ) = (P.a : ℂ) * -(w 0 * w 1 * w 2) := by
  have hcm := (Cubic.toPoly_injective _ _).mp (by
    rw [Cubic.map_toPoly, hw, prod_X_sub_C_finThree, ← mul_assoc, ← mul_assoc,
      Cubic.C_mul_prod_X_sub_C_eq] : (P.map (algebraMap ℝ ℂ)).toPoly = (⟨(P.a : ℂ), (P.a : ℂ) *
        -(w 0 + w 1 + w 2), (P.a : ℂ) * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2),
        (P.a : ℂ) * -(w 0 * w 1 * w 2)⟩ : Cubic ℂ).toPoly)
  exact ⟨congrArg Cubic.b hcm, congrArg Cubic.c hcm, congrArg Cubic.d hcm⟩

private lemma cubic_discr_eq_prod_of_eq {P : Cubic ℝ} {w : Fin 3 → ℂ}
    (hw : P.toPoly.map (algebraMap ℝ ℂ) = C (P.a : ℂ) * ∏ i : Fin 3, (X - C (w i))) :
    (P.discr : ℂ) = ((P.a : ℂ) ^ 2 * (w 0 - w 1) * (w 0 - w 2) * (w 1 - w 2)) ^ 2 := by
  obtain ⟨hb, hc, hd⟩ := cubic_vieta_of_eq hw; rw [Cubic.discr]; push_cast; rw [hb, hc, hd]; ring

private lemma a_eq_one_of_isRootTriple_map {P : Cubic ℝ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (P.toPoly.map (algebraMap ℝ ℂ)) w) : P.a = 1 :=
  Complex.ofReal_injective <| by
    have hl : (P.toPoly.map (algebraMap ℝ ℂ)).coeff 3 = (P.a : ℂ) := by
      rw [← Cubic.map_toPoly, Cubic.coeff_eq_a]; rfl
    simpa [hl, prod_X_sub_C_finThree, Cubic.prod_X_sub_C_eq, Cubic.coeff_eq_a] using
      congrArg (fun p : ℂ[X] ↦ p.coeff 3) hw

private lemma eq_C_mul_of_isRootTriple_map {P : Cubic ℝ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (P.toPoly.map (algebraMap ℝ ℂ)) w) :
    P.toPoly.map (algebraMap ℝ ℂ) = C (P.a : ℂ) * ∏ i : Fin 3, (X - C (w i)) := by
  rw [a_eq_one_of_isRootTriple_map hw, Complex.ofReal_one, C_1, one_mul]; exact hw

private lemma exists_rootTriple_scaled_cubic {P : Cubic ℝ} (ha : P.a ≠ 0) :
    ∃ w : Fin 3 → ℂ,
      P.toPoly.map (algebraMap ℝ ℂ) = C (P.a : ℂ) * ∏ i : Fin 3, (X - C (w i)) := by
  let Q : ℂ[X] := C (P.a⁻¹ : ℂ) * P.toPoly.map (algebraMap ℝ ℂ)
  have haC : (P.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hPlc : (P.toPoly.map (algebraMap ℝ ℂ)).leadingCoeff = (P.a : ℂ) := by
    rw [← Cubic.map_toPoly, Cubic.leadingCoeff_of_a_ne_zero haC]; rfl
  obtain ⟨w, hw⟩ := exists_isRootTriple_of_monic_natDegree_three (P := Q)
    (by rw [Monic, leadingCoeff_mul, leadingCoeff_C, hPlc, inv_mul_cancel₀ haC])
    (by rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero haC)) (fun h0 ↦ haC (by simpa [h0] using
      hPlc.symm)), natDegree_C, zero_add, ← Cubic.map_toPoly, Cubic.natDegree_of_a_ne_zero haC])
  exact ⟨w, by rw [← (isRootTriple_iff Q w).mp hw]; dsimp [Q]; rw [← mul_assoc, ← C_mul,
    mul_inv_cancel₀ haC, C_1, one_mul]⟩

private lemma toPoly_eq_cube_of_deltaZero_eq_zero {P : Cubic ℝ} (ha : P.a ≠ 0)
    (hdisc : 0 ≤ P.discr) (hΔ₀ : P.deltaZero = 0) :
    P.toPoly = C P.a * (X - C (-P.b / (3 * P.a))) ^ 3 := by
  have hΔ₁ : P.deltaOne = 0 := by
    have := Cubic.twentySeven_mul_sq_mul_discr P; rw [hΔ₀] at this
    nlinarith [sq_nonneg P.deltaOne, mul_nonneg (by positivity : 0 ≤ 27 * P.a ^ 2) hdisc]
  let r : ℝ := -P.b / (3 * P.a); have hb : P.b = -3 * P.a * r := by dsimp [r]; field_simp [ha]
  have hc : P.c = 3 * P.a * r ^ 2 := mul_left_cancel₀ (mul_ne_zero three_ne_zero ha)
    (by have h0 := hΔ₀; rw [Cubic.deltaZero_def, hb] at h0; linear_combination -h0)
  have hd : P.d = -P.a * r ^ 3 :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (27 : ℝ) ≠ 0) (pow_ne_zero 2 ha))
    (by have h1 := hΔ₁; rw [Cubic.deltaOne_def, hb, hc] at h1; linear_combination h1)
  rw [show (X - C r) ^ 3 = (X - C r) * (X - C r) * (X - C r) by ring, ← mul_assoc, ← mul_assoc,
    Cubic.C_mul_prod_X_sub_C_eq]
  exact congrArg Cubic.toPoly
    (Cubic.ext rfl (by rw [hb]; ring) (by rw [hc]; ring) (by rw [hd]; ring))

/-- Real-cubic non-negative discriminant criterion (general leading coefficient `P.a ≠ 0`):
all three complex roots are real if and only if `0 ≤ P.discr`. -/
theorem cubic_discr_nonneg_iff_forall_im_zero {P : Cubic ℝ} (ha : P.a ≠ 0) {w : Fin 3 → ℂ}
    (hw : P.toPoly.map (algebraMap ℝ ℂ) = C (P.a : ℂ) * ∏ i : Fin 3, (X - C (w i))) :
    0 ≤ P.discr ↔ ∀ i : Fin 3, (w i).im = 0 := by
  refine ⟨fun hdisc ↦ ?_, fun him ↦ ?_⟩
  · wlog ha_pos : 0 < P.a generalizing P
    · let Q : Cubic ℝ := ⟨-P.a, -P.b, -P.c, -P.d⟩
      exact this (neg_ne_zero.mpr ha) (by rw [show Q.toPoly = -P.toPoly by
          simp [Cubic.toPoly, Q, C_neg, neg_mul]; ring, Polynomial.map_neg, hw,
          show (Q.a : ℂ) = -(P.a : ℂ) by simp [Q], C_neg, neg_mul])
        (by rw [show Q.discr = P.discr by simp only [Cubic.discr, Q]; ring]; exact hdisc)
        (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp ha_pos) ha))
    obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ, P.toPoly = C P.a * ∏ i : Fin 3, (X - C (u i)) :=
      (Cubic.deltaZero_nonneg_of_discr_nonneg hdisc).eq_or_lt.elim
        (fun h0 ↦ ⟨fun _ ↦ -P.b / (3 * P.a), by
          rw [toPoly_eq_cube_of_deltaZero_eq_zero ha_pos.ne' hdisc h0.symm, Fin.prod_univ_three]
          ring⟩)
        (fun hp ↦ ⟨![P.realRoot1, P.realRoot2, P.realRoot3], by
          rw [Cubic.toPoly_eq_mul_realRoots ha_pos hdisc hp, Fin.prod_univ_three]
          simp [mul_assoc]⟩)
    have hmap : P.toPoly.map (algebraMap ℝ ℂ) =
        C (P.a : ℂ) * ∏ i : Fin 3, (X - C (u i : ℂ)) := by
      rw [hu, Fin.prod_univ_three, prod_X_sub_C_finThree]; simp [Polynomial.map_mul, mul_assoc]
    obtain ⟨σ, hσ⟩ := isRootTriple_perm ((isRootTriple_iff _ _).mpr rfl)
      ((isRootTriple_iff _ _).mpr (mul_left_cancel₀
        (C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha_pos.ne')) (hw.symm.trans hmap)).symm)
    intro i; simp [congrFun hσ i]
  · let r : Fin 3 → ℝ := fun i ↦ (w i).re; have hdiscr_c := cubic_discr_eq_prod_of_eq hw
    have hw_eq (i) : w i = (r i : ℂ) := Complex.ext rfl (him i)
    rw [hw_eq 0, hw_eq 1, hw_eq 2] at hdiscr_c
    rw [show P.discr = (P.a ^ 2 * (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 from
      Complex.ofReal_injective (by rw [hdiscr_c]; push_cast; ring)]; exact sq_nonneg _

/-- Monic real-cubic criterion: `0 ≤ P.discr` iff all three complex roots of `P` are real. -/
theorem discr_nonneg_iff_forall_im_zero {P : Cubic ℝ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (P.toPoly.map (algebraMap ℝ ℂ)) w) :
    0 ≤ P.discr ↔ ∀ i : Fin 3, (w i).im = 0 :=
  cubic_discr_nonneg_iff_forall_im_zero
    (by rw [a_eq_one_of_isRootTriple_map hw]; exact one_ne_zero) (eq_C_mul_of_isRootTriple_map hw)

/-- Real-cubic positive discriminant criterion (general `P.a ≠ 0`): `0 < P.discr` if and only if
all three roots are real and pairwise distinct. -/
theorem cubic_discr_pos_iff_forall_im_zero_injective {P : Cubic ℝ} (ha : P.a ≠ 0) {w : Fin 3 → ℂ}
    (hw : P.toPoly.map (algebraMap ℝ ℂ) = C (P.a : ℂ) * ∏ i : Fin 3, (X - C (w i))) :
    0 < P.discr ↔ (∀ i : Fin 3, (w i).im = 0) ∧ Function.Injective w := by
  have hne_iff : P.discr ≠ 0 ↔ Function.Injective w := by
    rw [← Complex.ofReal_ne_zero, cubic_discr_eq_prod_of_eq hw, pow_ne_zero_iff (by decide)]
    simp only [mul_ne_zero_iff, sub_ne_zero]
    have haC2 : (P.a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha)
    refine ⟨fun ⟨⟨⟨_, _⟩, _⟩, _⟩ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_⟩
    exact fun hinj ↦ by refine ⟨⟨⟨haC2, ?_⟩, ?_⟩, ?_⟩ <;> exact fun h ↦ by cases hinj h
  rw [lt_iff_le_and_ne, ne_comm, cubic_discr_nonneg_iff_forall_im_zero ha hw, hne_iff]

/-- Monic real-cubic criterion: `0 < P.discr` iff all three roots are real and distinct. -/
theorem discr_pos_iff_forall_im_zero_injective {P : Cubic ℝ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (P.toPoly.map (algebraMap ℝ ℂ)) w) :
    0 < P.discr ↔ (∀ i : Fin 3, (w i).im = 0) ∧ Function.Injective w :=
  cubic_discr_pos_iff_forall_im_zero_injective
    (by rw [a_eq_one_of_isRootTriple_map hw]; exact one_ne_zero) (eq_C_mul_of_isRootTriple_map hw)

private lemma exists_perm_one_two {k j : Fin 3} (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm (Fin 3), σ 1 = k ∧ σ 2 = j := by
  fin_cases k <;> fin_cases j <;> first
    | exact absurd rfl hjk.symm | exact ⟨1, by decide⟩ | exact ⟨Equiv.swap 0 1, by decide⟩
    | exact ⟨Equiv.swap 0 2, by decide⟩ | exact ⟨Equiv.swap 1 2, by decide⟩
    | exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩
    | exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide⟩

/-- Real-cubic negative discriminant criterion (general `P.a ≠ 0`): `P.discr < 0` if and only if
one root is real and the other two form a non-real complex-conjugate pair. -/
theorem cubic_discr_neg_iff_one_real_two_conj {P : Cubic ℝ} (ha : P.a ≠ 0) {w : Fin 3 → ℂ}
    (hw : P.toPoly.map (algebraMap ℝ ℂ) = C (P.a : ℂ) * ∏ i : Fin 3, (X - C (w i))) :
    P.discr < 0 ↔ ∃ σ : Equiv.Perm (Fin 3),
      (w (σ 0)).im = 0 ∧ (w (σ 1)).im ≠ 0 ∧ w (σ 2) = star (w (σ 1)) := by
  refine ⟨fun hneg ↦ ?_, fun ⟨σ, _, h1, _⟩ ↦ by_contra fun hle ↦
    h1 ((cubic_discr_nonneg_iff_forall_im_zero ha hw).mp (not_lt.mp hle) (σ 1))⟩
  have hnot := (cubic_discr_nonneg_iff_forall_im_zero ha hw).not.mp (not_le_of_gt hneg)
  push Not at hnot; obtain ⟨k, hk⟩ := hnot
  have heval : aeval (w k) P.toPoly = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hw, eval_mul, prod_X_sub_C_finThree]; fin_cases k <;> simp
  have hroot : (∏ i : Fin 3, (X - C (w i))).eval (starRingEnd ℂ (w k)) = 0 :=
    dvd_iff_isRoot.mp ((isUnit_C.mpr (Ne.isUnit (Complex.ofReal_ne_zero.mpr ha))).dvd_mul_left.mp
      (hw ▸ dvd_trans (dvd_mul_right _ _)
        (Polynomial.mul_star_dvd_of_aeval_eq_zero_im_ne_zero P.toPoly heval hk)))
  simp only [prod_X_sub_C_finThree, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero,
    sub_eq_zero] at hroot
  have hne_star : starRingEnd ℂ (w k) ≠ w k := fun heq ↦ hk (by
    have him := congrArg Complex.im heq; simp at him; linarith)
  obtain ⟨j, hjk, hj⟩ : ∃ j : Fin 3, j ≠ k ∧ w j = starRingEnd ℂ (w k) := by
    rcases hroot with (h | h) | h <;> first
      | exact ⟨0, fun e ↦ hne_star (by simpa [e] using h), h.symm⟩
      | exact ⟨1, fun e ↦ hne_star (by simpa [e] using h), h.symm⟩
      | exact ⟨2, fun e ↦ hne_star (by simpa [e] using h), h.symm⟩
  obtain ⟨hb, -, -⟩ := cubic_vieta_of_eq hw
  obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_one_two hjk
  have hsum0 : (w 0).im + (w 1).im + (w 2).im = 0 := by
    have h0 := congrArg Complex.im hb; simp [ha] at h0; linarith
  have heq := Equiv.sum_comp σ (fun i ↦ (w i).im)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at heq
  have hconj : w (σ 2) = starRingEnd ℂ (w (σ 1)) := hσ2 ▸ hσ1 ▸ hj
  exact ⟨σ, by have := congrArg Complex.im hconj; simp at this; linarith, hσ1 ▸ hk, hconj⟩

/-- Monic real-cubic criterion: `P.discr < 0` iff one root is real and two are conjugates. -/
theorem discr_neg_iff_one_real_two_conj {P : Cubic ℝ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (P.toPoly.map (algebraMap ℝ ℂ)) w) :
    P.discr < 0 ↔ ∃ σ : Equiv.Perm (Fin 3),
      (w (σ 0)).im = 0 ∧ (w (σ 1)).im ≠ 0 ∧ w (σ 2) = star (w (σ 1)) :=
  cubic_discr_neg_iff_one_real_two_conj
    (by rw [a_eq_one_of_isRootTriple_map hw]; exact one_ne_zero) (eq_C_mul_of_isRootTriple_map hw)

/-- When `0 < P.a` and `P.discr < 0`, `P.toPoly` has a unique real root `r₀` which determines
its sign everywhere on `ℝ`. -/
theorem exists_unique_real_root_of_discr_neg {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : P.discr < 0) :
    ∃ r₀ : ℝ, ∀ x : ℝ, (P.toPoly.eval x = 0 ↔ x = r₀) ∧ (P.toPoly.eval x < 0 ↔ x < r₀) ∧
      (0 < P.toPoly.eval x ↔ r₀ < x) ∧ (0 ≤ P.toPoly.eval x ↔ r₀ ≤ x) := by
  obtain ⟨w, hw⟩ := exists_rootTriple_scaled_cubic ha.ne'
  obtain ⟨σ, h0_im, _, h2_conj⟩ := (cubic_discr_neg_iff_one_real_two_conj ha.ne' hw).mp hdisc
  let r₀ : ℝ := (w (σ 0)).re; let z : ℂ := w (σ 1)
  have heval_eq (x : ℝ) : P.toPoly.eval x = P.a * ((x - z.re) ^ 2 + z.im ^ 2) * (x - r₀) := by
    apply Complex.ofReal_injective
    have hevC : ((P.toPoly.eval x : ℝ) : ℂ) = (P.toPoly.map (algebraMap ℝ ℂ)).eval (x : ℂ) := by
      rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ _ (RingHom.id ℝ) (algebraMap ℝ ℂ) x
    rw [hevC, hw, (Equiv.prod_comp σ fun i ↦ X - C (w i)).symm, prod_X_sub_C_finThree,
      show w (σ 0) = (r₀ : ℂ) from Complex.ext rfl h0_im, h2_conj]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    push_cast; rw [Complex.ext_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, sq, z]
    exact ⟨by ring, by ring⟩
  refine ⟨r₀, fun x ↦ ?_⟩
  have haq : 0 < P.a * ((x - z.re) ^ 2 + z.im ^ 2) := mul_pos ha (by positivity)
  rw [heval_eq x]
  exact ⟨by simp [haq.ne', sub_eq_zero],
    ⟨fun h ↦ sub_lt_zero.mp (lt_of_not_ge fun hge ↦ h.not_ge (mul_nonneg haq.le hge)),
      fun h ↦ mul_neg_of_pos_of_neg haq (sub_neg.mpr h)⟩,
    (mul_pos_iff_of_pos_left haq).trans sub_pos,
    (mul_nonneg_iff_of_pos_left haq).trans sub_nonneg⟩

/-- When `0 < P.a` and `0 < P.discr`, `P.toPoly` is nonnegative precisely on
`[P.realRoot1, P.realRoot2] ∪ [P.realRoot3, ∞)`. -/
theorem eval_toPoly_nonneg_iff_of_discr_pos {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 < P.discr) (x : ℝ) :
    0 ≤ P.toPoly.eval x ↔ x ∈ Set.Icc P.realRoot1 P.realRoot2 ∨ P.realRoot3 ≤ x := by
  rw [← not_lt, Cubic.eval_toPoly_neg_iff ha hdisc (z := x)]
  simp only [not_or, not_lt, Set.mem_Ioo, not_and, Set.mem_Icc]
  refine ⟨fun ⟨hx1, hx23⟩ ↦ (le_or_gt x P.realRoot2).imp (fun h ↦ ⟨hx1, h⟩) hx23, fun h ↦ ?_⟩
  rcases h with ⟨hx1, hx2⟩ | hx3; · exact ⟨hx1, fun h ↦ absurd (h.trans_le hx2) (lt_irrefl _)⟩
  exact ⟨((Cubic.realRoot1_lt_realRoot2_of_discr_pos ha hdisc).trans
    (Cubic.realRoot2_lt_realRoot3_of_discr_pos ha hdisc)).le.trans hx3, fun _ ↦ hx3⟩

/-- When `0 < P.a` and `P.discr = 0`, `0 ≤ P.toPoly.eval x` holds precisely on `{r₀} ∪ [r₂, ∞)`
for a pair `r₀ ≤ r₂` (collapsing to `[r₀, ∞)` when `r₀ = r₂`). -/
theorem exists_nonneg_set_of_discr_eq_zero {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : P.discr = 0) :
    ∃ r₀ r₂ : ℝ, r₀ ≤ r₂ ∧ ∀ x : ℝ, 0 ≤ P.toPoly.eval x ↔ x = r₀ ∨ r₂ ≤ x := by
  rcases (Cubic.deltaZero_nonneg_of_discr_nonneg hdisc.ge).eq_or_lt with hΔ₀_z | hΔ₀_p
  · refine ⟨-P.b / (3 * P.a), -P.b / (3 * P.a), le_rfl, fun x ↦ ?_⟩
    rw [toPoly_eq_cube_of_deltaZero_eq_zero ha.ne' hdisc.ge hΔ₀_z.symm]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, mul_nonneg_iff_of_pos_left ha]
    exact ⟨fun h ↦ Or.inr (le_of_not_gt fun ht ↦
        (Odd.pow_neg (by decide) (sub_neg.mpr ht)).not_ge h),
      fun h ↦ h.elim (fun e ↦ by simp [e]) fun hx ↦ pow_nonneg (sub_nonneg.mpr hx) 3⟩
  · have hsyz := Cubic.twentySeven_mul_sq_mul_discr P; rw [hdisc, mul_zero] at hsyz
    have hΔ₁_ne : P.deltaOne ≠ 0 := fun h0 ↦ by rw [h0] at hsyz; linarith [pow_pos hΔ₀_p 3]
    have hev := Cubic.eval_toPoly_eq_mul_realRoots ha hdisc.ge hΔ₀_p
    rcases hΔ₁_ne.lt_or_gt with hΔ₁_neg | hΔ₁_pos
    · obtain ⟨h12, h23⟩ :=
        Cubic.realRoot1_eq_and_lt_of_discr_eq_zero_of_deltaOne_neg ha hdisc hΔ₁_neg
      refine ⟨P.realRoot1, P.realRoot3, h12 ▸ h23.le, fun x ↦ ?_⟩
      rw [hev, ← h12, mul_assoc P.a, ← sq, mul_assoc P.a, mul_nonneg_iff_of_pos_left ha]
      exact ⟨fun hnn ↦ (eq_or_ne x P.realRoot1).imp id fun hx1 ↦ sub_nonneg.mp
          (nonneg_of_mul_nonneg_right hnn (sq_pos_of_ne_zero (sub_ne_zero.mpr hx1))),
        fun h ↦ h.elim (fun e ↦ e ▸ by simp) fun hx3 ↦
          mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx3)⟩
    · obtain ⟨h12, h23⟩ :=
        Cubic.realRoot1_lt_and_eq_of_discr_eq_zero_of_deltaOne_pos ha hdisc hΔ₁_pos
      refine ⟨P.realRoot1, P.realRoot1, le_rfl, fun x ↦ ?_⟩
      rw [hev, ← h23, mul_assoc (P.a * _), ← sq, mul_assoc P.a, mul_nonneg_iff_of_pos_left ha]
      exact ⟨fun hnn ↦ Or.inr ((eq_or_ne x P.realRoot2).elim (fun e ↦ e ▸ h12.le) fun hx2 ↦
          sub_nonneg.mp (nonneg_of_mul_nonneg_left hnn
            (sq_pos_of_ne_zero (sub_ne_zero.mpr hx2)))),
        fun h ↦ mul_nonneg (sub_nonneg.mpr (h.elim (fun e ↦ e.ge) id)) (sq_nonneg _)⟩

/-! ### Wave Numbers, Frequencies, and Stability Spectra -/

/-- Continuous-wave frequency shift `p = 2 α a^2 - α^2 b^2 + β b = ν - q^2`. -/
def cwP (α β a b : ℝ) : ℝ := 2 * α * a ^ 2 - α ^ 2 * b ^ 2 + β * b
theorem cwP_def : cwP = fun α β a b : ℝ ↦ 2 * α * a ^ 2 - α ^ 2 * b ^ 2 + β * b := by rfl
@[simp] theorem cwP_apply (α β a b : ℝ) :
    cwP α β a b = 2 * α * a ^ 2 - α ^ 2 * b ^ 2 + β * b := by rfl

/-- Reduced spectral parameter `r = a^2 (2 α (q + α b) - β)`. -/
def cwR (α β a b q : ℝ) : ℝ := a ^ 2 * (2 * α * (q + α * b) - β)
theorem cwR_def : cwR = fun α β a b q : ℝ ↦ a ^ 2 * (2 * α * (q + α * b) - β) := by rfl
@[simp] theorem cwR_apply (α β a b q : ℝ) :
    cwR α β a b q = a ^ 2 * (2 * α * (q + α * b) - β) := by rfl

/-- Real cubic data `⟨1, -q, -Λ, q * Λ + r⟩` representing `(w - q)(w^2 - Λ) + r`. -/
def charPolyWCubic (q r Λ : ℝ) : Cubic ℝ := ⟨1, -q, -Λ, q * Λ + r⟩
theorem charPolyWCubic_def :
    charPolyWCubic = fun q r Λ : ℝ ↦ (⟨1, -q, -Λ, q * Λ + r⟩ : Cubic ℝ) := by rfl
@[simp] theorem charPolyWCubic_apply (q r Λ : ℝ) :
    charPolyWCubic q r Λ = ⟨1, -q, -Λ, q * Λ + r⟩ := by rfl

/-- Characteristic polynomial `P(w, Λ) = (w - q)(w^2 - Λ) + r` in `Λ`. -/
def charPolyLambda (q r : ℝ) (Λ : ℂ) : ℂ[X] := (X - C (q : ℂ)) * (X ^ 2 - C Λ) + C (r : ℂ)
theorem charPolyLambda_def : charPolyLambda =
    fun (q r : ℝ) (Λ : ℂ) ↦ (X - C (q : ℂ)) * (X ^ 2 - C Λ) + C (r : ℂ) := by rfl
@[simp] theorem charPolyLambda_apply (q r : ℝ) (Λ : ℂ) :
    charPolyLambda q r Λ = (X - C (q : ℂ)) * (X ^ 2 - C Λ) + C (r : ℂ) := by rfl

/-- Characteristic polynomial `P(w, λ) = P(w, λ^2 - p)` of `W(λ)`. -/
def cwCharPoly (α β a b q : ℝ) (lam : ℂ) : ℂ[X] :=
  charPolyLambda q (cwR α β a b q) (lam ^ 2 - (cwP α β a b : ℂ))
theorem cwCharPoly_def : cwCharPoly = fun (α β a b q : ℝ) (lam : ℂ) ↦
    charPolyLambda q (cwR α β a b q) (lam ^ 2 - (cwP α β a b : ℂ)) := by rfl
@[simp] theorem cwCharPoly_apply (α β a b q : ℝ) (lam : ℂ) : cwCharPoly α β a b q lam =
    charPolyLambda q (cwR α β a b q) (lam ^ 2 - (cwP α β a b : ℂ)) := by rfl

/-- Wave numbers `k_i = w_{i+1} - w_{i+2}` (`i : Fin 3`, modulo `3`). -/
def kDiff (w : Fin 3 → ℂ) (i : Fin 3) : ℂ := w (i + 1) - w (i + 2)
theorem kDiff_def : kDiff = fun (w : Fin 3 → ℂ) (i : Fin 3) ↦ w (i + 1) - w (i + 2) := by rfl
@[simp] theorem kDiff_apply (w : Fin 3 → ℂ) (i : Fin 3) :
    kDiff w i = w (i + 1) - w (i + 2) := by rfl

/-- Eigenmode frequencies `ω_i = w_{i+1}^2 - w_{i+2}^2` (`i : Fin 3`, modulo `3`). -/
def omegaDiff (w : Fin 3 → ℂ) (i : Fin 3) : ℂ := w (i + 1) ^ 2 - w (i + 2) ^ 2
theorem omegaDiff_def :
    omegaDiff = fun (w : Fin 3 → ℂ) (i : Fin 3) ↦ w (i + 1) ^ 2 - w (i + 2) ^ 2 := by rfl
@[simp] theorem omegaDiff_apply (w : Fin 3 → ℂ) (i : Fin 3) :
    omegaDiff w i = w (i + 1) ^ 2 - w (i + 2) ^ 2 := by rfl

/-- Mode gain `Γ_i = |Im(ω_i)|` for a root triple `w : Fin 3 → ℂ`. -/
def gainMode (w : Fin 3 → ℂ) (i : Fin 3) : ℝ := |(omegaDiff w i).im|
theorem gainMode_def : gainMode = fun (w : Fin 3 → ℂ) (i : Fin 3) ↦ |(omegaDiff w i).im| := by rfl
@[simp] theorem gainMode_apply (w : Fin 3 → ℂ) (i : Fin 3) :
    gainMode w i = |(omegaDiff w i).im| := by rfl

/-- Reduced stability spectrum `S^Λ ⊆ ℂ` where at least one `k_i(Λ)` is real. -/
def stabilitySpectrumLambda (q r : ℝ) : Set ℂ := {Λ : ℂ | ∃ w : Fin 3 → ℂ,
  IsRootTriple (charPolyLambda q r Λ) w ∧ ∃ i : Fin 3, (kDiff w i).im = 0}
theorem stabilitySpectrumLambda_def : stabilitySpectrumLambda = fun q r : ℝ ↦
    {Λ : ℂ | ∃ w : Fin 3 → ℂ, IsRootTriple (charPolyLambda q r Λ) w ∧
      ∃ i : Fin 3, (kDiff w i).im = 0} := by rfl
@[simp] theorem mem_stabilitySpectrumLambda_iff (q r : ℝ) (Λ : ℂ) :
    Λ ∈ stabilitySpectrumLambda q r ↔ ∃ w : Fin 3 → ℂ,
      IsRootTriple (charPolyLambda q r Λ) w ∧ ∃ i : Fin 3, (kDiff w i).im = 0 := Iff.rfl

/-- Stability spectrum `S ⊆ ℂ` in the Lax spectral parameter `λ`. -/
def stabilitySpectrum (α β a b q : ℝ) : Set ℂ := {lam : ℂ | ∃ w : Fin 3 → ℂ,
  IsRootTriple (cwCharPoly α β a b q lam) w ∧ ∃ i : Fin 3, (kDiff w i).im = 0}
theorem stabilitySpectrum_def : stabilitySpectrum = fun α β a b q : ℝ ↦
    {lam : ℂ | ∃ w : Fin 3 → ℂ, IsRootTriple (cwCharPoly α β a b q lam) w ∧
      ∃ i : Fin 3, (kDiff w i).im = 0} := by rfl
@[simp] theorem mem_stabilitySpectrum_iff (α β a b q : ℝ) (lam : ℂ) :
    lam ∈ stabilitySpectrum α β a b q ↔ ∃ w : Fin 3 → ℂ,
      IsRootTriple (cwCharPoly α β a b q lam) w ∧ ∃ i : Fin 3, (kDiff w i).im = 0 := Iff.rfl

private lemma charPolyLambda_eq_toPoly (q r : ℝ) (Λ : ℂ) :
    charPolyLambda q r Λ = (⟨1, -(q : ℂ), -Λ, (q : ℂ) * Λ + (r : ℂ)⟩ : Cubic ℂ).toPoly := by
  simp only [charPolyLambda_apply, Cubic.toPoly, map_one, one_mul, map_neg, map_add, map_mul]
  ring

private lemma isRootTriple_charPolyLambda_iff (q r : ℝ) (Λ : ℂ) (w : Fin 3 → ℂ) :
    IsRootTriple (charPolyLambda q r Λ) w ↔ w 0 + w 1 + w 2 = (q : ℂ) ∧
      w 0 * w 1 + w 0 * w 2 + w 1 * w 2 = -Λ ∧ w 0 * w 1 * w 2 = -((q : ℂ) * Λ + (r : ℂ)) := by
  rw [isRootTriple_iff, charPolyLambda_eq_toPoly, prod_X_sub_C_finThree, Cubic.prod_X_sub_C_eq,
    Cubic.toPoly_injective]
  exact ⟨fun h ↦ ⟨by linear_combination congrArg Cubic.b h, (congrArg Cubic.c h).symm,
    by linear_combination congrArg Cubic.d h⟩, fun ⟨h1, h2, h3⟩ ↦
      Cubic.ext rfl (by dsimp; linear_combination h1) h2.symm (by dsimp; linear_combination h3)⟩

/-- Compatibility of `charPolyLambda` with `charPolyWCubic` for real `Λ`. -/
theorem charPolyLambda_ofReal (q r Λ : ℝ) :
    charPolyLambda q r (Λ : ℂ) = (charPolyWCubic q r Λ).toPoly.map (algebraMap ℝ ℂ) := by
  rw [charPolyLambda_eq_toPoly, ← Cubic.map_toPoly]
  exact congrArg Cubic.toPoly (by simp [charPolyWCubic_apply, Cubic.map])

/-- `charPolyLambda q r Λ` is monic of natural degree `3`. -/
theorem charPolyLambda_monic (q r : ℝ) (Λ : ℂ) : (charPolyLambda q r Λ).Monic :=
  (charPolyLambda_eq_toPoly q r Λ).symm ▸ Cubic.monic_of_a_eq_one'

/-- `charPolyLambda q r Λ` has natural degree `3`. -/
theorem charPolyLambda_natDegree (q r : ℝ) (Λ : ℂ) : (charPolyLambda q r Λ).natDegree = 3 :=
  (charPolyLambda_eq_toPoly q r Λ).symm ▸ Cubic.natDegree_of_a_ne_zero' one_ne_zero

/-- `charPolyLambda q r Λ` always admits a root triple `w : Fin 3 → ℂ`. -/
theorem exists_isRootTriple_charPolyLambda (q r : ℝ) (Λ : ℂ) :
    ∃ w : Fin 3 → ℂ, IsRootTriple (charPolyLambda q r Λ) w :=
  exists_isRootTriple_of_monic_natDegree_three (charPolyLambda_monic q r Λ)
    (charPolyLambda_natDegree q r Λ)

private lemma exists_kDiff_im_zero_of_ne {w : Fin 3 → ℂ} {a b : Fin 3} (hne : a ≠ b)
    (hab : (w a).im - (w b).im = 0) : ∃ i : Fin 3, (kDiff w i).im = 0 := by
  rcases fin3_eq_cases a with rfl | rfl | rfl <;> rcases fin3_eq_cases b with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne | exact ⟨0, by simp [kDiff_apply]; linarith⟩
    | exact ⟨1, by simp [kDiff_apply]; linarith⟩ | exact ⟨2, by simp [kDiff_apply]; linarith⟩

/-- `Λ ∈ stabilitySpectrumLambda q r` iff `(kDiff w i).im = 0` for some `i` in `w`. -/
theorem mem_stabilitySpectrumLambda_iff_of_isRootTriple {q r : ℝ} {Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) :
    Λ ∈ stabilitySpectrumLambda q r ↔ ∃ i : Fin 3, (kDiff w i).im = 0 := by
  refine ⟨fun ⟨w', hw', j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨w, hw, i, hi⟩⟩
  obtain ⟨σ, rfl⟩ := isRootTriple_perm hw hw'
  exact exists_kDiff_im_zero_of_ne (σ.injective.ne (show j + 1 ≠ j + 2 by fin_cases j <;> decide))
    (by simpa [kDiff_apply] using hj)

/-- Bridge between the `λ`-spectrum `stabilitySpectrum` and `stabilitySpectrumLambda`. -/
theorem mem_stabilitySpectrum_iff_mem_stabilitySpectrumLambda (α β a b q : ℝ) (lam : ℂ) :
    lam ∈ stabilitySpectrum α β a b q ↔
      lam ^ 2 - (cwP α β a b : ℂ) ∈ stabilitySpectrumLambda q (cwR α β a b q) := by
  simp only [mem_stabilitySpectrum_iff, cwCharPoly_apply, mem_stabilitySpectrumLambda_iff]

private lemma stabilitySpectrumLambda_scale_mp {c q r : ℝ} {Λ : ℂ}
    (h : Λ ∈ stabilitySpectrumLambda q r) :
    (c : ℂ) ^ 2 * Λ ∈ stabilitySpectrumLambda (c * q) (c ^ 3 * r) := by
  obtain ⟨w, hw, i, hi⟩ := h
  obtain ⟨hs1, hs2, hs3⟩ := (isRootTriple_charPolyLambda_iff q r Λ w).mp hw
  refine ⟨fun j ↦ (c : ℂ) * w j, (isRootTriple_charPolyLambda_iff _ _ _ _).mpr
    ⟨by push_cast; linear_combination (c : ℂ) * hs1, by linear_combination (c : ℂ) ^ 2 * hs2,
      by push_cast; linear_combination (c : ℂ) ^ 3 * hs3⟩, i, ?_⟩
  simp only [kDiff_apply, ← mul_sub] at hi ⊢; simp [Complex.mul_im, hi]

/-- Scaling symmetry for `q ≠ 0`: `(q^2 Λ) ∈ S^Λ(q, q^3 r) ↔ Λ ∈ S^Λ(1, r)`. -/
theorem scale_mem_stabilitySpectrumLambda {q r : ℝ} (hq : q ≠ 0) (Λ : ℂ) :
    (q : ℂ) ^ 2 * Λ ∈ stabilitySpectrumLambda q (q ^ 3 * r) ↔
      Λ ∈ stabilitySpectrumLambda 1 r := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ by simpa [mul_one] using stabilitySpectrumLambda_scale_mp (c := q) h⟩
  have h' := stabilitySpectrumLambda_scale_mp (c := q⁻¹) h
  rwa [show ((q⁻¹ : ℝ) : ℂ) ^ 2 * ((q : ℂ) ^ 2 * Λ) = Λ by push_cast; field_simp [hq],
    inv_mul_cancel₀ hq, show q⁻¹ ^ 3 * (q ^ 3 * r) = r by field_simp [hq]] at h'

/-! ### Proposition 3.1: Real-Axis Discriminant Criterion -/

/-- `w`-discriminant `Δ_w P(w, Λ)` of `(w - q)(w^2 - Λ) + r` for real `Λ`. -/
def discrimW (q r Λ : ℝ) : ℝ :=
  4 * Λ ^ 3 - 8 * q ^ 2 * Λ ^ 2 + 4 * q * (q ^ 3 - 9 * r) * Λ - 27 * r ^ 2 + 4 * r * q ^ 3
theorem discrimW_def : discrimW = fun q r Λ : ℝ ↦ 4 * Λ ^ 3 - 8 * q ^ 2 * Λ ^ 2 +
    4 * q * (q ^ 3 - 9 * r) * Λ - 27 * r ^ 2 + 4 * r * q ^ 3 := by rfl
@[simp] theorem discrimW_apply (q r Λ : ℝ) : discrimW q r Λ = 4 * Λ ^ 3 - 8 * q ^ 2 * Λ ^ 2 +
    4 * q * (q ^ 3 - 9 * r) * Λ - 27 * r ^ 2 + 4 * r * q ^ 3 := by rfl

/-- `discrimW q r Λ` equals the cubic discriminant `(charPolyWCubic q r Λ).discr`. -/
theorem discrimW_eq_cubic_discr (q r Λ : ℝ) : discrimW q r Λ = (charPolyWCubic q r Λ).discr := by
  simp only [discrimW_apply, Cubic.discr, charPolyWCubic_apply]; ring

/-- Factorization of `discrimW q r Λ` as `kDiff w 0 ^ 2 * kDiff w 1 ^ 2 * kDiff w 2 ^ 2`. -/
theorem discrimW_eq_prod_kDiff_sq {q r Λ : ℝ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r (Λ : ℂ)) w) :
    (discrimW q r Λ : ℂ) = kDiff w 0 ^ 2 * kDiff w 1 ^ 2 * kDiff w 2 ^ 2 := by
  rw [discrimW_eq_cubic_discr,
    cubic_discr_eq_prod_of_eq (eq_C_mul_of_isRootTriple_map (charPolyLambda_ofReal q r Λ ▸ hw))]
  simp only [charPolyWCubic_apply, kDiff_apply, Complex.ofReal_one, one_pow, one_mul,
    Fin.reduceAdd]; ring

/-- Real `Λ` belongs to `stabilitySpectrumLambda q r` iff `0 ≤ discrimW q r Λ`. -/
theorem mem_stabilitySpectrumLambda_real_iff (q r Λ : ℝ) :
    (Λ : ℂ) ∈ stabilitySpectrumLambda q r ↔ 0 ≤ discrimW q r Λ := by
  obtain ⟨w, hw⟩ := exists_isRootTriple_charPolyLambda q r (Λ : ℂ)
  have hw' : IsRootTriple ((charPolyWCubic q r Λ).toPoly.map (algebraMap ℝ ℂ)) w :=
    charPolyLambda_ofReal q r Λ ▸ hw
  rw [mem_stabilitySpectrumLambda_iff_of_isRootTriple hw, discrimW_eq_cubic_discr]
  refine ⟨fun ⟨i, hi⟩ ↦ by_contra fun hlt ↦ ?_, fun hnn ↦ ⟨0, by
    simp [kDiff_apply, Complex.sub_im, (discr_nonneg_iff_forall_im_zero hw').mp hnn]⟩⟩
  obtain ⟨σ, h0, h1, h2⟩ := (discr_neg_iff_one_real_two_conj hw').mp (not_le.mp hlt)
  have him : (w (i + 1)).im = (w (i + 2)).im := sub_eq_zero.mp (by simpa [kDiff_apply] using hi)
  have h2im : (w (σ 2)).im = -(w (σ 1)).im := by simp [h2]
  have hneq : ∀ a b : Fin 3, a ≠ b → (w (σ a)).im ≠ (w (σ b)).im := fun a b hab heq ↦ by
    rcases fin3_eq_cases a with rfl | rfl | rfl <;>
      rcases fin3_eq_cases b with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact h1 (by linarith)
  exact hneq _ _ (σ.symm.injective.ne (show i + 1 ≠ i + 2 by fin_cases i <;> decide))
    (by simpa using him)

/-! ### Real-Axis Spectral Gaps -/

/-- `Λ`-cubic data for `discrimW q r Λ`. -/
def discrimWLambdaCubic (q r : ℝ) : Cubic ℝ :=
  ⟨4, -8 * q ^ 2, 4 * q * (q ^ 3 - 9 * r), 4 * r * q ^ 3 - 27 * r ^ 2⟩
theorem discrimWLambdaCubic_def : discrimWLambdaCubic = fun q r : ℝ ↦
    (⟨4, -8 * q ^ 2, 4 * q * (q ^ 3 - 9 * r), 4 * r * q ^ 3 - 27 * r ^ 2⟩ : Cubic ℝ) := by rfl
@[simp] theorem discrimWLambdaCubic_apply (q r : ℝ) : discrimWLambdaCubic q r =
    ⟨4, -8 * q ^ 2, 4 * q * (q ^ 3 - 9 * r), 4 * r * q ^ 3 - 27 * r ^ 2⟩ := by rfl

/-- Evaluation of `discrimWLambdaCubic q r` recovers `discrimW q r Λ`. -/
theorem discrimWLambdaCubic_eval (q r Λ : ℝ) :
    (discrimWLambdaCubic q r).toPoly.eval Λ = discrimW q r Λ := by
  rw [Cubic.eval_toPoly, discrimWLambdaCubic_apply, discrimW_apply]; ring

/-- `Λ`-discriminant identity `(discrimWLambdaCubic q r).discr = 16 r (8 q^3 - 27 r)^3`. -/
theorem discrimWLambda_discr (q r : ℝ) :
    (discrimWLambdaCubic q r).discr = 16 * r * (8 * q ^ 3 - 27 * r) ^ 3 := by
  simp only [Cubic.discr, discrimWLambdaCubic_apply]; ring

/-- `S^Λ ∩ ℝ` has a real spectral gap `(a, b)` bounded by real spectral points `a < b`. -/
def HasRealSpectralGap (q r : ℝ) : Prop := ∃ a b : ℝ, a < b ∧
  (a : ℂ) ∈ stabilitySpectrumLambda q r ∧ (b : ℂ) ∈ stabilitySpectrumLambda q r ∧
  ∀ Λ ∈ Set.Ioo a b, (Λ : ℂ) ∉ stabilitySpectrumLambda q r
theorem hasRealSpectralGap_def : HasRealSpectralGap = fun q r : ℝ ↦ ∃ a b : ℝ, a < b ∧
    (a : ℂ) ∈ stabilitySpectrumLambda q r ∧ (b : ℂ) ∈ stabilitySpectrumLambda q r ∧
    ∀ Λ ∈ Set.Ioo a b, (Λ : ℂ) ∉ stabilitySpectrumLambda q r := by rfl
theorem hasRealSpectralGap_def_iff (q r : ℝ) : HasRealSpectralGap q r ↔ ∃ a b : ℝ, a < b ∧
    (a : ℂ) ∈ stabilitySpectrumLambda q r ∧ (b : ℂ) ∈ stabilitySpectrumLambda q r ∧
    ∀ Λ ∈ Set.Ioo a b, (Λ : ℂ) ∉ stabilitySpectrumLambda q r := Iff.rfl

/-- `S^Λ ∩ ℝ` has a non-degenerate real spectral gap `[Λ₀, Λm] ∪ [Λp, ∞)` (`Λ₀ < Λm < Λp`). -/
def HasNonDegenerateRealSpectralGap (q r : ℝ) : Prop := ∃ Λ₀ Λm Λp : ℝ, Λ₀ < Λm ∧ Λm < Λp ∧
  ∀ Λ : ℝ, (Λ : ℂ) ∈ stabilitySpectrumLambda q r ↔ Λ ∈ Set.Icc Λ₀ Λm ∨ Λp ≤ Λ
theorem hasNonDegenerateRealSpectralGap_def : HasNonDegenerateRealSpectralGap = fun q r : ℝ ↦
    ∃ Λ₀ Λm Λp : ℝ, Λ₀ < Λm ∧ Λm < Λp ∧
      ∀ Λ : ℝ, (Λ : ℂ) ∈ stabilitySpectrumLambda q r ↔ Λ ∈ Set.Icc Λ₀ Λm ∨ Λp ≤ Λ := by rfl
theorem hasNonDegenerateRealSpectralGap_def_iff (q r : ℝ) : HasNonDegenerateRealSpectralGap q r ↔
    ∃ Λ₀ Λm Λp : ℝ, Λ₀ < Λm ∧ Λm < Λp ∧
      ∀ Λ : ℝ, (Λ : ℂ) ∈ stabilitySpectrumLambda q r ↔ Λ ∈ Set.Icc Λ₀ Λm ∨ Λp ≤ Λ := Iff.rfl

private lemma mul_cube_pos_iff {x y : ℝ} : 0 < x * y ^ 3 ↔ 0 < x * y := by
  rw [show x * y ^ 3 = (x * y) * y ^ 2 by ring]
  exact ⟨fun h ↦ (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero fun h0 ↦ by simp [h0] at h)).mp h,
    fun h ↦ mul_pos h (sq_pos_of_ne_zero fun h0 ↦ by simp [h0] at h)⟩

/-- Non-degenerate real spectral gap holds iff `Δ_Λ Δ_w P(w, Λ) > 0`. -/
theorem hasNonDegenerateRealSpectralGap_iff (q r : ℝ) :
    HasNonDegenerateRealSpectralGap q r ↔ 0 < 16 * r * (8 * q ^ 3 - 27 * r) ^ 3 := by
  rw [← discrimWLambda_discr]; set P := discrimWLambdaCubic q r
  have ha : (0 : ℝ) < P.a := by simp only [P, discrimWLambdaCubic]; norm_num
  have hspec (Λ : ℝ) : (Λ : ℂ) ∈ stabilitySpectrumLambda q r ↔ 0 ≤ P.toPoly.eval Λ := by
    rw [mem_stabilitySpectrumLambda_real_iff, discrimWLambdaCubic_eval]
  refine ⟨fun ⟨Λ₀, Λm, Λp, h01, h12, hiff⟩ ↦ by_contra fun hle ↦ ?_, fun hpos ↦
    ⟨P.realRoot1, P.realRoot2, P.realRoot3, Cubic.realRoot1_lt_realRoot2_of_discr_pos ha hpos,
      Cubic.realRoot2_lt_realRoot3_of_discr_pos ha hpos,
      fun Λ ↦ (hspec Λ).trans (eval_toPoly_nonneg_iff_of_discr_pos ha hpos Λ)⟩⟩
  have hmid : ¬ (0 ≤ P.toPoly.eval ((Λm + Λp) / 2)) := fun h ↦ by
    rcases (hiff _).mp ((hspec _).mpr h) with ⟨_, _⟩ | _ <;> linarith
  rcases (not_lt.mp hle).lt_or_eq with hneg | hzero
  · obtain ⟨r₀, hr₀⟩ := exists_unique_real_root_of_discr_neg ha hneg
    linarith [(hr₀ Λ₀).2.2.2.mp ((hspec Λ₀).mp ((hiff Λ₀).mpr (Or.inl ⟨le_rfl, h01.le⟩))),
      (hr₀ ((Λm + Λp) / 2)).2.2.2.not.mp hmid]
  · obtain ⟨r₀, r₂, -, hr⟩ := exists_nonneg_set_of_discr_eq_zero ha hzero
    have hpt (t : ℝ) (ht : t ∈ Set.Icc Λ₀ Λm) : t = r₀ ∨ r₂ ≤ t :=
      (hr t).mp ((hspec t).mp ((hiff t).mpr (Or.inl ht)))
    rcases hpt ((2 * Λ₀ + Λm) / 3) ⟨by linarith, by linarith⟩ with _ | _ <;>
      rcases hpt ((Λ₀ + 2 * Λm) / 3) ⟨by linarith, by linarith⟩ with _ | _ <;>
      exact hmid ((hr _).mpr (Or.inr (by linarith)))

/-- Non-degenerate real spectral gap holds iff `r * (8 * q ^ 3 - 27 * r) > 0`. -/
theorem hasNonDegenerateRealSpectralGap_iff' (q r : ℝ) :
    HasNonDegenerateRealSpectralGap q r ↔ 0 < r * (8 * q ^ 3 - 27 * r) := by
  rw [hasNonDegenerateRealSpectralGap_iff, mul_assoc, mul_pos_iff_of_pos_left (by norm_num),
    mul_cube_pos_iff]

/-- When `r (8 q^3 - 27 r) < 0` or `r = 0`, `S^Λ ∩ ℝ` is a single semi-axis `[Λp, ∞)`. -/
theorem real_spectrum_ray_of_discr_neg {q r : ℝ} (h : r * (8 * q ^ 3 - 27 * r) < 0 ∨ r = 0) :
    ∃ Λp : ℝ, ∀ Λ : ℝ, (Λ : ℂ) ∈ stabilitySpectrumLambda q r ↔ Λp ≤ Λ := by
  rcases h with hneg | rfl
  · obtain ⟨Λp, hΛ⟩ := exists_unique_real_root_of_discr_neg (P := discrimWLambdaCubic q r)
      (by simp only [discrimWLambdaCubic_apply]; norm_num) (by
        rw [discrimWLambda_discr, mul_assoc]
        exact mul_neg_of_pos_of_neg (by norm_num) (neg_pos.mp <| by
          simpa using mul_cube_pos_iff (x := -r) (y := 8 * q ^ 3 - 27 * r) |>.mpr (by linarith)))
    exact ⟨Λp, fun Λ ↦ by
      rw [mem_stabilitySpectrumLambda_real_iff, ← discrimWLambdaCubic_eval, (hΛ Λ).2.2.2]⟩
  · refine ⟨0, fun Λ ↦ ?_⟩
    rw [mem_stabilitySpectrumLambda_real_iff, discrimW_apply,
      show 4 * Λ ^ 3 - 8 * q ^ 2 * Λ ^ 2 + 4 * q * (q ^ 3 - 9 * 0) * Λ -
        27 * 0 ^ 2 + 4 * 0 * q ^ 3 = 4 * Λ * (Λ - q ^ 2) ^ 2 by ring]
    refine ⟨fun hnn ↦ by_contra fun hlt ↦ ?_, fun hΛ ↦ by positivity⟩
    have hlt0 : Λ < 0 := not_le.mp hlt
    linarith [nonneg_of_mul_nonneg_left hnn
      (sq_pos_of_ne_zero (by nlinarith [sq_nonneg q] : Λ - q ^ 2 ≠ 0))]

/-- Threshold spectrum at `r = (8 / 27) q^3` (`q ≠ 0`): `S^Λ ∩ ℝ = {-q^2/3} ∪ [8q^2/3, ∞)`. -/
theorem real_spectrum_threshold_eight_twenty_sevenths {q r : ℝ} (hq : q ≠ 0)
    (hr : 27 * r = 8 * q ^ 3) (Λ : ℝ) :
    (Λ : ℂ) ∈ stabilitySpectrumLambda q r ↔
      Λ = -(1 / 3 : ℝ) * q ^ 2 ∨ (8 / 3 : ℝ) * q ^ 2 ≤ Λ := by
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  rw [show r = q ^ 3 * (8 / 27 : ℝ) by linarith,
    show (Λ : ℂ) = (q : ℂ) ^ 2 * ((Λ / q ^ 2 : ℝ) : ℂ) by push_cast; field_simp [hq],
    scale_mem_stabilitySpectrumLambda hq, mem_stabilitySpectrumLambda_real_iff, discrimW_apply,
    show 4 * (Λ / q ^ 2) ^ 3 - 8 * 1 ^ 2 * (Λ / q ^ 2) ^ 2 + 4 * 1 * (1 ^ 3 - 9 * (8 / 27 : ℝ)) *
      (Λ / q ^ 2) - 27 * (8 / 27 : ℝ) ^ 2 + 4 * (8 / 27 : ℝ) * 1 ^ 3 =
      4 * (Λ / q ^ 2 + 1 / 3) ^ 2 * (Λ / q ^ 2 - 8 / 3) by ring]
  have hiff : 0 ≤ 4 * (Λ / q ^ 2 + 1 / 3) ^ 2 * (Λ / q ^ 2 - 8 / 3) ↔
      Λ / q ^ 2 = -1 / 3 ∨ 8 / 3 ≤ Λ / q ^ 2 := ⟨fun hnn ↦ (eq_or_ne _ _).imp id fun hne ↦ by
    linarith [nonneg_of_mul_nonneg_right hnn
      (mul_pos (by norm_num) (sq_pos_of_ne_zero fun h0 ↦ hne (by linarith)))],
    fun h ↦ h.elim (fun e ↦ by rw [e]; norm_num) fun _ ↦ mul_nonneg (by positivity) (by linarith)⟩
  rw [hiff, div_eq_iff hq2.ne', le_div_iff₀ hq2]
  constructor <;> exact Or.imp (fun h ↦ by linarith) (fun h ↦ by linarith)

private lemma prod_eight_sub_pos_iff (q r : ℝ) :
    0 < r * (8 * q ^ 3 - 27 * r) ↔ 0 < q * r ∧ q * r < (8 / 27 : ℝ) * q ^ 4 := by
  have hid : q ^ 2 * (r * (8 * q ^ 3 - 27 * r)) = (q * r) * (8 * q ^ 4 - 27 * (q * r)) := by ring
  refine ⟨fun h ↦ ?_, fun ⟨hqr, hub⟩ ↦ (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero
      fun h0 ↦ by simp [h0] at hqr)).mp (hid ▸ mul_pos hqr (by linarith))⟩
  have hq : q ≠ 0 := fun h0 ↦ by rw [h0] at h; norm_num at h; nlinarith [sq_nonneg r]
  have hp : 0 < (q * r) * (8 * q ^ 4 - 27 * (q * r)) := hid ▸ mul_pos (sq_pos_of_ne_zero hq) h
  have hqr : 0 < q * r := by_contra fun hle ↦ by nlinarith [sq_nonneg (q ^ 2), not_lt.mp hle]
  exact ⟨hqr, by linarith [(mul_pos_iff_of_pos_left hqr).mp hp]⟩

private lemma not_hasRealSpectralGap_of_ray {q r : ℝ}
    (h : r * (8 * q ^ 3 - 27 * r) < 0 ∨ r = 0) : ¬ HasRealSpectralGap q r := by
  obtain ⟨Λp, hray⟩ := real_spectrum_ray_of_discr_neg h; rintro ⟨a, b, _, ha, -, hgap⟩
  exact hgap ((a + b) / 2) ⟨by linarith, by linarith⟩
    ((hray _).mpr (by linarith [(hray a).mp ha]))

/-- Real-axis spectral gap criterion (including threshold `r = (8 / 27) q^3`): `S^Λ ∩ ℝ` has a
real spectral gap iff `0 < q * r ≤ (8 / 27) q^4`. -/
theorem hasRealSpectralGap_iff (q r : ℝ) :
    HasRealSpectralGap q r ↔ 0 < q * r ∧ q * r ≤ (8 / 27 : ℝ) * q ^ 4 := by
  rcases lt_trichotomy (r * (8 * q ^ 3 - 27 * r)) 0 with hneg | heq | hpos
  · refine ⟨fun hg ↦ absurd hg (not_hasRealSpectralGap_of_ray (Or.inl hneg)),
      fun ⟨hqr, hle⟩ ↦ ?_⟩
    have hq : q ≠ 0 := fun h0 ↦ by simp [h0] at hqr
    have hnn := mul_nonneg hqr.le (by linarith : 0 ≤ 8 * q ^ 4 - 27 * (q * r))
    have hid : q ^ 2 * (r * (8 * q ^ 3 - 27 * r)) =
        (q * r) * (8 * q ^ 4 - 27 * (q * r)) := by ring
    nlinarith [sq_pos_of_ne_zero hq]
  · rcases mul_eq_zero.mp heq with rfl | h27
    · simp [not_hasRealSpectralGap_of_ray (Or.inr rfl)]
    · by_cases hq : q = 0
      · subst hq; simp [show r = 0 by linarith, not_hasRealSpectralGap_of_ray (Or.inr rfl)]
      · have hr_eq : r = (8 / 27 : ℝ) * q ^ 3 := by linarith
        have ht := real_spectrum_threshold_eight_twenty_sevenths hq
          (by linarith : 27 * r = 8 * q ^ 3)
        refine ⟨fun _ ↦ ⟨by
            rw [show q * r = (8 / 27 : ℝ) * q ^ 4 by rw [hr_eq]; ring]; positivity,
            le_of_eq (by rw [hr_eq]; ring)⟩,
          fun _ ↦ ⟨-(1 / 3 : ℝ) * q ^ 2, (8 / 3 : ℝ) * q ^ 2, by nlinarith [sq_pos_of_ne_zero hq],
            (ht _).mpr (Or.inl rfl), (ht _).mpr (Or.inr le_rfl),
            fun Λ hΛ hm ↦ by rcases (ht Λ).mp hm with _ | _ <;> linarith [hΛ.1, hΛ.2]⟩⟩
  · have hb := (prod_eight_sub_pos_iff q r).mp hpos
    obtain ⟨Λ₀, Λm, Λp, h01, h12, hiff⟩ := (hasNonDegenerateRealSpectralGap_iff' q r).mpr hpos
    exact ⟨fun _ ↦ ⟨hb.1, hb.2.le⟩, fun _ ↦
      ⟨Λm, Λp, h12, (hiff Λm).mpr (Or.inl ⟨h01.le, le_rfl⟩), (hiff Λp).mpr (Or.inr le_rfl),
        fun Λ hΛ hm ↦ by rcases (hiff Λ).mp hm with ⟨_, _⟩ | _ <;> linarith [hΛ.1, hΛ.2]⟩⟩

/-- Threshold witness at `(q, r) = (1, 8 / 27)`: `Δ_Λ Δ_w P = 0`, yet `HasRealSpectralGap`
holds (with `S^Λ ∩ ℝ = {-1/3} ∪ [8/3, ∞)`). -/
theorem prop2_threshold_counterexample :
    (discrimWLambdaCubic 1 (8 / 27)).discr = 0 ∧
      ¬ (0 < (8 / 27 : ℝ) * (8 * 1 ^ 3 - 27 * (8 / 27 : ℝ))) ∧
      HasRealSpectralGap 1 (8 / 27) ∧
      ((-1 / 3 : ℝ) : ℂ) ∈ stabilitySpectrumLambda 1 (8 / 27) ∧
      ((8 / 3 : ℝ) : ℂ) ∈ stabilitySpectrumLambda 1 (8 / 27) ∧
      (∀ Λ ∈ Set.Ioo (-1 / 3 : ℝ) (8 / 3 : ℝ), (Λ : ℂ) ∉ stabilitySpectrumLambda 1 (8 / 27)) ∧
      ¬ HasNonDegenerateRealSpectralGap 1 (8 / 27) := by
  have ht := real_spectrum_threshold_eight_twenty_sevenths (q := 1) (r := 8 / 27) one_ne_zero
    (by norm_num)
  exact ⟨by rw [discrimWLambda_discr]; norm_num, by norm_num,
    (hasRealSpectralGap_iff 1 (8 / 27)).mpr ⟨by norm_num, by norm_num⟩,
    (ht (-1 / 3)).mpr (Or.inl (by norm_num)), (ht (8 / 3)).mpr (Or.inr (by norm_num)),
    fun Λ hΛ hm ↦ by rcases (ht Λ).mp hm with _ | _ <;> linarith [hΛ.1, hΛ.2],
    (hasNonDegenerateRealSpectralGap_iff' 1 (8 / 27)).not.mpr (by norm_num)⟩

/-! ### Auxiliary Polynomial and Proposition 3.3 -/

/-- Auxiliary polynomial `(ζ - k_0^2)(ζ - k_1^2)(ζ - k_2^2)` in `(ζ, Λ)`. -/
def polyPcal (q r : ℝ) (ζ Λ : ℂ) : ℂ :=
  ζ ^ 3 - 2 * (3 * Λ + (q : ℂ) ^ 2) * ζ ^ 2 + (3 * Λ + (q : ℂ) ^ 2) ^ 2 * ζ +
    (-4 * Λ ^ 3 + 8 * (q : ℂ) ^ 2 * Λ ^ 2 - 4 * (q : ℂ) * ((q : ℂ) ^ 3 - 9 * (r : ℂ)) * Λ +
      27 * (r : ℂ) ^ 2 - 4 * (r : ℂ) * (q : ℂ) ^ 3)
theorem polyPcal_def : polyPcal = fun (q r : ℝ) (ζ Λ : ℂ) ↦
    ζ ^ 3 - 2 * (3 * Λ + (q : ℂ) ^ 2) * ζ ^ 2 + (3 * Λ + (q : ℂ) ^ 2) ^ 2 * ζ +
      (-4 * Λ ^ 3 + 8 * (q : ℂ) ^ 2 * Λ ^ 2 - 4 * (q : ℂ) * ((q : ℂ) ^ 3 - 9 * (r : ℂ)) * Λ +
        27 * (r : ℂ) ^ 2 - 4 * (r : ℂ) * (q : ℂ) ^ 3) := by rfl
@[simp] theorem polyPcal_apply (q r : ℝ) (ζ Λ : ℂ) : polyPcal q r ζ Λ =
    ζ ^ 3 - 2 * (3 * Λ + (q : ℂ) ^ 2) * ζ ^ 2 + (3 * Λ + (q : ℂ) ^ 2) ^ 2 * ζ +
      (-4 * Λ ^ 3 + 8 * (q : ℂ) ^ 2 * Λ ^ 2 - 4 * (q : ℂ) * ((q : ℂ) ^ 3 - 9 * (r : ℂ)) * Λ +
        27 * (r : ℂ) ^ 2 - 4 * (r : ℂ) * (q : ℂ) ^ 3) := by rfl

/-- Factorization `polyPcal q r ζ Λ = ∏ i, (ζ - kDiff w i ^ 2)` for any root triple `w`. -/
theorem polyPcal_eq_prod_kDiff_sq {q r : ℝ} {ζ Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) :
    polyPcal q r ζ Λ = ∏ i : Fin 3, (ζ - kDiff w i ^ 2) := by
  obtain ⟨hs1, hs2, hs3⟩ := (isRootTriple_charPolyLambda_iff q r Λ w).mp hw
  have hΛ : Λ = -(w 0 * w 1 + w 0 * w 2 + w 1 * w 2) := by linear_combination hs2
  have hr : (r : ℂ) = (w 0 + w 1 + w 2) * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) -
      w 0 * w 1 * w 2 := by rw [← hs1, hΛ] at hs3; linear_combination hs3
  rw [polyPcal_apply, Fin.prod_univ_three, kDiff_apply, kDiff_apply, kDiff_apply, hr, hΛ, ← hs1]
  simp only [Fin.reduceAdd]; ring

/-- Expansion of `polyPcal q r ζ Λ` as a cubic polynomial in `Λ`. -/
theorem polyPcal_eq_cubic_Lambda (q r : ℝ) (ζ Λ : ℂ) :
    polyPcal q r ζ Λ = -4 * Λ ^ 3 + Λ ^ 2 * (9 * ζ + 8 * (q : ℂ) ^ 2) -
      2 * Λ * (3 * ζ ^ 2 - 3 * (q : ℂ) ^ 2 * ζ + 2 * (q : ℂ) ^ 4 - 18 * (q : ℂ) * (r : ℂ)) +
      ζ ^ 3 - 2 * (q : ℂ) ^ 2 * ζ ^ 2 + (q : ℂ) ^ 4 * ζ + 27 * (r : ℂ) ^ 2 -
      4 * (q : ℂ) ^ 3 * (r : ℂ) := by rw [polyPcal_apply]; ring

/-- Relation `(discrimW q r Λ : ℂ) = -polyPcal q r 0 (Λ : ℂ)`. -/
theorem discrimW_eq_neg_polyPcal_zero (q r Λ : ℝ) :
    (discrimW q r Λ : ℂ) = -polyPcal q r 0 (Λ : ℂ) := by
  rw [discrimW_apply, polyPcal_apply]; push_cast; ring

/-- Characterization of `stabilitySpectrumLambda`: `Λ ∈ S^Λ` iff `∃ ζ ≥ 0, P(ζ, Λ) = 0`. -/
theorem mem_stabilitySpectrumLambda_iff_exists_polyPcal (q r : ℝ) (Λ : ℂ) :
    Λ ∈ stabilitySpectrumLambda q r ↔ ∃ ζ : ℝ, 0 ≤ ζ ∧ polyPcal q r (ζ : ℂ) Λ = 0 := by
  obtain ⟨w, hw⟩ := exists_isRootTriple_charPolyLambda q r Λ
  rw [mem_stabilitySpectrumLambda_iff_of_isRootTriple hw]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨(kDiff w i).re ^ 2, sq_nonneg _, ?_⟩, fun ⟨ζ, hζ, hzero⟩ ↦ ?_⟩
  · rw [polyPcal_eq_prod_kDiff_sq hw]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr <| by
      rw [Complex.ofReal_pow, ← show kDiff w i = ((kDiff w i).re : ℂ) from Complex.ext rfl hi])
  · rw [polyPcal_eq_prod_kDiff_sq hw, Finset.prod_eq_zero_iff] at hzero
    obtain ⟨i, -, hi⟩ := hzero; let z : ℂ := kDiff w i
    have h := Complex.ext_iff.mp (sub_eq_zero.mp hi).symm
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h
    exact ⟨i, (mul_eq_zero.mp (by linarith [h.2] : z.re * z.im = 0)).elim
      (fun hzr ↦ by by_contra hne; nlinarith [h.1, mul_self_pos.mpr hne]) id⟩

/-- Complex-conjugation invariance of `stabilitySpectrumLambda q r`. -/
theorem star_mem_stabilitySpectrumLambda_iff (q r : ℝ) (Λ : ℂ) :
    starRingEnd ℂ Λ ∈ stabilitySpectrumLambda q r ↔ Λ ∈ stabilitySpectrumLambda q r := by
  simp only [mem_stabilitySpectrumLambda_iff_exists_polyPcal]
  refine exists_congr fun ζ ↦ and_congr_right fun _ ↦ ?_
  rw [show polyPcal q r (ζ : ℂ) (starRingEnd ℂ Λ) = starRingEnd ℂ (polyPcal q r (ζ : ℂ) Λ) by
    simp only [polyPcal_apply, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      Complex.conj_ofReal], map_eq_zero]

/-- Complex-conjugation invariance of `stabilitySpectrum α β a b q`. -/
theorem star_mem_stabilitySpectrum_iff (α β a b q : ℝ) (lam : ℂ) :
    starRingEnd ℂ lam ∈ stabilitySpectrum α β a b q ↔ lam ∈ stabilitySpectrum α β a b q := by
  simp only [mem_stabilitySpectrum_iff_mem_stabilitySpectrumLambda]
  rw [show (starRingEnd ℂ lam) ^ 2 - (cwP α β a b : ℂ) = starRingEnd ℂ
      (lam ^ 2 - (cwP α β a b : ℂ)) by simp only [map_sub, map_pow, Complex.conj_ofReal]]
  exact star_mem_stabilitySpectrumLambda_iff q (cwR α β a b q) _

end

end Papers.arxiv_2109_04296
