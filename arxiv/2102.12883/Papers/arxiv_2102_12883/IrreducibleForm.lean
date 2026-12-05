module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, Borka Jadrijević, and László
   Remete, "Totally real Thue inequalities over imaginary quadratic fields: an improvement",
   arXiv:2102.12883v1, https://arxiv.org/abs/2102.12883v1 (Glasnik Matematički 55(2), 2020,
   191-194, DOI: 10.3336/gm.55.2.02). Original paper copyright (c) 2020-2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12883.Defs

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Homogenize
import TauCeti.Algebra.Polynomial.Homogenize
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Irreducible Binary Forms and Vanishing on Integer Pairs

Vanishing criteria for irreducible integral binary forms `F ∈ ℤ[X, Y]` of degree `n ≥ 2`:

1. `eval_eq_zero_iff_of_irreducible`: if `f(X) = F(X, 1)` has degree `n` and is irreducible over
   `ℚ`, then `F(a, b) = 0 ↔ a = 0 ∧ b = 0` for all `a, b ∈ ℤ`.
2. `eval_eq_zero_iff_of_roots_of_irreducible`: specialization when `f` is monic with `n` distinct
   real roots and irreducible over `ℚ`.
3. `natDegree_dehomogenize_eq_of_irreducible` and `eval_eq_zero_iff_of_form_irreducible`: if `F` is
   irreducible over `ℚ` as a bivariate form of degree `n ≥ 2`, then `f(X) = F(X, 1)` has degree `n`
   and `F(a, b) = 0 ↔ a = 0 ∧ b = 0` for all `a, b ∈ ℤ`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to the irreducibility hypothesis on the binary form `F` in Section 1 (lines 95–96)
and Section 2 (lines 265 and 291) of `main.tex`
(`arXiv:2102.12883v1`).
-/

public section

namespace Papers.arxiv_2102_12883

open Polynomial

private lemma isUnit_of_isUnit_homogenize_natDegree {p : Polynomial ℚ}
    (h : IsUnit (p.homogenize p.natDegree)) : IsUnit p := by
  obtain ⟨c, hc, hce⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
  have hap := congrArg (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℚ), 1]) hce
  rw [MvPolynomial.aeval_C, Polynomial.aeval_homogenize_X_one p le_rfl] at hap
  rw [hap]
  exact isUnit_C.mpr hc

private lemma eval_int_cast_rat (F : MvPolynomial (Fin 2) ℤ) (a b : ℤ) :
    ((MvPolynomial.eval ![a, b] F : ℤ) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (F.map (Int.castRingHom ℚ)) := by
  rw [MvPolynomial.eval_map]
  change Int.castRingHom ℚ (MvPolynomial.eval₂ (RingHom.id ℤ) ![a, b] F) = _
  rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

/-- For a binary form `F` of degree `n ≥ 2` whose dehomogenization `f(X) = F(X, 1)` has degree `n`
and is irreducible over `ℚ`, the only integer solution to `F(a, b) = 0` is `(0, 0)`. -/
theorem eval_eq_zero_iff_of_irreducible {n : ℕ} (hn : 2 ≤ n) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hdeg : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).natDegree = n)
    (hirr : Irreducible
      ((MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℚ)))
    (a b : ℤ) :
    MvPolynomial.eval ![a, b] F = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h0
    set f : Polynomial ℤ := MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F
    set fℚ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
    have hhom : f.homogenize n = F := Polynomial.homogenize_eq_of_isHomogeneous hF rfl
    have hfℚ_deg : fℚ.natDegree = n :=
      (Polynomial.natDegree_map_eq_of_injective Int.cast_injective f).trans hdeg
    by_cases hb : b = 0
    · refine ⟨?_, hb⟩
      subst hb
      have hev : MvPolynomial.eval ![a, (0 : ℤ)] (f.homogenize n) = f.coeff n * a ^ n := by
        simpa [MvPolynomial.aeval_def] using
          (Polynomial.aeval_homogenize_of_eq_zero (A := ℤ) f n ![a, (0 : ℤ)] rfl)
      rw [← hhom, hev] at h0
      have hf0 : f ≠ 0 := by
        intro hfz
        rw [hfz, Polynomial.natDegree_zero] at hdeg
        omega
      have hcoeff : f.coeff n ≠ 0 := by
        rw [← hdeg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hf0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hcoeff)
    · exfalso
      have hbℚ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
      have h0ℚ : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (F.map (Int.castRingHom ℚ)) = 0 := by
        rw [← eval_int_cast_rat, h0, Int.cast_zero]
      have hmap : F.map (Int.castRingHom ℚ) = fℚ.homogenize n := by
        rw [← hhom, Polynomial.homogenize_map]
      rw [hmap, Polynomial.eval_homogenize hfℚ_deg.le ![(a : ℚ), (b : ℚ)] hbℚ] at h0ℚ
      have heval_zero : fℚ.eval ((a : ℚ) / (b : ℚ)) = 0 :=
        (mul_eq_zero.mp h0ℚ).resolve_right (pow_ne_zero n hbℚ)
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr heval_zero
      rcases hirr.isUnit_or_isUnit hq with hu | hu
      · have hdeg1 : (Polynomial.X - Polynomial.C ((a : ℚ) / (b : ℚ))).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at hdeg1
        omega
      · have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hq_ne : q ≠ 0 := hu.ne_zero
        have hx_ne : (Polynomial.X - Polynomial.C ((a : ℚ) / (b : ℚ))) ≠ 0 :=
          Polynomial.X_sub_C_ne_zero _
        have hmul_deg := congrArg Polynomial.natDegree hq
        rw [hfℚ_deg, Polynomial.natDegree_mul hx_ne hq_ne,
          Polynomial.natDegree_X_sub_C, hq_deg] at hmul_deg
        omega
  · rintro ⟨rfl, rfl⟩
    have hvec : (![(0 : ℤ), (0 : ℤ)] : Fin 2 → ℤ) = 0 := by
      funext i
      fin_cases i <;> rfl
    rw [hvec, MvPolynomial.eval_zero, hF.constantCoeff_eq_zero (by omega)]

/-- For a binary form `F` of degree `n ≥ 2` whose dehomogenization `f(X) = F(X, 1)` is monic,
has `n` distinct real roots, and is irreducible over `ℚ`, the only integer solution to
`F(a, b) = 0` is `(0, 0)`. -/
theorem eval_eq_zero_iff_of_roots_of_irreducible {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (hirr : Irreducible
      ((MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℚ)))
    (a b : ℤ) :
    MvPolynomial.eval ![a, b] F = 0 ↔ a = 0 ∧ b = 0 :=
  eval_eq_zero_iff_of_irreducible hn hF (natDegree_dehomogenize_eq hF hmonic hinj hroots) hirr a b

/-- If an integral binary form `F` of degree `n ≥ 2` is irreducible over `ℚ`, then its
dehomogenization `f(X) = F(X, 1)` has degree `n`. -/
theorem natDegree_dehomogenize_eq_of_irreducible {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hirrF : Irreducible (F.map (Int.castRingHom ℚ))) :
    (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).natDegree = n := by
  set f : Polynomial ℤ := MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F
  set fℚ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  set Fℚ : MvPolynomial (Fin 2) ℚ := F.map (Int.castRingHom ℚ)
  have hFℚ : Fℚ.IsHomogeneous n := hF.map (Int.castRingHom ℚ)
  have hFℚ_dehom : MvPolynomial.aeval ![(Polynomial.X : Polynomial ℚ), 1] Fℚ = fℚ :=
    MvPolynomial.aeval_X_one_map (Int.castRingHom ℚ) F
  have hfℚ_le : fℚ.natDegree ≤ n := by
    rw [← hFℚ_dehom]
    exact hFℚ.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp
  have hhomFℚ : fℚ.homogenize n = Fℚ :=
    Polynomial.homogenize_eq_of_isHomogeneous hFℚ hFℚ_dehom
  have hfℚ_deg : fℚ.natDegree = n := by
    by_contra hne
    have hsub : 1 ≤ n - fℚ.natDegree := by omega
    have hdvd1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∣
        MvPolynomial.X 1 ^ (n - fℚ.natDegree) :=
      dvd_pow_self _ (by omega)
    have hdvdFℚ : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∣ Fℚ := by
      rw [← hhomFℚ, Polynomial.homogenize_eq_X_pow_mul_homogenize_natDegree hfℚ_le]
      exact dvd_mul_of_dvd_left hdvd1 _
    obtain ⟨Q, hQ⟩ := hdvdFℚ
    rcases hirrF.isUnit_or_isUnit hQ with hu | hu
    · obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
      have htd := congrArg MvPolynomial.totalDegree hc
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at htd
      omega
    · obtain ⟨u, rfl⟩ := hu
      have hdvdX : Fℚ ∣ MvPolynomial.X 1 :=
        ⟨↑u⁻¹, by rw [hQ, mul_assoc, Units.mul_inv, mul_one]⟩
      exact hFℚ.not_dvd_X hn 1 hdvdX
  exact (Polynomial.natDegree_map_eq_of_injective Int.cast_injective f).symm.trans hfℚ_deg

private lemma irreducible_dehomogenize_of_form_irreducible {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hirrF : Irreducible (F.map (Int.castRingHom ℚ))) :
    Irreducible
      ((MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℚ)) := by
  set f : Polynomial ℤ := MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F
  set fℚ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  set Fℚ : MvPolynomial (Fin 2) ℚ := F.map (Int.castRingHom ℚ)
  have hFℚ : Fℚ.IsHomogeneous n := hF.map (Int.castRingHom ℚ)
  have hFℚ_dehom : MvPolynomial.aeval ![(Polynomial.X : Polynomial ℚ), 1] Fℚ = fℚ :=
    MvPolynomial.aeval_X_one_map (Int.castRingHom ℚ) F
  have hhomFℚ : fℚ.homogenize n = Fℚ :=
    Polynomial.homogenize_eq_of_isHomogeneous hFℚ hFℚ_dehom
  have hfℚ_deg : fℚ.natDegree = n :=
    (Polynomial.natDegree_map_eq_of_injective Int.cast_injective f).trans
      (natDegree_dehomogenize_eq_of_irreducible hn hF hirrF)
  have hfℚ_ne : fℚ ≠ 0 := by
    intro hfz
    rw [hfz, Polynomial.natDegree_zero] at hfℚ_deg
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hgh
    have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hfℚ_ne)
    have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hfℚ_ne)
    have hdeg_sum : g.natDegree + h.natDegree = n := by
      rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hgh, hfℚ_deg]
    have hFℚ_mul : Fℚ = g.homogenize g.natDegree * h.homogenize h.natDegree := by
      rw [← hhomFℚ, hgh, ← hdeg_sum, Polynomial.homogenize_mul g h le_rfl le_rfl]
    rcases hirrF.isUnit_or_isUnit hFℚ_mul with hu | hu
    · exact Or.inl (isUnit_of_isUnit_homogenize_natDegree hu)
    · exact Or.inr (isUnit_of_isUnit_homogenize_natDegree hu)

/-- For a binary form `F` of degree `n ≥ 2` that is irreducible over `ℚ`, the only integer
solution to `F(a, b) = 0` is `(0, 0)`. -/
theorem eval_eq_zero_iff_of_form_irreducible {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hirrF : Irreducible (F.map (Int.castRingHom ℚ))) (a b : ℤ) :
    MvPolynomial.eval ![a, b] F = 0 ↔ a = 0 ∧ b = 0 :=
  eval_eq_zero_iff_of_irreducible hn hF
    (natDegree_dehomogenize_eq_of_irreducible hn hF hirrF)
    (irreducible_dehomogenize_of_form_irreducible hn hF hirrF) a b

end Papers.arxiv_2102_12883
