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

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import TauCeti.Algebra.Polynomial.Homogenize
import TauCeti.Algebra.Squarefree

/-!
# Definitions and Infrastructure for Relative Totally Real Thue Inequalities

Foundational definitions and algebraic infrastructure for Gaál–Jadrijević–Remete,
*Totally real Thue inequalities over imaginary quadratic fields: an improvement*
(`arXiv:2102.12883v1`), over canonical Mathlib and `TauCeti` carriers:

1. **Binary forms and linear factorization**: for an integral binary form `F` of degree `n` whose
   dehomogenization `f(X) = F(X, 1)` is monic with `n` distinct real roots `α : Fin n → ℝ`, we
   derive `f.natDegree = n` and the exact linear factorization `F(x, y) = ∏ i, (x - α i * y)` over
   `ℝ` and `ℂ`.
2. **Imaginary quadratic fields and rings of integers**: for a squarefree positive integer `m`
   (`[NeZero m]`), `ImagQuadField m := QuadraticAlgebra ℚ ((-(m : ℤ) : ℤ) : ℚ) 0` models `ℚ(i√m)`,
   with ring of integers `𝓞 (ImagQuadField m)`, integral parity parameter
   `sParam m = if m % 4 = 3 then 2 else 1`, canonical coordinate equivalence
   `intCoordsEquiv : 𝓞 (ImagQuadField m) ≃ ℤ × ℤ` (directly from
   `QuadraticAlgebra.ringOfIntegersEquivHalf` and `QuadraticAlgebra.ringOfIntegersEquiv`),
   coordinate projections `coord₁`, `coord₂`, and distinguished complex embedding `complexEmbed m`
   (showing invariance of `‖φ z‖` and `‖F(φ x, φ y)‖` across all complex embeddings `φ`).
3. **Constants `A, B, C, G`**: `rootMinSep α`, `rootMinProdSep α`, `constC α ε K`, and
   `constG α ε K`, with positivity and upper-bound lemmas.

## Source correspondence

Corresponds to the setup in Section 1 (lines 74–116) of `main.tex`
(`arXiv:2102.12883v1`).
-/

public section

namespace Papers.arxiv_2102_12883

open Polynomial NumberField Complex ComplexConjugate

/-! ### 1. Binary forms and linear factorization -/

section BinaryForm

private lemma dehomogenize_natDegree_le {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n) :
    (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).natDegree ≤ n :=
  hF.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp

private lemma map_real_roots_eq {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots :
      ∀ i, Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0) :
    let fℝ :=
      (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℝ)
    fℝ.natDegree = n ∧ fℝ.roots = Finset.univ.val.map α := by
  intro fℝ
  have hmonicℝ : fℝ.Monic := hmonic.map (Int.castRingHom ℝ)
  have hfℝ0 : fℝ ≠ 0 := hmonicℝ.ne_zero
  have hle_n : fℝ.natDegree ≤ n :=
    (Polynomial.natDegree_map_le).trans (dehomogenize_natDegree_le hF)
  set s : Multiset ℝ := Finset.univ.val.map α
  have hs_nodup : s.Nodup := Finset.univ.nodup.map hinj
  have hs_le : s ≤ fℝ.roots := by
    rw [Multiset.le_iff_subset hs_nodup]
    intro r hr
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hr
    rw [Polynomial.mem_roots hfℝ0, Polynomial.IsRoot.def]
    simpa [fℝ, Polynomial.aeval_def, Polynomial.eval_map] using hroots i
  have hcard_le : s.card ≤ fℝ.roots.card := Multiset.card_le_card hs_le
  have hroots_le : fℝ.roots.card ≤ fℝ.natDegree := Polynomial.card_roots' fℝ
  have hs_card : s.card = n := by simp [s]
  have hdeg : fℝ.natDegree = n := by omega
  have hroots_eq : fℝ.roots = s :=
    (Multiset.eq_of_le_of_card_le hs_le (by omega)).symm
  exact ⟨hdeg, hroots_eq⟩

/-- For a degree-`n` binary form `F` whose dehomogenization `f(X) = F(X, 1)` is monic and has `n`
distinct real roots, `f` automatically has degree `n`. -/
theorem natDegree_dehomogenize_eq {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0) :
    (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).natDegree = n := by
  have h := (map_real_roots_eq hF hmonic hinj hroots).1
  rwa [hmonic.natDegree_map (Int.castRingHom ℝ)] at h

/-- Over `ℝ`, the dehomogenization `F(X, 1)` factors as `∏ i, (X - C (α i))`. -/
theorem map_dehomogenize_real_eq_prod {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0) :
    (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℝ) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) := by
  set fℝ := (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℝ)
  obtain ⟨hdeg, hroots_eq⟩ := map_real_roots_eq hF hmonic hinj hroots
  have hcard : Multiset.card fℝ.roots = fℝ.natDegree := by
    rw [hroots_eq, hdeg]; simp
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hlead : fℝ.leadingCoeff = 1 := (hmonic.map (Int.castRingHom ℝ)).leadingCoeff
  rw [hlead, Polynomial.C_1, one_mul, hroots_eq] at hfac
  rw [← hfac, Multiset.map_map, Function.comp_def]
  exact (Finset.prod_eq_multiset_prod Finset.univ fun i ↦ Polynomial.X - Polynomial.C (α i)).symm

/-- Over `ℂ`, the dehomogenization `F(X, 1)` factors as `∏ i, (X - C (α i : ℂ))`. -/
theorem map_dehomogenize_complex_eq_prod {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0) :
    (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℂ) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i : ℂ)) := by
  have hcomp : Int.castRingHom ℂ = (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) :=
    RingHom.ext_int _ _
  rw [hcomp, ← Polynomial.map_map, map_dehomogenize_real_eq_prod hF hmonic hinj hroots,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Over `ℝ`, the binary form `F` factors into linear forms `∏ i, (X 0 - C (α i) * X 1)`. -/
theorem map_real_eq_prod {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0) :
    F.map (Int.castRingHom ℝ) =
      ∏ i : Fin n, (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1) := by
  set f := MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F
  have hhom : f.homogenize n = F := Polynomial.homogenize_eq_of_isHomogeneous hF rfl
  have hmap : F.map (Int.castRingHom ℝ) = (f.map (Int.castRingHom ℝ)).homogenize n := by
    rw [← hhom, Polynomial.homogenize_map]
  rw [hmap, map_dehomogenize_real_eq_prod hF hmonic hinj hroots]
  have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) =
      ((Finset.univ.val.map α).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map, Function.comp_def]
    exact Finset.prod_eq_multiset_prod Finset.univ fun i ↦ Polynomial.X - Polynomial.C (α i)
  have hcard : Multiset.card (Finset.univ.val.map α) = n := by simp
  have hhom' := Polynomial.homogenize_multiset_prod_X_sub_C (Finset.univ.val.map α)
  rw [hcard] at hhom'
  rw [hprod, hhom', Multiset.map_map, Function.comp_def]
  exact (Finset.prod_eq_multiset_prod Finset.univ
    fun i ↦ MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1).symm

/-- Over `ℂ`, the binary form `F` factors into linear forms `∏ i, (X 0 - C (α i : ℂ) * X 1)`. -/
theorem map_complex_eq_prod {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0) :
    F.map (Int.castRingHom ℂ) =
      ∏ i : Fin n, (MvPolynomial.X 0 - MvPolynomial.C (α i : ℂ) * MvPolynomial.X 1) := by
  have hcomp : Int.castRingHom ℂ = (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) :=
    RingHom.ext_int _ _
  rw [hcomp, ← MvPolynomial.map_map, map_real_eq_prod hF hmonic hinj hroots, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Real evaluation of `F` at `(x, y)` factors as `∏ i, (x - α i * y)`. -/
theorem aeval_real_eq_prod {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (x y : ℝ) :
    MvPolynomial.aeval ![x, y] F = ∏ i : Fin n, (x - α i * y) := by
  have halg : algebraMap ℤ ℝ = Int.castRingHom ℝ := RingHom.ext_int _ _
  rw [MvPolynomial.aeval_def, halg, ← MvPolynomial.eval_map,
    map_real_eq_prod hF hmonic hinj hroots, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Complex evaluation of `F` at `(x, y)` factors as `∏ i, (x - (α i : ℂ) * y)`. -/
theorem aeval_complex_eq_prod {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (x y : ℂ) :
    MvPolynomial.aeval ![x, y] F = ∏ i : Fin n, (x - (α i : ℂ) * y) := by
  have halg : algebraMap ℤ ℂ = Int.castRingHom ℂ := RingHom.ext_int _ _
  rw [MvPolynomial.aeval_def, halg, ← MvPolynomial.eval_map,
    map_complex_eq_prod hF hmonic hinj hroots, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Integer evaluation `F(a, b)` cast to `ℝ` factors as `∏ i, ((a : ℝ) - α i * (b : ℝ))`. -/
theorem eval_int_eq_prod {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (a b : ℤ) :
    ((MvPolynomial.eval ![a, b] F : ℤ) : ℝ) = ∏ i : Fin n, ((a : ℝ) - α i * (b : ℝ)) := by
  have heq :
      ((MvPolynomial.eval ![a, b] F : ℤ) : ℝ) = MvPolynomial.aeval ![(a : ℝ), (b : ℝ)] F := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def]
    change Int.castRingHom ℝ (MvPolynomial.eval₂ (RingHom.id ℤ) ![a, b] F) = _
    rw [MvPolynomial.hom_eval₂]
    have hcomp : (Int.castRingHom ℝ).comp (RingHom.id ℤ) = algebraMap ℤ ℝ := RingHom.ext_int _ _
    rw [hcomp]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [heq, aeval_real_eq_prod hF hmonic hinj hroots]

end BinaryForm

/-! ### 2. Imaginary quadratic field `ℚ(i√m)` and its ring of integers -/

section ImagQuadField

/-- The imaginary quadratic field model `M = ℚ(i√m)` realized as `QuadraticAlgebra ℚ (-m) 0`. -/
abbrev ImagQuadField (m : ℕ) : Type :=
  QuadraticAlgebra ℚ ((-(m : ℤ) : ℤ) : ℚ) 0

/-- For `1 ≤ m`, `-(m : ℤ)` is negative and hence not a square in `ℤ`. -/
theorem not_isSquare_neg_natCast (m : ℕ) (hm : 1 ≤ m) : ¬ IsSquare (-(m : ℤ)) :=
  not_isSquare_of_neg (by omega)

/-- For `1 ≤ m`, `-(m : ℚ)` is negative and hence not a square in `ℚ`. -/
theorem not_isSquare_neg_natCast_rat (m : ℕ) (hm : 1 ≤ m) : ¬ IsSquare (-(m : ℚ)) :=
  not_isSquare_of_neg (by exact_mod_cast (by omega : -(m : ℤ) < 0))

/-- For squarefree `m`, `-(m : ℤ)` is squarefree in `ℤ`. -/
theorem squarefree_neg_natCast {m : ℕ} (hsf : Squarefree m) : Squarefree (-(m : ℤ)) :=
  (Int.squarefree_natCast.mpr hsf).neg

/-- For squarefree `m` with `m % 4 ≠ 3`, `m % 4 = 1 ∨ m % 4 = 2`. -/
theorem mod_four_eq_one_or_two_of_squarefree {m : ℕ} (hsf : Squarefree m) (hm4 : m % 4 ≠ 3) :
    m % 4 = 1 ∨ m % 4 = 2 := by
  have hndvd : ¬ 4 ∣ m := fun h4 ↦
    (by decide : ¬ IsUnit 2) (hsf 2 (by simpa using h4))
  omega

/-- The parity parameter `s = 2` when `m ≡ 3 (mod 4)` and `s = 1` when `m ≡ 1, 2 (mod 4)`. -/
@[expose] def sParam (m : ℕ) : ℕ := if m % 4 = 3 then 2 else 1

theorem sParam_def (m : ℕ) : sParam m = if m % 4 = 3 then 2 else 1 := rfl

@[simp, grind =]
theorem sParam_of_mod_four_eq_three {m : ℕ} (h : m % 4 = 3) : sParam m = 2 := by
  simp [sParam_def, h]

@[simp, grind =]
theorem sParam_of_mod_four_ne_three {m : ℕ} (h : m % 4 ≠ 3) : sParam m = 1 := by
  simp [sParam_def, h]

theorem sParam_pos (m : ℕ) : 0 < sParam m := by
  rw [sParam_def]; split_ifs <;> omega

theorem sParam_ne_zero (m : ℕ) : sParam m ≠ 0 :=
  (sParam_pos m).ne'

theorem one_le_sParam (m : ℕ) : 1 ≤ sParam m :=
  sParam_pos m

theorem sParam_le_two (m : ℕ) : sParam m ≤ 2 := by
  rw [sParam_def]; split_ifs <;> omega

/-- Canonical integral coordinate equivalence `𝓞 (ImagQuadField m) ≃ ℤ × ℤ`, sending
`x₁ + x₂ * (1 + i√m)/2` (`m ≡ 3 (mod 4)`) or `x₁ + x₂ * i√m` (`m ≡ 1, 2 (mod 4)`) to `(x₁, x₂)`. -/
noncomputable def intCoordsEquiv {m : ℕ} [NeZero m] (hsf : Squarefree m) :
    𝓞 (ImagQuadField m) ≃ ℤ × ℤ :=
  if hm4 : m % 4 = 3 then
    let eH := QuadraticAlgebra.ringOfIntegersEquivHalf (squarefree_neg_natCast hsf) (by omega)
    eH.toEquiv.trans
      { toFun := fun z ↦ (z.re, z.im)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun z ↦ by cases z; rfl
        right_inv := fun p ↦ by cases p; rfl }
  else
    let e := QuadraticAlgebra.ringOfIntegersEquiv (squarefree_neg_natCast hsf) (by omega)
    e.toEquiv.trans
      { toFun := fun z ↦ (z.re, z.im)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun z ↦ by cases z; rfl
        right_inv := fun p ↦ by cases p; rfl }

/-- First canonical integer coordinate `x₁` of `x ∈ 𝓞 (ImagQuadField m)`. -/
@[expose] noncomputable def coord₁ {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (x : 𝓞 (ImagQuadField m)) : ℤ :=
  (intCoordsEquiv hsf x).1

/-- Second canonical integer coordinate `x₂` of `x ∈ 𝓞 (ImagQuadField m)`. -/
@[expose] noncomputable def coord₂ {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (x : 𝓞 (ImagQuadField m)) : ℤ :=
  (intCoordsEquiv hsf x).2

theorem coord₁_def {m : ℕ} [NeZero m] (hsf : Squarefree m) (x : 𝓞 (ImagQuadField m)) :
    coord₁ hsf x = (intCoordsEquiv hsf x).1 := rfl

theorem coord₂_def {m : ℕ} [NeZero m] (hsf : Squarefree m) (x : 𝓞 (ImagQuadField m)) :
    coord₂ hsf x = (intCoordsEquiv hsf x).2 := rfl

@[simp, grind =]
theorem intCoordsEquiv_apply {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (x : 𝓞 (ImagQuadField m)) :
    intCoordsEquiv hsf x = (coord₁ hsf x, coord₂ hsf x) := by
  ext <;> rfl

@[simp, grind =]
theorem coord₁_intCoordsEquiv_symm {m : ℕ} [NeZero m] (hsf : Squarefree m) (x₁ x₂ : ℤ) :
    coord₁ hsf ((intCoordsEquiv hsf).symm (x₁, x₂)) = x₁ := by
  simp [coord₁_def]

@[simp, grind =]
theorem coord₂_intCoordsEquiv_symm {m : ℕ} [NeZero m] (hsf : Squarefree m) (x₁ x₂ : ℤ) :
    coord₂ hsf ((intCoordsEquiv hsf).symm (x₁, x₂)) = x₂ := by
  simp [coord₂_def]

@[simp]
theorem intCoordsEquiv_symm_coords {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (x : 𝓞 (ImagQuadField m)) :
    (intCoordsEquiv hsf).symm (coord₁ hsf x, coord₂ hsf x) = x := by
  rw [← intCoordsEquiv_apply hsf x, Equiv.symm_apply_apply]

theorem eq_of_coord_eq {m : ℕ} [NeZero m] (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (h1 : coord₁ hsf x = coord₁ hsf y) (h2 : coord₂ hsf x = coord₂ hsf y) : x = y := by
  apply (intCoordsEquiv hsf).injective
  simp [intCoordsEquiv_apply, h1, h2]

private lemma intCoordsEquiv_symm_of_mod_four_eq_three {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm4 : m % 4 = 3) (x₁ x₂ : ℤ) :
    (intCoordsEquiv hsf).symm (x₁, x₂) =
      (QuadraticAlgebra.ringOfIntegersEquivHalf (squarefree_neg_natCast hsf) (by omega)).symm
        ⟨x₁, x₂⟩ := by
  simp [intCoordsEquiv, hm4]; rfl

private lemma intCoordsEquiv_symm_of_mod_four_ne_three {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm4 : m % 4 ≠ 3) (x₁ x₂ : ℤ) :
    (intCoordsEquiv hsf).symm (x₁, x₂) =
      (QuadraticAlgebra.ringOfIntegersEquiv (squarefree_neg_natCast hsf) (by omega)).symm
        ⟨x₁, x₂⟩ := by
  simp [intCoordsEquiv, hm4]; rfl

/-- The distinguished complex embedding `ℚ(i√m) →ₐ[ℚ] ℂ` sending `ω` to `i√m`. -/
@[expose] noncomputable def complexEmbed (m : ℕ) : ImagQuadField m →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.complexEmbedding (a := ((-(m : ℤ) : ℤ) : ℚ)) (by simp)

theorem complexEmbed_def (m : ℕ) :
    complexEmbed m =
      QuadraticAlgebra.complexEmbedding (a := ((-(m : ℤ) : ℤ) : ℚ)) (by simp) := rfl

theorem complexEmbed_apply (m : ℕ) (z : ImagQuadField m) :
    complexEmbed m z = (z.re : ℂ) + (z.im : ℂ) * ((Real.sqrt m : ℂ) * Complex.I) := by
  rw [complexEmbed_def, QuadraticAlgebra.complexEmbedding_apply]
  simp

theorem complexEmbed_intCast (m : ℕ) (a : ℤ) :
    complexEmbed m (a : ImagQuadField m) = (a : ℂ) := by
  simp

@[simp]
theorem re_complexEmbed (m : ℕ) (z : ImagQuadField m) :
    (complexEmbed m z).re = z.re := by
  rw [complexEmbed_def, QuadraticAlgebra.re_complexEmbedding]

@[simp]
theorem im_complexEmbed (m : ℕ) (z : ImagQuadField m) :
    (complexEmbed m z).im = z.im * Real.sqrt m := by
  rw [complexEmbed_def, QuadraticAlgebra.im_complexEmbedding]
  simp

/-- Complex embedding formula for `m % 4 = 3`: `ι x = ((2 x₁ + x₂) + x₂ i √m) / 2`. -/
theorem complexEmbed_coe_of_mod_four_eq_three {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm4 : m % 4 = 3) (x : 𝓞 (ImagQuadField m)) :
    complexEmbed m (x : ImagQuadField m) =
      ((2 * coord₁ hsf x + coord₂ hsf x : ℤ) : ℂ) / 2 +
        ((coord₂ hsf x : ℂ) * (Real.sqrt m : ℂ) * Complex.I) / 2 := by
  have hx : x = (intCoordsEquiv hsf).symm (coord₁ hsf x, coord₂ hsf x) :=
    (intCoordsEquiv_symm_coords hsf x).symm
  conv_lhs =>
    rw [hx, intCoordsEquiv_symm_of_mod_four_eq_three hsf hm4, complexEmbed_def,
      QuadraticAlgebra.complexEmbedding_ringOfIntegersEquivHalf_symm]
  simp
  ring

/-- Complex embedding formula for `m % 4 ≠ 3`: `ι x = x₁ + x₂ i √m`. -/
theorem complexEmbed_coe_of_mod_four_ne_three {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm4 : m % 4 ≠ 3) (x : 𝓞 (ImagQuadField m)) :
    complexEmbed m (x : ImagQuadField m) =
      (coord₁ hsf x : ℂ) + (coord₂ hsf x : ℂ) * (Real.sqrt m : ℂ) * Complex.I := by
  have hx : x = (intCoordsEquiv hsf).symm (coord₁ hsf x, coord₂ hsf x) :=
    (intCoordsEquiv_symm_coords hsf x).symm
  conv_lhs =>
    rw [hx, intCoordsEquiv_symm_of_mod_four_ne_three hsf hm4, complexEmbed_def,
      QuadraticAlgebra.complexEmbedding_ringOfIntegersEquiv_symm]
  simp
  ring

/-- Explicit representation in `ImagQuadField m` for `m % 4 = 3`:
`x = x₁ + x₂ * (1 + ω) / 2`. -/
theorem coe_eq_of_mod_four_eq_three {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm4 : m % 4 = 3) (x : 𝓞 (ImagQuadField m)) :
    (x : ImagQuadField m) =
      (coord₁ hsf x : ImagQuadField m) +
        (coord₂ hsf x : ImagQuadField m) * ((1 + QuadraticAlgebra.omega) / 2) := by
  apply (complexEmbed m : ImagQuadField m →+* ℂ).injective
  change complexEmbed m (x : ImagQuadField m) =
    complexEmbed m ((coord₁ hsf x : ImagQuadField m) +
      (coord₂ hsf x : ImagQuadField m) * ((1 + QuadraticAlgebra.omega) / 2))
  rw [complexEmbed_coe_of_mod_four_eq_three hsf hm4 x]
  simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, complexEmbed_intCast]
  rw [complexEmbed_def, QuadraticAlgebra.complexEmbedding_omega]
  simp [mul_assoc]
  ring

/-- Explicit representation in `ImagQuadField m` for `m % 4 ≠ 3`:
`x = x₁ + x₂ * ω`. -/
theorem coe_eq_of_mod_four_ne_three {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm4 : m % 4 ≠ 3) (x : 𝓞 (ImagQuadField m)) :
    (x : ImagQuadField m) =
      (coord₁ hsf x : ImagQuadField m) +
        (coord₂ hsf x : ImagQuadField m) * QuadraticAlgebra.omega := by
  apply (complexEmbed m : ImagQuadField m →+* ℂ).injective
  change complexEmbed m (x : ImagQuadField m) =
    complexEmbed m ((coord₁ hsf x : ImagQuadField m) +
      (coord₂ hsf x : ImagQuadField m) * QuadraticAlgebra.omega)
  rw [complexEmbed_coe_of_mod_four_ne_three hsf hm4 x]
  simp only [map_add, map_mul, complexEmbed_intCast]
  rw [complexEmbed_def, QuadraticAlgebra.complexEmbedding_omega]
  simp [mul_assoc]

/-- Uniform complex embedding formula for `x : 𝓞 (ImagQuadField m)`:
`ι x = ((s x₁ + (s - 1) x₂) / s) + (x₂ * √m / s) * i`. -/
theorem complexEmbed_coe {m : ℕ} [NeZero m] (hsf : Squarefree m) (x : 𝓞 (ImagQuadField m)) :
    complexEmbed m (x : ImagQuadField m) =
      (((sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x : ℤ) : ℂ) /
          (sParam m : ℂ) +
        ((coord₂ hsf x : ℂ) * (Real.sqrt m : ℂ) * Complex.I) / (sParam m : ℂ) := by
  by_cases hm4 : m % 4 = 3
  · rw [complexEmbed_coe_of_mod_four_eq_three hsf hm4 x, sParam_of_mod_four_eq_three hm4]
    norm_num
  · rw [complexEmbed_coe_of_mod_four_ne_three hsf hm4 x, sParam_of_mod_four_ne_three hm4]
    norm_num

/-- Uniform real part of `complexEmbed m x` for `x : 𝓞 (ImagQuadField m)`. -/
theorem re_complexEmbed_coe {m : ℕ} [NeZero m] (hsf : Squarefree m) (x : 𝓞 (ImagQuadField m)) :
    (complexEmbed m (x : ImagQuadField m)).re =
      (((sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x : ℤ) : ℝ) /
        (sParam m : ℝ) := by
  rw [complexEmbed_coe hsf x]
  simp

/-- Uniform imaginary part of `complexEmbed m x` for `x : 𝓞 (ImagQuadField m)`. -/
theorem im_complexEmbed_coe {m : ℕ} [NeZero m] (hsf : Squarefree m) (x : 𝓞 (ImagQuadField m)) :
    (complexEmbed m (x : ImagQuadField m)).im =
      (coord₂ hsf x : ℝ) * Real.sqrt m / (sParam m : ℝ) := by
  rw [complexEmbed_coe hsf x]
  simp [mul_assoc]

/-- If `coord₂ hsf x = 0`, then `x` is the integer `coord₁ hsf x` in `𝓞 (ImagQuadField m)`. -/
theorem eq_intCast_of_coord₂_eq_zero {m : ℕ} [NeZero m] (hsf : Squarefree m)
    {x : 𝓞 (ImagQuadField m)} (hx2 : coord₂ hsf x = 0) :
    x = algebraMap ℤ (𝓞 (ImagQuadField m)) (coord₁ hsf x) := by
  apply RingOfIntegers.coe_injective
  rw [← RingOfIntegers.coe_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply ℤ (𝓞 (ImagQuadField m)) (ImagQuadField m)]
  by_cases hm4 : m % 4 = 3
  · rw [coe_eq_of_mod_four_eq_three hsf hm4 x, hx2]
    simp
  · rw [coe_eq_of_mod_four_ne_three hsf hm4 x, hx2]
    simp only [Int.cast_zero, zero_mul, add_zero]
    rfl

@[simp, grind =]
theorem coord₁_intCast {m : ℕ} [NeZero m] (hsf : Squarefree m) (a : ℤ) :
    coord₁ hsf (a : 𝓞 (ImagQuadField m)) = a := by
  have him := im_complexEmbed_coe hsf (a : 𝓞 (ImagQuadField m))
  have hre := re_complexEmbed_coe hsf (a : 𝓞 (ImagQuadField m))
  have hcoe : ((a : 𝓞 (ImagQuadField m)) : ImagQuadField m) = (a : ImagQuadField m) := by
    simp
  rw [hcoe, complexEmbed_intCast, Complex.intCast_im] at him
  rw [hcoe, complexEmbed_intCast, Complex.intCast_re] at hre
  have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hs_pos : (0 : ℝ) < sParam m := Nat.cast_pos.mpr (sParam_pos m)
  have ha2 : coord₂ hsf (a : 𝓞 (ImagQuadField m)) = 0 := by
    have hmul : (coord₂ hsf (a : 𝓞 (ImagQuadField m)) : ℝ) * Real.sqrt m = 0 := by
      have h0 : (0 : ℝ) * (sParam m : ℝ) =
          (coord₂ hsf (a : 𝓞 (ImagQuadField m)) : ℝ) * Real.sqrt m :=
        (eq_div_iff hs_pos.ne').mp him
      linarith
    exact_mod_cast (mul_eq_zero.mp hmul).resolve_right hm_pos.ne'
  rw [ha2] at hre
  push_cast at hre
  have hmul : (sParam m : ℝ) * (coord₁ hsf (a : 𝓞 (ImagQuadField m)) : ℝ) =
      (sParam m : ℝ) * (a : ℝ) := by
    have h' := (eq_div_iff hs_pos.ne').mp hre
    linarith
  exact_mod_cast mul_left_cancel₀ hs_pos.ne' hmul

@[simp, grind =]
theorem coord₂_intCast {m : ℕ} [NeZero m] (hsf : Squarefree m) (a : ℤ) :
    coord₂ hsf (a : 𝓞 (ImagQuadField m)) = 0 := by
  have him := im_complexEmbed_coe hsf (a : 𝓞 (ImagQuadField m))
  have hcoe : ((a : 𝓞 (ImagQuadField m)) : ImagQuadField m) = (a : ImagQuadField m) := by
    simp
  rw [hcoe, complexEmbed_intCast, Complex.intCast_im] at him
  have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hs_pos : (0 : ℝ) < sParam m := Nat.cast_pos.mpr (sParam_pos m)
  have hmul : (coord₂ hsf (a : 𝓞 (ImagQuadField m)) : ℝ) * Real.sqrt m = 0 := by
    have h0 : (0 : ℝ) * (sParam m : ℝ) =
        (coord₂ hsf (a : 𝓞 (ImagQuadField m)) : ℝ) * Real.sqrt m :=
      (eq_div_iff hs_pos.ne').mp him
    linarith
  exact_mod_cast (mul_eq_zero.mp hmul).resolve_right hm_pos.ne'

@[simp, grind =]
theorem coord₁_zero {m : ℕ} [NeZero m] (hsf : Squarefree m) :
    coord₁ hsf (0 : 𝓞 (ImagQuadField m)) = 0 := by
  simpa using coord₁_intCast hsf 0

@[simp, grind =]
theorem coord₂_zero {m : ℕ} [NeZero m] (hsf : Squarefree m) :
    coord₂ hsf (0 : 𝓞 (ImagQuadField m)) = 0 := by
  simpa using coord₂_intCast hsf 0

@[simp, grind =]
theorem coord₁_one {m : ℕ} [NeZero m] (hsf : Squarefree m) :
    coord₁ hsf (1 : 𝓞 (ImagQuadField m)) = 1 := by
  simpa using coord₁_intCast hsf 1

@[simp, grind =]
theorem coord₂_one {m : ℕ} [NeZero m] (hsf : Squarefree m) :
    coord₂ hsf (1 : 𝓞 (ImagQuadField m)) = 0 := by
  simpa using coord₂_intCast hsf 1

/-- Every complex embedding `φ : ImagQuadField m →+* ℂ` is either `complexEmbed m` or its
complex conjugate. -/
theorem ringHom_eq_or_eq_conjugate {m : ℕ} [NeZero m] (φ : ImagQuadField m →+* ℂ) :
    φ = (complexEmbed m : ImagQuadField m →+* ℂ) ∨
      φ = ComplexEmbedding.conjugate (complexEmbed m : ImagQuadField m →+* ℂ) := by
  rw [complexEmbed_def]
  exact QuadraticAlgebra.ringHom_eq_or_eq_conjugate (a := ((-(m : ℤ) : ℤ) : ℚ)) (by simp) φ

/-- For any element `x : ImagQuadField m`, `‖φ x‖` is independent of the choice of complex
embedding `φ : ImagQuadField m →+* ℂ`. -/
theorem norm_ringHom_eq {m : ℕ} [NeZero m] (φ : ImagQuadField m →+* ℂ) (x : ImagQuadField m) :
    ‖φ x‖ = ‖complexEmbed m x‖ := by
  rcases ringHom_eq_or_eq_conjugate φ with rfl | rfl
  · rfl
  · rw [ComplexEmbedding.conjugate_coe_eq]
    simp only [Complex.norm_conj]
    rfl

/-- For any integral binary form `F`, the absolute value `‖F(φ x, φ y)‖` is independent of the
choice of complex embedding `φ : ImagQuadField m →+* ℂ`. -/
theorem norm_aeval_ringHom_eq {m : ℕ} [NeZero m] (F : MvPolynomial (Fin 2) ℤ)
    (φ : ImagQuadField m →+* ℂ) (x y : ImagQuadField m) :
    ‖MvPolynomial.aeval ![φ x, φ y] F‖ =
      ‖MvPolynomial.aeval ![complexEmbed m x, complexEmbed m y] F‖ := by
  rcases ringHom_eq_or_eq_conjugate φ with rfl | rfl
  · rfl
  · have hconj : MvPolynomial.aeval ![ComplexEmbedding.conjugate (complexEmbed m : _ →+* ℂ) x,
        ComplexEmbedding.conjugate (complexEmbed m : _ →+* ℂ) y] F =
        conj (MvPolynomial.aeval ![complexEmbed m x, complexEmbed m y] F) := by
      have hmap : MvPolynomial.aeval ![conj (complexEmbed m x), conj (complexEmbed m y)] F =
          (starRingEnd ℂ) (MvPolynomial.aeval ![complexEmbed m x, complexEmbed m y] F) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
        have hcomp : (starRingEnd ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ :=
          RingHom.ext_int _ _
        rw [hcomp]
        congr 1
        funext i
        fin_cases i <;> rfl
      simpa [ComplexEmbedding.conjugate_coe_eq] using hmap
    rw [hconj, Complex.norm_conj]

end ImagQuadField

/-! ### 3. Constants `A, B, C, G` -/

section Constants

/-- Minimum separation `A = min_{i ≠ j} |α i - α j|` between distinct roots. -/
@[expose] noncomputable def rootMinSep {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |α i - α j|}

/-- Minimum product separation `B = min_i ∏_{j ≠ i} |α j - α i|`. -/
@[expose] noncomputable def rootMinProdSep {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  sInf (Set.range fun i : Fin n ↦ ∏ j ∈ Finset.univ.erase i, |α j - α i|)

/-- Constant `C = K / ((1 - ε) ^ (n - 1) * B)`. -/
@[expose] noncomputable def constC {n : ℕ} (α : Fin n → ℝ) (ε K : ℝ) : ℝ :=
  K / ((1 - ε) ^ (n - 1) * rootMinProdSep α)

/-- Constant `G = K ^ (1 / n) / (ε * A)`. -/
@[expose] noncomputable def constG {n : ℕ} (α : Fin n → ℝ) (ε K : ℝ) : ℝ :=
  K ^ ((1 : ℝ) / n) / (ε * rootMinSep α)

theorem rootMinSep_def {n : ℕ} (α : Fin n → ℝ) :
    rootMinSep α = sInf {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |α i - α j|} := rfl

theorem rootMinProdSep_def {n : ℕ} (α : Fin n → ℝ) :
    rootMinProdSep α =
      sInf (Set.range fun i : Fin n ↦ ∏ j ∈ Finset.univ.erase i, |α j - α i|) := rfl

theorem constC_def {n : ℕ} (α : Fin n → ℝ) (ε K : ℝ) :
    constC α ε K = K / ((1 - ε) ^ (n - 1) * rootMinProdSep α) := rfl

theorem constG_def {n : ℕ} (α : Fin n → ℝ) (ε K : ℝ) :
    constG α ε K = K ^ ((1 : ℝ) / n) / (ε * rootMinSep α) := rfl

private lemma rootMinSep_bddBelow {n : ℕ} (α : Fin n → ℝ) :
    BddBelow {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |α i - α j|} :=
  ⟨0, by rintro r ⟨i, j, -, rfl⟩; exact abs_nonneg _⟩

theorem rootMinSep_le {n : ℕ} (α : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    rootMinSep α ≤ |α i - α j| :=
  csInf_le (rootMinSep_bddBelow α) ⟨i, j, hij, rfl⟩

theorem rootMinSep_pos {n : ℕ} (hn : 2 ≤ n) {α : Fin n → ℝ} (hinj : Function.Injective α) :
    0 < rootMinSep α := by
  classical
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    norm_num at this
  have hp_ne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩⟩
  let vals : Finset ℝ := pairs.image fun p ↦ |α p.1 - α p.2|
  have hv_ne : vals.Nonempty := hp_ne.image _
  have hset : {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |α i - α j|} = (vals : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, vals, Finset.mem_image, pairs,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨i, j, hij, rfl⟩; exact ⟨i, j, hij, rfl⟩
    · rintro ⟨i, j, hij, rfl⟩; exact ⟨i, j, hij, rfl⟩
  rw [rootMinSep_def, hset]
  obtain ⟨m, hm, hmin⟩ := vals.exists_min_image id hv_ne
  have hm_eq : sInf (vals : Set ℝ) = m :=
    le_antisymm (csInf_le vals.bddBelow hm) (le_csInf hv_ne fun y hy ↦ hmin y hy)
  rw [hm_eq]
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
  have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  exact abs_pos.mpr (sub_ne_zero.mpr (hinj.ne hij))

theorem rootMinSep_nonneg {n : ℕ} (α : Fin n → ℝ) : 0 ≤ rootMinSep α := by
  by_cases hne : ({r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |α i - α j|}).Nonempty
  · exact le_csInf hne (by rintro r ⟨i, j, -, rfl⟩; exact abs_nonneg _)
  · rw [rootMinSep_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma rootMinProdSep_bddBelow {n : ℕ} (α : Fin n → ℝ) :
    BddBelow (Set.range fun i : Fin n ↦ ∏ j ∈ Finset.univ.erase i, |α j - α i|) :=
  ⟨0, by rintro r ⟨i, rfl⟩; exact Finset.prod_nonneg fun j _ ↦ abs_nonneg _⟩

theorem rootMinProdSep_le {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    rootMinProdSep α ≤ ∏ j ∈ Finset.univ.erase i, |α j - α i| :=
  csInf_le (rootMinProdSep_bddBelow α) ⟨i, rfl⟩

theorem rootMinProdSep_pos {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℝ} (hinj : Function.Injective α) :
    0 < rootMinProdSep α := by
  classical
  let vals : Finset ℝ := Finset.univ.image fun i : Fin n ↦ ∏ j ∈ Finset.univ.erase i, |α j - α i|
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hv_ne : vals.Nonempty := hne.image _
  have hset : (Set.range fun i : Fin n ↦ ∏ j ∈ Finset.univ.erase i, |α j - α i|) =
      (vals : Set ℝ) := by
    ext r
    simp [vals]
  rw [rootMinProdSep_def, hset]
  obtain ⟨m, hm, hmin⟩ := vals.exists_min_image id hv_ne
  have hm_eq : sInf (vals : Set ℝ) = m :=
    le_antisymm (csInf_le vals.bddBelow hm) (le_csInf hv_ne fun y hy ↦ hmin y hy)
  rw [hm_eq]
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
  refine Finset.prod_pos fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  exact abs_pos.mpr (sub_ne_zero.mpr (hinj.ne hji))

theorem rootMinProdSep_nonneg {n : ℕ} (α : Fin n → ℝ) : 0 ≤ rootMinProdSep α := by
  by_cases hne : (Set.range fun i : Fin n ↦ ∏ j ∈ Finset.univ.erase i, |α j - α i|).Nonempty
  · exact le_csInf hne (by rintro r ⟨i, rfl⟩; exact Finset.prod_nonneg fun j _ ↦ abs_nonneg _)
  · rw [rootMinProdSep_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem constC_pos {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℝ} (hinj : Function.Injective α)
    {ε K : ℝ} (hε1 : ε < 1) (hK : 0 < K) : 0 < constC α ε K := by
  rw [constC_def]
  exact div_pos hK (mul_pos (pow_pos (sub_pos.mpr hε1) _) (rootMinProdSep_pos hn hinj))

theorem constC_nonneg {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℝ} (hinj : Function.Injective α)
    {ε K : ℝ} (hε1 : ε < 1) (hK : 0 ≤ K) : 0 ≤ constC α ε K := by
  rw [constC_def]
  exact div_nonneg hK (mul_pos (pow_pos (sub_pos.mpr hε1) _) (rootMinProdSep_pos hn hinj)).le

theorem constG_pos {n : ℕ} (hn : 2 ≤ n) {α : Fin n → ℝ} (hinj : Function.Injective α)
    {ε K : ℝ} (hε0 : 0 < ε) (hK : 0 < K) : 0 < constG α ε K := by
  rw [constG_def]
  exact div_pos (Real.rpow_pos_of_pos hK _) (mul_pos hε0 (rootMinSep_pos hn hinj))

theorem constG_nonneg {n : ℕ} (hn : 2 ≤ n) {α : Fin n → ℝ} (hinj : Function.Injective α)
    {ε K : ℝ} (hε0 : 0 < ε) (hK : 0 ≤ K) : 0 ≤ constG α ε K := by
  rw [constG_def]
  exact div_nonneg (Real.rpow_nonneg hK _) (mul_pos hε0 (rootMinSep_pos hn hinj)).le

/-- Exact evaluation of `rootMinSep` on `![-1, 0, 1]`: `rootMinSep ![-1, 0, 1] = 1`. -/
theorem rootMinSep_neg_one_zero_one : rootMinSep ![-1, 0, 1] = 1 := by
  apply le_antisymm
  · exact (rootMinSep_le ![-1, 0, 1] (by decide : (0 : Fin 3) ≠ 1)).trans_eq (by norm_num)
  · apply le_csInf
    · exact ⟨1, 0, 1, by decide, by norm_num⟩
    · rintro r ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Exact evaluation of `rootMinProdSep` on `![-1, 0, 1]`: `rootMinProdSep ![-1, 0, 1] = 1`. -/
theorem rootMinProdSep_neg_one_zero_one : rootMinProdSep ![-1, 0, 1] = 1 := by
  apply le_antisymm
  · refine (rootMinProdSep_le ![-1, 0, 1] 1).trans_eq ?_
    have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    rw [h1, Finset.prod_pair (by decide)]
    norm_num
  · apply le_csInf
    · exact ⟨_, 1, rfl⟩
    · rintro r ⟨i, rfl⟩
      fin_cases i
      · have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
        dsimp only
        rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, h0, Finset.prod_pair (by decide)]
        norm_num
      · have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
        dsimp only
        rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, h1, Finset.prod_pair (by decide)]
        norm_num
      · have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
        dsimp only
        rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, h2, Finset.prod_pair (by decide)]
        norm_num

end Constants

end Papers.arxiv_2102_12883
