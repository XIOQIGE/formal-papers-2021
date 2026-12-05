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

public import Papers.arxiv_2102_12883.Theorem1
public import Papers.arxiv_2102_12883.IrreducibleForm

import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Practical Reduction Algorithm (Cases A and B) and Solution Reconstruction

Formalization of the practical reduction algorithm in Section 2 (lines 250–283) of
Gaál–Jadrijević–Remete, *Totally real Thue inequalities over imaginary quadratic fields: an
improvement* (`arXiv:2102.12883v1`):

* **Case A / Case B reduction**: `algorithm_reduction_cases` (uniform in `sParam m`),
  `algorithm_reduction_cases_of_mod_four_eq_three` (`m ≡ 3 (mod 4)`, `s = 2`), and
  `algorithm_reduction_cases_of_mod_four_ne_three` (`m ≡ 1, 2 (mod 4)`, `s = 1`).
* **Irreducible Case A simplification**: `algorithm_caseA_of_irreducible`, reducing
  `F(x₂, y₂) = 0` to `x₂ = y₂ = 0` and `|F(x₁, y₁)| ≤ K`.
* **Coordinate reconstruction and solution test equivalence**: `algorithm_reconstruct_iff`,
  `algorithm_reconstruct_iff_of_mod_four_eq_three`, and
  `algorithm_reconstruct_iff_of_mod_four_ne_three`.
* **Full bidirectional solution characterization**: `mem_solutionSet_iff_algorithm`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to Section 2 (Cases A and B, lines 250–283) of
`main.tex` (`arXiv:2102.12883v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_12883

open Polynomial NumberField Complex

/-- Section 2 reduction algorithm (uniform `sParam m` version): every solution `(x, y)` of
`|F(x, y)| ≤ K` satisfies `|k₁| ≤ s^n K / (√m)^n` for `k₁ = F(x₂, y₂)` and splits into
Case A (`k₁ = 0` and `|k₂| ≤ s^n K`) or Case B (`k₁ ≠ 0` and `|k₁ k₂| ≤ s^(2n) K^2 / (2^n (√m)^n)`),
where `a = s x₁ + (s - 1) x₂`, `b = s y₁ + (s - 1) y₂`, and `k₂ = F(a, b)`. -/
theorem algorithm_reduction_cases {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K) :
    let x₁ := coord₁ hsf x
    let x₂ := coord₂ hsf x
    let y₁ := coord₁ hsf y
    let y₂ := coord₂ hsf y
    let s : ℤ := sParam m
    let a := s * x₁ + (s - 1) * x₂
    let b := s * y₁ + (s - 1) * y₂
    let k₁ := MvPolynomial.eval ![x₂, y₂] F
    let k₂ := MvPolynomial.eval ![a, b] F
    |(k₁ : ℝ)| ≤ (sParam m : ℝ) ^ n * K / (Real.sqrt m) ^ n ∧
      ((k₁ = 0 ∧ |(k₂ : ℝ)| ≤ (sParam m : ℝ) ^ n * K ∧
          s * x₁ = a - (s - 1) * x₂ ∧ s * y₁ = b - (s - 1) * y₂) ∨
        (k₁ ≠ 0 ∧ |(k₁ * k₂ : ℝ)| ≤
            (sParam m : ℝ) ^ (2 * n) * K ^ 2 / ((2 : ℝ) ^ n * (Real.sqrt m) ^ n) ∧
          s * x₁ = a - (s - 1) * x₂ ∧ s * y₁ = b - (s - 1) * y₂)) := by
  have h1 := abs_eval_re_le hF hmonic hinj hroots hsf hsol
  have h2 := abs_eval_im_le hF hmonic hinj hroots hsf hsol
  have h12 := abs_eval_re_mul_abs_eval_im_le hF hmonic hinj hroots hsf hsol
  refine ⟨h2, ?_⟩
  by_cases hk1 : MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F = 0
  · exact Or.inl ⟨hk1, h1, by ring, by ring⟩
  · refine Or.inr ⟨hk1, ?_, by ring, by ring⟩
    rw [abs_mul, mul_comm (|(MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℝ)|)]
    exact h12

/-- Section 2 reduction algorithm specialized to `m ≡ 3 (mod 4)` (`s = 2`), where
`a = 2 x₁ + x₂`, `b = 2 y₁ + y₂`, `|k₁| ≤ 2^n K / (√m)^n`, Case A gives `|k₂| ≤ 2^n K`, and
Case B gives `|k₁ k₂| ≤ 2^n K^2 / (√m)^n`. -/
theorem algorithm_reduction_cases_of_mod_four_eq_three {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m) (hm4 : m % 4 = 3)
    {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K) :
    let x₁ := coord₁ hsf x
    let x₂ := coord₂ hsf x
    let y₁ := coord₁ hsf y
    let y₂ := coord₂ hsf y
    let a := 2 * x₁ + x₂
    let b := 2 * y₁ + y₂
    let k₁ := MvPolynomial.eval ![x₂, y₂] F
    let k₂ := MvPolynomial.eval ![a, b] F
    |(k₁ : ℝ)| ≤ (2 : ℝ) ^ n * K / (Real.sqrt m) ^ n ∧
      ((k₁ = 0 ∧ |(k₂ : ℝ)| ≤ (2 : ℝ) ^ n * K ∧ 2 * x₁ = a - x₂ ∧ 2 * y₁ = b - y₂) ∨
        (k₁ ≠ 0 ∧ |(k₁ * k₂ : ℝ)| ≤ (2 : ℝ) ^ n * K ^ 2 / (Real.sqrt m) ^ n ∧
          2 * x₁ = a - x₂ ∧ 2 * y₁ = b - y₂)) := by
  have h := algorithm_reduction_cases hF hmonic hinj hroots hsf hsol
  rw [sParam_of_mod_four_eq_three hm4] at h
  have h2pow : (2 : ℝ) ^ (2 * n) * K ^ 2 / ((2 : ℝ) ^ n * (Real.sqrt m) ^ n) =
      (2 : ℝ) ^ n * K ^ 2 / (Real.sqrt m) ^ n := by
    rw [two_mul, pow_add]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  dsimp only
  norm_num at h ⊢
  rw [h2pow] at h
  exact h

/-- Section 2 reduction algorithm specialized to `m ≡ 1, 2 (mod 4)` (`s = 1`), where `a = x₁`,
`b = y₁`, `|k₁| ≤ K / (√m)^n`, Case A gives `k₁ = 0 ∧ |k₂| ≤ K`, and Case B gives
`k₁ ≠ 0 ∧ |k₁ k₂| ≤ K^2 / (2^n (√m)^n)`. -/
theorem algorithm_reduction_cases_of_mod_four_ne_three {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m) (hm4 : m % 4 ≠ 3)
    {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K) :
    let x₁ := coord₁ hsf x
    let x₂ := coord₂ hsf x
    let y₁ := coord₁ hsf y
    let y₂ := coord₂ hsf y
    let a := x₁
    let b := y₁
    let k₁ := MvPolynomial.eval ![x₂, y₂] F
    let k₂ := MvPolynomial.eval ![a, b] F
    |(k₁ : ℝ)| ≤ K / (Real.sqrt m) ^ n ∧
      ((k₁ = 0 ∧ |(k₂ : ℝ)| ≤ K) ∨
        (k₁ ≠ 0 ∧ |(k₁ * k₂ : ℝ)| ≤ K ^ 2 / ((2 : ℝ) ^ n * (Real.sqrt m) ^ n))) := by
  have h := algorithm_reduction_cases hF hmonic hinj hroots hsf hsol
  rw [sParam_of_mod_four_ne_three hm4] at h
  dsimp only at h ⊢
  norm_num at h ⊢
  exact h

/-- Irreducible simplification in Case A of Section 2: if `F(x₂, y₂) = 0` and `F(X, 1)` is
`ℚ`-irreducible (`2 ≤ n`), then `x₂ = y₂ = 0` and `|F(x₁, y₁)| ≤ K`. -/
theorem algorithm_caseA_of_irreducible {n : ℕ} (hn : 2 ≤ n) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (hirr : Irreducible
      ((MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℚ)))
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K)
    (hk1 : MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F = 0) :
    coord₂ hsf x = 0 ∧ coord₂ hsf y = 0 ∧
      |((MvPolynomial.eval ![coord₁ hsf x, coord₁ hsf y] F : ℤ) : ℝ)| ≤ K := by
  obtain ⟨hx2, hy2⟩ :=
    (eval_eq_zero_iff_of_roots_of_irreducible hn hF hmonic hinj hroots hirr
      (coord₂ hsf x) (coord₂ hsf y)).mp hk1
  have hre := abs_eval_re_le hF hmonic hinj hroots hsf hsol
  rw [hx2, hy2] at hre
  have hsmul : ![(sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * 0,
      (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * 0] =
      (sParam m : ℤ) • ![coord₁ hsf x, coord₁ hsf y] := by
    ext i; fin_cases i <;> simp
  rw [hsmul, hF.eval_smul, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)] at hre
  have hs_pos : (0 : ℝ) < (sParam m : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (sParam_pos m)) n
  refine ⟨hx2, hy2, ?_⟩
  nlinarith

/-- Soundness of reconstructing `(x, y) ∈ 𝓞(ℚ(i√m))²` from `(a, b, x₂, y₂)` with
`s ∣ (a - (s - 1) x₂)` and `s ∣ (b - (s - 1) y₂)`: the reconstructed algebraic integers recover
exact coordinates and solve `‖F(ι x, ι y)‖ ≤ K` iff their complex evaluations satisfy the bound. -/
theorem algorithm_reconstruct_iff (F : MvPolynomial (Fin 2) ℤ) (K : ℝ) {m : ℕ} [NeZero m]
    (hsf : Squarefree m) {a b x₂ y₂ : ℤ}
    (ha : (sParam m : ℤ) ∣ (a - ((sParam m : ℤ) - 1) * x₂))
    (hb : (sParam m : ℤ) ∣ (b - ((sParam m : ℤ) - 1) * y₂)) :
    let x₁ := (a - ((sParam m : ℤ) - 1) * x₂) / (sParam m : ℤ)
    let y₁ := (b - ((sParam m : ℤ) - 1) * y₂) / (sParam m : ℤ)
    let x := (intCoordsEquiv hsf).symm (x₁, x₂)
    let y := (intCoordsEquiv hsf).symm (y₁, y₂)
    coord₁ hsf x = x₁ ∧ coord₂ hsf x = x₂ ∧ coord₁ hsf y = y₁ ∧ coord₂ hsf y = y₂ ∧
      (sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x = a ∧
      (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y = b ∧
      (‖MvPolynomial.aeval
          ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K ↔
        ‖MvPolynomial.aeval
          ![((a : ℂ) + (x₂ : ℂ) * (Real.sqrt m : ℂ) * Complex.I) / (sParam m : ℂ),
            ((b : ℂ) + (y₂ : ℂ) * (Real.sqrt m : ℂ) * Complex.I) / (sParam m : ℂ)] F‖ ≤ K) := by
  intro x₁ y₁ x y
  have hx1 : coord₁ hsf x = x₁ := coord₁_intCoordsEquiv_symm hsf x₁ x₂
  have hx2 : coord₂ hsf x = x₂ := coord₂_intCoordsEquiv_symm hsf x₁ x₂
  have hy1 : coord₁ hsf y = y₁ := coord₁_intCoordsEquiv_symm hsf y₁ y₂
  have hy2 : coord₂ hsf y = y₂ := coord₂_intCoordsEquiv_symm hsf y₁ y₂
  have hax : (sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x = a := by
    rw [hx1, hx2, Int.mul_ediv_cancel' ha]
    ring
  have hby : (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y = b := by
    rw [hy1, hy2, Int.mul_ediv_cancel' hb]
    ring
  have hιx : complexEmbed m (x : ImagQuadField m) =
      ((a : ℂ) + (x₂ : ℂ) * (Real.sqrt m : ℂ) * Complex.I) / (sParam m : ℂ) := by
    rw [complexEmbed_coe hsf x, hax, hx2]
    ring
  have hιy : complexEmbed m (y : ImagQuadField m) =
      ((b : ℂ) + (y₂ : ℂ) * (Real.sqrt m : ℂ) * Complex.I) / (sParam m : ℂ) := by
    rw [complexEmbed_coe hsf y, hby, hy2]
    ring
  refine ⟨hx1, hx2, hy1, hy2, hax, hby, ?_⟩
  rw [hιx, hιy]

/-- Reconstruction soundness specialized to `m ≡ 3 (mod 4)` (`s = 2`, `x₁ = (a - x₂) / 2`,
`y₁ = (b - y₂) / 2`). -/
theorem algorithm_reconstruct_iff_of_mod_four_eq_three (F : MvPolynomial (Fin 2) ℤ) (K : ℝ)
    {m : ℕ} [NeZero m] (hsf : Squarefree m) (hm4 : m % 4 = 3) {a b x₂ y₂ : ℤ}
    (ha : 2 ∣ (a - x₂)) (hb : 2 ∣ (b - y₂)) :
    let x₁ := (a - x₂) / 2
    let y₁ := (b - y₂) / 2
    let x := (intCoordsEquiv hsf).symm (x₁, x₂)
    let y := (intCoordsEquiv hsf).symm (y₁, y₂)
    coord₁ hsf x = x₁ ∧ coord₂ hsf x = x₂ ∧ coord₁ hsf y = y₁ ∧ coord₂ hsf y = y₂ ∧
      2 * coord₁ hsf x + coord₂ hsf x = a ∧ 2 * coord₁ hsf y + coord₂ hsf y = b ∧
      (‖MvPolynomial.aeval
          ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K ↔
        ‖MvPolynomial.aeval
          ![((a : ℂ) + (x₂ : ℂ) * (Real.sqrt m : ℂ) * Complex.I) / 2,
            ((b : ℂ) + (y₂ : ℂ) * (Real.sqrt m : ℂ) * Complex.I) / 2] F‖ ≤ K) := by
  have hs := sParam_of_mod_four_eq_three hm4
  have ha' : (sParam m : ℤ) ∣ (a - ((sParam m : ℤ) - 1) * x₂) := by
    simpa [hs] using ha
  have hb' : (sParam m : ℤ) ∣ (b - ((sParam m : ℤ) - 1) * y₂) := by
    simpa [hs] using hb
  have h := algorithm_reconstruct_iff F K hsf ha' hb'
  simpa [hs] using h

/-- Reconstruction soundness specialized to `m ≡ 1, 2 (mod 4)` (`s = 1`, `x₁ = a`, `y₁ = b`). -/
theorem algorithm_reconstruct_iff_of_mod_four_ne_three (F : MvPolynomial (Fin 2) ℤ) (K : ℝ)
    {m : ℕ} [NeZero m] (hsf : Squarefree m) (hm4 : m % 4 ≠ 3) (a b x₂ y₂ : ℤ) :
    let x := (intCoordsEquiv hsf).symm (a, x₂)
    let y := (intCoordsEquiv hsf).symm (b, y₂)
    coord₁ hsf x = a ∧ coord₂ hsf x = x₂ ∧ coord₁ hsf y = b ∧ coord₂ hsf y = y₂ ∧
      (‖MvPolynomial.aeval
          ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K ↔
        ‖MvPolynomial.aeval
          ![(a : ℂ) + (x₂ : ℂ) * (Real.sqrt m : ℂ) * Complex.I,
            (b : ℂ) + (y₂ : ℂ) * (Real.sqrt m : ℂ) * Complex.I] F‖ ≤ K) := by
  have hs := sParam_of_mod_four_ne_three hm4
  have ha' : (sParam m : ℤ) ∣ (a - ((sParam m : ℤ) - 1) * x₂) := by simp [hs]
  have hb' : (sParam m : ℤ) ∣ (b - ((sParam m : ℤ) - 1) * y₂) := by simp [hs]
  have h := algorithm_reconstruct_iff F K hsf ha' hb'
  simp only [hs, Nat.cast_one, sub_self, zero_mul, sub_zero, Int.ediv_one, div_one] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Full bidirectional characterization of solutions `(x, y) ∈ 𝓞(ℚ(i√m))²` of `‖F(ι x, ι y)‖ ≤ K`
via Section 2's Case A / Case B reduction and coordinate reconstruction. -/
theorem mem_solutionSet_iff_algorithm {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (K : ℝ) {m : ℕ} [NeZero m] (hsf : Squarefree m) (x y : 𝓞 (ImagQuadField m)) :
    ‖MvPolynomial.aeval
        ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K ↔
      ∃ k₁ k₂ x₂ y₂ a b : ℤ,
        MvPolynomial.eval ![x₂, y₂] F = k₁ ∧
        MvPolynomial.eval ![a, b] F = k₂ ∧
        |(k₁ : ℝ)| ≤ (sParam m : ℝ) ^ n * K / (Real.sqrt m) ^ n ∧
        ((k₁ = 0 ∧ |(k₂ : ℝ)| ≤ (sParam m : ℝ) ^ n * K) ∨
          (k₁ ≠ 0 ∧ |(k₁ * k₂ : ℝ)| ≤
            (sParam m : ℝ) ^ (2 * n) * K ^ 2 / ((2 : ℝ) ^ n * (Real.sqrt m) ^ n))) ∧
        (sParam m : ℤ) ∣ (a - ((sParam m : ℤ) - 1) * x₂) ∧
        (sParam m : ℤ) ∣ (b - ((sParam m : ℤ) - 1) * y₂) ∧
        x = (intCoordsEquiv hsf).symm
          ((a - ((sParam m : ℤ) - 1) * x₂) / (sParam m : ℤ), x₂) ∧
        y = (intCoordsEquiv hsf).symm
          ((b - ((sParam m : ℤ) - 1) * y₂) / (sParam m : ℤ), y₂) ∧
        ‖MvPolynomial.aeval
          ![((a : ℂ) + (x₂ : ℂ) * (Real.sqrt m : ℂ) * Complex.I) / (sParam m : ℂ),
            ((b : ℂ) + (y₂ : ℂ) * (Real.sqrt m : ℂ) * Complex.I) / (sParam m : ℂ)] F‖ ≤ K := by
  constructor
  · intro hsol
    set s : ℤ := (sParam m : ℤ)
    set x₁ := coord₁ hsf x
    set x₂ := coord₂ hsf x
    set y₁ := coord₁ hsf y
    set y₂ := coord₂ hsf y
    set a := s * x₁ + (s - 1) * x₂
    set b := s * y₁ + (s - 1) * y₂
    set k₁ := MvPolynomial.eval ![x₂, y₂] F
    set k₂ := MvPolynomial.eval ![a, b] F
    have hred := algorithm_reduction_cases hF hmonic hinj hroots hsf hsol
    have hs_ne : s ≠ 0 := Nat.cast_ne_zero.mpr (sParam_ne_zero m)
    have ha_sub : a - (s - 1) * x₂ = s * x₁ := by simp only [a]; ring
    have hb_sub : b - (s - 1) * y₂ = s * y₁ := by simp only [b]; ring
    have ha : s ∣ (a - (s - 1) * x₂) := ⟨x₁, ha_sub⟩
    have hb : s ∣ (b - (s - 1) * y₂) := ⟨y₁, hb_sub⟩
    have hx_div : (a - (s - 1) * x₂) / s = x₁ := by
      rw [ha_sub]
      exact Int.mul_ediv_cancel_left x₁ hs_ne
    have hy_div : (b - (s - 1) * y₂) / s = y₁ := by
      rw [hb_sub]
      exact Int.mul_ediv_cancel_left y₁ hs_ne
    have hx_eq : x = (intCoordsEquiv hsf).symm ((a - (s - 1) * x₂) / s, x₂) := by
      rw [hx_div]
      exact (intCoordsEquiv_symm_coords hsf x).symm
    have hy_eq : y = (intCoordsEquiv hsf).symm ((b - (s - 1) * y₂) / s, y₂) := by
      rw [hy_div]
      exact (intCoordsEquiv_symm_coords hsf y).symm
    have htest := ((algorithm_reconstruct_iff F K hsf ha hb).2.2.2.2.2.2).mp
      (by simpa only [hx_eq, hy_eq] using hsol)
    refine ⟨k₁, k₂, x₂, y₂, a, b, rfl, rfl, hred.1, ?_, ha, hb, hx_eq, hy_eq, htest⟩
    rcases hred.2 with ⟨hA1, hA2, -, -⟩ | ⟨hB1, hB2, -, -⟩
    · exact Or.inl ⟨hA1, hA2⟩
    · exact Or.inr ⟨hB1, hB2⟩
  · rintro ⟨k₁, k₂, x₂, y₂, a, b, -, -, -, -, ha, hb, hx_eq, hy_eq, htest⟩
    have hrec := ((algorithm_reconstruct_iff F K hsf ha hb).2.2.2.2.2.2).mpr htest
    simpa only [← hx_eq, ← hy_eq] using hrec

end Papers.arxiv_2102_12883
