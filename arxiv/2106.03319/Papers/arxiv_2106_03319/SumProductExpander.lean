module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van The, Le Anh Vinh, "A point-plane
   incidence theorem in matrix rings", arXiv:2106.03319, https://arxiv.org/abs/2106.03319.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2106_03319.RankSpectralBound

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Expansion of the Sum-Product Digraph

Formalization of the sharp finite-field Fourier / Plancherel spectral expansion bound for the
sum-product digraph `sumProductDigraph d n F` in Section 3 (``) of
`arXiv:2106.03319` ("A point-plane incidence theorem in matrix rings" by Nguyen Van The and Le Anh
Vinh) under standard Lean axioms, complementing the direct `A_G * A_Gᵀ` rank-decomposition bound
in `Papers.arxiv_2106_03319.RankSpectralBound`.

Using canonical additive trace characters `traceChar`, `matChar`, and `vertexChar` on
`SumProductVertex d n F`, character orthogonality and Plancherel yield the sharp
`(q ^ (d * n ^ 2), q ^ (d * n ^ 2 - d * n / 2))`-spectral expansion bound (`C = 1`), from which
the `(q ^ (d * n ^ 2), q ^ (d * n ^ 2 - (d - 1) * n / 2 - 1 / 2))` expansion bound, the
eigenvalue bounds on eigenvectors with `lam ≠ q ^ (d * n ^ 2)` (both sharp and Proposition 2.3),
and the multiplicity-one characterization of the degree eigenspace follow directly.

## Main declarations

- `Papers.arxiv_2106_03319.traceChar`, `Papers.arxiv_2106_03319.matChar`,
  `Papers.arxiv_2106_03319.vertexChar`
- `Papers.arxiv_2106_03319.sum_matChar_left`, `Papers.arxiv_2106_03319.sum_vertexChar_left`,
  `Papers.arxiv_2106_03319.sum_norm_sq_sum_mul_star_vertexChar`
- `Papers.arxiv_2106_03319.sumProductDigraph_isSpectralExpander_sharp`
- `Papers.arxiv_2106_03319.sumProductDigraph_isSpectralExpander`
- `Papers.arxiv_2106_03319.exists_const_sumProductDigraph_isSpectralExpander`
- `Papers.arxiv_2106_03319.sumProductDigraph_eigenvalue_norm_le`
- `Papers.arxiv_2106_03319.sumProductDigraph_eigenvalue_norm_le_sharp_of_ne_deg`
- `Papers.arxiv_2106_03319.sumProductDigraph_eigenvalue_norm_le_of_ne_deg`
- `Papers.arxiv_2106_03319.sumProductDigraph_mulVec_eq_deg_iff_const`

## Source correspondence

- `main.tex` (`arXiv:2106.03319`):
  - Section 3 (``): `sumProductDigraph_isSpectralExpander_sharp`,
    `sumProductDigraph_isSpectralExpander`, `exists_const_sumProductDigraph_isSpectralExpander`,
    `sumProductDigraph_eigenvalue_norm_le`,
    `sumProductDigraph_eigenvalue_norm_le_sharp_of_ne_deg`,
    `sumProductDigraph_eigenvalue_norm_le_of_ne_deg`,
    `sumProductDigraph_mulVec_eq_deg_iff_const`.

## Formalization Notes

See `README.md#formalization-notes` for details on the full-rank solution count, coefficient
discrepancy in the `A_G * A_Gᵀ` display, and non-normality of `sumProductDigraph`.
-/

public section

namespace Papers.arxiv_2106_03319

open Finset
open scoped Matrix

/-! ### Finite-Field Additive Trace Characters and Plancherel Identity -/

section MatrixFourier

/-- Canonical additive trace character on a finite field `F` into `ℂ`. -/
noncomputable def traceChar (F : Type*) [Field F] [Fintype F] : AddChar F ℂ :=
  have : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
  FiniteField.traceAddChar (ringChar F) F

lemma traceChar_def (F : Type*) [Field F] [Fintype F] :
    traceChar F =
      @FiniteField.traceAddChar (ringChar F) ⟨CharP.ringChar_ne_zero_of_finite F⟩ F _ _ := by
  unfold traceChar; rfl

private lemma sum_traceChar_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F] (b : F) :
    ∑ x : F, traceChar F (b * x) = if b = 0 then (Fintype.card F : ℂ) else 0 :=
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  FiniteField.sum_traceAddChar_mul (ringChar F) b

private lemma star_traceChar {F : Type*} [Field F] [Fintype F] (x : F) :
    star (traceChar F x) = traceChar F (-x) :=
  have : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
  FiniteField.star_traceAddChar (ringChar F) x

private lemma map_sum_addChar {α M : Type*} [AddCommMonoid α] [CommMonoid M]
    (ψ : AddChar α M) {ι : Type*} (s : Finset ι) (f : ι → α) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Additive trace character `U, A ↦ ψ(Tr(U * A))` on `Matrix (Fin n) (Fin n) F`. -/
noncomputable def matChar {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (U A : Matrix (Fin n) (Fin n) F) : ℂ := traceChar F (Matrix.trace (U * A))

lemma matChar_def {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (U A : Matrix (Fin n) (Fin n) F) :
    matChar U A = traceChar F (Matrix.trace (U * A)) := by
  unfold matChar; rfl

@[simp] theorem matChar_zero_left {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (A : Matrix (Fin n) (Fin n) F) : matChar 0 A = 1 := by simp [matChar]

@[simp] theorem matChar_zero_right {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (U : Matrix (Fin n) (Fin n) F) : matChar U 0 = 1 := by simp [matChar]

/-- Left additivity of the matrix trace character `matChar`. -/
theorem matChar_add_left {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (U₁ U₂ A : Matrix (Fin n) (Fin n) F) :
    matChar (U₁ + U₂) A = matChar U₁ A * matChar U₂ A := by
  simp [matChar, Matrix.add_mul, Matrix.trace_add, AddChar.map_add_eq_mul]

/-- Right additivity of the matrix trace character `matChar`. -/
theorem matChar_add_right {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (U A₁ A₂ : Matrix (Fin n) (Fin n) F) :
    matChar U (A₁ + A₂) = matChar U A₁ * matChar U A₂ := by
  simp [matChar, Matrix.mul_add, Matrix.trace_add, AddChar.map_add_eq_mul]

/-- Complex conjugation of `matChar U A` negates the first argument. -/
theorem star_matChar {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (U A : Matrix (Fin n) (Fin n) F) : star (matChar U A) = matChar (-U) A := by
  simp [matChar, star_traceChar, Matrix.trace_neg]

/-- Symmetry of the matrix trace character `matChar U A = matChar A U`. -/
theorem matChar_comm {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (U A : Matrix (Fin n) (Fin n) F) : matChar U A = matChar A U := by
  simp only [matChar, Matrix.trace_mul_comm U A]

/-- Complete matrix trace character orthogonality: `∑ U, matChar U A = q ^ (n ^ 2)` if `A = 0`
and `0` otherwise. -/
theorem sum_matChar_left {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Matrix (Fin n) (Fin n) F) :
    ∑ U : Matrix (Fin n) (Fin n) F, matChar U A =
      if A = 0 then (Fintype.card F ^ (n ^ 2) : ℂ) else 0 := by
  have htrace : ∀ U : Matrix (Fin n) (Fin n) F,
      matChar U A = ∏ p : Fin n × Fin n, traceChar F (A p.2 p.1 * U p.1 p.2) := fun U ↦ by
    rw [matChar, show Matrix.trace (U * A) = ∑ p : Fin n × Fin n, A p.2 p.1 * U p.1 p.2 by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      map_sum_addChar]
  simp_rw [htrace]
  let e : Matrix (Fin n) (Fin n) F ≃ ((Fin n × Fin n) → F) :=
    ⟨fun U p ↦ U p.1 p.2, fun f r c ↦ f (r, c), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heq : (∑ U : Matrix (Fin n) (Fin n) F,
        ∏ p : Fin n × Fin n, traceChar F (A p.2 p.1 * U p.1 p.2)) =
      ∑ f : (Fin n × Fin n) → F, ∏ p : Fin n × Fin n, traceChar F (A p.2 p.1 * f p) :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hps := Fintype.prod_sum
    (fun (p : Fin n × Fin n) (x : F) ↦ traceChar F (A p.2 p.1 * x))
  rw [heq, ← hps]
  simp_rw [sum_traceChar_mul]
  by_cases hA : A = 0
  · subst hA; simp [sq]
  · simp only [hA, ↓reduceIte]
    have hne : ∃ p : Fin n × Fin n, A p.2 p.1 ≠ 0 := by
      by_contra! hall; exact hA (Matrix.ext fun r c ↦ hall (c, r))
    obtain ⟨p₀, hp₀⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])

/-- Additive trace character on the vertex space `SumProductVertex d n F`. -/
noncomputable def vertexChar {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ξ u : SumProductVertex d n F) : ℂ :=
  (∏ i : Fin d, matChar (ξ.1 i) (u.1 i)) * matChar ξ.2 u.2

lemma vertexChar_def {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ξ u : SumProductVertex d n F) :
    vertexChar ξ u = (∏ i : Fin d, matChar (ξ.1 i) (u.1 i)) * matChar ξ.2 u.2 := by
  unfold vertexChar; rfl

@[simp] theorem vertexChar_zero_left {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (u : SumProductVertex d n F) : vertexChar 0 u = 1 := by simp [vertexChar]

@[simp] theorem vertexChar_zero_right {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ξ : SumProductVertex d n F) : vertexChar ξ 0 = 1 := by simp [vertexChar]

/-- Right additivity of the vertex trace character `vertexChar`. -/
theorem vertexChar_add_right {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ξ u v : SumProductVertex d n F) :
    vertexChar ξ (u + v) = vertexChar ξ u * vertexChar ξ v := by
  simp only [vertexChar, Prod.fst_add, Prod.snd_add, Pi.add_apply, matChar_add_right,
    Finset.prod_mul_distrib]; ring

/-- Complex conjugation of `vertexChar ξ u` negates the vertex argument `u`. -/
theorem star_vertexChar {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ξ u : SumProductVertex d n F) : star (vertexChar ξ u) = vertexChar ξ (-u) := by
  have h1 : star (∏ i : Fin d, matChar (ξ.1 i) (u.1 i)) = ∏ i : Fin d, matChar (ξ.1 i) (-u.1 i) :=
    (star_prod _ _).trans (Finset.prod_congr rfl fun _ _ ↦ by
      rw [matChar_comm, star_matChar, matChar_comm])
  have h2 : star (matChar ξ.2 u.2) = matChar ξ.2 (-u.2) := by
    rw [matChar_comm, star_matChar, matChar_comm]
  simp only [vertexChar, star_mul, h1, h2, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, mul_comm]

/-- Complete vertex character orthogonality on `SumProductVertex d n F`. -/
theorem sum_vertexChar_left {d n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u : SumProductVertex d n F) :
    ∑ ξ : SumProductVertex d n F, vertexChar ξ u =
      if u = 0 then (Fintype.card (SumProductVertex d n F) : ℂ) else 0 := by
  simp only [vertexChar]; rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Fintype.prod_sum (fun i U ↦ matChar U (u.1 i)),
    sum_matChar_left]
  by_cases hu : u = 0
  · subst hu
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, ↓reduceIte, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, card_sumProductVertex]
    push_cast; rw [← pow_mul, ← pow_add, show n ^ 2 * d + n ^ 2 = (d + 1) * n ^ 2 by ring]
  · simp only [hu, ↓reduceIte]
    by_cases hu2 : u.2 = 0
    · have hu1 : ∃ i : Fin d, u.1 i ≠ 0 := by
        by_contra! hall; exact hu (Prod.ext (funext hall) hu2)
      obtain ⟨i₀, hi₀⟩ := hu1
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), zero_mul]
    · simp [hu2]

private lemma sum_norm_sq_sum_mul_eq_of_orthog {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (χ : α → β → ℂ) (N : ℝ)
    (horth : ∀ b₁ b₂ : β, ∑ a : α, χ a b₁ * star (χ a b₂) = if b₁ = b₂ then (N : ℂ) else 0)
    (g : β → ℂ) :
    ∑ a : α, ‖∑ b : β, g b * χ a b‖ ^ 2 = N * ∑ b : β, ‖g b‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  refine Complex.ofReal_inj.mp ?_
  simp_rw [Complex.ofReal_sum, hnorm, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ b₁ : β, (∑ a : α, ∑ b₂ : β, g b₁ * χ a b₁ * (star (χ a b₂) * star (g b₂))) =
      (N : ℂ) * (g b₁ * star (g b₁)) := fun b₁ ↦ by
    rw [Finset.sum_comm]
    simp_rw [show ∀ b₂ : β, (∑ a : α, g b₁ * χ a b₁ * (star (χ a b₂) * star (g b₂))) =
        g b₁ * star (g b₂) * ∑ a : α, χ a b₁ * star (χ a b₂) from fun _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, horth]
    rw [Finset.sum_eq_single b₁]
    · simp [mul_comm]
    · intro b₂ _ hne; simp [hne.symm]
    · exact fun hb ↦ absurd (Finset.mem_univ b₁) hb
  simp_rw [hinner, ← hnorm, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Plancherel identity on `SumProductVertex d n F` for complex functions `g`. -/
theorem sum_norm_sq_sum_mul_star_vertexChar {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (g : SumProductVertex d n F → ℂ) :
    ∑ ξ : SumProductVertex d n F, ‖∑ v, g v * star (vertexChar ξ v)‖ ^ 2 =
      (Fintype.card (SumProductVertex d n F) : ℝ) * ∑ v, ‖g v‖ ^ 2 := by
  classical
  refine sum_norm_sq_sum_mul_eq_of_orthog (fun ξ v ↦ star (vertexChar ξ v))
    (Fintype.card (SumProductVertex d n F) : ℝ) (fun v₁ v₂ ↦ ?_) g
  have hterm : ∀ ξ : SumProductVertex d n F,
      star (vertexChar ξ v₁) * star (star (vertexChar ξ v₂)) = vertexChar ξ (v₂ - v₁) :=
    fun ξ ↦ by rw [star_star, star_vertexChar, sub_eq_add_neg, add_comm, vertexChar_add_right]
  simp_rw [hterm, sum_vertexChar_left, sub_eq_zero]
  by_cases hv : v₁ = v₂
  · subst hv; simp
  · simp [hv, Ne.symm hv]

private lemma sum_norm_sq_sum_mul_vertexChar {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (g : SumProductVertex d n F → ℂ) :
    ∑ ξ : SumProductVertex d n F, ‖∑ v, g v * vertexChar ξ v‖ ^ 2 =
      (Fintype.card (SumProductVertex d n F) : ℝ) * ∑ v, ‖g v‖ ^ 2 := by
  have hneg : ∀ ξ v : SumProductVertex d n F, vertexChar ξ v = star (vertexChar (-ξ) v) :=
    fun ξ v ↦ by
      simp only [vertexChar, star_mul, star_prod, star_matChar, Prod.fst_neg, Prod.snd_neg,
        Pi.neg_apply, neg_neg, mul_comm (matChar ξ.2 v.2)]
  calc _ = ∑ ξ : SumProductVertex d n F, ‖∑ v, g v * star (vertexChar (-ξ) v)‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ congrArg (· ^ 2) (congrArg norm
          (Finset.sum_congr rfl fun _ _ ↦ by rw [hneg]))
    _ = ∑ ξ : SumProductVertex d n F, ‖∑ v, g v * star (vertexChar ξ v)‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.neg _) _ _ fun _ ↦ rfl
    _ = _ := sum_norm_sq_sum_mul_star_vertexChar g

private lemma sum_norm_sq_sum_matChar_neg {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (c : Matrix (Fin n) (Fin n) F → ℂ) :
    ∑ F' : Matrix (Fin n) (Fin n) F, ‖∑ T, matChar T (-F') * c T‖ ^ 2 =
      (Fintype.card F ^ (n ^ 2) : ℝ) * ∑ T, ‖c T‖ ^ 2 := by
  classical
  simp_rw [show ∀ F', (∑ T, matChar T (-F') * c T) = ∑ T, c T * matChar T (-F') from fun _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  refine sum_norm_sq_sum_mul_eq_of_orthog (fun F' T ↦ matChar T (-F'))
    (Fintype.card F ^ (n ^ 2) : ℝ) (fun T₁ T₂ ↦ ?_) c
  simp_rw [show ∀ F' : Matrix (Fin n) (Fin n) F,
      matChar T₁ (-F') * star (matChar T₂ (-F')) = matChar (T₁ - T₂) (-F') from fun _ ↦ by
    rw [star_matChar, sub_eq_add_neg, matChar_add_left]]
  rw [Fintype.sum_equiv (Equiv.neg _) (fun F' ↦ matChar (T₁ - T₂) (-F'))
    (fun F' ↦ matChar (T₁ - T₂) F') (fun _ ↦ rfl)]
  simp only [matChar_comm (T₁ - T₂), sum_matChar_left, sub_eq_zero]; push_cast; rfl

private lemma card_filter_addMonoidHom_le {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq H] (φ : G →+ H) (y : H) :
    (Finset.univ.filter fun x : G ↦ φ x = y).card ≤
      (Finset.univ.filter fun x : G ↦ φ x = 0).card := by
  classical
  by_cases hex : ∃ x₀ : G, φ x₀ = y
  · obtain ⟨x₀, hx₀⟩ := hex
    exact Finset.card_le_card_of_injOn (fun x ↦ x - x₀)
      (fun x hx ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by rw [map_sub, hx.2, hx₀, sub_self]⟩)
      fun _ _ _ _ h ↦ sub_left_inj.mp h
  · rw [Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hex ⟨x, (Finset.mem_filter.mp hx).2⟩,
      Finset.card_empty]
    exact Nat.zero_le _

private lemma adjMatrix_transpose_mulVec_fourier {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (g : SumProductVertex d n F → ℝ) (B : Fin d → Matrix (Fin n) (Fin n) F)
    (F' : Matrix (Fin n) (Fin n) F) :
    let gHat : SumProductVertex d n F → ℂ :=
      fun ξ ↦ ∑ v : SumProductVertex d n F, (g v : ℂ) * vertexChar ξ v
    (Fintype.card F ^ (n ^ 2) : ℂ) *
        ((((sumProductDigraph d n F).adjMatrix ℝ)ᵀ *ᵥ g) (B, F') : ℂ) =
      ∑ T : Matrix (Fin n) (Fin n) F, matChar T (-F') * gHat (fun i ↦ B i * T, -T) := by
  classical
  intro gHat
  have h1 : ((((sumProductDigraph d n F).adjMatrix ℝ)ᵀ *ᵥ g) (B, F') : ℂ) =
      ∑ u : SumProductVertex d n F,
        (g u : ℂ) * if (∑ i : Fin d, u.1 i * B i) - (u.2 + F') = 0 then (1 : ℂ) else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Digraph.adjMatrix_apply,
      sumProductDigraph_adj, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [sub_eq_zero]; split_ifs <;> simp
  rw [h1, Finset.mul_sum]
  have h2 : ∀ u : SumProductVertex d n F,
      (Fintype.card F ^ (n ^ 2) : ℂ) * ((g u : ℂ) *
          if (∑ i : Fin d, u.1 i * B i) - (u.2 + F') = 0 then (1 : ℂ) else 0) =
        (g u : ℂ) * ∑ T : Matrix (Fin n) (Fin n) F,
          matChar T (-F') * vertexChar (fun i ↦ B i * T, -T) u := fun u ↦ by
    have hsumT : (∑ T : Matrix (Fin n) (Fin n) F,
          matChar T (-F') * vertexChar (fun i ↦ B i * T, -T) u) =
        if (∑ i : Fin d, u.1 i * B i) - (u.2 + F') = 0 then
          (Fintype.card F ^ (n ^ 2) : ℂ) else 0 := by
      rw [← sum_matChar_left ((∑ i : Fin d, u.1 i * B i) - (u.2 + F'))]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hprod : ∏ i : Fin d, matChar (B i * T) (u.1 i) =
          matChar T (∑ i : Fin d, u.1 i * B i) := by
        simp only [matChar, show ∀ i : Fin d, Matrix.trace ((B i * T) * u.1 i) =
            Matrix.trace (T * (u.1 i * B i)) from fun i ↦ by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm (u.1 i * B i)]]
        rw [Matrix.mul_sum, Matrix.trace_sum, map_sum_addChar]
      unfold vertexChar
      rw [hprod, show matChar (-T) u.2 = matChar T (-u.2) by
        simp only [matChar, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg],
        ← matChar_add_right, ← matChar_add_right]
      congr 1; abel
    rw [hsumT]; split_ifs <;> ring
  simp_rw [h2, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [gHat, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_gHat_fiber_le {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (gHat : SumProductVertex d n F → ℂ) (T : Matrix (Fin n) (Fin n) F) (hT : T ≠ 0) :
    ∑ B : Fin d → Matrix (Fin n) (Fin n) F, ‖gHat (fun i ↦ B i * T, -T)‖ ^ 2 ≤
      (Fintype.card F ^ (d * n * (n - 1)) : ℝ) *
        ∑ U : Fin d → Matrix (Fin n) (Fin n) F, ‖gHat (U, -T)‖ ^ 2 := by
  classical
  let φ : (Fin d → Matrix (Fin n) (Fin n) F) →+ (Fin d → Matrix (Fin n) (Fin n) F) :=
    { toFun := fun B i ↦ B i * T, map_zero' := by ext i r c; simp,
      map_add' := fun _ _ ↦ by ext i r c; simp [Matrix.add_mul] }
  have hker_card : (Finset.univ.filter fun K : Fin d → Matrix (Fin n) (Fin n) F ↦ φ K = 0).card ≤
      Fintype.card F ^ (d * n * (n - 1)) := by
    let eKer : {K : Fin d → Matrix (Fin n) (Fin n) F // φ K = 0} ≃
        (Fin d → {Y : Matrix (Fin n) (Fin n) F // Tᵀ * Y = 0}) :=
      { toFun := fun K i ↦ ⟨(K.1 i)ᵀ, by
          have hKi : K.1 i * T = 0 := congrFun K.2 i
          have ht := congrArg Matrix.transpose hKi
          simpa only [Matrix.transpose_mul, Matrix.transpose_zero] using ht⟩
        invFun := fun Y ↦ ⟨fun i ↦ (Y i).1ᵀ, by
          ext i r c; have hYi := congrArg Matrix.transpose (Y i).2
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at hYi
          exact congrFun (congrFun hYi r) c⟩
        left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Matrix.transpose_transpose _)
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext (Matrix.transpose_transpose _) }
    have hrankT : 1 ≤ Tᵀ.rank := by
      by_contra! hlt
      have hm := (Matrix.mem_rankFinset 0 Tᵀ).mpr (by omega)
      rw [Matrix.rankFinset_zero, Finset.mem_singleton] at hm
      exact hT (Matrix.transpose_eq_zero.mp hm)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eKer, Nat.card_fun,
      natCard_mul_eq_zero_of_rank Tᵀ, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ?_
    calc (n * (n - Tᵀ.rank)) * d = d * (n * (n - Tᵀ.rank)) := by ring
      _ ≤ d * (n * (n - 1)) :=
          Nat.mul_le_mul_left d (Nat.mul_le_mul_left n (Nat.sub_le_sub_left hrankT n))
      _ = d * n * (n - 1) := by ring
  calc ∑ B : Fin d → Matrix (Fin n) (Fin n) F, ‖gHat (φ B, -T)‖ ^ 2
      = ∑ U : Fin d → Matrix (Fin n) (Fin n) F,
          ((Finset.univ.filter fun B ↦ φ B = U).card : ℝ) * ‖gHat (U, -T)‖ ^ 2 := by
        rw [← Finset.sum_fiberwise Finset.univ φ (fun B ↦ ‖gHat (φ B, -T)‖ ^ 2)]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun U _ ↦ mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_filter_addMonoidHom_le φ U).trans hker_card) (sq_nonneg _)

private lemma transpose_mulVec_dotProduct_le_fourier {d n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] [Fintype F] {g : SumProductVertex d n F → ℝ}
    (hg : ∑ v : SumProductVertex d n F, g v = 0) :
    let A := (sumProductDigraph d n F).adjMatrix ℝ
    (Aᵀ *ᵥ g) ⬝ᵥ (Aᵀ *ᵥ g) ≤ (Fintype.card F ^ (2 * d * n ^ 2 - d * n) : ℝ) * (g ⬝ᵥ g) := by
  classical
  intro A
  let q := Fintype.card F
  let gHat : SumProductVertex d n F → ℂ :=
    fun ξ ↦ ∑ v : SumProductVertex d n F, (g v : ℂ) * vertexChar ξ v
  have hgHat0 : gHat 0 = 0 := by
    simp only [gHat, vertexChar_zero_left, mul_one, ← Complex.ofReal_sum, hg, Complex.ofReal_zero]
  have hnorm_B : ∀ B : Fin d → Matrix (Fin n) (Fin n) F,
      (q ^ (n ^ 2) : ℝ) ^ 2 * ∑ F' : Matrix (Fin n) (Fin n) F, ((Aᵀ *ᵥ g) (B, F')) ^ 2 =
        (q ^ (n ^ 2) : ℝ) * ∑ T : Matrix (Fin n) (Fin n) F,
          ‖gHat (fun i ↦ B i * T, -T)‖ ^ 2 := fun B ↦ by
    rw [show (q ^ (n ^ 2) : ℝ) ^ 2 * ∑ F' : Matrix (Fin n) (Fin n) F, ((Aᵀ *ᵥ g) (B, F')) ^ 2 =
        ∑ F' : Matrix (Fin n) (Fin n) F,
          ‖(q ^ (n ^ 2) : ℂ) * (((Aᵀ *ᵥ g) (B, F') : ℝ) : ℂ)‖ ^ 2 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F' _ ↦ ?_
      rw [Complex.norm_mul, mul_pow, Complex.norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, sq_abs],
      Finset.sum_congr rfl fun F' _ ↦ by rw [adjMatrix_transpose_mulVec_fourier g B F']]
    exact sum_norm_sq_sum_matChar_neg _
  have hq_pos : (0 : ℝ) < (q ^ (n ^ 2) : ℝ) := by positivity
  have hparseval_eq : (q ^ (n ^ 2) : ℝ) * ((Aᵀ *ᵥ g) ⬝ᵥ (Aᵀ *ᵥ g)) =
      ∑ T : Matrix (Fin n) (Fin n) F, ∑ B : Fin d → Matrix (Fin n) (Fin n) F,
        ‖gHat (fun i ↦ B i * T, -T)‖ ^ 2 := by
    refine mul_left_cancel₀ hq_pos.ne' ?_
    calc (q ^ (n ^ 2) : ℝ) * ((q ^ (n ^ 2) : ℝ) * ((Aᵀ *ᵥ g) ⬝ᵥ (Aᵀ *ᵥ g)))
        = ∑ B : Fin d → Matrix (Fin n) (Fin n) F,
            (q ^ (n ^ 2) : ℝ) ^ 2 * ∑ F' : Matrix (Fin n) (Fin n) F, ((Aᵀ *ᵥ g) (B, F')) ^ 2 := by
          rw [← mul_assoc, ← sq, ← Finset.mul_sum]; congr 1
          simp only [dotProduct, Fintype.sum_prod_type, sq]
      _ = (q ^ (n ^ 2) : ℝ) * ∑ T : Matrix (Fin n) (Fin n) F,
            ∑ B : Fin d → Matrix (Fin n) (Fin n) F, ‖gHat (fun i ↦ B i * T, -T)‖ ^ 2 := by
          simp_rw [hnorm_B, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hT_zero : ∑ B : Fin d → Matrix (Fin n) (Fin n) F, ‖gHat (fun i ↦ B i * 0, -0)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun B _ ↦ by
      rw [show (fun i : Fin d ↦ B i * (0 : Matrix (Fin n) (Fin n) F),
          -(0 : Matrix (Fin n) (Fin n) F)) = (0 : SumProductVertex d n F) by ext i r c <;> simp,
        hgHat0, norm_zero, sq, mul_zero]
  have hrhs_le : (q ^ (n ^ 2) : ℝ) * ((Aᵀ *ᵥ g) ⬝ᵥ (Aᵀ *ᵥ g)) ≤
      (q ^ (d * n * (n - 1)) : ℝ) * ∑ ξ : SumProductVertex d n F, ‖gHat ξ‖ ^ 2 := by
    rw [hparseval_eq, ← Finset.add_sum_erase Finset.univ _
      (Finset.mem_univ (0 : Matrix (Fin n) (Fin n) F)), hT_zero, zero_add]
    calc _ ≤ ∑ T ∈ Finset.univ.erase (0 : Matrix (Fin n) (Fin n) F),
            (q ^ (d * n * (n - 1)) : ℝ) *
              ∑ U : Fin d → Matrix (Fin n) (Fin n) F, ‖gHat (U, -T)‖ ^ 2 :=
          Finset.sum_le_sum fun T hT ↦ sum_gHat_fiber_le gHat T (Finset.ne_of_mem_erase hT)
      _ ≤ ∑ T : Matrix (Fin n) (Fin n) F, (q ^ (d * n * (n - 1)) : ℝ) *
            ∑ U : Fin d → Matrix (Fin n) (Fin n) F, ‖gHat (U, -T)‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = _ := by
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun U _ ↦ Fintype.sum_equiv (Equiv.neg _)
            (fun T ↦ ‖gHat (U, -T)‖ ^ 2) (fun T ↦ ‖gHat (U, T)‖ ^ 2) fun _ ↦ rfl
  have hplanch : ∑ ξ : SumProductVertex d n F, ‖gHat ξ‖ ^ 2 =
      (q ^ ((d + 1) * n ^ 2) : ℝ) * (g ⬝ᵥ g) := by
    simp only [gHat]
    rw [sum_norm_sq_sum_mul_vertexChar (fun v ↦ (g v : ℂ)), card_sumProductVertex]
    congr 1
    · push_cast; rfl
    · simp only [dotProduct, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← sq]
  have hdn : d * n ≤ 2 * d * n ^ 2 := by
    have : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
    nlinarith
  have hexp_eq : d * n * (n - 1) + (d + 1) * n ^ 2 = (2 * d * n ^ 2 - d * n) + n ^ 2 := by
    zify [hn, hdn]; ring
  rw [hplanch] at hrhs_le
  refine le_of_mul_le_mul_left (hrhs_le.trans (le_of_eq ?_)) hq_pos
  calc (q ^ (d * n * (n - 1)) : ℝ) * ((q ^ ((d + 1) * n ^ 2) : ℝ) * (g ⬝ᵥ g))
      = ((q ^ (d * n * (n - 1) + (d + 1) * n ^ 2) : ℕ) : ℝ) * (g ⬝ᵥ g) := by
        push_cast [pow_add]; ring
    _ = (q ^ (n ^ 2) : ℝ) * ((q ^ (2 * d * n ^ 2 - d * n) : ℝ) * (g ⬝ᵥ g)) := by
        rw [hexp_eq, pow_add]; push_cast; ring

private lemma isSpectralExpander_zero_dim (d : ℕ) (F : Type*) [Field F] [Fintype F]
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (sumProductDigraph d 0 F).IsSpectralExpander (Fintype.card F ^ (d * 0 ^ 2)) μ := by
  rw [Digraph.isSpectralExpander_iff_transpose_mulVec]
  refine ⟨hμ, sumProductDigraph_isRegularOfDegree d 0 F, fun g hg ↦ ?_⟩
  have : Subsingleton (SumProductVertex d 0 F) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [card_sumProductVertex]; simp)
  rw [show g = 0 from funext fun v ↦ (Fintype.sum_subsingleton g v).symm.trans hg]; simp

/-- Sharp spectral expansion of `sumProductDigraph d n F`: for all `d, n : ℕ` and any finite
field `F` of order `q`, `sumProductDigraph d n F` is a
`(q ^ (d * n ^ 2), q ^ (d * n ^ 2 - d * n / 2))`-spectral expander (constant `C = 1`). -/
theorem sumProductDigraph_isSpectralExpander_sharp (d n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (sumProductDigraph d n F).IsSpectralExpander (Fintype.card F ^ (d * n ^ 2))
      ((Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - (d * n : ℝ) / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isSpectralExpander_zero_dim d F (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [Digraph.isSpectralExpander_iff_transpose_mulVec]
    refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, sumProductDigraph_isRegularOfDegree d n F,
      fun g hg ↦ ?_⟩
    have hbd := transpose_mulVec_dotProduct_le_fourier hn hg
    have hdn : d * n ≤ 2 * d * n ^ 2 := by
      have : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
      nlinarith
    have hsq : ((Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - (d * n : ℝ) / 2)) ^ 2 =
        (Fintype.card F ^ (2 * d * n ^ 2 - d * n) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((d * n ^ 2 : ℝ) - (d * n : ℝ) / 2) * ((2 : ℕ) : ℝ) =
          ((2 * d * n ^ 2 - d * n : ℕ) : ℝ) by rw [Nat.cast_sub hdn]; push_cast; ring,
        Real.rpow_natCast]
    simpa only [← hsq] using hbd

/-- Spectral expansion of `sumProductDigraph d n F` with exponent
`d * n ^ 2 - (d - 1) * n / 2 - 1 / 2`: for all `d, n : ℕ` and any finite field `F` of order `q`,
`sumProductDigraph d n F` is a
`(q ^ (d * n ^ 2), q ^ (d * n ^ 2 - (d - 1) * n / 2 - 1 / 2))`-spectral expander (`C = 1`). -/
theorem sumProductDigraph_isSpectralExpander (d n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (sumProductDigraph d n F).IsSpectralExpander (Fintype.card F ^ (d * n ^ 2))
      ((Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isSpectralExpander_zero_dim d F (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (sumProductDigraph_isSpectralExpander_sharp d n F).mono
      (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))

/-- Existential-constant spectral expansion of `sumProductDigraph d n F`: there exists a universal
positive constant `C > 0` (`C = 1`) such that for every finite field `F`, `sumProductDigraph d n F`
is a `(q ^ (d * n ^ 2), C * q ^ (d * n ^ 2 - (d - 1) * n / 2 - 1 / 2))`-spectral expander. -/
theorem exists_const_sumProductDigraph_isSpectralExpander (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F],
      (sumProductDigraph d n F).IsSpectralExpander (Fintype.card F ^ (d * n ^ 2))
        (C * (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2)) :=
  ⟨1, zero_lt_one, fun F _ _ ↦ by
    simpa only [one_mul] using sumProductDigraph_isSpectralExpander d n F⟩

/-- Complex eigenvalue bound for `sumProductDigraph d n F`: every complex eigenvalue `lam` on a
nonzero zero-sum eigenvector `v : SumProductVertex d n F → ℂ` satisfies
`‖lam‖ ≤ q ^ (d * n ^ 2 - (d - 1) * n / 2 - 1 / 2)`. -/
theorem sumProductDigraph_eigenvalue_norm_le {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    {lam : ℂ} {v : SumProductVertex d n F → ℂ} (hv : v ≠ 0)
    (hsum : ∑ u : SumProductVertex d n F, v u = 0)
    (heig : (sumProductDigraph d n F).adjMatrix ℂ *ᵥ v = lam • v) :
    ‖lam‖ ≤ (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2) :=
  (sumProductDigraph_isSpectralExpander d n F).eigenvalue_norm_le hv hsum heig

private lemma sum_eq_zero_of_adjMatrix_mulVec {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    {lam : ℂ} {v : SumProductVertex d n F → ℂ}
    (hlam : lam ≠ (Fintype.card F ^ (d * n ^ 2) : ℂ))
    (heig : (sumProductDigraph d n F).adjMatrix ℂ *ᵥ v = lam • v) :
    ∑ u : SumProductVertex d n F, v u = 0 := by
  have hcol : ∀ w : SumProductVertex d n F,
      ∑ u : SumProductVertex d n F, (sumProductDigraph d n F).adjMatrix ℂ u w =
        (Fintype.card F ^ (d * n ^ 2) : ℂ) := fun w ↦ by
    simpa only [Nat.cast_pow] using
      (sumProductDigraph_isRegularOfDegree d n F).sum_adjMatrix_col ℂ w
  have hsum_eq : (Fintype.card F ^ (d * n ^ 2) : ℂ) * ∑ u : SumProductVertex d n F, v u =
      lam * ∑ u : SumProductVertex d n F, v u := by
    calc (Fintype.card F ^ (d * n ^ 2) : ℂ) * ∑ u : SumProductVertex d n F, v u
        = ∑ w : SumProductVertex d n F,
            (∑ u : SumProductVertex d n F, (sumProductDigraph d n F).adjMatrix ℂ u w) * v w := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ by rw [hcol w]
      _ = ∑ u : SumProductVertex d n F,
            ((sumProductDigraph d n F).adjMatrix ℂ *ᵥ v) u := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          rfl
      _ = ∑ u : SumProductVertex d n F, (lam • v) u :=
          Finset.sum_congr rfl fun u _ ↦ congrArg (fun f ↦ f u) heig
      _ = lam * ∑ u : SumProductVertex d n F, v u := by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hmul : (lam - (Fintype.card F ^ (d * n ^ 2) : ℂ)) *
      ∑ u : SumProductVertex d n F, v u = 0 := by
    rw [sub_mul, ← hsum_eq, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlam)

/-- Sharp complex eigenvalue bound for `sumProductDigraph d n F`: every complex eigenvalue
`lam ≠ q ^ (d * n ^ 2)` on a nonzero eigenvector `v : SumProductVertex d n F → ℂ` satisfies
`‖lam‖ ≤ q ^ (d * n ^ 2 - d * n / 2)`. -/
theorem sumProductDigraph_eigenvalue_norm_le_sharp_of_ne_deg {d n : ℕ} {F : Type*}
    [Field F] [Fintype F] {lam : ℂ} {v : SumProductVertex d n F → ℂ} (hv : v ≠ 0)
    (hlam : lam ≠ (Fintype.card F ^ (d * n ^ 2) : ℂ))
    (heig : (sumProductDigraph d n F).adjMatrix ℂ *ᵥ v = lam • v) :
    ‖lam‖ ≤ (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - (d * n : ℝ) / 2) :=
  (sumProductDigraph_isSpectralExpander_sharp d n F).eigenvalue_norm_le hv
    (sum_eq_zero_of_adjMatrix_mulVec hlam heig) heig

/-- Complex eigenvalue bound for `sumProductDigraph d n F`: every complex eigenvalue
`lam ≠ q ^ (d * n ^ 2)` on a nonzero eigenvector `v : SumProductVertex d n F → ℂ` satisfies
`‖lam‖ ≤ q ^ (d * n ^ 2 - (d - 1) * n / 2 - 1 / 2)` (Section 2/3 ``). -/
theorem sumProductDigraph_eigenvalue_norm_le_of_ne_deg {d n : ℕ} {F : Type*}
    [Field F] [Fintype F] {lam : ℂ} {v : SumProductVertex d n F → ℂ} (hv : v ≠ 0)
    (hlam : lam ≠ (Fintype.card F ^ (d * n ^ 2) : ℂ))
    (heig : (sumProductDigraph d n F).adjMatrix ℂ *ᵥ v = lam • v) :
    ‖lam‖ ≤ (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2) :=
  (sumProductDigraph_isSpectralExpander d n F).eigenvalue_norm_le hv
    (sum_eq_zero_of_adjMatrix_mulVec hlam heig) heig

/-- Multiplicity-one characterization of the degree eigenvalue `q ^ (d * n ^ 2)` of
`sumProductDigraph d n F` for `1 ≤ d`: the `q ^ (d * n ^ 2)`-eigenspace of
`(sumProductDigraph d n F).adjMatrix ℂ` consists precisely of the constant functions on
`SumProductVertex d n F`. -/
theorem sumProductDigraph_mulVec_eq_deg_iff_const {d n : ℕ} (hd : 1 ≤ d) {F : Type*}
    [Field F] [Fintype F] (v : SumProductVertex d n F → ℂ) :
    (sumProductDigraph d n F).adjMatrix ℂ *ᵥ v =
        (Fintype.card F ^ (d * n ^ 2) : ℂ) • v ↔
      ∃ c : ℂ, v = Function.const (SumProductVertex d n F) c := by
  constructor
  · intro heig
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (SumProductVertex d 0 F) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [card_sumProductVertex]; simp)
      exact ⟨v 0, funext fun u ↦ congrArg v (Subsingleton.elim u 0)⟩
    · let c : ℂ :=
        (∑ u : SumProductVertex d n F, v u) / (Fintype.card (SumProductVertex d n F) : ℂ)
      let w : SumProductVertex d n F → ℂ := fun u ↦ v u - c
      have hw_eq : w = v - Function.const (SumProductVertex d n F) c := rfl
      have hcard_ne : (Fintype.card (SumProductVertex d n F) : ℂ) ≠ 0 := by
        rw [card_sumProductVertex, Nat.cast_ne_zero]
        exact pow_ne_zero _ Fintype.card_ne_zero
      have hsum_w : ∑ u : SumProductVertex d n F, w u = 0 := by
        simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
        rw [mul_comm _ (_ / _), div_mul_cancel₀ _ hcard_ne, sub_self]
      have hconst : (sumProductDigraph d n F).adjMatrix ℂ *ᵥ
            Function.const (SumProductVertex d n F) c =
          (Fintype.card F ^ (d * n ^ 2) : ℂ) • Function.const (SumProductVertex d n F) c := by
        rw [(sumProductDigraph_isRegularOfDegree d n F).adjMatrix_mulVec_const]
        ext u; simp
      have heig_w : (sumProductDigraph d n F).adjMatrix ℂ *ᵥ w =
          (Fintype.card F ^ (d * n ^ 2) : ℂ) • w := by
        rw [hw_eq, Matrix.mulVec_sub, heig, hconst, ← smul_sub]
      have hw0 : w = 0 := by
        by_contra hw
        have hbd := (sumProductDigraph_isSpectralExpander_sharp d n F).eigenvalue_norm_le
          hw hsum_w heig_w
        have hnorm_deg : ‖(Fintype.card F ^ (d * n ^ 2) : ℂ)‖ =
            (Fintype.card F : ℝ) ^ (d * n ^ 2 : ℝ) := by
          rw [← Nat.cast_pow, Complex.norm_natCast, Nat.cast_pow, ← Real.rpow_natCast,
            Nat.cast_mul, Nat.cast_pow]
        have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hdn_pos : (0 : ℝ) < (d * n : ℝ) / 2 := by positivity
        have hexp_lt : (d * n ^ 2 : ℝ) - (d * n : ℝ) / 2 < (d * n ^ 2 : ℝ) :=
          sub_lt_self _ hdn_pos
        have hpow_lt := Real.rpow_lt_rpow_of_exponent_lt hq1 hexp_lt
        rw [hnorm_deg] at hbd
        exact hpow_lt.not_ge hbd
      exact ⟨c, funext fun u ↦ sub_eq_zero.mp (congrFun hw0 u)⟩
  · rintro ⟨c, rfl⟩
    rw [(sumProductDigraph_isRegularOfDegree d n F).adjMatrix_mulVec_const]
    ext u; simp

end MatrixFourier

end Papers.arxiv_2106_03319
