module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey E. Mikhailov, "Periodic Solutions in
   $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems", arXiv:2111.04170,
   https://arxiv.org/abs/2111.04170, DOI: https://doi.org/10.1007/978-3-031-07171-3_16. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04170.SobolevInequalities

/-!
# Fourier Symbol System, Babuška–Brezzi Bounds, and Isotropic Specialization

This module formalizes the Fourier-mode algebraic Stokes system and symbol estimates of Section 4
of Sergey E. Mikhailov, *Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and
Navier-Stokes Systems* (`arXiv:2111.04170`, `stat-torus-paper5.tex`),
under standard Lean axioms:

1. **Fourier symbol system (``, `\eqref{eq:mik20}`–`\eqref{eq:mik22}`)**:
   `StokesSymbolSystem`, existence and uniqueness of symbol solutions
   `(stokesSymbolSolU, stokesSymbolSolP)` for `ξ ≠ 0`, and conjugate-wavevector symmetry
   `stokesSymbolSolU_conj` / `stokesSymbolSolP_conj`.
2. **Babuška–Brezzi symbol estimates (`\eqref{eq:mik23}`–`\eqref{eq:mik24}`)**:
   `norm_stokesSymbolSolU_le` and `norm_stokesSymbolSolP_le` (with explicit `n^2` factor for the
   entrywise max-norm `tensorNorm A`).
3. **Isotropic specialization (``, `\eqref{eq:mik25}`–`\eqref{eq:mik28}`)**:
   `isotropic_stokesSymbolSystem_iff`.

## Main declarations

* `StokesSymbolSystem`, `stokesSymbolSystem_def`, `StokesSymbolSystem.conj`: the momentum and
  divergence symbol equations at wavevector `ξ`.
* `stokesSymbolSolU`, `stokesSymbolSolP`, `stokesSymbolSystem_sol`, `stokesSymbolSystem_unique`,
  `stokesSymbolSolU_conj`, `stokesSymbolSolP_conj`: explicit symbol inverse and uniqueness.
* `norm_stokesSymbolSolU_le`, `norm_stokesSymbolSolP_le`: Babuška–Brezzi estimates in `F` and `G`.
* `isotropic_stokesSymbolSystem_iff`: Remark 1 closed-form isotropic solution characterization.

## Source correspondence

* `stat-torus-paper5.tex` (``, ``,
  `\eqref{eq:mik20}`–`\eqref{eq:mik28}`, lines 339–401): all declarations in this module.

## Formalization Notes

* In `\eqref{eq:mik23}`–`\eqref{eq:mik24}`, passing between the entrywise max-norm `‖𝔸‖` and
  the induced operator norm on `n × n` symmetric matrices contributes an `n^2` factor
  (`C_{ug} = C_{pf} = 1 + 2 C_𝔸 n^2 ‖𝔸‖`, `C_{pg} = n^2 ‖𝔸‖ (1 + 2 C_𝔸 n^2 ‖𝔸‖)`). See
  `Papers/arxiv_2111_04170/ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PeriodicBox
open scoped InnerProductSpace

namespace Papers.arxiv_2111_04170

section SymbolSystem

private lemma sum_const_mul3 {ι : Type*} (s : Finset ι) (a : ℂ) (f g : ι → ℂ) :
    (∑ i ∈ s, a * f i * g i) = a * ∑ i ∈ s, f i * g i := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_const_mul4 {ι : Type*} (s : Finset ι) (a b : ℂ) (f g : ι → ℂ) :
    (∑ i ∈ s, a * b * f i * g i) = (a * b) * ∑ i ∈ s, f i * g i := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_xi_mul_const {n : ℕ} (ξ : Fin n → ℤ) (c : ℂ) (u : Fin n → ℂ) :
    (∑ j : Fin n, (ξ j : ℂ) * (c * u j)) = c * ∑ j : Fin n, (ξ j : ℂ) * u j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sqrt_sum_add_le {n : ℕ} (a b : Fin n → ℂ) :
    Real.sqrt (∑ i : Fin n, ‖a i + b i‖ ^ 2) ≤
      Real.sqrt (∑ i : Fin n, ‖a i‖ ^ 2) + Real.sqrt (∑ i : Fin n, ‖b i‖ ^ 2) := by
  have hsq : ∑ i : Fin n, ‖a i + b i‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin n, ‖a i‖ ^ 2) + Real.sqrt (∑ i : Fin n, ‖b i‖ ^ 2)) ^ 2 := by
    have htri : ∑ i : Fin n, ‖a i + b i‖ ^ 2 ≤
        (∑ i : Fin n, ‖a i‖ ^ 2) + 2 * (∑ i : Fin n, ‖a i‖ * ‖b i‖) +
          (∑ i : Fin n, ‖b i‖ ^ 2) := by
      have hpt (i : Fin n) : ‖a i + b i‖ ^ 2 ≤ ‖a i‖ ^ 2 + 2 * (‖a i‖ * ‖b i‖) + ‖b i‖ ^ 2 := by
        have hnorm := norm_add_le (a i) (b i)
        have hsq' : ‖a i + b i‖ ^ 2 ≤ (‖a i‖ + ‖b i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        linarith
      refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun i ↦ ‖a i‖) (fun i ↦ ‖b i‖)
    have hA : Real.sqrt (∑ i : Fin n, ‖a i‖ ^ 2) ^ 2 = ∑ i : Fin n, ‖a i‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hB : Real.sqrt (∑ i : Fin n, ‖b i‖ ^ 2) ^ 2 = ∑ i : Fin n, ‖b i‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩

/-- Fourier symbol algebraic system `\eqref{eq:mik20}`–`\eqref{eq:mik21}` at wavevector `ξ`:
`4π² ξ_α a_{kj}^{αβ} ξ_β U_j + 2π i ξ_k P = F_k` and `2π i ξ_j U_j = G`. -/
def StokesSymbolSystem {n : ℕ} (A : ViscosityTensor n) (ξ : Fin n → ℤ)
    (U : Fin n → ℂ) (P : ℂ) (F : Fin n → ℂ) (G : ℂ) : Prop :=
  (∀ k : Fin n,
    (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
      (4 * Real.pi ^ 2 : ℂ) * (ξ α : ℂ) * (A k j α β : ℂ) * (ξ β : ℂ) * U j) +
      (2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * P = F k) ∧
  (∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * U j) = G

theorem stokesSymbolSystem_def {n : ℕ} (A : ViscosityTensor n) (ξ : Fin n → ℤ)
    (U : Fin n → ℂ) (P : ℂ) (F : Fin n → ℂ) (G : ℂ) :
    StokesSymbolSystem A ξ U P F G ↔
      (∀ k : Fin n,
        (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          (4 * Real.pi ^ 2 : ℂ) * (ξ α : ℂ) * (A k j α β : ℂ) * (ξ β : ℂ) * U j) +
          (2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * P = F k) ∧
      (∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * U j) = G := Iff.rfl

/-- Complex-conjugate / negated-wavevector symmetry of `StokesSymbolSystem`. -/
theorem StokesSymbolSystem.conj {n : ℕ} {A : ViscosityTensor n} {ξ : Fin n → ℤ}
    {U : Fin n → ℂ} {P : ℂ} {F : Fin n → ℂ} {G : ℂ}
    (h : StokesSymbolSystem A ξ U P F G) :
    StokesSymbolSystem A (-ξ)
      (fun j ↦ star (U j)) (star P) (fun k ↦ star (F k)) (star G) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hk := congrArg star (h.1 k)
    simp only [map_add, map_sum, map_mul, map_pow, Pi.neg_apply, Int.cast_neg, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat, map_intCast] at hk ⊢
    convert hk using 2
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
        Finset.sum_congr rfl fun β _ ↦ by ring
    · ring
  · have hg := congrArg star h.2
    simp only [map_sum, map_mul, Pi.neg_apply, Int.cast_neg, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat, map_intCast] at hg ⊢
    convert hg using 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def symbolViscousVec {n : ℕ} (A : ViscosityTensor n) (ξ : Fin n → ℤ)
    (U : Fin n → ℂ) : Fin n → ℂ := fun k ↦
  ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
    (4 * Real.pi ^ 2 : ℂ) * (ξ α : ℂ) * (A k j α β : ℂ) * (ξ β : ℂ) * U j

private lemma symbolViscousVec_add {n : ℕ} (A : ViscosityTensor n) (ξ : Fin n → ℤ)
    (U V : Fin n → ℂ) :
    symbolViscousVec A ξ (U + V) = symbolViscousVec A ξ U + symbolViscousVec A ξ V := by
  ext k
  simp only [symbolViscousVec, Pi.add_apply, _root_.mul_add, Finset.sum_add_distrib]

private lemma symbolViscousVec_smul {n : ℕ} (A : ViscosityTensor n) (ξ : Fin n → ℤ)
    (c : ℂ) (U : Fin n → ℂ) :
    symbolViscousVec A ξ (c • U) = c • symbolViscousVec A ξ U := by
  ext k; simp only [symbolViscousVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun β _ ↦ by ring

private lemma intNormSq_pos_of_ne_zero {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) : 0 < intNormSq ξ := by
  have h1 := half_besselWeight_sq_le_intNormSq hξ
  have h2 := besselWeight_pos (n := n) 1 ξ
  nlinarith

private lemma sum_xi_sq_cast {n : ℕ} (ξ : Fin n → ℤ) :
    ∑ j : Fin n, (ξ j : ℂ) * (ξ j : ℂ) = (intNormSq ξ : ℂ) := by
  simp only [intNormSq_def, Complex.ofReal_sum, sq]
  push_cast
  rfl

private lemma sum4_symm_quad {n : ℕ} {A : ViscosityTensor n} (hA : IsSymmetric A)
    (ξ : Fin n → ℤ) (U : Fin n → ℂ) :
    (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        (A k j α β : ℂ) * ((ξ α : ℂ) * star (U k)) * ((ξ β : ℂ) * U j)) =
      ∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        (A k j α β : ℂ) *
          star ((1 / 2 : ℂ) * ((ξ α : ℂ) * U k + (ξ k : ℂ) * U α)) *
          ((1 / 2 : ℂ) * ((ξ β : ℂ) * U j + (ξ j : ℂ) * U β)) := by
  let T (k j α β : Fin n) : ℂ :=
    (A k j α β : ℂ) * ((ξ α : ℂ) * star (U k)) * ((ξ β : ℂ) * U j)
  have hterm (k j α β : Fin n) :
      (A k j α β : ℂ) * star ((1 / 2 : ℂ) * ((ξ α : ℂ) * U k + (ξ k : ℂ) * U α)) *
        ((1 / 2 : ℂ) * ((ξ β : ℂ) * U j + (ξ j : ℂ) * U β)) =
        (1 / 4 : ℂ) * T k j α β + (1 / 4 : ℂ) * T k β α j +
          (1 / 4 : ℂ) * T α j k β + (1 / 4 : ℂ) * T α β k j := by
    simp only [T, map_mul, map_add, map_div₀, map_one, map_ofNat, map_intCast, Complex.star_def,
      hA.swap_inner k β α j, hA.swap_outer α j k β, hA.swap_outer α β k j]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h2 : (∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k β α j) =
      ∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k j α β :=
    Finset.sum_congr rfl fun k _ ↦ by
      calc (∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k β α j)
        _ = ∑ α, ∑ j, ∑ β, (1 / 4 : ℂ) * T k β α j := Finset.sum_comm
        _ = ∑ α, ∑ β, ∑ j, (1 / 4 : ℂ) * T k β α j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ β, ∑ α, ∑ j, (1 / 4 : ℂ) * T k β α j := Finset.sum_comm
        _ = ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k j α β := rfl
  have h3 : (∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T α j k β) =
      ∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k j α β := by
    calc (∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T α j k β)
      _ = ∑ j, ∑ k, ∑ α, ∑ β, (1 / 4 : ℂ) * T α j k β := Finset.sum_comm
      _ = ∑ j, ∑ α, ∑ k, ∑ β, (1 / 4 : ℂ) * T α j k β :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ α, ∑ j, ∑ k, ∑ β, (1 / 4 : ℂ) * T α j k β := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k j α β := rfl
  have h4 : (∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T α β k j) =
      ∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k j α β := by
    calc (∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T α β k j)
      _ = ∑ j, ∑ k, ∑ α, ∑ β, (1 / 4 : ℂ) * T α β k j := Finset.sum_comm
      _ = ∑ j, ∑ α, ∑ k, ∑ β, (1 / 4 : ℂ) * T α β k j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ α, ∑ β, ∑ k, (1 / 4 : ℂ) * T α β k j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ α, ∑ j, ∑ β, ∑ k, (1 / 4 : ℂ) * T α β k j := Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ j, ∑ k, (1 / 4 : ℂ) * T α β k j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ k, ∑ j, (1 / 4 : ℂ) * T α β k j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k j α β := rfl
  rw [h2, h3, h4, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum :
      (∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k j α β) +
          (∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k j α β) +
          (∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k j α β) +
          (∑ k, ∑ j, ∑ α, ∑ β, (1 / 4 : ℂ) * T k j α β) =
        ∑ k, ∑ j, ∑ α, ∑ β, T k j α β := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  simpa only [← Finset.sum_add_distrib] using hsum.symm

private lemma symbol_viscous_coercive {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (ξ : Fin n → ℤ)
    {U : Fin n → ℂ} (hU : ∑ j : Fin n, (ξ j : ℂ) * U j = 0) :
    (1 / (2 * C_A)) * (2 * Real.pi) ^ 2 * intNormSq ξ * (∑ k : Fin n, ‖U k‖ ^ 2) ≤
      (∑ k : Fin n, star (U k) * symbolViscousVec A ξ U k).re := by
  let Z : Fin n → Fin n → ℂ := fun k α ↦ (1 / 2 : ℂ) * ((ξ α : ℂ) * U k + (ξ k : ℂ) * U α)
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k α ↦ (Z k α).re
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k α ↦ (Z k α).im
  have hZtrace : ∑ k : Fin n, Z k k = 0 := by
    rw [show ∑ k : Fin n, Z k k = ∑ k : Fin n, (ξ k : ℂ) * U k from
      Finset.sum_congr rfl fun k _ ↦ by simp [Z]; ring, hU]
  have hre_quad : (∑ k, star (U k) * symbolViscousVec A ξ U k).re =
      (4 * Real.pi ^ 2) * ((∑ k, ∑ j, ∑ α, ∑ β, A k j α β * X k α * X j β) +
        (∑ k, ∑ j, ∑ α, ∑ β, A k j α β * Y k α * Y j β)) := by
    rw [show (∑ k, star (U k) * symbolViscousVec A ξ U k) =
        ((4 * Real.pi ^ 2 : ℝ) : ℂ) * ∑ k, ∑ j, ∑ α, ∑ β,
          (A k j α β : ℂ) * ((ξ α : ℂ) * star (U k)) * ((ξ β : ℂ) * U j) from by
      simp only [symbolViscousVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by push_cast; ring,
      sum4_symm_quad hA ξ U, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    change ((A k j α β : ℂ) * star (Z k α) * Z j β).re =
      A k j α β * X k α * X j β + A k j α β * Y k α * Y j β
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, X, Y, Matrix.of_apply]
    ring
  have hZnorm : (∑ k, ∑ α, X k α ^ 2) + (∑ k, ∑ α, Y k α ^ 2) =
      (1 / 2 : ℝ) * intNormSq ξ * (∑ k : Fin n, ‖U k‖ ^ 2) := by
    have h1 : (∑ k, ∑ α, X k α ^ 2) + (∑ k, ∑ α, Y k α ^ 2) = ∑ k, ∑ α, ‖Z k α‖ ^ 2 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [X, Y, sq]
    have hZpt (k α : Fin n) : ‖Z k α‖ ^ 2 = (1 / 4 : ℝ) * ((ξ α : ℝ) ^ 2 * ‖U k‖ ^ 2) +
        (1 / 4 : ℝ) * ((ξ k : ℝ) ^ 2 * ‖U α‖ ^ 2) +
        (1 / 2 : ℝ) * (((ξ α : ℂ) * U k) * star ((ξ k : ℂ) * U α)).re := by
      have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [show Z k α = (1 / 2 : ℂ) * ((ξ α : ℂ) * U k + (ξ k : ℂ) * U α) from rfl,
        norm_mul, hhalf_norm, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      simp only [norm_mul, Complex.norm_intCast, mul_pow, sq_abs, Complex.star_def]
      ring
    have hcross :
        (∑ k, ∑ α, (1 / 2 : ℝ) * (((ξ α : ℂ) * U k) * star ((ξ k : ℂ) * U α)).re) = 0 := by
      have hterm (k α : Fin n) :
          (1 / 2 : ℝ) * (((ξ α : ℂ) * U k) * star ((ξ k : ℂ) * U α)).re =
            (1 / 2 : ℝ) * (((ξ k : ℂ) * U k) * star ((ξ α : ℂ) * U α)).re := by
        congr 1
        simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [show (∑ k : Fin n, ∑ α : Fin n,
          (1 / 2 : ℝ) * (((ξ α : ℂ) * U k) * star ((ξ k : ℂ) * U α)).re) =
          (1 / 2 : ℝ) * ((∑ k : Fin n, (ξ k : ℂ) * U k) *
            star (∑ α : Fin n, (ξ α : ℂ) * U α)).re by
        rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ hterm k α]
        calc (∑ k : Fin n, ∑ α : Fin n,
              (1 / 2 : ℝ) * (((ξ k : ℂ) * U k) * star ((ξ α : ℂ) * U α)).re)
          _ = (1 / 2 : ℝ) * ∑ k : Fin n, ∑ α : Fin n,
                (((ξ k : ℂ) * U k) * star ((ξ α : ℂ) * U α)).re := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
          _ = (1 / 2 : ℝ) * ((∑ k : Fin n, (ξ k : ℂ) * U k) *
                star (∑ α : Fin n, (ξ α : ℂ) * U α)).re := by
              congr 1; simp_rw [← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]]
      rw [hU, star_zero, MulZeroClass.mul_zero, Complex.zero_re, MulZeroClass.mul_zero]
    rw [h1]; simp_rw [hZpt, Finset.sum_add_distrib, hcross, add_zero]
    have hswap : (∑ k : Fin n, ∑ α : Fin n, (1 / 4 : ℝ) * ((ξ k : ℝ) ^ 2 * ‖U α‖ ^ 2)) =
        ∑ k : Fin n, ∑ α : Fin n, (1 / 4 : ℝ) * ((ξ α : ℝ) ^ 2 * ‖U k‖ ^ 2) :=
      Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib, intNormSq_def]
    calc
      (∑ k : Fin n, ((∑ α : Fin n, (1 / 4 : ℝ) * ((ξ α : ℝ) ^ 2 * ‖U k‖ ^ 2)) +
          ∑ α : Fin n, (1 / 4 : ℝ) * ((ξ α : ℝ) ^ 2 * ‖U k‖ ^ 2)))
        = ∑ k : Fin n, ∑ α : Fin n, (1 / 2 : ℝ) * ((ξ α : ℝ) ^ 2 * ‖U k‖ ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun α _ ↦ by ring
      _ = (1 / 2 : ℝ) * (∑ j : Fin n, (ξ j : ℝ) ^ 2) * (∑ k : Fin n, ‖U k‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum (a := (1 / 2 : ℝ)), Finset.sum_mul]
          exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hre_quad]
  have hXsym : X.IsSymm := by ext k α; simp [X, Z, add_comm]
  have hYsym : Y.IsSymm := by ext k α; simp [Y, Z, add_comm]
  have hXtr : Matrix.trace X = 0 := by
    have := congrArg Complex.re hZtrace; simpa [Matrix.trace, X] using this
  have hYtr : Matrix.trace Y = 0 := by
    have := congrArg Complex.im hZtrace; simpa [Matrix.trace, Y] using this
  have hellX := hEll.bound hXsym hXtr
  have hellY := hEll.bound hYsym hYtr
  have hpi : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  have hsum_xy : (1 / (2 * C_A)) * intNormSq ξ * (∑ k : Fin n, ‖U k‖ ^ 2) ≤
      (∑ k, ∑ j, ∑ α, ∑ β, A k j α β * X k α * X j β) +
        (∑ k, ∑ j, ∑ α, ∑ β, A k j α β * Y k α * Y j β) := by
    rw [show (1 / (2 * C_A)) * intNormSq ξ * (∑ k : Fin n, ‖U k‖ ^ 2) =
      (1 / C_A) * ((∑ k, ∑ α, X k α ^ 2) + (∑ k, ∑ α, Y k α ^ 2)) by rw [hZnorm]; ring]
    linarith
  nlinarith

private noncomputable def symbolDivFreeSubmodule (n : ℕ) (ξ : Fin n → ℤ) :
    Submodule ℂ (Fin n → ℂ) where
  carrier := {V : Fin n → ℂ | ∑ j : Fin n, (ξ j : ℂ) * V j = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change ∑ j : Fin n, (ξ j : ℂ) * (u j + v j) = 0
    simp only [_root_.mul_add, Finset.sum_add_distrib]
    change (∑ j : Fin n, (ξ j : ℂ) * u j) + (∑ j : Fin n, (ξ j : ℂ) * v j) = 0
    rw [hu, hv, add_zero]
  smul_mem' c {u} hu := by
    change ∑ j : Fin n, (ξ j : ℂ) * (c * u j) = 0
    rw [sum_xi_mul_const ξ c u, hu, MulZeroClass.mul_zero]

private noncomputable def symbolGalLinMap {n : ℕ} (A : ViscosityTensor n) (ξ : Fin n → ℤ) :
    symbolDivFreeSubmodule n ξ →ₗ[ℂ]
      (Fin (Module.finrank ℂ (symbolDivFreeSubmodule n ξ)) → ℂ) where
  toFun U i := ∑ k : Fin n, star ((Module.finBasis ℂ (symbolDivFreeSubmodule n ξ) i).1 k) *
    symbolViscousVec A ξ U.1 k
  map_add' U V := by
    ext i
    simp only [Submodule.coe_add, symbolViscousVec_add, Pi.add_apply, _root_.mul_add,
      Finset.sum_add_distrib]
  map_smul' c U := by
    ext i; simp only [SetLike.val_smul, symbolViscousVec_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma symbolGalLinMap_orth {n : ℕ} (A : ViscosityTensor n) (ξ : Fin n → ℤ)
    (U : symbolDivFreeSubmodule n ξ) (W : Fin n → ℂ)
    (hW : ∀ i, symbolGalLinMap A ξ U i =
      ∑ k : Fin n, star ((Module.finBasis ℂ (symbolDivFreeSubmodule n ξ) i).1 k) * W k)
    (V : symbolDivFreeSubmodule n ξ) :
    ∑ k : Fin n, star (V.1 k) * symbolViscousVec A ξ U.1 k = ∑ k : Fin n, star (V.1 k) * W k := by
  let e := Module.finBasis ℂ (symbolDivFreeSubmodule n ξ)
  have hV : V.1 = ∑ i, e.repr V i • (e i).1 := by
    have hr := congrArg Subtype.val (e.sum_repr V).symm
    simpa only [Finset.sum_apply, Submodule.coe_sum, SetLike.val_smul] using hr
  rw [hV]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul]
  rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : symbolGalLinMap A ξ U i =
      ∑ k : Fin n, star ((e i).1 k) * symbolViscousVec A ξ U.1 k := rfl
  have hterm : ∑ k : Fin n, star (e.repr V i) * star ((e i).1 k) * symbolViscousVec A ξ U.1 k =
      star (e.repr V i) * symbolGalLinMap A ξ U i := by
    rw [hi, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm2 : ∑ k : Fin n, star (e.repr V i) * star ((e i).1 k) * W k =
      star (e.repr V i) * ∑ k : Fin n, star ((e i).1 k) * W k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hterm, hterm2, hW i]

private lemma dot_conj_sum_eq_zero {n : ℕ} (ξ : Fin n → ℤ) {V : Fin n → ℂ}
    (hV : ∑ k : Fin n, (ξ k : ℂ) * V k = 0) (P : ℂ) :
    ∑ k : Fin n, star (V k) * ((2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * P) = 0 := by
  rw [show (∑ k : Fin n, star (V k) * ((2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * P)) =
    ((2 * Real.pi : ℂ) * Complex.I * P) * star (∑ k : Fin n, (ξ k : ℂ) * V k) from by
      simp only [star_sum, star_mul', map_intCast, Complex.star_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring, hV, star_zero, MulZeroClass.mul_zero]

private lemma symbolGalLinMap_bijective {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    Function.Bijective (symbolGalLinMap A ξ) := by
  have hinj : Function.Injective (symbolGalLinMap A ξ) := by
    rw [injective_iff_map_eq_zero]
    intro U hU
    have horth := symbolGalLinMap_orth A ξ U 0 (fun i ↦ by simpa using congrFun hU i) U
    simp only [Pi.zero_apply, MulZeroClass.mul_zero, Finset.sum_const_zero] at horth
    have hcoerc := symbol_viscous_coercive hA hEll ξ U.2; rw [horth, Complex.zero_re] at hcoerc
    have hpos : 0 < (1 / (2 * C_A)) * (2 * Real.pi) ^ 2 * intNormSq ξ := by
      have := hEll.pos; have := intNormSq_pos_of_ne_zero hξ; positivity
    have hsum_le : ∑ k : Fin n, ‖U.1 k‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hcoerc hpos
    ext k; have hk : ‖U.1 k‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖U.1 i‖) (Finset.mem_univ k)).trans hsum_le
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg (U.1 k)])
  have hdim : Module.finrank ℂ (symbolDivFreeSubmodule n ξ) =
      Module.finrank ℂ (Fin (Module.finrank ℂ (symbolDivFreeSubmodule n ξ)) → ℂ) := by
    simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

private noncomputable def symbolDivLift {n : ℕ} (ξ : Fin n → ℤ) (G : ℂ) : Fin n → ℂ :=
  fun j ↦ (ξ j : ℂ) * (G / ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ)))

/-- Explicit velocity component `\eqref{eq:mik22}` of the unique solution to
`StokesSymbolSystem A ξ U P F G` for `ξ ≠ 0`. -/
noncomputable def stokesSymbolSolU {n : ℕ} (A : ViscosityTensor n) {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0)
    (F : Fin n → ℂ) (G : ℂ) : Fin n → ℂ :=
  let Ug := symbolDivLift ξ G; let Ftilde : Fin n → ℂ := fun k ↦ F k - symbolViscousVec A ξ Ug k
  let e := Module.finBasis ℂ (symbolDivFreeSubmodule n ξ)
  let rhs : Fin (Module.finrank ℂ (symbolDivFreeSubmodule n ξ)) → ℂ :=
    fun i ↦ ∑ k : Fin n, star ((e i).1 k) * Ftilde k
  ((Equiv.ofBijective (symbolGalLinMap A ξ) (symbolGalLinMap_bijective hA hEll hξ)).symm rhs).1 + Ug

/-- Explicit pressure component `\eqref{eq:mik22}` of the unique solution to
`StokesSymbolSystem A ξ U P F G` for `ξ ≠ 0`. -/
noncomputable def stokesSymbolSolP {n : ℕ} (A : ViscosityTensor n) {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0)
    (F : Fin n → ℂ) (G : ℂ) : ℂ :=
  let U := stokesSymbolSolU A hA hEll hξ F G
  (∑ k : Fin n, (ξ k : ℂ) * (F k - symbolViscousVec A ξ U k)) /
    ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ))

/-- Existence: `(stokesSymbolSolU, stokesSymbolSolP)` solves `StokesSymbolSystem A ξ · · F G`. -/
theorem stokesSymbolSystem_sol {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0)
    (F : Fin n → ℂ) (G : ℂ) :
    StokesSymbolSystem A ξ (stokesSymbolSolU A hA hEll hξ F G)
      (stokesSymbolSolP A hA hEll hξ F G) F G := by
  have hnorm_ne : (intNormSq ξ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (intNormSq_pos_of_ne_zero hξ).ne'
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (mul_pos two_pos Real.pi_pos).ne'
  have hden_ne : (2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2pi_ne Complex.I_ne_zero) hnorm_ne
  let Ug := symbolDivLift ξ G; let Ftilde : Fin n → ℂ := fun k ↦ F k - symbolViscousVec A ξ Ug k
  let e := Module.finBasis ℂ (symbolDivFreeSubmodule n ξ)
  let rhs : Fin (Module.finrank ℂ (symbolDivFreeSubmodule n ξ)) → ℂ :=
    fun i ↦ ∑ k : Fin n, star ((e i).1 k) * Ftilde k
  let equiv := Equiv.ofBijective (symbolGalLinMap A ξ) (symbolGalLinMap_bijective hA hEll hξ)
  let U0 := equiv.symm rhs
  have hdiv_Ug : ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * Ug j = G := by
    rw [show (∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * Ug j) =
        ((2 * Real.pi : ℂ) * Complex.I) * (∑ j : Fin n, (ξ j : ℂ) * (ξ j : ℂ)) *
          (G / ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ))) from by
      simp only [Ug, symbolDivLift, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring, sum_xi_sq_cast]
    have hmul : (2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ) *
        (G / ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ))) = G :=
      mul_div_cancel₀ _ hden_ne
    simpa only [_root_.mul_assoc] using hmul
  have hdiv_U0 : ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * U0.1 j = 0 := by
    rw [sum_const_mul4, U0.2, MulZeroClass.mul_zero]
  have heq2 : ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
      (stokesSymbolSolU A hA hEll hξ F G j) = G := by
    change ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (U0.1 + Ug) j = G
    simp only [Pi.add_apply, _root_.mul_add, Finset.sum_add_distrib, hdiv_U0, hdiv_Ug, zero_add]
  let R : Fin n → ℂ := fun k ↦ F k - symbolViscousVec A ξ (stokesSymbolSolU A hA hEll hξ F G) k
  have hR_orth : ∀ V : symbolDivFreeSubmodule n ξ, ∑ k : Fin n, star (V.1 k) * R k = 0 := by
    intro V; have horth := symbolGalLinMap_orth A ξ U0 Ftilde
      (fun i ↦ congrFun (equiv.apply_symm_apply rhs) i) V
    rw [show R = fun k ↦ Ftilde k - symbolViscousVec A ξ U0.1 k from by
      ext k; change F k - symbolViscousVec A ξ (U0.1 + Ug) k = _
      simp [Ftilde, symbolViscousVec_add, sub_sub, add_comm]]
    simp only [_root_.mul_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.2 horth.symm
  let V : Fin n → ℂ := fun k ↦
    R k - (2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * stokesSymbolSolP A hA hEll hξ F G
  have hV_mem : V ∈ symbolDivFreeSubmodule n ξ := by
    change ∑ k : Fin n, (ξ k : ℂ) * V k = 0
    rw [show (∑ k : Fin n, (ξ k : ℂ) * V k) = (∑ k : Fin n, (ξ k : ℂ) * R k) -
        ((2 * Real.pi : ℂ) * Complex.I * (∑ k : Fin n, (ξ k : ℂ) * (ξ k : ℂ))) *
          stokesSymbolSolP A hA hEll hξ F G from by
      simp only [V, R, _root_.mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring, sum_xi_sq_cast]
    dsimp only [stokesSymbolSolP]; rw [mul_div_cancel₀ _ hden_ne, sub_self]
  have hV_norm_zero : ∑ k : Fin n, ‖V k‖ ^ 2 = 0 := by
    have h1 : (∑ k : Fin n, star (V k) * V k) = 0 := by
      simp only [V, _root_.mul_sub, Finset.sum_sub_distrib, hR_orth ⟨V, hV_mem⟩,
        dot_conj_sum_eq_zero ξ hV_mem _, sub_zero]
    have hcast : ((∑ k : Fin n, ‖V k‖ ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast; rw [← h1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        Complex.star_def, _root_.mul_comm]
    exact Complex.ofReal_eq_zero.1 hcast
  refine ⟨fun k ↦ ?_, heq2⟩
  have hk : ‖V k‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖V i‖) (Finset.mem_univ k)).trans hV_norm_zero.le
  have hRk : R k = (2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * stokesSymbolSolP A hA hEll hξ F G :=
    sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (V k)]))
  dsimp only [R, symbolViscousVec] at hRk; rw [← hRk]; ring

/-- Uniqueness of solutions to `StokesSymbolSystem A ξ U P F G` for `ξ ≠ 0`. -/
theorem stokesSymbolSystem_unique {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0)
    {U : Fin n → ℂ} {P : ℂ} {F : Fin n → ℂ} {G : ℂ}
    (h : StokesSymbolSystem A ξ U P F G) :
    U = stokesSymbolSolU A hA hEll hξ F G ∧ P = stokesSymbolSolP A hA hEll hξ F G := by
  have hsol := stokesSymbolSystem_sol hA hEll hξ F G
  let dU : Fin n → ℂ := U - stokesSymbolSolU A hA hEll hξ F G
  let dP : ℂ := P - stokesSymbolSolP A hA hEll hξ F G
  have heq1 (k : Fin n) :
      symbolViscousVec A ξ dU k + (2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * dP = 0 := by
    have h1 := congrArg₂ (· - ·) (h.1 k) (hsol.1 k); simp only [sub_self] at h1; rw [← h1]
    simp only [dU, dP, symbolViscousVec, Pi.sub_apply, _root_.mul_sub, Finset.sum_sub_distrib]
    ring
  have hdiv_dU : ∑ j : Fin n, (ξ j : ℂ) * dU j = 0 := by
    have h2 := congrArg₂ (· - ·) h.2 hsol.2
    simp only [sub_self, ← Finset.sum_sub_distrib, ← _root_.mul_sub] at h2
    have hfactor :
        (∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
          (U j - stokesSymbolSolU A hA hEll hξ F G j)) =
          ((2 * Real.pi : ℂ) * Complex.I) * ∑ j : Fin n, (ξ j : ℂ) * dU j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [dU, Pi.sub_apply]; ring
    rw [hfactor] at h2
    have h2pi_c : (2 * Real.pi : ℂ) ≠ 0 := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.2 (mul_pos two_pos Real.pi_pos).ne'
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero h2pi_c Complex.I_ne_zero)
  have hinner_zero : ∑ k : Fin n, star (dU k) * symbolViscousVec A ξ dU k = 0 := by
    have hsum := Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦
      show star (dU k) * (symbolViscousVec A ξ dU k +
        (2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * dP) = 0 from by
          rw [heq1 k, MulZeroClass.mul_zero]
    simpa only [_root_.mul_add, Finset.sum_add_distrib, dot_conj_sum_eq_zero ξ hdiv_dU dP, add_zero]
      using hsum
  have hcoerc := symbol_viscous_coercive hA hEll ξ hdiv_dU
  rw [hinner_zero, Complex.zero_re] at hcoerc
  have hpos : 0 < (1 / (2 * C_A)) * (2 * Real.pi) ^ 2 * intNormSq ξ := by
    have := hEll.pos; have := intNormSq_pos_of_ne_zero hξ; positivity
  have hsum_le : ∑ k : Fin n, ‖dU k‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hcoerc hpos
  have hdU : dU = 0 := by
    ext k; have hk : ‖dU k‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖dU i‖) (Finset.mem_univ k)).trans hsum_le
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg (dU k)])
  have hdP : dP = 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hξ; have h1 := heq1 k; rw [hdU] at h1
    simp only [symbolViscousVec, Pi.zero_apply, MulZeroClass.mul_zero, Finset.sum_const_zero,
      zero_add] at h1
    have h2pi_c : (2 * Real.pi : ℂ) ≠ 0 := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.2 (mul_pos two_pos Real.pi_pos).ne'
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero
      (mul_ne_zero h2pi_c Complex.I_ne_zero)
      (Int.cast_ne_zero.2 hk))
  exact ⟨sub_eq_zero.1 hdU, sub_eq_zero.1 hdP⟩

/-- Negated-wavevector / complex-conjugate symmetry of `stokesSymbolSolU`. -/
theorem stokesSymbolSolU_conj {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0)
    (F : Fin n → ℂ) (G : ℂ) :
    stokesSymbolSolU A hA hEll (neg_ne_zero.2 hξ) (fun k ↦ star (F k)) (star G) =
      fun j ↦ star (stokesSymbolSolU A hA hEll hξ F G j) :=
  ((stokesSymbolSystem_unique hA hEll (neg_ne_zero.2 hξ)
    (stokesSymbolSystem_sol hA hEll hξ F G).conj).1).symm

/-- Negated-wavevector / complex-conjugate symmetry of `stokesSymbolSolP`. -/
theorem stokesSymbolSolP_conj {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0)
    (F : Fin n → ℂ) (G : ℂ) :
    stokesSymbolSolP A hA hEll (neg_ne_zero.2 hξ) (fun k ↦ star (F k)) (star G) =
      star (stokesSymbolSolP A hA hEll hξ F G) :=
  ((stokesSymbolSystem_unique hA hEll (neg_ne_zero.2 hξ)
    (stokesSymbolSystem_sol hA hEll hξ F G).conj).2).symm

private lemma abs_sum_xi_mul_le {n : ℕ} (ξ : Fin n → ℤ) (V : Fin n → ℂ) :
    ‖∑ k : Fin n, (ξ k : ℂ) * V k‖ ≤
      Real.sqrt (intNormSq ξ) * Real.sqrt (∑ k : Fin n, ‖V k‖ ^ 2) := by
  have h1 : ‖∑ k : Fin n, (ξ k : ℂ) * V k‖ ≤ ∑ k : Fin n, |(ξ k : ℝ)| * ‖V k‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, Complex.norm_intCast])
  simpa [intNormSq_def, sq_abs] using h1.trans
    (Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n)) (fun k ↦ |(ξ k : ℝ)|)
      (fun k ↦ ‖V k‖))

private lemma norm_symbolViscousVec_l2_le {n : ℕ} (A : ViscosityTensor n) (ξ : Fin n → ℤ)
    (U : Fin n → ℂ) :
    Real.sqrt (∑ k : Fin n, ‖symbolViscousVec A ξ U k‖ ^ 2) ≤
      (2 * Real.pi) ^ 2 * (n : ℝ) ^ 2 * tensorNorm A * intNormSq ξ *
        Real.sqrt (∑ j : Fin n, ‖U j‖ ^ 2) := by
  have hsum_xi : ∑ α : Fin n, |(ξ α : ℝ)| ≤ Real.sqrt (n : ℝ) * Real.sqrt (intNormSq ξ) := by
    simpa [intNormSq_def, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt
      (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) (fun α ↦ |(ξ α : ℝ)|)
  have hsum_U : ∑ j : Fin n, ‖U j‖ ≤ Real.sqrt (n : ℝ) * Real.sqrt (∑ j : Fin n, ‖U j‖ ^ 2) := by
    simpa using Real.sum_mul_le_sqrt_mul_sqrt
      (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖U j‖)
  have hcomp (k : Fin n) : ‖symbolViscousVec A ξ U k‖ ≤
      (2 * Real.pi) ^ 2 * tensorNorm A * (n : ℝ) * Real.sqrt (n : ℝ) * intNormSq ξ *
        Real.sqrt (∑ j : Fin n, ‖U j‖ ^ 2) := by
    have htri : ‖symbolViscousVec A ξ U k‖ ≤ (2 * Real.pi) ^ 2 * tensorNorm A *
        (∑ α : Fin n, |(ξ α : ℝ)|) * (∑ β : Fin n, |(ξ β : ℝ)|) * (∑ j : Fin n, ‖U j‖) := by
      have h1 : ‖symbolViscousVec A ξ U k‖ ≤ ∑ j, ∑ α, ∑ β,
          (2 * Real.pi) ^ 2 * tensorNorm A * |(ξ α : ℝ)| * |(ξ β : ℝ)| * ‖U j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)))
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_intCast, Complex.norm_pow, abs_of_pos Real.pi_pos]
        have hA_le := abs_apply_le_tensorNorm A k j α β
        have hbound : |A k j α β| * (4 * Real.pi ^ 2 * |(ξ α : ℝ)| * |(ξ β : ℝ)| * ‖U j‖) ≤
            tensorNorm A * (4 * Real.pi ^ 2 * |(ξ α : ℝ)| * |(ξ β : ℝ)| * ‖U j‖) :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
        have hEq1 : 4 * Real.pi ^ 2 * |(ξ α : ℝ)| * |A k j α β| * |(ξ β : ℝ)| * ‖U j‖ =
            |A k j α β| * (4 * Real.pi ^ 2 * |(ξ α : ℝ)| * |(ξ β : ℝ)| * ‖U j‖) := by ring
        have hEq2 : tensorNorm A * (4 * Real.pi ^ 2 * |(ξ α : ℝ)| * |(ξ β : ℝ)| * ‖U j‖) =
            (2 * Real.pi) ^ 2 * tensorNorm A * |(ξ α : ℝ)| * |(ξ β : ℝ)| * ‖U j‖ := by ring
        exact hEq1.le.trans (hbound.trans_eq hEq2)
      refine h1.trans_eq ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    have := tensorNorm_nonneg A
    refine htri.trans ((by gcongr : (2 * Real.pi) ^ 2 * tensorNorm A * (∑ α, |(ξ α : ℝ)|) *
        (∑ β, |(ξ β : ℝ)|) * (∑ j, ‖U j‖) ≤ (2 * Real.pi) ^ 2 * tensorNorm A *
          (Real.sqrt (n : ℝ) * Real.sqrt (intNormSq ξ)) *
          (Real.sqrt (n : ℝ) * Real.sqrt (intNormSq ξ)) *
          (Real.sqrt (n : ℝ) * Real.sqrt (∑ j : Fin n, ‖U j‖ ^ 2))).trans_eq ?_)
    have hsq_n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hsq_xi := Real.mul_self_sqrt (intNormSq_nonneg ξ)
    calc _ = (2 * Real.pi) ^ 2 * tensorNorm A * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
              (Real.sqrt (intNormSq ξ) * Real.sqrt (intNormSq ξ)) *
              Real.sqrt (n : ℝ) * Real.sqrt (∑ j : Fin n, ‖U j‖ ^ 2) := by ring
      _ = _ := by rw [hsq_n, hsq_xi]; ring
  set B : ℝ := (2 * Real.pi) ^ 2 * tensorNorm A * (n : ℝ) * Real.sqrt (n : ℝ) * intNormSq ξ *
    Real.sqrt (∑ j : Fin n, ‖U j‖ ^ 2)
  have hB : 0 ≤ B := by
    have hA_nn := tensorNorm_nonneg A; have hxi_nn := intNormSq_nonneg ξ; positivity
  refine Real.sqrt_le_iff.2 ⟨by
    have hA_nn := tensorNorm_nonneg A; have hxi_nn := intNormSq_nonneg ξ; positivity, ?_⟩
  refine (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp k) 2).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B]
  calc _ = (Real.sqrt (n : ℝ) ^ 2) * ((2 * Real.pi) ^ 2 * tensorNorm A * (n : ℝ) * intNormSq ξ *
            Real.sqrt (∑ j : Fin n, ‖U j‖ ^ 2)) ^ 2 * (n : ℝ) := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- Babuška–Brezzi symbol estimate `\eqref{eq:mik23}` (with `n^2` factor for the entrywise
max-norm `tensorNorm A`) for `stokesSymbolSolU`. -/
theorem norm_stokesSymbolSolU_le {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0)
    (F : Fin n → ℂ) (G : ℂ) :
    Real.sqrt (∑ j : Fin n, ‖stokesSymbolSolU A hA hEll hξ F G j‖ ^ 2) ≤
      (2 * C_A) * (Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) / ((2 * Real.pi) ^ 2 * intNormSq ξ)) +
        (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) *
          (‖G‖ / (2 * Real.pi * Real.sqrt (intNormSq ξ))) := by
  have hCA : 0 < C_A := hEll.pos; have hxi_pos : 0 < intNormSq ξ := intNormSq_pos_of_ne_zero hξ
  have hsq_xi : Real.sqrt (intNormSq ξ) ^ 2 = intNormSq ξ := Real.sq_sqrt hxi_pos.le
  let Ug := symbolDivLift ξ G; let Ftilde : Fin n → ℂ := fun k ↦ F k - symbolViscousVec A ξ Ug k
  let e := Module.finBasis ℂ (symbolDivFreeSubmodule n ξ)
  let rhs : Fin (Module.finrank ℂ (symbolDivFreeSubmodule n ξ)) → ℂ :=
    fun i ↦ ∑ k : Fin n, star ((e i).1 k) * Ftilde k
  let equiv := Equiv.ofBijective (symbolGalLinMap A ξ) (symbolGalLinMap_bijective hA hEll hξ)
  let U0 := equiv.symm rhs
  have hUg_norm :
      Real.sqrt (∑ j : Fin n, ‖Ug j‖ ^ 2) = ‖G‖ / (2 * Real.pi * Real.sqrt (intNormSq ξ)) := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
    have hnorm_sum :
        ∑ j : Fin n, ‖Ug j‖ ^ 2 = intNormSq ξ * (‖G‖ / (2 * Real.pi * intNormSq ξ)) ^ 2 := by
      simp only [Ug, symbolDivLift, intNormSq_def, norm_mul, norm_div, Complex.norm_intCast,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I, mul_one, mul_pow, sq_abs]
      rw [← Finset.sum_mul]
      congr 1; congr 1
      have hpos : 0 < ∑ j : Fin n, (ξ j : ℝ) ^ 2 := by simpa [intNormSq_def] using hxi_pos
      rw [abs_of_pos hpos]
    rw [hnorm_sum]
    have hsq_pos : 0 < Real.sqrt (intNormSq ξ) := Real.sqrt_pos.2 hxi_pos
    calc intNormSq ξ * (‖G‖ / (2 * Real.pi * intNormSq ξ)) ^ 2
      _ = ‖G‖ ^ 2 / ((2 : ℝ) ^ 2 * Real.pi ^ 2 * intNormSq ξ) := by
          field_simp [Real.pi_pos.ne', hxi_pos.ne']
      _ = ‖G‖ ^ 2 / ((2 : ℝ) ^ 2 * Real.pi ^ 2 * Real.sqrt (intNormSq ξ) ^ 2) := by rw [hsq_xi]
      _ = (‖G‖ / (2 * Real.pi * Real.sqrt (intNormSq ξ))) ^ 2 := by ring
  have hU0_norm : Real.sqrt (∑ j : Fin n, ‖U0.1 j‖ ^ 2) ≤
      (2 * C_A) *
        (Real.sqrt (∑ k : Fin n, ‖Ftilde k‖ ^ 2) / ((2 * Real.pi) ^ 2 * intNormSq ξ)) := by
    have horth := symbolGalLinMap_orth A ξ U0 Ftilde
      (fun i ↦ congrFun (equiv.apply_symm_apply rhs) i) U0
    have hcoerc := symbol_viscous_coercive hA hEll ξ U0.2; rw [horth] at hcoerc
    have hcs : (∑ k : Fin n, star (U0.1 k) * Ftilde k).re ≤
        Real.sqrt (∑ k : Fin n, ‖U0.1 k‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖Ftilde k‖ ^ 2) := by
      rw [Complex.re_sum]
      refine (Finset.sum_le_sum fun k _ ↦ (Complex.re_le_norm _).trans (by simp)).trans
        (Real.sum_mul_le_sqrt_mul_sqrt _ (fun k ↦ ‖U0.1 k‖) (fun k ↦ ‖Ftilde k‖))
    set a := Real.sqrt (∑ j : Fin n, ‖U0.1 j‖ ^ 2)
    set b := Real.sqrt (∑ k : Fin n, ‖Ftilde k‖ ^ 2)
    set c := (1 / (2 * C_A)) * (2 * Real.pi) ^ 2 * intNormSq ξ; have hc : 0 < c := by positivity
    have hquad : c * a ^ 2 ≤ a * b := by
      have h2 := hcoerc.trans hcs
      have ha2 : a ^ 2 = ∑ k : Fin n, ‖U0.1 k‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [← ha2] at h2
      exact h2
    have ha_le : a ≤ b / c := by
      rcases eq_or_lt_of_le (Real.sqrt_nonneg _ : 0 ≤ a) with ha0 | hapos
      · rw [show a = 0 from ha0.symm]; exact div_nonneg (Real.sqrt_nonneg _) hc.le
      · rw [le_div_iff₀ hc]; nlinarith
    refine ha_le.trans_eq ?_; dsimp only [b, c]; field_simp [hCA.ne', Real.pi_pos.ne', hxi_pos.ne']
  have hFtilde_norm : Real.sqrt (∑ k : Fin n, ‖Ftilde k‖ ^ 2) ≤
      Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) + 2 * Real.pi * (n : ℝ) ^ 2 * tensorNorm A *
        Real.sqrt (intNormSq ξ) * ‖G‖ := by
    have htri : Real.sqrt (∑ k : Fin n, ‖Ftilde k‖ ^ 2) ≤ Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) +
        Real.sqrt (∑ k : Fin n, ‖symbolViscousVec A ξ Ug k‖ ^ 2) := by
      simpa [Ftilde, sub_eq_add_neg] using sqrt_sum_add_le F (fun k ↦ -symbolViscousVec A ξ Ug k)
    have hvisc : Real.sqrt (∑ k : Fin n, ‖symbolViscousVec A ξ Ug k‖ ^ 2) ≤
        2 * Real.pi * (n : ℝ) ^ 2 * tensorNorm A * Real.sqrt (intNormSq ξ) * ‖G‖ := by
      refine (norm_symbolViscousVec_l2_le A ξ Ug).trans_eq ?_
      rw [hUg_norm]
      set r := Real.sqrt (intNormSq ξ)
      have hr_pos : 0 < r := Real.sqrt_pos.2 hxi_pos
      have hr2 : intNormSq ξ = r ^ 2 := hsq_xi.symm
      rw [hr2]
      field_simp [Real.pi_pos.ne', hr_pos.ne']
    linarith
  have hpi_xi : 0 < (2 * Real.pi) ^ 2 * intNormSq ξ := by positivity
  have hcomb :
      (2 * C_A) * (Real.sqrt (∑ k : Fin n, ‖Ftilde k‖ ^ 2) / ((2 * Real.pi) ^ 2 * intNormSq ξ)) +
          ‖G‖ / (2 * Real.pi * Real.sqrt (intNormSq ξ)) ≤
        (2 * C_A) * (Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) / ((2 * Real.pi) ^ 2 * intNormSq ξ)) +
          (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) *
            (‖G‖ / (2 * Real.pi * Real.sqrt (intNormSq ξ))) := by
    have hstep := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hFtilde_norm hpi_xi.le) (by positivity : 0 ≤ 2 * C_A)
    have hsimp : (2 * C_A) * ((Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) +
        2 * Real.pi * (n : ℝ) ^ 2 * tensorNorm A * Real.sqrt (intNormSq ξ) * ‖G‖) /
          ((2 * Real.pi) ^ 2 * intNormSq ξ)) +
        ‖G‖ / (2 * Real.pi * Real.sqrt (intNormSq ξ)) =
        (2 * C_A) * (Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) / ((2 * Real.pi) ^ 2 * intNormSq ξ)) +
          (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) *
            (‖G‖ / (2 * Real.pi * Real.sqrt (intNormSq ξ))) := by
      set r := Real.sqrt (intNormSq ξ)
      have hr_pos : 0 < r := Real.sqrt_pos.2 hxi_pos
      have hr2 : intNormSq ξ = r ^ 2 := hsq_xi.symm
      rw [hr2]
      field_simp [Real.pi_pos.ne', hr_pos.ne']; ring
    linarith
  exact (sqrt_sum_add_le U0.1 Ug).trans ((add_le_add hU0_norm hUg_norm.le).trans hcomb)

/-- Babuška–Brezzi symbol estimate `\eqref{eq:mik24}` (with `n^2` factor for the entrywise
max-norm `tensorNorm A`) for `stokesSymbolSolP`. -/
theorem norm_stokesSymbolSolP_le {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0)
    (F : Fin n → ℂ) (G : ℂ) :
    ‖stokesSymbolSolP A hA hEll hξ F G‖ ≤
      (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) *
          (Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) / (2 * Real.pi * Real.sqrt (intNormSq ξ))) +
        ((n : ℝ) ^ 2 * tensorNorm A * (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A)) * ‖G‖ := by
  have hCA : 0 < C_A := hEll.pos; have hA_nn : 0 ≤ tensorNorm A := tensorNorm_nonneg A
  have hxi_pos : 0 < intNormSq ξ := intNormSq_pos_of_ne_zero hξ
  have hsq_xi : Real.sqrt (intNormSq ξ) ^ 2 = intNormSq ξ := Real.sq_sqrt hxi_pos.le
  let U := stokesSymbolSolU A hA hEll hξ F G
  have hnum : ‖∑ k : Fin n, (ξ k : ℂ) * (F k - symbolViscousVec A ξ U k)‖ ≤
      Real.sqrt (intNormSq ξ) * (Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) +
        Real.sqrt (∑ k : Fin n, ‖symbolViscousVec A ξ U k‖ ^ 2)) := by
    have hsub : (∑ k : Fin n, (ξ k : ℂ) * (F k - symbolViscousVec A ξ U k)) =
        (∑ k : Fin n, (ξ k : ℂ) * F k) -
          (∑ k : Fin n, (ξ k : ℂ) * symbolViscousVec A ξ U k) := by
      simp only [_root_.mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    have h1 := norm_sub_le (∑ k, (ξ k : ℂ) * F k) (∑ k, (ξ k : ℂ) * symbolViscousVec A ξ U k)
    have h2 := abs_sum_xi_mul_le ξ F
    have h3 := abs_sum_xi_mul_le ξ (symbolViscousVec A ξ U)
    nlinarith [Real.sqrt_nonneg (intNormSq ξ)]
  have hP_norm : ‖stokesSymbolSolP A hA hEll hξ F G‖ ≤
      (Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) +
        Real.sqrt (∑ k : Fin n, ‖symbolViscousVec A ξ U k‖ ^ 2)) /
        (2 * Real.pi * Real.sqrt (intNormSq ξ)) := by
    have hden_norm : ‖(2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ)‖ =
        2 * Real.pi * intNormSq ξ := by
      rw [norm_mul, norm_mul,
        show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (mul_pos two_pos Real.pi_pos), Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxi_pos]
    dsimp only [stokesSymbolSolP]
    rw [norm_div, hden_norm, div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq ?_
    calc _ = (Real.sqrt (intNormSq ξ) ^ 2) * (Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) +
              Real.sqrt (∑ k : Fin n, ‖symbolViscousVec A ξ U k‖ ^ 2)) * (2 * Real.pi) := by ring
      _ = _ := by rw [hsq_xi]; ring
  have hvisc_comb := (norm_symbolViscousVec_l2_le A ξ U).trans
    (mul_le_mul_of_nonneg_left (norm_stokesSymbolSolU_le hA hEll hξ F G) (by positivity))
  have hstep : (Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) +
      Real.sqrt (∑ k : Fin n, ‖symbolViscousVec A ξ U k‖ ^ 2)) /
      (2 * Real.pi * Real.sqrt (intNormSq ξ)) ≤
      (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) *
          (Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2) / (2 * Real.pi * Real.sqrt (intNormSq ξ))) +
        ((n : ℝ) ^ 2 * tensorNorm A * (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A)) * ‖G‖ := by
    have hdiv := div_le_div_of_nonneg_right
      (add_le_add (le_refl (Real.sqrt (∑ k : Fin n, ‖F k‖ ^ 2))) hvisc_comb)
      (by positivity : 0 ≤ 2 * Real.pi * Real.sqrt (intNormSq ξ))
    refine hdiv.trans_eq ?_
    set r := Real.sqrt (intNormSq ξ)
    have hr_pos : 0 < r := Real.sqrt_pos.2 hxi_pos
    have hr2 : intNormSq ξ = r ^ 2 := hsq_xi.symm
    rw [hr2]
    field_simp [Real.pi_pos.ne', hr_pos.ne']; ring
  exact hP_norm.trans hstep

end SymbolSystem

section IsotropicRemark

/-- **Remark 1** (``, `\eqref{eq:mik25}`–`\eqref{eq:mik28}`): for the isotropic
Lamé viscosity tensor `isotropicTensor n lam mu` with `0 < mu` and `ξ ≠ 0`, `StokesSymbolSystem`
holds if and only if `P` and `U` are given by the explicit closed-form formulas
`\eqref{eq:mik27}` and `\eqref{eq:mik28}`. -/
theorem isotropic_stokesSymbolSystem_iff {n : ℕ} (lam : ℝ) {mu : ℝ} (hmu : 0 < mu)
    {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) (U : Fin n → ℂ) (P : ℂ) (F : Fin n → ℂ) (G : ℂ) :
    StokesSymbolSystem (isotropicTensor n lam mu) ξ U P F G ↔
      P = (∑ k : Fin n, (ξ k : ℂ) * F k) /
            ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ)) +
          ((lam + 2 * mu : ℝ) : ℂ) * G ∧
      ∀ j : Fin n,
        U j = (1 / ((4 * Real.pi ^ 2 * mu * intNormSq ξ : ℝ) : ℂ)) *
            (F j - (ξ j : ℂ) * ((∑ k : Fin n, (ξ k : ℂ) * F k) / (intNormSq ξ : ℂ))) +
          (ξ j : ℂ) * (G / ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ))) := by
  have hxi_pos : 0 < intNormSq ξ := intNormSq_pos_of_ne_zero hξ
  have hnorm_ne : (intNormSq ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hxi_pos.ne'
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (mul_pos two_pos Real.pi_pos).ne'
  have hmu_ne : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hmu.ne'
  have hiso_vec (V : Fin n → ℂ) (k : Fin n) :
      symbolViscousVec (isotropicTensor n lam mu) ξ V k = (4 * Real.pi ^ 2 : ℂ) *
        (((lam + mu : ℝ) : ℂ) * (ξ k : ℂ) * (∑ j : Fin n, (ξ j : ℂ) * V j) +
          (mu : ℂ) * (intNormSq ξ : ℂ) * V k) := by
    dsimp only [symbolViscousVec]
    have hterm (j α β : Fin n) :
        (4 * Real.pi ^ 2 : ℂ) * (ξ α : ℂ) * (isotropicTensor n lam mu k j α β : ℂ) *
          (ξ β : ℂ) * V j =
          (if k = α then if j = β then
            (4 * Real.pi ^ 2 : ℂ) * (lam : ℂ) * (ξ α : ℂ) * (ξ β : ℂ) * V j else 0 else 0) +
          (if α = j then if β = k then
            (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ α : ℂ) * (ξ β : ℂ) * V j else 0 else 0) +
          (if k = j then if α = β then
            (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ α : ℂ) * (ξ β : ℂ) * V j else 0 else 0) := by
      simp only [isotropicTensor_def, Complex.ofReal_add, Complex.ofReal_mul,
        apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ j, ∑ α, ∑ β, if k = α then if j = β then
        (4 * Real.pi ^ 2 : ℂ) * (lam : ℂ) * (ξ α : ℂ) * (ξ β : ℂ) * V j else 0 else 0) =
        (4 * Real.pi ^ 2 : ℂ) * (lam : ℂ) * (ξ k : ℂ) * ∑ j : Fin n, (ξ j : ℂ) * V j := by
      rw [Finset.sum_comm]
      have hα : ∀ α : Fin n, (∑ j : Fin n, ∑ β : Fin n, if k = α then if j = β then
          (4 * Real.pi ^ 2 : ℂ) * (lam : ℂ) * (ξ α : ℂ) * (ξ β : ℂ) * V j else 0 else 0) =
          if k = α then ∑ j : Fin n,
            (4 * Real.pi ^ 2 : ℂ) * (lam : ℂ) * (ξ α : ℂ) * (ξ j : ℂ) * V j else 0 := by
        intro α; by_cases h : k = α
        · subst h; simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ]
        · simp [h]
      simp_rw [hα, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ j, ∑ α, ∑ β, if α = j then if β = k then
        (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ α : ℂ) * (ξ β : ℂ) * V j else 0 else 0) =
        (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ k : ℂ) * ∑ j : Fin n, (ξ j : ℂ) * V j := by
      have hj (j : Fin n) : (∑ α : Fin n, ∑ β : Fin n, if α = j then if β = k then
          (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ α : ℂ) * (ξ β : ℂ) * V j else 0 else 0) =
          (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ k : ℂ) * ((ξ j : ℂ) * V j) := by
        have hα (α : Fin n) : (∑ β : Fin n, if α = j then if β = k then
            (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ α : ℂ) * (ξ β : ℂ) * V j else 0 else 0) =
            if α = j then
              (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ α : ℂ) * (ξ k : ℂ) * V j else 0 := by
          by_cases h : α = j
          · subst h; simp only [ite_true, Finset.sum_ite_eq', Finset.mem_univ]
          · simp [h]
        simp_rw [hα, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      simp_rw [hj, ← Finset.mul_sum]
    have h3 : (∑ j, ∑ α, ∑ β, if k = j then if α = β then
        (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ α : ℂ) * (ξ β : ℂ) * V j else 0 else 0) =
        (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (intNormSq ξ : ℂ) * V k := by
      have hj (j : Fin n) : (∑ α : Fin n, ∑ β : Fin n, if k = j then if α = β then
          (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ α : ℂ) * (ξ β : ℂ) * V j else 0 else 0) =
          if k = j then ∑ α : Fin n,
            (4 * Real.pi ^ 2 : ℂ) * (mu : ℂ) * (ξ α : ℂ) * (ξ α : ℂ) * V j else 0 := by
        by_cases h : k = j
        · subst h; simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ]
        · simp [h]
      simp_rw [hj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← sum_xi_sq_cast, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [h1, h2, h3, Complex.ofReal_add]; ring
  let P0 : ℂ := (∑ k : Fin n, (ξ k : ℂ) * F k) /
    ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ)) + ((lam + 2 * mu : ℝ) : ℂ) * G
  let U0 : Fin n → ℂ := fun j ↦ (1 / ((4 * Real.pi ^ 2 * mu * intNormSq ξ : ℝ) : ℂ)) *
      (F j - (ξ j : ℂ) * ((∑ k : Fin n, (ξ k : ℂ) * F k) / (intNormSq ξ : ℂ))) +
    (ξ j : ℂ) * (G / ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ)))
  have hsol0 : StokesSymbolSystem (isotropicTensor n lam mu) ξ U0 P0 F G := by
    have hxi_dot_U0 : ∑ j : Fin n, (ξ j : ℂ) * U0 j = G / ((2 * Real.pi : ℂ) * Complex.I) := by
      have h1 : (∑ j : Fin n, (ξ j : ℂ) *
            (F j - (ξ j : ℂ) * ((∑ k : Fin n, (ξ k : ℂ) * F k) / (intNormSq ξ : ℂ)))) = 0 := by
        simp only [_root_.mul_sub, Finset.sum_sub_distrib]
        have hsq : (∑ j : Fin n, (ξ j : ℂ) * ((ξ j : ℂ) *
            ((∑ k : Fin n, (ξ k : ℂ) * F k) / (intNormSq ξ : ℂ)))) =
            (∑ j : Fin n, (ξ j : ℂ) * (ξ j : ℂ)) *
              ((∑ k : Fin n, (ξ k : ℂ) * F k) / (intNormSq ξ : ℂ)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsq, sum_xi_sq_cast, mul_div_cancel₀ _ hnorm_ne, sub_self]
      have h2 : (∑ j : Fin n, (ξ j : ℂ) *
            ((ξ j : ℂ) * (G / ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ))))) =
            G / ((2 * Real.pi : ℂ) * Complex.I) := by
        have hsum : (∑ j : Fin n, (ξ j : ℂ) *
            ((ξ j : ℂ) * (G / ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ))))) =
            (∑ j : Fin n, (ξ j : ℂ) * (ξ j : ℂ)) *
              (G / ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ))) := by
          simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, sum_xi_sq_cast]; field_simp [h2pi_ne, Complex.I_ne_zero, hnorm_ne]
      dsimp only [U0]
      simp only [_root_.mul_add, Finset.sum_add_distrib]
      calc (∑ j : Fin n, (ξ j : ℂ) * ((1 / ((4 * Real.pi ^ 2 * mu * intNormSq ξ : ℝ) : ℂ)) *
            (F j - (ξ j : ℂ) * ((∑ k : Fin n, (ξ k : ℂ) * F k) / (intNormSq ξ : ℂ))))) +
          (∑ j : Fin n, (ξ j : ℂ) *
            ((ξ j : ℂ) * (G / ((2 * Real.pi : ℂ) * Complex.I * (intNormSq ξ : ℂ)))))
        _ = (1 / ((4 * Real.pi ^ 2 * mu * intNormSq ξ : ℝ) : ℂ)) * (∑ j : Fin n, (ξ j : ℂ) *
            (F j - (ξ j : ℂ) * ((∑ k : Fin n, (ξ k : ℂ) * F k) / (intNormSq ξ : ℂ)))) +
            (G / ((2 * Real.pi : ℂ) * Complex.I)) := by
            rw [Finset.mul_sum, h2]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = G / ((2 * Real.pi : ℂ) * Complex.I) := by rw [h1, MulZeroClass.mul_zero, zero_add]
    refine ⟨fun k ↦ ?_, ?_⟩
    · change symbolViscousVec (isotropicTensor n lam mu) ξ U0 k +
        (2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * P0 = F k
      rw [hiso_vec U0 k, hxi_dot_U0]; dsimp only [U0, P0]; push_cast
      have hden_u : (4 * (Real.pi : ℂ) ^ 2 * (mu : ℂ) * (intNormSq ξ : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2
          (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))) hmu_ne) hnorm_ne
      field_simp [h2pi_ne, Complex.I_ne_zero, hmu_ne, hnorm_ne, hden_u]
      ring_nf; rw [Complex.I_sq]; ring
    · rw [sum_const_mul4, hxi_dot_U0, mul_div_cancel₀ _ (mul_ne_zero h2pi_ne Complex.I_ne_zero)]
  have hA := isSymmetric_isotropicTensor n lam mu
  have hEll := isRelaxedElliptic_isotropicTensor n lam hmu
  exact ⟨fun h ↦ let ⟨hU1, hP1⟩ := stokesSymbolSystem_unique hA hEll hξ h
    let ⟨hU2, hP2⟩ := stokesSymbolSystem_unique hA hEll hξ hsol0
    ⟨hP1.trans hP2.symm, fun j ↦ congrFun (hU1.trans hU2.symm) j⟩,
    fun ⟨hP, hU⟩ ↦ by rw [hP, show U = U0 from funext hU]; exact hsol0⟩

end IsotropicRemark

end Papers.arxiv_2111_04170
