module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -F. Pommaret, "How Many Structure
   Constants Do Exist in Riemannian Geometry", arXiv:2105.15126 (v1),
   https://arxiv.org/abs/2105.15126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15126.RiemannianCurvature

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Riemannian Vessiot Structure Equations and Levi-Civita Elimination

This module formalizes the Vessiot structure equations, conformal classification, and Levi-Civita
elimination of the second structure constant in Section 3 of J.-F. Pommaret, *How Many Structure
Constants Do Exist in Riemannian Geometry* (`arXiv:2105.15126v1`):

1. **Conformal metric equivalence (`main.tex:236`)**: general-$n$ algebraic symbol rigidity
   `killingSymbol_eq_imp_smul` and conformal Killing equivalence theorem
   `same_killingMedolaghi_iff_const_smul` ($\omega' = a \omega$ for constant $a \neq 0$).
2. **First Vessiot structure equation (`main.tex:237`)**:
   $\frac{1}{2}(\rho_{ij} + \rho_{ji}) = c_1 \omega_{ij}$ (`vessiot_first_eq_of_ricciLieDeriv`)
   and constant scaling law $\bar c_1 = c_1 / a$ (`vessiot_first_eq_const_smul`).
3. **Second Vessiot structure equation (`main.tex:239–241`)**: square-root determinant transport
   `sqrt_det_killing_transport`, 2D skew-Ricci Lie derivative `skewRicciLieDeriv_dim2_apply`,
   $\frac{1}{2}(\rho_{01} - \rho_{10}) = \frac{1}{2} \varphi_{01} = c_2 \sqrt{\det\omega}$
   (`vessiot_second_eq_of_skewRicciLieDeriv`), and constant scaling $\bar c_2 = c_2 / |a|$
   (`vessiot_second_eq_const_smul`).
4. **Levi-Civita elimination and flat witness (`main.tex:242`)**: general-$n$ vanishing of
   `coordSkewRicci (coordChristoffel ω)` (`coordSkewRicci_coordChristoffel_eq_zero`), elimination
   $c_2 = 0$ and $\rho_{ij} = c_1 \omega_{ij}$ (`vessiot_second_const_eq_zero_of_leviCivita`), and
   non-vacuity witness `euclidMetric2_vessiot_witness`.

## Main declarations

- `killingMedolaghi_const_smul`, `killingMedolaghi_const_smul_eq_zero_iff`,
  `killingSymbol_eq_imp_smul`, `same_killingMedolaghi_iff_const_smul`
- `symmPart_ricciLieDeriv_eq_killingMedolaghi`, `vessiot_first_eq_of_ricciLieDeriv`,
  `vessiot_first_eq_const_smul`
- `sqrt_det_killing_transport`, `skewRicciLieDeriv_dim2_apply`,
  `vessiot_second_eq_of_skewRicciLieDeriv`, `vessiot_second_eq_const_smul`
- `coordSkewRicci_coordChristoffel_eq_zero`, `vessiot_second_const_eq_zero_of_leviCivita`,
  `euclidMetric2_vessiot_witness`

## Source correspondence

Read against `main.tex` (`arXiv:2105.15126v1`):
- Section 3 (`main.tex:236–242`): conformal invariance of Killing Medolaghi systems, the two
  Vessiot structure equations with constants $(c_1, c_2)$, scaling under $\bar\omega = a\omega$,
  and Levi-Civita elimination $c_2 = 0$.

## Formalization Notes

None. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_15126

open Filter Set Topology
open scoped Matrix

private lemma differentiableAt_matrix_det {n : ℕ}
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x) :
    DifferentiableAt ℝ (fun y ↦ (M y).det) x := by
  rw [show (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, M y (σ i) i from
    funext fun y ↦ Matrix.det_apply (M y)]
  refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_smul ?_ _
  rw [show (fun y ↦ ∏ i, M y (σ i) i) = ∏ i : Fin n, fun y ↦ M y (σ i) i from
    funext fun y ↦ (Finset.prod_apply y Finset.univ fun i y ↦ M y (σ i) i).symm]
  exact Finset.prod_induction (fun i y ↦ M y (σ i) i) (fun f ↦ DifferentiableAt ℝ f x)
    (fun _ _ ha hb ↦ ha.fun_mul hb) (differentiableAt_const 1) fun i _ ↦ hM (σ i) i

private lemma differentiableAt_matrix_inv {n : ℕ}
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x) (hdet : (M x).det ≠ 0) :
    ∀ a b, DifferentiableAt ℝ (fun y ↦ (M y)⁻¹ a b) x := fun a b ↦ by
  have hadj : DifferentiableAt ℝ (fun y ↦ (M y).adjugate a b) x := by
    rw [show (fun y ↦ (M y).adjugate a b) =
        fun y ↦ ((M y).updateRow b (Pi.single a (1 : ℝ))).det from
      funext fun y ↦ Matrix.adjugate_apply (M y) a b]
    refine differentiableAt_matrix_det fun r s ↦ ?_
    by_cases hr : r = b
    · subst hr; simp [Matrix.updateRow_self]
    · simpa [Matrix.updateRow_ne hr] using hM r s
  have hdet_d := differentiableAt_matrix_det hM
  refine ((hdet_d.inv hdet).fun_mul hadj).congr_of_eventuallyEq
    ((hdet_d.continuousAt.eventually_ne hdet).mono fun y _ ↦ ?_)
  dsimp only; simp only [Pi.inv_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']

private lemma differentiableAt_coordChristoffel {n : ℕ}
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hω_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ ω y a b) x) (hdet : (ω x).det ≠ 0) :
    ∀ k i j, DifferentiableAt ℝ (fun y ↦ coordChristoffel ω y k i j) x := fun k i j ↦ by
  have hinv_d := differentiableAt_matrix_inv
    (fun a b ↦ (hω_c2 a b).differentiableAt (by norm_num)) hdet
  have hd_d (c a b) : DifferentiableAt ℝ (riemPartial c (fun y ↦ ω y a b)) x :=
    (contDiffAt_riemPartial (m := 1) c (hω_c2 a b) (by norm_num)).differentiableAt one_ne_zero
  rw [show (fun y ↦ coordChristoffel ω y k i j) = fun y ↦ (1 / 2 : ℝ) * ∑ r, (ω y)⁻¹ k r *
      (riemPartial i (fun z ↦ ω z r j) y + riemPartial j (fun z ↦ ω z i r) y -
        riemPartial r (fun z ↦ ω z i j) y) from funext fun y ↦ coordChristoffel_apply ω y k i j]
  exact (DifferentiableAt.fun_sum fun r _ ↦ (hinv_d k r).mul
    (((hd_d i r j).add (hd_d j i r)).sub (hd_d r i j))).const_mul (1 / 2 : ℝ)

/-- Scaling a differentiable metric by a constant scales its Killing Medolaghi operator:
`killingMedolaghi (fun y ↦ a • ω y) ξ x i j = a * killingMedolaghi ω ξ x i j`. -/
theorem killingMedolaghi_const_smul {n : ℕ} (a : ℝ)
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    {x : Fin n → ℝ} {i j : Fin n} (hω : DifferentiableAt ℝ (fun y ↦ ω y i j) x) :
    killingMedolaghi (fun y ↦ a • ω y) ξ x i j = a * killingMedolaghi ω ξ x i j := by
  simp only [killingMedolaghi_apply, Matrix.smul_apply, smul_eq_mul,
    riemPartial_const_mul _ a hω, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Constant nonzero rescaling preserves vanishing of the Killing Medolaghi operator. -/
theorem killingMedolaghi_const_smul_eq_zero_iff {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    {x : Fin n → ℝ} {i j : Fin n} (hω : DifferentiableAt ℝ (fun y ↦ ω y i j) x) :
    killingMedolaghi (fun y ↦ a • ω y) ξ x i j = 0 ↔ killingMedolaghi ω ξ x i j = 0 := by
  rw [killingMedolaghi_const_smul a ξ hω, mul_eq_zero, or_iff_right ha]

/-- Algebraic symbol rigidity (`main.tex:236`): if `G` and `G'` are symmetric matrices with
`G.det ≠ 0` and every matrix `A` annihilated by the Killing symbol of `G` is annihilated by the
Killing symbol of `G'`, then `G' = a • G` for some `a : ℝ`. -/
theorem killingSymbol_eq_imp_smul {n : ℕ} {G G' : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.IsSymm) (hG' : G'.IsSymm) (hdet : G.det ≠ 0)
    (himp : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ∑ r, (G r j * A r i + G i r * A r j) = 0) →
      (∀ i j, ∑ r, (G' r j * A r i + G' i r * A r j) = 0)) :
    ∃ a : ℝ, G' = a • G := by
  cases n with
  | zero => exact ⟨0, by ext i; exact i.elim0⟩
  | succ m =>
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := G' * G⁻¹
    have hGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet)
    have hinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet)
    have hM_skew (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        (hS : ∀ a b, S a b = -S b a) (i j) : (M * S) j i + (M * S) i j = 0 := by
      have hA := himp (G⁻¹ * S) (fun a b ↦ by
        have h1 : ∑ r, G r b * (G⁻¹ * S) r a = (G * (G⁻¹ * S)) b a :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hG.apply b r]
        rw [Finset.sum_add_distrib, h1, show ∑ r, G a r * (G⁻¹ * S) r b = (G * (G⁻¹ * S)) a b
          from rfl, ← Matrix.mul_assoc, hGinv, Matrix.one_mul, hS b a]; ring) i j
      have hMS' (a b) : ∑ r, G' a r * (G⁻¹ * S) r b = (M * S) a b := by
        dsimp only [M]; rw [Matrix.mul_assoc]; rfl
      rw [Finset.sum_add_distrib, show ∑ r, G' r j * (G⁻¹ * S) r i = (M * S) j i from by
        rw [← hMS' j i]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hG'.apply j r], hMS' i j] at hA
      exact hA
    have hM_off (p q : Fin (m + 1)) (hpq : p ≠ q) : M p q = 0 ∧ M p p = M q q := by
      let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun r s ↦
        (if r = p ∧ s = q then 1 else 0) - (if r = q ∧ s = p then 1 else 0)
      have hS (a b) : S a b = -S b a := by simp only [S, Matrix.of_apply, and_comm]; ring
      have hMS (a b) : (M * S) a b =
          (if b = q then M a p else 0) - (if b = p then M a q else 0) := by
        simp only [Matrix.mul_apply, S, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
        congr 1 <;> [by_cases hb : b = q; by_cases hb : b = p] <;> simp [hb]
      have h00 := hM_skew S hS p p; have hpq' := hM_skew S hS p q
      simp only [hMS, hpq, hpq.symm, ↓reduceIte] at h00 hpq'; exact ⟨by linarith, by linarith⟩
    have hM_eq : M = M 0 0 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
      ext p q; by_cases hpq : p = q
      · subst hpq; by_cases hp0 : p = 0
        · subst hp0; simp
        · simp [(hM_off 0 p (Ne.symm hp0)).2]
      · simp [(hM_off p q hpq).1, hpq]
    exact ⟨M 0 0, by rw [← Matrix.one_mul G, ← Matrix.smul_mul, ← hM_eq, Matrix.mul_assoc,
      hinvG, Matrix.mul_one]⟩

private lemma fderiv_eq_zero_of_riemPartial {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ∀ c : Fin n, riemPartial c f x = 0) : fderiv ℝ f x = 0 := by
  ext v
  have hv : v = ∑ c : Fin n, v c • Pi.single c (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, zero_apply]
  exact Finset.sum_eq_zero fun c _ ↦ by rw [← riemPartial_apply, hf c, mul_zero]

private lemma riemPartial_add_mulVec_sub {n : ℕ} (v₀ : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i r : Fin n) :
    riemPartial i (fun y ↦ (v₀ + B.mulVec (y - x)) r) x = B r i := by
  have hp (k : Fin n) : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).differentiableAt
  have hd (k) : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ B r k * (y k - x k)) x :=
    (differentiableAt_const _).fun_mul ((hp k).fun_sub (differentiableAt_const _))
  rw [show (fun y : Fin n → ℝ ↦ (v₀ + B.mulVec (y - x)) r) =
        fun y ↦ v₀ r + ∑ k, B r k * (y k - x k) from
      funext fun y ↦ by simp [Matrix.mulVec, dotProduct],
    riemPartial_add i (differentiableAt_const _) (DifferentiableAt.fun_sum fun k _ ↦ hd k),
    riemPartial_const, zero_add, riemPartial_sum Finset.univ i fun k _ ↦ hd k]
  simp_rw [show ∀ k, riemPartial i (fun y ↦ B r k * (y k - x k)) x =
      if k = i then B r k else 0 from fun k ↦ by
    rw [riemPartial_const_mul i _ ((hp k).fun_sub (differentiableAt_const _)),
      riemPartial_sub i (hp k) (differentiableAt_const _), riemPartial_proj,
      riemPartial_const]; split_ifs <;> ring]; simp

private lemma killingMedolaghi_affine {n : ℕ}
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (v₀ : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (hs : (S x).IsSymm) (i j : Fin n) :
    killingMedolaghi S (fun y ↦ v₀ + B.mulVec (y - x)) x i j =
      (S x * B) j i + (S x * B) i j + ∑ r, v₀ r * riemPartial r (fun y ↦ S y i j) x := by
  have hv (r) : (v₀ + B.mulVec (x - x)) r = v₀ r := by simp [sub_self, Matrix.mulVec_zero]
  simp only [killingMedolaghi_apply, Finset.sum_add_distrib, hv, riemPartial_add_mulVec_sub]
  congr 1; congr 1; change ∑ r, S x r j * B r i = ∑ r, S x j r * B r i
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hs.apply r j]

private lemma killingMedolaghi_adapt_test {n : ℕ}
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm) (hdet : (ω x).det ≠ 0) (c : Fin n) :
    let C : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun r s ↦ -(1 / 2 : ℝ) * riemPartial c (fun y ↦ ω y r s) x
    let ξ : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ Pi.single c 1 + ((ω x)⁻¹ * C).mulVec (y - x)
    ∀ i j, killingMedolaghi ω ξ x i j = 0 := by
  intro C ξ i j
  have hωB : ω x * ((ω x)⁻¹ * C) = C := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  have hC : C j i = C i j := by
    simp only [C, Matrix.of_apply]
    rw [riemPartial_congr_nhds c (hsymm.mono fun y hy ↦ hy.apply j i)]
  rw [killingMedolaghi_affine ω _ _ x hsymm.self_of_nhds i j, hωB, hC]
  simp only [C, Matrix.of_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma killing_imp_smul_const {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {ω S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hω_symm : ∀ x ∈ U, (ω x).IsSymm) (hω_det : ∀ x ∈ U, (ω x).det ≠ 0)
    (hω_diff : ∀ x ∈ U, ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x)
    (hS_symm : ∀ x ∈ U, (S x).IsSymm)
    (hS_diff : ∀ x ∈ U, ∀ a b, DifferentiableAt ℝ (fun y ↦ S y a b) x)
    (himp : ∀ (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ), x ∈ U →
      (∀ i j, killingMedolaghi ω ξ x i j = 0) → (∀ i j, killingMedolaghi S ξ x i j = 0)) :
    ∃ a : ℝ, ∀ x ∈ U, S x = a • ω x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx ↦ hx.elim⟩
  cases n with
  | zero => exact ⟨0, fun x _ ↦ by ext i; exact i.elim0⟩
  | succ m =>
    let α : (Fin (m + 1) → ℝ) → ℝ := fun y ↦ (S y * (ω y)⁻¹) 0 0
    have hpt (x) (hx : x ∈ U) : S x = α x • ω x := by
      have haff (M : (Fin (m + 1) → ℝ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (hMs : (M x).IsSymm) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j) :
          killingMedolaghi M (fun y ↦ 0 + A.mulVec (y - x)) x i j =
            ∑ r, (M x r j * A r i + M x i r * A r j) := by
        rw [killingMedolaghi_affine M _ _ x hMs i j, Finset.sum_eq_zero fun _ _ ↦ zero_mul _,
          add_zero, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hMs.apply r j]
      have hsym (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (hA : ∀ i j, ∑ r, (ω x r j * A r i + ω x i r * A r j) = 0) (i j) :
          ∑ r, (S x r j * A r i + S x i r * A r j) = 0 := by
        rw [← haff S (hS_symm x hx)]
        exact himp _ x hx (fun a b ↦ by rw [haff ω (hω_symm x hx)]; exact hA a b) i j
      obtain ⟨c, hc⟩ := killingSymbol_eq_imp_smul (hω_symm x hx) (hS_symm x hx) (hω_det x hx) hsym
      have h00 : α x = c := by
        simp [α, hc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hω_det x hx))]
      rwa [← h00] at hc
    have hα_diff : DifferentiableOn ℝ α U := fun x hx ↦ by
      have hinv := differentiableAt_matrix_inv (hω_diff x hx) (hω_det x hx)
      rw [show α = fun y ↦ ∑ k, S y 0 k * (ω y)⁻¹ k 0 from funext fun _ ↦ Matrix.mul_apply]
      exact (DifferentiableAt.fun_sum fun k _ ↦
        (hS_diff x hx 0 k).fun_mul (hinv k 0)).differentiableWithinAt
    have hfderiv_zero : Set.EqOn (fderiv ℝ α) 0 U := fun x hx ↦ by
      refine fderiv_eq_zero_of_riemPartial fun c ↦ ?_
      have hnhds : ∀ᶠ y in 𝓝 x, y ∈ U := hU_open.mem_nhds hx
      have hω_symm_n : ∀ᶠ y in 𝓝 x, (ω y).IsSymm := hnhds.mono hω_symm
      let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of fun r s ↦ -(1 / 2 : ℝ) * riemPartial c (fun y ↦ ω y r s) x
      let ξ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
        fun y ↦ Pi.single c 1 + ((ω x)⁻¹ * C).mulVec (y - x)
      have hΩ' := himp ξ x hx (killingMedolaghi_adapt_test hω_symm_n (hω_det x hx) c)
      have hSd (i j) : riemPartial c (fun y ↦ S y i j) x =
          α x * riemPartial c (fun y ↦ ω y i j) x := by
        have h0 := hΩ' i j
        have hSB : S x * ((ω x)⁻¹ * C) = α x • C := by
          rw [hpt x hx, Matrix.smul_mul, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hω_det x hx)), Matrix.one_mul]
        have hC : C j i = C i j := by
          simp only [C, Matrix.of_apply]
          rw [riemPartial_congr_nhds c (hω_symm_n.mono fun y hy ↦ hy.apply j i)]
        rw [killingMedolaghi_affine S _ _ x (hS_symm x hx) i j, hSB, Matrix.smul_apply,
          Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hC] at h0
        simp only [C, Matrix.of_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0; linarith
      have hα_nhds : (fun y ↦ α y - α x) =ᶠ[𝓝 x]
          fun y ↦ ∑ k, (S y 0 k - α x * ω y 0 k) * (ω y)⁻¹ k 0 := hnhds.mono fun y hy ↦ by
        have h1 : ∑ k, ω y 0 k * (ω y)⁻¹ k 0 = 1 := by
          simpa [Matrix.mul_apply] using congrFun (congrFun
            (Matrix.mul_nonsing_inv (ω y) (isUnit_iff_ne_zero.mpr (hω_det y hy))) 0) 0
        simp only [α, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc,
          ← Finset.mul_sum, h1, mul_one]
      have hinv_d := differentiableAt_matrix_inv (hω_diff x hx) (hω_det x hx)
      have hR_d (k) := (hS_diff x hx 0 k).fun_sub ((hω_diff x hx 0 k).const_mul (α x))
      have hα_sub : riemPartial c (fun y ↦ α y - α x) x = 0 := by
        rw [riemPartial_congr_nhds c hα_nhds,
          riemPartial_sum Finset.univ c fun k _ ↦ (hR_d k).fun_mul (hinv_d k 0)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [riemPartial_mul c (hR_d k) (hinv_d k 0),
          riemPartial_sub c (hS_diff x hx 0 k) ((hω_diff x hx 0 k).const_mul (α x)),
          riemPartial_const_mul c (α x) (hω_diff x hx 0 k), hSd 0 k]
        have h0k := congrFun (congrFun (hpt x hx) 0) k
        simp only [Matrix.smul_apply, smul_eq_mul] at h0k
        rw [show S x 0 k - α x * ω x 0 k = 0 by linarith, sub_self, zero_mul, zero_mul, add_zero]
      rwa [riemPartial_sub c (hα_diff.differentiableAt (hU_open.mem_nhds hx))
        (differentiableAt_const (α x)), riemPartial_const, sub_zero] at hα_sub
    exact ⟨α x₀, fun x hx ↦ by
      rw [hpt x hx, hU_open.is_const_of_fderiv_eq_zero hU_conn hα_diff hfderiv_zero hx hx₀]⟩

private lemma killingMedolaghi_eq_const_smul_on {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) {x : Fin n → ℝ} (hx : x ∈ U) {a : ℝ}
    {ω ω' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hω_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x)
    (heq : ∀ y ∈ U, ω' y = a • ω y) (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (i j : Fin n) :
    killingMedolaghi ω' ξ x i j = a * killingMedolaghi ω ξ x i j := by
  have hnhds : (fun y ↦ ω' y i j) =ᶠ[𝓝 x] fun y ↦ (a • ω y) i j :=
    Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy ↦ by dsimp only; rw [heq y hy]
  rw [show killingMedolaghi ω' ξ x i j = killingMedolaghi (fun y ↦ a • ω y) ξ x i j from by
    simp only [killingMedolaghi_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [congrFun (congrFun (heq x hx) r) j, congrFun (congrFun (heq x hx) i) r,
        riemPartial_congr_nhds r hnhds],
    killingMedolaghi_const_smul a ξ (hω_diff i j)]

/-- General-$n$ conformal Killing equivalence theorem (`main.tex:236`): two nondegenerate symmetric
differentiable metrics on a connected open set `U` define the same Killing Medolaghi system iff
`ω' = a • ω` on `U` for a nonzero constant `a`. -/
theorem same_killingMedolaghi_iff_const_smul {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {ω ω' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hω_symm : ∀ x ∈ U, (ω x).IsSymm) (hω_det : ∀ x ∈ U, (ω x).det ≠ 0)
    (hω_diff : ∀ x ∈ U, ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x)
    (hω'_symm : ∀ x ∈ U, (ω' x).IsSymm) (hω'_det : ∀ x ∈ U, (ω' x).det ≠ 0)
    (hω'_diff : ∀ x ∈ U, ∀ a b, DifferentiableAt ℝ (fun y ↦ ω' y a b) x) :
    (∀ (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ), x ∈ U →
      ((∀ i j, killingMedolaghi ω ξ x i j = 0) ↔
        (∀ i j, killingMedolaghi ω' ξ x i j = 0))) ↔
    ∃ a : ℝ, a ≠ 0 ∧ ∀ x ∈ U, ω' x = a • ω x := by
  constructor
  · intro heqv
    obtain ⟨a, ha_eq⟩ := killing_imp_smul_const hU_open hU_conn hω_symm hω_det hω_diff
      hω'_symm hω'_diff fun ξ x hx h ↦ (heqv ξ x hx).mp h
    rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨1, one_ne_zero, fun x hx ↦ hx.elim⟩
    cases n with
    | zero => exact ⟨1, one_ne_zero, fun x _ ↦ by ext i; exact i.elim0⟩
    | succ m =>
      refine ⟨a, fun ha0 ↦ ?_, ha_eq⟩
      have hdet0 := hω'_det x₀ hx₀
      rw [ha_eq x₀ hx₀, ha0, zero_smul, Matrix.det_zero] at hdet0; exact hdet0 rfl
  · rintro ⟨a, ha, heq⟩ ξ x hx
    constructor <;> intro h i j
    · rw [killingMedolaghi_eq_const_smul_on hU_open hx (hω_diff x hx) heq, h i j, mul_zero]
    · have h' := h i j
      rw [killingMedolaghi_eq_const_smul_on hU_open hx (hω_diff x hx) heq] at h'
      exact (mul_eq_zero.mp h').resolve_left ha

private noncomputable def symmRicciMat {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ (1 / 2 : ℝ) * (coordRicci γ y a b + coordRicci γ y b a)

private lemma symmRicciMat_isSymm {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    (symmRicciMat γ x).IsSymm := by
  ext a b; rw [Matrix.transpose_apply]; dsimp [symmRicciMat]; rw [add_comm]

/-- Symmetrized Ricci Lie derivative equals the Killing Medolaghi operator of the symmetrized
Ricci matrix `S y i j = (1/2)(ρ_{ij}(y) + ρ_{ji}(y))`. -/
theorem symmPart_ricciLieDeriv_eq_killingMedolaghi {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    {x : Fin n → ℝ} (i j : Fin n)
    (hdiff : ∀ a b, DifferentiableAt ℝ (fun y ↦ coordRicci γ y a b) x) :
    let S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun y ↦ Matrix.of fun a b ↦ (1 / 2 : ℝ) * (coordRicci γ y a b + coordRicci γ y b a)
    killingMedolaghi S ξ x i j =
      (1 / 2 : ℝ) * (ricciLieDeriv γ ξ x i j + ricciLieDeriv γ ξ x j i) := by
  intro S
  have hS (r) : riemPartial r (fun y ↦ (1 / 2 : ℝ) * (coordRicci γ y i j + coordRicci γ y j i)) x =
      (1 / 2 : ℝ) * (riemPartial r (fun y ↦ coordRicci γ y i j) x +
        riemPartial r (fun y ↦ coordRicci γ y j i) x) := by
    rw [riemPartial_const_mul r (1 / 2 : ℝ) ((hdiff i j).fun_add (hdiff j i)),
      riemPartial_add r (hdiff i j) (hdiff j i)]
  simp only [killingMedolaghi_apply, ricciLieDeriv_apply, S, Matrix.of_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hS r]; ring

/-- First Vessiot structure equation (`main.tex:237`): if every infinitesimal Killing field of `ω`
on a connected open set `U` annihilates `ricciLieDeriv γ`, then `(1/2)(ρ_{ij} + ρ_{ji}) = c₁ ω_{ij}`
on `U` for a Vessiot structure constant `c₁ : ℝ`. -/
theorem vessiot_first_eq_of_ricciLieDeriv {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    (hω_symm : ∀ x ∈ U, (ω x).IsSymm) (hω_det : ∀ x ∈ U, (ω x).det ≠ 0)
    (hω_diff : ∀ x ∈ U, ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x)
    (hρ_diff : ∀ x ∈ U, ∀ a b, DifferentiableAt ℝ (fun y ↦ coordRicci γ y a b) x)
    (hinv : ∀ (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ), x ∈ U →
      (∀ i j, killingMedolaghi ω ξ x i j = 0) →
      (∀ i j, ricciLieDeriv γ ξ x i j = 0)) :
    ∃ c₁ : ℝ, ∀ x ∈ U, ∀ i j,
      (1 / 2 : ℝ) * (coordRicci γ x i j + coordRicci γ x j i) = c₁ * ω x i j := by
  obtain ⟨c₁, hc₁⟩ := killing_imp_smul_const (S := symmRicciMat γ)
    hU_open hU_conn hω_symm hω_det hω_diff (fun x _ ↦ symmRicciMat_isSymm γ x)
    (fun x hx a b ↦ ((hρ_diff x hx a b).fun_add (hρ_diff x hx b a)).const_mul (1 / 2 : ℝ))
    fun ξ x hx hΩ i j ↦
      (symmPart_ricciLieDeriv_eq_killingMedolaghi γ ξ i j (hρ_diff x hx)).trans
        (by rw [hinv ξ x hx hΩ i j, hinv ξ x hx hΩ j i, add_zero, mul_zero])
  exact ⟨c₁, fun x hx i j ↦ congrFun (congrFun (hc₁ x hx) i) j⟩

/-- Scaling of the first Vessiot structure constant under `ω ↦ a • ω` (`a ≠ 0`):
`c̄₁ = c₁ / a`. -/
theorem vessiot_first_eq_const_smul {n : ℕ} {a c₁ : ℝ} (ha : a ≠ 0)
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h1 : ∀ i j, (1 / 2 : ℝ) * (coordRicci γ x i j + coordRicci γ x j i) = c₁ * ω x i j) :
    ∀ i j, (1 / 2 : ℝ) * (coordRicci γ x i j + coordRicci γ x j i) =
      (c₁ / a) * (a • ω x) i j := fun i j ↦ by
  rw [h1 i j, Matrix.smul_apply, smul_eq_mul]; field_simp [ha]

/-- Square-root determinant Killing transport equation for `n = 2` (`0 < det ω`):
`√(det ω) (∂₀ ξ⁰ + ∂₁ ξ¹) + ∑ r, ξʳ ∂_r √(det ω) = 0`. -/
theorem sqrt_det_killing_transport {ω : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm) (hdet : 0 < (ω x).det)
    (hdiff : ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x)
    (hΩ : ∀ i j, killingMedolaghi ω ξ x i j = 0) :
    Real.sqrt (ω x).det * (riemPartial 0 (fun y ↦ ξ y 0) x + riemPartial 1 (fun y ↦ ξ y 1) x) +
      ∑ r : Fin 2, ξ x r * riemPartial r (fun y ↦ Real.sqrt (ω y).det) x = 0 := by
  have hdet_d := differentiableAt_matrix_det hdiff
  have hsqrt_pos : 0 < Real.sqrt (ω x).det := Real.sqrt_pos.mpr hdet
  have hsqrt_d (r : Fin 2) : riemPartial r (fun y ↦ Real.sqrt (ω y).det) x =
      (2 * Real.sqrt (ω x).det)⁻¹ * riemPartial r (fun y ↦ (ω y).det) x := by
    have hfd := (Real.hasDerivAt_sqrt hdet.ne').comp_hasFDerivAt x hdet_d.hasFDerivAt
    rw [riemPartial_apply, show (fun y ↦ Real.sqrt (ω y).det) = Real.sqrt ∘ fun y ↦ (ω y).det
      from rfl, hfd.fderiv, smul_apply, smul_eq_mul, riemPartial_apply, one_div]
  have hmul : 2 * Real.sqrt (ω x).det *
      (Real.sqrt (ω x).det * (riemPartial 0 (fun y ↦ ξ y 0) x +
        riemPartial 1 (fun y ↦ ξ y 1) x) +
      ∑ r : Fin 2, ξ x r * riemPartial r (fun y ↦ Real.sqrt (ω y).det) x) = 0 := by
    have h0 := det_killingMedolaghi_eq_zero hsymm hdiff hΩ
    rw [Fin.sum_univ_two] at h0; simp_rw [Fin.sum_univ_two, hsqrt_d]
    calc _ = 2 * (Real.sqrt (ω x).det * Real.sqrt (ω x).det) *
            (riemPartial 0 (fun y ↦ ξ y 0) x + riemPartial 1 (fun y ↦ ξ y 1) x) +
          (2 * Real.sqrt (ω x).det * (2 * Real.sqrt (ω x).det)⁻¹) *
            (ξ x 0 * riemPartial 0 (fun y ↦ (ω y).det) x +
              ξ x 1 * riemPartial 1 (fun y ↦ (ω y).det) x) := by ring
      _ = 0 := by rw [Real.mul_self_sqrt hdet.le, mul_inv_cancel₀ (by positivity), one_mul, h0]
  exact (mul_eq_zero.mp hmul).resolve_left (by positivity)

/-- Planar `n = 2` formula for `skewRicciLieDeriv γ ξ x 0 1`:
`F₀₁ = φ₀₁ (∂₀ ξ⁰ + ∂₁ ξ¹) + ∑ r, ξʳ ∂_r φ₀₁`. -/
theorem skewRicciLieDeriv_dim2_apply (γ : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    skewRicciLieDeriv γ ξ x 0 1 =
      coordSkewRicci γ x 0 1 *
        (riemPartial 0 (fun y ↦ ξ y 0) x + riemPartial 1 (fun y ↦ ξ y 1) x) +
      ∑ r : Fin 2, ξ x r * riemPartial r (fun y ↦ coordSkewRicci γ y 0 1) x := by
  have h00 : coordSkewRicci γ x 0 0 = 0 := by simp [coordSkewRicci_apply]
  have h11 : coordSkewRicci γ x 1 1 = 0 := by simp [coordSkewRicci_apply]
  simp only [skewRicciLieDeriv_apply, Fin.sum_univ_two, h00, h11]; ring

/-- Second Vessiot structure equation (`main.tex:241`): for `n = 2` on a connected open set `U`
with `0 < det ω`, if every infinitesimal Killing field annihilates `skewRicciLieDeriv γ`, then
`(1/2)(ρ₀₁ - ρ₁₀) = (1/2) φ₀₁ = c₂ √(det ω)` on `U` for a constant `c₂ : ℝ`. -/
theorem vessiot_second_eq_of_skewRicciLieDeriv {U : Set (Fin 2 → ℝ)}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {ω : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {γ : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ}
    (hω_symm : ∀ x ∈ U, (ω x).IsSymm) (hω_det : ∀ x ∈ U, 0 < (ω x).det)
    (hω_diff : ∀ x ∈ U, ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x)
    (hφ_diff : ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ coordSkewRicci γ y 0 1) x)
    (hinv : ∀ (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ), x ∈ U →
      (∀ i j, killingMedolaghi ω ξ x i j = 0) →
      skewRicciLieDeriv γ ξ x 0 1 = 0) :
    ∃ c₂ : ℝ, ∀ x ∈ U,
      (1 / 2 : ℝ) * (coordRicci γ x 0 1 - coordRicci γ x 1 0) =
        c₂ * Real.sqrt (ω x).det ∧
      (1 / 2 : ℝ) * coordSkewRicci γ x 0 1 = c₂ * Real.sqrt (ω x).det := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx ↦ hx.elim⟩
  let g : (Fin 2 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * coordSkewRicci γ y 0 1
  let h : (Fin 2 → ℝ) → ℝ := fun y ↦ (Real.sqrt (ω y).det)⁻¹
  let f : (Fin 2 → ℝ) → ℝ := fun y ↦ g y * h y
  have hfd (x : Fin 2 → ℝ) (hx : x ∈ U) : HasFDerivAt f
      (g x • (-((Real.sqrt (ω x).det) ^ 2)⁻¹ • fderiv ℝ (fun y ↦ Real.sqrt (ω y).det) x) +
        h x • fderiv ℝ g x) x :=
    ((hφ_diff x hx).const_mul (1 / 2 : ℝ)).hasFDerivAt.mul
      ((hasDerivAt_inv (Real.sqrt_pos.mpr (hω_det x hx)).ne').comp_hasFDerivAt x
        ((differentiableAt_matrix_det (hω_diff x hx)).sqrt (hω_det x hx).ne').hasFDerivAt)
  have hf_diff : DifferentiableOn ℝ f U :=
    fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt
  have hf_zero : Set.EqOn (fderiv ℝ f) 0 U := fun x hx ↦ by
    refine fderiv_eq_zero_of_riemPartial fun c ↦ ?_
    have hnhds : ∀ᶠ y in 𝓝 x, y ∈ U := hU_open.mem_nhds hx
    have hdet_pos := hω_det x hx
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun r s ↦ -(1 / 2 : ℝ) * riemPartial c (fun y ↦ ω y r s) x
    let ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ Pi.single c 1 + ((ω x)⁻¹ * C).mulVec (y - x)
    have hΩ : ∀ i j, killingMedolaghi ω ξ x i j = 0 :=
      killingMedolaghi_adapt_test (hnhds.mono hω_symm) hdet_pos.ne' c
    have htr := sqrt_det_killing_transport (ξ := ξ) (hnhds.mono hω_symm) hdet_pos (hω_diff x hx) hΩ
    have hsk := hinv ξ x hx hΩ
    rw [skewRicciLieDeriv_dim2_apply] at hsk
    have hξx (r : Fin 2) : ξ x r = if r = c then 1 else 0 := by
      simp [ξ, sub_self, Matrix.mulVec_zero, Pi.single_apply]
    rw [Fin.sum_univ_two, hξx 0, hξx 1] at htr hsk
    have htr' : Real.sqrt (ω x).det * (riemPartial 0 (fun y ↦ ξ y 0) x +
        riemPartial 1 (fun y ↦ ξ y 1) x) + riemPartial c (fun y ↦ Real.sqrt (ω y).det) x = 0 := by
      fin_cases c <;> simpa using htr
    have hsk' : coordSkewRicci γ x 0 1 * (riemPartial 0 (fun y ↦ ξ y 0) x +
        riemPartial 1 (fun y ↦ ξ y 1) x) + riemPartial c (fun y ↦ coordSkewRicci γ y 0 1) x = 0 :=
      by fin_cases c <;> simpa using hsk
    rw [riemPartial_apply, (hfd x hx).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← riemPartial_apply, g, h,
      riemPartial_const_mul c (1 / 2 : ℝ) (hφ_diff x hx)]
    rw [show riemPartial c (fun y ↦ Real.sqrt (ω y).det) x = -Real.sqrt (ω x).det *
        (riemPartial 0 (fun y ↦ ξ y 0) x + riemPartial 1 (fun y ↦ ξ y 1) x) by linarith,
      show riemPartial c (fun y ↦ coordSkewRicci γ y 0 1) x = -coordSkewRicci γ x 0 1 *
        (riemPartial 0 (fun y ↦ ξ y 0) x + riemPartial 1 (fun y ↦ ξ y 1) x) by linarith]
    have hne : Real.sqrt (ω x).det ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
    field_simp [hne]; ring
  refine ⟨f x₀, fun x hx ↦ ?_⟩
  have hmul : (1 / 2 : ℝ) * coordSkewRicci γ x 0 1 = f x₀ * Real.sqrt (ω x).det := by
    rw [← hU_open.is_const_of_fderiv_eq_zero hU_conn hf_diff hf_zero hx hx₀]
    have hne : Real.sqrt (ω x).det ≠ 0 := (Real.sqrt_pos.mpr (hω_det x hx)).ne'
    dsimp only [f, g, h]; field_simp [hne]
  exact ⟨by simpa [coordSkewRicci_apply] using hmul, hmul⟩

/-- Scaling of the second Vessiot structure constant under `ω ↦ a • ω` (`a ≠ 0`) for `n = 2`:
`c̄₂ = c₂ / |a|`, and `c̄₂ = c₂ / a` when `0 < a`. -/
theorem vessiot_second_eq_const_smul {a c₂ : ℝ} (ha : a ≠ 0)
    {ω : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {γ : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin 2 → ℝ} {x : Fin 2 → ℝ}
    (h2 : (1 / 2 : ℝ) * coordSkewRicci γ x 0 1 = c₂ * Real.sqrt (ω x).det) :
    (1 / 2 : ℝ) * coordSkewRicci γ x 0 1 = (c₂ / |a|) * Real.sqrt (a • ω x).det ∧
    (0 < a → (1 / 2 : ℝ) * coordSkewRicci γ x 0 1 = (c₂ / a) * Real.sqrt (a • ω x).det) := by
  have h1 : (1 / 2 : ℝ) * coordSkewRicci γ x 0 1 = (c₂ / |a|) * Real.sqrt (a • ω x).det := by
    rw [h2, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
    have habs : |a| ≠ 0 := abs_ne_zero.mpr ha; field_simp [habs]
  exact ⟨h1, fun hpos ↦ by rwa [abs_of_pos hpos] at h1⟩

/-- General-$n$ Levi-Civita symmetry of Ricci curvature (`main.tex:242`): for any symmetric
invertible $C^2$ metric `ω`, the skew-Ricci tensor of `γ = coordChristoffel ω` vanishes
identically: `coordSkewRicci (coordChristoffel ω) x i j = 0`. -/
theorem coordSkewRicci_coordChristoffel_eq_zero {n : ℕ}
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm)
    (hω_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ ω y a b) x) (hdet : (ω x).det ≠ 0) (i j : Fin n) :
    coordSkewRicci (coordChristoffel ω) x i j = 0 := by
  let dω (c a b) := riemPartial c (fun y ↦ ω y a b) x
  let dωi (c a b) := riemPartial c (fun y ↦ (ω y)⁻¹ a b) x
  have hω_d (a b) := (hω_c2 a b).differentiableAt (by norm_num)
  have hdet_ev : ∀ᶠ y in 𝓝 x, (ω y).det ≠ 0 :=
    (differentiableAt_matrix_det hω_d).continuousAt.eventually_ne hdet
  have hinv_d := differentiableAt_matrix_inv hω_d hdet
  have hω1_d (c a b) : DifferentiableAt ℝ (riemPartial c (fun y ↦ ω y a b)) x :=
    (contDiffAt_riemPartial (m := 1) c (hω_c2 a b) (by norm_num)).differentiableAt one_ne_zero
  have hskew := coordSkewRicci_eq_trace_and_curl
    ((eventually_eventually_nhds.mpr hsymm).mono fun y hy k a b ↦ coordChristoffel_comm hy k a b)
    (fun r s ↦ differentiableAt_coordChristoffel hω_c2 hdet r r s) i j
  have htr (c : Fin n) : (fun y ↦ ∑ r, coordChristoffel ω y r r c) =ᶠ[𝓝 x]
      fun y ↦ (1 / 2 : ℝ) * ∑ r, ∑ s, (ω y)⁻¹ r s * riemPartial c (fun z ↦ ω z r s) y :=
    (eventually_eventually_nhds.mpr hsymm).mono fun y hy ↦ sum_coordChristoffel_trace hy c
  have hinv_deriv (c r s : Fin n) :
      dωi c r s = -∑ a, ∑ k, (ω x)⁻¹ r a * dω c a k * (ω x)⁻¹ k s := by
    have hd_mul (a b) : ∑ k, (dω c a k * (ω x)⁻¹ k b + ω x a k * dωi c k b) = 0 := by
      have h0 := riemPartial_congr_nhds c <| hdet_ev.mono fun y hy ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (Matrix.mul_nonsing_inv (ω y) (isUnit_iff_ne_zero.mpr hy)) a) b
      rw [riemPartial_const, riemPartial_sum Finset.univ c
        fun k _ ↦ (hω_d a k).fun_mul (hinv_d k b)] at h0
      exact (Finset.sum_congr rfl fun k _ ↦
        riemPartial_mul c (hω_d a k) (hinv_d k b)).symm.trans h0
    have hinv_l (k) : ∑ a, (ω x)⁻¹ r a * ω x a k = if k = r then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using
        congrFun (congrFun (Matrix.nonsing_inv_mul (ω x) (isUnit_iff_ne_zero.mpr hdet)) r) k
    have hcalc : (∑ a, ∑ k, (ω x)⁻¹ r a * dω c a k * (ω x)⁻¹ k s) + dωi c r s = 0 := by
      have h0 : ∑ a, (ω x)⁻¹ r a * ∑ k, (dω c a k * (ω x)⁻¹ k s + ω x a k * dωi c k s) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [hd_mul a s, mul_zero]
      rw [← h0]; simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]; congr 1
      · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      · rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul, hinv_l]; simp
    linarith
  have hd_tr (a b : Fin n) : riemPartial a (fun y ↦ ∑ r, coordChristoffel ω y r r b) x =
      (1 / 2 : ℝ) * ∑ r, ∑ s, (dωi a r s * dω b r s +
        (ω x)⁻¹ r s * riemPartial a (riemPartial b (fun y ↦ ω y r s)) x) := by
    have hd_sum : ∀ r ∈ Finset.univ, DifferentiableAt ℝ
        (fun y ↦ ∑ s, (ω y)⁻¹ r s * riemPartial b (fun z ↦ ω z r s) y) x := fun r _ ↦
      DifferentiableAt.fun_sum fun s _ ↦ (hinv_d r s).fun_mul (hω1_d b r s)
    rw [riemPartial_congr_nhds a (htr b),
      riemPartial_const_mul a (1 / 2 : ℝ) (DifferentiableAt.fun_sum hd_sum),
      riemPartial_sum Finset.univ a hd_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [riemPartial_sum Finset.univ a fun s _ ↦ (hinv_d r s).fun_mul (hω1_d b r s)]
    exact Finset.sum_congr rfl fun s _ ↦ riemPartial_mul a (hinv_d r s) (hω1_d b r s)
  have h2nd : ∑ r, ∑ s, (ω x)⁻¹ r s * riemPartial i (riemPartial j (fun y ↦ ω y r s)) x =
      ∑ r, ∑ s, (ω x)⁻¹ r s * riemPartial j (riemPartial i (fun y ↦ ω y r s)) x :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
      congrArg ((ω x)⁻¹ r s * ·) (riemPartial_comm i j (hω_c2 r s))
  have h1st : ∑ r, ∑ s, dωi i r s * dω j r s = ∑ r, ∑ s, dωi j r s * dω i r s := by
    let D : Fin n → Matrix (Fin n) (Fin n) ℝ := fun c ↦ Matrix.of fun a b ↦ dω c a b
    have htr_eq (c d : Fin n) :
        ∑ r, ∑ s, dωi c r s * dω d r s = -Matrix.trace (D d * (ω x)⁻¹ * D c * (ω x)⁻¹) := by
      have h0 : ∑ r, ∑ s, ∑ a, ∑ k, (ω x)⁻¹ r a * dω c a k * (ω x)⁻¹ k s * dω d r s =
          Matrix.trace (D d * (ω x)⁻¹ * D c * (ω x)⁻¹) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        have h1 (r) : (∑ a, ∑ k, (ω x)⁻¹ r a * dω c a k * (ω x)⁻¹ k s * dω d r s) =
            ∑ k, ∑ a, (ω x)⁻¹ r a * dω c a k * (ω x)⁻¹ k s * dω d s r := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl
            fun a _ ↦ ?_
          dsimp only [dω]
          rw [riemPartial_congr_nhds d (hsymm.mono fun y hy ↦ (hy.apply r s).symm)]
        simp_rw [h1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans <| Finset.sum_congr rfl
          fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      rw [← h0, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hinv_deriv c r s, neg_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_mul ..
    rw [htr_eq i j, htr_eq j i, Matrix.mul_assoc (D j * (ω x)⁻¹) (D i) (ω x)⁻¹,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [hskew.1, hskew.2, hd_tr i j, hd_tr j i]
  simp only [Finset.sum_add_distrib, h1st, h2nd, sub_self]

/-- Levi-Civita elimination of the second Vessiot constant (`main.tex:242`): for `γ =
coordChristoffel ω` (`ω` symmetric, $C^2$, `0 < det ω`), `c₂ = 0`, `φ = 0`, `ρ_{ij} = ρ_{ji}`,
and `ρ_{ij} = c₁ ω_{ij}`. -/
theorem vessiot_second_const_eq_zero_of_leviCivita {ω : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ} {c₁ c₂ : ℝ} (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm)
    (hω_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ ω y a b) x) (hdet : 0 < (ω x).det)
    (h1 : ∀ i j, (1 / 2 : ℝ) * (coordRicci (coordChristoffel ω) x i j +
      coordRicci (coordChristoffel ω) x j i) = c₁ * ω x i j)
    (h2 : (1 / 2 : ℝ) * coordSkewRicci (coordChristoffel ω) x 0 1 = c₂ * Real.sqrt (ω x).det) :
    c₂ = 0 ∧
    (∀ i j, coordSkewRicci (coordChristoffel ω) x i j = 0) ∧
    (∀ i j, coordRicci (coordChristoffel ω) x i j = coordRicci (coordChristoffel ω) x j i) ∧
    (∀ i j, coordRicci (coordChristoffel ω) x i j = c₁ * ω x i j) := by
  have hskew (i j) := coordSkewRicci_coordChristoffel_eq_zero hsymm hω_c2 hdet.ne' i j
  have hsymm_r (i j) : coordRicci (coordChristoffel ω) x i j =
      coordRicci (coordChristoffel ω) x j i :=
    sub_eq_zero.mp (by simpa [coordSkewRicci_apply] using hskew i j)
  have hc2 : c₂ = 0 := by
    rw [hskew 0 1, mul_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_right (Real.sqrt_pos.mpr hdet).ne'
  refine ⟨hc2, hskew, hsymm_r, fun i j ↦ ?_⟩
  have h1ij := h1 i j; rw [← hsymm_r i j] at h1ij; linarith

/-- Non-vacuity witness for the flat 2D Euclidean metric: `euclidMetric2` satisfies all hypotheses
of both Vessiot structure equations on `Set.univ` with constants `c₁ = 0` and `c₂ = 0`, together
with a nontrivial Killing vector field `ξ y = ![-y 1, y 0]`. -/
theorem euclidMetric2_vessiot_witness :
    let ω : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ euclidMetric2
    let γ := coordChristoffel ω
    let ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ ![-y 1, y 0]
    IsOpen (Set.univ : Set (Fin 2 → ℝ)) ∧ IsPreconnected (Set.univ : Set (Fin 2 → ℝ)) ∧
    (∀ x, (ω x).IsSymm) ∧ (∀ x, 0 < (ω x).det) ∧
    (∀ x i j, coordRicci γ x i j = 0) ∧
    (∀ x i j, (1 / 2 : ℝ) * (coordRicci γ x i j + coordRicci γ x j i) = 0 * ω x i j) ∧
    ((1 / 2 : ℝ) * coordSkewRicci γ 0 0 1 = 0 * Real.sqrt (ω 0).det) ∧
    (∀ x i j, killingMedolaghi ω ξ x i j = 0) ∧ ξ ![1, 0] ≠ 0 := by
  intro ω γ ξ
  have hγ : γ = fun _ _ _ _ ↦ 0 := by ext y k i j; simp [γ, ω, coordChristoffel_apply]
  have hρ (x i j) : coordRicci γ x i j = 0 := by simp [hγ, coordRicci_apply, coordRiemann_apply]
  have hkill (x i j) : killingMedolaghi ω ξ x i j = 0 := by
    have hd0 (a : Fin 2) : riemPartial a (fun y ↦ ξ y 0) x = if a = 1 then -1 else 0 := by
      have hp1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).differentiableAt
      rw [show (fun y ↦ ξ y 0) = fun y ↦ (-1 : ℝ) * y 1 from funext fun y ↦ by simp [ξ],
        riemPartial_const_mul a (-1) hp1, riemPartial_proj]; fin_cases a <;> simp
    have hd1 (a : Fin 2) : riemPartial a (fun y ↦ ξ y 1) x = if a = 0 then 1 else 0 := by
      rw [show (fun y ↦ ξ y 1) = fun y ↦ y 0 from rfl, riemPartial_proj]; fin_cases a <;> simp
    fin_cases i <;> fin_cases j <;> simp only [ω, killingMedolaghi_apply, Fin.sum_univ_two,
      euclidMetric2_apply, hd0, hd1, riemPartial_const] <;> norm_num
  refine ⟨isOpen_univ, isPreconnected_univ, fun x ↦ by ext i j; simp [ω, euclidMetric2_apply,
    eq_comm], fun x ↦ by simp [ω, euclidMetric2_def], hρ, fun x i j ↦ by rw [hρ, hρ]; ring,
    by rw [coordSkewRicci_apply, hρ, hρ]; ring, hkill,
    fun h ↦ by have h1 := congrFun h 1; simp [ξ] at h1⟩

end Papers.arxiv_2105_15126
