module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

/-!
# Coordinate Proper Complex Gaussian Mixed Moments and Affine Pushforward

This module proves the coordinate second- and fourth-order proper complex Gaussian moment
lemmas and affine pushforward helper using
`TauCeti.Probability.Distributions.Gaussian.ProperComplex` (`arXiv:2103.08871v2`, Section III).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix

lemma integral_affine_eval_std {ι κ E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Matrix κ ι ℂ) (c : κ → ℂ) (f : (κ → ℂ) → E)
    (hf : AEStronglyMeasurable f
      (TauCeti.Probability.properComplexGaussianMeasure c (L * (1 : Matrix ι ι ℂ) * Lᴴ))) :
    ∫ z : ι → ℂ, f (L *ᵥ z + c)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      ∫ w : κ → ℂ, f w
        ∂TauCeti.Probability.properComplexGaussianMeasure c (L * (1 : Matrix ι ι ℂ) * Lᴴ) := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  have hmap : μ.map (fun z ↦ L *ᵥ z + c) =
      TauCeti.Probability.properComplexGaussianMeasure c (L * (1 : Matrix ι ι ℂ) * Lᴴ) := by
    simpa only [Matrix.mulVec_zero, zero_add] using
      TauCeti.Probability.map_affine_properComplexGaussianMeasure
        (0 : ι → ℂ) Matrix.PosSemidef.one L c
  rw [← hmap, integral_map (by fun_prop) (by rwa [hmap])]

lemma integrable_mul_conj_eval_properComplexGaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι] (m : ι → ℂ) (C : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun w : ι → ℂ ↦ w i * star (w j))
      (TauCeti.Probability.properComplexGaussianMeasure m C) := by
  have h := TauCeti.Probability.integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    m C (Finset.univ : Finset Unit) (Finset.univ : Finset Unit)
    (fun _ ↦ i) (fun _ ↦ j) 0 0
  simpa only [Fintype.prod_unique, Pi.zero_apply, sub_zero] using h

lemma integral_mul_conj_eval_properComplexGaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι] (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (i j : ι) :
    ∫ w : ι → ℂ, w i * star (w j)
        ∂TauCeti.Probability.properComplexGaussianMeasure m C =
      m i * star (m j) + C i j := by
  have h := TauCeti.Probability.integral_prod_mul_prod_conj_properComplexGaussianMeasure
    m hC (Finset.univ : Finset Unit) (Finset.univ : Finset Unit) (fun _ ↦ i) (fun _ ↦ j)
  have hpow : (Finset.univ : Finset Unit).powerset = {∅, Finset.univ} := by
    ext s
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_insert,
      Finset.mem_singleton, true_iff]
    by_cases hs : () ∈ s
    · right; ext ⟨⟩; simpa using hs
    · left; ext ⟨⟩; simpa using hs
  have hne : (∅ : Finset Unit) ∉ ({Finset.univ} : Finset (Finset Unit)) := by
    simp only [Finset.mem_singleton]
    intro h_eq
    exact absurd (h_eq.symm ▸ Finset.mem_univ ()) (Finset.notMem_empty ())
  have h_emp_univ : IsEmpty (↥(∅ : Finset Unit) ≃ ↥(Finset.univ : Finset Unit)) :=
    ⟨fun e ↦ Finset.notMem_empty _ (e.symm ⟨(), Finset.mem_univ ()⟩).2⟩
  have h_univ_emp : IsEmpty (↥(Finset.univ : Finset Unit) ≃ ↥(∅ : Finset Unit)) :=
    ⟨fun e ↦ Finset.notMem_empty _ (e ⟨(), Finset.mem_univ ()⟩).2⟩
  have h00 :
      (∑ _ : ↥(∅ : Finset Unit) ≃ ↥(∅ : Finset Unit),
        ∏ _ : ↥(∅ : Finset Unit), C i j) = 1 := by
    have hu : Unique (↥(∅ : Finset Unit) ≃ ↥(∅ : Finset Unit)) :=
      ⟨⟨Equiv.refl _⟩, fun e ↦ by ext x⟩
    rw [Fintype.sum_unique]; simp
  have h11 :
      (∑ _ : ↥(Finset.univ : Finset Unit) ≃ ↥(Finset.univ : Finset Unit),
        ∏ _ : ↥(Finset.univ : Finset Unit), C i j) = C i j := by
    have hu_el : Unique ↥(Finset.univ : Finset Unit) :=
      ⟨⟨⟨(), Finset.mem_univ ()⟩⟩, fun x ↦ Subtype.ext (Subsingleton.elim x.1 ())⟩
    have hu : Unique (↥(Finset.univ : Finset Unit) ≃ ↥(Finset.univ : Finset Unit)) :=
      ⟨⟨Equiv.refl _⟩, fun e ↦ by ext x⟩
    rw [Fintype.sum_unique, Fintype.prod_unique]
  simp only [Fintype.prod_unique, hpow, Finset.sum_insert hne, Finset.sum_singleton,
    Finset.sdiff_empty, Finset.sdiff_self, Finset.prod_empty, mul_one, one_mul, h00, h11] at h
  have hzero1 :
      (∑ _ : ↥(∅ : Finset Unit) ≃ ↥(Finset.univ : Finset Unit),
        ∏ _ : ↥(∅ : Finset Unit), C i j) = 0 := by simp
  have hzero2 :
      (∑ _ : ↥(Finset.univ : Finset Unit) ≃ ↥(∅ : Finset Unit),
        ∏ _ : ↥(Finset.univ : Finset Unit), C i j) = 0 := by simp
  rw [hzero1, hzero2, mul_zero, mul_zero, add_zero, zero_add] at h
  exact h

lemma integrable_norm_sq_mul_norm_sq_eval_properComplexGaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι] (m : ι → ℂ) (C : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun w : ι → ℂ ↦ ‖w i‖ ^ 2 * ‖w j‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure m C) := by
  have h := TauCeti.Probability.integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    m C (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) ![i, j] ![i, j] 0 0
  have heq :
      (fun w : ι → ℂ ↦ ‖w i‖ ^ 2 * ‖w j‖ ^ 2) =
        fun w : ι → ℂ ↦
          ((∏ a ∈ (Finset.univ : Finset (Fin 2)), (w (![i, j] a) - (0 : Fin 2 → ℂ) a)) *
            ∏ b ∈ (Finset.univ : Finset (Fin 2)),
              star (w (![i, j] b) - (0 : Fin 2 → ℂ) b)).re := by
    ext w
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      sub_zero]
    have hi : w i * star (w i) = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hj : w j * star (w j) = ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hm : (w i * w j) * (star (w i) * star (w j)) =
        ((‖w i‖ ^ 2 * ‖w j‖ ^ 2 : ℝ) : ℂ) := by
      calc (w i * w j) * (star (w i) * star (w j))
          = (w i * star (w i)) * (w j * star (w j)) := by ring
        _ = ((‖w i‖ ^ 2 : ℝ) : ℂ) * ((‖w j‖ ^ 2 : ℝ) : ℂ) := by rw [hi, hj]
        _ = ((‖w i‖ ^ 2 * ‖w j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hm, Complex.ofReal_re]
  rw [heq]
  exact h.re

private lemma fin_two_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · left; rfl
  · right; rfl
  · exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 2 n))

private lemma sum_powerset_fin_two (G : Finset (Fin 2) → ℂ) :
    ∑ p ∈ (Finset.univ : Finset (Fin 2)).powerset, G p =
      G ∅ + G {0} + G {1} + G Finset.univ := by
  have hpow : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, Finset.univ} := by
    ext s
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_insert,
      Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · right; right; right; ext x; rcases fin_two_eq x with rfl | rfl <;> simp [h0, h1]
    · right; left; ext x; rcases fin_two_eq x with rfl | rfl <;> simp [h0, h1]
    · right; right; left; ext x; rcases fin_two_eq x with rfl | rfl <;> simp [h0, h1]
    · left; ext x; rcases fin_two_eq x with rfl | rfl <;> simp [h0, h1]
  have hm1 : (∅ : Finset (Fin 2)) ∉ ({ {0}, {1}, Finset.univ } : Finset (Finset (Fin 2))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact absurd (h ▸ Finset.mem_singleton_self (0 : Fin 2)) (Finset.notMem_empty _)
    · exact absurd (h ▸ Finset.mem_singleton_self (1 : Fin 2)) (Finset.notMem_empty _)
    · exact absurd (h.symm ▸ Finset.mem_univ (0 : Fin 2)) (Finset.notMem_empty _)
  have hm2 : ({0} : Finset (Fin 2)) ∉ ({ {1}, Finset.univ } : Finset (Finset (Fin 2))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact absurd (h ▸ Finset.mem_singleton_self (0 : Fin 2)) (by simp)
    · exact absurd (h.symm ▸ Finset.mem_univ (1 : Fin 2)) (by simp)
  have hm3 : ({1} : Finset (Fin 2)) ∉ ({Finset.univ} : Finset (Finset (Fin 2))) := by
    simp only [Finset.mem_singleton]
    intro h
    exact absurd (h.symm ▸ Finset.mem_univ (0 : Fin 2)) (by simp)
  rw [hpow, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
    Finset.sum_singleton]
  ring

private lemma sum_powerset_fin_two_diag (F : Finset (Fin 2) → Finset (Fin 2) → ℂ)
    (hF : ∀ p q, p.card ≠ q.card → F p q = 0) :
    (∑ p ∈ (Finset.univ : Finset (Fin 2)).powerset,
      ∑ q ∈ (Finset.univ : Finset (Fin 2)).powerset, F p q) =
      F ∅ ∅ + F {0} {0} + F {0} {1} + F {1} {0} + F {1} {1} + F Finset.univ Finset.univ := by
  rw [sum_powerset_fin_two]
  simp_rw [sum_powerset_fin_two]
  rw [hF ∅ {0} (by simp), hF ∅ {1} (by simp), hF ∅ Finset.univ (by simp),
    hF {0} ∅ (by simp), hF {0} Finset.univ (by simp),
    hF {1} ∅ (by simp), hF {1} Finset.univ (by simp),
    hF Finset.univ ∅ (by simp), hF Finset.univ {0} (by simp),
    hF Finset.univ {1} (by simp)]
  ring

private lemma sum_perm_fin_two (f : Equiv.Perm (Fin 2) → ℂ) :
    ∑ σ : Equiv.Perm (Fin 2), f σ = f 1 + f (Equiv.swap 0 1) := by
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases fin_two_eq (σ 0) with h0 | h0 <;> rcases fin_two_eq (σ 1) with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · left; apply Equiv.ext; intro k
      rcases fin_two_eq k with rfl | rfl <;> simp [h0, h1]
    · right; apply Equiv.ext; intro k
      rcases fin_two_eq k with rfl | rfl <;> simp [h0, h1]
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  rw [hperm, Finset.sum_pair]
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h
  simp at h0

lemma integral_norm_sq_mul_norm_sq_eval_properComplexGaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι] (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (i j : ι) :
    ∫ w : ι → ℂ, ‖w i‖ ^ 2 * ‖w j‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure m C =
      ‖m i‖ ^ 2 * ‖m j‖ ^ 2 + ‖m i‖ ^ 2 * (C j j).re + ‖m j‖ ^ 2 * (C i i).re +
        2 * (m i * star (m j) * C j i).re + (C i i).re * (C j j).re + ‖C j i‖ ^ 2 := by
  have hint := TauCeti.Probability.integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    m C (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) ![i, j] ![i, j] 0 0
  have hint' : Integrable (fun w : ι → ℂ ↦
      (∏ a ∈ (Finset.univ : Finset (Fin 2)), w (![i, j] a)) *
        ∏ b ∈ (Finset.univ : Finset (Fin 2)), star (w (![i, j] b)))
      (TauCeti.Probability.properComplexGaussianMeasure m C) := by
    simpa only [Pi.zero_apply, sub_zero] using hint
  have hre_int :
      ∫ w : ι → ℂ, ‖w i‖ ^ 2 * ‖w j‖ ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure m C =
        (∫ w : ι → ℂ,
          (∏ a ∈ (Finset.univ : Finset (Fin 2)), w (![i, j] a)) *
            ∏ b ∈ (Finset.univ : Finset (Fin 2)), star (w (![i, j] b))
          ∂TauCeti.Probability.properComplexGaussianMeasure m C).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint']
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [RCLike.re_eq_complex_re, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hi : w i * star (w i) = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hj : w j * star (w j) = ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hm : (w i * w j) * (star (w i) * star (w j)) =
        ((‖w i‖ ^ 2 * ‖w j‖ ^ 2 : ℝ) : ℂ) := by
      calc (w i * w j) * (star (w i) * star (w j))
          = (w i * star (w i)) * (w j * star (w j)) := by ring
        _ = ((‖w i‖ ^ 2 : ℝ) : ℂ) * ((‖w j‖ ^ 2 : ℝ) : ℂ) := by rw [hi, hj]
        _ = ((‖w i‖ ^ 2 * ‖w j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hm, Complex.ofReal_re]
  have hwick := TauCeti.Probability.integral_prod_mul_prod_conj_properComplexGaussianMeasure
    m hC (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) ![i, j] ![i, j]
  have hcard_ne (p q : Finset (Fin 2)) (hpq : p.card ≠ q.card) :
      ((∏ a ∈ Finset.univ \ p, m (![i, j] a)) *
          ∏ b ∈ Finset.univ \ q, star (m (![i, j] b))) *
        (∑ e : p ≃ q, ∏ x : p, C (![i, j] x) (![i, j] (e x))) = 0 := by
    have : IsEmpty (p ≃ q) := ⟨fun e ↦ hpq (by simpa using Fintype.card_congr e)⟩
    simp
  have h00 :
      (∑ e : ↥(∅ : Finset (Fin 2)) ≃ ↥(∅ : Finset (Fin 2)),
        ∏ x : ↥(∅ : Finset (Fin 2)), C (![i, j] x) (![i, j] (e x))) = 1 := by
    have hu : Unique (↥(∅ : Finset (Fin 2)) ≃ ↥(∅ : Finset (Fin 2))) :=
      ⟨⟨Equiv.refl _⟩, fun e ↦ by ext x; exact absurd x.2 (Finset.notMem_empty _)⟩
    rw [Fintype.sum_unique]; simp
  have hsingleton (a b : Fin 2) :
      (∑ e : ↥({a} : Finset (Fin 2)) ≃ ↥({b} : Finset (Fin 2)),
        ∏ x : ↥({a} : Finset (Fin 2)), C (![i, j] x) (![i, j] (e x))) =
        C (![i, j] a) (![i, j] b) := by
    have hsub : Subsingleton (↥({a} : Finset (Fin 2)) ≃ ↥({b} : Finset (Fin 2))) :=
      ⟨fun e₁ e₂ ↦ Equiv.ext fun x ↦
        Subtype.ext ((Finset.mem_singleton.mp (e₁ x).2).trans
          (Finset.mem_singleton.mp (e₂ x).2).symm)⟩
    let e₀ : ↥({a} : Finset (Fin 2)) ≃ ↥({b} : Finset (Fin 2)) :=
      { toFun := fun _ ↦ ⟨b, Finset.mem_singleton_self b⟩
        invFun := fun _ ↦ ⟨a, Finset.mem_singleton_self a⟩
        left_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm
        right_inv := fun y ↦ Subtype.ext (Finset.mem_singleton.mp y.2).symm }
    rw [Finset.sum_eq_single e₀]
    · let a₀ : ↥({a} : Finset (Fin 2)) := ⟨a, Finset.mem_singleton_self a⟩
      rw [Finset.prod_eq_single a₀]
      · rfl
      · intro x _ hx; exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
      · intro ha₀; exact absurd (Finset.mem_univ a₀) ha₀
    · intro e _ he; exact absurd (hsub.elim e e₀) he
    · intro he₀; exact absurd (Finset.mem_univ e₀) he₀
  have huniv :
      (∑ e : ↥(Finset.univ : Finset (Fin 2)) ≃ ↥(Finset.univ : Finset (Fin 2)),
        ∏ x : ↥(Finset.univ : Finset (Fin 2)), C (![i, j] x) (![i, j] (e x))) =
        C i i * C j j + C i j * C j i := by
    let eu : ↥(Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
      { toFun := fun x ↦ x.1
        invFun := fun k ↦ ⟨k, Finset.mem_univ k⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have htr := Fintype.sum_equiv (Equiv.equivCongr eu eu)
      (fun e : ↥(Finset.univ : Finset (Fin 2)) ≃ ↥(Finset.univ : Finset (Fin 2)) ↦
        ∏ x : ↥(Finset.univ : Finset (Fin 2)), C (![i, j] x) (![i, j] (e x)))
      (fun σ : Equiv.Perm (Fin 2) ↦ ∏ k : Fin 2, C (![i, j] k) (![i, j] (σ k)))
      (fun e ↦ Fintype.prod_equiv eu _ _ fun x ↦ by
        simp [eu, Equiv.equivCongr_apply_apply])
    rw [htr, sum_perm_fin_two]
    simp [Fin.prod_univ_two]
  have hs0 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by
    ext x; rcases fin_two_eq x with rfl | rfl <;> simp
  have hs1 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by
    ext x; rcases fin_two_eq x with rfl | rfl <;> simp
  rw [sum_powerset_fin_two_diag _ hcard_ne] at hwick
  rw [h00, hsingleton 0 0, hsingleton 0 1, hsingleton 1 0, hsingleton 1 1, huniv] at hwick
  simp only [Finset.sdiff_empty, Finset.sdiff_self, hs0, hs1, Finset.prod_empty,
    Finset.prod_singleton, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, one_mul] at hwick
  have hCii : C i i = ((C i i).re : ℂ) := by
    refine Complex.ext rfl ?_
    have h := congrArg Complex.im (hC.isHermitian.apply i i)
    simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at h ⊢
    linarith
  have hCjj : C j j = ((C j j).re : ℂ) := by
    refine Complex.ext rfl ?_
    have h := congrArg Complex.im (hC.isHermitian.apply j j)
    simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at h ⊢
    linarith
  have hCij : C i j = star (C j i) := (hC.isHermitian.apply i j).symm
  have hmi : m i * star (m i) = ((‖m i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hmj : m j * star (m j) = ((‖m j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hCji_norm : star (C j i) * C j i = ((‖C j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hcross_star : m j * star (m i) * star (C j i) = star (m i * star (m j) * C j i) := by
    simp only [star_mul', star_star]; ring
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hre_int
  rw [hre_int, hwick]
  have hsimp :
      m i * m j * (star (m i) * star (m j)) +
        m j * star (m j) * C i i + m j * star (m i) * C i j +
        m i * star (m j) * C j i + m i * star (m i) * C j j +
        (C i i * C j j + C i j * C j i) =
      (((‖m i‖ ^ 2 * ‖m j‖ ^ 2 + ‖m i‖ ^ 2 * (C j j).re + ‖m j‖ ^ 2 * (C i i).re +
          (C i i).re * (C j j).re + ‖C j i‖ ^ 2 : ℝ) : ℂ)) +
        (star (m i * star (m j) * C j i) + (m i * star (m j) * C j i)) := by
    rw [hCii, hCjj, hCij, hCji_norm]
    calc m i * m j * (star (m i) * star (m j)) +
          m j * star (m j) * ((C i i).re : ℂ) + m j * star (m i) * star (C j i) +
          m i * star (m j) * C j i + m i * star (m i) * ((C j j).re : ℂ) +
          (((C i i).re : ℂ) * ((C j j).re : ℂ) + ((‖C j i‖ ^ 2 : ℝ) : ℂ))
        = (m i * star (m i)) * (m j * star (m j)) +
            (m i * star (m i)) * ((C j j).re : ℂ) +
            (m j * star (m j)) * ((C i i).re : ℂ) +
            ((C i i).re : ℂ) * ((C j j).re : ℂ) + ((‖C j i‖ ^ 2 : ℝ) : ℂ) +
            (m j * star (m i) * star (C j i) + m i * star (m j) * C j i) := by ring
      _ = (((‖m i‖ ^ 2 * ‖m j‖ ^ 2 + ‖m i‖ ^ 2 * (C j j).re + ‖m j‖ ^ 2 * (C i i).re +
            (C i i).re * (C j j).re + ‖C j i‖ ^ 2 : ℝ) : ℂ)) +
          (star (m i * star (m j) * C j i) + (m i * star (m j) * C j i)) := by
          rw [hmi, hmj, hcross_star]; push_cast; ring
  rw [hsimp, Complex.add_re, Complex.ofReal_re, Complex.add_re, Complex.star_def,
    Complex.conj_re]
  ring

end Papers.arxiv_2103_08871
